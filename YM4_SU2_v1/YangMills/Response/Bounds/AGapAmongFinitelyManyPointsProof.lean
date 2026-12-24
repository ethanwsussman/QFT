import YangMills.Lattice.Analysis.FiniteProductEstimates
import YangMills.Response.Correlations.OrderedPartitionRecursion
namespace YangMills.Construction.Cumulants
variable {Ω ι : Type} [DecidableEq ι]
def cumulantWeight (n : ℕ) : ℝ := (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ)
def blockProd (X : ι → Ω → ℝ) (B : Finset ι) : Ω → ℝ := fun ω => ∏ k ∈ B, X k ω
def jointCumulant (E : (Ω → ℝ) → ℝ) (S : Finset ι) (X : ι → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition S, cumulantWeight π.parts.card * ∏ B ∈ π.parts, E (blockProd X B)
end YangMills.Construction.Cumulants

namespace YangMills.Construction.SetIndexedCumulants
open YangMills.Construction.Cumulants
-- Reindexing
variable {Ω α β : Type} [DecidableEq α] [DecidableEq β]
private theorem independent_map (f : β ↪ α) (P : Finset (Finset β)) :
    (P.image (Finset.map f)).SupIndep id ↔ P.SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.supIndep_iff_pairwiseDisjoint,
    Finset.coe_image, (Finset.map_injective f).injOn.pairwiseDisjoint_image]
  simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, Function.comp_apply, id, Finset.disjoint_map]
private theorem sup_map (f : β ↪ α) (P : Finset (Finset β)) : (P.image (Finset.map f)).sup id = (P.sup id).map f := by
  simp only [Finset.sup_eq_biUnion, Finset.image_biUnion, Finset.map_eq_image, Finset.biUnion_image, id]
variable [Fintype β]
noncomputable def finpartitionMap (f : β ↪ α) (π : Finpartition (Finset.univ : Finset β)) :
    Finpartition ((Finset.univ : Finset β).map f) where
  parts := π.parts.image (Finset.map f)
  supIndep := (independent_map f _).2 π.supIndep
  sup_parts := by rw [sup_map, π.sup_parts]
  bot_notMem := by simp [π.empty_notMem_parts]
theorem finpartitionMap_parts (f : β ↪ α) (π : Finpartition (Finset.univ : Finset β)) :
    (finpartitionMap f π).parts = π.parts.image (Finset.map f) := rfl
theorem finpartitionMap_bijective (f : β ↪ α) : Function.Bijective (finpartitionMap f) := by
  refine ⟨fun π ρ h => Finpartition.ext (Finset.image_injective (Finset.map_injective f)
    (congrArg Finpartition.parts h)), fun π => ?_⟩
  have sub : π.parts ⊆ Finset.univ.image (Finset.map f) := fun {B} hB => by
    obtain ⟨A, _, rfl⟩ := Finset.subset_map_iff.mp (π.subset hB)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨P, _, hP⟩ := Finset.subset_image_iff.mp sub; refine ⟨⟨P, ?_, ?_, fun h => ?_⟩, Finpartition.ext hP⟩
  · rw [← independent_map f, hP]; exact π.supIndep
  · apply Finset.map_injective f; rw [← sup_map, hP, π.sup_parts]
  · exact π.empty_notMem_parts (hP ▸ by simpa using Finset.mem_image_of_mem (Finset.map f) h)
theorem jointCumulant_map (m : (Ω → ℝ) → ℝ) (f : β ↪ α) (X : α → Ω → ℝ) :
    jointCumulant m ((Finset.univ : Finset β).map f) X = jointCumulant m (Finset.univ : Finset β) fun b => X (f b) := by
  unfold jointCumulant; refine (Fintype.sum_bijective _ (finpartitionMap_bijective f) _ _ fun π => ?_).symm
  have hinj := Finset.map_injective f
  rw [finpartitionMap_parts, Finset.card_image_of_injective _ hinj, Finset.prod_image hinj.injOn]
  congr 1
  refine Finset.prod_congr rfl fun J _ => congrArg m (funext fun ω => ?_)
  simp only [blockProd, Finset.prod_map]
end YangMills.Construction.SetIndexedCumulants

namespace YangMills.Construction.ScaledMeanBounds
open YangMills.Construction.Cumulants
theorem jointCumulant_singleton {Ω α : Type} [DecidableEq α] (m : (Ω → ℝ) → ℝ) (a : α) (f : α → Ω → ℝ) :
    jointCumulant m {a} f = m (f a) := by
  let p : Finpartition ({a} : Finset α) := Finpartition.indiscrete (by simp)
  let : Unique (Finpartition ({a} : Finset α)) := (Finset.isAtom_singleton a).uniqueFinpartition (P := p)
  have hp : (default : Finpartition ({a} : Finset α)).parts = {{a}} := rfl
  rw [jointCumulant, Fintype.sum_unique, hp]; simp [cumulantWeight]
  exact congrArg m (funext fun ω => Finset.prod_singleton (fun i => f i ω) a)
end YangMills.Construction.ScaledMeanBounds

namespace YangMills.Construction.Cumulants
noncomputable def partitionWeightSum (p : ℕ) : ℝ := ∑ π : Finpartition (Finset.univ : Finset (Fin p)),
    ((π.parts.card - 1).factorial : ℝ) * (π.parts.card : ℝ)
def CumulantSmallAcrossGap : Prop := ∀ (p : ℕ) (S : Finset (Fin p)) (μ : Finset (Fin p) → ℝ) (w : Fin p → ℝ) (ε : ℝ),
    S.Nonempty → Sᶜ.Nonempty → μ ∅ = 1 → (∀ k, 0 ≤ w k) → 0 ≤ ε →
    (∀ U, |μ U| ≤ ∏ k ∈ U, w k) → (∀ B, |μ B - μ (B ∩ S) * μ (B \ S)| ≤ ε * ∏ k ∈ B, w k) →
    |∑ π : Finpartition (Finset.univ : Finset (Fin p)),
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ B ∈ π.parts, μ B| ≤
      partitionWeightSum p * ε * ∏ k, w k
end YangMills.Construction.Cumulants
namespace YangMills.Construction.FiniteMetricGap
def ExistsGapAmongFinitePoints : Prop := ∀ (n : ℕ) (X : Type) (dist : X → X → ℝ) (pt : Fin n → X) (a b : Fin n), 2 ≤
    n → (∀ x, dist x x = 0) → (∀ x y, dist x y = dist y x) → (∀ x y z, dist x z ≤ dist x y + dist y z) → ∃ S : Finset
    (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, dist (pt a) (pt b) / ((n : ℝ) - 1) ≤ dist (pt i) (pt j)
open Finset
theorem existsGapAmongFinitePoints_holds : ExistsGapAmongFinitePoints := fun M P d Z i₀ j₀ hM hself hsymm htri => by
  set l := d (Z i₀) (Z j₀) / ((M : ℝ) - 1) with hl
  by_contra h; push_neg at h
  -- In the absence of a separating cut one can grow a connected set by
  -- one short edge at a time. Each new point costs strictly less than l.
  have grow (S : Finset (Fin M)) (hs : S.Nonempty) (hc : S.card < M) : ∃ i ∈ S, ∃ j ∉ S, d (Z i) (Z j) < l := by
    apply h S hs; apply Finset.card_pos.mp
    rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨i, _, j, _, hshort⟩ := grow {i₀} (singleton_nonempty _) (by rw [card_singleton]; omega)
  have htri' := htri (Z i) (Z j) (Z i); rw [hself, hsymm (Z j) (Z i)] at htri'
  have hpos : 0 < l := by linarith
  have reach (n : ℕ) (hn : n < M) : ∃ S : Finset (Fin M), S.card = n + 1 ∧
      ∀ i ∈ S, d (Z i₀) (Z i) ≤ (n : ℝ) * l ∧ (0 < n → d (Z i₀) (Z i) < (n : ℝ) * l) := by
    induction n with
    | zero => exact ⟨{i₀}, by simp, by simp [hself]⟩
    | succ n ih =>
      obtain ⟨S, hc, hr⟩ := ih (by omega)
      obtain ⟨a, ha, b, hb, hab⟩ := grow S (card_pos.mp (by omega)) (by omega)
      refine ⟨insert b S, by rw [card_insert_of_notMem hb, hc], fun k hk => ?_⟩
      have hk' : d (Z i₀) (Z k) < ((n + 1 : ℕ) : ℝ) * l := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rcases mem_insert.mp hk with hkb | hk
        · rw [hkb]; exact (htri (Z i₀) (Z a) (Z b)).trans_lt (add_lt_add_of_le_of_lt (hr a ha).1 hab)
        · exact (hr k hk).1.trans_lt (lt_add_of_pos_right _ hpos)
      exact ⟨hk'.le, fun _ => hk'⟩
  obtain ⟨S, hc, hr⟩ := reach (M - 1) (by omega)
  have hu : S = univ := S.eq_univ_of_card (by rw [Fintype.card_fin]; omega)
  have hj := (hr j₀ (by rw [hu]; exact mem_univ _)).2 (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, hl, mul_div_cancel₀ _ (by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith : (M : ℝ) - 1 ≠ 0)] at hj
  exact lt_irrefl _ hj
end YangMills.Construction.FiniteMetricGap

namespace YangMills.Construction.Cumulants
open Finset
theorem cumulantSmallAcrossGap_holds : CumulantSmallAcrossGap := fun p A mo a ε hA hA' hmo ha hε hbound hnear => by
  have hzero : ∑ π : Finpartition (univ : Finset (Fin p)), (-1 : ℝ) ^ (π.parts.card - 1) *
    ((π.parts.card - 1).factorial : ℝ) * ∏ B ∈ π.parts, (mo (B ∩ A) * mo (B \ A)) = 0 := by
    rw [OrderedPartitionRecursion.sum_finpartition_eq_sum_setPartitions univ
      (fun P => (-1 : ℝ) ^ (P.card - 1) * ((P.card - 1).factorial : ℝ) * ∏ B ∈ P, mo (B ∩ A) * mo (B \ A))]
    exact OrderedPartitionRecursion.partitionCumulant_of_independent_groups A mo mo hmo hmo
      (by simpa using hA) (by simpa only [compl_eq_univ_sdiff] using hA')
  have hdiff := FiniteProductEstimates.abs_factorial_product_sum_sub_le univ
    (fun π : Finpartition (univ : Finset (Fin p)) => π.parts) mo (fun J => mo (J ∩ A) * mo (J \ A))
    (fun J => ∏ l ∈ J, a l) ε (fun _ _ J _ => hbound J) (fun _ _ J _ => by
      rw [abs_mul, ← prod_inter_mul_prod_diff J A a]
      exact mul_le_mul (hbound _) (hbound _) (abs_nonneg _) (prod_nonneg fun l _ => ha l))
    (fun _ _ J _ => hnear J)
  rw [hzero, sub_zero] at hdiff
  refine hdiff.trans ?_; rw [partitionWeightSum, sum_mul, sum_mul]
  refine sum_le_sum fun π _ => ?_
  have hall : ∏ J ∈ π.parts, ∏ l ∈ J, a l = ∏ l, a l := by
    simpa only [π.biUnion_parts, id_eq] using (prod_biUnion (s := π.parts) (t := id) (f := a) π.disjoint).symm
  exact hall.symm ▸ le_of_eq (by ring)
end YangMills.Construction.Cumulants
