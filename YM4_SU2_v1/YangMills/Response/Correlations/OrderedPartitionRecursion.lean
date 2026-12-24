import YangMills.Response.Correlations.SplittingFinitePartitions
import YangMills.Polymers.RemovingAFinitePartitionBlock
noncomputable section
namespace YangMills.Construction.Cumulants.OrderedPartitionRecursion
open Finset
open SetPartition.BlockFamilies (partsFamily sum_finpartition_eq)
section SetPartitions
variable {ι : Type} [DecidableEq ι]
alias sum_finpartition_eq_sum_setPartitions := SetPartition.BlockFamilies.sum_finpartition_eq
def signedFactorial (k : ℕ) : ℝ := (-1) ^ k * (k.factorial : ℝ)
variable (M : Finset ι → ℝ)
def momentInverse (S : Finset ι) : ℝ := ∑ P ∈ partsFamily S, signedFactorial P.card * ∏ D ∈ P, M D
def partitionCumulant (S : Finset ι) : ℝ := ∑ P ∈ partsFamily S, signedFactorial (P.card - 1) * ∏ D ∈ P, M D
private lemma momentInverse_eq {S : Finset ι} (hS : S.Nonempty) :
    momentInverse M S = - ∑ D ∈ S.powerset.erase ∅, M D * momentInverse M (S \ D) := by
  have hw (k : ℕ) : signedFactorial (k + 1) = (k + 1) • (- signedFactorial k) := by
    simp only [signedFactorial, pow_succ, Nat.factorial_succ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsum (A : Finset ι) : (∑ π : Finpartition A, signedFactorial π.parts.card * ∏ B ∈ π.parts, M B) =
    momentInverse M A := sum_finpartition_eq_sum_setPartitions A (fun P => signedFactorial P.card * ∏ B ∈ P, M B)
  have hset : S.powerset.filter Finset.Nonempty = S.powerset.erase ∅ := by
    rw [← Finset.filter_ne']; exact Finset.filter_congr fun _ _ => Finset.nonempty_iff_ne_empty
  rw [← hsum S, SetPartition.sum_weighted_partitions hS _ _ M hw, hset, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← hsum (S \ D)]; simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
lemma sum_powerset_mul_momentInverse {S : Finset ι} (hS : S.Nonempty) (h0 : M ∅ = 1) :
    ∑ D ∈ S.powerset, M D * momentInverse M (S \ D) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S), h0, one_mul, sdiff_empty, momentInverse_eq M hS]
  ring
def subsetsContaining (i : ι) (S : Finset ι) : Finset (Finset ι) := S.powerset.filter (i ∈ ·)
lemma partitionCumulant_eq {i : ι} {S : Finset ι} (hi : i ∈ S) :
    partitionCumulant M S = ∑ B ∈ subsetsContaining i S, M B * momentInverse M (S \ B) := by
  unfold partitionCumulant
  let w (P : Finset (Finset ι)) := signedFactorial (P.card - 1) * ∏ B ∈ P, M B
  rw [← sum_finpartition_eq_sum_setPartitions S w, SetPartition.sum_by_root_block S i hi w]
  refine Finset.sum_congr rfl fun D hD => ?_
  have hiD : i ∈ D := (Finset.mem_filter.1 hD).2
  rw [momentInverse, ← sum_finpartition_eq_sum_setPartitions (S \ D)
    (fun P => signedFactorial P.card * ∏ B ∈ P, M B), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hn : D ∉ ρ.parts := fun h => (Finset.mem_sdiff.1 (ρ.le h hiD)).2 hiD; dsimp only [w]
  rw [Finset.card_insert_of_notMem hn, Finset.prod_insert hn, Nat.add_sub_cancel]; ring
private lemma sum_subsetsContaining_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (F : Finset ι → ℝ) :
    ∑ B ∈ subsetsContaining i (insert i S), F B = ∑ B ∈ S.powerset, F (insert i B) := by
  rw [subsetsContaining, sum_filter, sum_powerset_insert hi]
  have hz : ∑ B ∈ S.powerset, (if i ∈ B then F B else 0) = 0 :=
    sum_eq_zero fun B hB => if_neg (fun h => hi (mem_powerset.1 hB h))
  rw [hz, zero_add]; exact sum_congr rfl fun B _ => if_pos (mem_insert_self _ _)

private lemma sum_subsetsContaining_erase {i : ι} {S : Finset ι} (hi : i ∈ S) (F : Finset ι → Finset ι → ℝ) :
    ∑ B ∈ subsetsContaining i S, F (B.erase i) (S \ B) = ∑ B ∈ (S.erase i).powerset, F B (S.erase i \ B) := by
  rw [← insert_erase hi, erase_insert (notMem_erase _ _), sum_subsetsContaining_insert (notMem_erase _ _)]
  refine sum_congr rfl fun B hB => ?_
  rw [erase_insert (notMem_of_mem_powerset_of_notMem hB (notMem_erase i S)), insert_sdiff_insert,
    sdiff_insert_of_notMem (notMem_erase _ _)]

lemma partitionCumulant_insert {i : ι} {S : Finset ι} (hi : i ∉ S) :
    partitionCumulant M (insert i S) = ∑ B ∈ S.powerset, M (insert i B) * momentInverse M (S \ B) := by
  rw [partitionCumulant_eq M (mem_insert_self i S), sum_subsetsContaining_insert hi]
  exact sum_congr rfl fun B _ => by rw [insert_sdiff_insert, sdiff_insert_of_notMem hi]

private lemma momentInverse_congr (M N : Finset ι → ℝ) {S : Finset ι} (h : ∀ D, D ⊆ S → M D = N D) :
    momentInverse M S = momentInverse N S := by
  refine sum_congr rfl fun P hP => ?_
  obtain ⟨π, _, rfl⟩ := Finset.mem_image.1 hP; exact congrArg (_ * ·) (prod_congr rfl fun D hD => h D (π.le hD))

lemma partitionCumulant_shift (h0 : M ∅ = 1) (c : ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) (hne : (S.erase i).Nonempty) :
    partitionCumulant (fun D => if i ∈ D then M D + c * M (D.erase i) else M D) S = partitionCumulant M S := by
  let N := fun D => if i ∈ D then M D + c * M (D.erase i) else M D
  change partitionCumulant N S = _
  rw [← insert_erase hi, partitionCumulant_insert N (notMem_erase _ _), partitionCumulant_insert M (notMem_erase _ _)]
  have e (B) (hB : B ∈ (S.erase i).powerset) : N (insert i B) * momentInverse N (S.erase i \ B) =
    M (insert i B) * momentInverse M (S.erase i \ B) + c * (M B * momentInverse M (S.erase i \ B)) := by
    rw [momentInverse_congr N M (fun D hD => if_neg (fun h => notMem_erase i S ((mem_sdiff.1 (hD h)).1)))]
    simp only [N, if_pos (mem_insert_self _ _), erase_insert (fun h => notMem_erase i S (mem_powerset.1 hB h))]
    ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_powerset_mul_momentInverse M hne h0, mul_zero, add_zero]

/-- Sum first over the marked subset and then over the remainder of a larger subset. -/
theorem sum_convolution (X : Finset ι) (C : Finset ι → Finset ι → ℝ) (d : Finset ι → ℝ) : ∑ A ∈ X.powerset, (∑ W ∈
    A.powerset, C W (A \ W)) * d (X \ A) = ∑ W ∈ X.powerset, ∑ B ∈ (X \ W).powerset, C W B * d ((X \ W) \ B) := by
  simp_rw [Finset.sum_mul]
  have swap (A W : Finset ι) : A ∈ X.powerset ∧ W ∈ A.powerset ↔ A ∈ Icc W X ∧ W ∈ X.powerset := by
    simp only [mem_powerset, mem_Icc]; exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h => ⟨h.1.2, h.1.1⟩⟩
  rw [sum_comm' swap]; refine sum_congr rfl fun W hW => ?_
  have cancel {B} (h : B ∈ (X \ W).powerset) : (W ∪ B) \ W = B :=
    union_sdiff_cancel_left (disjoint_of_subset_right (mem_powerset.1 h) disjoint_sdiff)
  rw [Icc_eq_image_powerset (mem_powerset.1 hW), sum_image]
  · exact sum_congr rfl fun B hB => by rw [cancel hB, sdiff_sdiff_left]
  · exact fun A hA B hB h => (cancel hA).symm.trans ((congrArg (· \ W) h).trans (cancel hB))

private theorem sum_inverse_mul_moment {m : Finset ι → ℝ} (h0 : m ∅ = 1) {V : Finset ι} (hV : V.Nonempty) :
    ∑ B ∈ V.powerset, momentInverse m B * m (V \ B) = 0 := by
  refine Eq.trans ?_ (sum_powerset_mul_momentInverse m hV h0)
  refine Finset.sum_nbij' (fun B => V \ B) (fun D => V \ D) (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset)
    (fun _ _ => Finset.mem_powerset.2 Finset.sdiff_subset) (fun _ h => Finset.sdiff_sdiff_eq_self
    (Finset.mem_powerset.1 h)) (fun _ h => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 h)) (fun B hB => ?_)
  rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hB), mul_comm]

theorem moment_eq_sum_partitionCumulant_insert (m : Finset ι → ℝ) (h0 : m ∅ = 1) {z : ι} {X : Finset ι} (hz : z ∉ X) :
    m (insert z X) = ∑ A ∈ X.powerset, partitionCumulant m (insert z A) * m (X \ A) := by
  let C (W B : Finset ι) := m (insert z W) * momentInverse m B
  have e (A) (hA : A ∈ X.powerset) : partitionCumulant m (insert z A) * m (X \ A) = (∑ W ∈ A.powerset, C W (A \ W)) *
    m (X \ A) := congrArg (· * m (X \ A)) (partitionCumulant_insert m (notMem_of_mem_powerset_of_notMem hA hz))
  rw [sum_congr rfl e, sum_convolution, sum_eq_single_of_mem X (mem_powerset_self X)]
  · rw [Finset.sdiff_self]; simp [C, momentInverse, SetPartition.BlockFamilies.partsFamily_empty, signedFactorial, h0]
  · intro W hW hne
    have hV : (X \ W).Nonempty := Finset.sdiff_nonempty.2 (fun h => hne (Finset.Subset.antisymm (Finset.mem_powerset.1 hW) h))
    simp only [C, mul_assoc, ← Finset.mul_sum, sum_inverse_mul_moment h0 hV, mul_zero]

theorem moment_eq_sum_partitionCumulant (h0 : M ∅ = 1) {i : ι} {S : Finset ι} (hi : i ∈ S) :
    M S = ∑ B ∈ subsetsContaining i S, partitionCumulant M B * M (S \ B) := by
  rw [← insert_erase hi, sum_subsetsContaining_insert (notMem_erase i S),
    moment_eq_sum_partitionCumulant_insert M h0 (notMem_erase i S)]
  exact sum_congr rfl fun B _ => by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem (notMem_erase i S)]

/-- A subset convolution with unit constant term determines its first factor,
also when the sum is restricted to a specified family of subsets. -/
theorem convolution_unique {R : Type*} [CommRing R] (P : Finset ι → Prop) [DecidablePred P] (r c d : Finset ι → R)
    (hd : d ∅ = 1) (h : ∀ S, P S → (∑ A ∈ S.powerset.filter P, r A * d (S \ A)) =
        ∑ A ∈ S.powerset.filter P, c A * d (S \ A)) {S} (hs : P S) : r S = c S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hS : S ∈ S.powerset.filter P := mem_filter.2 ⟨mem_powerset_self S, hs⟩; have e := h S hs
    rw [← add_sum_erase _ _ hS, ← add_sum_erase _ (fun A => c A * d (S \ A)) hS,
      Finset.sdiff_self, hd, mul_one, mul_one] at e
    refine add_right_cancel (e.trans (congrArg (c S + ·) (sum_congr rfl fun A hA => ?_)))
    obtain ⟨hne, hA⟩ := mem_erase.1 hA; obtain ⟨hAS, hp⟩ := mem_filter.1 hA
    rw [ih A (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 hAS, hne⟩) hp]

private theorem partitionCumulant_of_recursion (h0 : M ∅ = 1) (C : Finset ι → ℝ) (i : ι)
    (hrec : ∀ S, i ∈ S → M S = ∑ A ∈ subsetsContaining i S, C A * M (S \ A)) {S : Finset ι}
    (hi : i ∈ S) : partitionCumulant M S = C S := convolution_unique (i ∈ ·) (partitionCumulant M) C M h0
    (fun S hiS => (moment_eq_sum_partitionCumulant M h0 hiS).symm.trans (hrec S hiS)) hi

/-- Group a partition product by the block containing the distinguished index. -/
theorem sum_products_at_root (C : Finset ι → ℝ) {i : ι} {S : Finset ι} (hi : i ∈ S) : (∑ π : Finpartition S,
    ∏ B ∈ π.parts, C B) = ∑ B ∈ subsetsContaining i S, C B * ∑ π : Finpartition (S \ B), ∏ D ∈ π.parts, C D := by
  rw [SetPartition.sum_by_root_block S i hi (fun P => ∏ B ∈ P, C B)]; refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => Finset.prod_insert ?_
  exact fun h => (Finset.mem_sdiff.1 (π.le h (Finset.mem_filter.1 hB).2)).2 (Finset.mem_filter.1 hB).2

theorem sum_partitionProducts (h0 : M ∅ = 1) (S : Finset ι) :
    M S = ∑ π : Finpartition S, ∏ B ∈ π.parts, partitionCumulant M B := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [h0, SetPartition.BlockFamilies.sum_partitionProducts_empty]
    rw [moment_eq_sum_partitionCumulant M h0 hi, sum_products_at_root (partitionCumulant M) hi]
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hB, hiB⟩ := Finset.mem_filter.mp hB
    rw [ih _ (Finset.sdiff_ssubset (Finset.mem_powerset.mp hB) ⟨i, hiB⟩)]

theorem partitionCumulant_sum_partitionProducts (C : Finset ι → ℝ) {S : Finset ι} (hS : S.Nonempty) :
    partitionCumulant (fun I => ∑ π : Finpartition I, ∏ B ∈ π.parts, C B) S = C S := by
  obtain ⟨i, hi⟩ := hS
  exact partitionCumulant_of_recursion (fun I => ∑ π : Finpartition I, ∏ B ∈ π.parts, C B)
    (SetPartition.BlockFamilies.sum_partitionProducts_empty C) C i (fun _ h => sum_products_at_root C h) hi

/-- A joint cumulant vanishes when its moments factor across two occupied groups. -/
theorem partitionCumulant_of_independent_groups (A : Finset ι) (f g : Finset ι → ℝ) {S : Finset ι}
    (hf : f ∅ = 1) (hg : g ∅ = 1) (hA : (S ∩ A).Nonempty) (hA' : (S \ A).Nonempty) :
    partitionCumulant (fun B => f (B ∩ A) * g (B \ A)) S = 0 := by
  obtain ⟨i, hi⟩ := hA; obtain ⟨j, hj⟩ := hA'
  let m := fun B => f (B ∩ A) * g (B \ A)
  let c := fun B => if B ⊆ A then partitionCumulant f B else 0
  have h0 : m ∅ = 1 := by simp [m, hf, hg]
  have hrec (V : Finset ι) (hiV : i ∈ V) : m V = ∑ B ∈ subsetsContaining i V, c B * m (V \ B) := by
    have hfilter : (subsetsContaining i V).filter (· ⊆ A) = subsetsContaining i (V ∩ A) := by
      ext B; simp only [subsetsContaining, mem_filter, mem_powerset, subset_inter_iff]; tauto
    simp only [c, m, ite_mul, zero_mul, ← sum_filter, hfilter]
    rw [moment_eq_sum_partitionCumulant f hf (mem_inter.2 ⟨hiV, (mem_inter.1 hi).2⟩), sum_mul]
    refine sum_congr rfl fun B hB => ?_
    have hBA : B ⊆ A := (mem_powerset.1 (mem_filter.1 hB).1).trans inter_subset_right
    rw [sdiff_inter_right_comm, sdiff_sdiff_left, sup_eq_right.mpr hBA, mul_assoc]
  exact (partitionCumulant_of_recursion m h0 c i hrec (mem_inter.1 hi).1).trans
    (if_neg (fun h : S ⊆ A => (mem_sdiff.1 hj).2 (h (mem_sdiff.1 hj).1)))

end SetPartitions
section Orderings
variable {ι : Type} [DecidableEq ι]
def orderings (T : Finset ι) : Finset (List ι) := (T.val.lists).toFinset
private lemma mem_orderings {T : Finset ι} {l : List ι} : l ∈ orderings T ↔ T.val = ↑l := by
  simp [orderings, Multiset.mem_lists_iff]
private lemma cons_mem_orderings {T : Finset ι} {j : ι} {l : List ι} :
    j :: l ∈ orderings T ↔ j ∈ T ∧ l ∈ orderings (T.erase j) := by
  rw [mem_orderings, mem_orderings, ← Multiset.cons_coe, ← Finset.mem_val, Finset.erase_val]
  exact ⟨fun h => by rw [h]; simp, fun h => by rw [← h.2, Multiset.cons_erase h.1]⟩
private lemma sum_orderings {T : Finset ι} (hT : T.Nonempty) (g : List ι → ℝ) :
    ∑ l ∈ orderings T, g l = ∑ j ∈ T, ∑ l ∈ orderings (T.erase j), g (j :: l) := by
  rw [Finset.sum_sigma']; symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2)
    (fun _ hx => cons_mem_orderings.2 (mem_sigma.1 hx)) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨j, l⟩ _ ⟨j', l'⟩ _ h; obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  · intro l hl
    cases l with
    | nil => exact (hT.ne_empty (Finset.val_eq_zero.1 (mem_orderings.mp hl))).elim
    | cons j l => exact ⟨⟨j, l⟩, mem_sigma.2 (cons_mem_orderings.1 hl), rfl⟩
/-- Prepending zero identifies a list ordering the complement with a permutation fixing zero. -/
theorem sum_perm_fixing_zero {m : ℕ} (g : List (Fin (m + 1)) → ℝ) :
    ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0),
    g (List.ofFn fun c : Fin m => σ c.succ) = ∑ l ∈ orderings (Finset.univ.erase (0 : Fin (m + 1))), g l := by
  have mem (l : List (Fin (m + 1))) :
      l ∈ orderings (univ.erase 0) ↔ univ.val = (↑(0 :: l) : Multiset (Fin (m + 1))) := by
    rw [← mem_orderings, cons_mem_orderings]; simp
  refine Finset.sum_bij (fun σ _ => List.ofFn fun c : Fin m => σ c.succ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ hσ; rw [mem]
    have h := Multiset.map_univ_val_equiv σ
    rw [Fin.univ_val_map, List.ofFn_succ, (mem_filter.1 hσ).2] at h; exact h.symm
  · intro σ hσ τ hτ e
    have he : List.ofFn σ = List.ofFn τ := by
      simp only [List.ofFn_succ, (mem_filter.1 hσ).2, (mem_filter.1 hτ).2, e]
    exact Equiv.ext (congrFun (List.ofFn_injective he))
  · intro l hl; have h := (mem l).1 hl
    have len : (0 :: l).length = m + 1 := by simpa using congrArg Multiset.card h.symm
    let f := fun i : Fin (m + 1) => (0 :: l).get (Fin.cast len.symm i)
    have he : List.ofFn f = 0 :: l := (List.ofFn_congr len _).symm.trans (List.ofFn_get _)
    have hf : Function.Bijective f := by
      rw [Multiset.bijective_iff_map_univ_eq_univ, Fin.univ_val_map, he]; exact h.symm
    rw [List.ofFn_succ, List.cons.injEq] at he
    exact ⟨Equiv.ofBijective f hf, mem_filter.2 ⟨mem_univ _, he.1⟩, he.2⟩
end Orderings

section TraceRecursion
variable {ι σ A : Type} [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable (c : ℝ) (Q : ι → Matrix σ σ ℝ)
def orderedTraceSum (P : Matrix σ σ ℝ) (T : Finset ι) : ℝ := c * ∑ l ∈ orderings T, (P * (l.map Q).prod).trace
private lemma orderedTraceSum_empty (P : Matrix σ σ ℝ) : orderedTraceSum c Q P (∅ : Finset ι) = c * P.trace := by
  have : orderings (∅ : Finset ι) = {[]} := by ext l; simp [mem_orderings, eq_comm]
  simp [orderedTraceSum, this]
private lemma orderedTraceSum_rec {T : Finset ι} (hT : T.Nonempty) (P : Matrix σ σ ℝ) :
    orderedTraceSum c Q P T = ∑ j ∈ T, orderedTraceSum c Q (P * Q j) (T.erase j) := by
  rw [orderedTraceSum, sum_orderings hT, Finset.mul_sum]; simp [orderedTraceSum, mul_assoc]
variable (M : Finset ι → ℝ) (H : A → Finset ι → ℝ)
  (embed : A → Matrix σ σ ℝ) (advance : A → ι → A) (hnext : ∀ a j, embed (advance a j) = embed a * Q j)
  (hstep : ∀ a S, H a S = c * (embed a).trace * M S + ∑ j ∈ S, H (advance a j) (S.erase j))

include hnext hstep in
private theorem expand (S : Finset ι) (P : A) :
    H P S = ∑ T ∈ S.powerset, orderedTraceSum c Q (embed P) T * M (S \ T) := by
  induction S using Finset.strongInduction generalizing P with
  | H S ih =>
    rw [hstep P S, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S), orderedTraceSum_empty, sdiff_empty]
    congr 1
    have h1 (j) (hj : j ∈ S) : H (advance P j) (S.erase j) = ∑ T ∈ (S.erase j).powerset,
      orderedTraceSum c Q (embed (advance P j)) T * M ((S.erase j) \ T) := ih _ (Finset.erase_ssubset hj) _
    rw [Finset.sum_congr (s₁ := S) rfl h1]
    have h2 (T) (hT : T ∈ S.powerset.erase ∅) : orderedTraceSum c Q (embed P) T * M (S \ T) =
        ∑ j ∈ T, orderedTraceSum c Q (embed (advance P j)) (T.erase j) * M (S \ T) := by
      rw [orderedTraceSum_rec c Q (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT)), Finset.sum_mul]
      simp only [hnext]
    rw [Finset.sum_congr (s₁ := S.powerset.erase ∅) rfl h2]
    have mark (T : Finset ι) (j : ι) : T ∈ S.powerset.erase ∅ ∧ j ∈ T ↔ T ∈ subsetsContaining j S ∧ j ∈ S := by
      simp only [mem_erase, subsetsContaining, mem_filter, mem_powerset]
      exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.2 h.2⟩, fun h =>
        ⟨⟨(show T.Nonempty from ⟨j, h.1.2⟩).ne_empty, h.1.1⟩, h.1.2⟩⟩
    rw [sum_comm' mark]; refine sum_congr rfl fun j hj => ?_
    exact (sum_subsetsContaining_erase hj (fun T B => orderedTraceSum c Q (embed (advance P j)) T * M B)).symm

include hnext hstep in
/-- A distinguished factor can close its cycle, or join one of the remaining factors.
The joint cumulant is the sum over all orders in which it joins them. -/
theorem cumulant_eq_orderedTrace (h0 : M ∅ = 1) (i : ι) (a : A) (hmark : ∀ S, i ∈ S → M S = H a (S.erase i))
    {S : Finset ι} (hi : i ∈ S) : (∑ π : Finpartition S, (-1 : ℝ) ^ (π.parts.card - 1) *
    ((π.parts.card - 1).factorial : ℝ) * ∏ j ∈ π.parts, M j) = orderedTraceSum c Q (embed a) (S.erase i) := by
  rw [sum_finpartition_eq_sum_setPartitions S (fun P => (-1 : ℝ) ^ (P.card - 1) *
    ((P.card - 1).factorial : ℝ) * ∏ j ∈ P, M j)]
  refine partitionCumulant_of_recursion M h0 (fun T => orderedTraceSum c Q (embed a) (T.erase i)) i ?_ hi
  intro S hi
  rw [hmark S hi, expand (c := c) (Q := Q) (M := M) (H := H) (embed := embed) (advance := advance) (hnext := hnext) (hstep := hstep)]
  exact (sum_subsetsContaining_erase hi (fun T B => orderedTraceSum c Q (embed a) T * M B)).symm
end TraceRecursion

variable {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} in
theorem orderedTraceSum_univ_erase_zero (c : ℝ) (R : Fin (m + 1) → Matrix τ τ ℝ) : orderedTraceSum c R (R 0)
    (Finset.univ.erase 0) = c * ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0),
    ((List.ofFn fun j => R (σ j)).prod).trace := by
  rw [orderedTraceSum, ← sum_perm_fixing_zero (fun l => (R 0 * (l.map R).prod).trace)]
  congr 1; refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [List.ofFn_succ, List.prod_cons, ((Finset.mem_filter.1 hσ).2 : σ 0 = 0), List.map_ofFn]; rfl

variable {R ι : Type*} [CommRing R] [Algebra ℝ R] [DecidableEq ι] in
theorem derivation_prod (D : Derivation ℝ R R) (S : Finset ι) (f : ι → R) :
    D (∏ i ∈ S, f i) = ∑ i ∈ S, D (f i) * ∏ j ∈ S.erase i, f j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, D.leibniz, smul_eq_mul, smul_eq_mul, ih, add_comm, mul_comm _ (D (f a)),
      Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.erase_insert_of_ne (show a ≠ j from fun h => ha (h ▸ hj)),
      Finset.prod_insert (fun h => ha (mem_of_mem_erase h)), mul_left_comm]

end YangMills.Construction.Cumulants.OrderedPartitionRecursion
end
