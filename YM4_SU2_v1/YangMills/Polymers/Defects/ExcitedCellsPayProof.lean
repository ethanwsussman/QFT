import YangMills.Minimizers.Chains.MeansOfAPotential
import YangMills.Polymers.Defects.BlocksOfTheLevels
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours.CutActionLevels
open BlockAverages
theorem sitesBelow_self {j : ℕ} (x : F.Site j) : sitesBelow j x = {x} := by
  simp only [sitesBelow, Nat.sub_self, pow_zero, PotentialMeans.centredCube_one, Finset.image_singleton, Finset.singleton_inj]
  simpa using (siteOfCoords_siteCoords x)
theorem cutBelow_self {j : ℕ} (X : Finset (F.Site j)) : cutBelow j X = X := by
  ext x; simp [cutBelow, sitesBelow_self]
end YangMills.Construction.LumpContours.CutActionLevels

namespace YangMills.Construction.HoleSavings
open BlockAverages hiding cellBall
open LumpContours
namespace ExcitedCells
theorem contourFit_nonneg (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth)
    (W : F.GaugeField F.depth) (V : F.GaugeField F.top) (c : F.Cell × Fin 4) : 0 ≤ contourFit J₀ h b W V c := by
  unfold contourFit
  have h1 := BlockAverages.quaternion_re_le_norm (contourMean J₀ h b W c * ((V c.1 c.2)⁻¹ : UnitQuaternion))
  rw [norm_mul, BlockAverages.norm_coe_unitQuaternion, mul_one] at h1; linarith
end ExcitedCells
theorem cutBelow_trans {i : ℕ} (hL : Odd F.blockSide) (hi : i ≤ F.depth)
    {Y : Finset (F.Site F.depth)} {B : Finset F.Cell} (h : Y ⊆ cutBelow F.depth B) :
    cutBelow i Y ⊆ cutBelow i B := fun {z} hz => by
  obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp (h hx)
  exact Finset.mem_biUnion.mpr ⟨v, hv, BlockLevels.sitesBelow_trans hi (Nat.le_succ _) le_rfl hL v hxv hzx⟩
theorem plaquetteEnergy_nonneg {U : F.GaugeField 0} (p : F.Site 0 × Fin 4 × Fin 4) : 0 ≤ plaquetteEnergy U p :=
  _root_.YangMills.Construction.LumpContours.CutAction.plaquetteEnergy_nonneg U p
theorem cutChainEnergy_add_top_le_energyOver {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ}
    {D : HoleData F g a s θ J₀} {Y : Finset (F.Site F.depth)} {X B : Finset F.Cell} (ha : 0 ≤ a)
    (hL : Odd F.blockSide) (hY : Y ⊆ D.chainSites) (hYB : Y ⊆ cutBelow F.depth B) (hXS : X ⊆ D.cells)
    (hXB : X ⊆ B) : cutChainEnergy a F.depth Y D.chain + a * ∑ c ∈ cutBonds X, D.topBondFit c ≤ D.energyOver B := by
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha)) (mul_le_mul_of_nonneg_left ?_ ha)
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => plaquetteEnergy_nonneg p
    exact Finset.mem_filter.mpr ⟨BlockLevels.cutPlaquettes_mono (BlockLevels.cutBelow_mono _ hY) hp, p.1, by simp [plaquetteCorners],
      cutBelow_trans hL (Nat.zero_le _) hYB (mem_cutPlaquettes.mp hp).1⟩
  · refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_)
      fun c _ _ => BlockLevels.blockFit_nonneg _ _ c
    exact Finset.mem_filter.mpr ⟨BlockLevels.cutBonds_mono (BlockLevels.cutBelow_mono _ hY) hc,
      Or.inl (cutBelow_trans hL (Finset.mem_range.mp hi) hYB (mem_cutBonds.mp hc).1)⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => ExcitedCells.contourFit_nonneg _ _ _ _ _ _
    exact Finset.mem_filter.mpr ⟨BlockLevels.cutBonds_mono hXS hc, Or.inl (hXB (mem_cutBonds.mp hc).1)⟩
theorem energyOn_le_energyOver {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ}
    (D : HoleData F g a s θ J₀) (ha : 0 ≤ a) (hodd : Odd F.blockSide) : (∀ X B : Finset F.Cell,
    X ⊆ D.cells → X ⊆ B → D.energyOn X ≤ D.energyOver B) ∧ ∀ (B : Finset F.Cell) (c : F.Cell × Fin 4), c ∈
    cutBonds D.cells → (c.1 ∈ B ∨ c.1 + unitStep F.top c.2 ∈ B) → a * D.topBondFit c ≤ D.energyOver B := by
  refine ⟨fun X B hXS hXB => ?_, fun B c hc hcB => ?_⟩
  · exact cutChainEnergy_add_top_le_energyOver ha hodd Finset.inter_subset_left
      (Finset.inter_subset_right.trans (BlockLevels.cutBelow_mono F.depth hXB)) hXS hXB
  · unfold HoleData.energyOver
    refine le_add_of_nonneg_of_le (add_nonneg ?_ (mul_nonneg ha ?_)) (mul_le_mul_of_nonneg_left ?_ ha)
    · exact Finset.sum_nonneg fun p _ => plaquetteEnergy_nonneg p
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun c _ => BlockLevels.blockFit_nonneg _ _ c
    exact Finset.single_le_sum (f := D.topBondFit) (fun c _ => ExcitedCells.contourFit_nonneg _ _ _ _ _ c)
      (Finset.mem_filter.mpr ⟨hc, hcB⟩)

open scoped Classical
namespace ExcitedCells
variable {ι : Type} (E : Finset ι) (B : ι → Finset F.Cell) (K : ℕ)
private theorem selected_sum_le {A : Type} [DecidableEq A] (I J : Finset A) (val : A → ℝ) (hval : ∀ e, 0 ≤ val e)
    (hsub : J ⊆ I) (touch : ι → A → Prop) [∀ y, DecidablePred (touch y)] (hoff : ∀ y ∈ E, ∀ e ∈ J, ¬ touch y e)
    (hcount : ∀ e, ∀ [DecidablePred fun y => touch y e], (E.filter fun y => touch y e).card ≤ K) :
    ∑ y ∈ E, ∑ e ∈ I.filter (touch y), val e ≤ K * (∑ e ∈ I, val e - ∑ e ∈ J, val e) := by
  rw [← Finset.sum_sdiff_eq_sub hsub]
  refine BlockLevels.sum_sum_le_mul_sum_of_card_le _ _ _ _ hval K (@fun y hy e he => ?_) ?_
  · obtain ⟨hi, ht⟩ := Finset.mem_filter.mp he; exact Finset.mem_sdiff.mpr ⟨hi, fun hj => hoff y hy e hj ht⟩
  · refine @fun e he => (Finset.card_le_card ?_).trans (hcount e)
    intro y hy; obtain ⟨h, ht⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp ht).2⟩
theorem energyOver_gap {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
    {S : Finset F.Cell} (ha : 0 ≤ a) (hL : Odd F.blockSide) (hsub : S ⊆ D.cells) (hoff : ∀ y ∈ E, Disjoint S (B y))
    (hmult : ∀ i ≤ F.top, ∀ A : Finset (F.Site i), A.card ≤ 4 → ∀ sees : ι → Prop, ∀ [DecidablePred sees],
      (∀ y, sees y → ∃ x ∈ A, x ∈ cutBelow i (B y)) → (E.filter sees).card ≤ K) :
    ∑ y ∈ E, D.energyOver (B y) ≤ K * (D.totalEnergy - D.energyOn S) := by
  let Q := D.chainSites; let Q₁ := Q ∩ cutBelow F.depth S
  have hsub' : Q₁ ⊆ Q := Finset.inter_subset_left
  have hsep {i : ℕ} (hi : i ≤ F.top) {y} (hy : y ∈ E) {x : F.Site i}
      (hx : x ∈ cutBelow i S) (hb : x ∈ cutBelow i (B y)) : False := by
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hb
    have h := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow hi le_rfl hL hxu hxv
    exact Finset.disjoint_left.mp (hoff y hy) hu (h.symm ▸ hv)
  have hbelow {i} (hi : i ≤ F.depth) : cutBelow i Q₁ ⊆ cutBelow i S := cutBelow_trans hL hi Finset.inter_subset_right
  have bonds (i) (hi : i ≤ F.top) (X Y : Finset (F.Site i)) (hY : Y ⊆ X) (hYS : Y ⊆ cutBelow i S)
      (val : F.Site i × Fin 4 → ℝ) (hv : ∀ c, 0 ≤ val c) :=
    selected_sum_le E K (cutBonds X) (cutBonds Y) val hv (BlockLevels.cutBonds_mono hY)
      (fun y c => c.1 ∈ cutBelow i (B y) ∨ c.1 + unitStep i c.2 ∈ cutBelow i (B y))
      (fun _ hy _ hc ht => Or.elim ht (hsep hi hy (hYS (mem_cutBonds.mp hc).1))
        (hsep hi hy (hYS (Finset.mem_filter.mp hc).2)))
      (fun c _ => hmult i hi {c.1, c.1 + unitStep i c.2} (Finset.card_le_two.trans (by decide))
        (fun y => c.1 ∈ cutBelow i (B y) ∨ c.1 + unitStep i c.2 ∈ cutBelow i (B y)) fun _ h =>
        h.elim (fun h => ⟨c.1, by simp, h⟩) (fun h => ⟨c.1 + unitStep i c.2, by simp, h⟩))
  have p0 := selected_sum_le E K (cutPlaquettes (cutBelow 0 Q)) (cutPlaquettes (cutBelow 0 Q₁))
    (plaquetteEnergy (D.chain 0)) (CutAction.plaquetteEnergy_nonneg _)
    (BlockLevels.cutPlaquettes_mono (BlockLevels.cutBelow_mono _ hsub'))
    (fun y p => ∃ x ∈ plaquetteCorners p, x ∈ cutBelow 0 (B y))
    (fun _ hy _ hp ⟨_, hx, hb⟩ => hsep (Nat.zero_le _) hy
      (hbelow (Nat.zero_le _) ((Finset.mem_filter.mp hp).2.2 hx)) hb)
    (fun p _ => hmult 0 (Nat.zero_le _) (plaquetteCorners p) Finset.card_le_four
      (fun y => ∃ x ∈ plaquetteCorners p, x ∈ cutBelow 0 (B y)) fun _ h => h)
  have p1 := Finset.sum_le_sum (s := Finset.range F.depth) fun i hi =>
    bonds (i+1) (Nat.succ_le_succ (Finset.mem_range.mp hi).le) _ _
      (BlockLevels.cutBelow_mono _ hsub') (hbelow (Finset.mem_range.mp hi))
      (blockFit (D.chain i) (D.chain (i+1))) (BlockLevels.blockFit_nonneg _ _)
  have p2 := bonds F.top le_rfl D.cells S hsub (by simp [CutActionLevels.cutBelow_self]) D.topBondFit
    (fun _ => contourFit_nonneg _ _ _ _ _ _)
  simp only [CutActionLevels.cutBelow_self] at p2
  rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_sub_distrib] at p1
  have he : D.chainSites ∩ cutBelow F.depth D.cells = D.chainSites := Finset.inter_eq_left.mpr Finset.sdiff_subset
  simp only [HoleData.energyOver, HoleData.totalEnergy, HoleData.energyOn, he, cutChainEnergy,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [p0, mul_le_mul_of_nonneg_left p1 ha, mul_le_mul_of_nonneg_left p2 ha]
end ExcitedCells
attribute [local irreducible] cellBall
theorem excitedCellsPay : ∀ (F : BlockFrame) (L : ℕ) (g : LumpGrid L) (a s θ C : ℝ) (J₀ : ℕ) (D : HoleData F g a s θ J₀)
    (S₁ : Finset F.Cell), 0 ≤ a → F.blockSide = L → Odd L → S₁ ⊆ D.cells →
    (∀ y ∈ S₁, ∀ z ∈ D.badCells C, 10 < cellSupDist y z) →
    C * s ^ 2 * (D.excitedCells C).card ≤ 10 ^ 4 * (D.totalEnergy - D.energyOn S₁) := by
  intro F L g a s θ C J₀ D S ha hFL hL hsub hdist; subst hFL
  let E := D.excitedCells C
  have h1 : ∀ y ∈ E, C * s ^ 2 ≤ D.energyOver (cellBall y 3) := fun y hy => (Finset.mem_filter.mp hy).2
  have h2 := Finset.sum_le_sum h1; rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h2
  refine h2.trans ((ExcitedCells.energyOver_gap E (fun y => cellBall y 3) (10 ^ 4) D ha hL hsub ?_ ?_).trans_eq ?_)
  · refine @fun y hy => Finset.disjoint_left.mpr fun z hz hb => ?_
    have := hdist z hz y (Finset.mem_union_left _ hy)
    have hd := (LumpContours.mem_cellBall_dist _ _ _).mp hb
    rw [BlockLines.cellSupDist_comm] at hd; omega
  · intro i hi A hA sees _ h
    refine (BlockLevels.card_cells_meeting_cutBelow_le hi hL (E.filter sees) A 3
      (fun y hy => h y (Finset.mem_filter.mp hy).2)).trans ?_
    norm_num; omega
  · norm_num
end YangMills.Construction.HoleSavings
