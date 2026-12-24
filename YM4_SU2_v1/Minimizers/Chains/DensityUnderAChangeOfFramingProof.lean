import YangMills.Minimizers.Chains.SitesOfAPatch
import YangMills.Minimizers.Defects.TreeGaugeOfAField
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages.GaugeChange
open LatticeFractionalIntegration LevelRecursion
-- Units
theorem normSubOne_mul_le (a b : UnitQuaternion) : normSubOne (a * b) ≤ normSubOne a + normSubOne b := by apply BlockAverages.norm_coe_mul_sub_one_le
theorem normSubOne_inv (a : UnitQuaternion) : normSubOne a⁻¹ = normSubOne a := norm_coe_inv_sub_one a
theorem normSubOne_conj (a b : UnitQuaternion) : normSubOne (a * b * a⁻¹) = normSubOne b := norm_coe_conj_sub_one a b
section Paths
variable {j : ℕ}
theorem length_axisPath_le {L : ℕ} {h : Lattice4} (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) :
    ((axisPath h π).length : ℝ) ≤ 2 * L := by
  have hl := LatticePaths.length_axisPath_le_of_mem_centredCube hh π
  exact_mod_cast (show (axisPath h π).length ≤ 2 * L by omega)
theorem normSubOne_axisPath_discrepancy_le (T R : F.GaugeField j) (y : F.Site (j + 1)) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ a ∈ centredCube F.blockSide, ∀ k, a + basisVector k ∈ centredCube F.blockSide →
    normSubOne (T (refineSite y + siteOfCoords j a) k * (R (refineSite y + siteOfCoords j a) k)⁻¹) ≤ t)
    {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : normSubOne (pathHolonomy T
    (refineSite y) (axisPath h π) * (pathHolonomy R (refineSite y) (axisPath h π))⁻¹) ≤ 2 * F.blockSide * t := by
  have hp := LatticePaths.allAlong_axisPath_in_centredCube hh π
  have key := ChartCoordinates.pathHolonomy_comparison_of_offset_edges T R (refineSite y) (refineSite y)
    (P := fun a => a ∈ centredCube F.blockSide) (ε := t)
    (fun a k ha hb => by simpa only [normSubOne, GaugeFixing.norm_mul_inv_sub_one] using ht a ha k hb) _ _ hp
  rw [ChartCoordinates.add_siteOfCoords_zero] at key
  rw [normSubOne, GaugeFixing.norm_mul_inv_sub_one]
  exact key.trans (mul_le_mul_of_nonneg_right (length_axisPath_le hh π) ht0)
theorem normSubOne_axisPath_of_bonds (hodd : Odd F.blockSide) {S : Finset F.Cell}
    (hj : j + 1 ≤ F.top) (T R : F.GaugeField j) {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells S (j + 1))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ∀ b ∈ innerBonds S j, normSubOne (T b.1 b.2 * (R b.1 b.2)⁻¹) ≤ t)
    {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : normSubOne (pathHolonomy T
    (refineSite y) (axisPath h π) * (pathHolonomy R (refineSite y) (axisPath h π))⁻¹) ≤ 2 * F.blockSide * t := by
  refine normSubOne_axisPath_discrepancy_le T R y ht0 (@fun a ha k hk => ?_) hh π
  have hmem := refineSite_add_mem_sitesOfCells_of_pos hodd.pos hj hy ha
  have hnext := refineSite_add_mem_sitesOfCells_of_pos hodd.pos hj hy hk
  rw [siteOfCoords_add, ← add_assoc, ← unitStep_eq] at hnext
  exact ht (_, k) (ChartCoordinates.mem_innerBonds hmem hnext)
theorem norm_relativePathAverage_sub_one_le (hodd : Odd F.blockSide) (T R : F.GaugeField j)
    (y : F.Site (j + 1)) {δ : ℝ} (hδ : ∀ h ∈ centredCube F.blockSide, ∀ π : Equiv.Perm (Fin 4), normSubOne
    (pathHolonomy T (refineSite y) (axisPath h π) * (pathHolonomy R (refineSite y) (axisPath h π))⁻¹) ≤ δ) :
    ‖relativePathAverage T R y - 1‖ ≤ δ := NearBlockMean.norm_mean_sub_const_le hodd _ _ hδ
end Paths

section Blocks
variable {j : ℕ}
noncomputable def blockQuarticRoot (g : F.Site j × Fin 4 → ℝ) (y : F.Site (j + 1)) : ℝ :=
  finsetLpNorm 4 (blockBondPairs F.blockSide) (fun q => g (refineSite y + siteOfCoords j q.1, q.2))
theorem blockQuarticRoot_nonneg (g : F.Site j × Fin 4 → ℝ) (y : F.Site (j + 1)) : 0 ≤ blockQuarticRoot g y :=
  finsetLpNorm_nonneg _ _ _
theorem le_blockQuarticRoot (g : F.Site j × Fin 4 → ℝ) (y : F.Site (j + 1)) {a : Lattice4}
    {k : Fin 4} (ha : a ∈ centredCube F.blockSide) (hk : a + basisVector k ∈ centredCube F.blockSide) :
    g (refineSite y + siteOfCoords j a, k) ≤ blockQuarticRoot g y := by
  have hm : (a, k) ∈ blockBondPairs F.blockSide := by
    rw [blockBondPairs, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨ha, Finset.mem_univ k⟩, hk⟩
  let f (q : Lattice4 × Fin 4) := g (refineSite y + siteOfCoords j q.1, q.2)
  exact (le_abs_self (f (a, k))).trans (ComplexCells.abs_le_finsetLpNorm (by decide : 1 ≤ 4) f hm)
theorem sum_blockQuarticRoot_le (D : Finset F.Cell) (hodd : Odd F.blockSide) (hj : j < F.top) (g : F.Site j × Fin 4 →
    ℝ) : ∑ x ∈ sitesOfCells D (j + 1), blockQuarticRoot g x ^ 4 ≤ ∑ b ∈ innerBonds D j, g b ^ 4 := by
  simp only [blockQuarticRoot, finsetLpNorm_pow (by decide : 0 < (4 : ℕ)),
    Even.pow_abs (show Even (4 : ℕ) from ⟨2, rfl⟩)]
  exact sum_blockBondPairs_le hj hodd (fun b => g b ^ 4) (fun _ => by positivity)
theorem sum_add_pow_four_le {ι : Type} (s : Finset ι) (f g : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i ∈ s, f i ^ 4 ≤ A ^ 4) (hg : ∑ i ∈ s, g i ^ 4 ≤ B ^ 4) : ∑ i ∈ s, (f i + g i) ^ 4 ≤ (A + B) ^ 4 := by
  have four (u : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) : (∑ i ∈ s, u i ^ 4 ≤ C ^ 4) ↔ finsetLpNorm 4 s u ≤ C := by
    rw [← pow_le_pow_iff_left₀ (finsetLpNorm_nonneg _ _ _) hC (by decide : (4 : ℕ) ≠ 0),
      finsetLpNorm_pow (by decide : 0 < (4 : ℕ))]
    simp only [Even.pow_abs (show Even (4 : ℕ) from ⟨2, rfl⟩)]
  exact (four _ (add_nonneg hA hB)).mpr ((finsetLpNorm_add_le (by decide) s f g).trans
    (add_le_add ((four _ hA).mp hf) ((four _ hB).mp hg)))
end Blocks
-- Masses
theorem zero_mem_centredCube {M : ℕ} (hM : 0 < M) : (0 : Lattice4) ∈ centredCube M :=
  YangMills.Construction.BlockAverages.centredCube_origin hM
-- Sizes
end YangMills.Construction.BlockAverages.GaugeChange

namespace YangMills.Construction.BlockAverages.GaugeChangeDensity
theorem norm_im_le_norm (q : ℍ[ℝ]) : ‖q.im‖ ≤ ‖q‖ := by
  simpa only [← pureComponent_eq_im] using! norm_pureComponent_le q
theorem enclosingCell_baseSite (hL : Odd F.blockSide) {l : ℕ} (hl : l ≤ F.top) (y : F.Site l) :
    enclosingCell (baseSite y) = enclosingCell y := by
  obtain ⟨o, ho, h⟩ := ReferenceBounds.baseSite_offset_from_enclosingCell hL hl y
  rw [h]; exact BlockLines.enclosingCell_cellCentre_add hL (enclosingCell y) o (by simpa using ho)
theorem enclosingCell_cellCentre (hL : Odd F.blockSide) (j : ℕ) (z : F.Cell) :
    enclosingCell (cellCentre j z : F.Site j) = z := by
  have h := BlockLines.enclosingCell_cellCentre_add hL (j := j) z 0 (centredCube_origin (Nat.pow_pos hL.pos))
  rwa [GaugeFixing.siteOfCoords_zero, add_zero] at h
end YangMills.Construction.BlockAverages.GaugeChangeDensity
