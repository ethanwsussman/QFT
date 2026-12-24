import YangMills.Gibbs.Coordinates.PeriodicIndexSetsOperatorsAndSymbols
import YangMills.Expansion.Towers.BlocksStraightPathsContoursAndPivotBondsOfATowerProof
namespace YangMills.Construction.Tower.SideVertexSmoothingBound
open scoped Classical
variable {L m k i : ℕ}
theorem block_volume_cancel {L : ℕ} (hL : 0 < L) : (L : ℝ) ^ 4 * (L : ℝ) ^ (-4 : ℤ) = 1 := by
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast hL.ne'))

noncomputable def blockMajorant (L m k i : ℕ) (y : Vertex L m k (i + 1)) (p : Vertex L m k i) : ℝ :=
  open Classical in
  if p ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y then
    (L : ℝ) ^ (-4 : ℤ) else 0
theorem blockMajorant_row [Fintype (Vertex L m k i)] (hL : 0 < L)
    (P : RefinedBlocksPartition L m k 1 (i + 1)) (y : Vertex L m k (i + 1)) : ∑ p, blockMajorant L m k i y p = 1 := by
  unfold blockMajorant
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Set.filter_mem_univ_eq_toFinset,
    ← Set.ncard_eq_toFinset_card']
  have hcard : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y).ncard = L ^ 4 :=
    (PeriodicLattice.ncard_vertices_in_subtype (P.subset_sublattice y)).trans (P.ncard_eq y)
  rw [hcard, Nat.cast_pow, block_volume_cancel hL]
theorem blockMajorant_column [Fintype (Vertex L m k (i + 1))] (P : RefinedBlocksPartition L m k 1 (i + 1))
    (p : Vertex L m k i) : ∑ y, blockMajorant L m k i y p = (L : ℝ) ^ (-4 : ℤ) := by
  obtain ⟨y₀, hy₀, huniq⟩ := P.existsUnique_mem p
  unfold blockMajorant; rw [Fintype.sum_eq_single y₀]
  · exact if_pos (show p ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k i) y₀ from hy₀)
  · exact fun y hy => if_neg (show p ∉ PeriodicLattice.sitesInBlock
      (PeriodicLattice.levelDepth k i) y from fun h => hy (huniq y h))
end YangMills.Construction.Tower.SideVertexSmoothingBound
