import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
import YangMills.Lattice.Coordinates.WilsonGibbsMeasure

namespace YangMills.Construction.SeparatedSequences.BaseParameters
open Set PeriodicLattice

theorem site_finite {L : ℕ} (hL : 0 < L) (m : ℕ) (j : ℤ) : Finite (Site L m j) := by
  -- Enlarge to a nonnegative level, where every coordinate is torsion of bounded order.
  let k := j.natAbs; let N := 2 * L ^ (m + k)
  have hN : 0 < N := by unfold N; positivity
  have hper : torusSide L m = (N : ℝ) * meshSize L k := by
    rw [AxialReversal.torusSide_eq_mul_meshSize hL (k : ℤ), ← Nat.cast_add, zpow_natCast]
    simp only [N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hfinite := Set.Finite.pi' (κ := fun _ : Fin 4 => AddCircle (torusSide L m))
    fun _ => AddCircle.finite_torsion (torusSide L m) hN
  refine Set.Finite.to_subtype (hfinite.subset (t := (sublattice L m j : Set (FourTorus L m))) ?_)
  intro x hx μ
  obtain ⟨n, hn⟩ := sublattice_mono hL m (show j ≤ (k : ℤ) by unfold k; omega) hx
  change N • x μ = 0; rw [hn μ, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
  exact ⟨n μ, by rw [zsmul_eq_mul, hper, mul_left_comm]⟩
end YangMills.Construction.SeparatedSequences.BaseParameters
