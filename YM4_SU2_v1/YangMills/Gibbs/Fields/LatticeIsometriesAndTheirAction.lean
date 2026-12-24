import YangMills.Gibbs.Fields.StandingDataAndSigns
open Set
namespace YangMills.Construction.SourcesAndGluing
section Links
variable {L : ℕ}
theorem torusSide_eq_intCast_mul_meshSize (hL : 0 < L) (m K : ℕ) :
    PeriodicLattice.torusSide L m = ((2 * (L : ℤ) ^ (m + K) : ℤ) : ℝ) * PeriodicLattice.meshSize L (K : ℤ) := by
  simp only [PeriodicLattice.torusSide, PeriodicLattice.meshSize, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_natCast, zpow_neg, zpow_natCast, pow_add]
  field_simp
end Links
end YangMills.Construction.SourcesAndGluing

namespace YangMills.Construction.PeriodicExtension
open InfiniteLattice
theorem periodLattice_le {L m K : ℕ} (hL : 0 < L) :
    latticeSubgroup (PeriodicLattice.torusSide L m) ≤ latticeSubgroup (PeriodicLattice.meshSize L (K : ℤ)) := by
  rintro x ⟨k, hk⟩; refine ⟨fun μ => k μ * (2 * (L : ℤ) ^ (m + K)), fun μ => ?_⟩
  rw [hk μ, SourcesAndGluing.torusSide_eq_intCast_mul_meshSize hL m K, Int.cast_mul (k μ), mul_assoc]
end YangMills.Construction.PeriodicExtension
