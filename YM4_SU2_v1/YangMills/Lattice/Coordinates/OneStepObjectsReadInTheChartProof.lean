import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.SiteAndBlockCoordinates
namespace YangMills.Construction.PeriodicLattice.ChartInvariance
section Coordinates
variable {L m : ℕ} {j j' : ℤ}
theorem coe_toSublattice (hL : 0 < L) (y : Site L m j) (h : j ≤ j') :
    ((y.toSublattice j' : Site L m j') : FourTorus L m) = y :=
  RefinedBlockCoordinatesProof.coe_toSublattice y (sublattice_mono hL m h y.2)
end Coordinates
structure RefinementData (L m : ℕ) (j j' : ℤ) : Prop where
  thirteen_le : 13 ≤ L
  odd : Odd L
  level_bound : -(m : ℤ) ≤ j
  succ_eq : j' = j + (1 : ℕ)
namespace RefinementData
variable {L m : ℕ} {j j' : ℤ} (D : RefinementData L m j j')
include D
theorem L_pos : 0 < L := by
  have := D.thirteen_le; omega
theorem level_le : j ≤ j' := by
  rw [D.succ_eq]; push_cast; omega
theorem toSublattice_unitStep (ν : Fin 4) : (unitStep L m j ν).toSublattice j' = L • unitStep L m j' ν := by
  apply Subtype.ext; rw [coe_toSublattice D.L_pos _ D.level_le, ← natCast_zsmul]
  change pointOnAxis L m ν (meshSize L j) = (L : ℤ) • pointOnAxis L m ν (meshSize L j')
  rw [zsmul_pointOnAxis, Int.cast_natCast, D.succ_eq,
    RefinedBlockCoordinatesProof.meshSize_eq_pow_mul D.L_pos j 1, pow_one]
theorem target_toSublattice (c : Bond L m j) (ν : Fin 4) (hν : c.target - c.source = unitStep L m j ν) :
    c.target.toSublattice j' = c.source.toSublattice j' + L • unitStep L m j' ν := by
  apply Subtype.ext
  have hh : (c.target : FourTorus L m) = c.source + (unitStep L m j ν : Site L m j) := hν ▸ (by simp)
  rw [AddSubgroup.coe_add, coe_toSublattice D.L_pos _ D.level_le, coe_toSublattice D.L_pos _ D.level_le, hh,
    ← D.toSublattice_unitStep ν, coe_toSublattice D.L_pos _ D.level_le]
theorem shiftAcross_eq (c : Bond L m j) (ν : Fin 4) (hν : c.target - c.source = unitStep L m j ν)
    (x : Site L m j') : shiftAcross c x = x + L • unitStep L m j' ν := by
  rw [shiftAcross, hν, D.toSublattice_unitStep]
end RefinementData
section Grid
variable {L m : ℕ} {j j' : ℤ}
theorem RefinementData.two_mul_centreToFaceSteps (D : RefinementData L m j j') :
    2 * centreToFaceSteps L = (L : ℤ) - 1 := by
  obtain ⟨a, rfl⟩ := D.odd; unfold centreToFaceSteps
  push_cast; omega
end Grid
end YangMills.Construction.PeriodicLattice.ChartInvariance
