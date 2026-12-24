import YangMills.Lattice.Coordinates.PeriodicLattices
import YangMills.Lattice.GaugeGroup.SpecialUnitaryTwo
universe u
noncomputable section
namespace YangMills.Construction.Conventions
def IsAdmissibleBlockingFactor (L : ℕ) : Prop := Odd L ∧ 13 ≤ L
theorem IsAdmissibleBlockingFactor.two_le {L : ℕ} (h : IsAdmissibleBlockingFactor L) : 2 ≤ L :=
  (by decide : 2 ≤ 13).trans h.2

theorem IsAdmissibleBlockingFactor.pos {L : ℕ} (h : IsAdmissibleBlockingFactor L) : 0 < L :=
  (by decide : 0 < 2).trans_le h.two_le
structure StandingParameters where
  L : ℕ
  isAdmissible : IsAdmissibleBlockingFactor L
  K : ℕ+
  m : ℕ+
namespace StandingParameters
abbrev gaugeGroup : Submonoid Matrices.ComplexMatrix2 := Matrices.ComplexMatrix2.specialUnitary
def side (p : StandingParameters) : ℝ := PeriodicLattice.torusSide p.L p.m
abbrev Torus (p : StandingParameters) : Type := PeriodicLattice.FourTorus p.L p.m
end StandingParameters
end YangMills.Construction.Conventions
end
