import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Fields.GaugeFieldsAndStates
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
open MeasureTheory
noncomputable section
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
structure ChessboardSetup extends Conventions.StandingParameters where
  β : ℝ
  beta_pos : 0 < β
namespace ChessboardSetup
variable (D : ChessboardSetup)
def mesh : ℝ := PeriodicLattice.meshSize D.L (D.K : ℕ)
def withExponent (n : ℕ+) : ChessboardSetup := ⟨⟨D.L, D.isAdmissible, D.K, n⟩, D.β, D.beta_pos⟩
abbrev gridPoints : AddSubgroup AmbientSpace := InfiniteLattice.latticeSubgroup D.mesh
abbrev GaugeField : Type := InfiniteLattice.GaugeField D.mesh
abbrev Link : Type := InfiniteLattice.Link D.mesh
abbrev Plaquette : Type := InfiniteLattice.ElementaryPlaquette D.mesh
abbrev PeriodicLink : Type := PeriodicLattice.Bond D.L D.m ((D.K : ℕ) : ℤ)
def proj : AmbientSpace → D.Torus := TorusMetric.torusProj (PeriodicLattice.torusSide D.L D.m)
def projLink (b : D.Link) : D.PeriodicLink := InfiniteLattice.projectLink D.L D.m ((D.K : ℕ) : ℤ) b
def liftField (U : D.PeriodicLink → Matrices.ComplexMatrix2) : D.GaugeField :=
  InfiniteLattice.liftField D.L D.m ((D.K : ℕ) : ℤ) U
def liftedMeasure : Measure D.GaugeField := InfiniteLattice.liftedWilsonMeasure D.L D.m D.K D.β
def liftedExpectation (F : D.GaugeField → ℂ) : ℂ := ∫ U, F U ∂D.liftedMeasure
end ChessboardSetup
end YangMills.Construction.ChessboardTori
end
