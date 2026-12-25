import Solution.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts  import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  set_option autoImplicit false
section  variable [YangMills.GaugeGroups.GaugeGroup]  open MeasureTheory  noncomputable section  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)
structure ChessboardSetup extends Conventions.StandingParameters where
  β : ℝ
  beta_pos : 0 < β
namespace ChessboardSetup  variable (D : ChessboardSetup)
def mesh : ℝ := PeriodicLattice.meshSize D.L (D.K : ℕ)
def withExponent (n : ℕ+) : ChessboardSetup := ⟨⟨D.L, D.isAdmissible, D.K, n⟩, D.β, D.beta_pos⟩
abbrev gridPoints : AddSubgroup AmbientSpace := InfiniteLattice.latticeSubgroup D.mesh
abbrev GaugeField : Type := InfiniteLattice.GaugeField D.mesh
abbrev Link : Type := InfiniteLattice.Link D.mesh
abbrev Plaquette : Type := InfiniteLattice.ElementaryPlaquette D.mesh
def proj : AmbientSpace → D.Torus := TorusMetric.torusProj (PeriodicLattice.torusSide D.L D.m)
end ChessboardSetup  end YangMills.Construction.ChessboardTori  end  end  noncomputable section  open MeasureTheory  namespace YangMills.Construction.SeparatedMoments
def fineConstant (L : ℕ) (A b R : ℝ) (n : ℕ) (d : ℝ) : ℝ := 10 * 2 ^ 53 * (L : ℝ) ^ 5 * A * Real.exp (b + b ^ ((20 : ℝ) / 19)) * (1 + R) ^ 4 * ((n : ℝ) / d) ^ 5
def IsMaximalScalePower (L : ℕ) (d l : ℝ) : Prop := (∃ j : ℤ, l = (L : ℝ) ^ j) ∧ l ≤ d / 8 ∧ d / 8 < L * l
