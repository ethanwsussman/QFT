import YangMills.Polymers.Contours.ParametersOfARenormalizationStep
import YangMills.Polymers.Contours.TheExpansionReturns
import YangMills.Polymers.Observables.ChainStatesAndDensities
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.WeightedResponses
def HoldsAtAdmissibleParameters (P : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : RenormalizationStepParameters.ChainParameters → ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ T : RenormalizationStepParameters.ParameterAssignment, T.coupling = a → T.side = L → T.Admissible → T.rt ≤ rt₀ T.toChainParameters →
      ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → StepReturn.ExpansionReturnsAt (T.stepParameters y) →
        (∀ β : ℝ, y ≤ β → TorusLumps.HasExpansion (T.stepParameters y) 0 β (TorusLumps.wilsonWeight β)) → P T y
def plaquetteBarycenterAt (L k m : ℕ) (p : TorusFields.TorusPlaquette (fineSide L k (2 * L ^ m))) :
    PeriodicLattice.FourTorus L m :=
  TorusMetric.torusProj (PeriodicLattice.torusSide L m) fun i =>
    (((p.1 i).val : ℝ) + (if i = p.2.1 then 1 / 2 else 0) + (if i = p.2.2 then 1 / 2 else 0)) / (L : ℝ) ^ k
def testWeight (L k m : ℕ) (f : PeriodicLattice.FourTorus L m → ℝ) : PlaquetteWeight (fineSide L k (2 * L ^ m)) :=
  fun p => f (plaquetteBarycenterAt L k m p)
end YangMills.Construction.WeightedResponses
end
