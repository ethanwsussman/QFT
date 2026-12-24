import YangMills.Response.Model.FiniteReferencePairLowerBound
import YangMills.Response.Model.UniformShortDistanceCumulants
open Filter MeasureTheory Set
namespace YangMills.Construction.TotalDensitySystem
def CouplingConstants (p : TorusLumps.StepParameters) (Bs g : ℝ) : Prop :=
  ∃ C : SystemsWithFiveBounds.LimitConstants, C.Valid ∧
    (∀ (Q : SystemsWithFiveBounds.PairSequence p.side (BoundedPair p Bs g))
      (S : LimitTheorem.CumulantFamily), Q.Defines S → TotalDensitySystem.ShortDistanceMixture S) ∧
    TotalDensities.ShortDistanceLimitNonGaussian ∧
    (∃ mFloor : ℕ, BranchHot.FiniteReferencePairLowerBoundAt p Bs g mFloor) ∧
    ∀ (Q : SystemsWithFiveBounds.PairSequence p.side (BoundedPair p Bs g))
      (S : LimitTheorem.CumulantFamily), Q.Defines S → SystemsWithFiveBounds.ErgodicDecompositionConclusion C S
structure CouplingConditions (p : TorusLumps.StepParameters) (Bs g : ℝ) : Prop where
  flow : FlowAsymptotics p Bs g
  volumeFirstLimits : HasVolumeFirstLimits p Bs g
  constants : CouplingConstants p Bs g
end YangMills.Construction.TotalDensitySystem
