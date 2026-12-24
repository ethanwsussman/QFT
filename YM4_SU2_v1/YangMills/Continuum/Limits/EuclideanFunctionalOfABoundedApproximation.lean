import YangMills.Gibbs.ContinuumLimitsOfLatticeApproximationsDefs
import YangMills.Continuum.Schwinger.ReconstructionOfCentredFunctionals
import YangMills.Continuum.Fields.WhatTheCentredFunctionalOfAConnectedLimitSupplies
namespace YangMills.Construction.LimitSequences
open EuclideanFunctionals
def ContinuousLimitWithConeWitness : Prop := ∀ (D : ReflectionPositivity.AxisMirror.MirrorData)
    (T : LimitConventions.ApproxTriple D.L) (S : ConnFamily) (τ : SeparatedTuples.TupleFunctional),
    τ.toFun = centeredFn S → τ.IsAdmissiblyContinuous → LimitConventions.ApproxTriple.IsReflPos T →
    LimitConventions.ApproxTriple.ConvergesTo T τ → CenteredMirrorGram S ∧ ∀ (c : SharpScale) (C : ℕ → ℝ → ℝ → ℝ),
    HasClusterBounds S c C → ∃ e : EuclidFunctionalWithRecon c S, e.clusterConst = C ∧ e.ConeCondition
end YangMills.Construction.LimitSequences
