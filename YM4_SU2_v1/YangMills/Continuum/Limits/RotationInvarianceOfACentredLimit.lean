import YangMills.Gibbs.ContinuumLimitsOfLatticeApproximationsDefs
import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
import YangMills.Continuum.Symmetry.TwoPointFunctionDecidesRotationInvariance
namespace YangMills.Construction.LimitSequences.CenteredLimitRotation
open EuclideanFunctionals
theorem actFn_ofOrthogonalMatrix {α : Type*} (Rm : Orthogonal.orthogonalGroupFour) (f : R4 → α) :
    (EuclidMotion.ofOrthogonalMatrix Rm).actFn f = Orthogonal.orthogonalAct Rm f := funext fun x => by
  rw [EuclidMotion.actFn, ← map_inv, EuclidMotion.ofOrthogonalMatrix_apply]; rfl
def Claim : Prop := ∀ (M : ReflectionPositivity.AxisMirror.MirrorData)
    (T : LimitConventions.ApproxTriple M.L) (S : EuclideanFunctionals.ConnFamily) (τ : SeparatedTuples.TupleFunctional),
    τ.toFun = EuclideanFunctionals.centeredFn S → τ.IsAdmissiblyContinuous →
    LimitConventions.ApproxTriple.IsReflPos T → LimitConventions.ApproxTriple.ConvergesTo T τ →
    ∀ (c : EuclideanFunctionals.SharpScale) (C : ℕ → ℝ → ℝ → ℝ),
    EuclideanFunctionals.HasClusterBounds S c C → PairFunctions.HasVanishingAxialPair (S.fn 2 le_rfl) →
    (∀ σ : EuclidFunctionalWithRecon c S, σ.ConeCondition → ∃ p A a, InsertionBoundHolds σ p A a) →
      EuclideanFunctionals.TwoPointRotationCriterion.OrthogonalInvariantConnected S
end YangMills.Construction.LimitSequences.CenteredLimitRotation
