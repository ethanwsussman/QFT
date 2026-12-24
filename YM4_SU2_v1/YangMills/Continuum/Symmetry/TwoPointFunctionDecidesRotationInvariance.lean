import YangMills.Continuum.Fields.WhatTheCentredFunctionalOfAConnectedLimitSupplies
import YangMills.Continuum.Spectrum.ReflectedUpperFromDyadicLimitsProof
import YangMills.Continuum.Schwinger.MotionsAndConcatenation
import YangMills.Continuum.Symmetry.PlaneDataAndRealTuples
import YangMills.Continuum.Symmetry.TopFrequencyOfTheHarmonics
namespace YangMills.Construction.EuclideanFunctionals.TwoPointTopFrequency
def Holds : Prop := ∀ (m : SharpScale) (S : ConnFamily) (d : PlaneDataWithAperture m S),
    LimitSequences.CenteredMirrorGram S →
      PairFunctions.HasVanishingAxialPair (S.fn 2 le_rfl) → maxFrequency S d.angle 2 = 0
end YangMills.Construction.EuclideanFunctionals.TwoPointTopFrequency
namespace YangMills.Construction.EuclideanFunctionals.TwoPointRotationCriterion
def OrthogonalInvariantConnected (S : ConnFamily) : Prop := ∀ (k : ℕ) (hk : 2 ≤ k) (Q : Matrix.orthogonalGroup
    (Fin 4) ℝ), ∀ X ∈ sepN k, ReflectionPositivity.AxisMirror.Ambient.evalOrZero (S.fn k hk)
    ((EuclidMotion.ofOrthogonalMatrix Q).actList X) = ReflectionPositivity.AxisMirror.Ambient.evalOrZero (S.fn k hk) X
def ProductBoundCriterion : Prop :=
  ∀ (m : SharpScale) (S : ConnFamily) (σ : EuclidFunctionalWithRecon m S), σ.ConeCondition →
    ∀ (p : ℝ) (C : (RealPlane → ℝ) → ℝ) (c : ℝ), ProductBoundHolds σ p C c → LimitSequences.CenteredMirrorGram S →
      PairFunctions.HasVanishingAxialPair (S.fn 2 le_rfl) → OrthogonalInvariantConnected S
end YangMills.Construction.EuclideanFunctionals.TwoPointRotationCriterion
