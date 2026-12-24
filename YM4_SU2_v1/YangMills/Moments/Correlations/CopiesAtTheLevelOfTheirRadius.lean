import YangMills.Expansion.Correlations.SixteenPointsDefs
import YangMills.Moments.Correlations.MeanOfTheScoresOfTheCopies
import YangMills.Response.Observables.ResponseAlongTheFlow
namespace YangMills.Construction.SmallTorusCopies
def reflectedMeanAtRadiusLevelStatement : Prop := scoreMeanBoundStatement →
  FreeEnergies.AtResponseParameters fun T Kr y => Kr.Admissible (T.stepParameters y) →
  ∀ Ξ : ℝ, y + 2 * T.B ≤ Ξ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : ℝ) (hL : ∀ c : WeightedResponses.ChainStage (T.stepParameters y), ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup)
      (z₀ : ResponseInTheExpansion.StageWithResponse (T.stepParameters y)),
      ResponseInTheExpansion.CanonicalWilsonInitialStage T y β z₀ → ∀ (K κ s : ℕ) (ρ H : ℝ) (Λ : NNReal)
      (h : TestFunctions.EuclideanFourSpace → ℝ),
      IsAdmissibleFlow (T.stepParameters y) Ξ β K → 2 ≤ κ → 0 < ρ → ρ ≤ cellLength T.side K κ / 4 →
      IsLocalizedSource (cellLength T.side K κ) ρ H Λ h → radiusLevel (T.stepParameters y) β K ρ = some s →
      ResponseInTheExpansion.StagesOnFlowUpTo T Kr y β hL z₀ K → ∀ z : TorusFields.TorusSite (2 * T.side ^ κ),
        |reflectedProductMean β (levelSpacing T.side K 0) (T.side ^ κ) 2 z h
            (wilsonCentre β (levelSpacing T.side K 0) (T.side ^ κ) h)| ≤
          (C * (1 + (ρ / levelSpacing T.side K s) ^ 4) * sourceNorm ρ H Λ) ^ 16
end YangMills.Construction.SmallTorusCopies
