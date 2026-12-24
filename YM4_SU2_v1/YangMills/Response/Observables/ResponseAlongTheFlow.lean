import YangMills.Response.Observables.LevelsOfAFlow
import YangMills.Response.Observables.RunningCouplingSlope
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.RenormalizationStepParameters YangMills.Construction.StepSettings YangMills.Construction.ClusterExpansionOfAStep
def ReturnsAtParameters (T : ParameterAssignment) (K : ResponseParameters) (Cs y : ℝ) : Prop :=
  ∀ (R : StepSetup) (A : ResponseSetup R) (hL : CoarseLabelFacts R), A.responseParams = K →
    ControlledStep T y A → R.IsSymmetricWeight → R.nextCoupling = R.shiftedCoupling T.lam → StepIsScored T.lam R A hL ∧
      |ResponseInTheExpansion.nextCoeff R A hL - A.coeff| ≤ Cs * R.coupling ^ (-(3 / 2) : ℝ) ∧
      StepHasResponseBounds R A hL (ResponseInTheExpansion.nextCoeff R A hL)
def responseReturnsStatement : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ), (∀ c, 0 < rt₀ c) ∧
    ∀ T : ParameterAssignment, T.coupling = a → L₀ ≤ T.side → T.Admissible → T.ColdStepHolds →
    T.HoldsFrom ColdRegimeEstimatesAt → T.rt ≤ rt₀ T.toChainParameters → ∀ M : ℝ, ∃ K : ResponseParameters,
    M ≤ K.Kc ∧ K.η₃ = T.η₃ ∧ K.N₀ = T.N 0 ∧ (∀ y : ℝ, K.Admissible (T.stepParameters y)) ∧
    ∃ Cs y₀ : ℝ, 0 ≤ Cs ∧ ∀ y : ℝ, y₀ ≤ y → ReturnsAtParameters T K Cs y
end YangMills.Construction.WeightedResponses

open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open RenormalizationStepParameters StepSettings TorusLumps WeightedResponses ClusterExpansionOfAStep StepReturn
structure CanonicalWilsonInitialStage (T : ParameterAssignment) (y β : ℝ)
    (z₀ : StageWithResponse (T.stepParameters y)) : Prop extends IsInitialStage T y β z₀ where
  singleton : ∃ point : z₀.1.labels.Ω, (∀ ω, ω = point) ∧ z₀.1.labels.μ {point} = 1 ∧
    ∀ (n : ℕ) [NeZero n] (W : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)) (ω : Y → z₀.1.labels.Ω),
      z₀.1.labelWeight n W Y ω = open Classical in
        if Y = thickening (2 * clusterRange β) (torusHotSites (T.stepParameters y) W) then wilsonWeight β n W else 0

def responseAlongFlowStatement : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ T : ParameterAssignment, T.coupling = a → T.side = L → T.Admissible → T.ColdStepHolds → T.HoldsFrom SelectedColdRegimeAt →
      T.rt ≤ rt₀ T.toChainParameters → C₀ ≤ T.derivBound → ∀ M : ℝ,
      ∃ K : ResponseParameters, M ≤ K.Kc ∧ K.η₃ = T.η₃ ∧ K.N₀ = T.N 0 ∧ (∀ y : ℝ, K.Admissible (T.stepParameters y)) ∧
        ∃ C y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ExpansionReturnsAt (T.stepParameters y) →
          (∀ β : ℝ, y ≤ β → HasExpansion (T.stepParameters y) 0 β (wilsonWeight β)) →
          ∀ (β : ℝ) (hL : ∀ c : ChainStage (T.stepParameters y), CoarseLabelFacts c.toStepSetup), y ≤ β →
            ∃ z₀ : StageWithResponse (T.stepParameters y), CanonicalWilsonInitialStage T y β z₀ ∧
            ∀ t : ℕ, FlowStaysAbove (T.stepParameters y) β (t + 1) →
              StageEstimate T K C y β t (stagesFrom hL T.lam (couplingsAlongFlow (T.stepParameters y) β) z₀ t)
end YangMills.Construction.ResponseInTheExpansion
