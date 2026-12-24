import YangMills.Response.SumOverTheLevelsOfTheFlow
open MeasureTheory
namespace YangMills.Construction.TransfersOffTheWalk
open TorusFields TorusLumps StepSettings WeightedResponses FreeEnergies ResponseInTheExpansion ClusterExpansionOfAStep
def SitesSeparated {n p : ℕ} (S : Fin p → Finset (TorusSite n)) (D : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ y ∈ S i, ∀ y' ∈ S j, D + 4 ≤ (supDist y y' : ℝ)
noncomputable def SeparatedAlongTower (ℓ : StepParameters) (x D : ℕ → ℝ) {p : ℕ} :
    (s n : ℕ) → [NeZero n] → (Fin p → PlaquetteWeight (fineSide ℓ.side s n)) → Prop
  | 0, _, _, _ => True
  | s + 1, n, _, h =>
    (2 ^ 10 * (clusterRange (x s) : ℝ) ≤ D s ∧ 8 < D s ∧
      SitesSeparated (fun i => weightSupportSites ℓ.side (s + 1) n (h i)) (D s)) ∧
    SeparatedAlongTower ℓ x D s (n * ℓ.side) h
noncomputable def separationError (ℓ : StepParameters) (Cp C₀ : ℝ) (D : ℕ → ℝ) {p : ℕ} :
    (s n : ℕ) → [NeZero n] → (Fin p → PlaquetteWeight (fineSide ℓ.side s n)) → ℝ
  | 0, _, _, _ => 0
  | s + 1, n, _, h =>
    separationError ℓ Cp C₀ D s (n * ℓ.side) h +
      Cp * (∑ i, ((weightSupportSites ℓ.side s (n * ℓ.side) (h i)).card : ℝ)) ^ 2 * Real.exp (-(ℓ.rt * D s / 2 ^ 8)) *
        ∏ i, (4 * C₀ * ((weightSupportSites ℓ.side s (n * ℓ.side) (h i)).card : ℝ))

theorem one_le_responseConstant {ℓ : StepParameters} {Kr : ResponseParameters}
    (ha : 1 ≤ ℓ.coupling) (h : Kr.Admissible ℓ) : 1 ≤ Kr.C₀ := h.one_le_C₀ ha

def separatedProductsAt (Tb : RenormalizationStepParameters.ParameterAssignment) (Kr : ResponseParameters)
    (y : ℝ) (p : ℕ) (Cp : ℝ) : Prop :=
  ∀ (T : StageTower (Tb.stepParameters y)) (S : ScoredStageTower T) (β : ℝ) (s n : ℕ) [NeZero n] (D : ℕ → ℝ)
    (f : Fin p → FinePlaquetteFunction),
    S.params = Kr → S.ControlledFlow β s → CouplingsAboveFloor (Tb.stepParameters y) β s →
    IsBlockTorusSide (Tb.stepParameters y) n → (∀ i, weightNorm (Tb.stepParameters y).side s
      (fineWeight (f i) (fineSide (Tb.stepParameters y).side s n)) ≤ 1) →
    SeparatedAlongTower (Tb.stepParameters y) (flowCoupling (Tb.stepParameters y) β) D s n
      (fun i => fineWeight (f i) _) →
    ∀ᵐ u ∂(markedSampleLaw T β s n),
      |conditionalProduct S β f Finset.univ s n u - ∏ i, fittedResponse S (f i) s n (stageState T s n u)| ≤
        separationError (Tb.stepParameters y) Cp Kr.C₀ D s n (fun i => fineWeight (f i) _) *
          ∏ i, scoreMeanOver S (f i) s n (stageState T s n u)
def separatedProductsStatement : Prop :=
  AtResponseParameters fun Tb Kr y => ∀ p : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧ separatedProductsAt Tb Kr y p Cp
end YangMills.Construction.TransfersOffTheWalk
