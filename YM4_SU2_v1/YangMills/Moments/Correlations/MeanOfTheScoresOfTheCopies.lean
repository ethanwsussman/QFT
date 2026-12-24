import YangMills.Response.SumOverTheLevelsOfTheFlow
open MeasureTheory
namespace YangMills.Construction.SmallTorusCopies
open RenormalizationStepParameters WeightedResponses FreeEnergies

def scoreMeanBoundAt (Tb : ParameterAssignment) (Kr : ResponseParameters) (y : ℝ) (p : ℕ) (C : ℝ) : Prop :=
  ∀ (T : StageTower (Tb.stepParameters y)) (S : ScoredStageTower T) (β : ℝ) (k m n : ℕ) [NeZero n]
    (f : Fin p → FinePlaquetteFunction), S.params = Kr → S.ControlledFlow β k → IsImageTower Tb y T β k →
    n = 2 * Tb.side ^ m → Tb.side * Tb.n₀ ≤ n →
    Integrable (fun u => ∏ i, scoreMeanOver S (f i) k n (stageState T k n u)) (markedSampleLaw T β k n) ∧
      ∫ u, ∏ i, scoreMeanOver S (f i) k n (stageState T k n u) ∂(markedSampleLaw T β k n) ≤ C

def scoreMeanBoundStatement : Prop :=
  AtResponseParameters fun Tb Kr y => ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 1 ≤ C ∧ scoreMeanBoundAt Tb Kr y p C
end YangMills.Construction.SmallTorusCopies
