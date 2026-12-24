import YangMills.Response.Observables.PairsAtALevel
import YangMills.Response.Observables.TowerAtTheParameters
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.StageDensity
open WeightedResponses ResponseInTheExpansion TorusLumps TorusFields RenormalizationStepParameters
def stageStateDensityAt (Tb : ParameterAssignment) (y : ℝ) : Prop :=
  ∀ (T : StageTower (Tb.stepParameters y)) (β : ℝ) (k n : ℕ) [NeZero n],
    IsTowerAtParameters Tb y T β k → T.MarksMeasurable → IsBlockTorusSide (Tb.stepParameters y) n →
    ∀ G : StageState T k n → ENNReal, Measurable G →
      ENNReal.ofReal (∫ W, wilsonWeight β (fineSide (Tb.stepParameters y).side k n) W
          ∂(fieldHaar (fineSide (Tb.stepParameters y).side k n))) *
        ∫⁻ u, G (stageState T k n u) ∂(markedSampleLaw T β k n) =
      ∫⁻ W, (open Classical in
        ∑ Y ∈ Finset.univ.filter (IsHullState (Tb.stepParameters y) (clusterRange (T.stage k).coupling) W),
          ∫⁻ ω, G (W, ⟨Y, ω⟩) * ENNReal.ofReal ((T.stage k).labelWeight n W Y ω)
            ∂(Measure.pi fun _ : Y => (T.stage k).labels.μ)) ∂(fieldHaar n)
def stageStateDensityStatement : Prop := HoldsAtAdmissibleParameters stageStateDensityAt
end YangMills.Construction.StageDensity
