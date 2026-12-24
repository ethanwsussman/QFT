import YangMills.Polymers.Contours.ActionOfAStep
namespace YangMills.Construction.ClusterExpansionOfAStep
def CoarseLabelsStandard : Prop := ∀ R : StepSettings.StepSetup, 2 ≤ R.params.side → CoarseLabelFacts R
end YangMills.Construction.ClusterExpansionOfAStep
