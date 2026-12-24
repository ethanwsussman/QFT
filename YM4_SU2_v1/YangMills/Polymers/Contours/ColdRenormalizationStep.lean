import YangMills.Polymers.Contours.StepVariablesAtParameters
import YangMills.Polymers.Frames.StepDensityAndItsFrame
namespace YangMills.Construction.RenormalizationStepParameters
def ParameterAssignment.ColdStepHolds (T : ParameterAssignment) : Prop :=
  T.HoldsFrom ColdStepAtMirrorFrames.DensityConditionsAt
end YangMills.Construction.RenormalizationStepParameters
