import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Frames.KernelsOfTheChartEnergy
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.SummableBoundsOfTheFlow
variable {F : BlockFrame}
theorem leftTranslate_by_zero (V : F.GaugeField F.top) :
    leftTranslate (fun _ _ => (0 : imaginaryQuaternions)) V = V := funext fun y => funext fun i => by
  simp [leftTranslate, TorusFields.expUnit_zero]
end YangMills.Construction.SummableBoundsOfTheFlow
