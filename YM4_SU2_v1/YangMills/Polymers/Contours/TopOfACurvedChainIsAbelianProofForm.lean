import YangMills.Polymers.Contours.FloorsOfTheParameters
import YangMills.Polymers.Frames.LevelOfTheCurvedChainOnATorusProof
namespace YangMills.Construction.ClusterExpansionOfAStep.ConstantCurvatureTop
open BlockAverages ColdStepAtMirrorFrames TorusFields
theorem topOfConstantCurvatureChainIsAbelian_holds (h : ConstantCurvatureChainAbelian) :
    TorusLumps.TopOfConstantCurvatureChainIsAbelian := fun L hL => by
  refine ⟨1, one_pos, fun F X μ ν n l hFL hs hn hX hμν hγ => ?_⟩
  exact constantCurvatureTopOnTorus_of_abelian h F X μ ν n l (hFL ▸ hL) hs (by omega) hX hμν hγ
end YangMills.Construction.ClusterExpansionOfAStep.ConstantCurvatureTop
