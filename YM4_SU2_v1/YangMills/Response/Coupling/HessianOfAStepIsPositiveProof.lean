import YangMills.Response.Frames.EnergyAboutAChartPointProof
import YangMills.Response.Frames.SumsOverTheSitesOfATorus
import YangMills.Response.Coupling.BlockMaps
namespace YangMills.Construction
open BlockAverages
namespace RunningCouplingSlope
open ColdStepAtMirrorFrames RenormalizationStepParameters ReferenceDensity TorusFields
theorem _root_.YangMills.SharedProofs.isSmallCurvature_readAtLevel {L t n : ℕ} [NeZero n] {s : ℝ} {V : TorusField n}
    (hV : IsCold s V) :
    IsSmallCurvature (F := torusFrame L t n) s (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) := by
  rintro ⟨x, μ, ν⟩ hlt
  have hp (i) : (torusFrame L t n).period (torusFrame L t n).top i = n := TopLevelSites.period_top i
  exact lt_of_eq_of_lt (TopLevelSites.plaquetteDefect_readAtLevel_eq hp _ _ _ _) (hV _ μ ν hlt)
end RunningCouplingSlope
end YangMills.Construction
