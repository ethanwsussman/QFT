import YangMills.Continuum.Tests.ActionsOfMotionsAndTheSequencesOfTensorsOverTheUpperHalfSpace
import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Continuum.Tests.SeparatedTuplesAsListsAndAsMaps
import YangMills.Continuum.Schwinger.TuplesIsometriesFreeSpaceAndMirrorOfFourSpace
open scoped ContDiff ENNReal
noncomputable section
namespace YangMills.Construction.WightmanReconstruction
open TestSpaces Motions
theorem actOnFun_translateMotion {n : ℕ} {F : Type*} (v : Fin 4 → ℝ) (φ : PointTuple n → F)
    (x : PointTuple n) : actOnFun (UpperHalfTensors.translateMotion v) φ x = φ fun i => x i - v := by
  simp [actOnFun, RigidMotion.invFun, UpperHalfTensors.translateMotion]
def smoothSupportedIn (O : Set (Fin 4 → ℝ)) : Set SeparatedTuples.SepTuple :=
  {X | X ∈ SeparatedTuples.supportedIn O ∧ ∀ f ∈ X.1, f ∈ smoothCompactSupp O}
def IsMotionInvariant (σ : TestSpaces.SepTuple → ℝ) (r : RigidMotion) : Prop :=
  ∀ X : TestSpaces.SepTuple, σ (UpperHalfTensors.actOnSTuple r X) = σ X
def linearExtension (σ : TestSpaces.SepTuple → ℝ) : SeparatedTuples.FormalSpan →ₗ[ℂ] ℂ :=
  SeparatedTuples.linearExtend fun X => ((σ (TupleLists.ofList X) : ℝ) : ℂ)
end YangMills.Construction.WightmanReconstruction
