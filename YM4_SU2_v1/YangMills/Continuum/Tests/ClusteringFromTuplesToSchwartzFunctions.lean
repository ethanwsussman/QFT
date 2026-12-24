import YangMills.Continuum.Tests.ReflectionPositivityFromValues
open Filter Topology
namespace YangMills.Construction.WightmanReconstruction
def IsTranslationInvariant (σ : TestSpaces.SepTuple → ℝ) : Prop :=
  ∀ y : Fin 4 → ℝ, IsMotionInvariant σ (UpperHalfTensors.translateMotion y)
def TupleClusteringAlong (σ : TestSpaces.SepTuple → ℝ) (v : Fin 4 → ℝ) : Prop :=
  ∀ A ∈ smoothSupportedIn TestSpaces.upperHalfSpace, ∀ B ∈ smoothSupportedIn TestSpaces.upperHalfSpace, Tendsto
        (fun t : ℝ => σ (TupleLists.ofList
          (SeparatedTuples.SepTuple.juxt (SeparatedTuples.push TimeAxis.timeReflection A)
            (SeparatedTuples.push (SeparatedTuples.translate (t • v)) B))))
        atTop
        (𝓝 (σ (TupleLists.ofList (SeparatedTuples.push TimeAxis.timeReflection A)) * σ (TupleLists.ofList B)))
def SchwingerClusteringAlong (S : ConfigSpace.FlatSequence) (v : Fin 4 → ℝ) : Prop := ∀ f g : ConfigSpace.PosTimeSeq,
    ConfigSpace.PosTimeSeq.IsFinitelySupported f → ConfigSpace.PosTimeSeq.IsFinitelySupported g → Tendsto
    (fun t : ℝ => S.reflectionPairing (fun q => (f q).1) fun q => ConfigSpace.shiftAct (t • v) (g q).1) atTop
    (𝓝 ((∑ᶠ q : ℕ, S.evalAt (Motions.reflectConj (f q).1)) * ∑ᶠ q : ℕ, S.evalAt (g q).1))
def ClusteringTransfer.Statement : Prop := ∀ (σ : TestSpaces.SepTuple → ℝ) (S : ConfigSpace.FlatSequence)
    (v : Fin 4 → ℝ), TestSpaces.IsSepFunctional σ → IsTranslationInvariant σ →
    ReflectionPositivityFromValues.IsFormPositive σ → TestSpaces.IsSchwingerFamily σ S →
    v ∈ ConfigSpace.zeroTimeHyperplane → TupleClusteringAlong σ v → SchwingerClusteringAlong S v
end YangMills.Construction.WightmanReconstruction
