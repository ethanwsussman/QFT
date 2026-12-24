import YangMills.Gibbs.Reflection.ComplementsToTheReconstruction
import YangMills.Gibbs.Reflection.FivePointInequalityPassesToTheLimit
import YangMills.Gibbs.Reflection.SymmetriesAndMirrorsOfTheLimitProof
open MeasureTheory Set Filter Topology
open scoped NNReal InnerProductSpace ComplexOrder
namespace YangMills.Construction.ReflectionPositivity.ReconstructionComplements
open YangMills.Construction.SeparatedTuples YangMills.Construction.ReflectionPositivity.TupleForm YangMills.Construction.LimitConventions
theorem complementsTheorem_holds (hRec : Reconstruction.ReconstructionTheorem)
    (hCon : LimitContraction.ContractionBound) (hFive : FivePointLimit.FivePointInequalityInLimit)
    (hFirst : LimitSymmetries.LimitHasSymmetries) : ComplementsTheorem := by
  intro D T σ hb hrp hlim; have hs' := hFirst D T σ hb hrp hlim
  have hch : Reconstruction.ContractionHypotheses σ (posAdicGridPoints D.L) :=
    { continuous := hb
      translateInvariant := hs'.2.1.1
      reflectionPositive := fun _ _ X hX c => hs'.2.2 Reconstruction.temporalHyperplane rfl X hX c
      subset_pos := fun _ hx => hx.2
      dense := fun x hx => by
        rw [LimitSymmetryArgument.closure_posAdicGridPoints D.isAdmissible.two_le]; exact (show 0 < x from hx).le
      contraction := fun F t ht => by
        obtain ⟨h₁, h₂, -, hc⟩ := hCon D T σ hb hrp hlim F t ht
        exact Complex.le_def.mpr ⟨hc, h₁.trans h₂.symm⟩ }
  exact hRec σ _ hch fun t ht i => hFive D T σ hrp hlim i ⟨t,ht.2.le⟩ ht
end YangMills.Construction.ReflectionPositivity.ReconstructionComplements
