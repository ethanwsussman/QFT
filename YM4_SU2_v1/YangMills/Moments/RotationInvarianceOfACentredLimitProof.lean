import YangMills.Moments.InsertionBoundOfAReconstructionFromTheBoundOnTheFreeSlabProof
import YangMills.Continuum.Limits.EuclideanFunctionalOfABoundedApproximation
import YangMills.Gibbs.Reflection.ComplementsToTheReconstructionProof
import YangMills.Continuum.Limits.RotationInvarianceOfACentredLimit
namespace YangMills.Construction.LimitSequences
open scoped ComplexOrder
open EuclideanFunctionals
open SeparatedTuples (TupleFunctional SepTuple FormalSpan)
open ReflectionPositivity.LimitSymmetries (HasSymmetriesAndMirrors)
namespace BoundedApprox
open PeriodicLattice (coordVec)
open SlabInsertionTransfer (pushSpan_eq_actFree spanExtension_eq_centeredFnFree)
theorem invMap_coe (r : EuclidMotion) : SeparatedTuples.invMap (⇑r) = ⇑(r⁻¹) := funext fun x => by
  exact congrFun (Function.invFun_eq_of_injective_of_rightInverse r.toPerm.injective r.apply_inv_apply) x
theorem motion_invariant {τ : TupleFunctional} {S : ConnFamily} (hτ : SlabInsertionTransfer.AgreesWithCenteredFn τ S)
    (h : HasSymmetriesAndMirrors τ) : MomentSymmetry.MotionInvariant S := by
  have hact (r : EuclidMotion) (hr : τ.IsInvariant (⇑r)) (F : FreeSep) :
      centeredFnFree S (r.actFree F) = centeredFnFree S F := by
    have hc : τ.spanExtension ∘ₗ SeparatedTuples.pushSpan (⇑r) = τ.spanExtension := by
      refine SlabInsertionTransfer.formalSpan_linearMap_ext fun X => ?_
      simp only [LinearMap.comp_apply, SeparatedTuples.pushSpan, TupleFunctional.spanExtension,
        SeparatedTuples.linearExtend_basisVec, hr X]
    rw [← spanExtension_eq_centeredFnFree hτ, ← pushSpan_eq_actFree r (invMap_coe r)]
    exact LinearMap.congr_fun hc F
  refine fun F => ⟨fun v => hact (EuclidMotion.transl v) (h.2.1.1 v) F, ?_⟩
  rintro w ⟨f, rfl⟩; refine hact (ofSignedFrame f) ?_ F
  rw [show ⇑(ofSignedFrame f) = f.actOnVector from funext (ofSignedFrame_apply f)]; exact h.2.1.2 f

theorem centered_symmetric {τ : TupleFunctional} {S : ConnFamily}
    (hτ : SlabInsertionTransfer.AgreesWithCenteredFn τ S) (h : HasSymmetriesAndMirrors τ) : CenteredSymmetric S := by
  intro n f hf ς; let X : SepTuple := ⟨List.ofFn f, hf⟩
  let e : Fin n ≃ Fin X.1.length := finCongr List.length_ofFn.symm
  have hl : (X.reorder (e.permCongr ς)).1 = List.ofFn (f ∘ ς) := by
    refine List.ext_getElem (by simp [SepTuple.reorder, X]) fun k h₁ h₂ => ?_
    simp [SepTuple.reorder, e, Equiv.permCongr_apply, X]
  have val (Y : SepTuple) : centeredAt S Y.1 = τ Y := Eq.trans (dite_eq_left Y.2) (hτ Y).symm
  rw [← hl, val, h.1]; exact (val X).symm

theorem mirror_gram (hf : SeparatedTuples.BasicFacts.MainFacts) {τ : TupleFunctional} {S : ConnFamily}
    (hτ : SlabInsertionTransfer.AgreesWithCenteredFn τ S) (h : HasSymmetriesAndMirrors τ) : CenteredMirrorGram S := by
  intro ι _ c f hF
  let M : Mirrors.ReflectingHyperplane := ⟨coordVec 0 + coordVec 3, Or.inr ⟨0, 3, by decide, Or.inl rfl⟩, 0⟩
  have hM : M.reflect = ⇑diagonalMirror := funext fun x => by
    refine Eq.trans ?_ (diagonalMirror_apply x).symm
    rw [Mirrors.ReflectingHyperplane.reflect]; funext i
    fin_cases i <;> simp [M, coordVec, add_dotProduct, single_dotProduct] <;> ring
  let X (i : ι) : SepTuple := ⟨[f i], (hF i).1⟩
  have hx (i) : X i ∈ SeparatedTuples.supportedIn M.positiveSide := by
    simpa [M, Mirrors.ReflectingHyperplane.positiveSide, coordVec, add_dotProduct,
      single_dotProduct] using (show X i ∈ SeparatedTuples.supportedIn {x | 0 < x 0 + x 3} from (hF i).2)
  let q := diagonalMirror
  have hpush (i) : (SeparatedTuples.push M.reflect (X i)).1 = [q.actFn (f i)] := by
    have he : SeparatedTuples.pushList M.reflect (X i).1 = q.actList (X i).1 := by
      rw [hM, SeparatedTuples.pushList, invMap_coe]; rfl
    have hs : SeparatedTuples.IsDisjointlySupported (SeparatedTuples.pushList M.reflect (X i).1) :=
      he.symm ▸ MotionProofs.actList_mem_sepAll q (X i).2
    simpa only [SeparatedTuples.push, dite_eq_left hs] using! he
  have hval (i j) : (τ (SepTuple.juxt (SeparatedTuples.push M.reflect (X i)) (X j)) : ℂ) =
      centeredFnFree S (toFree [q.actFn (f i), f j]) := by
    have hd := (hf.1 M (X i) (X j) (hx i) (hx j)).2
    let Z := SepTuple.juxt (SeparatedTuples.push M.reflect (X i)) (X j)
    have he : Z.1 = [q.actFn (f i), f j] := by
      unfold Z; rw [SepTuple.juxt_val hd, hpush]; rfl
    rw [← he]
    exact (congrArg Complex.ofReal (hτ Z)).trans (liftLin_toFree (fun Y : sepAll => (centeredFn S Y : ℂ)) Z).symm
  simpa only [hval, Complex.zero_re] using (Complex.le_def.mp (h.2.2 M rfl X hx c)).1

open ReflectionPositivity.Reconstruction (PhysicalSpace posClass spanClass)
open ReflectionPositivity.TupleForm (reflectionForm PositiveSpan)
theorem direct_reconstruction (hf : SeparatedTuples.BasicFacts.MainFacts)
    {τ : TupleFunctional} {S : ConnFamily} (hτ : SlabInsertionTransfer.AgreesWithCenteredFn τ S)
    {h : HilbertSpaceBasics.IsPosSemidef (reflectionForm τ)} {E : DirectSpectrum.Z →
    PhysicalSpace τ h →L[ℂ] PhysicalSpace τ h} (hE : ReflectionPositivity.Reconstruction.Reconstructed τ h E) :
    ∃ R : OSReconstruction (PhysicalSpace τ h) S, R.op = E := by
  refine ⟨{ cls := posClass τ h
            inner_cls := ?_
            denseRange_cls := ?_
            op := E
            transl_cls := ?_ }, rfl⟩
  · exact @fun F G => (UniformSpace.Completion.inner_coe (𝕜 := ℂ)
      (E := HilbertSpaceBasics.FormSpace (reflectionForm τ) h) F G).trans
        (SlabInsertionTransfer.reflectionForm_eq_osForm hτ F G)
  · exact UniformSpace.Completion.denseRange_coe (α := HilbertSpaceBasics.FormSpace (reflectionForm τ) h)
  · intro v hv F; have hm := ReflectionPositivity.FormProperties.pushSpan_translate_mem hf.2 (v := v) hv F.2
    have he := pushSpan_eq_actFree _ (SlabInsertionTransfer.invMap_translate_eq v)
    have hmem : (EuclidMotion.transl v).actFree F.1 ∈ finCombIn upperHalf := by rwa [← he]
    refine (hE.2 v hv F).trans ?_; rw [spanClass, dite_eq_left hm]; unfold readClass
    rw [dite_eq_left hmem]; exact congrArg (posClass τ h) (Subtype.ext (LinearMap.congr_fun he F.1))
end BoundedApprox

open BoundedApprox in
theorem continuousLimitWithConeWitness_holds
    (hHalf : ReflectionPositivity.LimitSymmetries.LimitHasSymmetries) (hf : SeparatedTuples.BasicFacts.MainFacts)
    (hCmp : ReflectionPositivity.ReconstructionComplements.ComplementsTheorem) : ContinuousLimitWithConeWitness := by
  intro Dt T S τ hτ hc hRP hL
  have ha : SlabInsertionTransfer.AgreesWithCenteredFn τ S := fun X => congrFun hτ X
  have hm := hHalf Dt T τ hc hRP hL; refine ⟨mirror_gram hf ha hm, fun c C hLB => ?_⟩
  obtain ⟨h, E, hE⟩ := hCmp Dt T τ hc hRP hL; obtain ⟨R, hR⟩ := direct_reconstruction hf ha hE
  let e : EuclidFunctionalWithRecon c S :=
    { symm := centered_symmetric ha hm
      invariant := motion_invariant ha hm
      clusterConst := C
      cluster := hLB
      space := ReflectionPositivity.Reconstruction.PhysicalSpace τ h
      recon := R }
  refine ⟨e, rfl, ?_⟩
  change DirectSpectrum.Cone R.op; simpa only [hR] using hE.1
end YangMills.Construction.LimitSequences

namespace YangMills.Construction.LimitSequences.CenteredLimitRotation
open MeasureTheory Filter
open scoped ComplexOrder
open ReflectionPositivity.AxisMirror RealPlane EuclideanFunctionals
open EuclideanFunctionals.TwoPointRotationCriterion EuclideanFunctionals.SlabInsertionTransfer
theorem claim_of_product_bound (hA : ContinuousLimitWithConeWitness) (hPlate : ProductBoundFromInsertion.Main)
    (hDecides : ProductBoundCriterion) : Claim := by
  intro Dt T S τ hτ hc hRP hL c C hLB hP hb
  obtain ⟨hPos, hE⟩ := hA Dt T S τ hτ hc hRP hL; obtain ⟨e, -, hcone⟩ := hE c C hLB
  obtain ⟨p, CI, cI, hi⟩ := hb e hcone; obtain ⟨C', hPl⟩ := hPlate c S e p CI cI hcone hi
  exact hDecides c S e hcone _ C' _ hPl hPos hP
end YangMills.Construction.LimitSequences.CenteredLimitRotation
