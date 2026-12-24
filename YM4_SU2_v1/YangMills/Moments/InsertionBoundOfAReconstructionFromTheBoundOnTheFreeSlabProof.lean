import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
import YangMills.Response.Schwinger.ExpansionTranslationsContinuityAndSmearingOfTheInsertionValueProof
namespace YangMills.Construction.EuclideanFunctionals.SlabInsertionTransfer
noncomputable def AgreesWithCenteredFn (ς : SeparatedTuples.TupleFunctional) (S : ConnFamily) : Prop :=
  ∀ X : SeparatedTuples.SepTuple, ς.toFun X = centeredFn S X
theorem formalSpan_linearMap_ext {V : Type*} [AddCommMonoid V] [Module ℂ V] {f g : SeparatedTuples.FormalSpan →ₗ[ℂ] V}
    (h : ∀ X, f (SeparatedTuples.basisVec X) = g (SeparatedTuples.basisVec X)) : f = g :=
  Finsupp.lhom_ext' fun X => LinearMap.ext_ring (h X)
theorem basisVec_eq_toFree (X : SeparatedTuples.SepTuple) :
    SeparatedTuples.basisVec X = toFree X.1 := (toFree_of_mem X.2).symm
theorem pushSpan_eq_actFree {r : R4 → R4} (R : EuclidMotion) (hr : SeparatedTuples.invMap r = fun x => R⁻¹ x) :
    SeparatedTuples.pushSpan r = R.actFree := formalSpan_linearMap_ext fun X => by
  have hl : SeparatedTuples.pushList r X.1 = R.actList X.1 := by
    simp only [SeparatedTuples.pushList, hr, EuclidMotion.actList]; rfl
  have hs : SeparatedTuples.IsDisjointlySupported (SeparatedTuples.pushList r X.1) :=
    hl.symm ▸ MotionProofs.actList_mem_sepAll R X.2
  have hp : (SeparatedTuples.push r X).1 = R.actList X.1 := by unfold SeparatedTuples.push; rwa [dite_eq_left hs]
  rw [SeparatedTuples.pushSpan, SeparatedTuples.linearExtend_basisVec, basisVec_eq_toFree, hp, basisVec_eq_toFree]
  exact (liftLin_toFree (fun Y : sepAll => toFree (R.actList Y.1)) X).symm
/-- The two products differ only in how they extend concatenation outside
its natural domain. Disjoint supports guarantee that every term composes. -/
theorem formalMul_eq_freeMul {O O' : Set R4} (hO : Disjoint O O') {G H : SeparatedTuples.FormalSpan} (hG : G ∈
    SeparatedTuples.spanIn O) (hH : H ∈ SeparatedTuples.spanIn O') : SeparatedTuples.formalMul G H = freeMul G H := by
  refine LinearMap.eqOn_span (f := SeparatedTuples.formalMul.flip H) (g := freeMul.flip H) ?_ hG
  rintro _ ⟨X, rfl⟩; let x := SeparatedTuples.basisVec X.1
  refine LinearMap.eqOn_span (f := SeparatedTuples.formalMul x) (g := freeMul x) ?_ hH
  rintro _ ⟨Y, rfl⟩; have h := SeparatedTuples.composable_of_mem_supportedIn hO X.2 Y.2
  dsimp only [x]
  rw [SeparatedTuples.formalMul_basisVec, basisVec_eq_toFree, SeparatedTuples.SepTuple.juxt_val h,
    basisVec_eq_toFree, basisVec_eq_toFree, MotionProofs.freeMul_toFree X.1.2 Y.1.2]
theorem spanExtension_eq_centeredFnFree {ς : SeparatedTuples.TupleFunctional} {S : ConnFamily}
    (h : AgreesWithCenteredFn ς S) : ς.spanExtension = centeredFnFree S := congrArg liftReal (funext h)
theorem timeReflection_eq_timeFlip (x : R4) : TimeAxis.timeReflection x = timeFlip x := by
  rw [timeFlip_apply]; funext i
  fin_cases i <;> simp [TimeAxis.timeReflection, PeriodicLattice.coordVec]
  ring
theorem invMap_timeReflection_eq : SeparatedTuples.invMap TimeAxis.timeReflection = fun x => timeFlip⁻¹ x := by
  apply Function.invFun_eq_of_injective_of_rightInverse
  · exact Function.LeftInverse.injective ReflectionPositivity.LatticeScalarProduct.timeReflection_involutive_apply
  · intro x; rw [timeReflection_eq_timeFlip, EuclidMotion.apply_inv_apply]
theorem invMap_translate_eq (v : R4) :
    SeparatedTuples.invMap (SeparatedTuples.translate v) = fun x => (EuclidMotion.transl v)⁻¹ x := by
  exact Function.invFun_eq_of_injective_of_rightInverse
    (EuclidMotion.transl v).toPerm.injective (EuclidMotion.transl v).apply_inv_apply
theorem flipConj_mem_below {c : ℝ} {F : FreeSep} (hF : F ∈ finCombIn {x | c < x 3}) :
    flipConj F ∈ finCombIn {x | x 3 < -c} := by
  rw [← MotionProofs.timeFlip_image_above]
  exact MotionProofs.actFree_mem_finCombIn timeFlip (MotionMulRules.freeConj_mem_finCombIn hF)
theorem reflectConj_mem_lowerHalf (P : ReflectionPositivity.TupleForm.PositiveSpan) :
    ReflectionPositivity.TupleForm.reflectConj P ∈ SeparatedTuples.spanIn {x | TimeAxis.timeComponent x < 0} := by
  rw [ReflectionPositivity.TupleForm.reflectConj, pushSpan_eq_actFree _ invMap_timeReflection_eq]
  simpa only [neg_zero] using! flipConj_mem_below (c := 0) (F := P.1) P.2
theorem reflectionForm_eq_osForm {ς : SeparatedTuples.TupleFunctional} {S : ConnFamily}
    (h : AgreesWithCenteredFn ς S) (P Q : ReflectionPositivity.TupleForm.PositiveSpan) :
    ReflectionPositivity.TupleForm.reflectionForm ς P Q = osForm S P.1 Q.1 := by
  rw [ReflectionPositivity.TupleForm.reflectionForm, spanExtension_eq_centeredFnFree h,
    formalMul_eq_freeMul ReflectionPositivity.FormProperties.disjoint_lowerHalfSpace_upperHalfSpace
      (reflectConj_mem_lowerHalf P) Q.2, ReflectionPositivity.TupleForm.reflectConj,
    pushSpan_eq_actFree _ invMap_timeReflection_eq]
  rfl
end YangMills.Construction.EuclideanFunctionals.SlabInsertionTransfer
