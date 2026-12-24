import YangMills.Response.Schwinger.TuplesSpansAndActionsProof
import YangMills.Continuum.Symmetry.LawOfTheTopFrequencies
open scoped InnerProductSpace
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.MollifierInnerAtRealPoints
open RealPlane ForwardTube ReflectionPositivity.AxisMirror PlateVectorsProduct
def mollifierProduct (ρ : RealPlane → ℝ) (u : RealPlane) (ψ : RealPlane → ℝ) : R4 → ℂ :=
  productFunction (translateProfile u (ofRealFun ρ)) ψ
theorem norm_reflectFirst_sub (y u : RealPlane) : ‖reflectFirst y - u‖ = ‖y - reflectFirst u‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; congr 1
  simp [reflectFirst]; ring
theorem mirror_actFn_mollifierProduct
    {ρ : RealPlane → ℝ} (hrad : ∀ y y', ‖y‖ = ‖y'‖ → ρ y = ρ y') (u : RealPlane) (ψ : RealPlane → ℝ) :
    timeFlip.actFn (mollifierProduct ρ u ψ) = mollifierProduct ρ (reflectFirst u) ψ := funext fun x => by
  simp only [EuclidMotion.actFn, MotionProofs.timeFlip_inv, ← liftFour_reflectFirst, liftFour, mollifierProduct,
    productFunction, translateProfile, ofRealFun, planeComponent_ofComponents, orthogonalComponent_ofComponents]
  rw [hrad _ _ (norm_reflectFirst_sub _ u)]
theorem complexTuple_cast {p r : ℕ} (e : p = r) (h : Fin r → R4 → ℂ) :
    complexTuple (fun k : Fin p => h (Fin.cast e k)) = complexTuple h := by subst e; rfl
def revLeft (n n' : ℕ) : Equiv.Perm (Fin (n + n')) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)
theorem holds (hP : PlateVectorsProduct.Holds) (hI : MomentSymmetry.ReductionHolds) :
    MollifierInnerAtRealPoints.Holds := fun m S d η hη δ hδ j n n' hN φ φ' a ha b hb => by
  obtain ⟨hη0, hη1⟩ := hη
  have hPη := hP m S d η hη0 hη1 δ hδ j
  let f {p : ℕ} (c : Fin p → RealPlane) (ψ : Fin p → realLabels) := fun i => mollifierProduct (δ j) (c i) (ψ i)
  have hvec (p : ℕ) (ψ : Fin p → realLabels) (c : Fin p → RealPlane) (hc : c ∈ orderedTimeTuples p η) :
      complexTuple (f c ψ) ∈ finCombIn upperHalf ∧ d.mollifierVector η δ j ψ (realTuple c) =
        readClass d.base.sigma.recon.cls (complexTuple (f c ψ)) := by
    have hv := (hPη.1 p ψ).2.2.2 c ⟨fun h => (hc.1 h).le, fun i h => (hc.2 i h).le⟩
    have htr : shiftedProducts c (fun _ => ofRealFun (δ j)) (fun i => (ψ i : RealPlane → ℝ)) = f c ψ :=
      funext fun i => ProductMotions.shift_product _ (ψ i) (c i)
    rwa [htr] at hv
  obtain ⟨hXm, hXv⟩ := hvec n φ a ha
  obtain ⟨hYm, hYv⟩ := hvec n' φ' b hb
  -- Reflection and concatenation act directly on the complex tuples.
  have hreal : freeConj (complexTuple (f a φ)) = complexTuple (f a φ) := by
    have hr : ∀ i, IsRealValued (f a φ i) := fun i x => by
      simp [f, mollifierProduct, productFunction, translateProfile, ofRealFun]
    rw [complexTuple_of_real _ hr, MotionProofs.freeConj_toFree]
  rw [hXv, hYv, readClass, readClass, dite_eq_left hXm, dite_eq_left hYm, d.base.sigma.recon.inner_cls]
  change centeredFnFree S (freeMul (timeFlip.actFree (freeConj (complexTuple (f a φ)))) (complexTuple (f b φ'))) = _
  rw [hreal, TupleRules.actFree_complexTuple, TupleConcat.freeMul_complexTuple,
    PlaneDataWithAperture.mollifierGramValue, dite_eq_left hN]
  have hq : n + n' - 1 + 1 = n + n' := by omega
  have hargs : gramKernelArgs (realTuple a) (realTuple b) = fun i =>
      embedPlane (successiveDiffs
        (fun k : Fin (n + n' - 1 + 1) => reflectAppend a b (Fin.cast hq k)) i) :=
    funext fun k => ForwardTube.GramKernelArgs.gramKernelArgs_realTuple a b k
  have hgap (i) : η / 2 ≤ successiveDiffs (fun k : Fin (n + n' - 1 + 1) => reflectAppend a b (Fin.cast hq k)) i 0 := by
    have hs := GramArgsInShiftedTubes.holds n n' η hη0 hη1 hN (realTuple a)
      ((ShiftedTubeCoords.embedPlaneTuple_mem_iff _ _ a).2 ha) (realTuple b)
      ((ShiftedTubeCoords.embedPlaneTuple_mem_iff _ _ b).2 hb)
    rw [hargs, ShiftedTubeCoords.shiftedForwardTubePow_eq] at hs
    simpa only [ShiftedTubeCoords.re_lightConePlus_embedPlane] using (hs i).1.le
  obtain ⟨hdis, hval⟩ := (hPη.2 (n + n' - 1) (fun k => gramLabelOrder φ φ' (Fin.cast hq k))).2.2 _ hgap
  let W := f (reflectAppend a b) (gramLabelOrder φ φ')
  have hV : ComplexComponents W := ⟨by omega, fun k => hdis.mem (Fin.cast hq.symm k),
      fun ⦃k⦄ ⦃l⦄ hkl => hdis.disjoint (i := Fin.cast hq.symm k) (j := Fin.cast hq.symm l)
        (fun e => hkl (Fin.cast_injective hq.symm e))⟩
  have hW : Fin.append (fun i => timeFlip.actFn (f a φ i)) (f b φ') = W ∘ revLeft n n' := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp [W, f, revLeft, reflectAppend, gramLabelOrder, mirror_actFn_mollifierProduct (hδ.norm_eq j)]
    · simp [W, f, revLeft, reflectAppend, gramLabelOrder]
  rwa [hW, (hI m S d.base.sigma).1 (n + n') hN (revLeft n n') _ hV, ← complexTuple_cast hq W, hargs]
end YangMills.Construction.EuclideanFunctionals.MollifierInnerAtRealPoints
end
