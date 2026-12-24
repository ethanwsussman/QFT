import YangMills.Expansion.CalculusOfTheLatticeRepresentativesProof
import YangMills.Moments.InsertionBoundOfAReconstructionFromTheBoundOnTheFreeSlabProof
import YangMills.Response.Schwinger.TuplesSpansAndActionsProof
import YangMills.Response.Schwinger.PlateBoundFromTheInsertionBoundWithDataProof
import YangMills.Moments.Model.CanonicalDecompositionAlongStatesProof
open Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace YangMills.Construction.SystemsWithFiveBounds
open SeparatedTuples
open R4TupleForms (singleTuple formalMulDefined_of_mem formalMul_mem)
open InfiniteLattice (AmbientSpace reflectionSeminorm timeConj)
open ChessboardTori (GridCell)
open ReflectionsAndOneInsertion (complexSmeared)
open InfiniteLattice.CutoffRepresentative.CentredCalculus (centredProductLinear_singleTuple)
open EuclideanFunctionals
open SlabInsertionTransfer MotionMulRules OneInsertionOperator
open Tower.OrthogonalMotions (isometryOfSpace_affine)
variable {D : ChessboardTori.ChessboardSetup}

private abbrev centred (ν : Measure D.GaugeField) : FormalSpan →ₗ[ℂ] CutoffLattice.FieldsAt D.L (D.K : ℕ) → ℂ :=
  InfiniteLattice.CutoffRepresentative.centredProductLinear D.L (D.K : ℕ) ν
private def reflectionSquare (l : ℝ) (P : FreeSep) : FreeSep := freeMul (flipConj P) (pullDown l P)

/-- Reflecting the lower vector at the base of a centred cell is just
reflecting the unshifted vector at time zero. -/
private theorem reflect_lowered {a l : ℝ} (t : InfiniteLattice.halfSpacingTimes a) (ht : (t : ℝ) = -(l / 2))
    (P : FreeSep) : pushSpan (InfiniteLattice.timeReflect t).toFun (conjugation (pullDown l P)) = flipConj P := by
  have h : (InfiniteLattice.timeReflect t).toFun =
      TimeAxis.timeReflection ∘ SeparatedTuples.translate (l • timeVec) := by
    funext x i; rw [Function.comp_apply, InfiniteLattice.timeReflect_apply, ht]
    fin_cases i <;> simp [TimeAxis.timeReflection, SeparatedTuples.translate,
      InfiniteLattice.timeAxis, PeriodicLattice.coordVec]
    ring
  rw [h, BasicFacts.pushSpan_comp isometryOfSpace_affine
    ReflectionPositivity.FormProperties.isEuclidIsometry_timeReflection (isEuclidIsometry_translate _),
    ← ReflectionPositivity.LatticeScalarProduct.conjugation_pushSpan,
    pushSpan_eq_actFree _ (invMap_translate_eq _), pushSpan_eq_actFree _ invMap_timeReflection_eq]
  change timeFlip.actFree (conjugation (liftOnce l (pullDown l P))) = _
  rw [liftOnce_pullDown]; rfl

private theorem exists_half_integer_origin (D : ChessboardTori.ChessboardSetup) {e : ℤ} {l : ℝ} (hl : l =
    (D.L : ℝ) ^ e) (hn : D.IsAdmissibleSide ((D.L : ℝ) ^ e)) : ∃ i : ℤ, -(l / 2) = D.mesh * ((i : ℝ) + 1 / 2) := by
  let g := D.gridOfSide e hn (fun _ => D.mesh * ((0 : ℤ) + 1 / 2 : ℝ)) (fun _ => ⟨0, rfl⟩)
  have hodd : Odd g.cellRatio := by
    have hL : Odd (D.L : ℤ) := by exact_mod_cast D.isAdmissible.1
    exact hL.pow
  obtain ⟨r, hr⟩ := hodd; refine ⟨-r - 1, ?_⟩
  rw [hl.trans g.cellSide_eq, hr]; push_cast; ring
private theorem norm_integral_insertion_le (hCalc : InfiniteLattice.CutoffRepresentative.CentredProductCalculus)
    {F : StatedSideFamily} {N : BoundConstants} (B : BoundsHoldAt F N) (hDL : D.L = F.L)
    (hdat : F.IsBoundedFlow D.K D.β)
    {ρ ν : Measure D.GaugeField} (hρ : ρ ∈ InfiniteLattice.periodicGibbsSet D.L D.K D.β)
    (hν : ν ∈ InfiniteLattice.periodicGibbsSet D.L D.K D.β)
    (hνt : ∀ u : InfiniteLattice.LatticePoint D.mesh, InfiniteLattice.IsSymmetricUnder ν (InfiniteLattice.shift u))
    (hνr : ∀ t : InfiniteLattice.halfSpacingTimes D.mesh,
      InfiniteLattice.IsSymmetricUnder ν (InfiniteLattice.timeReflect t))
    {l : ℝ} {e : ℤ} (hl : l = (D.L : ℝ) ^ e) (hl1 : l ≤ 1) (hn : D.IsAdmissibleSide ((D.L : ℝ) ^ e))
    (hδ : D.mesh / 2 < l / 2) {h : RealValued} (hh : IsC1c h)
    (hs : tsupport h ⊆ {x | TorusMetric.euclidNormVec x ≤ N.insertionRadiusRatio * l})
    {P Q : FreeSep} (hP : P ∈ finCombIn (upperOpenHalf l)) (hQ : Q ∈ finCombIn (upperOpenHalf l)) :
    ‖∫ U, centred ν (freeMul (freeMul (flipConj Q) (toFree [h])) P) U ∂ρ‖ ≤
      N.insertionConst * l ^ (-N.insertionExponent) * TestFunctions.sharpNormR4 F.M h *
        Real.sqrt (∫ U, centred ν (reflectionSquare l Q) U ∂ρ).re *
        Real.sqrt (∫ U, centred ν (reflectionSquare l P) U ∂ρ).re := by
  obtain ⟨⟨hprod, hconj⟩, hinv, hloc⟩ := hCalc D.toStandingParameters ν
  have hlpos : 0 < l := hl.symm ▸ zpow_pos (zero_lt_one.trans D.one_lt_factor) e
  let g : ChessboardTori.ReflectionGrid D :=
    D.gridOfSide e hn (fun _ => -(l / 2)) (fun _ => exists_half_integer_origin D hl hn)
  let c : GridCell D := ⟨g, hn, 0⟩
  have hcs : c.side = l := hl.symm
  have hcc : c.centre = 0 := funext fun μ => show -(l / 2) + c.side * ((0 : ℤ) : ℝ) + c.side / 2 = 0 by
    rw [hcs]; simp
  let t := c.baseTime
  have ht : (t : ℝ) = -(l / 2) := by change c.centre 3 - c.side / 2 = _; rw [hcc, hcs, Pi.zero_apply, zero_sub]
  let A (W : FreeSep) := centred ν (pullDown l W)
  have lower {W : FreeSep} (hW : W ∈ finCombIn (upperOpenHalf l)) := pullDown_mem l hW
  have hloc' {W : FreeSep} (hW : W ∈ finCombIn (upperOpenHalf l)) : A W ∈ InfiniteLattice.localObsAbove t := by
    apply hloc t (l/2) hδ
    exact finCombIn_mono (V := {x : R4 | (t : ℝ) + l / 2 ≤ x 3})
      (fun x hx => by simpa [ht] using (show 0 < x 3 from hx).le) (lower hW)
  have hrefl (W : FreeSep) : centred ν (flipConj W) = timeConj t (A W) := by
    rw [← reflect_lowered t ht W, ← hinv _ (hνr t)]; exact funext fun U => (hconj _ _).symm
  have hmul {S T : Set R4} (hd : Disjoint S T) {X Y : FreeSep}
      (hX : X ∈ finCombIn S) (hY : Y ∈ finCombIn T) : centred ν (freeMul X Y) = centred ν X * centred ν Y := by
    rw [← formalMul_eq_freeMul hd hX hY]; exact hprod _ _ (formalMulDefined_of_mem hd hX hY)
  have hroot {W : FreeSep} (hW : W ∈ finCombIn (upperOpenHalf l)) :
      reflectionSeminorm ρ t (A W) = Real.sqrt (∫ U, centred ν (reflectionSquare l W) U ∂ρ).re := by
    have hd : Disjoint {x : R4 | x 3 < -l} upperHalf :=
      Set.disjoint_left.2 fun x hx hx' => lt_asymm (show x 3 < -l from hx) ((neg_lt_zero.mpr hlpos).trans hx')
    rw [reflectionSquare, hmul hd (flipConj_mem_below hW) (lower hW), hrefl]; rfl
  have hcol : (c.timeShift 1).toFun = SeparatedTuples.translate (l • timeVec) := funext fun z => by
    change z + ((((1 : ℤ) : ℝ) * c.side) • ReflectionsAndOneInsertion.timeUnitVec) = z + l • timeVec
    rw [hcs, Int.cast_one, one_mul]; rfl
  have hshift : centred ν P = (c.timeShift 1).actOn (A P) := by
    have h2 := hinv (c.timeShift 1) (hνt _) (pullDown l P)
    rw [hcol, pushSpan_eq_actFree _ (invMap_translate_eq _)] at h2
    exact (h2.trans (congrArg (centred ν) (liftOnce_pullDown l P))).symm
  have hsingle : centred ν (toFree [h]) = fun U => complexSmeared D h U - ∫ V, complexSmeared D h V ∂ν := by
    change centred ν (toFree (singleTuple h hh).1) = _; rw [← basisVec_eq_toFree]
    refine funext fun U => (centredProductLinear_singleTuple (L := D.L) (K := D.K) ν h hh U).trans ?_
    simp only [complexSmeared, InfiniteLattice.CutoffRepresentative.centredSmearedField,
      Complex.ofReal_sub, integral_complex_ofReal]
    rfl
  have hsup : tsupport h ⊆ TestFunctions.closedBallR4 c.centre (N.insertionRadiusRatio * c.side) := by
    rw [hcc, hcs]; intro x hx
    change TorusMetric.euclidNormVec (x - 0) ≤ _; rw [sub_zero]; exact hs hx
  have hjl := Continuum.SeparatedFourTuples.SharpNormAndThickenings.isLipschitzFor_of_contDiff hh.1 hh.2
  have hmain := (B.insertion_le D hDL hdat c h hjl hsup (hcs.le.trans hl1)) ρ hρ ν hν
    _ (hloc' hP) _ (hloc' hQ)
  have hEm : toFree [h] ∈ finCombIn (timeSlab l) := by
    refine toFree_mem_finCombIn (InsertionForm.singleton_mem_sepIn hh (@fun x hx => ?_))
    refine (Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec x 3).trans_lt ((hs hx).trans_lt ?_)
    nlinarith [B.admissible_constants.insertionRadiusRatio_mem.2]
  have hd := InsertionForm.disjoint_lowerHalf_timeSlab (c := l)
  have hd' := Set.disjoint_union_left.mpr
    ⟨InsertionForm.disjoint_lowerHalf_upperHalf hlpos, InsertionForm.disjoint_timeSlab_upperHalf⟩
  have hQ' := flipConj_mem_below hQ
  have hboth : freeMul (flipConj Q) (toFree [h]) ∈ finCombIn (lowerHalf (-l) ∪ timeSlab l) := by
    rw [← formalMul_eq_freeMul hd hQ' hEm]; exact formalMul_mem hd hQ' hEm
  rw [hmul hd' hboth hP, hmul hd hQ' hEm, hsingle, hrefl, hshift, ← hroot hQ, ← hroot hP]; rwa [hcs] at hmain
open InfiniteLattice.CutoffRepresentative (centredProduct centredProductLinear)
open InfiniteLattice.CutoffRepresentative.CentredCalculus (centredProductLinear_basisVec)
open ReflectionPositivity.FormProperties (spanExtension_basisVec spanExtension_pushSpan_translate)
variable {F : StatedSideFamily} {N : BoundConstants} {σ : TupleFunctional}

/-- Extend the given moment limit to finite linear combinations. -/
private theorem tendsto_integral_span (W : WindowStates F) (hσ : W.HasLimit σ) (Ξ : FormalSpan) :
    (∀ j, Integrable (centredProductLinear F.L (W.K j) (W.ν j) Ξ) (W.ρ j)) ∧
    Tendsto (fun j => ∫ U, centredProductLinear F.L (W.K j) (W.ν j) Ξ U ∂W.ρ j) atTop (𝓝 (σ.spanExtension Ξ)) := by
  induction Ξ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨fun j => (hf.1 j).add (hg.1 j), (hf.2.add hg.2).congr fun j =>
      (integral_add (hf.1 j) (hg.1 j)).symm⟩
  | single X c =>
    have hint (j) : Integrable (centredProduct F.L (W.K j) (W.ν j) (TupleLists.ofList X)) (W.ρ j) := by
      have : IsProbabilityMeasure (W.ρ j) := (W.ρ_mem j).1.1
      exact (W.continuous_centredProduct j _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [show (Finsupp.single X c : FormalSpan) = c • basisVec X by simp [basisVec]]
    simp only [map_smul, spanExtension_basisVec, centredProductLinear_basisVec]
    have hX := hσ (TupleLists.ofList X); rw [LimitTheorem.evalOnMap, TupleLists.toList_ofList] at hX
    refine ⟨fun j => (hint j).ofReal.smul c, (hX.ofReal.const_smul c).congr fun j => ?_⟩
    simp only [Pi.smul_apply, integral_smul, integral_complex_ofReal]; rfl

private theorem reflectionSquare_norm {S : ConnFamily} (hτ : AgreesWithCenteredFn σ S) (htr : σ.IsTranslateInvariant)
    {m : SharpScale} (e : EuclidFunctionalWithRecon m S) {l : ℝ} (hl : 0 < l) {P : FreeSep} (hP : P ∈ finCombIn
    (upperOpenHalf l)) : Real.sqrt (σ.spanExtension (reflectionSquare l P)).re = heightNorm e (l / 2) P := by
  have hP' : P ∈ finCombIn (upperOpenHalf (l/2)) := finCombIn_mono (fun x hx => (half_lt_self hl).trans hx) hP
  rw [heightNorm, reconClass_of_mem e (pullDown_mem _ hP'), @norm_eq_sqrt_re_inner ℂ, e.recon.inner_cls]
  let v := (-(l/2)) • timeVec
  have he : shiftFree v (pullDown (l/2) P) = pullDown l P := by
    change shiftFree v (shiftFree v P) = _
    rw [shiftFree_add, show v + v = (-l) • timeVec by unfold v; module]
    rfl
  have hf : shiftFree v (flipConj (pullDown (l/2) P)) = flipConj P := by
    rw [shiftFree_flipConj, timeFlip_neg_smul_timeVec]; exact congrArg flipConj (liftOnce_pullDown _ _)
  change _ = Real.sqrt (centeredFnFree S (freeMul (flipConj (pullDown (l/2) P)) (pullDown (l/2) P))).re
  rw [← spanExtension_eq_centeredFnFree hτ, ← spanExtension_pushSpan_translate htr v
    (freeMul (flipConj (pullDown (l/2) P)) (pullDown (l/2) P)),
    pushSpan_eq_actFree _ (invMap_translate_eq _), TupleRules.actFree_freeMul, hf, he]
  rfl

variable (W : WindowStates F) (hCalc : InfiniteLattice.CutoffRepresentative.CentredProductCalculus)
    (hG : InfiniteLattice.PeriodicGibbsAtSpacing.Statement)
    (B : BoundsHoldAt F N) (hσ : W.HasLimit σ) (htr : σ.IsTranslateInvariant)
    {S : ConnFamily} (hτ : AgreesWithCenteredFn σ S) (r : EuclidFunctionalWithRecon ⟨F.M, F.one_le_M⟩ S)
include hCalc hG B hσ htr hτ
private theorem norm_insertion_cell
    {e : ℤ} {l : ℝ} (hl : l = (F.L : ℝ) ^ e) (hl1 : l ≤ 1) {h : RealValued} (hh : IsC1c h)
    (hs : tsupport h ⊆ {x | TorusMetric.euclidNormVec x ≤ N.insertionRadiusRatio * l})
    {P Q : FreeSep} (hP : P ∈ finCombIn (upperOpenHalf l)) (hQ : Q ∈ finCombIn (upperOpenHalf l)) :
    ‖insertion S Q (fun x => (h x : ℂ)) P‖ ≤
      N.insertionConst * l ^ (-N.insertionExponent) * TestFunctions.sharpNormR4 F.M h *
        heightNorm r (l / 2) Q * heightNorm r (l / 2) P := by
  have hL : 1 < (F.L : ℝ) := by exact_mod_cast F.admissible.two_le
  have hlpos : 0 < l := hl.symm ▸ zpow_pos (zero_lt_one.trans hL) e
  have hsp : Tendsto (fun j => W.mesh j) atTop (𝓝 0) :=
    (ReflectionPositivity.LimitSymmetryArgument.tendsto_refinedSpacing_zero F.admissible.two_le).comp (tendsto_K_coe W)
  have hsingle : singleComponent (fun x => (h x : ℂ)) = toFree [h] := InsertionForm.singleComponent_ofRealFn h
  rw [insertion, freeMul3, hsingle, ← spanExtension_eq_centeredFnFree hτ,
    ← reflectionSquare_norm hτ htr r hlpos hQ, ← reflectionSquare_norm hτ htr r hlpos hP]
  have t1 := (tendsto_integral_span W hσ (freeMul (freeMul (flipConj Q) (toFree [h])) P)).2
  have t2 := (tendsto_integral_span W hσ (reflectionSquare l Q)).2
  have t3 := (tendsto_integral_span W hσ (reflectionSquare l P)).2
  have hlim₂ := (t2.re.sqrt.const_mul
    (N.insertionConst * l ^ (-N.insertionExponent) * TestFunctions.sharpNormR4 F.M h)).mul t3.re.sqrt
  -- One mesh threshold guarantees an admissible side and both support margins.
  have small : 0 < min (l / (F.L : ℝ) ^ 2) l := lt_min (by positivity) (by positivity)
  refine le_of_tendsto_of_tendsto t1.norm hlim₂ ?_
  filter_upwards [hsp.eventually (gt_mem_nhds small)] with j hj
  obtain ⟨hj1, hj2⟩ := lt_min_iff.mp hj
  let D : ChessboardTori.ChessboardSetup := ⟨⟨F.L, F.admissible, W.K j, 1⟩, W.β j, W.β_pos j⟩
  have hn : D.IsAdmissibleSide ((D.L : ℝ) ^ e) := ⟨⟨e, rfl⟩, by
    rw [(hl.symm : (D.L : ℝ) ^ e = l)]
    exact hj1.le⟩
  have hmargin : D.mesh / 2 < l / 2 := div_lt_div_of_pos_right hj2 two_pos
  have : IsProbabilityMeasure (W.ν j) := (W.ν_mem j).1.1
  have hν := hG _ (W.mesh_pos j) _ (W.β_pos j) _ (W.ν_mem j)
  exact norm_integral_insertion_le (D := D) hCalc B rfl (W.isBoundedFlow j) (ρ := W.ρ j) (ν := W.ν j)
    (W.ρ_mem j) (W.ν_mem j) hν.1 (fun t => hν.2.1 (InfiniteLattice.timeReflect t)) hl hl1 hn hmargin hh hs hP hQ

/-- Use one grid cell centred at the origin. Its base is a reflection
plane since the ratio of side length to mesh is odd. The gap to the
cell faces costs only a cone contraction on each external vector. -/
theorem WindowStates.insertionBound (hcone : r.ConeCondition) : ∃ p C c, InsertionBoundHolds r p C c := by
  have hN := B.admissible_constants; have hL : (13 : ℝ) ≤ F.L := by exact_mod_cast F.admissible.2
  have hL1 : (1 : ℝ) < F.L := by linarith
  let d := 1 / (4 * (F.L : ℝ))
  have hd : 0 < d := by unfold d; positivity
  have hC := hN.insertionConst_nonneg; have hR := hN.insertionRadiusRatio_mem.1
  have hc : N.insertionRadiusRatio * d < 1/8 := by
    unfold d; rw [← mul_div_assoc, mul_one]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith [hN.insertionRadiusRatio_mem.2])
  refine ⟨N.insertionExponent, N.insertionConst * d ^ (-N.insertionExponent),
    N.insertionRadiusRatio * d, hN.insertionExponent_nonneg, by positivity, by positivity, hc, ?_⟩
  intro η hη hη1 k hk hs P hP Q hQ
  obtain ⟨e, he1, he2⟩ := exists_mem_Ico_zpow (show 0 < η / 4 by positivity) hL1
  let l := (F.L : ℝ) ^ e; have hl : 0 < l := zpow_pos (by positivity) _
  have hlη : l ≤ η / 4 := he1
  have hlow : d * η ≤ l := by
    rw [show d = 1 / (4 * (F.L : ℝ)) from rfl, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    rw [zpow_add_one₀ (by positivity : (F.L : ℝ) ≠ 0)] at he2; unfold l; linarith
  have hsub : {x : R4 | η/4 < x 3} ⊆ upperOpenHalf l := fun _ hx => hlη.trans_lt hx
  have hrad : N.insertionRadiusRatio * d * η ≤ N.insertionRadiusRatio * l := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow hR.le
  have hb := norm_insertion_cell W hCalc hG B hσ htr hτ r (e := e) (l := l)
    rfl (by linarith) hk (fun _ hx => le_trans (hs hx) hrad)
    (finCombIn_mono hsub hQ) (finCombIn_mono hsub hP)
  have hpow : l ^ (-N.insertionExponent) ≤ d ^ (-N.insertionExponent) * η ^ (-N.insertionExponent) := by
    rw [← Real.mul_rpow hd.le hη.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.mpr hN.insertionExponent_nonneg)
  have hs0 := sharpNormR4_nonneg F.M k; have hmargin : l / 2 < η / 4 := by linarith
  have hc₁ := PlateAverages.heightNorm_mono hcone hmargin hP
  have hc₂ := PlateAverages.heightNorm_mono hcone hmargin hQ
  have hb' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) hs0
  rw [mul_assoc N.insertionConst (d ^ (-N.insertionExponent))]
  have hnonneg := mul_nonneg (mul_nonneg hC (mul_nonneg
    (Real.rpow_nonneg hd.le (-N.insertionExponent)) (Real.rpow_nonneg hη.le (-N.insertionExponent)))) hs0
  exact hb.trans (mul_le_mul (mul_le_mul hb' hc₁ (norm_nonneg _) hnonneg) hc₂
    (norm_nonneg _) (mul_nonneg hnonneg (norm_nonneg _)))
end YangMills.Construction.SystemsWithFiveBounds
end
