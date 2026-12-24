import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Response.Frames.ChartVariationOnABond
import YangMills.Polymers.Contours.MovesOfFreeBondsForm
import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
section
open scoped Classical
noncomputable section
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames Estimates
namespace TopVariation
variable {F : BlockFrame}
theorem toImaginary_add (u v : EuclideanSpace ℝ (Fin 3)) :
    toImaginary (u + v) = toImaginary u + toImaginary v := by apply FreeBondMoves.toImaginary_add
theorem toImaginary_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    toImaginary (r • u) = r • toImaginary u := by apply FreeBondMoves.toImaginary_smul
theorem toImaginary_imaginaryCoords (y : imaginaryQuaternions) : toImaginary (imaginaryCoords y) = y :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.apply_symm_apply y
def topPerturbation (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) (V : F.GaugeField F.top) (τ : Fin 1 → ℝ) :
    F.GaugeField F.top := leftTranslate (ColdStepAtMirrorFrames.bondSpread (fun _ : Fin 1 => c) (fun _ => X) τ) V
theorem bondSpread_single {j : ℕ} (c : F.Site j × Fin 4) (X : imaginaryQuaternions) (τ : Fin 1 → ℝ)
    (y : F.Site j) (i : Fin 4) :
    ColdStepAtMirrorFrames.bondSpread (fun _ : Fin 1 => c) (fun _ => X) τ y i = τ 0 • (if c = (y, i) then X else 0) := by
  simp only [ColdStepAtMirrorFrames.bondSpread, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp
theorem leftTranslate_bondSpread_zero {j : ℕ} {W : F.GaugeField j} {k : ℕ} (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) : leftTranslate (ColdStepAtMirrorFrames.bondSpread c X 0) W = W :=
  ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero c X W
end TopVariation
open TopVariation in
theorem topVariationAlongField_proof
    (hSec : ChartSecondDerivBound) (hCov : BlocksCoverLowerLevel) : topVariationAlongField := by
  intro F s a ρA ρ m V Th hL hs hρ hTh hAn hroom G η c X hη hG
  have hsd : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  set v := interpolatedCoords s a ρA m V η with hv
  have hchart (x) (i) (h : ¬ IsAxialTreeBond (x, i)) : (x, i) ∈ chordBonds (finiteCells F) :=
    (hCov.mem_chordBonds_iff hL hsd (x, i)).2 h
  have hcoord (b : FrameChordBond F) : v b.1.1 b.1.2 = interpolatedFrame s a ρA m b.1 V + toImaginary (η b) :=
    congrArg (interpolatedFrame s a ρA m b.1 V + ·) (ExponentBoundSteps.stepCoordinates_of_chordBond η b)
  have hvsmall (b : FrameChordBond F) : ‖v b.1.1 b.1.2‖ ≤ 1 := by
    rw [hcoord b]; refine (norm_add_le _ _).trans ?_
    rw [ExponentBoundSteps.norm_toImaginary]; exact (add_le_add le_rfl (hη b).le).trans (hroom b.1 b.2)
  -- Absorb the moving top into the chord coordinates. Only crossings at c
  -- need a right translation, and all the other curves lift unchanged.
  let Vt (t : ℝ) := topPerturbation c X V (fun _ => t)
  let φ (b : FrameChordBond F) (t : ℝ) := interpolatedCoords s a ρA m (Vt t) η b.1.1 b.1.2
  let Q (b : F.Site F.depth × Fin 4) :=
    if IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c then X else 0
  let d (b : FrameChordBond F) := topVariationField Th s a ρA m c X b.1 (toImaginary (η b)) V
  have lift (b : FrameChordBond F) : ∃ ψ : ℝ → imaginaryQuaternions, ψ 0 = v b.1.1 b.1.2 ∧ HasDerivAt ψ (d b) 0 ∧
      ∀ t, expUnit (ψ t) = expUnit (φ b t) * expUnit (t • Q b.1) := by
    have h0 : φ b 0 = v b.1.1 b.1.2 := by
      have e : Vt 0 = V := leftTranslate_bondSpread_zero (fun _ : Fin 1 => c) (fun _ => X); simp only [φ, e, hv]
    have hφ : HasDerivAt (φ b)
        (bondDeriv (interpolatedFrame s a ρA m b.1) V (fun _ : Fin 1 => c) (fun _ => X)) 0 := by
      have ha := hAn b.1 b.2 1 (fun _ => c) (fun _ => X)
      exact (LineCalculus.hasDerivAt_finOneLine ha.differentiableAt).add_const (stepCoordinates η b.1.1 b.1.2)
    by_cases h : IsCrossingBond b.1 ∧ (enclosingCell b.1.1, b.1.2) = c
    · have hπ := lt_of_le_of_lt (hvsmall b) (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi)
      simpa only [d, topVariationField, Q, if_pos h, hcoord b] using hTh _ X hπ _ _ h0 hφ
    · refine ⟨φ b, h0, ?_, fun t => ?_⟩
      · simpa only [d, topVariationField, if_neg h, add_zero] using! hφ
      · simp only [Q, if_neg h, smul_zero, expUnit_at_zero, mul_one]
  choose ψ h0 hψ hexp using lift
  let ζ (t : ℝ) : StepVariable (finiteCells F) := fun b => imaginaryCoords (ψ b t - interpolatedFrame s a ρA m b.1 V)
  let z : StepVariable (finiteCells F) := fun b => imaginaryCoords (d b)
  have hζ0 : ζ 0 = η := funext fun b => by
    unfold ζ
    rw [h0 b, hcoord b, add_sub_cancel_left]; exact bondImaginaryIsometry.symm_apply_apply (η b)
  have hζ : HasDerivAt ζ z 0 := by
    let I := bondImaginaryIsometry.symm.toLinearIsometry.toContinuousLinearMap
    exact hasDerivAt_pi.2 fun b => I.hasFDerivAt.comp_hasDerivAt 0 ((hψ b).sub_const (interpolatedFrame s a ρA m b.1 V))
  have hfield (t : ℝ) : interpolatedField s a ρA m V (ζ t) = interpolatedField s a ρA m (Vt t) η := by
    have he (b : FrameChordBond F) : expUnit (interpolatedCoords s a ρA m V (ζ t) b.1.1 b.1.2) =
        expUnit (interpolatedCoords s a ρA m (Vt t) η b.1.1 b.1.2) * expUnit (t • Q b.1) := by
      rw [interpolatedCoords, ExponentBoundSteps.stepCoordinates_of_chordBond (ζ t) b]; unfold ζ
      rw [toImaginary_imaginaryCoords, add_comm _ (ψ b t - _), sub_add_cancel]; exact hexp b t
    funext x i; simp only [interpolatedField, chartedField]
    by_cases hc : IsCrossingBond (x, i)
    · rw [if_pos hc, if_pos hc, he ⟨(x, i), hchart x i (fun ht => ht.1 hc)⟩]
      simp [Vt, topPerturbation, leftTranslate, bondSpread_single, Q, hc, mul_assoc, eq_comm]
    · rw [if_neg hc, if_neg hc]; by_cases ht : IsAxialTreeBond (x, i)
      · simp [ht]
      · rw [if_neg ht, if_neg ht]; simpa [Q, hc, expUnit_at_zero] using he ⟨(x, i), hchart x i ht⟩
  have offset (ζ : StepVariable (finiteCells F)) :
      interpolatedCoords s a ρA m V (η + ζ) = fun x i => v x i + stepCoordinates ζ x i := by
    funext x i
    simp only [hv, interpolatedCoords, ColdStepAtMirrorFrames.HessianConvexity.stepCoordinates_add, add_assoc]
  obtain ⟨_, _, _, hsec⟩ := hSec; have hread := (hsec F V v ℝ G (fun b hb => hvsmall ⟨b, hb⟩) hG).1
  have hshift : (fun ζ => G (interpolatedField s a ρA m V ζ)) = fun ζ => readInChart G v V (ζ - η) := funext fun ζ => by
    unfold readInChart interpolatedField; rw [← offset, show η + (ζ - η) = ζ by abel]
  have hd : DifferentiableAt ℝ (fun ζ => G (interpolatedField s a ρA m V ζ)) η := by
    rw [hshift]
    refine DifferentiableAt.comp (g := readInChart G v V) (f := fun ζ => ζ - η) η ?_ (differentiableAt_id.sub_const η)
    simpa only [sub_self] using hread.differentiableAt (by simp)
  -- Differentiate the lifted curve in the fixed chart.
  let A (t : ℝ) := G (interpolatedField s a ρA m V (ζ t))
  have hA : HasDerivAt A (fderiv ℝ (fun ξ => G (interpolatedField s a ρA m V ξ)) η z) 0 := by
    exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hζ hζ0.symm
  let P : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have e : (fun τ => G (interpolatedField s a ρA m (topPerturbation c X V τ) η)) = A ∘ P := funext fun τ => by
    have hτ : (fun _ : Fin 1 => P τ) = τ := funext fun i => by rw [Subsingleton.elim i 0] <;> rfl
    simp only [A, Function.comp_apply, hfield, Vt, hτ]
  unfold bondDeriv; rw [iteratedFDeriv_one_apply]
  change fderiv ℝ (fun τ => G (interpolatedField s a ρA m (topPerturbation c X V τ) η)) 0 (Pi.single 0 1) = _
  rw [e, (hA.comp_hasFDerivAt_of_eq (0 : Fin 1 → ℝ) P.hasFDerivAt rfl).fderiv]
  simp only [_root_.smul_apply, P, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  simp only [bondPartialDeriv, bondVariation]; rw [← map_sum]
  congr 1; exact (Finset.univ_sum_single z).symm
end YangMills.Construction.Interpolation
end

namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation Estimates
namespace TopVariationFieldDecay
variable {F : BlockFrame}

private theorem first_derivative_comp_apply {E G H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → G} {g : G → H} {x : E} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) (v : Fin 1 → E) :
    iteratedFDeriv ℝ 1 (g ∘ f) x v = fderiv ℝ g (f x) (fderiv ℝ f x (v 0)) := by
  rw [iteratedFDeriv_one_apply, fderiv_comp x hg hf, ContinuousLinearMap.comp_apply]

theorem shifted_term_bound {k : ℕ} {Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions}
    {CT r : ℝ} {K : ℕ → ℝ} (f : F.GaugeField F.top → imaginaryQuaternions)
    (V : F.GaugeField F.top) (z : F.Cell) (c' : Fin k → F.Site F.top × Fin 4) (X' : Fin k → imaginaryQuaternions)
    (u X : imaginaryQuaternions) (hk : k ≤ 2) (hr : 0 ≤ r) (hK : ∀ k, 0 ≤ K k) (hCT : 0 ≤ CT)
    (hTh : ∀ w : imaginaryQuaternions, ‖w‖ ≤ 1 → ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) Th w)
    (hb : ∀ (w : imaginaryQuaternions) (j : ℕ), ‖w‖ ≤ 1 → j ≤ 2 → ‖iteratedFDeriv ℝ j Th w‖ ≤ CT)
    (h3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (fun τ : Fin k → ℝ => f (leftTranslate (bondSpread c' X' τ) V)) 0)
    (h3₁ : ∀ (i : ℕ) (cs : Fin i → F.Site F.top × Fin 4) (Xs : Fin i → imaginaryQuaternions), 1 ≤ i →
      AreUnitVectors Xs → ‖bondDeriv f V cs Xs‖ ≤ K i * Real.exp (-(r * bondListDistance z cs)))
    (hu : ‖f V + u‖ ≤ 1) (hX : ‖X‖ = 1) (hX' : AreUnitVectors X') :
    ‖iteratedFDeriv ℝ k (fun τ : Fin k → ℝ => Th (f (leftTranslate (bondSpread c' X' τ) V) + u) X) 0
      (fun l => Pi.single l 1)‖ ≤ CT * (1 + K 1 + K 1 ^ 2 + K 2) * Real.exp (-(r * bondListDistance z c')) := by
  set Ψ : (Fin k → ℝ) → imaginaryQuaternions := fun τ => f (leftTranslate (bondSpread c' X' τ) V) with hΨ
  set φ : (Fin k → ℝ) → imaginaryQuaternions := fun τ => Ψ τ + u with hφ
  have hφ0 : φ 0 = f V + u := by simp only [hφ, hΨ, TopVariation.leftTranslate_bondSpread_zero]
  have hφ1 : ‖φ 0‖ ≤ 1 := by rw [hφ0]; exact hu
  have hφs : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) φ 0 := h3.add contDiffAt_const
  have hφ2 : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) φ 0 := hφs.of_le (by norm_num)
  have hT := hTh _ hφ1
  -- Differentiate the operator-valued composition before evaluating at X.
  let ev := ContinuousLinearMap.apply ℝ imaginaryQuaternions X
  change ‖iteratedFDeriv ℝ k (ev ∘ (Th ∘ φ)) 0 (fun l => Pi.single l 1)‖ ≤ _
  rw [ev.iteratedFDeriv_comp_left (hT.comp 0 hφ2) (i := k) (by exact_mod_cast hk)]
  let B := iteratedFDeriv ℝ k (Th ∘ φ) 0 (fun l => Pi.single l 1)
  have hBX := B.le_opNorm X; rw [hX, mul_one] at hBX
  refine hBX.trans ?_; unfold B
  have firstBound (u) : ‖fderiv ℝ Th (φ 0) u‖ ≤ CT * ‖u‖ := by
    have h := (iteratedFDeriv ℝ 1 Th (φ 0)).le_opNorm ![u]; rw [iteratedFDeriv_one_apply, Fin.prod_univ_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hb _ 1 hφ1 (by decide)) (norm_nonneg _))
  have hd : DifferentiableAt ℝ Ψ 0 := h3.differentiableAt (by simp)
  have hfun : fderiv ℝ φ = fderiv ℝ Ψ := funext fun y => by simp only [hφ]; rw [fderiv_add_const]
  have hone (l : Fin k) : ‖fderiv ℝ φ 0 (Pi.single l 1)‖ ≤ K 1 * Real.exp (-(r * cellSupDist z (c' l).1)) := by
    rw [hfun, ColdStepAtMirrorFrames.Subfamily.fderiv_bondSpread_single f V c' X' l hd]
    have := h3₁ 1 (fun _ => c' l) (fun _ => X' l) le_rfl (fun _ => hX' l)
    have e : bondListDistance z (fun _ : Fin 1 => c' l) = cellSupDist z (c' l).1 := by simp [bondListDistance]
    rwa [e] at this
  have hK1 := hK 1; have hK2 := hK 2
  have hK₁ : K 1 ≤ 1 + K 1 + K 1 ^ 2 + K 2 := by nlinarith [sq_nonneg (K 1)]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · have h0 := hb _ 0 hφ1 (by decide); rw [norm_iteratedFDeriv_zero] at h0
    simpa [bondListDistance, iteratedFDeriv_zero_apply] using
      h0.trans (le_mul_of_one_le_right hCT (show 1 ≤ 1 + K 1 + K 1 ^ 2 + K 2 by nlinarith [sq_nonneg (K 1)]))
  · rw [first_derivative_comp_apply (g := Th) (f := φ) (hT.differentiableAt (by simp))
      (hφ2.differentiableAt (by simp)), mul_assoc CT]
    rw [show bondListDistance z c' = cellSupDist z (c' 0).1 by simp [bondListDistance]]
    exact (firstBound _).trans (mul_le_mul_of_nonneg_left
      ((hone 0).trans (mul_le_mul_of_nonneg_right hK₁ (Real.exp_pos _).le)) hCT)
  · rw [iteratedFDeriv_two_apply]
    rw [LineCalculus.second_fderiv_of_eventuallyEq_comp (g := Th) (h := φ) Filter.EventuallyEq.rfl hT hφ2 _ _]
    have secondBound (u v) : ‖iteratedFDeriv ℝ 2 Th (φ 0) ![u, v]‖ ≤ CT * (‖u‖ * ‖v‖) := by
      have h := (iteratedFDeriv ℝ 2 Th (φ 0)).le_opNorm ![u, v]; rw [Fin.prod_univ_two] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hb _ 2 hφ1 le_rfl) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    simp only [ChainRuleSteps.iteratedFDeriv_two_vecCons] at secondBound
    have e2 : fderiv ℝ (fderiv ℝ φ) 0 (Pi.single 0 1) (Pi.single 1 1) = bondDeriv f V c' X' := by
      rw [hfun]; unfold bondDeriv; rw [iteratedFDeriv_two_apply]
    refine (norm_add_le (_ : imaginaryQuaternions →L[ℝ] imaginaryQuaternions) _).trans ?_
    refine (add_le_add (secondBound _ _) (firstBound _)).trans ?_; rw [← mul_add, e2]
    -- The product decays at the sum of the two single-site distances.
    have hsum : bondListDistance z c' ≤ cellSupDist z (c' 0).1 + cellSupDist z (c' 1).1 := by
      refine Finset.sup_le fun l _ => ?_
      fin_cases l <;> simp
    have hdist : (bondListDistance z c' : ℝ) ≤
        (cellSupDist z (c' 0).1 : ℝ) + cellSupDist z (c' 1).1 := by exact_mod_cast hsum
    have hprod := mul_le_mul (hone 0) (hone 1) (norm_nonneg _) (by positivity)
    rw [mul_mul_mul_comm, ← Real.exp_add, ← sq] at hprod
    have hdec := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -(r * (cellSupDist z (c' 0).1 : ℝ)) + -(r * (cellSupDist z (c' 1).1 : ℝ)) ≤
        -(r * (bondListDistance z c' : ℝ)) by nlinarith)) (sq_nonneg (K 1))
    rw [mul_assoc CT]; apply mul_le_mul_of_nonneg_left _ hCT
    refine (add_le_add (hprod.trans hdec) (h3₁ 2 c' X' (by omega) hX')).trans ?_
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
end TopVariationFieldDecay
end YangMills.Construction
end
open scoped Topology Quaternion
open Set
set_option linter.unusedSectionVars false
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative
open scoped Classical
variable {F : BlockFrame}
private theorem interpolatedCoords_add_single (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) (t : ℝ)
    (b : FrameChordBond F) (e : EuclideanSpace ℝ (Fin 3)) : open Classical in
    interpolatedCoords s a ρA m V (ζ + t • (Pi.single b e : StepVariable (finiteCells F))) =
      Function.update (interpolatedCoords s a ρA m V ζ) b.1.1
        (Function.update (interpolatedCoords s a ρA m V ζ b.1.1) b.1.2
          (interpolatedCoords s a ρA m V ζ b.1.1 b.1.2 + t • toImaginary e)) := by
  rw [← ExponentConvexity.imaginaryCLM_apply, ← ExponentConvexity.add_stepCoordinates_eq_update]
  funext z i
  simp only [interpolatedCoords, bondVariation, add_assoc]
  exact congrArg (interpolatedFrame s a ρA m (z, i) V + ·)
    ((stepCoordinateMap (finiteCells F) z i).map_add ζ (t • Pi.single b e))
theorem chartedSlope_eq_fderiv (s a ρA : ℝ) (m k : ℕ) (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (p : StepVariable (finiteCells F) × (Fin k → ℝ)) (b : FrameChordBond F)
    (e : EuclideanSpace ℝ (Fin 3)) (hd : DifferentiableAt ℝ (rotatedEval (interpolatedEnergy s a ρA m) V c X) p) :
    chartedSlope a (interpolatedCoords s a ρA m (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X p.2) V) p.1)
      (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X p.2) V) b.1 (toImaginary e) =
      fderiv ℝ (rotatedEval (interpolatedEnergy s a ρA m) V c X) p (Pi.single b e, 0) := by
  set W := leftTranslate (ColdStepAtMirrorFrames.bondSpread c X p.2) V
  have e1 : (fun t : ℝ => chartedEnergy a (Function.update
      (interpolatedCoords s a ρA m W p.1) b.1.1
      (Function.update (interpolatedCoords s a ρA m W p.1 b.1.1) b.1.2
        (interpolatedCoords s a ρA m W p.1 b.1.1 b.1.2 + t • toImaginary e))) W) =
      fun t : ℝ => rotatedEval (interpolatedEnergy s a ρA m) V c X (p + t • ((Pi.single b e, 0) :
        StepVariable (finiteCells F) × (Fin k → ℝ))) := funext fun t => by
    simp only [rotatedEval, interpolatedEnergy, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_zero, add_zero]
    rw [interpolatedCoords_add_single]
  unfold chartedSlope
  simpa only [e1, lineDeriv] using hd.lineDeriv_eq_fderiv
theorem cellExponentRotatedEval_holds : cellExponentRotatedEvalStatement := by
  refine ⟨?_, ?_⟩
  swap
  · intro F s a ρA m k V c X τ b e hd
    have hz (V' : F.GaugeField F.top) : interpolatedCoords s a ρA m V' (0 : StepVariable (finiteCells F)) =
        fun z i => interpolatedFrame s a ρA m (z, i) V' :=
      shiftCoordinates_zero F (fun z i => interpolatedFrame s a ρA m (z, i) V')
    simpa only [hz, interpolatedSlope] using chartedSlope_eq_fderiv s a ρA m k V c X (0, τ) b e hd
  intro F s a ρA x m Y V η k c X hs
  have hn : ∀ᶠ p in 𝓝 ((η, 0) : StepVariable (finiteCells F) × (Fin k → ℝ)), ∀ v ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (rotatedEval (interpolatedEnergy s a ρA m) V c X) (v • p.1, p.2) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro v hv; have h := (hs v hv).eventually (by simp)
    suffices hc : Filter.Tendsto (fun z : (StepVariable (finiteCells F) × (Fin k → ℝ)) × ℝ => (z.2 • z.1.1, z.1.2))
        (𝓝 ((η, 0), v)) (𝓝 (v • η, 0)) from hc.eventually h
    · exact (by fun_prop : Continuous fun z : (StepVariable (finiteCells F) × (Fin k → ℝ)) × ℝ =>
              (z.2 • z.1.1, z.1.2)).tendsto ((η, 0), v)
  filter_upwards [hn] with p hp
  simp only [rotatedEval, interpolatedBlockExponent, rayGradientSum, cellChordBonds, contourHaarGap,
    haarGapExcess, interpolatedHaarLogRatio]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero]; congr 2; congr 1
  refine Finset.sum_congr rfl fun b _ => intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hv
  exact chartedSlope_eq_fderiv s a ρA m k V c X (v • p.1, p.2) b (p.1 b) ((hp v hv).differentiableAt (by simp))
end YangMills.Construction.Interpolation
