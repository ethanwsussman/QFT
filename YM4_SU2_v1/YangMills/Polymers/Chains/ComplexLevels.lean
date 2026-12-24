import YangMills.Polymers.Chains.ComplexContours
noncomputable section
open scoped Quaternion Matrix.Norms.L2Operator
namespace YangMills.Construction.ComplexRemainders
open BlockAverages ComplexContours LatticePaths BlockLines LatticeFractionalIntegration
variable {F : BlockFrame} {j : ℕ}
theorem pathBondsSatisfy_axisPath {Q : F.Site j → Fin 4 → Prop} (x : F.Site j) (hb : ∀ v ∈ centredCube F.blockSide,
    ∀ k, v + Pi.single k 1 ∈ centredCube F.blockSide → Q (x + siteOfCoords j v) k) {h : Lattice4}
    (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : PathBondsSatisfy Q x (axisPath h π) := by
  have h2 := ChartCoordinates.pathBondsSatisfy_of_allAlong (Q := Q) x (P := fun v => v ∈ centredCube F.blockSide)
    (fun v k a b => hb v a k b) (allAlong_axisPath_in_centredCube hh π)
  rwa [siteOfCoords_zero, add_zero] at h2
theorem pathBondsSatisfy_replicate {Q : F.Site j → Fin 4 → Prop} (x : F.Site j) (i : Fin 4) (m : ℕ) (h : ∀ r ∈
    Finset.range m, Q (x + (r : ℤ) • unitStep j i) i) : PathBondsSatisfy Q x (List.replicate m (i, true)) := by
  induction m generalizing x with
  | zero => simp [PathBondsSatisfy]
  | succ m ih =>
    rw [List.replicate_succ, PathBondsSatisfy]
    refine ⟨by simpa [crossedBond] using h 0 (by simp), ih _ fun r hr => ?_⟩
    have e : x + BlockAverages.stepDisplacement j (i, true) + (r : ℤ) • unitStep j i =
        x + ((r + 1 : ℕ) : ℤ) • unitStep j i := by
      simp only [BlockAverages.stepDisplacement, ite_true, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    rw [e]; exact h (r + 1) (by simpa using hr)
end YangMills.Construction.ComplexRemainders
namespace YangMills.Construction.ComplexChainStep
open BlockAverages ComplexContours ComplexifiedQuaternions LatticePaths LatticeFractionalIntegration
variable {F : BlockFrame} {j : ℕ}
theorem norm_relativeHolonomy_sub_one_le_of_length_le {X : F.ComplexField j} {R : F.GaugeField j} {t : ℝ}
    (ht : 0 ≤ t) {x : F.Site j} {l : List PathStep} (h : PathNearReal X R t x l)
    {m : ℕ} (hl : l.length ≤ m) (hm : 2 * (m : ℝ) * t ≤ 1) : ‖relativeHolonomy X R x l - 1‖ ≤ 2 * (m : ℝ) * t := by
  have hlen := mul_le_mul_of_nonneg_right (show (l.length : ℝ) ≤ m by exact_mod_cast hl) ht
  exact ((pathApprox h).dist (by linarith)).trans (by linarith)
def conjAdjugate (w : UnitQuaternion) : ComplexQuat →ₗ[ℂ] ComplexQuat where
  toFun e := conjByUnit w (Matrix.adjugate e)
  map_add' a b := by rw [adjugate_map_add, conjByUnit_add]
  map_smul' z a := by rw [adjugate_map_smul, conjByUnit_smul]; rfl
theorem blockContourMean_mul_right (b : ComplexQuat) (f : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat) :
    blockContourMean F f * b = blockContourMean F (fun h π => f h π * b) :=
  map_blockContourMean (LinearMap.mulRight ℂ b) f
theorem norm_trace_le_sq_of_det_one_add {A : ComplexQuat} {τ : ℝ} (hA : ‖A‖ ≤ τ)
    (hd : ((1 : ComplexQuat) + A).det = 1) : ‖A.trace‖ ≤ τ ^ 2 := by
  have h1 := det_one_add A; rw [hd] at h1
  have h2 : A.trace = - A.det := by
    suffices A.trace + A.det = 0 from eq_neg_of_add_eq_zero_left this
    · simpa using h1.symm
  rw [h2, norm_neg]; refine (norm_det_le A).trans ?_
  have := norm_nonneg A; gcongr
private theorem mean_polarUnit_inv (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) : blockContourMean F (fun h π =>
    ofUnit (pathHolonomy R (refineSite c.1) (bondContour F.blockSide h π c.2) * (polarUnit (contourAverage R c))⁻¹)) =
    ((‖contourAverage R c‖ : ℝ) : ℂ) • (1 : ComplexQuat) := by
  simp only [ofUnit_mul, ← complexPathHolonomy_complexify]; rw [← blockContourMean_mul_right]
  change complexContourAverage (complexifyField R) c * _ = _
  rw [complexContourAverage_complexify, ofQuat_mul_ofUnit_polarUnit_inv]
theorem abs_norm_contourAverage_sub_one_le (hodd : Odd F.blockSide) {R : F.GaugeField j} {σ : ℝ}
    {c : F.Site (j + 1) × Fin 4} (href : ContoursCloseAt R c σ) : |‖contourAverage R c‖ - 1| ≤ σ := by
  have h := norm_blockContourMean_le hodd href
  rw [blockContourMean_sub, blockContourMean_const hodd, mean_polarUnit_inv] at h
  have e (r : ℝ) : (r : ℂ) • (1 : ComplexQuat) - 1 = ((r - 1 : ℝ) : ℂ) • (1 : ComplexQuat) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rwa [e, norm_smul, CStarRing.norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
theorem legBounds (hodd : Odd F.blockSide) {X : F.ComplexField j}
    {R : F.GaugeField j} {t : ℝ} (ht : 0 ≤ t) (hτ : 4 * (F.blockSide : ℝ) * t ≤ 1) {y : F.Site (j + 1)}
    (hp : ∀ h ∈ centredCube F.blockSide, ∀ π, PathNearReal X R t (refineSite y) (axisPath h π)) :
    ‖complexRelativePathAverage X R y - 1‖ ≤ 4 * (F.blockSide : ℝ) * t ∧
    ‖(complexRelativePathAverage X R y - 1).trace‖ ≤ (4 * (F.blockSide : ℝ) * t) ^ 2 ∧
    ∀ h ∈ centredCube F.blockSide, ∀ π,
      ‖relativeHolonomy X R (refineSite y) (axisPath h π) - 1‖ ≤ 4 * (F.blockSide : ℝ) * t := by
  let A h π := relativeHolonomy X R (refineSite y) (axisPath h π) - 1
  have hA : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖A h π‖ ≤ 4 * (F.blockSide : ℝ) * t := fun h hh π => by
    refine (norm_relativeHolonomy_sub_one_le_of_length_le ht (hp h hh π)
      (length_axisPath_le F.blockSide h hh π) (by push_cast; linarith)).trans (le_of_eq ?_)
    push_cast; ring
  have he : complexRelativePathAverage X R y - 1 = blockContourMean F A := by
    unfold A; rw [blockContourMean_sub, blockContourMean_const hodd]; rfl
  refine he.symm ▸ ⟨norm_blockContourMean_le hodd hA, ?_, hA⟩
  have htr : (blockContourMean F A).trace = blockContourMean F (fun h π => (A h π).trace) :=
    map_blockContourMean (Matrix.traceLinearMap (Fin 2) ℂ ℂ) A
  rw [htr]; refine norm_blockContourMean_le hodd fun h hh π => norm_trace_le_sq_of_det_one_add (hA h hh π) ?_
  simpa only [A, add_sub_cancel] using det_relativeHolonomy (hp h hh π)
theorem norm_gaugedAverage_mul_sub_le (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    {X : F.ComplexField j} {R : F.GaugeField j} {t σ : ℝ}
    {c : F.Site (j + 1) × Fin 4} (ht : 0 ≤ t) (hσ : σ ≤ 1 / 8) (hτ : 4 * (F.blockSide : ℝ) * t ≤ 1 / 32)
    (hg : ContoursNearReal X R t σ c) :
    ‖complexGaugedContourAverage X (complexBalancingGauge X R) c * ofUnit (polarUnit (contourAverage R c))⁻¹ -
        ((‖contourAverage R c‖ : ℝ) : ℂ) • (1 : ComplexQuat) - transportedAverage R (linkDeviation X R) c‖ ≤
      205 * (4 * (F.blockSide : ℝ) * t) ^ 2 + 19 * σ * (4 * (F.blockSide : ℝ) * t) := by
  set τ : ℝ := 4 * (F.blockSide : ℝ) * t with hτd
  set w : UnitQuaternion := polarUnit (contourAverage R c) with hw
  set r : ℝ := ‖contourAverage R c‖ with hr
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hτ0 : 0 ≤ τ := by positivity
  have hm1 : 2 * ((F.blockSide : ℕ) : ℝ) * t ≤ 1 := by nlinarith
  set x0 := refineSite c.1 with hx0
  set x0' := refineSite (c.1 + unitStep (j + 1) c.2) with hx0'
  let T : Lattice4 → Equiv.Perm (Fin 4) → UnitQuaternion := fun h π => pathHolonomy R x0 (axisPath h π)
  let A : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat := fun h π => relativeHolonomy X R x0 (axisPath h π) - 1
  let B : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat := fun h π =>
    conjByUnit (T h π) (relativeHolonomy X R (x0 + siteOfCoords j h) (List.replicate F.blockSide (c.2, true))) - 1
  let η : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat := fun h π =>
    ofUnit (pathHolonomy R x0 (bondContour F.blockSide h π c.2) * w⁻¹) - 1
  let Y' : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat := fun h π => relativeHolonomy X R x0' (axisPath h π)
  let D : Lattice4 → Equiv.Perm (Fin 4) → ComplexQuat := fun h π => conjAdjugate w (Y' h π) - 1
  obtain ⟨han,hta,hA⟩ := legBounds hodd ht (by linarith) hg.nearLegs
  obtain ⟨han',hta',hY'⟩ := legBounds hodd ht (by linarith) hg.nearFarLegs
  have hlin (h) (hh : h ∈ centredCube F.blockSide) (π) := (pathApprox (hg.nearLine h hh)).conj (T h π)
  simp only [List.length_replicate] at hlin
  have hB : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖B h π‖ ≤ τ := fun h hh π =>
    ((hlin h hh π).dist (by linarith only [hm1])).trans (by linarith only [hτd, hτ0])
  have hD : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖D h π‖ ≤ τ := fun h hh π => by
    have h2 : D h π = conjAdjugate w (Y' h π - 1) := by
      suffices conjAdjugate w 1 = 1 by simp only [D, map_sub, this]
      · show conjByUnit w (Matrix.adjugate 1) = 1; rw [adjugate_one_complexQuat, conjByUnit_one]
    rw [h2]; show ‖conjByUnit w (Matrix.adjugate (Y' h π - 1))‖ ≤ τ
    simpa only [norm_conjByUnit, norm_adjugate] using hY' h hh π
  have hη : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖η h π‖ ≤ σ := fun h hh π => hg.realNearAverage h hh π
  have hterm (h π) : complexPathHolonomy X x0 (bondContour F.blockSide h π c.2) * ofUnit w⁻¹ =
      (1 + A h π) * (1 + B h π) * (1 + η h π) * (1 + D h π) := by
    have adj (q) : conjAdjugate w q = conjByUnit w (Matrix.adjugate q) := rfl
    have hR := complexPathHolonomy_bondContour hj (complexifyField R) c h π
    simp only [complexPathHolonomy_complexify, ← ofUnit_inv] at hR
    simp only [A, B, η, D, Y', T, x0, x0', adj, add_sub_cancel]
    rw [complexPathHolonomy_bondContour hj X c h π, ofUnit_mul, hR]
    simp only [relativeHolonomy, conjByUnit, Matrix.adjugate_mul_distrib, ← ofUnit_inv, inv_inv, mul_assoc,
      ofUnit_inv_mul_cancel_left, ofUnit_mul_inv_cancel_left]
  have hτ1 : τ ≤ 1 := by linarith
  set a := complexRelativePathAverage X R c.1 - 1 with ha
  set a' := complexRelativePathAverage X R (c.1 + unitStep (j + 1) c.2) - 1 with ha'
  have hmA : blockContourMean F A = a := by
    simp only [A]; rw [blockContourMean_sub, blockContourMean_const hodd]; rfl
  have hmY : blockContourMean F Y' = 1 + a' := by rw [ha', add_sub_cancel]; rfl
  have hmD : blockContourMean F D = conjByUnit w (Matrix.adjugate a') := by
    simp only [D]; rw [blockContourMean_sub, blockContourMean_const hodd, ← map_blockContourMean, hmY]
    show conjByUnit w (Matrix.adjugate (1 + a')) - 1 = _
    rw [adjugate_map_add, adjugate_one_complexQuat, conjByUnit_add, conjByUnit_one, add_sub_cancel_left]
  set Qb := blockContourMean F B with hQb
  have hm1η : blockContourMean F (fun h π => 1 + η h π) = ((r : ℝ) : ℂ) • (1 : ComplexQuat) := by
    simpa only [η, add_sub_cancel] using mean_polarUnit_inv R c
  set W := complexContourAverage X c * ofUnit w⁻¹ -
    (((r : ℝ) : ℂ) • (1 : ComplexQuat) + a + Qb + conjByUnit w (Matrix.adjugate a')) with hW
  have hWn : ‖W‖ ≤ 4 * τ ^ 2 + 7 * σ * τ := by
    have h1 : W = blockContourMean F (fun h π =>
        complexPathHolonomy X x0 (bondContour F.blockSide h π c.2) * ofUnit w⁻¹ -
        (1 + η h π + A h π + B h π + D h π)) := by
      rw [blockContourMean_sub, blockContourMean_add, blockContourMean_add, blockContourMean_add, hm1η, hmA, hmD,
        ← blockContourMean_mul_right]
      rfl
    rw [h1]; refine norm_blockContourMean_le hodd fun h hh π => ?_
    rw [hterm]; exact norm_four_factor_sub_le _ _ _ _ hτ1 (hA h hh π) (hB h hh π) (hη h hh π) (hD h hh π)
  have hQn : ‖Qb‖ ≤ τ := norm_blockContourMean_le hodd hB
  have hr1 : |r - 1| ≤ σ := abs_norm_contourAverage_sub_one_le hodd hg.realNearAverage
  have hω : 4 * τ ^ 2 + 7 * σ * τ ≤ τ := by nlinarith
  have hZ : complexGaugedContourAverage X (complexBalancingGauge X R) c * ofUnit w⁻¹ =
    Matrix.adjugate (unitPart (1 + a)) * (((r : ℝ) : ℂ) • (1 : ComplexQuat) +
    a + Qb + conjByUnit w (Matrix.adjugate a') + W) * conjByUnit w (unitPart (1 + a')) := by
    rw [hW, add_sub_cancel, ha, ha', add_sub_cancel, add_sub_cancel]
    simp only [complexGaugedContourAverage, complexBalancingGauge, adjugate_adjugate_eq_self, conjByUnit,
      mul_assoc, ofUnit_inv_mul_cancel_left]
  have hmain := norm_sandwich_sub_le a a' Qb W w (r := r) (σ := σ) (by linarith) han han' hQn hta hta' hr1 hWn hω
  rw [← hZ] at hmain
  have hline : ‖Qb - transportedAverage R (linkDeviation X R) c‖ ≤ τ ^ 2 := by
    rw [hQb, transportedAverage, ← blockContourMean_sub]
    refine norm_blockContourMean_le hodd fun h hh π => ?_
    have e : conjByUnit (T h π) (pathLinearTerm X R (x0 + siteOfCoords j h) (List.replicate F.blockSide (c.2, true))) =
        ∑ r ∈ Finset.range F.blockSide, conjByUnit (pathHolonomy R x0 (axisPath h π ++ List.replicate r (c.2, true)))
            (linkDeviation X R (x0 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2) := by
      rw [pathLinearTerm_replicate, conjByUnit_sum]; refine Finset.sum_congr rfl fun q _ => ?_
      rw [conjByUnit_conjByUnit, GaugeFixing.pathHolonomy_append, GaugeFixing.pathDisplacement_axisPath]
    rw [hx0] at e; rw [← e]
    refine ((hlin h hh π).bound (by linarith only [hm1])).trans ?_
    rw [hτd]; linarith only [sq_nonneg ((F.blockSide : ℝ) * t)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ Qb _).trans ?_
  exact (add_le_add hmain hline).trans (le_of_eq (by ring))
-- Unit Parts
theorem det_unitPart (q : ComplexQuat) : (unitPart q).det = 1 := by
  by_cases hd : q.det = 0
  · rw [unitPart, if_pos hd, Matrix.det_one]
  rw [unitPart, if_neg hd, Matrix.det_smul, Fintype.card_fin, inv_pow, principalSqrt_sq, inv_mul_cancel₀ hd]
theorem principalSqrt_det_smul_unitPart {q : ComplexQuat} (hd : q.det ≠ 0) : principalSqrt q.det • unitPart q = q := by
  rw [unitPart, if_neg hd, smul_smul, mul_inv_cancel₀ (principalSqrt_ne_zero hd), one_smul]
theorem trace_purePart (e : ComplexQuat) : (purePart e).trace = 0 := by
  simp [purePart_eq_sub_half_trace, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
theorem det_unitExp (e : ComplexQuat) : (unitExp e).det = 1 :=
  SpinHarmonics.det_matExp_of_trace_eq_zero (Z := purePart e) (trace_purePart e)
-- Near Real
def BondNearReal (X : F.ComplexField j) (R : F.GaugeField j) (t : ℝ) (x : F.Site j) (k : Fin 4) : Prop :=
  ‖linkDeviation X R x k‖ ≤ t ∧ (X x k).det = 1
theorem norm_transportedAverage_le (R : F.GaugeField j) (f : F.Site j → Fin 4 → ComplexQuat)
    (c : F.Site (j + 1) × Fin 4) : ‖transportedAverage R f c‖ ≤ lineBlockAverage (fun x i => ‖f x i‖) c := by
  rw [transportedAverage, blockContourMean, contourWeight, Complex.coe_smul, lineBlockAverage]
  apply NearBlockMean.norm_mean_le_offset
  exact fun h _ π => (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by rw [norm_conjByUnit])
/-- A traceless first-order term changes the determinant only through the error
and the quadratic term. This gives the same linear approximation to the polar unit. -/
theorem polar_estimates {M P : ComplexQuat} {w : UnitQuaternion} {r τ σ : ℝ}
    (hr : |r - 1| ≤ σ) (hr1 : r ≤ 1) (hσ : σ ≤ 1 / 64) (hτ : τ ≤ 1 / 1024) (hP : ‖P‖ ≤ τ) (hp : P.trace = 0)
    (hW : ‖M * ofUnit w⁻¹ - (r : ℂ) • (1 : ComplexQuat) - P‖ ≤ 206 * τ ^ 2 + 19 * σ * τ) :
    0 < M.det.re ∧ ‖unitPart M * ofUnit w⁻¹ - 1 - P‖ ≤ 2200 * τ ^ 2 + 200 * σ * τ ∧
    ‖principalSqrt M.det - r‖ ≤ 832 * τ ^ 2 + 76 * σ * τ := by
  set W := M * ofUnit w⁻¹ - (r : ℂ) • (1 : ComplexQuat) - P with hWd
  have hτ0 := (norm_nonneg P).trans hP
  have hσ0 := (abs_nonneg _).trans hr
  have hr0 : 3 / 4 ≤ r := by linarith [(abs_le.mp hr).1]
  have hsmall : ‖W‖ ≤ τ / 2 := by
    linarith only [hW, hτ0, mul_le_mul_of_nonneg_right hτ hτ0, mul_le_mul_of_nonneg_right hσ hτ0]
  have det : M.det = (r : ℂ) ^ 2 + ((r : ℂ) * W.trace + (P + W).det) := by
    have shift (s : ℂ) (Z : ComplexQuat) : (s • (1 : ComplexQuat) + Z).det = s ^ 2 + (s * Z.trace + Z.det) := by
      simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
    have e : M * ofUnit w⁻¹ = (r : ℂ) • (1 : ComplexQuat) + (P + W) := by rw [hWd]; abel
    rw [← mul_one M.det, ← det_ofUnit (w⁻¹), ← Matrix.det_mul, e, shift, Matrix.trace_add, hp, zero_add]
  have hd : ‖M.det - (r : ℂ) ^ 2‖ ≤ 416 * τ ^ 2 + 38 * σ * τ := by
    rw [det, add_sub_cancel_left]
    have hr' : ‖(r : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hPW : ‖P + W‖ ≤ 2 * τ := (norm_add_le_of_le hP hsmall).trans (by linarith)
    refine (norm_add_le_of_le (norm_mul_le_of_le hr' (norm_trace_le W))
      ((norm_det_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hPW 2))).trans ?_
    linarith only [hW]
  have hre : 0 < M.det.re := by
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hl
    nlinarith only [hl, pow_le_pow_left₀ hτ0 hτ 2, mul_le_mul hσ hτ hτ0 (by norm_num),
      pow_le_pow_left₀ (by norm_num) hr0 2]
  set z := principalSqrt M.det with hz
  have hs : ‖z - r‖ ≤ 832 * τ ^ 2 + 76 * σ * τ := by
    have h := (norm_principalSqrt_sub_real_le M.det r).trans hd; rw [← hz] at h
    linarith only [h, mul_le_mul_of_nonneg_right (show 1 / 2 ≤ r by linarith) (norm_nonneg (z - r))]
  refine ⟨hre, ?_, hs⟩
  have hs' : ‖z - r‖ ≤ 2 * τ := by
    linarith only [hs, mul_le_mul_of_nonneg_right hτ hτ0, mul_le_mul_of_nonneg_right hσ hτ0]
  have h1 : ‖1 - z‖ ≤ σ + 2 * τ := by
    rw [norm_sub_rev]; refine (norm_sub_le_norm_sub_add_norm_sub z (r : ℂ) 1).trans ?_
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hz0 : 1 / 2 ≤ ‖z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at h; linarith
  have e : z • (unitPart M * ofUnit w⁻¹ - 1 - P) = W - (z - r) • (1 : ComplexQuat) + (1 - z) • P := by
    have hdet : M.det ≠ 0 := fun h => by simp [h] at hre
    rw [hWd, smul_sub, smul_sub, ← smul_mul_assoc, hz, principalSqrt_det_smul_unitPart hdet,
      sub_smul, sub_smul, one_smul]
    abel
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 1 / 2 by norm_num)
  refine (mul_le_mul_of_nonneg_right hz0 (norm_nonneg _)).trans ?_; rw [← norm_smul, e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_smul, norm_one, mul_one, norm_smul]
  linarith only [hW, hs, mul_le_mul h1 hP (norm_nonneg _) (by positivity), sq_nonneg τ, mul_nonneg hσ0 hτ0]
end YangMills.Construction.ComplexChainStep
end

noncomputable section
namespace YangMills.Construction.ComplexRemainders
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexContours ComplexifiedQuaternions ComplexChainStep LatticePaths BlockLines
  LatticeFractionalIntegration
variable {F : BlockFrame} {j : ℕ}
theorem det_eq_trace_mul_adjugate_div_two (a : ComplexQuat) : a.det = (a * Matrix.adjugate a).trace / 2 := by
  simp [Matrix.mul_adjugate, Matrix.trace_smul]
theorem hasDerivAt_ofReal_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℂ → E} {g' : E} {u : ℝ}
    (h : HasDerivAt g g' (u : ℂ)) : HasDerivAt (fun u : ℝ => g (u : ℂ)) g' u := by
  have hl : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  simpa [Function.comp_def] using ((h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hl :)
section Cauchy
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Schwarz's lemma on the complex line through the two arguments.
The extra radius factor two covers the translation by the value at the centre. -/
theorem norm_sub_le_of_bound_on_lines {N : V → ℝ} (hNadd : ∀ a b, N (a + b) ≤ N a + N b)
    (hNsmul : ∀ (z : ℂ) a, N (z • a) = ‖z‖ * N a) {G : V → E} {ε M : ℝ} (y e : V) (hhol : ∀ z : ℂ, N (y + z • e) <
    ε → DifferentiableAt ℂ (fun w : ℂ => G (y + w • e)) z) (hM : ∀ z : ℂ, N (y + z • e) < ε → ‖G (y + z • e)‖ ≤ M)
    (ρ : ℝ) (hρ : 0 < ρ) (hin : N y + 2 * ρ ≤ ε) (hend : N (y + e) < ε) : ‖G (y + e) - G y‖ ≤ M / ρ * N e := by
  have hy : ‖G y‖ ≤ M := by simpa using hM 0 (by simp; linarith)
  have key (δ : ℝ) (hδ : 0 < δ) : ‖G (y + e) - G y‖ ≤ M / ρ * (N e + δ) := by
    have hN : 0 ≤ N e := apply_nonneg (Seminorm.of (𝕜 := ℂ) N hNadd hNsmul) e
    let R := 2 * ρ / (N e + δ)
    have hR : 0 < R := by unfold R; positivity
    rw [show M / ρ * (N e + δ) = 2 * M / R by unfold R; field_simp]
    rcases lt_or_ge 1 R with h1 | h1
    · let f : ℂ → E := fun w => G (y + w • e)
      have hdom (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) R) : N (y + z • e) < ε := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        refine (hNadd _ _).trans_lt ?_; rw [hNsmul]
        linarith only [hin, ((lt_div_iff₀ (by positivity : 0 < N e + δ)).mp hz), mul_nonneg (norm_nonneg z) hδ.le]
      have hd : DifferentiableOn ℂ f (Metric.ball 0 R) := fun z hz => (hhol z (hdom z hz)).differentiableWithinAt
      have hm : Set.MapsTo f (Metric.ball 0 R) (Metric.closedBall (f 0) (2 * M)) := fun z hz => by
        simp only [Metric.mem_closedBall, dist_eq_norm, f, zero_smul, add_zero]
        exact (norm_sub_le _ _).trans (by linarith [hM z (hdom z hz)])
      simpa [f, dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
        (show (1 : ℂ) ∈ Metric.ball 0 R by simpa using h1)
    · have he : ‖G (y + e)‖ ≤ M := by simpa using hM 1 (by simpa using hend)
      exact (norm_sub_le _ _).trans ((by linarith : ‖G (y + e)‖ + ‖G y‖ ≤ 2 * M).trans
        (le_div_self (mul_nonneg (by norm_num) ((norm_nonneg _).trans hy)) hR h1))
  simpa only [add_zero] using RightLimits.le_at_endpoint key (by apply Continuous.continuousWithinAt; fun_prop)
-- Quadratic
structure QuadraticBoundOnBall (N : V → ℝ) (G : V → E) (K σ ε : ℝ) : Prop where
  triangle : ∀ a b, N (a + b) ≤ N a + N b
  homogeneous : ∀ (z : ℂ) a, N (z • a) = ‖z‖ * N a
  holomorphic : ∀ (y e : V) (z : ℂ), N (y + z • e) < ε → DifferentiableAt ℂ (fun w : ℂ => G (y + w • e)) z
  bound : ∀ y, N y < ε → ‖G y‖ ≤ K * (N y ^ 2 + σ * N y)
variable {N : V → ℝ} {G : V → E} {K σ ε : ℝ}
theorem QuadraticBoundOnBall.nonneg (h : QuadraticBoundOnBall N G K σ ε) (a : V) : 0 ≤ N a :=
  apply_nonneg (Seminorm.of (𝕜 := ℂ) N h.triangle h.homogeneous) a
theorem QuadraticBoundOnBall.norm_sub_le (h : QuadraticBoundOnBall N G K σ ε) (hK : 0 ≤ K) (hσ : 0 ≤ σ)
    {t : ℝ} (ht : 0 ≤ t) (hsmall : 3 * (t + σ) < ε) {y y' : V} (hy : N y ≤ t) (hy' : N y' ≤ t) :
    ‖G y' - G y‖ ≤ 12 * K * (t + σ) * N (y' - y) := by
  set ρ := t + σ with hρd
  by_cases h0 : ρ = 0
  · have vanish (v : V) (hv : N v ≤ t) : G v = 0 := by
      have he : N v = 0 := by linarith [h.nonneg v]
      simpa [he] using h.bound v (by linarith)
    rw [vanish y hy, vanish y' hy', sub_self, norm_zero, h0, mul_zero, zero_mul]
  have hρ : 0 < ρ := lt_of_le_of_ne (add_nonneg ht hσ) (Ne.symm h0)
  have hball (z : ℂ) (hz : N (y + z • (y' - y)) < t + 2 * ρ) : ‖G (y + z • (y' - y))‖ ≤ 12 * K * ρ ^ 2 := by
    have h2 := h.nonneg (y + z • (y' - y))
    refine (h.bound _ (lt_of_lt_of_le hz (by linarith))).trans ?_
    have h5 : N (y + z • (y' - y)) ^ 2 + σ * N (y + z • (y' - y)) ≤ 12 * ρ ^ 2 := by nlinarith
    exact le_of_le_of_eq (b := K * (12 * ρ ^ 2)) (mul_le_mul_of_nonneg_left h5 hK) (by ring)
  have hlin := norm_sub_le_of_bound_on_lines (N := N) (G := G) h.triangle h.homogeneous (ε := t + 2 * ρ)
    (M := 12 * K * ρ ^ 2) y (y' - y)
    (fun z hz => h.holomorphic y (y' - y) z (lt_of_lt_of_le hz (by linarith))) hball ρ hρ
    (by linarith) (by rw [add_sub_cancel]; linarith)
  rwa [add_sub_cancel, show 12 * K * ρ ^ 2 / ρ = 12 * K * ρ by field_simp] at hlin
theorem QuadraticBoundOnBall.norm_second_diff_le (h : QuadraticBoundOnBall N G K σ ε) (hK : 0 ≤ K)
    (hσ : 0 ≤ σ) (hσε : 24 * σ < ε) {y e₁ e₂ : V} {t : ℝ} (ht : 0 ≤ t) (htε : 24 * t < ε) (hy : N y ≤ t)
    (h1 : N e₁ ≤ t) (h2 : N e₂ ≤ t) : ‖G (y + e₁ + e₂) - G (y + e₁) - G (y + e₂) + G y‖ ≤ 64 * K * N e₁ * N e₂ := by
  have hεpos : 0 < ε := by linarith
  set ρ := ε / 16 with hρd
  have hρ : 0 < ρ := by positivity
  set G₁ : V → E := fun v => G (v + e₁) - G v with hG₁
  have hball (z : ℂ) (hz : N (y + z • e₂) < t + 2 * ρ) : ‖G₁ (y + z • e₂)‖ ≤ 4 * K * ε * N e₁ := by
    have hl := h.norm_sub_le hK hσ (t := 2 * t + 2 * ρ) (by positivity) (by linarith)
      (y := y + z • e₂) (y' := y + z • e₂ + e₁) (by linarith) ((h.triangle _ _).trans (by linarith))
    rw [add_sub_cancel_left] at hl; exact hl.trans (mul_le_mul_of_nonneg_right (by nlinarith) (h.nonneg e₁))
  have hhol (z : ℂ) (hz : N (y + z • e₂) < t + 2 * ρ) : DifferentiableAt ℂ (fun w : ℂ => G₁ (y + w • e₂)) z := by
    have hleft : N (y + e₁ + z • e₂) < ε := by rw [add_right_comm]; exact (h.triangle _ _).trans_lt (by linarith)
    have he (w : ℂ) : y + w • e₂ + e₁ = y + e₁ + w • e₂ := add_right_comm _ _ _
    simp only [hG₁, he]; exact (h.holomorphic (y + e₁) e₂ z hleft).fun_sub (h.holomorphic y e₂ z (by linarith))
  have hlin := norm_sub_le_of_bound_on_lines (N := N) (G := G₁) h.triangle h.homogeneous (ε := t + 2 * ρ)
    (M := 4 * K * ε * N e₁) y e₂ hhol hball ρ hρ (by linarith)
    ((h.triangle _ _).trans_lt (by linarith))
  refine le_trans (le_of_eq (congrArg norm ?_)) (hlin.trans_eq ?_)
  · simp only [hG₁, add_right_comm y e₂ e₁]; abel
  rw [show 4 * K * ε * N e₁ / ρ = 64 * K * N e₁ by rw [hρd]; field_simp; ring]
/-- The alternating difference at four points is controlled by the mixed difference
on their parallelogram and by the displacement of the fourth point. -/
theorem QuadraticBoundOnBall.norm_four_point_diff_le (h : QuadraticBoundOnBall N G K σ ε)
    (hK : 0 ≤ K) (hσ : 0 < σ) {x₀ x₁ x₂ x₃ : V} {t s : ℝ} (ht : 0 ≤ t) (hσε : 24 * σ < ε)
    (htε : 24 * t < ε) (hsε : 3 * (s + σ) < ε) (h0 : N x₀ ≤ t) (h1 : N (x₁ - x₀) ≤ t) (h2 : N (x₂ - x₀) ≤ t)
    (h3 : N x₃ ≤ s) (hs : N x₀ + N (x₁ - x₀) + N (x₂ - x₀) ≤ s) : ‖G x₃ - G x₁ - G x₂ + G x₀‖ ≤
    12 * K * (s + σ) * N (x₃ - x₁ - x₂ + x₀) + 64 * K * N (x₁ - x₀) * N (x₂ - x₀) := by
  have hmid := h.triangle x₀ (x₁ - x₀); rw [add_sub_cancel] at hmid
  have hm : N (x₁ + (x₂ - x₀)) ≤ s := (h.triangle _ _).trans (by linarith)
  have hl := h.norm_sub_le hK hσ.le ((h.nonneg x₃).trans h3) hsε hm h3
  have hd := h.norm_second_diff_le hK hσ.le hσε ht htε h0 h1 h2; rw [add_sub_cancel, add_sub_cancel] at hd
  rw [show x₃ - (x₁ + (x₂ - x₀)) = x₃ - x₁ - x₂ + x₀ by abel] at hl
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le_of_le hl hd); abel

end Cauchy
-- Lifts
def liftedField (R : F.GaugeField j) (y : F.Site j → Fin 4 → ComplexQuat) : F.ComplexField j :=
  fun x i => unitPart (1 + y x i) * ofUnit (R x i)
theorem linkDeviation_liftedField (R : F.GaugeField j) (y : F.Site j → Fin 4 → ComplexQuat) (x : F.Site j)
    (i : Fin 4) : linkDeviation (liftedField R y) R x i = unitPart (1 + y x i) - 1 := by
  simp only [linkDeviation, liftedField, mul_assoc, ofUnit_mul_inv, mul_one]
/-- Count bonds with their multiplicity in the two end blocks and the connecting lines. -/
abbrev HullIndex := ((Lattice4 × Fin 4) ⊕ (Lattice4 × Fin 4)) ⊕ (Lattice4 × ℕ)
def hullOffsets (L : ℕ) : Finset HullIndex :=
  ((blockBondPairs L).disjSum (blockBondPairs L)).disjSum (centredCube L ×ˢ Finset.range L)
def hullBondAt (c : F.Site (j + 1) × Fin 4) : HullIndex → F.Site j × Fin 4 :=
  let B (y : F.Site (j + 1)) (q : Lattice4 × Fin 4) := (refineSite y + siteOfCoords j q.1, q.2)
  Sum.elim (Sum.elim (B c.1) (B (c.1 + unitStep (j + 1) c.2))) (fun q => lineBond c q.1 q.2)
def bondHullSum (c : F.Site (j + 1) × Fin 4) (f : F.Site j → Fin 4 → ℝ) : ℝ :=
  ∑ i ∈ hullOffsets F.blockSide, f (hullBondAt c i).1 (hullBondAt c i).2
theorem bondHullSum_eq_sum (c : F.Site (j + 1) × Fin 4) (f : F.Site j → Fin 4 → ℝ) :
    bondHullSum c f = ∑ q ∈ blockBondPairs F.blockSide, f (refineSite c.1 + siteOfCoords j q.1) q.2 +
      ∑ q ∈ blockBondPairs F.blockSide, f (refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j q.1) q.2 +
      ∑ q ∈ centredCube F.blockSide ×ˢ Finset.range F.blockSide, f (lineBond c q.1 q.2).1 (lineBond c q.1 q.2).2 := by
  simp only [bondHullSum, hullOffsets, Finset.sum_disjSum, hullBondAt, Sum.elim_inl, Sum.elim_inr]
theorem hullBondAt_spec {c : F.Site (j + 1) × Fin 4} {P : F.Site j → Fin 4 → Prop} (h : ComplexLevels.HoldsOnHull c P)
    (i : HullIndex) (hi : i ∈ hullOffsets F.blockSide) : P (hullBondAt c i).1 (hullBondAt c i).2 := by
  rcases i with (q | q) | q <;> simp only [hullOffsets, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hi; exact (h.1 _ (Finset.mem_product.mp hm).1 _ hk).1
  · obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hi; exact (h.1 _ (Finset.mem_product.mp hm).1 _ hk).2
  · exact h.2 _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2
def bondHullNorm (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) : ℝ :=
  bondHullSum c fun x i => ‖y x i‖
theorem bondHullSum_nonneg (c : F.Site (j + 1) × Fin 4) {f : F.Site j → Fin 4 → ℝ} (hf : ∀ x i, 0 ≤ f x i) :
    0 ≤ bondHullSum c f := Finset.sum_nonneg fun _ _ => hf _ _
theorem bondHullNorm_nonneg (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) : 0 ≤ bondHullNorm c y :=
  bondHullSum_nonneg c fun _ _ => norm_nonneg _
theorem bondHullSum_mono (c : F.Site (j + 1) × Fin 4) {f g : F.Site j → Fin 4 → ℝ}
    (hfg : ∀ x i, f x i ≤ g x i) : bondHullSum c f ≤ bondHullSum c g := Finset.sum_le_sum fun _ _ => hfg _ _
theorem bondHullSum_add (c : F.Site (j + 1) × Fin 4) (f g : F.Site j → Fin 4 → ℝ) :
    bondHullSum c (fun x i => f x i + g x i) = bondHullSum c f + bondHullSum c g := by
  simp only [bondHullSum, Finset.sum_add_distrib]
theorem bondHullSum_smul (c : F.Site (j + 1) × Fin 4) (a : ℝ) (f : F.Site j → Fin 4 → ℝ) :
    bondHullSum c (fun x i => a * f x i) = a * bondHullSum c f := by simp only [bondHullSum, Finset.mul_sum]
theorem bondHullNorm_add_le (c : F.Site (j + 1) × Fin 4) (a b : F.Site j → Fin 4 → ComplexQuat) :
    bondHullNorm c (a + b) ≤ bondHullNorm c a + bondHullNorm c b := by
  exact le_of_le_of_eq (bondHullSum_mono c fun x i => norm_add_le _ _) (bondHullSum_add _ _ _)
theorem bondHullNorm_sub_le_add (c : F.Site (j + 1) × Fin 4) (a b : F.Site j → Fin 4 → ComplexQuat) :
    bondHullNorm c (a - b) ≤ bondHullNorm c a + bondHullNorm c b :=
  le_of_le_of_eq (bondHullSum_mono c fun x i => norm_sub_le (a x i) (b x i)) (bondHullSum_add c _ _)
theorem bondHullNorm_smul (c : F.Site (j + 1) × Fin 4) (z : ℂ) (a : F.Site j → Fin 4 → ComplexQuat) :
    bondHullNorm c (z • a) = ‖z‖ * bondHullNorm c a := by
  simp only [bondHullNorm, Pi.smul_apply, norm_smul, bondHullSum_smul]
private theorem le_bondHullSum (c : F.Site (j + 1) × Fin 4) {f : F.Site j → Fin 4 → ℝ} (hf : ∀ x i, 0 ≤ f x i)
    (i : HullIndex) (hi : i ∈ hullOffsets F.blockSide) : f (hullBondAt c i).1 (hullBondAt c i).2 ≤ bondHullSum c f :=
  Finset.single_le_sum (f := fun q => f (hullBondAt c q).1 (hullBondAt c q).2) (fun _ _ => hf _ _) hi
theorem le_bondHullSum_of_block (c : F.Site (j + 1) × Fin 4) {f : F.Site j → Fin 4 → ℝ}
    (hf : ∀ x i, 0 ≤ f x i) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (k : Fin 4)
    (hk : h + Pi.single k 1 ∈ centredCube F.blockSide) : f (refineSite c.1 + siteOfCoords j h) k ≤ bondHullSum c f ∧
      f (refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j h) k ≤ bondHullSum c f := by
  have hm : (h, k) ∈ blockBondPairs F.blockSide :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hh, Finset.mem_univ _⟩, hk⟩
  exact ⟨le_bondHullSum c hf (.inl (.inl (h, k))) (by simp [hullOffsets, hm]),
    le_bondHullSum c hf (.inl (.inr (h, k))) (by simp [hullOffsets, hm])⟩
theorem le_bondHullSum_of_line (c : F.Site (j + 1) × Fin 4) {f : F.Site j → Fin 4 → ℝ}
    (hf : ∀ x i, 0 ≤ f x i) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) {r : ℕ}
    (hr : r ∈ Finset.range F.blockSide) : f (lineBond c h r).1 (lineBond c h r).2 ≤ bondHullSum c f := by
  exact le_bondHullSum c hf (.inr (h, r)) (by simp [hullOffsets, hh, hr])
theorem contoursNearReal_liftedField {R : F.GaugeField j}
    {y : F.Site j → Fin 4 → ComplexQuat} {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hy : bondHullNorm c y ≤ 1 / 32)
    (href : ContoursCloseAt R c σ) : ContoursNearReal (liftedField R y) R (2 * bondHullNorm c y) σ c := by
  have hgood (x) (i) (hxi : ‖y x i‖ ≤ bondHullNorm c y) :
      BondNearReal (liftedField R y) R (2 * bondHullNorm c y) x i := by
    have h1 := norm_unitPart_one_add_sub_le ((hxi.trans hy : ‖y x i‖ ≤ 1 / 32).trans (by norm_num))
    have h2 := norm_purePart_le (y x i)
    have hn := norm_nonneg (y x i)
    constructor
    · rw [linkDeviation_liftedField]
      nlinarith [norm_le_norm_add_norm_sub' (unitPart (1 + y x i) - 1) (purePart (y x i))]
    · rw [liftedField, Matrix.det_mul, det_ofUnit, mul_one]; exact det_unitPart _
  have hnn : ∀ x i, (0 : ℝ) ≤ ‖y x i‖ := fun _ _ => norm_nonneg _
  refine ⟨fun h hh π => ?_, fun h hh => ?_, fun h hh π => ?_, href⟩
  · exact pathBondsSatisfy_axisPath (Q := BondNearReal (liftedField R y) R (2 * bondHullNorm c y)) _ (fun v hv k hk =>
      hgood _ _ (le_bondHullSum_of_block c hnn hv k hk).1) hh π
  · exact pathBondsSatisfy_replicate (Q := BondNearReal (liftedField R y) R (2 * bondHullNorm c y)) _ _ _
      fun r hr => hgood _ _ (le_bondHullSum_of_line c hnn hh hr)
  · exact pathBondsSatisfy_axisPath (Q := BondNearReal (liftedField R y) R (2 * bondHullNorm c y)) _ (fun v hv k hk =>
      hgood _ _ (le_bondHullSum_of_block c hnn hv k hk).2) hh π
-- Remainders
def liftedBondMean (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    ComplexQuat := complexGaugedContourAverage (liftedField R y) (complexBalancingGauge (liftedField R y) R) c
def unitRemainder (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    ComplexQuat :=
  unitPart (liftedBondMean R c y) * ofUnit (polarUnit (contourAverage R c))⁻¹ - 1 - purePart (transportedAverage R y c)
def linearizedUnit (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    ComplexQuat := 1 + purePart (transportedAverage R y c) + unitRemainder R c y
def sqrtRemainder (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) : ℂ :=
  principalSqrt (liftedBondMean R c y).det - ((‖contourAverage R c‖ : ℝ) : ℂ)
def meanRemainder (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    ComplexQuat := liftedBondMean R c y * ofUnit (polarUnit (contourAverage R c))⁻¹ -
    ((‖contourAverage R c‖ : ℝ) : ℂ) • (1 : ComplexQuat) - purePart (transportedAverage R y c)
def purePartLinear : ComplexQuat →ₗ[ℂ] ComplexQuat where
  toFun := purePart
  map_add' := purePart_add
  map_smul' z a := purePart_smul z a
theorem purePart_transportedAverage (R : F.GaugeField j) (f : F.Site j → Fin 4 → ComplexQuat)
    (c : F.Site (j + 1) × Fin 4) :
    purePart (transportedAverage R f c) = transportedAverage R (fun x i => purePart (f x i)) c := by
  change purePartLinear (transportedAverage R f c) = _
  simp only [transportedAverage, map_blockContourMean]; congr 1; funext h π
  rw [map_sum]; exact Finset.sum_congr rfl fun r _ => purePart_conjByUnit _ _
theorem transportedAverage_sub (R : F.GaugeField j) (f g : F.Site j → Fin 4 → ComplexQuat) (c : F.Site
    (j + 1) × Fin 4) : transportedAverage R (f - g) c = transportedAverage R f c - transportedAverage R g c := by
  simp only [transportedAverage, Pi.sub_apply, ← blockContourMean_sub, ← Finset.sum_sub_distrib, conjByUnit_sub]
private theorem lifted_small {L N : ℝ} (hL : 1 ≤ L) (hN : 0 ≤ N) (hy : 8 * L * N ≤ 1 / 1024) :
    N ≤ 1 / 32 ∧ 4 * L * (2 * N) ≤ 1 / 1024 :=
  ⟨by nlinarith, by linarith⟩
private theorem lifted_errors (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {y : F.Site j → Fin 4 → ComplexQuat} {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hσ : σ ≤ 1 / 64) (hy : 8 *
    (F.blockSide : ℝ) * bondHullNorm c y ≤ 1 / 1024) (href : ContoursCloseAt R c σ) : ‖meanRemainder R c y‖ ≤ 206 *
    (4 * (F.blockSide : ℝ) * (2 * bondHullNorm c y)) ^ 2 + 19 * σ * (4 * (F.blockSide : ℝ) * (2 * bondHullNorm c y)) ∧
    ‖purePart (transportedAverage R y c)‖ ≤ 4 * (F.blockSide : ℝ) * (2 * bondHullNorm c y) := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  let N := bondHullNorm c y
  have hN0 : 0 ≤ N := bondHullSum_nonneg c fun _ _ => norm_nonneg _
  obtain ⟨hN32, hτ⟩ := lifted_small hL1 hN0 hy
  have hg := contoursNearReal_liftedField hN32 href
  have hLL : (F.blockSide : ℝ) ≤ (F.blockSide : ℝ) ^ 2 := by nlinarith only [hL1]
  have hNN : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ 2 * N ^ 2 := by positivity
  have hNN' := mul_le_mul_of_nonneg_right hLL (sq_nonneg N)
  set gap : F.Site j → Fin 4 → ComplexQuat := linkDeviation (liftedField R y) R with hgap
  set ε : F.Site j → Fin 4 → ComplexQuat := fun x i => gap x i - purePart (y x i) with hε
  have hl (h) (hh : h ∈ centredCube F.blockSide) (r) (hr : r ∈ Finset.range F.blockSide) : ‖y (lineBond c h r).1
    (lineBond c h r).2‖ ≤ N := le_bondHullSum_of_line c (f := fun x i => ‖y x i‖) (fun _ _ => norm_nonneg _) hh hr
  have hlines (h) (hh : h ∈ centredCube F.blockSide) (r) (hr : r ∈ Finset.range F.blockSide) :
      ‖ε (lineBond c h r).1 (lineBond c h r).2‖ ≤ 17 * N ^ 2 := by
    simp only [hε, hgap, linkDeviation_liftedField]; have hb := hl h hh r hr
    exact (norm_unitPart_one_add_sub_le (hb.trans (hN32.trans (by norm_num)))).trans (by gcongr)
  have h4 : ‖transportedAverage R gap c - purePart (transportedAverage R y c)‖ ≤ F.blockSide * (17 * N ^ 2) := by
    rw [purePart_transportedAverage, ← transportedAverage_sub]
    exact (norm_transportedAverage_le R ε c).trans (lineBlockAverage_le hodd hlines)
  have hW : ‖meanRemainder R c y‖ ≤
      206 * (4 * (F.blockSide : ℝ) * (2 * N)) ^ 2 + 19 * σ * (4 * (F.blockSide : ℝ) * (2 * N)) := by
    have hm := norm_gaugedAverage_mul_sub_le hodd hj (by positivity : 0 ≤ 2 * N)
      (hσ.trans (by norm_num)) (hτ.trans (by norm_num)) hg
    refine (norm_sub_le_norm_sub_add_norm_sub _ (transportedAverage R gap c) _).trans ?_
    exact (add_le_add hm h4).trans (by linarith only [hNN, hNN'])
  suffices hP : ‖purePart (transportedAverage R y c)‖ ≤ 4 * (F.blockSide : ℝ) * (2 * N) from ⟨hW, hP⟩
  refine (norm_purePart_le _).trans ((norm_transportedAverage_le R y c).trans ?_)
  exact (lineBlockAverage_le hodd hl).trans (by linarith only [show 0 ≤ (F.blockSide : ℝ) * N by positivity])
-- Keep the gauged contour sum opaque while applying the matrix estimates.
attribute [local irreducible] liftedBondMean in
theorem remainder_bounds (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {y : F.Site j → Fin 4 → ComplexQuat} {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hσ : σ ≤ 1 / 64)
    (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c y ≤ 1 / 1024) (href : ContoursCloseAt R c σ) :
    (0 < (liftedBondMean R c y).det.re ∧ ‖linearizedUnit R c y‖ ≤ 2 ∧ ‖principalSqrt (liftedBondMean R c y).det‖ ≤ 2) ∧
    ‖unitRemainder R c y‖ ≤ 200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c y ^ 2 + σ * bondHullNorm c y) ∧
    ‖sqrtRemainder R c y‖ ≤ 200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c y ^ 2 + σ * bondHullNorm c y) ∧
    ‖meanRemainder R c y‖ ≤ 200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c y ^ 2 + σ * bondHullNorm c y) := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  let N := bondHullNorm c y
  have hN0 : 0 ≤ N := bondHullSum_nonneg c fun _ _ => norm_nonneg _
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (href 0 (BlockAverages.centredCube_origin hodd.pos) 1)
  have hτ := (lifted_small hL1 hN0 hy).2
  have hLL : (F.blockSide : ℝ) ≤ (F.blockSide : ℝ) ^ 2 := by nlinarith only [hL1]
  have hNN : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ 2 * N ^ 2 := by positivity
  have hSN : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ 2 * (σ * N) := by positivity
  have hSN' := mul_le_mul_of_nonneg_right hLL (mul_nonneg hσ0 hN0)
  let w : UnitQuaternion := polarUnit (contourAverage R c)
  obtain ⟨hW, hP⟩ := lifted_errors (y := y) (c := c) hodd hj hσ hy href
  obtain ⟨h1, h2, h3⟩ := polar_estimates (M := liftedBondMean R c y) (w := w)
    (abs_norm_contourAverage_sub_one_le hodd href) (NearBlockMean.norm_contour_le hodd R c)
    hσ hτ hP (trace_purePart _) hW
  have hsq := pow_le_pow_left₀ ((norm_nonneg _).trans hP) hτ 2
  have hστ := mul_le_mul hσ hτ ((norm_nonneg _).trans hP) (by norm_num)
  have hU : ‖linearizedUnit R c y‖ ≤ 2 :=
    (norm_add_le_of_le (norm_add_le_of_le (norm_one (α := ComplexQuat)).le hP) h2).trans
      (by linarith only [hτ, hsq, hστ])
  have hs : ‖principalSqrt (liftedBondMean R c y).det‖ ≤ 2 := by
    refine (norm_le_norm_sub_add _ ((‖contourAverage R c‖ : ℝ) : ℂ)).trans (le_trans (add_le_add h3 le_rfl) ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    linarith only [NearBlockMean.norm_contour_le hodd R c, hsq, hστ]
  refine ⟨⟨h1, hU, hs⟩, h2.trans ?_, h3.trans ?_, hW.trans ?_⟩
  all_goals linarith only [hNN, hSN, hSN']
theorem det_one_add_mem_slitPlane {e : ComplexQuat} (he : ‖e‖ ≤ 1 / 8) :
    ((1 : ComplexQuat) + e).det ∈ Complex.slitPlane := by
  rw [det_one_add]
  refine Complex.mem_slitPlane_of_norm_lt_one ((norm_add_le_of_le (norm_trace_le e) (norm_det_le e)).trans_lt ?_)
  nlinarith [norm_nonneg e]
end YangMills.Construction.ComplexRemainders

namespace YangMills.Construction.BlockAverages
open scoped Quaternion Matrix.Norms.L2Operator
namespace ContourMean
open LatticePaths FlatPairing LatticeFractionalIntegration ComplexContours ComplexRemainders
  ComplexChainStep ComplexifiedQuaternions

theorem norm_ofUnit_gap (u : UnitQuaternion) : ‖ofUnit u - 1‖ = ‖(u : ℍ[ℝ]) - 1‖ := by
  change ‖ofQuatRingHom (u : ℍ[ℝ]) - 1‖ = _
  rw [← map_one ofQuatRingHom, ← map_sub]; exact norm_ofQuat _


end ContourMean
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.ComplexLevels
open scoped Quaternion Matrix.Norms.L2Operator
open YangMills.Construction.BlockAverages YangMills.Construction.ComplexifiedQuaternions YangMills.Construction.ComplexContours YangMills.Construction.ComplexRemainders YangMills.Construction.ComplexChainStep YangMills.Construction.BlockLines YangMills.Construction.LatticePaths YangMills.Construction.LatticeFractionalIntegration YangMills.Construction.FlatPairing
variable {F : BlockFrame} {j : ℕ}
theorem liftedField_linkDeviation {X : F.ComplexField j} {R : F.GaugeField j} {b : F.Site j} {i : Fin 4}
    (hdet : (X b i).det = 1) : liftedField R (linkDeviation X R) b i = X b i := by
  rw [liftedField, linkDeviation, add_sub_cancel]
  simp [unitPart, Matrix.det_mul, hdet, det_ofUnit, principalSqrt, mul_assoc, ofUnit_inv_mul]
def levelDeviation (R : F.FieldChain) (W : ComplexChainChart F) (j : ℕ) : F.Site j → Fin 4 → ComplexQuat :=
  linkDeviation (complexChartField R W j) (R j)
def levelSource (W : ComplexChainChart F) (j : ℕ) (y : F.Site (j + 1)) (i : Fin 4) : ComplexQuat :=
  unitExp (complexifiedImaginary (W.re.coarse j y i) (W.im.coarse j y i))
theorem linearizedUnit_eq_unitPart_mul_polarUnit_inv
    (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    linearizedUnit R c y = unitPart (liftedBondMean R c y) * ofUnit (polarUnit (contourAverage R c))⁻¹ := by
  simp only [linearizedUnit, unitRemainder]; abel
theorem det_complexChartField (R : F.FieldChain) (W : ComplexChainChart F) (j : ℕ)
    (x : F.Site j) (i : Fin 4) : (complexChartField R W j x i).det = 1 := by
  cases j <;> simp only [complexChartField, Matrix.det_mul, det_unitExp, det_ofUnit, det_unitPart, one_mul]

theorem complexGaugedContourAverage_eq_liftedBondMean (R : F.FieldChain) (W : ComplexChainChart F)
    (c : F.Site (j + 1) × Fin 4) : complexGaugedContourAverage (complexChartField R W j)
    (complexBalancingGauge (complexChartField R W j) (R j)) c = liftedBondMean (R j) c (levelDeviation R W j) := by
  have e : liftedField (R j) (levelDeviation R W j) = complexChartField R W j :=
    funext fun x => funext fun i => liftedField_linkDeviation (R := R j) (det_complexChartField R W j x i)
  rw [liftedBondMean, e]

theorem levelDeviation_succ (R : F.FieldChain) (W : ComplexChainChart F) (c : F.Site (j + 1) × Fin 4) :
    levelDeviation R W (j + 1) c.1 c.2 = levelSource W j c.1 c.2 *
      conjByUnit (referenceDefect R j c) (linearizedUnit (R j) c (levelDeviation R W j)) - 1 := by
  set w : UnitQuaternion := polarUnit (contourAverage (R j) c) with hw
  set m : UnitQuaternion := referenceDefect R j c with hm'
  have hR : R (j + 1) c.1 c.2 = m * w := by simp only [hm', referenceDefect, hw, inv_mul_cancel_right]
  rw [linearizedUnit_eq_unitPart_mul_polarUnit_inv, ← (complexGaugedContourAverage_eq_liftedBondMean R W c)]
  simp only [levelDeviation, linkDeviation, levelSource, complexChartField]; rw [hR, conjByUnit]
  simp only [mul_inv_rev, ofUnit_mul, mul_assoc] <;> rfl
def hullBondCount (L : ℕ) : ℝ := 8 * (L : ℝ) ^ 4 + (L : ℝ) ^ 5
theorem one_le_hullBondCount {L : ℕ} (hodd : Odd L) : 1 ≤ hullBondCount L := by
  unfold hullBondCount
  linarith [show (1 : ℝ) ≤ (L : ℝ) ^ 4 from one_le_pow₀ (by exact_mod_cast hodd.pos), show (0 : ℝ) ≤ (L : ℝ) ^ 5 by positivity]
theorem card_hullOffsets_le (hodd : Odd F.blockSide) :
    ((hullOffsets F.blockSide).card : ℝ) ≤ hullBondCount F.blockSide := by
  have h : (blockBondPairs F.blockSide).card ≤
      (centredCube F.blockSide ×ˢ (Finset.univ : Finset (Fin 4))).card := Finset.card_filter_le _ _
  rw [Finset.card_product, card_centredCube hodd, Finset.card_univ, Fintype.card_fin] at h
  have h' : ((blockBondPairs F.blockSide).card : ℝ) ≤ ((F.blockSide ^ 4 * 4 : ℕ) : ℝ) := by exact_mod_cast h
  simp only [hullOffsets, hullBondCount, Finset.card_disjSum, Finset.card_product,
    card_centredCube hodd, Finset.card_range]
  push_cast at h' ⊢; nlinarith only [h']
theorem bondHullSum_le (hodd : Odd F.blockSide) {c : F.Site (j + 1) × Fin 4} {f : F.Site j → Fin 4 → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf : HoldsOnHull c (fun b i => f b i ≤ t)) : bondHullSum c f ≤ hullBondCount F.blockSide * t := by
  refine (Finset.sum_le_card_nsmul _ _ t (hullBondAt_spec hf)).trans ?_
  simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (card_hullOffsets_le hodd) ht
theorem lineBlockAverage_le_bondHullSum (hodd : Odd F.blockSide) {f : F.Site j → Fin 4 → ℝ}
    (hf : ∀ x d, 0 ≤ f x d) (c : F.Site (j + 1) × Fin 4) : lineBlockAverage f c ≤ bondHullSum c f := by
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  rw [lineBlockAverage, bondHullSum_eq_sum, Finset.sum_product]
  refine le_add_of_nonneg_of_le ?_ (mul_le_of_le_one_left ?_ ?_)
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => hf _ _) (Finset.sum_nonneg fun _ _ => hf _ _)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf _ _
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ hL)

/-- The hull norm already sums the deviations of all incident bonds.
Using that sum directly avoids a second factor counting the hull. -/
theorem norm_levelDeviation_succ_le (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) (R : F.FieldChain)
    (W : ComplexChainChart F) {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hσ : σ ≤ 1 / 64)
    (hsm : 8 * (F.blockSide : ℝ) * bondHullNorm c (levelDeviation R W j) ≤ 1 / 1024)
    (href : ContoursCloseAt (R j) c σ) (hM : ‖levelSource W j c.1 c.2 - 1‖ ≤ 1) :
    let t := bondHullNorm c (levelDeviation R W j)
    let m := ‖levelSource W j c.1 c.2 - 1‖
    ‖levelDeviation R W (j + 1) c.1 c.2‖ ≤ lineBlockAverage (fun x i => ‖levelDeviation R W j x i‖) c +
        (m + (2 * (200000 * (F.blockSide : ℝ) ^ 2) + 1) * (t * (t + σ + m))) := by
  obtain ⟨-, hq, -⟩ := remainder_bounds hodd hj hσ hsm href
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans (href 0 (BlockAverages.centredCube_origin hodd.pos) 1)
  have ht := bondHullNorm_nonneg c (levelDeviation R W j)
  have hp := (norm_purePart_le _).trans (norm_transportedAverage_le (R j) (levelDeviation R W j) c)
  have hpt : ‖purePart (transportedAverage (R j) (levelDeviation R W j) c)‖ ≤ bondHullNorm c (levelDeviation R W j) := hp.trans (lineBlockAverage_le_bondHullSum hodd (fun _ _ => norm_nonneg _) c)
  rw [levelDeviation_succ R W c, linearizedUnit]; refine (norm_mul_sub_one_le_complexQuat _ _).trans ?_
  rw [add_assoc (1 : ComplexQuat), conjByUnit_add, conjByUnit_one, add_sub_cancel_left, norm_conjByUnit]
  have hb := norm_add_le (purePart (transportedAverage (R j) (levelDeviation R W j) c))
    (unitRemainder (R j) c (levelDeviation R W j))
  have hm := norm_nonneg (levelSource W j c.1 c.2 - 1)
  have hk : 0 ≤ 200000 * (F.blockSide : ℝ) ^ 2 := by positivity
  linarith only [hp, hb, hq, mul_le_mul_of_nonneg_left (hb.trans (add_le_add hpt hq)) hm,
    mul_le_mul_of_nonneg_right hM (mul_nonneg hk (add_nonneg (sq_nonneg (bondHullNorm c (levelDeviation R W j))) (mul_nonneg hσ0 ht))),
    mul_nonneg hσ0 ht, sq_nonneg (bondHullNorm c (levelDeviation R W j)), mul_nonneg hk (mul_nonneg ht hm)]
def ContoursNearUnit (R : F.FieldChain) (D : Finset F.Cell) (C s : ℝ) : Prop := ∀ j, j + 1 ≤ F.top →
    ∀ c ∈ innerBonds D (j + 1), ContoursCloseAt (R j) c (C * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j + 1))) ^ 2)
theorem inv_pow_le_one {L : ℕ} (hL : 1 ≤ L) (e : ℕ) : (1 / (L : ℝ)) ^ e ≤ 1 := by
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; exact h1)
theorem ContoursNearUnit.uniform {R : F.FieldChain} {D : Finset F.Cell} {C s : ℝ}
    (h : ContoursNearUnit R D C s) (hodd : Odd F.blockSide) (hCs : 0 ≤ C * s) :
    ∀ j, j + 1 ≤ F.top → ∀ c ∈ innerBonds D (j + 1), ContoursCloseAt (R j) c (C * s) :=
  fun j hj c hc g hg π => (h j hj c hc g hg π).trans (mul_le_of_le_one_right hCs
    (pow_le_one₀ (by positivity) (inv_pow_le_one hodd.pos _)))
end YangMills.Construction.ComplexLevels
end

namespace YangMills.Construction.ComplexAnalyticity
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexContours ComplexRemainders ComplexChainStep ComplexLevels ComplexifiedQuaternions
variable {F : BlockFrame} {j : ℕ}
section Operations
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {f : P → ComplexifiedQuaternions.ComplexQuat} {z : P}
theorem analyticAt_const_smul_complexQuat (c : ℂ) (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => c • f w) z := by
  exact (analyticAt_const (v := c)).smul hf
theorem analyticAt_trace (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => (f w).trace) z :=
  ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).analyticAt _).comp hf
theorem analyticAt_adjugate (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => Matrix.adjugate (f w)) z := by
  simp_rw [ComplexifiedQuaternions.adjugate_eq_trace_smul_sub]
  exact ((analyticAt_trace hf).smul analyticAt_const).sub hf
theorem analyticAt_det (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => (f w).det) z := by
  simp_rw [det_eq_trace_mul_adjugate_div_two]
  exact (analyticAt_trace (hf.mul (analyticAt_adjugate hf))).div_const
theorem analyticAt_principalSqrt_comp {g : P → ℂ} (hg : AnalyticAt ℂ g z) (hs : g z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w => principalSqrt (g w)) z := hg.cpow (analyticAt_const (v := (2⁻¹ : ℂ))) hs
theorem analyticAt_unitPart (hf : AnalyticAt ℂ f z) (hs : (f z).det ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun w => ComplexifiedQuaternions.unitPart (f w)) z := by
  have hev : (fun w => ComplexifiedQuaternions.unitPart (f w)) =ᶠ[nhds z]
      fun w => (principalSqrt (f w).det)⁻¹ • f w := by
    filter_upwards [(analyticAt_det hf).continuousAt.eventually_ne (Complex.slitPlane_ne_zero hs)] with w hw
    rw [ComplexifiedQuaternions.unitPart, if_neg hw]
  have hroot := analyticAt_principalSqrt_comp (analyticAt_det hf) hs
  exact AnalyticAt.congr ((hroot.inv (principalSqrt_ne_zero (Complex.slitPlane_ne_zero hs))).smul hf) hev.symm
theorem _root_.YangMills.Construction.CellFirstVariation.analyticAt_complexBlockFit_comp {M X : P → ComplexQuat} (hM : AnalyticAt ℂ M z)
    (hs : (M z).det ∈ Complex.slitPlane) (hX : AnalyticAt ℂ X z) :
    AnalyticAt ℂ (fun w => complexBlockFit (M w) (X w)) z := by
  simp only [complexBlockFit]
  exact (analyticAt_principalSqrt_comp (analyticAt_det hM) hs).sub
    (analyticAt_trace (hM.mul (analyticAt_adjugate hX))).div_const
theorem analyticAt_purePart (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => purePart (f w)) z :=
  analyticAt_const_smul_complexQuat _ (hf.sub (analyticAt_adjugate hf))
theorem analyticAt_conjByUnit (g : UnitQuaternion) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => conjByUnit g (f w)) z := (analyticAt_const.mul hf).mul analyticAt_const
theorem analyticAt_unitExp (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (fun w => unitExp (f w)) z := by
  exact AnalyticAt.comp (f := fun w => purePart (f w)) (x := z)
    (NormedSpace.exp_analytic (𝕂 := ℂ) (purePart (f z))) (analyticAt_purePart hf)
theorem analyticAt_complexPathHolonomy {X : P → F.ComplexField j} {x : F.Site j} {l : List PathStep}
    (hbonds : PathBondsSatisfy (fun b i => AnalyticAt ℂ (fun w => X w b i) z) x l) :
    AnalyticAt ℂ (fun w => complexPathHolonomy (X w) x l) z := by
  induction l generalizing x with
  | nil => simp only [complexPathHolonomy]; exact analyticAt_const
  | cons st rest ih =>
    simp only [complexPathHolonomy]; refine AnalyticAt.mul ?_ (ih hbonds.2)
    rcases hs : st.2 with _ | _ <;> have hfirst := hbonds.1
    · simp only [crossedBond, hs, Bool.false_eq_true, if_false] at hfirst
      simpa only [complexLinkValue, hs, Bool.false_eq_true, if_false] using analyticAt_adjugate hfirst
    · simp only [crossedBond, hs, if_true] at hfirst; simpa only [complexLinkValue, hs, if_true] using hfirst
theorem analyticAt_complexBalancingGauge (hodd : Odd F.blockSide) {X : P → F.ComplexField j} (R : F.GaugeField j)
    {y : F.Site (j + 1)} {t : ℝ} (ht : 0 ≤ t) (hτ : 4 * (F.blockSide : ℝ) * t ≤ 1 / 8) (hlegs : ∀ h ∈
    centredCube F.blockSide, ∀ π, AnalyticAt ℂ (fun w => complexPathHolonomy (X w) (refineSite y) (axisPath h π)) z)
    (hnear : ∀ h ∈ centredCube F.blockSide, ∀ π, PathNearReal (X z) R t (refineSite y) (axisPath h π)) :
    AnalyticAt ℂ (fun w => complexBalancingGauge (X w) R y) z := by
  have hbound := (legBounds hodd ht (by linarith) hnear).1
  have hslit := det_one_add_mem_slitPlane (hbound.trans hτ); rw [add_sub_cancel] at hslit
  simp only [complexBalancingGauge]; refine analyticAt_adjugate (analyticAt_unitPart ?_ hslit)
  simp only [complexRelativePathAverage]; refine analyticAt_const_smul_complexQuat _ ?_
  exact Finset.analyticAt_fun_sum _ fun h hh => Finset.analyticAt_fun_sum _ fun π _ =>
    (hlegs h hh π).mul analyticAt_const
theorem gaugedContourAverage_analyticAt (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    {X : P → F.ComplexField j} (R : F.GaugeField j) {c : F.Site (j + 1) × Fin 4} {t σ : ℝ} (ht : 0 ≤ t)
    (hτ : 4 * (F.blockSide : ℝ) * t ≤ 1 / 1024) (hgood : ContoursNearReal (X z) R t σ c)
    (hX : HoldsOnHull c (fun b i => AnalyticAt ℂ (fun w => X w b i) z)) :
    AnalyticAt ℂ (fun w => complexGaugedContourAverage (X w) (complexBalancingGauge (X w) R) c) z := by
  have hleg (h) (hh : h ∈ centredCube F.blockSide) (π) :
      AnalyticAt ℂ (fun w => complexPathHolonomy (X w) (refineSite c.1) (axisPath h π)) z := analyticAt_complexPathHolonomy
      (pathBondsSatisfy_axisPath _ (fun v hv k hk => (hX.1 v hv k hk).1) hh π)
  have hfar : ∀ h ∈ centredCube F.blockSide, ∀ π, AnalyticAt ℂ
    (fun w => complexPathHolonomy (X w) (refineSite (c.1 + unitStep (j + 1) c.2)) (axisPath h π)) z := fun h hh π =>
    analyticAt_complexPathHolonomy (pathBondsSatisfy_axisPath _ (fun v hv k hk => (hX.1 v hv k hk).2) hh π)
  have hline (h) (hh : h ∈ centredCube F.blockSide) : AnalyticAt ℂ (fun w => complexPathHolonomy
    (X w) (refineSite c.1 + siteOfCoords j h) (List.replicate F.blockSide (c.2, true))) z :=
    analyticAt_complexPathHolonomy (pathBondsSatisfy_replicate _ _ _ fun r hr => hX.2 h hh r hr)
  have hmean : AnalyticAt ℂ (fun w => complexContourAverage (X w) c) z := by
    simp only [complexContourAverage]; refine analyticAt_const_smul_complexQuat _ ?_
    refine Finset.analyticAt_fun_sum _ fun h hh => Finset.analyticAt_fun_sum _ fun π _ => ?_
    simp only [complexPathHolonomy_bondContour hj]
    exact ((hleg h hh π).mul (hline h hh)).mul (analyticAt_adjugate (hfar h hh π))
  have hτ8 : 4 * (F.blockSide : ℝ) * t ≤ 1 / 8 := by linarith
  have hgauge' := analyticAt_complexBalancingGauge hodd R ht hτ8 hfar hgood.nearFarLegs
  exact ((analyticAt_complexBalancingGauge hodd R ht hτ8 hleg hgood.nearLegs).mul hmean).mul (analyticAt_adjugate hgauge')
end Operations

theorem analyticAt_fieldLine (y e : F.Site j → Fin 4 → ComplexQuat) (z : ℂ) (b : F.Site j) (i : Fin 4) :
    AnalyticAt ℂ (fun w => (y + w • e) b i) z := by
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {z : P}
attribute [local irreducible] liftedBondMean in
/-- Only analyticity on the bonds in the hull is needed for the lifted mean. -/
theorem analyticAt_liftedBondMean (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {y : P → F.Site j → Fin 4 → ComplexQuat} {c : F.Site (j + 1) × Fin 4} {σ : ℝ}
    (hσ : σ ≤ 1 / 64) (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c (y z) ≤ 1 / 1024) (href : ContoursCloseAt R c σ)
    (ha : HoldsOnHull c (fun x i => AnalyticAt ℂ (fun w => y w x i) z)) :
    AnalyticAt ℂ (fun w => liftedBondMean R c (y w)) z ∧ 0 < (liftedBondMean R c (y z)).det.re := by
  let N := bondHullNorm c (y z)
  have hN0 : 0 ≤ N := bondHullSum_nonneg c fun _ _ => norm_nonneg _
  obtain ⟨hN32, hτ⟩ := lifted_small (L := F.blockSide) (by exact_mod_cast hodd.pos) hN0 hy
  have hnn : ∀ x i, (0 : ℝ) ≤ ‖y z x i‖ := fun _ _ => norm_nonneg _
  have hg := contoursNearReal_liftedField (y := y z) (c := c) hN32 href
  have hb {b i} (h : ‖y z b i‖ ≤ N) (hf : AnalyticAt ℂ (fun w => y w b i) z) :
      AnalyticAt ℂ (fun w => liftedField R (y w) b i) z := by
    have hs := det_one_add_mem_slitPlane (h.trans (hN32.trans (by norm_num)))
    simp only [liftedField]; exact (analyticAt_unitPart (analyticAt_const.add hf) hs).mul analyticAt_const
  refine ⟨?_, (remainder_bounds (y := y z) (c := c) hodd hj hσ hy href).1.1⟩
  unfold liftedBondMean
  refine gaugedContourAverage_analyticAt (X := fun w => liftedField R (y w)) hodd hj R
    (by positivity) hτ hg ⟨fun v hv k hk => ?_, fun h hh r hr => ?_⟩
  · have hp := le_bondHullSum_of_block c hnn hv k hk
    exact ⟨hb hp.1 (ha.1 v hv k hk).1, hb hp.2 (ha.1 v hv k hk).2⟩
  · exact hb (le_bondHullSum_of_line c hnn hh hr) (ha.2 h hh r hr)

theorem analyticAt_chartMean (hodd : Odd F.blockSide) (R : F.FieldChain) {D : Finset F.Cell}
    {W : P → ComplexChainChart F} {t σ : ℝ}
    (ht : 0 ≤ t) (hσ : σ ≤ 1 / 64) (hτ : 8 * (F.blockSide : ℝ) * (hullBondCount F.blockSide * t) ≤ 1 / 1024)
    (hj : j < F.top) {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds D (j + 1))
    (hgap : ∀ b ∈ innerBonds D j, ‖levelDeviation R (W z) j b.1 b.2‖ ≤ t) (href : ContoursCloseAt (R j) c σ)
    (hF : ∀ b ∈ innerBonds D j, AnalyticAt ℂ (fun w => complexChartField R (W w) j b.1 b.2) z) :
    AnalyticAt ℂ (fun w => complexGaugedContourAverage (complexChartField R (W w) j)
      (complexBalancingGauge (complexChartField R (W w) j) (R j)) c) z ∧
    0 < (complexGaugedContourAverage (complexChartField R (W z) j)
      (complexBalancingGauge (complexChartField R (W z) j) (R j)) c).det.re := by
  simp only [complexGaugedContourAverage_eq_liftedBondMean]
  have hn : bondHullNorm c (levelDeviation R (W z) j) ≤ hullBondCount F.blockSide * t :=
    bondHullSum_le (f := fun x i => ‖levelDeviation R (W z) j x i‖) hodd ht (holdsOnHull_of_innerBonds hj hodd hc
      (Q := fun x i => ‖levelDeviation R (W z) j x i‖ ≤ t) hgap)
  refine analyticAt_liftedBondMean (y := fun w => levelDeviation R (W w) j) hodd hj hσ
    ((mul_le_mul_of_nonneg_left hn (by positivity)).trans hτ) href
    (holdsOnHull_of_innerBonds hj hodd hc fun b hb => ?_)
  simp only [levelDeviation, linkDeviation]; exact ((hF b hb).mul analyticAt_const).sub analyticAt_const
end YangMills.Construction.ComplexAnalyticity
