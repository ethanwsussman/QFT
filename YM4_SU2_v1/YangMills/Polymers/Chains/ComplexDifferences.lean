import YangMills.Polymers.Chains.FitsInCoordinates
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction
open BlockAverages ComplexifiedQuaternions LevelRecursion
def ComplexCells.lowerBonds (D : Finset F.Cell) : Finset (Σ m : ℕ, F.Site (m + 1) × Fin 4) :=
  (Finset.range (F.top - 1)).sigma fun m => innerBonds D (m + 1)
namespace CellSources
open ComplexCells
def baseSource (W : ComplexChainChart F) (x : F.Site 0) (i : Fin 4) : ComplexQuat :=
  complexifiedImaginary (W.re.fine x i) (W.im.fine x i)
def upperSource (W : ComplexChainChart F) (x : Σ m : ℕ, F.Site (m + 1) × Fin 4) : ComplexQuat :=
  complexifiedImaginary (W.re.coarse x.1 x.2.1 x.2.2) (W.im.coarse x.1 x.2.1 x.2.2)
theorem mem_lowerBonds {D : Finset F.Cell} {m : ℕ} (hm : m + 1 < F.top) {c : F.Site (m + 1) × Fin 4}
    (hc : c ∈ innerBonds D (m + 1)) : (⟨m, c⟩ : Σ m : ℕ, F.Site (m + 1) × Fin 4) ∈ lowerBonds D :=
  Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show m < F.top - 1 by omega), hc⟩
theorem finsetLpNorm_level_le_lowerBonds {D : Finset F.Cell} {m : ℕ} (hm : m + 1 < F.top)
    (f : (Σ m : ℕ, F.Site (m + 1) × Fin 4) → ℝ) :
    finsetLpNorm 2 (innerBonds D (m + 1)) (fun c => f ⟨m, c⟩) ≤ finsetLpNorm 2 (lowerBonds D) f := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
  refine FinitePowerEstimates.sum_comp_le_of_injOn (A := innerBonds D (m + 1)) (B := lowerBonds D)
    (T := fun c => (⟨m, c⟩ : Σ m : ℕ, F.Site (m + 1) × Fin 4)) (g := fun x => |f x| ^ 2) ?_ ?_
    (fun _ _ => by positivity)
  · intro c _ c' _ e; simpa using e
  · exact fun c hc => mem_lowerBonds hm hc
end CellSources
end YangMills.Construction
namespace YangMills.Construction.ComplexDifferences
open scoped Quaternion Matrix.Norms.L2Operator
open ComplexifiedQuaternions BlockAverages ComplexContours ComplexRemainders ComplexLevels LevelRecursion HullBounds
  ComplexChainStep LatticePaths LatticeFractionalIntegration FiniteDifferences
open ComplexAnalyticity
variable {j : ℕ}
def hullBallRadius (L : ℕ) : ℝ := 1 / (8192 * (L : ℝ))
theorem eight_mul_le_of_lt_hullBallRadius (hodd : Odd F.blockSide) {N : ℝ} (hN : N < hullBallRadius F.blockSide) :
    8 * (F.blockSide : ℝ) * N ≤ 1 / 1024 := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  unfold hullBallRadius at hN; rw [lt_div_iff₀ (by positivity)] at hN; nlinarith
theorem analyticAt_transportedAverage_line (R : F.GaugeField j) (y e : F.Site j → Fin 4 → ComplexQuat)
    (c : F.Site (j + 1) × Fin 4) (z : ℂ) : AnalyticAt ℂ (fun w => transportedAverage R (y + w • e) c) z := by
  simp only [transportedAverage, blockContourMean]; refine analyticAt_const_smul_complexQuat _ ?_
  refine Finset.analyticAt_fun_sum _ fun h _ => Finset.analyticAt_fun_sum _ fun π _ =>
    Finset.analyticAt_fun_sum _ fun r _ => ?_
  exact analyticAt_conjByUnit _ (analyticAt_fieldLine y e z _ _)
/-- The mean, its length and its polar unit share one chart and one error estimate. -/
def bondRemainders (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :=
  (unitRemainder R c y, sqrtRemainder R c y, meanRemainder R c y)
-- The analytic and remainder estimates already encapsulate the lifted mean.
attribute [local irreducible] liftedBondMean in
theorem bondRemainders_quadraticBound (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hσ : σ ≤ 1 / 64) (href : ContoursCloseAt R c σ) :
    QuadraticBoundOnBall (bondHullNorm c) (bondRemainders R c) (200000 * (F.blockSide : ℝ) ^ 2) σ
      (hullBallRadius F.blockSide) where
  triangle := bondHullNorm_add_le c
  homogeneous := bondHullNorm_smul c
  holomorphic := by
    intro y e z hz
    obtain ⟨hd, hre⟩ := analyticAt_liftedBondMean (R := R) (c := c) (y := fun w : ℂ => y + w • e)
      (z := z) hodd hj hσ (eight_mul_le_of_lt_hullBallRadius hodd hz) href ⟨fun _ _ _ _ =>
      ⟨analyticAt_fieldLine y e z _ _, analyticAt_fieldLine y e z _ _⟩, fun _ _ _ _ => analyticAt_fieldLine y e z _ _⟩
    have hu := analyticAt_unitPart hd (Or.inl hre)
    have hl := analyticAt_purePart (analyticAt_transportedAverage_line R y e c z)
    simp only [bondRemainders, unitRemainder, sqrtRemainder, meanRemainder]
    refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk ?_ ?_)
    · exact (((hu.mul analyticAt_const).sub analyticAt_const).sub hl).differentiableAt
    · exact ((analyticAt_principalSqrt_comp (analyticAt_det hd) (Or.inl hre)).sub analyticAt_const).differentiableAt
    · exact (((hd.mul analyticAt_const).sub analyticAt_const).sub hl).differentiableAt
  bound := by
    intro y hy; simp only [bondRemainders, Prod.norm_def, max_le_iff]
    exact (remainder_bounds (y := y) (c := c) hodd hj hσ (eight_mul_le_of_lt_hullBallRadius hodd hy) href).2
theorem norm_exp_sub_one_sub_le {x : ComplexQuat} (hx : ‖x‖ ≤ 1) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  exact _root_.YangMills.Construction.ExponentialPowerBounds.norm_exp_sub_one_sub_le_sq (𝕂 := ℂ) hx
theorem unitExp_zero : unitExp 0 = 1 := by simp [unitExp, purePart_eq_sub_half_trace, NormedSpace.exp_zero]
theorem norm_unitExp_sub_one_sub_purePart_le {y : ComplexQuat} (hy : ‖y‖ ≤ 1) : ‖unitExp y -
    1 - purePart y‖ ≤ ‖y‖ ^ 2 := (norm_exp_sub_one_sub_le ((norm_purePart_le y).trans hy)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_purePart_le y) 2)
theorem unitExp_quadraticBound :
    QuadraticBoundOnBall (fun e : ComplexQuat => ‖e‖) (fun e => unitExp e - 1 - purePart e) 1 0 1 where
  triangle := norm_add_le
  homogeneous := fun z a => norm_smul z a
  holomorphic := by
    intro y e z hz
    have hl : AnalyticAt ℂ (fun w : ℂ => y + w • e) z := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (((analyticAt_unitExp hl).sub analyticAt_const).sub (analyticAt_purePart hl)).differentiableAt
  bound := by
    intro y hy; simpa only [zero_mul, add_zero, one_mul] using norm_unitExp_sub_one_sub_purePart_le hy.le
theorem norm_unitExp_sub_le {y y' : ComplexQuat} (hy : ‖y‖ ≤ 1 / 4000) (hy' : ‖y'‖ ≤ 1 / 4000) :
    ‖unitExp y' - unitExp y‖ ≤ 2 * ‖y' - y‖ := by
  have h := unitExp_quadraticBound.norm_sub_le (by norm_num) (by norm_num)
    (t := 1 / 4000) (by norm_num) (by norm_num) hy hy'
  refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add_le_of_le h (norm_purePart_le (y' - y))).trans ?_)
  · rw [purePart_sub]; abel
  linarith only [norm_nonneg (y' - y)]
theorem norm_unitExp_sub_one_le {y : ComplexQuat} (hy : ‖y‖ ≤ 1 / 256) : ‖unitExp y - 1‖ ≤ 2 * ‖y‖ := by
  have h := norm_unitExp_sub_one_sub_purePart_le (y := y) (by linarith)
  nlinarith [norm_nonneg y, norm_purePart_le y, norm_sub_norm_le (unitExp y - 1) (purePart y)]
theorem norm_unitExp_second_diff_le {y e₁ e₂ : ComplexQuat} (hy : ‖y‖ ≤ 1 / 4000) (h1 : ‖e₁‖ ≤ 1 / 4000) (h2 : ‖e₂‖ ≤
    1 / 4000) : ‖unitExp (y + e₁ + e₂) - unitExp (y + e₁) - unitExp (y + e₂) + unitExp y‖ ≤ 8256 * ‖e₁‖ * ‖e₂‖ := by
  have h := unitExp_quadraticBound.norm_second_diff_le (by norm_num) (by norm_num)
    (by norm_num) (y := y) (e₁ := e₁) (e₂ := e₂) (t := 1 / 4000) (by norm_num) (by norm_num) hy h1 h2
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.trans ?_)
  · simp only [purePart_add]; abel
  linarith [mul_nonneg (norm_nonneg e₁) (norm_nonneg e₂)]
theorem principalSqrt_liftedBondMean_eq
    (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j → Fin 4 → ComplexQuat) :
    principalSqrt (liftedBondMean R c y).det = ((‖contourAverage R c‖ : ℝ) : ℂ) + sqrtRemainder R c y := by
  unfold sqrtRemainder; abel
theorem liftedBondMean_mul_polarUnit_inv_eq (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (y : F.Site j →
    Fin 4 → ComplexQuat) (h : 0 < (liftedBondMean R c y).det.re) : liftedBondMean R c y * ofUnit (polarUnit
    (contourAverage R c))⁻¹ = (((‖contourAverage R c‖ : ℝ) : ℂ) + sqrtRemainder R c y) • linearizedUnit R c y := by
  have hne : (liftedBondMean R c y).det ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  rw [linearizedUnit_eq_unitPart_mul_polarUnit_inv, ← principalSqrt_liftedBondMean_eq,
    ← smul_mul_assoc, principalSqrt_det_smul_unitPart hne]
theorem polar_first_difference (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {c : F.Site (j + 1) × Fin 4} {σ t : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 64)
    (href : ContoursCloseAt R c σ) (ht : 0 ≤ t) (hsm : 3 * (t + σ) < hullBallRadius F.blockSide)
    {y y' : F.Site j → Fin 4 → ComplexQuat} (hy : bondHullNorm c y ≤ t) (hy' : bondHullNorm c y' ≤ t) :
    ‖sqrtRemainder R c y' - sqrtRemainder R c y‖ ≤
      12 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ) * bondHullNorm c (y' - y) ∧
    ‖linearizedUnit R c y' - linearizedUnit R c y‖ ≤ lineBlockAverage (fun x d => ‖(y' - y) x d‖) c +
      12 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ) * bondHullNorm c (y' - y) := by
  have hq := (bondRemainders_quadraticBound hodd hj hσ href).norm_sub_le (by positivity) hσ0.le ht hsm hy hy'
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, bondRemainders] at hq
  have hl := (norm_purePart_le _).trans (norm_transportedAverage_le R (y' - y) c)
  refine ⟨hq.2.1, le_trans (le_of_eq (congrArg norm ?_)) (norm_add_le_of_le hl hq.1)⟩
  rw [transportedAverage_sub, purePart_sub]; simp only [linearizedUnit]; abel
theorem transportedAverage_add (R : F.GaugeField j) (f g : F.Site j → Fin 4 → ComplexQuat) (c : F.Site
    (j + 1) × Fin 4) : transportedAverage R (f + g) c = transportedAverage R f c + transportedAverage R g c := by
  simp only [transportedAverage, Pi.add_apply, ← blockContourMean_add, ← Finset.sum_add_distrib, conjByUnit_add]
/-- The mixed product estimate also handles first differences by repeating the
initial corner. Only the line average has to retain coefficient one. -/
private theorem levelProduct_difference (μ : UnitQuaternion)
    {E₀ E₁ E₂ E₃ U₀ U₁ U₂ U₃ : ComplexQuat} {A τ Q h Lip K n₁ n₂ : ℝ}
    (hA : 2 ≤ A) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) (hE : ‖E₁ + E₂ - E₀‖ ≤ 1 + τ)
    (hQh : Q ≤ h) (hl : 0 ≤ Lip) (hh : 0 ≤ h) (hk : 0 ≤ K) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hu : ‖U₃‖ ≤ 2) (hp : ‖U₁ - U₀‖ ≤ 2 * n₁) (hq : ‖U₂ - U₀‖ ≤ 2 * n₂)
    (hg : ‖U₃ - U₁ - U₂ + U₀‖ ≤ Q + Lip * h + 64 * K * n₁ * n₂) :
    ‖(E₃ * conjByUnit μ U₃ - 1) - (E₁ * conjByUnit μ U₁ - 1) -
        (E₂ * conjByUnit μ U₂ - 1) + (E₀ * conjByUnit μ U₀ - 1)‖ ≤
      Q + ((128 * K * n₁ * n₂ + A * ‖E₃ - E₁ - E₂ + E₀‖ +
        2 * ‖E₁ - E₀‖ * n₂ + 2 * ‖E₂ - E₀‖ * n₁) + (τ + 2 * Lip) * h) := by
  have hm := FiniteProductEstimates.norm_fourPointDiff_mul_le E₀ E₁ E₂ E₃
    (conjByUnit μ U₀) (conjByUnit μ U₁) (conjByUnit μ U₂) (conjByUnit μ U₃)
  simp only [← conjByUnit_sub, ← conjByUnit_add, norm_conjByUnit] at hm
  have eq (x y w z : ComplexQuat) : (x - 1) - (y - 1) - (w - 1) + (z - 1) = x - y - w + z := by abel
  rw [eq]
  refine hm.trans ((add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hu.trans hA) (norm_nonneg _))
    (mul_le_mul hE hg (norm_nonneg _) (by positivity)))
    (mul_le_mul_of_nonneg_left hq (norm_nonneg _)))
    (mul_le_mul_of_nonneg_left hp (norm_nonneg _))).trans ?_)
  have he := mul_le_mul_of_nonneg_right (show 1 + τ ≤ 2 by linarith) (by positivity : 0 ≤ Lip * h + 64 * K * n₁ * n₂)
  linarith only [he, mul_le_mul_of_nonneg_left hQh hτ0]

theorem norm_levelDeviation_succ_sub_le (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) (R : F.FieldChain)
    (W W' : ComplexChainChart F) {c : F.Site (j + 1) × Fin 4} {σ t : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ 1 / 64)
    (href : ContoursCloseAt (R j) c σ) (ht : 0 ≤ t) (hsm : 3 * (t + σ) < hullBallRadius F.blockSide)
    (hy : bondHullNorm c (levelDeviation R W j) ≤ t) (hy' : bondHullNorm c (levelDeviation R W' j) ≤ t)
    (hE : ‖levelSource W j c.1 c.2 - 1‖ ≤ 1) :
    ‖levelDeviation R W' (j + 1) c.1 c.2 - levelDeviation R W (j + 1) c.1 c.2‖ ≤
      lineBlockAverage (fun z d => ‖(levelDeviation R W' j - levelDeviation R W j) z d‖) c +
        (2 * ‖levelSource W' j c.1 c.2 - levelSource W j c.1 c.2‖ +
          (‖levelSource W j c.1 c.2 - 1‖ + 24 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ)) *
            bondHullNorm c (levelDeviation R W' j - levelDeviation R W j)) := by
  let E := levelSource W j c.1 c.2
  let U := linearizedUnit (R j) c (levelDeviation R W j)
  have hu := (remainder_bounds hodd hj hσ (y := levelDeviation R W' j)
    (eight_mul_le_of_lt_hullBallRadius hodd (by linarith)) href).1.2.1
  have hE' : ‖E + E - E‖ ≤ 1 + ‖E - 1‖ := by
    rw [add_sub_cancel_right]
    simpa only [add_sub_cancel, CStarRing.norm_one] using norm_add_le (1 : ComplexQuat) (E - 1)
  have hmix := (polar_first_difference hodd hj hσ0 hσ href ht hsm hy hy').2
  have h := levelProduct_difference (referenceDefect R j c) (le_refl 2) (norm_nonneg _) hE hE'
    (E₃ := levelSource W' j c.1 c.2) (K := 200000 * (F.blockSide : ℝ) ^ 2)
    (Lip := 12 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ))
    (lineBlockAverage_le_bondHullSum hodd
      (fun z d => norm_nonneg ((levelDeviation R W' j - levelDeviation R W j) z d)) c)
    (by positivity) (bondHullSum_nonneg _ fun _ _ => norm_nonneg _)
    (by positivity) (le_refl 0) (le_refl 0) hu (U₁ := U) (U₂ := U) (U₀ := U)
    (by simp) (by simp) (by simpa only [sub_add_cancel, mul_zero, add_zero] using! hmix)
  rw [levelDeviation_succ R W' c, levelDeviation_succ R W c]
  simpa only [U, E, sub_add_cancel, mul_zero, zero_add, add_zero,
    show 2 * (12 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ)) =
      24 * (200000 * (F.blockSide : ℝ) ^ 2) * (t + σ) by ring] using! h
def secondDiffSource (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F) (m : ℕ) (y : F.Site (m + 1))
    (d : Fin 4) : ℝ :=
  128 * (200000 * (F.blockSide : ℝ) ^ 2) * bondHullNorm (y, d) (levelDeviation R W₁ m - levelDeviation R W₀ m) *
      bondHullNorm (y, d) (levelDeviation R W₂ m - levelDeviation R W₀ m) +
    6 * ‖levelSource W₃ m y d - levelSource W₁ m y d - levelSource W₂ m y d + levelSource W₀ m y d‖ +
    2 * ‖levelSource W₁ m y d - levelSource W₀ m y d‖ *
      bondHullNorm (y, d) (levelDeviation R W₂ m - levelDeviation R W₀ m) +
    2 * ‖levelSource W₂ m y d - levelSource W₀ m y d‖ *
      bondHullNorm (y, d) (levelDeviation R W₁ m - levelDeviation R W₀ m)
/-- The same four corners control recursion and the two bond energy estimates. -/
structure FourBondBounds (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F)
    (c : F.Site (j + 1) × Fin 4) (σ t : ℝ) : Prop where
  pos : 0 < σ
  spread : σ ≤ 1 / 64
  near : ContoursCloseAt (R j) c σ
  radius : 0 ≤ t
  small : 24 * (3 * t + σ) < hullBallRadius F.blockSide
  lip : 12 * (200000 * (F.blockSide : ℝ) ^ 2) * (3 * t + σ) ≤ 1
  norm₀ : bondHullNorm c (levelDeviation R W₀ j) ≤ t
  norm₁ : bondHullNorm c (levelDeviation R W₁ j) ≤ t
  norm₂ : bondHullNorm c (levelDeviation R W₂ j) ≤ t
  norm₃ : bondHullNorm c (levelDeviation R W₃ j) ≤ t
  diff₁ : bondHullNorm c (levelDeviation R W₁ j - levelDeviation R W₀ j) ≤ t
  diff₂ : bondHullNorm c (levelDeviation R W₂ j - levelDeviation R W₀ j) ≤ t
/-- The linear term survives in the mean and its unit factor. The length has
no linear part, so it only contributes the mixed error. -/
theorem FourBondBounds.mixed {R : F.FieldChain} {W₀ W₁ W₂ W₃ : ComplexChainChart F}
    {c : F.Site (j + 1) × Fin 4} {σ t : ℝ}
    (h : FourBondBounds R W₀ W₁ W₂ W₃ c σ t) (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) :
    let x₀ := levelDeviation R W₀ j; let x₁ := levelDeviation R W₁ j
    let x₂ := levelDeviation R W₂ j
    let x₃ := levelDeviation R W₃ j; let Δ := x₃ - x₁ - x₂ + x₀
    let U := linearizedUnit (R j) c; let ρ := sqrtRemainder (R j) c
    let M := liftedBondMean (R j) c
    let K := 200000 * (F.blockSide : ℝ) ^ 2
    let N := bondHullNorm c Δ; let L := 12 * K * (3 * t + σ)
    let S := 64 * K * bondHullNorm c (x₁ - x₀) * bondHullNorm c (x₂ - x₀)
    ‖U x₃ - U x₁ - U x₂ + U x₀‖ ≤ lineBlockAverage (fun x i => ‖Δ x i‖) c + L * N + S ∧
    ‖U x₃ - U x₁ - U x₂ + U x₀‖ ≤ 2 * N + S ∧ ‖ρ x₃ - ρ x₁ - ρ x₂ + ρ x₀‖ ≤ N + S ∧
    ‖M x₃ - M x₁ - M x₂ + M x₀‖ ≤ N + (N + S) := by
  intro x₀ x₁ x₂ x₃ Δ U ρ M K N L S
  have h4 := (bondRemainders_quadraticBound hodd hj h.spread h.near).norm_four_point_diff_le
    (x₀ := x₀) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (s := 3 * t)
    (by positivity) h.pos h.radius (by linarith [h.small, h.radius])
    (by linarith [h.small, h.radius, h.pos]) (by linarith [h.small, h.radius, h.pos])
    h.norm₀ h.diff₁ h.diff₂ (by unfold x₃; linarith [h.norm₃, h.radius])
    (by unfold x₀ x₁ x₂; linarith only [h.norm₀, h.diff₁, h.diff₂])
  simp only [Prod.norm_def, max_le_iff, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, bondRemainders] at h4
  let P := purePart (transportedAverage (R j) Δ c)
  have hP : ‖P‖ ≤ lineBlockAverage (fun x i => ‖Δ x i‖) c :=
    (norm_purePart_le _).trans (norm_transportedAverage_le _ _ _)
  have hN : lineBlockAverage (fun x i => ‖Δ x i‖) c ≤ N :=
    lineBlockAverage_le_bondHullSum hodd (fun _ _ => norm_nonneg _) c
  have hl : L * N ≤ N := mul_le_of_le_one_left (bondHullSum_nonneg _ fun _ _ => norm_nonneg _) h.lip
  have unit : ‖U x₃ - U x₁ - U x₂ + U x₀‖ ≤ lineBlockAverage (fun x i => ‖Δ x i‖) c + L * N + S := by
    rw [add_assoc _ (L * N), add_comm _ (L * N + S)]
    refine (norm_le_norm_sub_add _ P).trans (add_le_add (le_trans (le_of_eq (congrArg norm ?_)) h4.1) hP)
    simp only [U, linearizedUnit, P, Δ, transportedAverage_add, transportedAverage_sub, purePart_add, purePart_sub]
    abel
  refine ⟨unit, by linarith only [unit, hN, hl], h4.2.1.trans (add_le_add hl le_rfl), ?_⟩
  rw [← norm_mul_ofUnit (polarUnit (contourAverage (R j) c))⁻¹, add_comm N]
  refine (norm_le_norm_sub_add _ P).trans (add_le_add ?_ (hP.trans hN))
  refine le_trans (le_of_eq (congrArg norm ?_)) (h4.2.2.trans (add_le_add hl le_rfl))
  simp only [M, P, Δ, transportedAverage_add, transportedAverage_sub, purePart_add, purePart_sub,
    meanRemainder, add_mul, sub_mul]
  abel

theorem norm_levelDeviation_succ_second_diff_le (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) (R : F.FieldChain)
    (W₀ W₁ W₂ W₃ : ComplexChainChart F) {c : F.Site (j + 1) × Fin 4} {σ t τ : ℝ}
    (hv : FourBondBounds R W₀ W₁ W₂ W₃ c σ t) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1)
    (hE : ‖levelSource W₁ j c.1 c.2 + levelSource W₂ j c.1 c.2 - levelSource W₀ j c.1 c.2‖ ≤ 1 + τ) :
    ‖levelDeviation R W₃ (j + 1) c.1 c.2 - levelDeviation R W₁ (j + 1) c.1 c.2 -
        levelDeviation R W₂ (j + 1) c.1 c.2 + levelDeviation R W₀ (j + 1) c.1 c.2‖ ≤
      lineBlockAverage (fun z d => ‖(levelDeviation R W₃ j - levelDeviation R W₁ j - levelDeviation R W₂ j +
        levelDeviation R W₀ j) z d‖) c +
      (secondDiffSource R W₀ W₁ W₂ W₃ j c.1 c.2 + (τ + 2 * (12 * (200000 * (F.blockSide : ℝ) ^ 2) * (3 * t + σ))) *
          bondHullNorm c (levelDeviation R W₃ j - levelDeviation R W₁ j - levelDeviation R W₂ j +
            levelDeviation R W₀ j)) := by
  have mixed := (hv.mixed hodd hj).1
  obtain ⟨hσ0, hσ, href, ht, hsm, hLip, h0, h1, h2, h3, -, -⟩ := hv
  unfold secondDiffSource
  let x := fun W => levelDeviation R W j; let U := linearizedUnit (R j) c
  have hu {y : F.Site j → Fin 4 → ComplexQuat} (hy : bondHullNorm c y ≤ t) :
      ‖U y - U (x W₀)‖ ≤ 2 * bondHullNorm c (y - x W₀) := by
    have hsub := (polar_first_difference hodd hj hσ0 hσ href (t := 3 * t) (by positivity)
      (by linarith) (y := x W₀) (y' := y) (by unfold x; linarith) (by linarith)).2
    have hline := lineBlockAverage_le_bondHullSum hodd (fun z d => norm_nonneg ((y - x W₀) z d)) c
    have hn := bondHullNorm_nonneg c (y - x W₀)
    exact hsub.trans ((add_le_add hline (mul_le_of_le_one_left hn hLip)).trans_eq (two_mul _).symm)
  have hU₃ := (remainder_bounds hodd hj hσ (y := x W₃)
    (eight_mul_le_of_lt_hullBallRadius hodd (by unfold x; linarith)) href).1.2.1
  simp only [levelDeviation_succ R W₃ c, levelDeviation_succ R W₁ c,
    levelDeviation_succ R W₂ c, levelDeviation_succ R W₀ c]
  exact levelProduct_difference _ (by norm_num : (2 : ℝ) ≤ 6) hτ0 hτ hE
    (lineBlockAverage_le_bondHullSum hodd (fun _ _ => norm_nonneg _) c)
    (by positivity) (bondHullSum_nonneg _ fun _ _ => norm_nonneg _)
    (by positivity) (bondHullSum_nonneg _ fun _ _ => norm_nonneg _) (bondHullSum_nonneg _ fun _ _ => norm_nonneg _)
    hU₃ (hu h1) (hu h2) mixed
theorem finsetLpNorm_const_mul_le {ι : Type} {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) (f : ι → ℝ) {a : ℝ}
    (ha : 0 ≤ a) : finsetLpNorm P s (fun i => a * f i) ≤ a * finsetLpNorm P s f := (finsetLpNorm_scale hP s f ha).le
theorem weightedScaleNorm_zero_weight (D : Finset F.Cell) (p : F.Site 0) (P m : ℕ) (f : F.Site m → Fin 4 → ℝ) :
    weightedScaleNorm D p 0 P m f = finsetLpNorm P (innerBonds D m) fun b => f b.1 b.2 := by
  simp [weightedScaleNorm, scaleWeight]
def contourSpread (F : BlockFrame) (C₀ s : ℝ) (m : ℕ) : ℝ := C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (m + 1))) ^ 2
theorem contourSpread_pos (hodd : Odd F.blockSide) {C₀ s : ℝ} (hC : 0 < C₀) (hs : 0 < s) (m : ℕ) :
    0 < contourSpread F C₀ s m := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  unfold contourSpread; positivity
theorem contourSpread_le (hodd : Odd F.blockSide) {C₀ s : ℝ} (hC : 0 ≤ C₀) (hs : 0 ≤ s) (m : ℕ) :
    contourSpread F C₀ s m ≤ C₀ * s := by
  refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_pow_le_one hodd.pos _))
theorem le_of_finsetLpNorm_le {ι : Type} {P : ℕ} (hp : 1 ≤ P) {s : Finset ι} {f : ι → ℝ}
    {r : ℝ} (h : finsetLpNorm P s f ≤ r) {i : ι} (hi : i ∈ s) : f i ≤ r :=
  (le_abs_self _).trans ((ComplexCells.abs_le_finsetLpNorm hp _ hi).trans h)

open CellSources ComplexCells
/-- A single chart radius controls the deviations on every level.
The sources have a joint square bound, which also controls each level. -/
structure DeviationBall (R : F.FieldChain) (D : Finset F.Cell) (W : ComplexChainChart F) (η : ℝ) : Prop where
  base_le : ∀ b ∈ innerBonds D 0, ‖baseSource W b.1 b.2‖ ≤ 1 / 8000
  upper_le : ∀ x ∈ lowerBonds D, ‖upperSource W x‖ ≤ 1 / 8000
  lpNorm_deviation_le : ∀ m, m < F.top → finsetLpNorm 4 (innerBonds D m) (fun b => ‖levelDeviation R W m b.1 b.2‖) ≤ η
  lpNorm_source_le : finsetLpNorm 2 (lowerBonds D) (fun x => ‖levelSource W x.1 x.2.1 x.2.2 - 1‖) ≤ η / 4
section
variable {R : F.FieldChain} {D : Finset F.Cell} {W : ComplexChainChart F} {η : ℝ} (h : DeviationBall R D W η)
include h
theorem DeviationBall.norm_deviation_le (m) (hm : m < F.top) (b) (hb : b ∈ innerBonds D m) :
    ‖levelDeviation R W m b.1 b.2‖ ≤ η :=
  le_of_finsetLpNorm_le (by decide) (h.lpNorm_deviation_le m hm) hb
theorem DeviationBall.lpNorm_source_sub_one_le (m) (hm : m + 1 < F.top) :
    finsetLpNorm 4 (innerBonds D (m + 1)) (fun c => ‖levelSource W m c.1 c.2 - 1‖) ≤ η := by
  have hs := (finsetLpNorm_level_le_lowerBonds (D := D) hm _).trans h.lpNorm_source_le
  exact (finsetLpNorm_four_le_two _ _).trans (hs.trans (by linarith [(finsetLpNorm_nonneg _ _ _).trans hs]))
theorem DeviationBall.norm_source_sub_one_le (m) (hm : m + 1 < F.top) (c) (hc : c ∈ innerBonds D (m + 1)) :
    ‖levelSource W m c.1 c.2 - 1‖ ≤ η :=
  le_of_finsetLpNorm_le (by decide) (h.lpNorm_source_sub_one_le m hm) hc
end
theorem DeviationBall.bondHullNorm_le {R : F.FieldChain} {D : Finset F.Cell} {W : ComplexChainChart F} {η : ℝ}
    (h : DeviationBall R D W η) (hodd : Odd F.blockSide) (hη : 0 ≤ η) {m : ℕ} (hm : m < F.top)
    {c : F.Site (m + 1) × Fin 4} (hc : c ∈ innerBonds D (m + 1)) : bondHullNorm c (levelDeviation R W m) ≤
    hullBondCount F.blockSide * η := bondHullSum_le hodd hη (holdsOnHull_of_innerBonds hm hodd hc
    (Q := fun x i => ‖levelDeviation R W m x i‖ ≤ η) (fun b hb => h.norm_deviation_le m hm b hb))
theorem DeviationBall.bondHullNorm_sub_le {R : F.FieldChain} {D : Finset F.Cell} {η : ℝ} {W W' : ComplexChainChart F}
    (hW : DeviationBall R D W η) (hW' : DeviationBall R D W' η) (hodd : Odd F.blockSide) (hη0 : 0 ≤ η) {m : ℕ}
    (hm : m < F.top) {c : F.Site (m + 1) × Fin 4} (hc : c ∈ innerBonds D (m + 1)) :
    bondHullNorm c (levelDeviation R W' m - levelDeviation R W m) ≤ 2 * (hullBondCount F.blockSide * η) := by
  refine (bondHullNorm_sub_le_add c _ _).trans ?_
  linarith [hW.bondHullNorm_le hodd hη0 hm hc, hW'.bondHullNorm_le hodd hη0 hm hc]
section
variable {ι : Type} {P : ℕ} {D : Finset ι} {f g : ι → ℝ} {u v : ℝ}
theorem lp_add_bound (hP : 1 ≤ P) (hf : finsetLpNorm P D f ≤ u) (hg : finsetLpNorm P D g ≤ v) :
    finsetLpNorm P D (fun x => f x + g x) ≤ u + v := (finsetLpNorm_add_le hP D f g).trans (add_le_add hf hg)

theorem lp_scale_bound (hP : 1 ≤ P) {c : ℝ} (hc : 0 ≤ c) (hf : finsetLpNorm P D f ≤ u) : finsetLpNorm P D
    (fun x => c * f x) ≤ c * u := (finsetLpNorm_const_mul_le hP D f hc).trans (mul_le_mul_of_nonneg_left hf hc)

end
def firstDiffFactor (L : ℕ) (C₀ s B : ℝ) : ℝ :=
  B + 24 * (200000 * (L : ℝ) ^ 2) * (2 * (hullFactor L * B) + 5 * (C₀ * s))
theorem weightedScaleNorm_first_diff_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) {D : Finset F.Cell}
    (hD : D.card ≤ 81) (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {W W' : ComplexChainChart F}
    {C₀ s η S : ℝ} (hC : 0 < C₀) (hs : 0 < s) (hnear : ContoursNearUnit R D C₀ s) (hb : DeviationBall R D W η)
    (hb' : DeviationBall R D W' η) (hη0 : 0 ≤ η) (hη1 : η < 1) (hS0 : 0 ≤ S)
    (hσ : C₀ * s ≤ 1 / 64) (hsm : 3 * (2 * (hullBondCount F.blockSide * η) + C₀ * s) < hullBallRadius F.blockSide)
    (hfac : 4 * firstDiffFactor F.blockSide C₀ s η * hullFactor F.blockSide ≤ 1)
    (hS : ∀ m, m + 1 < F.top → weightedScaleNorm D p θ 2 (m + 1)
      (fun y d => 2 * ‖levelSource W' m y d - levelSource W m y d‖) ≤ S) (m : ℕ) (hm : m < F.top) :
    weightedScaleNorm D p θ 4 m (fun z d => ‖(levelDeviation R W' m - levelDeviation R W m) z d‖) ≤
      4 * (weightedScaleNorm D p θ 4 0
        (fun z d => ‖(levelDeviation R W' 0 - levelDeviation R W 0) z d‖) + S) := by
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  set K := 200000 * (F.blockSide : ℝ) ^ 2 with hK
  have hKH0 := ComplexCells.hullFactor_nonneg F.blockSide
  set a : (m : ℕ) → F.Site m → Fin 4 → ℝ := fun m z d => ‖(levelDeviation R W' m - levelDeviation R W m) z d‖
    with ha
  set b : (m : ℕ) → F.Site (m + 1) → Fin 4 → ℝ :=
    fun m y d => 2 * ‖levelSource W' m y d - levelSource W m y d‖ with hbd
  set e : (m : ℕ) → F.Site (m + 1) → Fin 4 → ℝ := fun m y d => ‖levelSource W m y d - 1‖ + 24 * K *
    (bondHullNorm (y, d) (levelDeviation R W m) + bondHullNorm (y, d) (levelDeviation R W' m) +
      contourSpread F C₀ s m) with he
  have ha0 : ∀ m z d, 0 ≤ a m z d := fun _ _ _ => norm_nonneg _
  have hrec (m) (hm : m + 1 < F.top) (c) (hc : c ∈ innerBonds D (m + 1)) :
      a (m + 1) c.1 c.2 ≤ lineBlockAverage (a m) c + (b m c.1 c.2 + e m c.1 c.2 * bondHullSum c (a m)) := by
    have hm' : m < F.top := by omega
    have hσle := contourSpread_le hodd hC.le hs.le m
    have h₁ := bondHullNorm_nonneg c (levelDeviation R W m)
    have h₂ := bondHullNorm_nonneg c (levelDeviation R W' m)
    exact norm_levelDeviation_succ_sub_le hodd hm.le R W W' (contourSpread_pos hodd hC hs m)
      (hσle.trans hσ) (hnear m hm' c hc) (add_nonneg h₁ h₂)
      (by linarith only [hsm, hσle, hb.bondHullNorm_le hodd hη0 hm' hc, hb'.bondHullNorm_le hodd hη0 hm' hc])
      (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁) ((hb.norm_source_sub_one_le m hm c hc).trans hη1.le)
  have hε0 : 0 ≤ firstDiffFactor F.blockSide C₀ s η := by unfold firstDiffFactor; positivity
  have hε (m) (hm : m + 1 < F.top) :
      finsetLpNorm 4 (innerBonds D (m + 1)) (fun c => e m c.1 c.2) ≤ firstDiffFactor F.blockSide C₀ s η := by
    have hm' : m < F.top := by omega
    have hN : ∀ {W₁ : ComplexChainChart F}, DeviationBall R D W₁ η →
        finsetLpNorm 4 (innerBonds D (m + 1)) (fun c => bondHullNorm (c.1, c.2) (levelDeviation R W₁ m)) ≤
          hullFactor F.blockSide * η := fun {W₁} hW => by
      have h1 := weightedScaleNorm_bondHullSum_le (D := D) hodd (θ := 0) (by norm_num) hm' p 4 (by norm_num)
        (g := fun x i => ‖levelDeviation R W₁ m x i‖) (fun _ _ => norm_nonneg _)
      rw [weightedScaleNorm_zero_weight, weightedScaleNorm_zero_weight] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hW.lpNorm_deviation_le m hm') hKH0)
    have hp : 1 ≤ (4 : ℕ) := by decide
    have hs' := lp_add_bound hp (lp_add_bound hp (hN hb) (hN hb')) (geometricQuarticError_bound (j := m) (C := 5)
      hodd hD (mul_nonneg hC.le hs.le) (by norm_num) (by norm_num))
    rw [← two_mul (hullFactor F.blockSide * η)] at hs'
    exact lp_add_bound hp (hb.lpNorm_source_sub_one_le m hm) (lp_scale_bound hp (c := 24 * K) (by positivity) hs')
  refine weightedScaleNorm_le_of_small_feedback hodd h2 D p hθ a b e ha0 hrec hε0 hS0
    4 (Or.inl rfl) (fun i hi => ?_) hS hfac m hm
  exact (finsetLpNorm_two_mul_le _ (fun c => e i c.1 c.2)
    (fun c => scaleWeight p θ (i + 1) c.1 * bondHullSum c (a i))).trans
      (mul_le_mul_of_nonneg_right (hε i hi) (finsetLpNorm_nonneg _ _ _))

def secondDiffFactor (L : ℕ) (C₀ s η : ℝ) : ℝ :=
  9 * η + 24 * (200000 * (L : ℝ) ^ 2) * (6 * (hullBondCount L * η) + C₀ * s)
end YangMills.Construction.ComplexDifferences

open scoped Quaternion Matrix.Norms.L2Operator
namespace YangMills.Construction.ComplexPlaquettes
open ComplexAnalyticity
def polarDet (a b : ComplexifiedQuaternions.ComplexQuat) : ℂ := (a * Matrix.adjugate b).trace
theorem norm_polarDet_le (a b : ComplexifiedQuaternions.ComplexQuat) : ‖polarDet a b‖ ≤ 2 * (‖a‖ * ‖b‖) := by
  refine (ComplexifiedQuaternions.norm_trace_le _).trans ?_
  have h := norm_mul_le a (Matrix.adjugate b); rw [ComplexifiedQuaternions.norm_adjugate] at h
  linarith
/-- Polarize across a plaquette parallelogram. The defect is paired directly
with the alternating combination of the four corner values. -/
theorem norm_half_det_second_diff_le (w x y z : ComplexifiedQuaternions.ComplexQuat) :
    ‖z.det / 2 - x.det / 2 - y.det / 2 + w.det / 2‖ ≤ ‖x - w‖ * ‖y - w‖ + ‖z - x - y + w‖ * (‖z + x + y - w‖ / 2) := by
  have e : z.det / 2 - x.det / 2 - y.det / 2 + w.det / 2 =
      polarDet (x - w) (y - w) / 2 + polarDet (z - x - y + w) (z + x + y - w) / 4 := by
    simp [polarDet, Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  rw [e]; refine norm_add_le_of_le ?_ ?_
  · rw [norm_div, Complex.norm_ofNat]; linarith [norm_polarDet_le (x - w) (y - w)]
  · rw [norm_div, Complex.norm_ofNat]; linarith only [norm_polarDet_le (z - x - y + w) (z + x + y - w)]
theorem norm_half_det_sub_le (w z : ComplexifiedQuaternions.ComplexQuat) :
    ‖z.det / 2 - w.det / 2‖ ≤ ‖z - w‖ * ((‖z‖ + ‖w‖) / 2) := by
  have h := norm_half_det_second_diff_le w w w z
  simp only [sub_add_cancel, sub_self, norm_zero, zero_mul, zero_add, add_sub_cancel_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (norm_add_le z w) zero_le_two) (norm_nonneg _))
theorem one_sub_half_trace_eq_half_det {G : ComplexifiedQuaternions.ComplexQuat} (h : G.det = 1) :
    1 - G.trace / 2 = (G - 1).det / 2 := by
  have h1 := ComplexifiedQuaternions.det_one_add (G - 1)
  rw [add_sub_cancel, h, show (G - 1).trace = G.trace - 2 by simp [Matrix.trace_sub, Matrix.trace_one]] at h1
  linear_combination (1 / 2 : ℂ) * h1
def expField (R : F.GaugeField 0) (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) : F.ComplexField 0 :=
  fun x i => BlockAverages.unitExp (ξ x i) * BlockAverages.ofUnit (R x i)
theorem complexPlaquetteHolonomy_eq {j : ℕ} (X : F.ComplexField j) (p : F.Site j × Fin 4 × Fin 4) :
    BlockAverages.complexPlaquetteHolonomy X p = X p.1 p.2.1 * X (p.1 + BlockAverages.unitStep j p.2.1) p.2.2 *
      Matrix.adjugate (X (p.1 + BlockAverages.unitStep j p.2.2) p.2.1) * Matrix.adjugate (X p.1 p.2.2) := by
  simp [BlockAverages.complexPlaquetteHolonomy, BlockAverages.complexPathHolonomy, BlockAverages.complexLinkValue,
    BlockAverages.stepDisplacement, mul_assoc, sub_eq_add_neg, add_assoc]
variable (R : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4)
-- Plaquette
def plaquetteSourceNorm (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) : ℝ := ‖ξ p.1 p.2.1‖ + ‖ξ
    (p.1 + BlockAverages.unitStep 0 p.2.1) p.2.2‖ + ‖ξ (p.1 + BlockAverages.unitStep 0 p.2.2) p.2.1‖ + ‖ξ p.1 p.2.2‖
def basePlaquetteHolonomy : BlockAverages.UnitQuaternion := R p.1 p.2.1 * R (p.1 +
    BlockAverages.unitStep 0 p.2.1) p.2.2 * (R (p.1 + BlockAverages.unitStep 0 p.2.2) p.2.1)⁻¹ * (R p.1 p.2.2)⁻¹
def covariantCurl (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) : ComplexifiedQuaternions.ComplexQuat :=
  ComplexifiedQuaternions.purePart (ξ p.1 p.2.1) + BlockAverages.conjByUnit (R p.1 p.2.1)
        (ComplexifiedQuaternions.purePart (ξ (p.1 + BlockAverages.unitStep 0 p.2.1) p.2.2)) -
    BlockAverages.conjByUnit (R p.1 p.2.1 * R (p.1 + BlockAverages.unitStep 0 p.2.1) p.2.2 *
        (R (p.1 + BlockAverages.unitStep 0 p.2.2) p.2.1)⁻¹)
      (ComplexifiedQuaternions.purePart (ξ (p.1 + BlockAverages.unitStep 0 p.2.2) p.2.1)) -
    BlockAverages.conjByUnit (basePlaquetteHolonomy R p) (ComplexifiedQuaternions.purePart (ξ p.1 p.2.2))
/-- Transport the linear term by the initial holonomy. The remainder is then
quadratic even when the initial field has nonzero curvature. -/
def plaquetteRemainder (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    ComplexifiedQuaternions.ComplexQuat :=
  BlockAverages.complexPlaquetteHolonomy (expField R ξ) p - BlockAverages.ofUnit (basePlaquetteHolonomy R p) -
      covariantCurl R p ξ * BlockAverages.ofUnit (basePlaquetteHolonomy R p)
section
open BlockAverages ComplexifiedQuaternions ComplexContours
private theorem expApprox (x : ComplexQuat) : LinearApprox (unitExp x) (purePart x) ‖x‖ :=
  ⟨norm_purePart_le _, fun h => (ComplexDifferences.norm_unitExp_sub_one_sub_purePart_le (y := x) (by linarith)).trans
    (by linarith [sq_nonneg ‖x‖])⟩
private theorem reverseApprox (g : UnitQuaternion) (x : ComplexQuat) :
    LinearApprox (conjByUnit g (Matrix.adjugate (unitExp x))) (-conjByUnit g (purePart x)) ‖x‖ := by
  simpa only [adjugate_purePart, conjByUnit, mul_neg, neg_mul] using (expApprox x).adjugate.conj g
theorem norm_plaquetteRemainder_le {ξ : F.Site 0 → Fin 4 → ComplexQuat}
    (hN : plaquetteSourceNorm p ξ ≤ 1 / 256) : ‖plaquetteRemainder R p ξ‖ ≤ 2 * plaquetteSourceNorm p ξ ^ 2 := by
  have a := (expApprox (ξ p.1 p.2.1)).mul ((expApprox (ξ (p.1 + unitStep 0 p.2.1) p.2.2)).conj (R p.1 p.2.1))
  have b := reverseApprox (R p.1 p.2.1 * R (p.1 + unitStep 0 p.2.1) p.2.2 *
    (R (p.1 + unitStep 0 p.2.2) p.2.1)⁻¹) (ξ (p.1 + unitStep 0 p.2.2) p.2.1)
  have c := reverseApprox (basePlaquetteHolonomy R p) (ξ p.1 p.2.2)
  refine le_trans (le_of_eq ?_) (((a.mul b).mul c).bound (hN.trans (by norm_num))); symm
  rw [← norm_mul_ofUnit (basePlaquetteHolonomy R p), sub_mul, sub_mul, one_mul,
    plaquetteRemainder, complexPlaquetteHolonomy_eq]
  simp only [covariantCurl, sub_eq_add_neg, expField, Matrix.adjugate_mul_distrib, ← ofUnit_inv,
    conjByUnit, basePlaquetteHolonomy, mul_inv_rev, inv_inv, ofUnit_mul, mul_assoc,
    ofUnit_inv_mul_cancel_left, ofUnit_mul_inv_cancel_left, ofUnit_mul_inv, mul_one]
end
-- Plaquette Differences
theorem plaquetteSourceNorm_add_le (a b : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    plaquetteSourceNorm p (a + b) ≤ plaquetteSourceNorm p a + plaquetteSourceNorm p b := by
  simp only [plaquetteSourceNorm, Pi.add_apply]
  refine (add_le_add (add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    (norm_add_le _ _)) (norm_add_le _ _)).trans_eq ?_
  abel
theorem plaquetteSourceNorm_smul (z : ℂ) (a : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    plaquetteSourceNorm p (z • a) = ‖z‖ * plaquetteSourceNorm p a := by
  simp only [plaquetteSourceNorm, Pi.smul_apply, norm_smul]; ring
theorem plaquetteSourceNorm_nonneg (a : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    0 ≤ plaquetteSourceNorm p a := by unfold plaquetteSourceNorm; positivity
theorem covariantCurl_add (a b : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    covariantCurl R p (a + b) = covariantCurl R p a + covariantCurl R p b := by
  simp only [covariantCurl, Pi.add_apply, ComplexifiedQuaternions.purePart_add, ComplexContours.conjByUnit_add]
  abel
theorem plaquetteRemainder_quadraticBound :
    ComplexRemainders.QuadraticBoundOnBall (plaquetteSourceNorm p) (plaquetteRemainder R p) 2 0 (1 / 256) where
  triangle := plaquetteSourceNorm_add_le p
  homogeneous := plaquetteSourceNorm_smul p
  holomorphic := by
    intro y e z hz
    have hk (b : F.Site 0) (i : Fin 4) : AnalyticAt ℂ (fun w => expField R (y + w • e) b i) z := by
      simp only [expField]; exact (analyticAt_unitExp (analyticAt_fieldLine y e z b i)).mul analyticAt_const
    have hc : AnalyticAt ℂ (fun w => covariantCurl R p (y + w • e)) z := by
      simp only [covariantCurl]
      have hP (b i) := analyticAt_purePart (analyticAt_fieldLine y e z b i)
      exact (((hP _ _).add (analyticAt_conjByUnit _ (hP _ _))).sub
        (analyticAt_conjByUnit _ (hP _ _))).sub (analyticAt_conjByUnit _ (hP _ _))
    simp only [plaquetteRemainder, complexPlaquetteHolonomy_eq]
    have hM := (((hk p.1 p.2.1).mul (hk (p.1 + BlockAverages.unitStep 0 p.2.1) p.2.2)).mul
      (analyticAt_adjugate (hk (p.1 + BlockAverages.unitStep 0 p.2.2) p.2.1))).mul (analyticAt_adjugate (hk p.1 p.2.2))
    exact ((hM.sub analyticAt_const).sub (hc.mul analyticAt_const)).differentiableAt
  bound := fun _ hy => by simpa only [zero_mul, add_zero] using norm_plaquetteRemainder_le R p hy.le
def plaquetteGap (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    ComplexifiedQuaternions.ComplexQuat := BlockAverages.complexPlaquetteHolonomy (expField R ξ) p - 1
theorem plaquetteGap_eq (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    plaquetteGap R p ξ = (BlockAverages.ofUnit (basePlaquetteHolonomy R p) - 1) +
      covariantCurl R p ξ * BlockAverages.ofUnit (basePlaquetteHolonomy R p) + plaquetteRemainder R p ξ := by
  simp only [plaquetteGap, plaquetteRemainder]; abel
theorem complexPlaquetteTerm_expField_eq (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    BlockAverages.complexPlaquetteTerm (expField R ξ) p = (plaquetteGap R p ξ).det / 2 :=
  one_sub_half_trace_eq_half_det (G := BlockAverages.complexPlaquetteHolonomy (expField R ξ) p) (by
    simp only [complexPlaquetteHolonomy_eq, expField, Matrix.det_mul, ComplexContours.det_adjugate_complexQuat,
      ComplexChainStep.det_unitExp, BlockAverages.det_ofUnit, one_mul])
theorem norm_complexPlaquetteTerm_second_diff_le {ξ e₁ e₂ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat}
    {t : ℝ} (ht : 0 ≤ t)
    (hsm : 24 * (3 * t) < 1 / 256) (h0 : plaquetteSourceNorm p ξ ≤ t) (h1 : plaquetteSourceNorm p e₁ ≤ t)
    (h2 : plaquetteSourceNorm p e₂ ≤ t) : ‖BlockAverages.complexPlaquetteTerm (expField R (ξ + e₁ + e₂)) p -
          BlockAverages.complexPlaquetteTerm (expField R (ξ + e₁)) p -
        BlockAverages.complexPlaquetteTerm (expField R (ξ + e₂)) p +
          BlockAverages.complexPlaquetteTerm (expField R ξ) p‖ ≤
      (‖covariantCurl R p e₁‖ + 12 * 2 * (3 * t) * plaquetteSourceNorm p e₁) *
          (‖covariantCurl R p e₂‖ + 12 * 2 * (3 * t) * plaquetteSourceNorm p e₂) +
        64 * 2 * plaquetteSourceNorm p e₁ * plaquetteSourceNorm p e₂ *
          ((‖plaquetteGap R p ξ‖ + ‖plaquetteGap R p (ξ + e₁)‖ + ‖plaquetteGap R p (ξ + e₂)‖ +
            ‖plaquetteGap R p (ξ + e₁ + e₂)‖) / 2) := by
  -- The remainder is quadratic even at a non-flat reference. Only the
  -- direction size is needed for the radius of the Cauchy estimate.
  have hq := plaquetteRemainder_quadraticBound R p
  have hstep (e : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) (he : plaquetteSourceNorm p e ≤ t) :
      ‖plaquetteGap R p (ξ + e) - plaquetteGap R p ξ‖ ≤
        ‖covariantCurl R p e‖ + 12 * 2 * (3 * t) * plaquetteSourceNorm p e := by
    have hsum := plaquetteSourceNorm_add_le p ξ e
    have hr := hq.norm_sub_le (by norm_num) le_rfl (t := 3 * t) (by positivity) (by linarith)
      (y := ξ) (y' := ξ + e) (by linarith) (by linarith)
    rw [add_sub_cancel_left, add_zero] at hr
    have hgap : plaquetteGap R p (ξ + e) - plaquetteGap R p ξ = covariantCurl R p e * BlockAverages.ofUnit
      (basePlaquetteHolonomy R p) + (plaquetteRemainder R p (ξ + e) - plaquetteRemainder R p ξ) := by
      rw [plaquetteGap_eq, plaquetteGap_eq, covariantCurl_add, add_mul]; abel
    exact hgap.symm ▸ norm_add_le_of_le (BlockAverages.norm_mul_ofUnit _ _).le hr
  have hd := hq.norm_second_diff_le (by norm_num) le_rfl (by norm_num) (y := ξ) (e₁ := e₁) (e₂ := e₂) ht
    (by linarith) h0 h1 h2
  set Y₀ := plaquetteGap R p ξ with hY₀
  set Y₁ := plaquetteGap R p (ξ + e₁) with hY₁
  set Y₂ := plaquetteGap R p (ξ + e₂) with hY₂
  set Y₃ := plaquetteGap R p (ξ + e₁ + e₂) with hY₃
  have hDn : ‖Y₃ - Y₁ - Y₂ + Y₀‖ ≤ 64 * 2 * plaquetteSourceNorm p e₁ * plaquetteSourceNorm p e₂ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) hd
    simp only [hY₃, hY₁, hY₂, hY₀, plaquetteGap_eq, covariantCurl_add, add_mul]; abel
  have hAn := hstep e₁ h1; have hBn := hstep e₂ h2
  simp only [complexPlaquetteTerm_expField_eq]
  have hs : ‖Y₃ + Y₁ + Y₂ - Y₀‖ ≤ ‖Y₀‖ + ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ := by
    linarith only [norm_sub_le (Y₃ + Y₁ + Y₂) Y₀, norm_add_le (Y₃ + Y₁) Y₂, norm_add_le Y₃ Y₁]
  exact (norm_half_det_second_diff_le Y₀ Y₁ Y₂ Y₃).trans
    (add_le_add (mul_le_mul hAn hBn (norm_nonneg _) ((norm_nonneg _).trans hAn))
      (mul_le_mul hDn (div_le_div_of_nonneg_right hs zero_le_two) (by positivity) ((norm_nonneg _).trans hDn)))
end YangMills.Construction.ComplexPlaquettes
namespace YangMills.Construction
open BlockAverages ComplexifiedQuaternions ComplexRemainders ComplexLevels ComplexDifferences ComplexChainStep
  ComplexContours ComplexPlaquettes LatticePaths LatticeFractionalIntegration FiniteDifferences
namespace ComplexBondTerms
variable {j : ℕ}
theorem trace_adjugate_eq_trace (a : ComplexQuat) : (Matrix.adjugate a).trace = a.trace := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]; ring
theorem complexBlockFit_mul_unitPart {M E : ComplexQuat} {g : UnitQuaternion} (hM : M.det ≠ 0) (hE : E.det = 1) :
    complexBlockFit M (E * ofUnit g * unitPart M) = principalSqrt M.det * ((E * ofUnit g - 1).det / 2) := by
  have hG : (E * ofUnit g).det = 1 := by rw [Matrix.det_mul, hE, det_ofUnit, one_mul]
  have e1 : M * Matrix.adjugate (E * ofUnit g * unitPart M) = principalSqrt M.det • Matrix.adjugate (E * ofUnit g) := by
    rw [Matrix.adjugate_mul_distrib, ← mul_assoc]
    nth_rewrite 1 [← principalSqrt_det_smul_unitPart hM]
    rw [smul_mul_assoc, Matrix.mul_adjugate, det_unitPart M, one_smul, smul_mul_assoc, one_mul]
  rw [complexBlockFit, e1, Matrix.trace_smul, trace_adjugate_eq_trace, ← one_sub_half_trace_eq_half_det hG, smul_eq_mul]
  ring
theorem complexFieldChain_of_ne (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top) {k : ℕ}
    (h : k ≠ F.top) : complexFieldChain R W V k = complexChartField R W k := Function.update_of_ne h _ _
/-- The defect on a lower bond factors into a length and a determinant. -/
def lowerGap (R : F.FieldChain) (W : ComplexChainChart F) (x : Σ m : ℕ, F.Site (m + 1) × Fin 4) : ComplexQuat :=
  levelSource W x.1 x.2.1 x.2.2 * ofUnit (referenceDefect R x.1 x.2) - 1

theorem lowerBond_factor (hodd : Odd F.blockSide) {m : ℕ} (hm : m + 1 < F.top)
    (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top) {c : F.Site (m + 1) × Fin 4} {σ : ℝ}
    (hσ : σ ≤ 1 / 64) (href : ContoursCloseAt (R m) c σ)
    (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c (levelDeviation R W m) ≤ 1 / 1024) :
    let r := ((‖contourAverage (R m) c‖ : ℝ) : ℂ) + sqrtRemainder (R m) c (levelDeviation R W m)
    complexBondTerm R W V m c = ((lowerGap R W ⟨m, c⟩).det / 2) * r ∧ ‖r‖ ≤ 2 := by
  obtain ⟨hre, -, hr⟩ := (remainder_bounds hodd (by omega : m + 1 ≤ F.top) hσ hy href).1
  have hdet : (liftedBondMean (R m) c (levelDeviation R W m)).det ≠ 0 := fun h => by simp [h] at hre
  rw [principalSqrt_liftedBondMean_eq] at hr; refine ⟨?_, hr⟩
  have h1 := complexFieldChain_of_ne R W V (k := m) (by omega)
  have h2 := complexFieldChain_of_ne R W V (k := m + 1) (by omega)
  rw [← complexGaugedContourAverage_eq_liftedBondMean] at hdet
  simp only [complexBondTerm, h1, h2, complexBalancingGauges]
  refine (complexBlockFit_mul_unitPart (g := referenceDefect R m c)
    (E := levelSource W m c.1 c.2) hdet (det_unitExp _)).trans ?_
  rw [complexGaugedContourAverage_eq_liftedBondMean, principalSqrt_liftedBondMean_eq]; exact mul_comm _ _

theorem norm_complexBondTerm_second_diff_le (hodd : Odd F.blockSide) {m : ℕ} (hm : m + 1 < F.top)
    (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F)
    (V : F.GaugeField F.top) {c : F.Site (m + 1) × Fin 4} {σ t dm : ℝ} (hv : FourBondBounds R W₀ W₁ W₂ W₃ c σ t)
    (hdm : bondHullNorm c (levelDeviation R W₃ m - levelDeviation R W₁ m - levelDeviation R W₂ m +
        levelDeviation R W₀ m) +
      64 * (200000 * (F.blockSide : ℝ) ^ 2) * bondHullNorm c (levelDeviation R W₁ m - levelDeviation R W₀ m) *
        bondHullNorm c (levelDeviation R W₂ m - levelDeviation R W₀ m) ≤ dm) :
    let E W := levelSource W m c.1 c.2
    let Y W := lowerGap R W ⟨m, c⟩; let y := ‖Y W₀‖ + ‖Y W₁‖ + ‖Y W₂‖
    let n W := bondHullNorm c (levelDeviation R W m - levelDeviation R W₀ m)
    ‖complexBondTerm R W₃ V m c - complexBondTerm R W₁ V m c - complexBondTerm R W₂ V m c +
        complexBondTerm R W₀ V m c‖ ≤
      2 * ‖E W₃ - E W₁ - E W₂ + E W₀‖ + (dm / 2) * y ^ 2 + (n W₁ * ‖E W₂ - E W₀‖ + n W₂ * ‖E W₁ - E W₀‖) * (y / 2) := by
  intro E Y y n; let g W := (Y W).det / 2; let μ := referenceDefect R m c
  have hj : m + 1 ≤ F.top := by omega
  have f (W) (h : bondHullNorm c (levelDeviation R W m) ≤ t) := lowerBond_factor hodd hm R W V hv.spread hv.near
      (eight_mul_le_of_lt_hullBallRadius hodd (by linarith only [h, hv.small, hv.radius, hv.pos]))
  obtain ⟨h₃, hr₃⟩ := f W₃ hv.norm₃; rw [h₃, (f W₁ hv.norm₁).1, (f W₂ hv.norm₂).1, (f W₀ hv.norm₀).1]
  let b : ℂ := ‖contourAverage (R m) c‖; let ρ W := sqrtRemainder (R m) c (levelDeviation R W m)
  refine (FiniteProductEstimates.norm_fourPointDiff_mul_le (g W₀) (g W₁) (g W₂) (g W₃)
    (b + ρ W₀) (b + ρ W₁) (b + ρ W₂) (b + ρ W₃)).trans ?_
  have hG : ‖g W₃ - g W₁ - g W₂ + g W₀‖ ≤ ‖E W₃ - E W₁ - E W₂ + E W₀‖ := by
    have he (W) : g W = 1 - (E W * ofUnit μ).trace / 2 :=
      (one_sub_half_trace_eq_half_det (G := E W * ofUnit μ)
        (by rw [Matrix.det_mul, show (E W).det = 1 from det_unitExp _, det_ofUnit, one_mul])).symm
    let D := (E W₃ - E W₁ - E W₂ + E W₀) * ofUnit μ
    have et : g W₃ - g W₁ - g W₂ + g W₀ = -D.trace / 2 := by
      simp only [he, D, add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub]; ring
    rw [et, norm_div, norm_neg, Complex.norm_ofNat, ← norm_mul_ofUnit μ]
    change ‖D.trace‖ / 2 ≤ ‖D‖; linarith only [norm_trace_le D]
  have hg (W) : ‖g W‖ ≤ ‖Y W‖ ^ 2 / 2 := by
    unfold g
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right (norm_det_le _) zero_le_two
  have hsum : ‖g W₁ + g W₂ - g W₀‖ ≤ y ^ 2 / 2 := by
    refine (norm_sub_le_of_le (norm_add_le_of_le (hg W₁) (hg W₂)) (hg W₀)).trans ?_
    unfold y; nlinarith [norm_nonneg (Y W₀), norm_nonneg (Y W₁), norm_nonneg (Y W₂)]
  have step (W) (h : ‖Y W‖ + ‖Y W₀‖ ≤ y) : ‖g W - g W₀‖ ≤ ‖E W - E W₀‖ * (y / 2) := by
    refine (norm_half_det_sub_le (Y W₀) (Y W)).trans ?_
    have e : Y W - Y W₀ = (E W - E W₀) * ofUnit μ := by
      change E W * ofUnit μ - 1 - (E W₀ * ofUnit μ - 1) = _; rw [sub_sub_sub_cancel_right, sub_mul]
    rw [e, norm_mul_ofUnit]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h zero_le_two) (norm_nonneg _)
  have hρ (W) (h : bondHullNorm c (levelDeviation R W m) ≤ t) : ‖ρ W - ρ W₀‖ ≤ n W := by
    have hb := (polar_first_difference hodd hj hv.pos hv.spread hv.near (t := 3 * t)
      (by positivity [hv.radius]) (by linarith [hv.small, hv.radius, hv.pos])
      (y := levelDeviation R W₀ m) (y' := levelDeviation R W m)
      (by linarith [hv.norm₀, hv.radius]) (by linarith [hv.radius])).1
    exact hb.trans (mul_le_of_le_one_left (bondHullSum_nonneg c fun _ _ => norm_nonneg _) hv.lip)
  rw [show ∀ a d e f : ℂ, b + a - (b + d) - (b + e) + (b + f) = a - d - e + f by intros; ring,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  have hp := step W₁ (by unfold y; linarith [norm_nonneg (Y W₂)])
  have hq := step W₂ (by unfold y; linarith [norm_nonneg (Y W₁)])
  change ‖b + ρ W₃‖ ≤ 2 at hr₃
  linarith only [mul_le_mul hG hr₃ (norm_nonneg _) (norm_nonneg _),
    mul_le_mul hsum ((hv.mixed hodd hj).2.2.1.trans hdm) (norm_nonneg _) (by positivity),
    mul_le_mul hp (hρ W₂ hv.norm₂) (norm_nonneg _) ((norm_nonneg _).trans hp),
    mul_le_mul hq (hρ W₁ hv.norm₁) (norm_nonneg _) ((norm_nonneg _).trans hq)]
-- Top Level
def topBlockFit (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (X' : ComplexQuat)
    (y : F.Site j → Fin 4 → ComplexQuat) : ℂ := complexBlockFit (liftedBondMean R c y) X'
private theorem factor_mul_unit (M L A : ComplexQuat) (g : UnitQuaternion) (r : ℂ)
    (h : M * ofUnit g⁻¹ = r • L) : M * A = r • (L * (ofUnit g * A)) := by
  rw [← smul_mul_assoc, ← h, mul_assoc M (ofUnit g⁻¹), ofUnit_inv_mul_cancel_left]
variable (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {R : F.GaugeField j}
    {c : F.Site (j + 1) × Fin 4} {σ : ℝ} (hσ : σ ≤ 1 / 64) (href : ContoursCloseAt R c σ)
include hodd hj R c σ hσ href
-- Both arguments use the polar identities without expanding the contour average.
attribute [local irreducible] liftedBondMean
variable {y : F.Site j → Fin 4 → ComplexQuat} (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c y ≤ 1 / 1024)
include hy
theorem unit_sqrt_bounds (hK : 200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c y + σ) ≤ 1) :
    0 < (liftedBondMean R c y).det.re ∧ ‖linearizedUnit R c y - 1‖ ≤ 2 * bondHullNorm c y ∧
    ‖sqrtRemainder R c y‖ ≤ bondHullNorm c y := by
  obtain ⟨⟨hre, -, -⟩, hq, hρ, -⟩ := remainder_bounds (y := y) (c := c) hodd hj hσ hy href
  have hrem := mul_le_of_le_one_left (show 0 ≤ bondHullNorm c y from bondHullSum_nonneg c fun _ _ => norm_nonneg _) hK
  rw [mul_assoc, add_mul, ← sq] at hrem; refine ⟨hre, ?_, hρ.trans hrem⟩
  rw [linearizedUnit, add_assoc, add_sub_cancel_left, two_mul]
  refine norm_add_le_of_le ((norm_purePart_le _).trans ((norm_transportedAverage_le R y c).trans ?_)) (hq.trans hrem)
  exact lineBlockAverage_le_bondHullSum hodd (fun _ _ => norm_nonneg _) c
theorem topBlockFit_eq (X' : ComplexQuat) :
    topBlockFit R c X' y = (((‖contourAverage R c‖ : ℝ) : ℂ) + sqrtRemainder R c y) *
      (1 - (linearizedUnit R c y * (ofUnit (polarUnit (contourAverage R c)) * Matrix.adjugate X')).trace / 2) := by
  have hre := (remainder_bounds (y := y) (c := c) hodd hj hσ hy href).1.1
  have prod := factor_mul_unit _ _ (Matrix.adjugate X') _ _ (liftedBondMean_mul_polarUnit_inv_eq R c y hre)
  rw [topBlockFit, complexBlockFit, principalSqrt_liftedBondMean_eq, prod, Matrix.trace_smul, smul_eq_mul]; ring
end ComplexBondTerms
end YangMills.Construction
end
