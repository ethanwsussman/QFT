import YangMills.Polymers.Contours.LabelDataOfAStep
/-! Finite-volume second moments and the choice of a logarithmically growing test torus for the one-step comparison. -/  noncomputable section  open Filter  namespace YangMills.Construction.RunningCouplingSlope  open TorusFields (TorusSite TorusBond supDist)  open SlopeCoefficient (secondAxis)
def stepTorusSide (n₀ : ℕ) (C₁ x : ℝ) : ℕ := n₀ + ⌊C₁ * Real.log x⌋₊
variable {n : ℕ}
def momentCutoff (n : ℕ) : ℕ := n / 16
def firstCoordDiff (y y' : TorusFields.TorusSite n) : ℤ := (y' 0 - y 0).valMinAbs
def kernelSecondMoment [NeZero n] (K : TorusFields.TorusBond n → TorusFields.TorusBond n → ℝ) : ℝ := -(1 / 2) * ∑ y : TorusFields.TorusSite n, if TorusFields.supDist 0 y ≤ 2 * momentCutoff n then
    ((firstCoordDiff 0 y : ℤ) : ℝ) ^ 2 * K (0, SlopeCoefficient.secondAxis) (y, SlopeCoefficient.secondAxis) else 0
private theorem eventually_mul_rpow_log_le_rpow {a c A q r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hA : 0 ≤ A) (hq : 0 ≤ q) (hr : 0 < r) : ∀ᶠ x : ℝ in atTop, A * (a + c * Real.log x) ^ q ≤ x ^ r := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop q hr).const_mul_left (A * (a+c)^q)).eventuallyLE, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 0] with x h hl hx
  have hl0 := zero_le_one.trans hl
  have h1 : a + c * Real.log x ≤ (a+c) * Real.log x := by rw [add_mul]; exact add_le_add (le_mul_of_one_le_right ha hl) le_rfl
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx r),Real.norm_eq_abs,mul_assoc,← Real.mul_rpow (add_nonneg ha hc) hl0] at h
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg ha (mul_nonneg hc hl0)) h1 hq) hA).trans ((le_abs_self _).trans h)
private theorem stepTorusSide_le {n₀ : ℕ} {C₁ x : ℝ} (hC : 0 ≤ C₁) (hx : 1 ≤ x) : (stepTorusSide n₀ C₁ x : ℝ) ≤ n₀ + C₁ * Real.log x := by have h0 : 0 ≤ C₁ * Real.log x := mul_nonneg hC (Real.log_nonneg hx); have h1 := Nat.floor_le h0; unfold stepTorusSide; push_cast; linarith
theorem exp_neg_mul_stepTorusSide_le {n₀ : ℕ} {c C₁ x a : ℝ} (hc : 0 < c) (hcC : a ≤ c * C₁) (hx : 1 ≤ x) : Real.exp (-(c * (stepTorusSide n₀ C₁ x : ℝ))) ≤ Real.exp c * x ^ (-a) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx), ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (show C₁ * Real.log x - 1 ≤ (stepTorusSide n₀ C₁ x : ℝ) by
    unfold stepTorusSide; push_cast
    linarith only [Nat.lt_floor_add_one (C₁ * Real.log x), Nat.cast_nonneg (α := ℝ) n₀]) hc.le, mul_le_mul_of_nonneg_right hcC (Real.log_nonneg hx)]
theorem eventually_stepTorusSide_bounds {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {C₁ C₂ p lam : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hp : 0 ≤ p) (hlam : 0 < lam) : ∀ᶠ x : ℝ in atTop, stepTorusSide n₀ C₁ x ≤ TorusLumps.clusterRange x / 2 ^ 11 ∧ C₂ * (stepTorusSide n₀ C₁ x : ℝ) ^ p * x ^ (-(1 / 2) : ℝ) ≤ min lam 1 ∧
      (stepTorusSide n₀ C₁ x : ℝ) ^ 6 * (C₂ * (stepTorusSide n₀ C₁ x : ℝ) ^ p * x ^ (-(1 / 2) : ℝ)) ≤ x ^ (-(1 / 4) : ℝ) := by
  have hn₀' : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _; have e1 := eventually_mul_rpow_log_le_rpow (a := n₀) (c := C₁) (A := 2 ^ 11) (q := 1) (r := (1 : ℝ) / 100) hn₀' hC₁ (by norm_num) zero_le_one (by norm_num); have e2 := eventually_mul_rpow_log_le_rpow (a := n₀) (c := C₁) (A := C₂) (q := p + 6) (r := (1 : ℝ) / 4) hn₀' hC₁ hC₂ (by linarith) (by norm_num)
  have e3 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 / 4) : ℝ) ≤ min lam 1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_le_const (lt_min hlam one_pos)
  filter_upwards [e1, e2, e3, eventually_ge_atTop 1] with x h1 h2 h3 hx; obtain ⟨n, hn⟩ : ∃ n, n = stepTorusSide n₀ C₁ x := ⟨_, rfl⟩; rw [← hn]; obtain ⟨hx0, hN⟩ := (show 0 < x by linarith), (show (n : ℝ) ≤ n₀ + C₁ * Real.log x by rw [hn]; exact stepTorusSide_le hC₁ hx); have hn1 : 1 ≤ n := (by rw [hn]; unfold stepTorusSide; omega); have hN1 : (1 : ℝ) ≤ n := (by exact_mod_cast hn1); have hN0 : (0 : ℝ) < n := (by linarith); obtain ⟨hNp, hxh⟩ := (Real.rpow_nonneg hN0.le p : 0 ≤ (n : ℝ) ^ p), (Real.rpow_nonneg hx0.le _ : 0 ≤ x ^ (-(1 / 2) : ℝ)); have hthird : (n : ℝ) ^ 6 * (C₂ * (n : ℝ) ^ p * x ^ (-(1 / 2) : ℝ)) ≤ x ^ (-(1 / 4) : ℝ) := by
    have h6 : (n : ℝ) ^ (p + 6) = (n : ℝ) ^ p * (n : ℝ) ^ 6 := (by rw [Real.rpow_add hN0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]); have h7 : (n : ℝ) ^ (p + 6) ≤ ((n₀ : ℝ) + C₁ * Real.log x) ^ (p + 6) := Real.rpow_le_rpow hN0.le hN (by linarith); have h8 : C₂ * (n : ℝ) ^ (p + 6) ≤ x ^ ((1 : ℝ) / 4) := (mul_le_mul_of_nonneg_left h7 hC₂).trans h2; have h9 : x ^ ((1 : ℝ) / 4) * x ^ (-(1 / 2) : ℝ) = x ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    exact le_of_le_of_eq (b := x ^ ((1 : ℝ) / 4) * x ^ (-(1 / 2) : ℝ)) (le_of_eq_of_le (b := C₂ * (n : ℝ) ^ (p + 6) * x ^ (-(1 / 2) : ℝ)) (by rw [h6]; ring) (mul_le_mul_of_nonneg_right h8 hxh)) h9
  refine ⟨?_, ?_, hthird⟩; · { rw [Nat.le_div_iff_mul_le (by positivity)]; rw [Real.rpow_one] at h1; have h4 : x ^ ((1 : ℝ) / 100) ≤ (TorusLumps.clusterRange x : ℝ) := Nat.le_ceil _; exact_mod_cast (show (n : ℝ) * 2 ^ 11 ≤ (TorusLumps.clusterRange x : ℝ) by nlinarith) }; · { obtain ⟨hq, h6⟩ := (mul_nonneg (mul_nonneg hC₂ hNp) hxh : 0 ≤ C₂ * (n : ℝ) ^ p * x ^ (-(1 / 2) : ℝ)), (one_le_pow₀ hN1 : (1 : ℝ) ≤ (n : ℝ) ^ 6); exact ((show C₂ * (n : ℝ) ^ p * x ^ (-(1 / 2) : ℝ) ≤ (n : ℝ) ^ 6 * (C₂ * (n : ℝ) ^ p * x ^ (-(1 / 2) : ℝ)) from le_mul_of_one_le_left hq h6).trans hthird).trans h3 }
theorem kernelSecondMoment_sub {n : ℕ} [NeZero n] (K K₁ K₂ : TorusBond n → TorusBond n → ℝ) : kernelSecondMoment K - kernelSecondMoment K₁ - kernelSecondMoment K₂ = kernelSecondMoment fun c c' => K c c' - K₁ c c' - K₂ c c' := by unfold kernelSecondMoment; rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun y _ => ?_; split_ifs; · { ring }; · { ring }
private theorem firstCoordDiff_sq_le {n : ℕ} [NeZero n] (y : TorusSite n) : ((firstCoordDiff 0 y : ℤ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by have h1 : (firstCoordDiff 0 y).natAbs ≤ n := (by unfold firstCoordDiff; exact (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)); have h3 : ((firstCoordDiff 0 y : ℤ) : ℝ) ^ 2 = ((firstCoordDiff 0 y).natAbs : ℝ) ^ 2 := (by rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]); rw [h3]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (show ((firstCoordDiff 0 y).natAbs : ℝ) ≤ n by exact_mod_cast h1) 2
theorem abs_kernelSecondMoment_le {n : ℕ} [NeZero n] (K : TorusBond n → TorusBond n → ℝ) {E : ℝ} (hE : 0 ≤ E) (h : ∀ c c', |K c c'| ≤ E) : |kernelSecondMoment K| ≤ (n : ℝ) ^ 6 * E := by
  unfold kernelSecondMoment; rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (show |-(1 / 2 : ℝ)| ≤ 1 by norm_num)).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((n : ℝ)^2 * E) ?_).trans_eq ?_
  · intro y _; split_ifs
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul (firstCoordDiff_sq_le y) (h _ _) (abs_nonneg _) (sq_nonneg _)
    · rw [abs_zero]; positivity
  · rw [Finset.card_univ, nsmul_eq_mul, show Fintype.card (TorusSite n) = n ^ 4 by simp [TorusSite, ZMod.card]]; push_cast; ring
