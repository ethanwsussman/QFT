import Mathlib


namespace YangMills.Construction.ExponentialPowerBounds

theorem abs_exp_sub_one_le_of_abs_le {s b : ℝ} (h : |s| ≤ b) : |Real.exp s - 1| ≤ Real.exp b - 1 := by
  have hpos := Real.exp_le_exp.mpr ((le_abs_self s).trans h)
  have hneg := Real.exp_le_exp.mpr ((neg_le_abs s).trans h)
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp s, Real.add_one_le_exp (-s)], by linarith⟩

theorem eventually_mul_log_le_half (c : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, c * Real.log x ≤ x / 2 := by
  filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left c).bound
      (by norm_num : (0 : ℝ) < 1 / 2), Filter.eventually_ge_atTop (0 : ℝ)] with x h hx
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hx] at h; exact (le_abs_self _).trans (by linarith)

theorem exists_mul_log_le_half (c : ℝ) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → c * Real.log x ≤ x / 2 := by
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (eventually_mul_log_le_half c)
  exact ⟨max 1 X, le_max_left _ _, fun x hx => hX x ((le_max_right _ _).trans hx)⟩

theorem exp_sub_one_le_mul_exp (s : ℝ) : Real.exp s - 1 ≤ s * Real.exp s := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith



theorem abs_log_sub_log_le {m A B : ℝ} (hm : 0 < m) (hA : m ≤ A) (hB : m ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / m := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.log) (C := m⁻¹) (s := Set.Ici m)
    (fun x hx => Real.differentiableAt_log (hm.trans_le hx).ne') (fun x hx => by
      rw [Real.deriv_log, Real.norm_of_nonneg (inv_nonneg.2 (hm.trans_le hx).le)]
      exact (inv_le_inv₀ (hm.trans_le hx) hm).2 hx) (convex_Ici m) hB hA
  simpa only [Real.norm_eq_abs, div_eq_mul_inv, mul_comm] using h

theorem pow_le_exp (n : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ n ≤ ((n.factorial : ℝ) / c ^ n) * Real.exp (c * x) := by
  have h := Real.pow_div_factorial_le_exp (c * x) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc n)]; nlinarith

theorem one_add_le_mul_exp_div {r a t : ℝ} (hr : 0 < r) (ha : 0 < a) (ht : 0 ≤ t) :
    1 + t ≤ (1 + a / r) * Real.exp (r / a * t) := by
  rw [add_mul, one_mul]; refine add_le_add (Real.one_le_exp (by positivity)) ?_
  simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_div_eq_mul_div, one_mul] using
    pow_le_exp 1 (div_pos hr ha) ht

theorem max_one_pow_le_exp (n : ℕ) {ε q x : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) (hqx : q ≤ x) :
    max 1 (q ^ n) ≤ max 1 ((n.factorial : ℝ) / ε ^ n) * Real.exp (ε * x) := by
  have hx : 0 ≤ x := hq.trans hqx
  apply max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (mul_nonneg hε.le hx)))
  exact (pow_le_pow_left₀ hq hqx n).trans ((pow_le_exp n hε hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

theorem pow_mul_exp_le (n : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (t : ℝ) :
    x ^ n * Real.exp t ≤ ((n.factorial : ℝ) / c ^ n) * Real.exp (c * x + t) := by
  rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (pow_le_exp n hc hx) (Real.exp_pos t).le

theorem pow_mul_exp_neg_le (n : ℕ) {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ n * Real.exp (-(c * x)) ≤ (n.factorial : ℝ) / c ^ n := by
  simpa only [add_neg_cancel, Real.exp_zero, mul_one] using pow_mul_exp_le n hc hx (-(c*x))




section NormedAlgebra

theorem norm_pow_succ_sub_pow_succ_le {A : Type*} [NormedRing A] {Z Z' : A} {r : ℝ} (hZ : ‖Z‖ ≤ r)
    (hZ' : ‖Z'‖ ≤ r) (n : ℕ) : ‖Z ^ (n + 1) - Z' ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖Z - Z'‖ := by
  have hr : 0 ≤ r := (norm_nonneg Z).trans hZ
  induction n with
  | zero => simp
  | succ n ih =>
    have key : Z ^ (n + 1 + 1) - Z' ^ (n + 1 + 1)
        = Z ^ (n + 1) * (Z - Z') + (Z ^ (n + 1) - Z' ^ (n + 1)) * Z' := by
      rw [pow_succ Z (n + 1), pow_succ Z' (n + 1)]
      noncomm_ring
    have h1 : ‖Z ^ (n + 1) * (Z - Z')‖ ≤ r ^ (n + 1) * ‖Z - Z'‖ :=
      (norm_mul_le _ _).trans (by
        gcongr
        exact (norm_pow_le' Z (Nat.succ_pos _)).trans (by gcongr))
    have h2 : ‖(Z ^ (n + 1) - Z' ^ (n + 1)) * Z'‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖Z - Z'‖ * r :=
      (norm_mul_le _ _).trans (by gcongr)
    refine key.symm ▸ (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

private theorem scalar_exp_hasSum (r : ℝ) : HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  simpa only [Real.exp_eq_exp_ℝ] using! NormedSpace.expSeries_div_hasSum_exp r

theorem norm_exp_sub_taylor_le (x : A) (k : ℕ) : ‖NormedSpace.exp x - ∑ i ∈ Finset.range (k + 1),
    ((i.factorial : 𝕂)⁻¹) • x ^ i‖ ≤ Real.exp ‖x‖ - ∑ i ∈ Finset.range (k + 1), ‖x‖ ^ i / (i.factorial : ℝ) := by
  have hx := (hasSum_nat_add_iff' (k + 1)).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) x)
  have hr := (hasSum_nat_add_iff' (k + 1)).2 (scalar_exp_hasSum ‖x‖)
  refine hx.norm_le_of_bounded hr fun n => ?_; rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le' x (by omega)) (by positivity)


include 𝕂 in
theorem norm_exp_sub_one_sub_le (x : A) : ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  simpa [Finset.sum_range_succ, sub_sub] using norm_exp_sub_taylor_le (𝕂 := 𝕂) x 1

include 𝕂 in
theorem norm_exp_sub_one_sub_le_sq {x : A} (hx : ‖x‖ ≤ 1) : ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 :=
  (norm_exp_sub_one_sub_le (𝕂 := 𝕂) x).trans ((le_abs_self _).trans
    (Real.abs_exp_sub_one_sub_id_le (by simpa only [abs_of_nonneg (norm_nonneg x)] using hx)))


theorem norm_exp_sub_exp_sub_taylor_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (k : ℕ) :
    ‖NormedSpace.exp x - NormedSpace.exp y - ∑ i ∈ Finset.range (k + 1), ((i.factorial : 𝕂)⁻¹) • (x ^ i - y ^ i)‖ ≤
      (Real.exp r - ∑ i ∈ Finset.range k, r ^ i / (i.factorial : ℝ)) * ‖x - y‖ := by
  have hs : HasSum (fun n : ℕ => ((n.factorial : 𝕂)⁻¹) • (x ^ n - y ^ n))
      (NormedSpace.exp x - NormedSpace.exp y) := by
    simpa only [smul_sub] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) x).sub
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) y)
  have h := (hasSum_nat_add_iff' (k + 1)).2 hs
  have hscalar := (hasSum_nat_add_iff' k).2 (scalar_exp_hasSum r)
  refine h.norm_le_of_bounded (hscalar.mul_right ‖x - y‖) fun n => ?_
  change ‖(((n + k + 1).factorial : 𝕂)⁻¹) • (x ^ (n + k + 1) - y ^ (n + k + 1))‖ ≤
    (r ^ (n + k) / ((n + k).factorial : ℝ)) * ‖x - y‖
  rw [norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ (by positivity), Nat.factorial_succ (n + k)]
  refine (norm_pow_succ_sub_pow_succ_le hx hy (n + k)).trans (le_of_eq ?_)
  push_cast; field_simp

include 𝕂 in
theorem norm_exp_sub_exp_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ Real.exp r * ‖x - y‖ := by
  simpa [Finset.sum_range_succ] using norm_exp_sub_exp_sub_taylor_le (𝕂 := 𝕂) hx hy 0

include 𝕂 in
theorem norm_exp_sub_exp_sub_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖NormedSpace.exp x - NormedSpace.exp y - (x - y)‖ ≤ (Real.exp r - 1) * ‖x - y‖ := by
  simpa [Finset.sum_range_succ] using norm_exp_sub_exp_sub_taylor_le (𝕂 := 𝕂) hx hy 1

end NormedAlgebra

section
open Filter Topology

theorem tendsto_shifted_pow_mul_exp_neg (p : ℕ) (A s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => A * (x + s) ^ p * Real.exp (-(b * x))) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop p hb).tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right atTop s tendsto_id)
  have hmul := h.const_mul (A * Real.exp (b * s)); rw [mul_zero] at hmul
  refine hmul.congr fun x => ?_
  have hexp : Real.exp (-(b * x)) = Real.exp (b * s) / Real.exp (b * (x + s)) := by
    rw [← Real.exp_sub]; congr 1; ring
  change A * Real.exp (b * s) * ((x + s) ^ p / Real.exp (b * (x + s))) = _; rw [hexp]; ring

theorem eventually_shifted_pow_mul_exp_neg_lt (p : ℕ) (A s : ℝ) {b τ : ℝ} (hb : 0 < b) (hτ : 0 < τ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * ((n : ℝ) + s) ^ p * Real.exp (-(b * n)) < τ :=
  eventually_atTop.mp (((tendsto_shifted_pow_mul_exp_neg p A s hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (gt_mem_nhds hτ))

/-- A polynomial weight times two exponentials tends to zero when the decay rate is larger. -/
theorem tendsto_weighted_pow_mul_exp_neg (p : ℕ) (w : ℝ) {δ c : ℝ} (h : δ < c) :
    Tendsto (fun x : ℝ => (max 1 ((x / w) ^ p) * Real.exp (δ * x)) * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have hb := sub_pos.mpr h
  have h0 : Tendsto (fun x : ℝ => Real.exp (-((c - δ) * x))) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_zero] using tendsto_shifted_pow_mul_exp_neg 0 1 0 hb
  have hp : Tendsto (fun x : ℝ => x ^ p * Real.exp (-((c - δ) * x)) / w ^ p) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, zero_div] using (tendsto_shifted_pow_mul_exp_neg p 1 0 hb).div_const (w ^ p)
  have ht := h0.max hp; rw [max_self] at ht
  refine ht.congr fun x => ?_
  change max (Real.exp (-((c - δ) * x))) (x ^ p * Real.exp (-((c - δ) * x)) / w ^ p) = _
  rw [mul_assoc, ← Real.exp_add, show δ * x + -(c * x) = -((c - δ) * x) by ring,
    max_mul_of_nonneg _ _ (Real.exp_pos _).le, one_mul, div_pow, div_mul_eq_mul_div]

end

open MeasureTheory in
theorem integrable_one_add_norm_pow_mul_gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (m : ℕ)
    {c : ℝ} (C : ℝ) (hc : 0 < c) : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ m * Real.exp (-(c * ‖ζ‖ ^ 2) + C * ‖ζ‖)) μ := by
  set N : ℕ := Module.finrank ℝ E + 1 with hN
  have h1 : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ (-(N : ℝ))) μ :=
    integrable_one_add_norm (by rw [hN]; push_cast; linarith)
  set Dc : ℝ := (C + 1) ^ 2 / (4 * c) with hDc
  set A : ℝ := Real.exp (Dc + 1) * ((m + N).factorial : ℝ) with hA
  refine Integrable.mono' (h1.const_mul A) (by fun_prop) (Filter.Eventually.of_forall fun ζ => ?_)
  set x := ‖ζ‖ with hx; have hx0 : 0 ≤ x := norm_nonneg _
  have ht : 0 < 1 + x := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
  refine (pow_mul_exp_le (m + N) zero_lt_one ht.le _).trans ?_
  rw [one_pow, div_one, one_mul, hA, mul_comm (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [hDc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]; nlinarith only [sq_nonneg (2 * c * x - (C + 1))]

section CoordinateGaussian
open MeasureTheory
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

theorem norm_sq_le_sum_norm_sq (x : ι → E) : ‖x‖ ^ 2 ≤ ∑ b, ‖x b‖ ^ 2 := by
  have h₀ : 0 ≤ ∑ b, ‖x b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖x‖ ≤ Real.sqrt (∑ b, ‖x b‖ ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ b))
  exact (pow_le_pow_left₀ (norm_nonneg x) hnorm 2).trans_eq (Real.sq_sqrt h₀)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace (ι → E)] [BorelSpace (ι → E)]
  (μ : Measure (ι → E)) [μ.IsAddHaarMeasure]

theorem integrable_one_add_norm_pow_mul_coordinate_gaussian {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (M : ℕ) :
    Integrable (fun x : ι → E => (1 + ‖x‖) ^ M * Real.exp (-(a * ∑ b, ‖x b‖ ^ 2 - c * ∑ b, ‖x b‖))) μ := by
  have hi := integrable_one_add_norm_pow_mul_gaussian μ M (c * (Fintype.card ι : ℝ)) ha
  refine hi.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hf : 0 ≤ (1 + ‖x‖) ^ M * Real.exp (-(a * ∑ b, ‖x b‖ ^ 2 - c * ∑ b, ‖x b‖)) := by positivity
  rw [Real.norm_of_nonneg hf]
  have hsum : ∑ b, ‖x b‖ ≤ Fintype.card ι * ‖x‖ := calc
    _ ≤ ∑ _ : ι, ‖x‖ := Finset.sum_le_sum fun b _ => norm_le_pi_norm x b
    _ = _ := by simp
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq x) ha.le, mul_le_mul_of_nonneg_left hsum hc]

end CoordinateGaussian

open Filter in
theorem eventually_inverse_square_log_bound {a η C : ℝ} (ha : 1 ≤ a) (hη : 0 < η) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, 0 < a / (n : ℝ) ^ 2 ∧ a / (n : ℝ) ^ 2 < η ∧ Real.log (1 / (a / (n : ℝ) ^ 2)) ^ 2 ≤ C * n := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hsmall := (hpow.const_div_atTop a).eventually (gt_mem_nhds (lt_min one_pos hη))
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (c := C / 4) (by positivity)
  filter_upwards [hsmall, tendsto_natCast_atTop_atTop.eventually hlog,
    eventually_ge_atTop (1 : ℕ)] with n hn hnlog hn₁
  have hpos : 0 < a / (n : ℝ) ^ 2 := by positivity
  have hzero : 0 ≤ Real.log (1 / (a / (n : ℝ) ^ 2)) :=
    Real.log_nonneg ((one_le_div hpos).2 (hn.trans_le (min_le_left _ _)).le)
  have hle : Real.log (1 / (a / (n : ℝ) ^ 2)) ≤ 2 * Real.log n := by
    rw [one_div_div]
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ) ^ 2 / a) (div_le_self (sq_nonneg _) ha)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  simp only [Real.norm_eq_abs, id, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
    abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)] at hnlog
  refine ⟨hpos, hn.trans_le (min_le_right _ _), ?_⟩
  calc
    _ ≤ (2 * Real.log n) ^ 2 := pow_le_pow_left₀ hzero hle 2
    _ = 4 * Real.log n ^ 2 := by ring
    _ ≤ 4 * (C / 4 * n) := mul_le_mul_of_nonneg_left hnlog (by norm_num)
    _ = C * n := by ring

end YangMills.Construction.ExponentialPowerBounds
