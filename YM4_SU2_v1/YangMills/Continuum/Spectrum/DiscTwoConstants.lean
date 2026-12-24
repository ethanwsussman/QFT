import Mathlib
open MeasureTheory Metric Filter Topology
open scoped ENNReal NNReal

namespace YangMills.Construction.DiscTwoConstants
def Bounds (p : Polynomial ℂ) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖p.eval (t : ℂ)‖ ≤ A) ∧ (∀ u : ℂ, ‖u‖ = 1 → ‖p.eval u‖ ≤ B)

/-- Pointwise polynomial bounds suffice to test the cone condition. -/
def DiscTwoConstantsStatement : Prop := ∀ z : ℂ, ‖z‖ ≤ 1 →
    (∀ (p : Polynomial ℂ) (A B : ℝ), Bounds p A B → ‖z‖ * ‖p.eval z‖ ^ 2 ≤ A * B) → 4 * ‖z‖ ≤ ‖1 + z‖ ^ 2

-- Approximate just the even part of a holomorphic test. This produces
-- an ordinary polynomial in z although we work in the coordinate y² = z.
private theorem approximate {H : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hH : DifferentiableOn ℂ H (ball 0 R)) :
    ∃ P : Polynomial ℂ, ∀ y : ℂ, ‖y‖ ≤ 1 → ‖(H y + H (-y)) - 2 * P.eval (y ^ 2)‖ ≤ 2 := by
  have hr : (1 : ℝ≥0) < ⟨R, by linarith⟩ := hR
  obtain ⟨ρ₁, h1, hr₁⟩ := exists_between hr
  obtain ⟨ρ₀, h0, hr₀⟩ := exists_between h1
  have hd : DifferentiableOn ℂ H (closedBall 0 ρ₁) := hH.mono (closedBall_subset_ball hr₁)
  obtain ⟨p, hser⟩ : ∃ p, HasFPowerSeriesOnBall H p 0 (ρ₁ : ℝ≥0∞) :=
    ⟨_, hd.hasFPowerSeriesOnBall (zero_lt_one.trans h1)⟩
  have hu := hser.tendstoUniformlyOn (r' := ρ₀) (ENNReal.coe_lt_coe.mpr hr₀)
  rw [Metric.tendstoUniformlyOn_iff] at hu; obtain ⟨n, hn⟩ := (hu 1 one_pos).exists
  -- Keep the even Taylor coefficients and replace each y^(2j) by z^j.
  let P : Polynomial ℂ := ∑ k ∈ Finset.range n, Polynomial.monomial (k / 2) (if k % 2 = 0 then p.coeff k else 0)
  have hP (y : ℂ) : 2 * P.eval (y ^ 2) = p.partialSum n y + p.partialSum n (-y) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum,
      FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · simp [pow_mul, Nat.mul_div_cancel_left j two_pos]; ring
    · simp [pow_succ, pow_mul, Nat.add_mod]
  refine ⟨P, fun y hy => ?_⟩
  have err (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖H v - p.partialSum n v‖ < 1 := by
    have hb : v ∈ ball (0 : ℂ) ρ₀ := by simpa using hv.trans_lt (show 1 < (ρ₀ : ℝ) from h0)
    simpa only [zero_add, dist_eq_norm] using hn v hb
  rw [hP, add_sub_add_comm]; exact (norm_add_le _ _).trans (by linarith [err y hy, err (-y) (by simpa using hy)])

noncomputable def cayleyMap (w : ℂ) : ℂ := (1 + w) / (1 - w)
theorem one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h => by
  simp [((sub_eq_zero.mp h).symm : w = 1)] at hw
theorem cayleyMap_re (w : ℂ) : (cayleyMap w).re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
  rw [cayleyMap, Complex.div_re, Complex.sq_norm, Complex.normSq_apply w]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  ring
theorem cayleyMap_im (w : ℂ) : (cayleyMap w).im = 2 * w.im / Complex.normSq (1 - w) := by
  rw [cayleyMap, Complex.div_im]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im]
  ring
theorem normSq_one_sub_pos_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 0 < Complex.normSq (1 - w) :=
  Complex.normSq_pos.mpr (one_sub_ne_zero_of_norm_lt_one hw)
theorem cayleyMap_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cayleyMap w).re := by
  rw [cayleyMap_re]; have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  exact div_pos (by linarith) (normSq_one_sub_pos_of_norm_lt_one hw)
theorem abs_arg_cayleyMap_lt {w : ℂ} (hw : ‖w‖ < 1) : |(cayleyMap w).arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (cayleyMap_re_pos hw))
-- The modulus of this test is exactly exp(s arg w), for w in the
-- right half-plane. Reflection in y inverts w and hence the modulus.
private noncomputable def test (s q : ℝ) (y : ℂ) : ℂ :=
  Complex.exp ((-(s : ℂ) * Complex.I) * Complex.log (cayleyMap ((q : ℂ) * y)))
private theorem norm_test (s q : ℝ) (y : ℂ) : ‖test s q y‖ = Real.exp (s * (cayleyMap ((q : ℂ) * y)).arg) := by
  simp [test, Complex.norm_exp, Complex.mul_re, Complex.mul_im, Complex.log_im]
theorem norm_ofReal_mul_lt_one {q : ℝ} (hq0 : 0 < q) {y : ℂ} (hy : ‖y‖ < 1 / q) : ‖(q : ℂ) * y‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  rw [lt_div_iff₀ hq0] at hy; linarith
theorem norm_ofReal_mul_lt_one_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {y : ℂ}
    (hy : ‖y‖ ≤ 1) : ‖(q : ℂ) * y‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]; nlinarith [norm_nonneg y]
private theorem test_differentiableOn {s q : ℝ} (hq0 : 0 < q) :
    DifferentiableOn ℂ (test s q) (ball 0 (1 / q)) := fun y hy => by
  have hw := norm_ofReal_mul_lt_one hq0 (show ‖y‖ < 1 / q by simpa using hy)
  have hdiv : DifferentiableAt ℂ (fun y : ℂ => cayleyMap ((q : ℂ) * y)) y := by
    unfold cayleyMap
    have hq : DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) * z) y := (differentiableAt_id.const_mul (q : ℂ))
    exact (hq.const_add 1).div (hq.const_sub 1) (one_sub_ne_zero_of_norm_lt_one hw)
  have hslit := Complex.mem_slitPlane_iff.mpr (Or.inl (cayleyMap_re_pos hw))
  exact ((hdiv.clog hslit).const_mul (-(s : ℂ) * Complex.I)).cexp.differentiableWithinAt
theorem norm_le_one_of_sq_eq {y z : ℂ} (h : y ^ 2 = z) (hz : ‖z‖ ≤ 1) : ‖y‖ ≤ 1 := by
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by simpa [← h] using hz : ‖y‖ ^ 2 ≤ 1 ^ 2)
private theorem test_bound (z : ℂ) (h : ∀ (p : Polynomial ℂ) (A B : ℝ), Bounds p A B → ‖z‖ * ‖p.eval z‖ ^ 2 ≤ A * B)
    (P : Polynomial ℂ) {s q : ℝ} (hs : 0 < s) (hq0 : 0 < q) (hq1 : q < 1)
    (hP : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖(test s q y + test s q (-y)) - 2 * P.eval (y ^ 2)‖ ≤ 2) :
    ‖z‖ * ‖P.eval z‖ ^ 2 ≤ 2 * (Real.exp (s * (Real.pi / 2)) + 1) := by
  have estimate (y : ℂ) (hy : ‖y‖ ≤ 1) (A : ℝ)
      (hb : ‖test s q y‖ ≤ A) (hb' : ‖test s q (-y)‖ ≤ A) : ‖P.eval (y ^ 2)‖ ≤ A + 1 := by
    have hnear := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (hP y hy))
    rw [norm_mul, Complex.norm_two] at hnear; linarith [norm_add_le (test s q y) (test s q (-y))]
  refine h P _ _ ⟨by norm_num, by positivity, ?_, ?_⟩
  · intro t ht ht'; let y := (Real.sqrt t : ℂ)
    have hy : ‖y‖ ≤ 1 := by simpa [y, abs_of_nonneg (Real.sqrt_nonneg t)] using Real.sqrt_le_one.mpr ht'
    have hb (w : ℂ) (hw : ‖w‖ ≤ 1) (hr : w.im = 0) : ‖test s q w‖ ≤ 1 := by
      have ha : (cayleyMap ((q : ℂ) * w)).arg = 0 := Complex.arg_eq_zero_iff.mpr
        ⟨(cayleyMap_re_pos (norm_ofReal_mul_lt_one_of_le hq0 hq1 hw)).le, by rw [cayleyMap_im]; simp [hr]⟩
      simp [norm_test, ha]
    have e := estimate y hy 1 (hb y hy rfl) (hb (-y) (by simpa using hy) (by simp [y]))
    simpa [y, ← Complex.ofReal_pow, Real.sq_sqrt ht, one_add_one_eq_two] using e
  · intro u hu; obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) two_pos
    have hw1 := norm_le_one_of_sq_eq hw hu.le
    have hb (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖test s q v‖ ≤ Real.exp (s * (Real.pi / 2)) := by
      rw [norm_test]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (abs_arg_cayleyMap_lt (norm_ofReal_mul_lt_one_of_le hq0 hq1 hv)).le) hs.le)
    exact hw ▸ estimate w hw1 _ (hb w hw1) (hb (-w) (by simpa using hw1))

theorem discTwoConstantsStatement_holds : DiscTwoConstantsStatement := by
  intro z hz h; by_contra! hN
  have hz0 : 0 < ‖z‖ := by nlinarith [sq_nonneg ‖1 + z‖]
  obtain ⟨y, hy, hyim⟩ : ∃ y : ℂ, y ^ 2 = z ∧ 0 ≤ y.im := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) two_pos; rcases le_total 0 y.im with him | him
    · exact ⟨y, hy, him⟩
    · exact ⟨-y, by rwa [neg_sq], by simpa using him⟩
  have hyn : ‖y‖ ≤ 1 := norm_le_one_of_sq_eq hy hz
  have hkey : (1 - ‖y‖ ^ 2) ^ 2 < 4 * y.im ^ 2 := by
    rw [← hy, norm_pow] at hN; simp only [Complex.sq_norm, Complex.normSq_apply] at hN ⊢
    simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im] at hN
    linear_combination hN
  have hb : 1 - ‖y‖ ^ 2 < 2 * y.im := by
    suffices h2 : (1 - ‖y‖ ^ 2) ^ 2 < (2 * y.im) ^ 2 from lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
    · nlinarith
  have hq : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), 1 - ‖(q : ℂ) * y‖^2 < 2 * ((q : ℂ) * y).im := by
    have hc : Continuous (fun q : ℝ => 2 * ((q : ℂ) * y).im - (1 - ‖(q : ℂ) * y‖^2)) := by fun_prop
    simpa only [sub_pos] using
      (hc.continuousWithinAt (s := Set.Iio 1) (x := 1)).eventually
        (lt_mem_nhds (a := 0) (by simpa [sub_pos] using hb))
  have hq0 : ∀ᶠ q : ℝ in 𝓝[<] (1:ℝ), 0 < q := (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hq1 : ∀ᶠ q : ℝ in 𝓝[<] (1:ℝ), q < 1 := self_mem_nhdsWithin
  obtain ⟨q,hq0,hq1,hn⟩ := (hq0.and (hq1.and hq)).exists; have hw := norm_ofReal_mul_lt_one_of_le hq0 hq1 hyn
  let w := cayleyMap ((q : ℂ) * y); have hre : 0 < w.re := cayleyMap_re_pos hw
  have him : w.re < w.im := by
    unfold w; rw [cayleyMap_re, cayleyMap_im]
    exact div_lt_div_of_pos_right hn (normSq_one_sub_pos_of_norm_lt_one hw)
  have harg : Real.pi / 4 < w.arg := by
    have ha := abs_lt.mp (abs_arg_cayleyMap_lt hw)
    rw [← Real.arctan_one, ← Real.arctan_tan ha.1 ha.2, Complex.tan_arg]
    exact Real.arctan_strictMono ((one_lt_div hre).mpr him)
  -- At a violating point, one exponential dominates its reflected partner.
  -- Choose its size directly, without a limiting argument.
  let s := (16 / ‖z‖) / (w.arg - Real.pi / 4); have hs : 0 < s := div_pos (by positivity) (sub_pos.mpr harg)
  let D := Real.exp (s * (Real.pi / 4)); have hD : 1 ≤ D := Real.one_le_exp (by positivity)
  have hR : 1 < 1 / q := (lt_div_iff₀ hq0).mpr (by linarith)
  obtain ⟨P, hP⟩ := approximate hR (test_differentiableOn (s := s) hq0)
  have hup := test_bound z h P hs hq0 hq1 hP
  rw [show Real.exp (s * (Real.pi / 2)) = D ^ 2 by unfold D; rw [sq, ← Real.exp_add]; ring_nf] at hup
  have hlow : 16 * D ≤ ‖z‖ * ‖test s q y‖ := by
    rw [norm_test, mul_comm ‖z‖, ← div_le_iff₀ hz0, mul_div_right_comm]
    have he : 16 / ‖z‖ = s * (w.arg - Real.pi / 4) := (div_mul_cancel₀ _ (sub_pos.mpr harg).ne').symm
    exact (mul_le_mul_of_nonneg_right ((Real.add_one_le_exp _).trans' (by linarith : 16 / ‖z‖ ≤ 16 / ‖z‖ + 1))
      (zero_le_one.trans hD)).trans_eq (by unfold D; rw [← Real.exp_add, he]; unfold w; ring_nf)
  have hsmall : ‖test s q (-y)‖ ≤ 1 := by
    have hi : cayleyMap ((q : ℂ) * -y) = w⁻¹ := by simp [w, cayleyMap, sub_eq_add_neg]
    rw [norm_test, hi, Complex.arg_inv, ite_eq_right (Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)).ne]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (neg_nonpos.mpr (by linarith [Real.pi_pos])))
  have hc := (norm_sub_norm_le _ _).trans (hP y hyn); rw [hy, norm_mul, Complex.norm_two] at hc
  have H := norm_sub_norm_le (test s q y) (-test s q (-y)); rw [norm_neg, sub_neg_eq_add] at H
  have h₁ : 4 * D ≤ ‖z‖ * ‖P.eval z‖ := by
    nlinarith [mul_le_mul_of_nonneg_left (show ‖test s q y‖ ≤ 2 * ‖P.eval z‖ + 3 by linarith) hz0.le]
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * D) h₁ 2; rw [mul_pow ‖z‖] at h₂
  nlinarith [mul_le_mul_of_nonneg_right (show ‖z‖ ^ 2 ≤ ‖z‖ by nlinarith) (sq_nonneg ‖P.eval z‖)]
end YangMills.Construction.DiscTwoConstants
