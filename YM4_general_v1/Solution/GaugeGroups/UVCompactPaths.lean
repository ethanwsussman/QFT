import YangMills.Flow.Comparison.BandSum
/-! Scalar calculus of the hot, density and coupling interpolations. At a fixed retained distance j the variation of the normalized density is controlled by the fourth component of the response recurrence. The coupling leg can have either orientation. -/  set_option autoImplicit false  noncomputable section  open Filter Set Real  open scoped Topology  namespace YangMills.GaugeGroups.UVComparison  open YangMills.ContinuumLimit.Tangents
structure Bounds where
  C : ℝ
  gas : ℝ
  size : ℝ
  scale : ℝ
  large : 1 ≤ C
  pos : 0 < gas
  size_nonneg : 0 ≤ size
  scale_nonneg : 0 ≤ scale
namespace Bounds  variable (B : Bounds)
/-- The input size bound includes the length of the integration interval for each leg whose initial coupling is constant. -/ def transient (J : ℕ) : ℝ := 4 * B.C * B.size * (2 * ((J:ℝ)+1)^(-(1/2):ℝ)) + closingConstant B.C * ((1 + (J:ℝ)) * closingRate B.gas 1 ^ J) * B.size
def decay (J j : ℕ) : ℝ := B.scale * (closingConstant B.C * (B.transient J + (1/2:ℝ)^(J-j)*B.size))
theorem cost_nonneg : 0 ≤ closingConstant B.C := by unfold closingConstant; positivity
theorem transient_zero : Tendsto B.transient atTop (𝓝 0) := by
  have h₀ : 0 ≤ closingRate B.gas 1 := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left _ _); have h₁ : closingRate B.gas 1 < 1 := max_lt (by norm_num) (Real.exp_lt_one_iff.mpr (by linarith [B.pos]))
  simpa only [mul_zero,zero_mul,add_zero] using! (((show Tendsto (fun J : ℕ => ((J:ℝ)+1)^(-(1/2):ℝ)) atTop (𝓝 0) from (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul 2).const_mul (4 * B.C * B.size)).add (((by
        have h := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).add (tendsto_self_mul_const_pow_of_lt_one h₀ h₁); rw [add_zero] at h
        exact h.congr fun J => by ring : Tendsto (fun J : ℕ => (1+(J:ℝ)) * closingRate B.gas 1 ^ J) atTop (𝓝 0)).const_mul (closingConstant B.C)).mul_const B.size)
theorem decay_zero (j : ℕ) : Tendsto (fun J => B.decay J j) atTop (𝓝 0) := by simpa only [decay,Function.comp_apply,zero_mul,add_zero,mul_zero] using ((B.transient_zero.add (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_sub_atTop_nat j) : Tendsto (fun J : ℕ => (1/2:ℝ)^(J-j)) atTop (𝓝 0)).mul_const B.size)).const_mul (closingConstant B.C)).const_mul B.scale
/-- Keep the retained coupling and the test reading together. Both components are controlled by the same four sequences. -/ def error (J j : ℕ) : ℝ := max (B.transient J) (B.decay J j)
theorem error_zero (j : ℕ) : Tendsto (fun J => B.error J j) atTop (𝓝 0) := by simpa only [error,max_self] using B.transient_zero.max (B.decay_zero j)
def Path (J j : ℕ) (p : ℝ) (v : ℝ × ℝ) (q : ℝ) (w : ℝ × ℝ) : Prop := |p-q| ≤ B.transient J ∧ dist v w ≤ B.error J j
variable {B} {J j : ℕ}
theorem zero_bound {l : ℕ} (hl : l ≤ J) {x α a b e : ℕ → ℝ} (h : FourSequences B.C B.gas 1 0 J J x α a b e) (hz : α 0 = 0) {d : ℝ} (hd : 0 ≤ d) (hs : (a 0+b 0+e 0)*d ≤ B.size) (hx : b 0 = 0 ∨ ∀ i < J, (J:ℝ)-i+1 ≤ x i) : |α l| * d ≤ B.transient J ∧ e (J-j)*d ≤ closingConstant B.C * (B.transient J + (1/2:ℝ)^(J-j)*B.size) := by
  obtain ⟨hC, hK, hb⟩ := zero_le_one.trans B.large, B.cost_nonneg, h.b_nonneg 0 le_rfl (Nat.zero_le _); have hq : 0 ≤ closingRate B.gas 1 := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_left _ _); let A := 4 * B.C * b 0 * closingXi x 0 J + closingConstant B.C * (1+(J:ℝ)) * closingRate B.gas 1 ^ J * (a 0+b 0+e 0); have hA : A*d ≤ B.transient J := by
    have hbd : b 0*d ≤ B.size := le_trans (mul_le_mul_of_nonneg_right (by linarith [h.a_nonneg 0 le_rfl (Nat.zero_le J),h.e_nonneg 0 le_rfl (Nat.zero_le J)] : b 0 ≤ a 0+b 0+e 0) hd) hs; have hx' : b 0*d*closingXi x 0 J ≤ B.size * (2*((J:ℝ)+1)^(-(1/2):ℝ)) := by rcases hx with hzero | hband; · { rw [hzero, zero_mul, zero_mul]; exact mul_nonneg B.size_nonneg (by positivity) }; · { exact (mul_le_mul_of_nonneg_left (Join.xi_le_of_band hband) (mul_nonneg hb hd)).trans (mul_le_mul_of_nonneg_right hbd (by positivity)) }
    unfold A transient; linarith only [mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 4*B.C), mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ closingConstant B.C*(1+(J:ℝ))*closingRate B.gas 1^J)]
  have hc := closing_e B.large B.pos one_pos le_rfl h; have ha : |α l| ≤ A := (by simpa only [A,Nat.sub_zero,hz,abs_zero,mul_zero,zero_add] using (hc l (Nat.zero_le _) hl).1); have he : a (J-j) + b (J-j) + e (J-j) ≤ closingConstant B.C * (A + (1/2:ℝ)^(J-j)*(a 0+b 0+e 0)) := (by simpa only [A,Nat.sub_zero,hz,abs_zero,mul_zero,zero_add] using (hc (J-j) (Nat.zero_le _) (Nat.sub_le _ _)).2); refine ⟨(mul_le_mul_of_nonneg_right ha hd).trans hA,?_⟩; have he' := (le_add_of_nonneg_left (add_nonneg (h.a_nonneg (J-j) (Nat.zero_le _) (Nat.sub_le _ _)) (h.b_nonneg (J-j) (Nat.zero_le _) (Nat.sub_le _ _)))).trans he; refine (mul_le_mul_of_nonneg_right he' hd).trans ?_; rw [mul_assoc,add_mul,mul_assoc ((1/2:ℝ)^(J-j))]; exact mul_le_mul_of_nonneg_left (add_le_add hA (mul_le_mul_of_nonneg_left hs (by positivity))) hK
