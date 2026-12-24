import Mathlib.Analysis.SpecialFunctions.Pow.Real  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.FieldSimp  import Mathlib.Tactic.NormNum  import Mathlib.Tactic.Ring  import Mathlib.Tactic.Positivity
/-! A mixed Hessian crossing a cut can be charged to the distance from the observation to the cut. The two gradient norms contribute precisely one power of the coupling, cancelled by the inverse curvature. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ k x C lam a M W V : ℝ} {d J : ι → ι → ℝ} {s : ι → ℝ}
noncomputable def crossCut (X : Finset ι) (J : ι → ι → ℝ) (i j : ι) : ℝ := if (i ∈ X ↔ j ∈ X) then 0 else J i j
omit [Fintype ι] in
theorem crossCut_nonneg (X : Finset ι) (hJ : ∀ i j, 0 ≤ J i j) (i j : ι) : 0 ≤ crossCut X J i j := ite_nonneg le_rfl (hJ i j)
theorem cut_row (hκ : 0 ≤ κ) (hx : 0 < x) (hM : 0 ≤ M) (hs : ∀ i j, s j ≤ s i + d i j) (hd : ∀ i j, 0 ≤ d i j) (hJ : ∀ i j, 0 ≤ J i j) (hrow : ∀ i, ∑ j, J i j * (Real.exp (2*κ*d i j) - 1) ≤ x * lam / 4) (hplain : ∀ i, ∑ j, J i j ≤ C*x) (X : Finset ι) (hX : ∀ i ∉ X, k ≤ s i) (i : ι) : ∑ j, crossCut X J i j * (M * x^(-(1/2):ℝ)) ≤ Real.sqrt x * ((lam/4+C) * M) * Real.exp (κ/2 * (s i - k)) := by
  have hsum : ∑ j, J i j * Real.exp (2*κ*d i j) ≤ x * lam / 4 + C*x := (by have h := hrow i; simp only [mul_sub,mul_one,Finset.sum_sub_distrib] at h; exact (sub_le_iff_le_add.mp h).trans (add_le_add le_rfl (hplain i))); let t := Real.exp (κ/2 * (s i - k)); have ht : 0 < t := Real.exp_pos _; have hcut : ∑ j, crossCut X J i j ≤ (x * lam / 4 + C*x) * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum ht.le); rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_
    unfold crossCut
    split
    · exact mul_nonneg (mul_nonneg (hJ i j) (Real.exp_pos _).le) ht.le
    rename_i h; have hb : k ≤ s i + d i j := by open Classical in exact if hi : i ∈ X then (hX j (fun hj => h (iff_of_true hi hj))).trans (hs i j) else (hX i hi).trans (le_add_of_nonneg_right (hd i j))
    rw [mul_assoc]; apply le_mul_of_one_le_right (hJ i j); unfold t; rw [← Real.exp_add]; apply Real.one_le_exp; linarith only [mul_le_mul_of_nonneg_left hb hκ,mul_nonneg hκ (hd i j)]
  rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right hcut (by positivity : 0 ≤ M * x^(-(1/2):ℝ))).trans_eq (by have e := Real.rpow_add hx 1 (-(1/2):ℝ); rw [show (1:ℝ) + -(1/2) = 1/2 by norm_num, Real.rpow_one,← Real.sqrt_eq_rpow] at e; rw [e]; ring)
omit [DecidableEq ι] in
theorem cut_convolution (hκ : 0 ≤ κ) (hx : 0 < x) (hl : 0 < lam) (ha : 0 ≤ a) (hM : 0 ≤ M) (hs : ∀ i, 0 ≤ s i) (htri : ∀ i j, s j ≤ s i + d i j) (hW : ∑ i, Real.exp (-(κ * s i)) ≤ W) (hv : 0 ≤ V) (hV : ∀ i, ∑ j, Real.exp (-(κ/2 * d i j)) ≤ V) {f g : ι → ℝ} (hf₀ : ∀ i, 0 ≤ f i) (hg₀ : ∀ i, 0 ≤ g i) (hf : ∀ i, f i ≤ Real.sqrt x * a * Real.exp (-(2*κ*s i))) (hg : ∀ i, g i ≤ Real.sqrt x * M * Real.exp (κ/2 * (s i - k))) : (x*lam/4)⁻¹ * ∑ i, ∑ j, f i * Real.exp (-(κ * d i j)) * g j ≤ 4/lam * (a * M) * W * V * Real.exp (-(κ/2*k)) := by
  let B := x * (a*M) * Real.exp (-(κ/2*k)); have hB : 0 ≤ B := (by unfold B; positivity); have hb : ∑ i, ∑ j, f i * Real.exp (-(κ * d i j)) * g j ≤ B * W * V := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB) hv); rw [Finset.mul_sum,Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_left (hV i) (by positivity)); rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hf i) (Real.exp_pos _).le) (hg j) (hg₀ _) (mul_nonneg ((hf₀ _).trans (hf _)) (Real.exp_pos _).le)).trans ?_; have hh : Real.exp (-(2*κ*s i)) * Real.exp (-(κ*d i j)) * Real.exp (κ/2 * (s j-k)) ≤ Real.exp (-(κ/2*k)) * Real.exp (-(κ*s i)) * Real.exp (-(κ/2*d i j)) := (by simp only [← Real.exp_add,Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left (htri i j) hκ,mul_nonneg hκ (hs i)]); refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x * (a*M))).trans_eq (by unfold B; ring))
    conv_rhs => rw [← Real.mul_self_sqrt hx.le]
    ring
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (x*lam/4)⁻¹)).trans_eq (by unfold B; field_simp)
