import YangMills.Expansion.Frames.GapTermsOfTheExponentProof
namespace YangMills.Construction.SecondOrderMoves
open BlockAverages ColdStepAtMirrorFrames TorusComparison Interpolation
variable {F F' : BlockFrame}
section BondPoints
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem abs_sub_le_of_abs_le_of_second_deriv {φ : ℝ → ℝ} {a τ ε A : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hφ : ∀ v ∈ Set.Icc 0 (a + τ), ContDiffAt ℝ 2 φ v) (hb : ∀ v ∈ Set.Icc 0 (a + τ), |φ v| ≤ ε)
    (h2 : ∀ v ∈ Set.Icc 0 (a + τ), |deriv (deriv φ) v| ≤ A) : |φ a - φ 0| ≤ a * (2 * ε / τ + τ * A) := by
  have hsub : Set.Icc 0 a ⊆ Set.Icc (0 : ℝ) (a + τ) := Set.Icc_subset_Icc_right (le_add_of_nonneg_right hτ.le)
  have hd (v) (hv : v ∈ Set.Icc 0 (a + τ)) := (hφ v hv).differentiableAt (by norm_num)
  have key (v) (hv : v ∈ Set.Icc (0 : ℝ) a) : ‖deriv φ v‖ ≤ 2 * ε / τ + τ * A := by
    have sub : Set.Icc v (v + τ) ⊆ Set.Icc 0 (a + τ) := Set.Icc_subset_Icc hv.1 (add_le_add_left hv.2 τ)
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) (lt_add_of_pos_right v hτ)
      (fun y hy => (hd y (sub hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (sub (Set.Ioo_subset_Icc_self hy))).hasDerivAt)
    have hv' := hsub hv
    have hdiff := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv φ)
      (fun y hy => ((hφ y hy).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun y hy => h2 y hy) (convex_Icc _ _) hv' (sub (Set.Ioo_subset_Icc_self hc))
    have hcv : ‖c - v‖ ≤ τ := by rw [Real.norm_of_nonneg (sub_nonneg.mpr hc.1.le)]; linarith [hc.2]
    have hs : ‖deriv φ c‖ ≤ 2 * ε / τ := by
      rw [he, add_sub_cancel_left, Real.norm_eq_abs, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
        (by linarith [hb v hv', hb (v + τ) (sub (Set.right_mem_Icc.2 (by linarith)))])) hτ.le
    have ha0 := (abs_nonneg _).trans (h2 v hv')
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add hs (hdiff.trans (by rw [mul_comm τ]; exact mul_le_mul_of_nonneg_left hcv ha0)))
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := φ)
    (fun v hv => hd v (hsub hv)) key (convex_Icc _ _) (Set.left_mem_Icc.2 ha) (Set.right_mem_Icc.2 ha)
  rwa [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg ha, mul_comm] at hh
end BondPoints
noncomputable def bondMoveConstant (K A ρ : ℝ) : ℝ := 4 * K / ρ + (ρ / 2) * A
theorem abs_sub_zero_le_of_exp_small {ι : Type} [Fintype ι] [DecidableEq ι] {ρ K A c : ℝ} {q : ℕ} (hρ : 0 < ρ) (hK : 0 < K) (hA : 0 ≤ A)
    (hc : 0 ≤ c) {g : BondField ι → ℝ} (hval : ∀ ζ : BondField ι, (∀ i, ‖ζ i‖ < ρ) → |g ζ| ≤ K * Real.exp (-(c * q)))
    (hline : ∀ ζ : BondField ι, (∀ i, ‖ζ i‖ < ρ) → ∀ (i : ι) (e : BondVector), ‖e‖ = 1 →
      ContDiffAt ℝ 2 (fun τ : ℝ => g (ζ + Pi.single i (τ • e))) 0 ∧
        |iteratedDeriv 2 (fun τ : ℝ => g (ζ + Pi.single i (τ • e))) 0| ≤ A)
    {ζ : BondField ι} (hζ : ∀ i, ‖ζ i‖ < ρ) :
    |g ζ - g 0| ≤ bondMoveConstant K A ρ * Real.exp (-(c / 2 * q)) * ∑ i, ‖ζ i‖ := by
  -- Take the difference quotient on the half-decay scale.
  set E := Real.exp (-(c / 2 * q))
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he : Real.exp (-(c * q)) = E * E := by
    unfold E; rw [← Real.exp_add]
    congr 1; ring
  set τ := ρ / 2 * E
  have hτ : 0 < τ := by positivity
  have hτ' : τ ≤ ρ / 2 := mul_le_of_le_one_right (by positivity) hE1
  have heq : 2 * (K * Real.exp (-(c * q))) / τ + τ * A = bondMoveConstant K A ρ * E := by
    rw [he]; unfold bondMoveConstant τ
    field_simp; ring
  rw [← heq]; by_cases hbig : τ ≤ ∑ i, ‖ζ i‖
  · have h0 := hval 0 (fun i => by simpa using hρ)
    refine (abs_sub _ _).trans ((add_le_add (hval ζ hζ) h0).trans ?_); rw [← two_mul]
    exact (div_mul_cancel₀ (2 * (K * Real.exp (-(c * q)))) hτ.ne').symm.le.trans
      (mul_le_mul (le_add_of_nonneg_right (mul_nonneg hτ.le hA)) hbig hτ.le (by positivity))
  push Not at hbig; rw [Finset.mul_sum]
  refine IteratedDerivative.abs_sub_le_sum_of_coordinate_moves g 0 ζ
    (fun _ => 2 * (K * Real.exp (-(c * q))) / τ + τ * A) Finset.univ
    (D := {u | ∀ i, ‖u i‖ < ρ / 2}) (by simp) (fun u hu i => ?_) ?_ |>.trans_eq (by simp)
  · obtain ⟨a, ha, ha1, hi⟩ := hu i
    rw [hi, Pi.zero_apply, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg ha]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt
      ((Finset.single_le_sum (f := fun j => ‖ζ j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans_lt
        (hbig.trans_le hτ'))
  intro u i _ e he1 a ha hstay; let φ (v : ℝ) := g (u + Pi.single i (v • e))
  have hpt (v) (hv : v ∈ Set.Icc 0 (a + τ)) (k) : ‖(u + Pi.single i (v • e) : BondField ι) k‖ < ρ := by
    by_cases hv' : v ≤ a
    · rw [Pi.single_smul]; exact (hstay v ⟨hv.1, hv'⟩ k).trans (by linarith)
    have hw := hstay a ⟨ha, le_rfl⟩ k
    have hd : ‖(Pi.single i ((v - a) • e) : BondField ι) k‖ ≤ τ := by
      by_cases hk : k = i
      · rw [hk, Pi.single_eq_same, norm_smul, he1, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ v - a)]
        linarith [hv.2]
      simpa [hk] using hτ.le
    rw [show v • e = a • e + (v - a) • e by rw [← add_smul, add_comm, sub_add_cancel],
      Pi.single_add, ← add_assoc, Pi.single_smul, Pi.add_apply]
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le hw hd).trans_le (by linarith))
  have hl (v) (hv : v ∈ Set.Icc 0 (a + τ)) : ContDiffAt ℝ 2 φ v ∧ |deriv (deriv φ) v| ≤ A := by
    obtain ⟨h1, h2⟩ := hline _ (hpt v hv) i e he1
    have e1 : (fun t : ℝ => g (u + Pi.single i (v • e) + Pi.single i (t • e))) =
        fun t => φ (v + t) := by simp only [φ, add_assoc, ← Pi.single_add, add_smul]
    rw [e1] at h1 h2; constructor
    · exact Calculus.contDiffAt_of_comp_add_left h1
    · simp only [iteratedDeriv_comp_const_add, add_zero] at h2; rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
  simpa only [φ, Pi.single_smul, zero_smul, add_zero, mul_comm a] using abs_sub_le_of_abs_le_of_second_deriv
    (φ := φ) ha hτ (fun v hv => (hl v hv).1) (fun v hv => hval _ (hpt v hv)) (fun v hv => (hl v hv).2)
-- Contour Averages
theorem norm_contourAverage_sub_le (hM : ChartLipschitz.ChartedFieldLipschitz) {G : BlockFrame} (hL : Odd G.blockSide)
    (w w' : G.Site G.depth → Fin 4 → imaginaryQuaternions) (W : G.GaugeField G.top) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ z i, ‖w z i - w' z i‖ ≤ ε) (c : G.Site G.top × Fin 4) :
    ‖_root_.YangMills.Construction.BlockAverages.contourAverage (chartedField w W) c - _root_.YangMills.Construction.BlockAverages.contourAverage (chartedField w' W) c‖ ≤ 5 * (G.blockSide : ℝ) * ε := by
  refine NearBlockMean.norm_contour_sub_contour_le hL _ _ _ fun h hh π => ?_
  have h1 := (hM.2 G w w' W ε hw hε).1 (refineSite c.1) (bondContour G.blockSide h π c.2)
  have h2 := LatticePaths.length_bondContour_le (L := G.blockSide) π c.2 hL.pos hh
  have h3 : ((bondContour G.blockSide h π c.2).length : ℝ) ≤ 5 * (G.blockSide : ℝ) := by exact_mod_cast h2
  exact h1.trans (mul_le_mul_of_nonneg_right h3 hε)
-- Logarithm
theorem abs_log_sub_log_le {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : 1 / 2 ≤ b) : |Real.log a - Real.log b| ≤ 2 * |a - b| := by
  simpa only [div_eq_mul_inv, one_mul, inv_inv, mul_comm] using
    ExponentialPowerBounds.abs_log_sub_log_le (by norm_num : (0 : ℝ) < 1 / 2) ha hb
end YangMills.Construction.SecondOrderMoves
