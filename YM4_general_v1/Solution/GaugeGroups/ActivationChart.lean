import Solution.GaugeGroups.ResponseReading
/-! Interpolate a strongly convex potential with a product Gaussian. The added diagonal Hessian contributes nothing to the weighted row loss, and the force at zero decreases under the interpolation. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  section  open Construction DensityMeans ColdStepAtMirrorFrames SignedCase GridBochner GridBochner.Colours  variable {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ a κ : ℝ} {d K : ι → ι → ℝ} {Ψ : Field q ι → ℝ}
private theorem quad_floor (ha : 0 ≤ a) (z u : Field q ι) : a * ∑ i, ‖u i‖^2 ≤ fderiv ℝ (fderiv ℝ (quadPotential a)) z u u := by
  cases isEmpty_or_nonempty ι with
  | inl h => simp [(show u = 0 from Subsingleton.elim _ _)]
  | inr h => obtain ⟨b⟩ := h; have H := quadratic_chart (ρ:=‖z‖+1) (d:=fun _ _ : ι => 0) (q:=q) (κ:=0) ha zero_le_one; have ht := H.floor b z (fun i => (norm_le_pi_norm z i).trans_lt (by linarith)) u; simpa only [zero_mul,neg_zero,Real.exp_zero,one_pow,one_mul, secondDeriv_eq_fderiv_fderiv H.smooth.contDiffAt,← map_sum,Finset.univ_sum_single] using ht
theorem quad_zero (ha : 0 ≤ a) : fderiv ℝ (quadPotential (q:=q) (I:=ι) a) 0 = 0 := by
  suffices hmin : IsLocalMin (quadPotential (q:=q) (I:=ι) a) 0 from hmin.fderiv_eq_zero
  refine IsMinOn.isLocalMin (s:=Set.univ) (fun z _ => ?_) (by simp); have hz : quadPotential (q:=q) (I:=ι) a 0 = 0 := (by simp [quadPotential]); exact hz.trans_le (mul_nonneg (by positivity : 0 ≤ a/2) (Finset.sum_nonneg (s:=Finset.univ) fun i _ => sq_nonneg ‖z i‖))
private theorem second_segment (ha : 0 ≤ a) (hΨ : ContDiff ℝ 2 Ψ) (t c : ℝ) (z u v : Field q ι) : fderiv ℝ (fderiv ℝ fun w => segmentPoint (quadPotential a) Ψ t w + c) z u v = t * fderiv ℝ (fderiv ℝ Ψ) z u v + (1-t)*fderiv ℝ (fderiv ℝ (quadPotential a)) z u v := by have h := (quadratic_chart (ρ:=1) (d:=fun _ _ : ι => 0) (q:=q) (κ:=0) ha zero_le_one).smooth; rw [show (fderiv ℝ fun w => segmentPoint (quadPotential a) Ψ t w + c) = fderiv ℝ (segmentPoint (quadPotential a) Ψ t) from funext fun _ => fderiv_add_const c]; rw [← secondDeriv_eq_fderiv_fderiv (segment_smooth h hΨ t).contDiffAt, segment_second h hΨ,secondDeriv_eq_fderiv_fderiv h.contDiffAt,secondDeriv_eq_fderiv_fderiv hΨ.contDiffAt]
theorem moving_chart (ha : 0 ≤ a) (hd : ∀ i, d i i = 0) (H : MomentMethod.Rotation.StrongChart ρ (a/4) κ d K Ψ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (c : ℝ) : MomentMethod.Rotation.StrongChart ρ (a/4) κ d (fun i j => K i j + if i = j then a else 0)
      (fun w => segmentPoint (quadPotential a) Ψ t w + c) := by
  have h := quadratic_chart (ρ:=ρ) (d:=d) (q:=q) (κ:=κ) ha zero_le_one; refine ⟨(segment_smooth h.smooth H.smooth t).add contDiff_const,?_,?_, fun i j => add_nonneg (H.nonneg i j) (h.nonneg i j),?_,?_,?_⟩
  · intro z hz u; rw [second_segment ha H.smooth]; have h₀ := (mul_le_mul_of_nonneg_right (by linarith : 2*(a/4) ≤ a) (Finset.sum_nonneg fun i _ => sq_nonneg ‖u i‖)).trans (quad_floor ha z u)
    exact convex_Ici (𝕜:=ℝ) _ (Set.mem_Ici.mpr (H.floor z hz u)) (Set.mem_Ici.mpr h₀) ht.1 (sub_nonneg.mpr ht.2) (by ring)
  · intro z hz i j u v; rw [second_segment ha H.smooth,add_mul,add_mul]; have hk := h.kernel z hz j i v u; rw [secondDeriv_eq_fderiv_fderiv h.smooth.contDiffAt,h.symm j i,mul_right_comm] at hk; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · { rw [abs_mul,abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (H.kernel z hz i j u v) }; · { rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]; exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans hk }
  · intro i j; rw [H.symm i j]; simp [eq_comm]
  · intro i; refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (H.row i); by_cases hij : i = j
    · subst j; simp [hd]
    simp [hij]
  intro i v; have h₀ := (H.smooth.differentiable (by norm_num) 0).hasFDerivAt; have he : fderiv ℝ (segmentPoint (quadPotential a) Ψ t) 0 = _ := ((h₀.const_mul t).add (((h.smooth.differentiable (by norm_num) 0).hasFDerivAt).const_mul (1-t))).fderiv; rw [fderiv_add_const,he,quad_zero ha,smul_zero,add_zero, _root_.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (H.origin i v)
end  /-! Subtract the quadratic reference potential. Only the diagonal of the Hessian changes, so the same exponential decay is available. -/  section  open Construction ColdStepAtMirrorFrames SignedCase GridBochner GridBochner.Colours  open MomentMethod.Rotation (StrongChart)  variable {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x C lam κ : ℝ} {d K : ι → ι → ℝ} {Ψ : Field q ι → ℝ}
noncomputable def slopePrice (C lam : ℝ) := C + lam/4 + lam + Real.sqrt (lam/4)
theorem chart_zero_bounds (hx : 0 ≤ x) (hl : 0 ≤ lam) (hC : 0 ≤ C) (hd : ∀ i, d i i = 0) (H : StrongChart ρ (x*lam/4) κ d K Ψ) (hk : ∀ i, ∑ j, K i j ≤ C*x) : let F := quadPotential (q:=q) (I:=ι) (x*lam) - Ψ
    ContDiff ℝ 2 F ∧ (∀ i u, ‖u‖=1 → |fderiv ℝ F 0 (Pi.single i u)| ≤ Real.sqrt x * slopePrice C lam) ∧ ∀ z, (∀ i, ‖z i‖ < ρ) → ∀ i u, ‖u‖=1 → ∀ j v, |fderiv ℝ (fderiv ℝ F) z (Pi.single j v) (Pi.single i u)| ≤ x*slopePrice C lam * Real.exp (-(2*κ*d i j)) * ‖v‖ := by
  intro F; have hq := quadratic_chart (ρ:=ρ) (d:=d) (q:=q) (κ:=κ) (mul_nonneg hx hl) zero_le_one
  have hf : fderiv ℝ F = fderiv ℝ (quadPotential (x*lam)) - fderiv ℝ Ψ :=
    funext fun z => fderiv_sub (hq.smooth.differentiable (by norm_num) z) (H.smooth.differentiable (by norm_num) z)
  refine ⟨hq.smooth.sub H.smooth,?_,?_⟩
  · intro i u hu; rw [hf,Pi.sub_apply,quad_zero (mul_nonneg hx hl),zero_sub,_root_.neg_apply,abs_neg]; refine (H.origin i u).trans ?_; rw [hu,mul_one,mul_div_assoc,Real.sqrt_mul hx,slopePrice]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  intro z hz i u hu j v; obtain ⟨h₁, h₂⟩ := (hq.smooth.contDiffAt (x:=z)).fderiv_right (m:=1) (by norm_num), (H.smooth.contDiffAt (x:=z)).fderiv_right (m:=1) (by norm_num); rw [hf,fderiv_sub (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero), _root_.sub_apply,_root_.sub_apply]; have h₃ := hq.kernel z hz i j u v; rw [secondDeriv_eq_fderiv_fderiv hq.smooth.contDiffAt,hu,mul_one] at h₃; have h₄ := H.kernel z hz j i v u; rw [H.symm j i,hu,mul_one] at h₄; refine (abs_sub _ _).trans ((add_le_add h₃ h₄).trans ?_); have hd' : (if i = j then x*lam else 0) ≤ x*lam*Real.exp (-(2*κ*d i j)) := by
    split
    · subst j; simp [hd]
    positivity
  rw [← add_mul]; refine mul_le_mul_of_nonneg_right ((add_le_add hd' (H.exp_kernel hk i j)).trans ?_) (norm_nonneg _); rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by unfold slopePrice; linarith only [mul_nonneg hx (Real.sqrt_nonneg (lam/4))]) (Real.exp_pos _).le
