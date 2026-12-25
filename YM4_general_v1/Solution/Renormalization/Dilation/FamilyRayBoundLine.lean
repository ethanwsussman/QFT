import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas  import Mathlib.Analysis.Calculus.Deriv.Mul  import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Tactic.NormNum
/-! A ray with constant velocity has second derivative given by the Hessian on two copies of that velocity. Sum the resulting estimates before comparing the two allocations of the same family. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  open Filter Topology  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem ray_hessian {g : E → ℝ} {x u : E} {t : ℝ} (hg : ContDiffAt ℝ 2 g (x - t • u)) : ContDiffAt ℝ 2 (fun s : ℝ => g (x - s • u)) t ∧ iteratedDeriv 2 (fun s : ℝ => g (x - s • u)) t = fderiv ℝ (fderiv ℝ g) (x - t • u) u u := by let γ := fun s : ℝ => x - s • u; have d (s : ℝ) : HasDerivAt γ (-u) s := (by simpa only [one_smul] using ((hasDerivAt_id' s).smul_const u).const_sub x); refine ⟨hg.comp t (show ContDiffAt ℝ 2 γ t from contDiffAt_const.sub (contDiffAt_id.smul contDiffAt_const)),?_⟩; have he : deriv (g ∘ γ) =ᶠ[𝓝 t] fun s => fderiv ℝ g (γ s) (-u) := (by filter_upwards [(d t).continuousAt.eventually (hg.eventually (by simp))] with s hs using ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (d s)).deriv); have hd : DifferentiableAt ℝ (fderiv ℝ g) (γ t) := (hg.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero; rw [iteratedDeriv_succ,iteratedDeriv_one]; change deriv (deriv (g ∘ γ)) t = _; rw [he.deriv_eq]; simpa only [Function.comp_apply,map_neg,_root_.neg_apply,neg_neg,map_zero,add_zero,γ] using ((hd.hasFDerivAt.comp_hasDerivAt t (d t)).clm_apply (hasDerivAt_const t (-u))).deriv
private theorem ray_sum {ι : Type} [Fintype ι] (f : ι → ℝ → ℝ) (t : ℝ) (A : ι → ℝ) (h : ∀ i, ContDiffAt ℝ 2 (f i) t ∧ |iteratedDeriv 2 (f i) t| ≤ A i) : ContDiffAt ℝ 2 (fun s => ∑ i, f i s) t ∧
      |iteratedDeriv 2 (fun s => ∑ i, f i s) t| ≤ ∑ i, A i := ⟨ContDiffAt.sum fun i _ => (h i).1,by
  rw [iteratedDeriv_fun_sum (n:=2) (f:=f) (fun i _ => (h i).1)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h i).2)⟩
theorem family_ray_two {ι : Type} [Fintype ι] (g : ι → E → ℝ) (q : ι → Prop) [DecidablePred q] (η u : E) (t : ℝ) (A : ι → ℝ) (hl : ∀ i, q i → ContDiffAt ℝ 2 (g i) ((1-t) • η) ∧
      |fderiv ℝ (fderiv ℝ (g i)) ((1-t) • η) η η| ≤ A i)
    (hr : ∀ i, ContDiffAt ℝ 2 (g i) (η - t • u) ∧
      |fderiv ℝ (fderiv ℝ (g i)) (η - t • u) u u| ≤ A i) :
    let f := fun s : ℝ => (∑ i, if q i then g i ((1-s) • η) else 0) -
      ((∑ i, g i (η - s • u)) - ∑ i, g i 0)
    ContDiffAt ℝ 2 f t ∧ |iteratedDeriv 2 f t| ≤ 2 * ∑ i, A i := by
  let L := fun i (s : ℝ) => if q i then g i ((1-s) • η) else 0; let G := fun i (s : ℝ) => g i (η - s • u)
  have hL := ray_sum L t A (by
    intro i; by_cases hi : q i
    · have h := hl i hi; simp only [L,hi,ite_true,sub_smul,one_smul] at h ⊢; obtain ⟨hs,he⟩ := ray_hessian (x:=η) (u:=η) (t:=t) h.1; exact ⟨hs,he.symm ▸ h.2⟩
    simp only [L,hi,ite_false]; exact ⟨contDiffAt_const,by simpa using (abs_nonneg _).trans (hr i).2⟩)
  have hG := ray_sum G t A (by
    intro i; obtain ⟨hs,he⟩ := ray_hessian (x:=η) (u:=u) (t:=t) (hr i).1
    exact ⟨hs,he.symm ▸ (hr i).2⟩)
  have h₀ : ContDiffAt ℝ 2 (fun _ : ℝ => ∑ i, g i 0) t := contDiffAt_const; refine ⟨hL.1.sub (hG.1.sub h₀),show |iteratedDeriv 2 (fun s => (∑ i, L i s) - ((∑ i, G i s) - ∑ i, g i 0)) t| ≤ _ from ?_⟩; rw [iteratedDeriv_fun_sub (n:=2) hL.1 (hG.1.sub h₀),iteratedDeriv_fun_sub (n:=2) hG.1 h₀, iteratedDeriv_const,ite_eq_right (by decide : (2:ℕ) ≠ 0),sub_zero,two_mul]; exact (abs_sub _ _).trans (add_le_add hL.2 hG.2)
