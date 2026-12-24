import YangMills.Polymers.Chains.SecondDifferencesAsLimits
namespace YangMills.Construction
theorem MomentMethod.sum_basis_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι] (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
    (u w : ι → ℝ) : ∑ i, ∑ j, u i * B (Pi.single i 1) (Pi.single j 1) * w j = B u w := by
  have hexp (u : ι → ℝ) : u = ∑ i, u i • (Pi.single i (1 : ℝ) : ι → ℝ) := funext fun x => by
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = B (∑ i, u i • (Pi.single i (1 : ℝ) : ι → ℝ)) (∑ i, w i • (Pi.single i (1 : ℝ) : ι → ℝ)) := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_comm, mul_left_comm]
    _ = B u w := by rw [← hexp u, ← hexp w]
namespace SecondOrder
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
noncomputable def hessianAtZero (f : E → ℝ) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) 0
theorem hessianAtZero_comm {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p q : E) :
    hessianAtZero f p q = hessianAtZero f q p :=
  (hf.isSymmSndFDerivAt (by simp)).eq p q
theorem hessianAtZero_comp_clm {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (ι : E' →L[ℝ] E) (u v : E') :
    hessianAtZero (fun x => f (ι x)) u v = hessianAtZero f (ι u) (ι v) := by
  simpa [hessianAtZero, Function.comp_def] using (LineCalculus.second_fderiv_comp_clm (g := f) ι (x := 0) (by simpa using hf) u v)
theorem contDiffAt_along_line {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : E) :
    ContDiffAt ℝ 2 (fun τ : ℝ => f (τ • p)) 0 := by
  exact (show ContDiffAt ℝ 2 f ((0 : ℝ) • p) by simpa using hf).comp (0 : ℝ) (by fun_prop)
theorem deriv_deriv_along_line {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : E) :
    deriv (deriv fun τ : ℝ => f (τ • p)) 0 = hessianAtZero f p p := by
  simpa [hessianAtZero] using (LineCalculus.second_deriv_along_line (d := p) hf)
theorem deriv_deriv_along_curve {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hz : fderiv ℝ f 0 = 0) {γ : ℝ → E}
    (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) :
    deriv (deriv fun τ => f (γ τ)) 0 = hessianAtZero f (deriv γ 0) (deriv γ 0) := by
  simpa [hessianAtZero, hz, Function.comp_def] using LineCalculus.second_deriv_comp_curve hf hγ h0
theorem mixed_deriv_eq_hessianAtZero {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p q : E) :
    deriv (fun s : ℝ => deriv (fun s' : ℝ => f (s • p + s' • q)) 0) 0 = hessianAtZero f p q :=
  (Calculus.hasDerivAt_iterated_directional hf p q).deriv
structure SecondJet (g : ℝ → ℝ) (v0 v1 v2 : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 g 0
  value : g 0 = v0
  firstDeriv : deriv g 0 = v1
  secondDeriv : deriv (deriv g) 0 = v2
theorem SecondJet.of_contDiffAt {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    SecondJet g (g 0) (deriv g 0) (deriv (deriv g) 0) := ⟨hg, rfl, rfl, rfl⟩
theorem SecondJet.add {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2)
    (H : SecondJet h b0 b1 b2) : SecondJet (fun τ => g τ + h τ) (a0 + b0) (a1 + b1) (a2 + b2) := by
  refine ⟨G.contDiffAt.add H.contDiffAt, by simp [G.value, H.value], ?_, ?_⟩
  · rw [deriv_fun_add (G.contDiffAt.differentiableAt (by norm_num))
      (H.contDiffAt.differentiableAt (by norm_num)), G.firstDeriv, H.firstDeriv]
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero, G.secondDeriv, H.secondDeriv] using
      iteratedDeriv_fun_add (n := 2) G.contDiffAt H.contDiffAt
theorem SecondJet.mul {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2) (H : SecondJet h b0 b1 b2) :
    SecondJet (fun τ => g τ * h τ) (a0 * b0) (a1 * b0 + a0 * b1) (a2 * b0 + 2 * a1 * b1 + a0 * b2) := by
  refine ⟨G.contDiffAt.mul H.contDiffAt, by simp [G.value, H.value], ?_, ?_⟩
  · rw [deriv_fun_mul (G.contDiffAt.differentiableAt (by norm_num))
      (H.contDiffAt.differentiableAt (by norm_num)), G.firstDeriv, H.firstDeriv, G.value, H.value]
  · have h2 := iteratedDeriv_fun_mul (n := 2) G.contDiffAt H.contDiffAt
    norm_num [Finset.sum_range_succ, iteratedDeriv_succ, G.value, H.value, G.firstDeriv, H.firstDeriv,
      G.secondDeriv, H.secondDeriv] at h2
    rw [h2]; ring
theorem SecondJet.const (c : ℝ) : SecondJet (fun _ => c) c 0 0 := ⟨contDiffAt_const, rfl, by simp, by simp [deriv_const']⟩
theorem SecondJet.const_mul {g : ℝ → ℝ} {a0 a1 a2 : ℝ} (c : ℝ) (G : SecondJet g a0 a1 a2) :
    SecondJet (fun τ => c * g τ) (c * a0) (c * a1) (c * a2) := by simpa using (SecondJet.const c).mul G
theorem SecondJet.sub {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2)
    (H : SecondJet h b0 b1 b2) : SecondJet (fun τ => g τ - h τ) (a0 - b0) (a1 - b1) (a2 - b2) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using G.add (H.const_mul (-1))
theorem SecondJet.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a0 a1 a2 : ι → ℝ} (G : ∀ i ∈ s, SecondJet (g i)
    (a0 i) (a1 i) (a2 i)) : SecondJet (fun τ => ∑ i ∈ s, g i τ) (∑ i ∈ s, a0 i) (∑ i ∈ s, a1 i) (∑ i ∈ s, a2 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SecondJet.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (G i (Finset.mem_insert_self i s)).add (ih fun j hj => G j (Finset.mem_insert_of_mem hj))
theorem SecondJet.cos_mul (p : ℝ) : SecondJet (fun τ => Real.cos (τ * p)) 1 0 (-p ^ 2) := by
  have d : deriv (fun τ => Real.cos (τ * p)) = fun τ => -Real.sin (τ * p) * p := funext fun τ => by simp
  refine ⟨by fun_prop, by simp, by simp, ?_⟩
  rw [d]; simp [sq]
theorem SecondJet.sin_mul (p : ℝ) : SecondJet (fun τ => Real.sin (τ * p)) 0 p 0 := by
  have d : deriv (fun τ => Real.sin (τ * p)) = fun τ => Real.cos (τ * p) * p := funext fun τ => by simp
  refine ⟨by fun_prop, by simp, by simp, ?_⟩
  rw [d]; simp
theorem SecondJet.sqrt {N : ℝ → ℝ} {n2 : ℝ} (G : SecondJet N 1 0 n2) (hN : ∀ τ, 0 ≤ N τ) :
    SecondJet (fun τ => Real.sqrt (N τ)) 1 0 (n2 / 2) := by
  have hr := G.contDiffAt.sqrt (by simp [G.value])
  have h0 : Real.sqrt (N 0) = 1 := by rw [G.value, Real.sqrt_one]
  have J := SecondJet.of_contDiffAt hr; have M := J.mul J
  have e : (fun τ => Real.sqrt (N τ) * Real.sqrt (N τ)) = N := funext fun τ => Real.mul_self_sqrt (hN τ)
  rw [e] at M; have h1 := M.firstDeriv; rw [G.firstDeriv, h0] at h1
  have d : deriv (fun τ => Real.sqrt (N τ)) 0 = 0 := by linarith
  refine ⟨hr, h0, d, ?_⟩
  have h2 := M.secondDeriv; rw [G.secondDeriv, h0, d] at h2; linarith
theorem SecondJet.rotationFit {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (b : ℝ) (hw : ∑ k ∈ s, w k = 1) :
    SecondJet (fun τ => Real.sqrt ((∑ k ∈ s, w k * Real.cos (τ * p k)) ^ 2 + (∑ k ∈ s, w k * Real.sin (τ * p k)) ^ 2) -
      ((∑ k ∈ s, w k * Real.cos (τ * p k)) * Real.cos (τ * b) +
        (∑ k ∈ s, w k * Real.sin (τ * p k)) * Real.sin (τ * b))) 0 0
      ((∑ k ∈ s, w k * p k - b) ^ 2) := by
  have C := SecondJet.sum s (g := fun k τ => w k * Real.cos (τ * p k)) (a0 := fun k => w k * 1)
    (a1 := fun k => w k * 0) (a2 := fun k => w k * (-p k ^ 2)) fun k _ => (SecondJet.cos_mul (p k)).const_mul (w k)
  have S := SecondJet.sum s (g := fun k τ => w k * Real.sin (τ * p k)) (a0 := fun k => w k * 0)
    (a1 := fun k => w k * p k) (a2 := fun k => w k * 0) fun k _ => (SecondJet.sin_mul (p k)).const_mul (w k)
  simp only [mul_one, mul_zero, Finset.sum_const_zero, hw] at C S; have N := (C.mul C).add (S.mul S)
  simp only [one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero] at N
  have R := N.sqrt fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have P := (C.mul (SecondJet.cos_mul b)).add (S.mul (SecondJet.sin_mul b)); simp only [sq]
  convert R.sub P using 1 <;> ring
end SecondOrder
end YangMills.Construction
