import Solution.GaugeGroups.ColourAlgebra
open Filter  open scoped Topology RealInnerProductSpace  noncomputable section  namespace YangMills.GaugeGroups  namespace OneColour  section Jets  variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
structure HasJet (f : ℝ → E) (a b c : E) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f 0
  apply_zero : f 0 = a
  deriv_zero : deriv f 0 = b
  deriv_deriv_zero : deriv (deriv f) 0 = c
theorem eventually_hasDerivAt_of_contDiffAt {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) : ∀ᶠ s in 𝓝 0, HasDerivAt f (deriv f s) s :=
  (hf.eventually (by simp)).mono fun _ hs => (hs.differentiableAt (by simp)).hasDerivAt
theorem hasDerivAt_deriv_of_contDiffAt {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (le_of_eq one_add_one_eq_two); exact ((show ContDiffAt ℝ 1 (fun t => fderiv ℝ f t 1) 0 from h1.clm_apply contDiffAt_const).differentiableAt (by simp)).hasDerivAt
namespace HasJet
theorem of_hasDerivAt {f g : ℝ → E} {a b c : E} (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 = a) (hg : ∀ᶠ s in 𝓝 0, HasDerivAt f (g s) s) (hb : g 0 = b) (hc : HasDerivAt g c 0) : HasJet f a b c := by have h : deriv f =ᶠ[𝓝 0] g := hg.mono fun _ hs => hs.deriv; refine ⟨hf, h0, by rw [h.self_of_nhds, hb], ?_⟩; · rw [h.deriv_eq, hc.deriv]
variable {f : ℝ → E} {a b c : E}
theorem eventually (h : HasJet f a b c) : ∀ᶠ s in 𝓝 0, HasDerivAt f (deriv f s) s := eventually_hasDerivAt_of_contDiffAt h.contDiffAt
theorem hasDerivAt (h : HasJet f a b c) : HasDerivAt f b 0 := by rw [← h.deriv_zero]; exact h.eventually.self_of_nhds
theorem hasDerivAt_deriv (h : HasJet f a b c) : HasDerivAt (deriv f) c 0 := by rw [← h.deriv_deriv_zero]; exact hasDerivAt_deriv_of_contDiffAt h.contDiffAt
theorem of_eq {a' b' c' : E} (h : HasJet f a b c) (ha : a = a') (hb : b = b') (hc : c = c') : HasJet f a' b' c' := by subst ha hb hc; exact h
theorem congr {g : ℝ → E} (h : HasJet f a b c) (hg : g =ᶠ[𝓝 0] f) : HasJet g a b c := by have h1 : deriv g =ᶠ[𝓝 0] deriv f := (Filter.Eventually.eventually_nhds hg).mono fun _ hs => Filter.EventuallyEq.deriv_eq hs; refine ⟨h.contDiffAt.congr_of_eventuallyEq hg, by rw [hg.self_of_nhds]; exact h.apply_zero, ?_, ?_⟩; · { rw [h1.self_of_nhds]; exact h.deriv_zero }; · { rw [h1.deriv_eq]; exact h.deriv_deriv_zero }
theorem const (a : E) : HasJet (fun _ => a) a 0 0 := of_hasDerivAt (g := fun _ => 0) contDiffAt_const rfl (Eventually.of_forall fun s => hasDerivAt_const s a) rfl (hasDerivAt_const 0 0)
theorem clm (T : E →L[ℝ] F) (h : HasJet f a b c) : HasJet (fun s => T (f s)) (T a) (T b) (T c) := of_hasDerivAt (g := fun s => T (deriv f s)) (T.contDiff.contDiffAt.comp 0 h.contDiffAt) (by rw [h.apply_zero]) (by filter_upwards [h.eventually] with s hs using T.hasFDerivAt.comp_hasDerivAt s hs) (by simp only [h.deriv_zero]) (T.hasFDerivAt.comp_hasDerivAt 0 h.hasDerivAt_deriv)
theorem bilinear (B : E →L[ℝ] F →L[ℝ] H) {g : ℝ → F} {a' b' c' : F} (hf : HasJet f a b c) (hg : HasJet g a' b' c') : HasJet (fun s => B (f s) (g s)) (B a a') (B b a' + B a b') (B c a' + (2 : ℝ) • B b b' + B a c') := by refine of_hasDerivAt (g := fun s => B (f s) (deriv g s) + B (deriv f s) (g s)) ((B.contDiff.contDiffAt.comp 0 hf.contDiffAt).clm_apply hg.contDiffAt) ?_ ?_ ?_ ?_; · { rw [hf.apply_zero, hg.apply_zero] }; · { filter_upwards [hf.eventually, hg.eventually] with s h1 h2 using B.hasDerivAt_of_bilinear (fun _ => h1) (fun _ => h2) }; · { rw [hf.apply_zero, hg.apply_zero, hf.deriv_zero, hg.deriv_zero, add_comm] }; · { have h1 := B.hasDerivAt_of_bilinear (u := f) (v := deriv g) (fun _ => hf.hasDerivAt) (fun _ => hg.hasDerivAt_deriv); refine (h1.add (B.hasDerivAt_of_bilinear (u := deriv f) (v := g) (fun _ => hf.hasDerivAt_deriv) (fun _ => hg.hasDerivAt))).congr_deriv ?_; rw [hf.apply_zero, hg.apply_zero, hf.deriv_zero, hg.deriv_zero, two_smul]; abel }
theorem add {g : ℝ → E} {a' b' c' : E} (hf : HasJet f a b c) (hg : HasJet g a' b' c') : HasJet (fun s => f s + g s) (a + a') (b + b') (c + c') := by refine of_hasDerivAt (g := fun s => deriv f s + deriv g s) (hf.contDiffAt.add hg.contDiffAt) (by rw [hf.apply_zero, hg.apply_zero]) ?_ (by rw [hf.deriv_zero, hg.deriv_zero]) (hf.hasDerivAt_deriv.add hg.hasDerivAt_deriv); filter_upwards [hf.eventually, hg.eventually] with s h1 h2 using h1.add h2
theorem smul (r : ℝ) (h : HasJet f a b c) : HasJet (fun s => r • f s) (r • a) (r • b) (r • c) := by refine of_hasDerivAt (g := fun s => r • deriv f s) (h.contDiffAt.const_smul r) (by rw [h.apply_zero]) ?_ (by rw [h.deriv_zero]) (h.hasDerivAt_deriv.const_smul r); filter_upwards [h.eventually] with s hs using hs.const_smul r
theorem neg (h : HasJet f a b c) : HasJet (fun s => -f s) (-a) (-b) (-c) := by have h' := h.smul (-1); simp only [neg_one_smul] at h'; exact h'
theorem sub {g : ℝ → E} {a' b' c' : E} (hf : HasJet f a b c) (hg : HasJet g a' b' c') : HasJet (fun s => f s - g s) (a - a') (b - b') (c - c') := by have h := hf.add hg.neg; simp only [← sub_eq_add_neg] at h; exact h
theorem sum {κ : Type*} (t : Finset κ) {f : κ → ℝ → E} {a b c : κ → E} (h : ∀ k ∈ t, HasJet (f k) (a k) (b k) (c k)) : HasJet (fun s => ∑ k ∈ t, f k s) (∑ k ∈ t, a k) (∑ k ∈ t, b k) (∑ k ∈ t, c k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using HasJet.const (0 : E)
  | insert k t hk ih => simp only [Finset.sum_insert hk]; exact (h k (Finset.mem_insert_self k t)).add (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))
end HasJet  end Jets  variable [GaugeGroup]  open GaugeGroup
def mulCLM : Mat →L[ℝ] Mat →L[ℝ] Mat := LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap : (Mat →ₗ[ℝ] Mat) ≃ₗ[ℝ] Mat →L[ℝ] Mat).toLinearMap ∘ₗ LinearMap.mul ℝ Mat)
@[simp] theorem mulCLM_apply (A B : Mat) : mulCLM A B = A * B := rfl
def starCLM : Mat →L[ℝ] Mat := (starL' ℝ : Mat ≃L[ℝ] Mat).toContinuousLinearMap
@[simp] theorem starCLM_apply (A : Mat) : starCLM A = star A := rfl
theorem HasJet.matMul {f g : ℝ → Mat} {a b c a' b' c' : Mat} (hf : HasJet f a b c) (hg : HasJet g a' b' c') : HasJet (fun s => f s * g s) (a * a') (b * a' + a * b') (c * a' + (2 : ℝ) • (b * b') + a * c') := hf.bilinear mulCLM hg
theorem HasJet.star {f : ℝ → Mat} {a b c : Mat} (h : HasJet f a b c) : HasJet (fun s => star (f s)) (star a) (star b) (star c) := h.clm starCLM
open scoped Matrix.Norms.Operator in
def operatorEquiv : Mat ≃L[ℝ] Matrix (Fin degree) (Fin degree) ℂ := LinearEquiv.toContinuousLinearEquiv (LinearEquiv.refl ℝ _ : Mat ≃ₗ[ℝ] Matrix (Fin degree) (Fin degree) ℂ)
open scoped Matrix.Norms.Operator in
theorem hasDerivAt_exp_smul (Z : Mat) (t : ℝ) : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Z)) (NormedSpace.exp (t • Z) * Z) t := by simpa only [exp_eq_normedSpace_exp] using (show HasDerivAt (fun u : ℝ => normalizedDatum.exp (u • Z)) (normalizedDatum.exp (t • Z) * Z) t from operatorEquiv.symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) (operatorEquiv Z) t))
open scoped Matrix.Norms.Operator in
theorem contDiff_exp_mat : ContDiff ℝ 2 (NormedSpace.exp : Mat → Mat) := by
  rw [(show (NormedSpace.exp : Mat → Mat) = fun A => normalizedDatum.exp A from funext fun A => (exp_eq_normedSpace_exp A).symm)]
  exact operatorEquiv.symm.contDiff.comp ((contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).comp operatorEquiv.contDiff)
theorem hasJet_exp_smul (Z : Mat) : HasJet (fun u : ℝ => NormedSpace.exp (u • Z)) 1 Z (Z * Z) := by exact HasJet.of_hasDerivAt (g := fun u => NormedSpace.exp (u • Z) * Z) ((contDiff_exp_mat.comp (contDiff_id.smul contDiff_const)).contDiffAt) (by simp only [zero_smul, NormedSpace.exp_zero]) (Eventually.of_forall fun u => hasDerivAt_exp_smul Z u) (by simp only [zero_smul, NormedSpace.exp_zero, one_mul]) (by have h := (mulCLM.flip Z).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul Z 0); simp only [Function.comp_def, ContinuousLinearMap.flip_apply, mulCLM_apply, zero_smul, NormedSpace.exp_zero, one_mul] at h; exact h)
theorem eq_sum_lieBasis {Y : Mat} (hY : Y ∈ lieAlgebra) : Y = ∑ d, ⟪(lieBasis d : Mat), Y⟫ • (lieBasis d : Mat) := by have h := congrArg Subtype.val (lieBasis.sum_repr' ⟨Y, hY⟩); simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h; exact h.symm
theorem inner_lie_eq_sum (X : Mat) {Y : Mat} (hY : Y ∈ lieAlgebra) (c : Fin dim) : ⟪(lieBasis c : Mat), ⁅X, Y⁆⟫ = ∑ d, ⟪(lieBasis c : Mat), ⁅X, (lieBasis d : Mat)⁆⟫ * ⟪(lieBasis d : Mat), Y⟫ := by
  conv_lhs => rw [eq_sum_lieBasis hY]
  rw [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, inner_sum]; exact Finset.sum_congr rfl fun d _ => by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Ring.lie_def, real_inner_smul_right, mul_comm]
def IsOneColourJet (X : Mat) (θ : ℝ) (R : ℝ → Mat) : Prop := ∃ y ∈ lieAlgebra, HasJet R 1 (θ • X) (θ ^ 2 • (X * X) + y)
namespace IsOneColourJet  variable {X : Mat}
theorem one : IsOneColourJet X 0 fun _ => 1 := ⟨0, Submodule.zero_mem _, by simpa using HasJet.const (1 : Mat)⟩
theorem mul {θ θ' : ℝ} {R R' : ℝ → Mat} (hR : IsOneColourJet X θ R) (hR' : IsOneColourJet X θ' R') : IsOneColourJet X (θ + θ') fun s => R s * R' s := by
  obtain ⟨⟨y, hy, h⟩, ⟨y', hy', h'⟩⟩ := hR, hR'; refine ⟨y + y', Submodule.add_mem _ hy hy', (h.matMul h').of_eq (mul_one 1) (by rw [mul_one, one_mul, add_smul]) ?_⟩
  · simp only [mul_one, one_mul, smul_mul_smul_comm, smul_smul]
    module
theorem star (hX : X ∈ lieAlgebra) {θ : ℝ} {R : ℝ → Mat} (hR : IsOneColourJet X θ R) : IsOneColourJet X (-θ) fun s => star (R s) := by obtain ⟨y, hy, h⟩ := hR; exact ⟨-y, Submodule.neg_mem _ hy, h.star.of_eq (by simp) (by rw [star_smul, star_trivial θ, star_eq_neg_of_mem_lieAlgebra hX, smul_neg, neg_smul]) (by rw [star_add, star_smul, star_trivial (θ ^ 2), star_mul, star_eq_neg_of_mem_lieAlgebra hX, star_eq_neg_of_mem_lieAlgebra hy, neg_mul_neg, neg_sq])⟩
end IsOneColourJet
theorem hasJet_conj {X y Z : Mat} (hX : X ∈ lieAlgebra) (hy : y ∈ lieAlgebra) {θ : ℝ} {R : ℝ → Mat} (hR : HasJet R 1 (θ • X) (θ ^ 2 • (X * X) + y)) : HasJet (fun s => R s * Z * star (R s)) Z (θ • ⁅X, Z⁆) (θ ^ 2 • ⁅X, ⁅X, Z⁆⁆ + ⁅y, Z⁆) := by
  have hXs := star_eq_neg_of_mem_lieAlgebra hX; have k := (hR.matMul (HasJet.const Z)).matMul hR.star; simp only [star_one, star_add, star_smul, star_trivial, star_mul, hXs, (star_eq_neg_of_mem_lieAlgebra hy), neg_mul_neg, mul_one, one_mul, mul_zero, add_zero, smul_zero] at k; refine k.of_eq rfl ?_ ?_
  · simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, mul_neg, smul_neg, neg_mul, smul_sub]
    module
  · simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul, smul_neg, smul_add, smul_sub, smul_smul, mul_assoc, neg_neg]
    module
