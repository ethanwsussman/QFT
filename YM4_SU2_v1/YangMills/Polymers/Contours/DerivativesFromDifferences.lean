import YangMills.Foundations.LinearAlgebra.BoundsFromTheUnitSphere
import YangMills.Polymers.Frames.SmoothNearACompactSetProof
namespace YangMills.Construction.LineCalculus
open scoped Quaternion Topology
open Filter
section AffineLines
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
theorem hasDerivAt_affineLine (x d : E) (t : 𝕜) : HasDerivAt (fun s : 𝕜 => x + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add x
theorem hasDerivAt_comp_add_smul_zero {f : E → F} {x d : E} (hf : DifferentiableAt 𝕜 f x) :
    HasDerivAt (fun s : 𝕜 => f (x + s • d)) (fderiv 𝕜 f x d) 0 := hf.hasFDerivAt.hasLineDerivAt d
end AffineLines

theorem finOne_single_eq_const {A : Type*} [Zero A] (v : A) : (Pi.single (0 : Fin 1) v : Fin 1 → A) = fun _ => v :=
  funext fun i => by rw [Subsingleton.elim i (0 : Fin 1), Pi.single_eq_same]

theorem hasDerivAt_finOneLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 1 → ℝ) → E} (hf : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun t : ℝ => f (fun _ => t)) (iteratedFDeriv ℝ 1 f 0 fun i => Pi.single i 1) 0 := by
  rw [iteratedFDeriv_one_apply, finOne_single_eq_const]
  exact hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 fun _ => hasDerivAt_id 0)
section AlongLines
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem update_coord_add_smul {ι : Type*} [DecidableEq ι] {β : Type*} [AddCommGroup β] [Module ℝ β] (η : ι → β)
    (b : ι) (X : β) (τ : ℝ) : Function.update η b (η b + τ • X) = η + τ • (Pi.single b X : ι → β) := funext fun b' => by
  rcases (open Classical in Decidable.em (b' = b)) with rfl | h
  · simp
  · simp [h]
theorem hasDerivAt_comp_affineLine {f : E → F} {x d : E} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • d)) :
    HasDerivAt (fun s : ℝ => f (x + s • d)) (fderiv ℝ f (x + t • d) d) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineLine x d t)
theorem eventually_differentiable {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have hf1 : ContDiffAt ℝ 1 f x := hf.of_le (by norm_num)
  filter_upwards [hf1.eventually (by norm_num)] with y hy using hy.differentiableAt (by norm_num)
theorem eventually_along_affineLine {P : E → Prop} {x d : E} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), P (x + t • d) := by
  suffices htend : Filter.Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) from htend.eventually hP
  · simpa using (show Continuous fun t : ℝ => x + t • d by fun_prop).tendsto 0
theorem hasFDerivAt_fderiv_of_contDiffAt_two {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := by
  exact ((show ContDiffAt ℝ 1 (fderiv ℝ f) x from hf.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
theorem hasDerivAt_fderiv_apply_along_line {f : E → F} {x d e : E} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • d) e) (fderiv ℝ (fderiv ℝ f) x d e) 0 := by
  have h := hasDerivAt_comp_add_smul_zero (d := d) (hasFDerivAt_fderiv_of_contDiffAt_two hf).differentiableAt
  exact h.clm_apply (hasDerivAt_const 0 e) |>.congr_deriv (by simp)
theorem second_deriv_along_line {f : E → F} {x d : E} (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv fun t : ℝ => f (x + t • d)) 0 = fderiv ℝ (fderiv ℝ f) x d d := by
  refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_fderiv_apply_along_line hf) ?_).deriv
  filter_upwards [eventually_along_affineLine (d := d) (eventually_differentiable hf)]
    with t ht using (hasDerivAt_comp_affineLine ht).deriv
theorem deriv_along_line {f : E → F} {x d : E} (hf : DifferentiableAt ℝ f x) :
    deriv (fun t : ℝ => f (x + t • d)) 0 = fderiv ℝ f x d := (hasDerivAt_comp_add_smul_zero hf).deriv
end AlongLines
section Compositions
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem fderiv_of_eventuallyEq_comp {f : E → G} {g : F → G} {h : E → F} {x : E}
    (hfg : f =ᶠ[𝓝 x] g ∘ h) (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x) :
    fderiv ℝ f x = (fderiv ℝ g (h x)).comp (fderiv ℝ h x) := by rw [hfg.fderiv_eq]; exact fderiv_comp x hg hh
theorem second_fderiv_of_eventuallyEq_comp {f : E → G} {g : F → G} {h : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g ∘ h)
    (hg : ContDiffAt ℝ 2 g (h x)) (hh : ContDiffAt ℝ 2 h x) (d e : E) : fderiv ℝ (fderiv ℝ f) x d e = fderiv ℝ
    (fderiv ℝ g) (h x) (fderiv ℝ h x d) (fderiv ℝ h x e) + fderiv ℝ g (h x) (fderiv ℝ (fderiv ℝ h) x d e) := by
  have hD : fderiv ℝ f =ᶠ[𝓝 x] fun y => ((fderiv ℝ g ∘ h) y).comp (fderiv ℝ h y) := by
    filter_upwards [hh.continuousAt.eventually (eventually_differentiable hg),
      eventually_differentiable hh, hfg.eventually_nhds]
      with y h1 h2 h3 using fderiv_of_eventuallyEq_comp h3 h1 h2
  have h1 := (hasFDerivAt_fderiv_of_contDiffAt_two hg).comp x (hh.differentiableAt (by norm_num)).hasFDerivAt
  rw [hD.fderiv_eq, (h1.clm_comp (hasFDerivAt_fderiv_of_contDiffAt_two hh)).fderiv]; simp [add_comm]
theorem second_fderiv_comp_affine {g : F → G} (p : F) (A : E →L[ℝ] F) {x : E} (hg : ContDiffAt ℝ 2 g (p + A x))
    (u v : E) : fderiv ℝ (fderiv ℝ fun y => g (p + A y)) x u v = fderiv ℝ (fderiv ℝ g) (p + A x) (A u) (A v) := by
  let h := fun y : E => p + A y
  have hd : fderiv ℝ h = fun _ => A := funext fun y => (A.hasFDerivAt.const_add p).fderiv
  have hc : ContDiffAt ℝ 2 h x := contDiffAt_const.add A.contDiff.contDiffAt
  simpa [hd, h, Function.comp_def] using (second_fderiv_of_eventuallyEq_comp (f := g ∘ h) (g := g) (h := h)
    Filter.EventuallyEq.rfl hg hc u v)
theorem second_fderiv_comp_clm {g : F → G} (A : E →L[ℝ] F) {x : E} (hg : ContDiffAt ℝ 2 g (A x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ A)) x u v = fderiv ℝ (fderiv ℝ g) (A x) (A u) (A v) := by
  simpa [Function.comp_def] using (second_fderiv_comp_affine (g := g) 0 A (x := x) (by simpa using hg) u v)
theorem second_fderiv_apply_const {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := by
  have hd := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x (hasFDerivAt_fderiv_of_contDiffAt_two hg)
  exact congrArg (fun T : E →L[ℝ] F => T u) hd.fderiv
theorem second_deriv_comp_curve {G : E → F} {x : E} (hG : ContDiffAt ℝ 2 G x)
    {h : ℝ → E} (hh : ContDiffAt ℝ 2 h 0) (hx : h 0 = x) : deriv (deriv (G ∘ h)) 0 =
      fderiv ℝ (fderiv ℝ G) x (deriv h 0) (deriv h 0) + fderiv ℝ G x (deriv (deriv h) 0) := by
  subst x; have h1 := eventually_differentiable hh
  have h2 := (hh.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev := hh.continuousAt.eventually (eventually_differentiable hG)
  have hd := (hasFDerivAt_fderiv_of_contDiffAt_two hG).comp_hasDerivAt 0 h1.self_of_nhds.hasDerivAt
  refine HasDerivAt.deriv ((hd.clm_apply h2.hasDerivAt).congr_of_eventuallyEq ?_)
  filter_upwards [hev, h1] with t ht hu using (ht.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
end Compositions

/-- Joint regularity on a compact set bounds derivatives in the second variable,
including when the parameter ranges over a non-open subset. -/
theorem exists_bound_partial_derivatives {P E G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : P → E → G)
    {K : Set (P × E)} (hc : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 3 (Function.uncurry f) z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (f z.1) z.2‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := ScaleDerivatives.exists_bound_on_affine_slices (n := 3) (G := E) hc hf
  refine ⟨C, hC, fun z hz i hi => ?_⟩
  exact h ((ContinuousAffineMap.const ℝ E z.1).prod (ContinuousAffineMap.id ℝ E))
    z.2 hz (ContinuousLinearMap.norm_inr_le_one ℝ _ _) i (by omega)

theorem directions_of_iteratedFDeriv_bound {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {C : ℝ} (h : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f 0‖ ≤ C) :
    (∀ u, ‖fderiv ℝ f 0 u‖ ≤ C * ‖u‖) ∧ ∀ u v, ‖fderiv ℝ (fderiv ℝ f) 0 u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  have h₁ := h 1 (by norm_num); have h₂ := h 2 le_rfl
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h₂
  exact ⟨(fderiv ℝ f 0).le_of_opNorm_le h₁, fun u =>
    (fderiv ℝ (fderiv ℝ f) 0 u).le_of_opNorm_le ((fderiv ℝ (fderiv ℝ f) 0).le_of_opNorm_le h₂ u)⟩

end YangMills.Construction.LineCalculus

namespace YangMills.Construction.UnitSphereBounds
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]
theorem abs_bilinear_single_le (H : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℝ) (b b' : ι) {M : ℝ}
    (hM : ∀ u u' : V, ‖u‖ = 1 → ‖u'‖ = 1 → |H (Pi.single b u) (Pi.single b' u')| ≤ M) (x y : V) :
    |H (Pi.single b x) (Pi.single b' y)| ≤ M * ‖x‖ * ‖y‖ := by
  exact UnitSphereBounds.norm_le_two (g := fun x y => H (Pi.single b x) (Pi.single b' y))
    (fun _ _ _ => by simp only [Pi.single_smul, map_smul, _root_.smul_apply])
    (fun _ _ _ => by simp only [Pi.single_smul, map_smul]) hM x y
theorem abs_linear_single_le (H : (ι → V) →L[ℝ] ℝ) (b : ι) {M : ℝ}
    (hM : ∀ u : V, ‖u‖ = 1 → |H (Pi.single b u)| ≤ M) (x : V) : |H (Pi.single b x)| ≤ M * ‖x‖ := by
  exact UnitSphereBounds.norm_le (g := fun x => H (Pi.single b x))
    (fun _ _ => by simp only [Pi.single_smul, map_smul]) hM x
theorem bilinear_eq_sum_single (H : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℝ) (x y : ι → V) :
    H x y = ∑ b, ∑ b', H (Pi.single b (x b)) (Pi.single b' (y b')) := by
  conv_lhs => rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y]
  simp only [map_sum, _root_.sum_apply]; exact Finset.sum_comm
end YangMills.Construction.UnitSphereBounds
namespace YangMills.Construction.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiffAt_of_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {p : E} {k : WithTop ℕ∞} (h : ContDiffAt ℝ k (fun v => g (p + v)) 0) : ContDiffAt ℝ k g p := by
  have h2 : ContDiffAt ℝ k (fun v => g (p + v)) (p - p) := by simpa using h
  simpa [Function.comp_def] using
    ContDiffAt.comp (f := fun y : E => y - p) p h2 (contDiffAt_id.sub contDiffAt_const)

open Set

private theorem slope_attained {h : ℝ} (hh : 0 < h) {f d : ℝ → ℝ}
    (hd : ∀ x ∈ Icc 0 h, HasDerivAt f (d x) x) : ∃ x ∈ Ioo 0 h, d x = (f h - f 0) / h := by
  simpa only [sub_zero] using exists_hasDerivAt_eq_slope f d hh (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))

private theorem increment_le {x h M : ℝ} (hx : x ∈ Ioo 0 h) {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 h, HasDerivAt f (d t) t) (hb : ∀ t ∈ Icc 0 h, |d t| ≤ M) : |f x - f 0| ≤ M * h := by
  have sub : Icc 0 x ⊆ Icc (0 : ℝ) h := Icc_subset_Icc_right hx.2.le
  obtain ⟨t, ht, he⟩ := slope_attained hx.1 fun t ht => hd t (sub ht)
  rw [← (eq_div_iff hx.1.ne').mp he, abs_mul, abs_of_pos hx.1]
  exact mul_le_mul (hb t (sub (Ioo_subset_Icc_self ht))) hx.2.le hx.1.le
    ((abs_nonneg _).trans (hb x (Ioo_subset_Icc_self hx)))

theorem abs_mixed_fderiv_le_of_mixed_difference {G : E → ℝ} {u v : E} {h M e : ℝ} (hh : 0 < h)
    (hC : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → ContDiffAt ℝ 3 G (s • u + t • v))
    (h3u : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → |fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (s • u + t • v) u v u| ≤ M)
    (h3v : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → |fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (s • u + t • v) v v u| ≤ M)
    (hd : |G (h • u + h • v) - G (h • u) - G (h • v) + G 0| ≤ e) :
    |fderiv ℝ (fderiv ℝ G) 0 v u| ≤ e / h ^ 2 + 2 * M * h := by
  let p (s t : ℝ) := s • u + t • v
  let D (s t : ℝ) := fderiv ℝ G (p s t) u
  let T (s t : ℝ) := fderiv ℝ (fderiv ℝ G) (p s t) v u
  let H (s t : ℝ) (w : E) := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (p s t) w v u
  have left (s t : ℝ) : HasDerivAt (fun x => p x t) u s := by
    simpa [p] using ((hasDerivAt_id s).smul_const u).add_const (t • v)
  have right (s t : ℝ) : HasDerivAt (p s) v t := LineCalculus.hasDerivAt_affineLine (s • u) v t
  have hc (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) : ContDiffAt ℝ 3 G (p s t) := hC s t hs.1 hs.2 ht.1 ht.2
  have d₁ (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) : HasDerivAt (fun x => G (p x t)) (D s t) s :=
    ((hc s t hs ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (left s t)
  obtain ⟨ξ, hξ, eξ⟩ := slope_attained hh fun s hs =>
    (d₁ s h hs (right_mem_Icc.2 hh.le)).sub (d₁ s 0 hs (left_mem_Icc.2 hh.le))
  have hx := Ioo_subset_Icc_self hξ
  have d₂ (t) (ht : t ∈ Icc 0 h) : HasDerivAt (D ξ) (T ξ t) t := by
    have hd := ((hc ξ t hx ht).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t (right ξ t))
  obtain ⟨ζ, hζ, eζ⟩ := slope_attained hh d₂
  have estimate : |T ξ ζ| ≤ e / h ^ 2 := by
    simp only [Pi.sub_apply, p, zero_smul, zero_add, add_zero] at eξ
    rw [eζ, eξ, div_div, ← sq, abs_div, abs_of_pos (sq_pos_of_pos hh)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    rwa [show G (h • u + h • v) - G (h • u) - (G (h • v) - G 0) =
        G (h • u + h • v) - G (h • u) - G (h • v) + G 0 by ring]
  have d₃ (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) {f : ℝ → E} {w : E} {x : ℝ} (hf : HasDerivAt f w x)
    (he : f x = p s t) : HasDerivAt (fun y => fderiv ℝ (fderiv ℝ G) (f y) v u) (H s t w) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ G)) (f x) := by
      rw [he]
      exact (((hc s t hs ht).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by norm_num)
    have hT := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (f x))).clm_apply (hasFDerivAt_const u (f x))
    exact (hT.comp_hasDerivAt x hf).congr_deriv (by simp [H, he])
  have hv := increment_le hζ (f := T ξ) (d := fun t => H ξ t v) (fun t ht => d₃ ξ t hx ht (right ξ t) rfl)
    (fun t ht => h3v ξ t hx.1 hx.2 ht.1 ht.2)
  have hu := increment_le hξ (f := fun s => T s 0) (d := fun s => H s 0 u)
    (fun s hs => d₃ s 0 hs (left_mem_Icc.2 hh.le) (left s 0) rfl) (fun s hs => h3u s 0 hs.1 hs.2 le_rfl hh.le)
  suffices |T 0 0| ≤ e / h ^ 2 + 2 * M * h by simpa [T, p] using this
  linarith [abs_sub_abs_le_abs_sub (T ξ 0) (T ξ ζ), abs_sub_abs_le_abs_sub (T 0 0) (T ξ 0),
    abs_sub_comm (T ξ ζ) (T ξ 0), abs_sub_comm (T ξ 0) (T 0 0)]

theorem abs_fderiv_sub_slope_le {G : E → ℝ} {x u : E} {h M : ℝ} (hh : 0 < h)
    (hC : ∀ s ∈ Icc 0 h, ContDiffAt ℝ 2 G (x + s • u))
    (h2 : ∀ s ∈ Icc 0 h, |fderiv ℝ (fderiv ℝ G) (x + s • u) u u| ≤ M) :
    |fderiv ℝ G x u - (G (x + h • u) - G x) / h| ≤ M * h := by
  have hAd (s) (hs : s ∈ Icc 0 h) : HasDerivAt (fun t => G (x + t • u)) (fderiv ℝ G (x + s • u) u) s :=
    LineCalculus.hasDerivAt_comp_affineLine ((hC s hs).differentiableAt (by norm_num))
  obtain ⟨ξ, hξ, hξe⟩ := slope_attained hh hAd
  have hBd (s) (hs : s ∈ Icc 0 h) : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • u) u)
      (fderiv ℝ (fderiv ℝ G) (x + s • u) u u) s :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt s (LineCalculus.hasDerivAt_comp_affineLine
        (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two (hC s hs)).differentiableAt)
  have hdiff := increment_le hξ hBd h2; rwa [hξe, zero_smul, add_zero, abs_sub_comm] at hdiff
end YangMills.Construction.Calculus
