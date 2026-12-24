import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Minimizers.Chains.MixedDerivativesOfABoundedExtension
import YangMills.Foundations.Analysis.RightLimitsOfBounds
open scoped Classical
namespace YangMills.Construction.Calculus
open Filter Topology Asymptotics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem taylor_two_of_deriv {k k' : ℝ → E} {c : E} (hk : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt k (k' t) t)
    (hc : HasDerivAt k' c 0) : (fun t : ℝ => k t - t • k' 0 - (t ^ 2 / 2) • c - k 0) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hk
  have hmem : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hn := Metric.isOpen_ball.nhdsWithin_eq hmem
  have hder (t) (ht : t ∈ Metric.ball (0 : ℝ) δ) :
      HasDerivAt (fun t : ℝ => k t - t • k' 0 - (t ^ 2 / 2) • c) (k' t - k' 0 - t • c) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • k' 0) (k' 0) t := by simpa using (hasDerivAt_id t).smul_const (k' 0)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
    exact ((hball t ht).sub h1).sub (h2.smul_const c)
  have hsmall : (fun t : ℝ => k' t - k' 0 - t • c) =o[𝓝[Metric.ball (0 : ℝ) δ] 0] fun t => (t - 0) ^ 1 := by
    simpa [hn] using hasDerivAt_iff_isLittleO.1 hc
  simpa [hn] using (convex_ball (0 : ℝ) δ).isLittleO_pow_succ_real hmem
    (fun t ht => (hder t ht).hasDerivWithinAt) hsmall
theorem tendsto_div_sq_of_deriv_zero {g g' : ℝ → ℝ} {c : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (hc : HasDerivAt g' c 0) (h0 : g 0 = 0) (h1 : g' 0 = 0) :
    Tendsto (fun t => g t / t ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) := by
  have h := (taylor_two_of_deriv hg hc).tendsto_div_nhds_zero
  have hl := (h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).add (tendsto_const_nhds (x := c / 2))
  rw [zero_add] at hl; refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  dsimp; simp only [h0, h1, smul_zero, sub_zero, smul_eq_mul]
  field_simp [ht0] <;> ring
theorem hasDerivAt_fderiv_apply_smul_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → F} (hr : ContDiffAt ℝ 2 r 0) (e f : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ r (s • e) f) (fderiv ℝ (fderiv ℝ r) 0 e f) 0 := by
  simpa using (LineCalculus.hasDerivAt_fderiv_apply_along_line (d := e) (e := f) hr)
theorem tendsto_smul_line_zero (v : E) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
  simpa using (show Continuous fun t : ℝ => t • v by fun_prop).tendsto 0
theorem hasDerivAt_iterated_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (hφ : ContDiffAt ℝ 2 φ 0) (a b : E) : HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => φ (s • a + t • b)) 0)
      (fderiv ℝ (fderiv ℝ φ) 0 a b) 0 := by
  refine (hasDerivAt_fderiv_apply_smul_line hφ a b).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_smul_line_zero a).eventually (LineCalculus.eventually_differentiable hφ)] with s hs
  exact (LineCalculus.hasDerivAt_comp_add_smul_zero (d := b) hs).deriv
theorem tendsto_secondDifference_div_sq {f : ℝ × ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun ε : ℝ => (f (ε, ε) - f (ε, 0) - f (0, ε) + f (0, 0)) / ε ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (fun τ : ℝ => deriv (fun σ : ℝ => f (τ, σ)) 0) 0)) := by
  set f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderiv ℝ f with hf'
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ)) := fderiv ℝ f' with hD
  set e₁ : ℝ × ℝ := (1, 0) with he₁
  set e₂ : ℝ × ℝ := (0, 1) with he₂
  have hval : deriv (fun τ : ℝ => deriv (fun σ : ℝ => f (τ, σ)) 0) 0 = D 0 e₁ e₂ := by
    simpa [hf', hD, he₁, he₂] using (hasDerivAt_iterated_directional hf e₁ e₂).deriv
  -- Polarize the second derivative of the numerator before taking its one-variable Taylor limit.
  rw [hval, ← mul_div_cancel_left₀ (D 0 e₁ e₂) (by norm_num : (2 : ℝ) ≠ 0)]
  let slope (v : ℝ × ℝ) (t : ℝ) := f' (t • v) v
  refine (tendsto_div_sq_of_deriv_zero (c := 2 * D 0 e₁ e₂)
    (g := fun t => f (t, t) - f (t, 0) - f (0, t) + f (0, 0))
    (g' := fun t => slope (e₁ + e₂) t - slope e₁ t - slope e₂ t)
    ?_ ?_ (by simp) ?_).mono_left (nhdsGT_le_nhdsNE 0)
  · have ray (v : ℝ × ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => f (s • v)) (slope v t) t := by
      filter_upwards [(tendsto_smul_line_zero v).eventually (LineCalculus.eventually_differentiable hf)] with t ht
      have hd : HasDerivAt (fun s : ℝ => s • v) v t := by simpa using (hasDerivAt_id t).smul_const v
      exact ht.hasFDerivAt.comp_hasDerivAt t hd
    filter_upwards [ray (e₁ + e₂), ray e₁, ray e₂] with t h₁₂ h₁ h₂
    simpa [he₁, he₂] using ((h₁₂.fun_sub h₁).fun_sub h₂).add_const (f (0, 0))
  · have ray (v : ℝ × ℝ) : HasDerivAt (slope v) (D 0 v v) 0 := hasDerivAt_fderiv_apply_smul_line hf v v
    have hsym : D 0 e₂ e₁ = D 0 e₁ e₂ := (hf.isSymmSndFDerivAt (by norm_num)).eq _ _
    refine (((ray (e₁ + e₂)).sub (ray e₁)).sub (ray e₂)).congr_deriv ?_
    simp only [map_add, _root_.add_apply, hsym]; ring
  · simp [slope]
theorem tendsto_one_sub_cos_mul_div_sq (w : ℝ) :
    Tendsto (fun t : ℝ => (1 - Real.cos (t * w)) / t ^ 2) (𝓝[≠] 0) (𝓝 (w ^ 2 / 2)) := by
  refine tendsto_div_sq_of_deriv_zero (g := fun t => 1 - Real.cos (t * w))
    (g' := fun t => Real.sin (t * w) * w) (Eventually.of_forall fun t => ?_) ?_ (by simp) (by simp)
  · simpa using (((hasDerivAt_id' t).mul_const w).cos.const_sub 1)
  · simpa [sq] using (((hasDerivAt_id' (0 : ℝ)).mul_const w).sin.mul_const w)
theorem quadratic_lower_of_stationary_support (φ : ℝ → ℝ) (κ : ℝ) (hκ : 0 < κ) (h2 : ∀ t, 0 ≤ t → t ≤ 1 → κ ≤ deriv
    (deriv φ) t) (h1 : ∃ ψ : ℝ → ℝ, HasDerivAt ψ 0 0 ∧ IsLocalMin (fun t => φ t - ψ t) 0) : φ 0 + κ / 2 ≤ φ 1 := by
  obtain ⟨ψ, hψ, hmin⟩ := h1
  have hD0 : deriv φ 0 = 0 := by
    by_contra hn; have hd := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.sub hψ
    exact hn (by simpa using hmin.hasDerivAt_eq_zero hd)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : DifferentiableAt ℝ (deriv φ) t :=
    differentiableAt_of_deriv_ne_zero (hκ.trans_le (h2 t ht.1 ht.2)).ne'
  have hlower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : κ * t ≤ deriv φ t := by
    have h := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := deriv φ) (C := κ) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt)
      (fun x hx => h2 x (interior_subset hx).1 (interior_subset hx).2) 0 ⟨le_rfl, zero_le_one⟩ t ht ht.1
    linarith
  let g := fun t : ℝ => φ t - κ * t ^ 2 / 2
  have hder (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : HasDerivAt g (deriv φ t - κ * t) t := by
    have hf := differentiableAt_of_deriv_ne_zero ((mul_pos hκ ht.1).trans_le (hlower t ⟨ht.1.le, ht.2⟩)).ne'
    suffices hp : HasDerivAt (fun s : ℝ => κ * s ^ 2 / 2) (κ * t) t from hf.hasDerivAt.sub hp
    convert! ((hasDerivAt_pow 2 t).const_mul κ).div_const 2 using 1
    norm_num; ring
  have hm : MonotoneOn g (Set.Ioc 0 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun t => deriv φ t - κ * t) (convex_Ioc 0 1) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (hlower t (Set.Ioc_subset_Icc_self (interior_subset ht))))
  have hs : ContinuousAt (fun t => ψ t - ψ 0 + φ 0 + κ / 2 - κ * t ^ 2 / 2) 0 := by
    have := hψ.continuousAt; fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t - ψ 0 + φ 0 + κ / 2 - κ * t ^ 2 / 2 ≤ φ 1 := by
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), φ 0 - ψ 0 ≤ φ t - ψ t := hmin
    filter_upwards [self_mem_nhdsWithin, (hnear.and (eventually_lt_nhds one_pos)).filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    have hmono := hm (a := t) (b := 1) ⟨ht, ht'.2.le⟩ ⟨one_pos, le_rfl⟩ ht'.2.le; dsimp [g] at hmono
    linarith [ht'.1, show (1 : ℝ) ^ 2 = 1 by norm_num]
  simpa using le_of_tendsto (hs.tendsto.mono_left nhdsWithin_le_nhds) he
theorem second_deriv_nonneg_of_local_min {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hm : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f t - f 0) (deriv f t) t :=
    (LineCalculus.eventually_differentiable hf).mono fun t ht => ht.hasDerivAt.sub_const (f 0)
  have hl := tendsto_div_sq_of_deriv_zero hd
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    (sub_self (f 0)) hm.deriv_eq_zero
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t := hm
  have h2 : 0 ≤ deriv (deriv f) 0 / 2 :=
    ge_of_tendsto hl ((hp.filter_mono nhdsWithin_le_nhds).mono fun t ht => div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t))
  linarith
end YangMills.Construction.Calculus

namespace YangMills.Construction.Analytic
open Filter Topology Metric
theorem mixedDerivativeOfSecondDifferences {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (m : ℕ) (G : (Fin m → ℂ) → E) (M : ℝ) (t b a : Fin m → ℂ) (hM : 0 ≤ M) (hG : AnalyticAt ℂ G t)
    (hd : ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℂ, ‖u‖ < δ → ‖v‖ < δ → ‖G (t + u • b + v • a) -
    G (t + u • b) - G (t + v • a) + G t‖ ≤ M * ‖u‖ * ‖v‖) : ‖fderiv ℂ (fun s => fderiv ℂ G s a) t b‖ ≤ M := by
  obtain ⟨δ, hδ0, hδ⟩ := hd
  have hcont : Tendsto (fun w : ℂ => t + w • b) (𝓝 0) (𝓝 t) := by
    simpa using (show Continuous fun w : ℂ => t + w • b by fun_prop).tendsto 0
  have hsmall : ∀ᶠ w : ℂ in 𝓝 0, ‖w‖ < δ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ0] with w hw
    simpa using hw
  have hfirst : ∀ᶠ w₂ : ℂ in 𝓝 0, ‖fderiv ℂ G (t + w₂ • b) a - fderiv ℂ G t a‖ ≤ M * ‖w₂‖ := by
    filter_upwards [hcont.eventually hG.eventually_analyticAt, hsmall] with w₂ hin hw₂
    have h2 := LineCalculus.hasDerivAt_comp_add_smul_zero (d := a) hG.differentiableAt
    refine ((LineCalculus.hasDerivAt_comp_add_smul_zero (d := a) hin.differentiableAt).sub h2).le_of_lip' (by positivity) ?_
    filter_upwards [hsmall] with w₁ hw₁
    simp only [Pi.sub_apply, zero_smul, add_zero, sub_zero]; refine (le_of_eq ?_).trans (hδ w₂ w₁ hw₂ hw₁)
    congr 1; abel
  have ha : AnalyticAt ℂ (fun s => fderiv ℂ G s a) t := ((ContinuousLinearMap.apply ℂ E a).analyticAt _).comp hG.fderiv
  refine (LineCalculus.hasDerivAt_comp_add_smul_zero (d := b) ha.differentiableAt).le_of_lip' hM ?_
  filter_upwards [hfirst] with w hw
  simpa using hw

variable {k : ℕ}
theorem sum_norm_add_smul_single_le (ζ : Fin k → ℂ) (i : Fin k) (τ : ℂ) :
    ∑ l, ‖(ζ + τ • (Pi.single i 1 : Fin k → ℂ)) l‖ ≤ ∑ l, ‖ζ l‖ + ‖τ‖ := by
  have h1 (l) : ‖(ζ + τ • (Pi.single i 1 : Fin k → ℂ)) l‖ ≤ ‖ζ l‖ + (if l = i then ‖τ‖ else 0) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; refine (norm_add_le _ _).trans ?_
    split_ifs <;> simp
  exact (Finset.sum_le_sum fun l _ => h1 l).trans (by simp [Finset.sum_add_distrib])
private theorem mixedDerivative_bound {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (w : Fin m → Fin k) {g : (Fin k → ℂ) → ℂ}
    {r M : ℝ} (hr : m * ρ < r) (ha : ∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → AnalyticAt ℂ g z) (hb : ∀ z : Fin k → ℂ,
    ∑ l, ‖z l‖ < r → ‖g z‖ ≤ M) : ‖iteratedFDeriv ℂ m g 0 (fun l => Pi.single (w l) 1)‖ ≤ M / ρ ^ m := by
  induction m generalizing g r M with
  | zero => simpa using hb 0 (by simpa using hr)
  | succ m ih =>
    push_cast at hr
    let i := w (Fin.last m); let e : Fin k → ℂ := Pi.single i 1
    let L := ContinuousLinearMap.apply ℂ ℂ e
    have ha' (z : Fin k → ℂ) (hz : ∑ l, ‖z l‖ < r - ρ) :
        AnalyticAt ℂ (L ∘ fderiv ℂ g) z := (L.analyticAt _).comp (ha z (by linarith)).fderiv
    have hb' (z : Fin k → ℂ) (hz : ∑ l, ‖z l‖ < r - ρ) : ‖(L ∘ fderiv ℂ g) z‖ ≤ M / ρ := by
      have hin (t : ℂ) (ht : ‖t‖ < ρ) : ∑ l, ‖(z + t • e) l‖ < r :=
        (sum_norm_add_smul_single_le z i t).trans_lt (by linarith)
      exact CauchyEstimates.norm_fderiv_apply_le_of_affineLine (v := e) (x := z) hρ
        (fun t ht => (ha _ (hin t ht)).differentiableAt) (fun t ht => hb _ (hin t ht))
    have h := ih (Fin.init w) (by nlinarith) ha' hb'
    have h₀ : ContDiffAt ℂ m (fderiv ℂ g) 0 :=
      (ha 0 (by simp; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hρ.le])).fderiv.contDiffAt
    rw [L.iteratedFDeriv_comp_left h₀ le_rfl] at h
    rw [iteratedFDeriv_succ_apply_right]; refine h.trans (le_of_eq ?_)
    rw [pow_succ]; field_simp
theorem sum_norm_update_zero_le (ζ : Fin k → ℂ) (i : Fin k) :
    ∑ l, ‖Function.update ζ i 0 l‖ ≤ ∑ l, ‖ζ l‖ := Finset.sum_le_sum fun l _ => by
  rcases (open Classical in Decidable.em (l = i)) with rfl | hl
  · simp
  · simp [hl]
def CauchyMixedDerivativeDifferenceProperty : Prop :=
  ∀ (k m : ℕ) (w : Fin m → Fin k) (i₀ : Fin m) (g : (Fin k → ℂ) → ℂ) (h : (Fin k → ℝ) → ℝ) (r M : ℝ), 0 < r →
    (∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → AnalyticAt ℂ g z) →
    (∀ᶠ x in nhds (0 : Fin k → ℝ), g (fun l => (x l : ℂ)) = (h x : ℂ)) →
    (∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → ‖g z - g (Function.update z (w i₀) 0)‖ ≤ M) →
    |iteratedFDeriv ℝ m h 0 (fun l => Pi.single (w l) 1)| ≤ M * (((m : ℝ) + 1) / r) ^ m
theorem cauchyMixedDerivativeDifferenceProperty_holds : CauchyMixedDerivativeDifferenceProperty := fun k m w i₀ g h r M hr han hre hb => by
  let i := w i₀
  let π : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun l => if l = i then 0 else ContinuousLinearMap.proj l
  have hπ (z) : π z = Function.update z i 0 := funext fun l => by
    by_cases hl : l = i <;> simp [π, hl]
  let v : Fin m → Fin k → ℂ := fun l => Pi.single (w l) 1
  have hg : ContDiffAt ℂ m g 0 := (han 0 (by simpa using hr)).contDiffAt
  have hz : (π ∘ v) i₀ = 0 := funext fun l => by
    by_cases hl : l = i <;> simp [Function.comp_apply, hπ, v, hl, ← show i = w i₀ from rfl]
  let G := g - g ∘ π
  have hG : iteratedFDeriv ℂ m G 0 v = iteratedFDeriv ℂ m g 0 v := by
    have hπg : ContDiffAt ℂ m g (π 0) := by simpa using hg
    rw [show G = g - g ∘ π from rfl, iteratedFDeriv_sub_apply hg (hπg.comp 0 π.contDiff.contDiffAt),
      ContinuousMultilinearMap.sub_apply, iteratedFDeriv_comp_linear_zero π hg,
      ContinuousMultilinearMap.map_coord_zero _ i₀ hz, sub_zero]
  have hreal : h =ᶠ[𝓝 0] Complex.reCLM ∘ (g ∘ complexifyCLM) := by
    filter_upwards [hre] with x hx
    change h x = (g (fun l => (x l : ℂ))).re; rw [hx, Complex.ofReal_re]
  have hcd : ContDiffAt ℝ m (g ∘ complexifyCLM) (0 : Fin k → ℝ) := by
    refine ContDiffAt.comp _ ?_ ((complexifyCLM (ι := Fin k)).contDiff.contDiffAt)
    simpa only [map_zero] using hg.restrict_scalars ℝ
  have heq : iteratedFDeriv ℝ m h 0 (fun l => Pi.single (w l) 1) = (iteratedFDeriv ℂ m g 0 v).re := by
    rw [(hreal.iteratedFDeriv ℝ m).self_of_nhds, Complex.reCLM.iteratedFDeriv_comp_left hcd le_rfl]
    change (iteratedFDeriv ℝ m (g ∘ complexifyCLM) 0 (fun l => Pi.single (w l) 1)).re = _
    rw [iteratedFDeriv_comp_linear_zero complexifyCLM (hg.restrict_scalars ℝ),
      ← hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    refine congrArg (fun u => (iteratedFDeriv ℂ m g 0 u).re) ?_; funext l j
    by_cases hj : j = w l <;> simp [complexifyCLM_apply, v, hj]
  let ρ := r / ((m : ℝ) + 1); have hρ : 0 < ρ := by positivity
  rw [heq, ← hG]; refine (Complex.abs_re_le_norm _).trans ?_
  have hbound := mixedDerivative_bound hρ w (g := G) (M := M) (r := r) (by unfold ρ; field_simp; linarith)
    (fun z hz => (han z hz).sub ((han (π z) (by rw [hπ]; exact (sum_norm_update_zero_le z i).trans_lt hz)).comp
      (π.analyticAt z))) (fun z hz => by simpa [G, hπ, i] using hb z hz)
  unfold ρ at hbound; rwa [div_eq_mul_inv, ← inv_pow, inv_div] at hbound
end YangMills.Construction.Analytic
