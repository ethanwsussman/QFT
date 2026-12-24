import YangMills.Foundations.Analysis.CauchyEstimatesOnBalls
open YangMills.Construction.CauchyEstimates
noncomputable section
open Metric
namespace YangMills.Construction.Analytic
def cauchyHalvingConstant : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * cauchyHalvingConstant k
theorem cauchyHalvingConstant_pos (k : ℕ) : 0 < cauchyHalvingConstant k := by
  induction k with
  | zero => simp [cauchyHalvingConstant]
  | succ k ih => simp only [cauchyHalvingConstant]; positivity
section Complex
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E]
private theorem norm_iteratedFDeriv_le_of_norm_le_on_ball [CompleteSpace E] (k : ℕ)
    {z : X} {g : X → E} {ρ M : ℝ} (hρ : 0 < ρ) (hg : AnalyticOnNhd ℂ g (ball z ρ))
    (hM : ∀ x ∈ ball z ρ, ‖g x‖ ≤ M) : ‖iteratedFDeriv ℂ k g z‖ ≤ cauchyHalvingConstant k * M / ρ ^ k := by
  induction k generalizing E ρ M with
  | zero => simpa [cauchyHalvingConstant] using hM z (mem_ball_self hρ)
  | succ k ih =>
    have hm := (norm_nonneg _).trans (hM z (mem_ball_self hρ))
    have h₁ : ∀ y ∈ ball z (ρ / 2), ‖fderiv ℂ g y‖ ≤ M / (ρ / 2) := fun y hy => by
      have hin : ball y (ρ / 2) ⊆ ball z ρ := ball_subset_ball' (by linarith [mem_ball.mp hy])
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        (norm_fderiv_apply_le_ball (half_pos hρ) (hg.differentiableOn.mono hin) fun x hx => hM x (hin hx))
    rw [← norm_iteratedFDeriv_fderiv]
    refine (ih (half_pos hρ) (hg.fderiv.mono (ball_subset_ball (by linarith))) h₁).trans (le_of_eq ?_)
    rw [cauchyHalvingConstant, div_pow]; field_simp; ring
end Complex
theorem iteratedFDeriv_comp_linear_zero {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {m : ℕ} {f : Y → Z} (L : X →L[𝕜] Y)
    (hf : ContDiffAt 𝕜 m f 0) (v : Fin m → X) : iteratedFDeriv 𝕜 m (f ∘ L) 0 v = iteratedFDeriv 𝕜 m f 0 (L ∘ v) := by
  obtain ⟨u, hu, hx, h⟩ := hf.contDiffOn' le_rfl (by simp); simp at h
  have hu' := hu.preimage L.continuous; have h0 : (0 : X) ∈ L ⁻¹' u := by simpa using hx
  rw [← iteratedFDerivWithin_of_isOpen m hu' h0,
    L.iteratedFDerivWithin_comp_right h hu.uniqueDiffOn hu'.uniqueDiffOn h0 le_rfl,
    map_zero, iteratedFDerivWithin_of_isOpen m hu hx]
  rfl
-- Real
variable {ι : Type} [Fintype ι] {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
def complexifyCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun l => Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
theorem complexifyCLM_apply (t : ι → ℝ) (l : ι) : complexifyCLM t l = (t l : ℂ) := rfl
theorem norm_complexifyCLM (t : ι → ℝ) : ‖complexifyCLM t‖ = ‖t‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
  · simpa only [complexifyCLM_apply, Complex.norm_real] using norm_le_pi_norm t l
  · have := norm_le_pi_norm (complexifyCLM t) l; rwa [complexifyCLM_apply, Complex.norm_real] at this
structure IsBoundedHolomorphicExtension (J : E' →L[ℝ] E) (f : (ι → ℝ) → E') (g : (ι → ℂ) → E) (ρ M : ℝ) :
    Prop where
  radius_pos : 0 < ρ
  analyticOnNhd : AnalyticOnNhd ℂ g (ball 0 ρ)
  norm_le : ∀ x ∈ ball (0 : ι → ℂ) ρ, ‖g x‖ ≤ M
  agrees_real : ∀ t : ι → ℝ, ‖t‖ < ρ → J (f t) = g (complexifyCLM t)
variable {J : E' →L[ℝ] E} {f : (ι → ℝ) → E'} {g : (ι → ℂ) → E} {ρ M : ℝ}
theorem IsBoundedHolomorphicExtension.eventuallyEq_comp (h : IsBoundedHolomorphicExtension J f g ρ M) :
    (J ∘ f) =ᶠ[nhds 0] g ∘ complexifyCLM := by
  have : ball (0 : ι → ℝ) ρ ∈ nhds (0 : ι → ℝ) := ball_mem_nhds _ h.radius_pos
  exact Filter.Eventually.mono this fun t ht => h.agrees_real t (by simpa using ht)
theorem IsBoundedHolomorphicExtension.analyticAt_comp_complexify
    (h : IsBoundedHolomorphicExtension J f g ρ M) : AnalyticAt ℝ (g ∘ complexifyCLM) 0 := by
  have h0 : complexifyCLM (0 : ι → ℝ) ∈ ball (0 : ι → ℂ) ρ := by simpa [map_zero] using h.radius_pos
  suffices h1 : AnalyticAt ℝ g (complexifyCLM (0 : ι → ℝ)) from h1.comp ((complexifyCLM (ι := ι)).analyticAt 0)
  · exact (h.analyticOnNhd _ h0).restrictScalars
theorem IsBoundedHolomorphicExtension.analyticAt_of_leftInverse (h : IsBoundedHolomorphicExtension J f g ρ M)
    (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) : AnalyticAt ℝ f 0 := by
  refine ((P.analyticAt _).comp h.analyticAt_comp_complexify).congr ?_
  filter_upwards [h.eventuallyEq_comp] with t ht
  exact (congrArg P ht).symm.trans (hP _)
theorem IsBoundedHolomorphicExtension.iteratedFDeriv_basis {m : ℕ} {f : (Fin m → ℝ) → E'}
    {g : (Fin m → ℂ) → E} (h : IsBoundedHolomorphicExtension J f g ρ M) (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) :
    J (iteratedFDeriv ℝ m f 0 (fun l => Pi.single l 1)) = iteratedFDeriv ℂ m g 0 (fun l => Pi.single l 1) := by
  have hf : ContDiffAt ℝ m f 0 := (h.analyticAt_of_leftInverse P hP).contDiffAt
  have h0 : (0 : Fin m → ℂ) ∈ ball (0 : Fin m → ℂ) ρ := by simpa using h.radius_pos
  have hgC : ContDiffAt ℂ m g 0 := (h.analyticOnNhd 0 h0).contDiffAt
  have e1 := J.iteratedFDeriv_comp_left hf (i := m) le_rfl
  have e2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h.eventuallyEq_comp m).self_of_nhds
  refine (congrArg (fun A => A (fun l => Pi.single l 1)) e1).symm.trans ?_
  rw [e2, iteratedFDeriv_comp_linear_zero complexifyCLM (hgC.restrict_scalars ℝ),
    ← hgC.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
  refine congrArg (iteratedFDeriv ℂ m g 0) ?_; funext l i
  by_cases he : i = l
  · simp [complexifyCLM_apply, he]
  · simp [complexifyCLM_apply, Pi.single_eq_of_ne he]
theorem IsBoundedHolomorphicExtension.norm_iteratedFDeriv_basis_le {m : ℕ} {f : (Fin m → ℝ) → E'} {g : (Fin m → ℂ) →
    E} (h : IsBoundedHolomorphicExtension J f g ρ M) (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) (hJ : ∀ a,
    ‖J a‖ = ‖a‖) : ‖iteratedFDeriv ℝ m f 0 (fun l => Pi.single l 1)‖ ≤ cauchyHalvingConstant m * M / ρ ^ m := by
  rw [← hJ, h.iteratedFDeriv_basis P hP]
  simpa [Pi.norm_single] using ContinuousMultilinearMap.le_of_opNorm_le
    (norm_iteratedFDeriv_le_of_norm_le_on_ball m h.radius_pos h.analyticOnNhd h.norm_le) (fun l => Pi.single l 1)
end YangMills.Construction.Analytic
end
