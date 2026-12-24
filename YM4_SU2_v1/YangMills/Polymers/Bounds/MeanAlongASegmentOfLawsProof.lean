import Mathlib
open MeasureTheory
namespace YangMills.Construction.DensityMeans
noncomputable def weightedMean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (w Ψ H : Ω → ℝ) : ℝ :=
  (∫ ω, H ω * (w ω * Real.exp (- Ψ ω)) ∂μ) / ∫ ω, w ω * Real.exp (- Ψ ω) ∂μ
noncomputable def segmentPoint {Ω : Type} (f₀ f₁ : Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ := v * f₁ ω + (1 - v) * f₀ ω
open Filter Topology
namespace Segment
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S : Set Ω} {Ψ₀ Ψ₁ : Ω → ℝ} {M : ℝ}
section AffineExponential
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f g : α → ℝ}

private lemma exp_tilt_le_of_abs_le (hf : ∀ᵐ a ∂μ, |f a| ≤ M) (hg : ∀ᵐ a ∂μ, |g a| ≤ M) (T : ℝ) (hT : 0 ≤ T) :
    ∀ᵐ a ∂μ, ∀ τ : ℝ, |τ| ≤ T → Real.exp (f a + τ * g a) ≤ Real.exp (M + T * M) := by
  filter_upwards [hf, hg] with a ha hb τ hτ
  apply Real.exp_le_exp.mpr
  refine add_le_add (le_trans (le_abs_self _) ha) ((le_abs_self _).trans ?_)
  rw [abs_mul]; exact mul_le_mul hτ hb (abs_nonneg _) hT
theorem integrable_mul_exp_affine (hw : Integrable w μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfM : ∀ᵐ a ∂μ, |f a| ≤ M) (hgM : ∀ᵐ a ∂μ, |g a| ≤ M)
    (v : ℝ) : Integrable (fun a => w a * Real.exp (f a + v * g a)) μ := by
  refine hw.mul_bdd (c := Real.exp (M + |v| * M))
    (Real.continuous_exp.comp_aestronglyMeasurable (hf.add (hg.const_mul v))) ?_
  filter_upwards [exp_tilt_le_of_abs_le hfM hgM |v| (abs_nonneg v)] with a ha
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using ha v le_rfl

theorem hasDerivAt_integral_mul_exp_affine (hw : Integrable w μ) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (hfM : ∀ᵐ a ∂μ, |f a| ≤ M) (hgM : ∀ᵐ a ∂μ, |g a| ≤ M) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ => ∫ a, w a * Real.exp (f a + τ * g a) ∂μ)
      (∫ a, g a * (w a * Real.exp (f a + τ₀ * g a)) ∂μ) τ₀ := by
  have hb := exp_tilt_le_of_abs_le hfM hgM (|τ₀| + 1) (by positivity)
  have hmeas (τ : ℝ) := (integrable_mul_exp_affine hw hf hg hfM hgM τ).aestronglyMeasurable
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (τ : ℝ) a => w a * Real.exp (f a + τ * g a))
    (F' := fun (τ : ℝ) a => g a * (w a * Real.exp (f a + τ * g a)))
    (x₀ := τ₀) (s := Metric.ball τ₀ 1)
    (bound := fun a => M * (|w a| * Real.exp (M + (|τ₀| + 1) * M))) (Metric.ball_mem_nhds τ₀ one_pos)
    (Eventually.of_forall hmeas) ?_ (hg.mul (hmeas τ₀)) ?_
    ((hw.abs.mul_const _).const_mul _) ?_
  · exact key.2
  · exact integrable_mul_exp_affine hw hf hg hfM hgM τ₀
  · filter_upwards [hb, hgM] with a ha hk τ hτ
    have h3 := ha τ (by
      have h := Metric.mem_ball.mp hτ; rw [Real.dist_eq] at h
      linarith only [h, abs_sub_abs_le_abs_sub τ τ₀])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hk (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (by positivity) ((abs_nonneg _).trans hk)
  · refine Eventually.of_forall fun a τ _ => ?_
    have h1 : HasDerivAt (fun τ : ℝ => f a + τ * g a) (g a) τ := by
      simpa using ((hasDerivAt_id τ).mul_const (g a)).const_add (f a)
    exact ((h1.exp).const_mul (w a)).congr_deriv (by ring)
end AffineExponential
noncomputable def segmentExpWeight (Ψ₀ Ψ₁ : Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ := Real.exp (-(segmentPoint Ψ₀ Ψ₁ v ω))
private theorem exp_affine_eq_segment (a b v : ℝ) : -a + v * (a - b) = -(v * b + (1 - v) * a) := by ring

end Segment
open Segment in
/-- Tilt the initial density by the potential difference. Only that difference
needs to be bounded on the support of the weight. -/
theorem weightedMean_diff_le_of_deriv_bound :
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω) (w Ψ₀ Ψ₁ A : Ω → ℝ) (M B : ℝ),
    (∀ ω, ω ∉ S → w ω = 0) → Integrable (fun ω => w ω * Real.exp (-Ψ₀ ω)) μ →
    AEStronglyMeasurable (Ψ₀ - Ψ₁) (μ.restrict S) → (∀ᵐ ω ∂(μ.restrict S), |(Ψ₀ - Ψ₁) ω| ≤ M) →
    Integrable (fun ω => A ω * (w ω * Real.exp (-Ψ₀ ω))) μ →
    (∀ v : ℝ, 0 < ∫ ω, w ω * Real.exp (-(segmentPoint Ψ₀ Ψ₁ v ω)) ∂μ) → (∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      |weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) (fun ω => A ω * (Ψ₁ ω - Ψ₀ ω)) -
        weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) A *
          weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) (fun ω => Ψ₁ ω - Ψ₀ ω)| ≤ B) →
    |weightedMean μ w Ψ₁ A - weightedMean μ w Ψ₀ A| ≤ B := by
  intro Ω _ μ S w Ψ₀ Ψ₁ A M B hwS hwi hmeas hM hA hZ hB; let W := fun ω => w ω * Real.exp (-Ψ₀ ω)
  let Δ := fun ω => Ψ₁ ω - Ψ₀ ω; let Z := fun v => ∫ ω, w ω * segmentExpWeight Ψ₀ Ψ₁ v ω ∂μ
  let I := fun (g : Ω → ℝ) (v : ℝ) => ∫ ω, g ω * (w ω * segmentExpWeight Ψ₀ Ψ₁ v ω) ∂μ
  have heq (g : Ω → ℝ) (v : ℝ) : I g v = ∫ ω, (g ω * W ω) * Real.exp (0 + v * (Ψ₀ - Ψ₁) ω) ∂(μ.restrict S) := by
    simp only [I, W, segmentExpWeight, segmentPoint, Pi.sub_apply, zero_add, mul_assoc,
      ← Real.exp_add, exp_affine_eq_segment]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (@fun ω hω => ?_)).symm; simp [hwS ω hω]
  have dI (g : Ω → ℝ) (hg : Integrable (fun ω => g ω * W ω) μ) (v : ℝ) :
      HasDerivAt (I g) (-(I (fun ω => g ω * Δ ω) v)) v := by
    have hd := hasDerivAt_integral_mul_exp_affine (M := M) (f := fun _ => 0) (μ := μ.restrict S)
      hg.restrict aestronglyMeasurable_const hmeas
      (hM.mono fun _ h => by rw [abs_zero]; exact (abs_nonneg _).trans h) hM v
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (heq g)); rw [heq, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Δ, Pi.sub_apply]; ring)
  have dZ (v : ℝ) : HasDerivAt Z (-(I Δ v)) v := by
    simpa only [I, Z, one_mul] using dI (fun _ => 1) (by simpa only [one_mul] using hwi) v
  have dm (v : ℝ) : HasDerivAt (fun t => weightedMean μ w (segmentPoint Ψ₀ Ψ₁ t) A)
      (-(I (fun ω => A ω * Δ ω) v / Z v - I A v / Z v * (I Δ v / Z v))) v := by
    have hn : Z v ≠ 0 := (hZ v).ne'; refine ((dI A hA v).div (dZ v) hn).congr_deriv ?_
    field_simp [hn] <;> ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v => weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) A)
    (s := Set.Icc (0 : ℝ) 1) (C := B) (x := 0) (y := 1) (fun v _ => (dm v).hasDerivWithinAt)
    (fun v hv => by
      rw [Real.norm_eq_abs, abs_neg]
      exact hB v hv.1 hv.2)
    (convex_Icc 0 1) (by simp) (by simp)
  have s1 : segmentPoint Ψ₀ Ψ₁ 1 = Ψ₁ := by funext ω; simp [segmentPoint]
  have s0 : segmentPoint Ψ₀ Ψ₁ 0 = Ψ₀ := by funext ω; simp [segmentPoint]
  simpa [s1, s0, Real.norm_eq_abs] using hmv
end YangMills.Construction.DensityMeans
