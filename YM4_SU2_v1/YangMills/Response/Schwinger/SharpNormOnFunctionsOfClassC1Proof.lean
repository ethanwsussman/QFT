import YangMills.Gibbs.Reflection.ApproximationWithALimitOnEveryTupleIsBoundedProof
import YangMills.Response.Schwinger.ExpansionTranslationsContinuityAndSmearingOfTheInsertionValueProof
open Filter Topology YangMills.Construction.ReflectionPositivity.AxisMirror YangMills.Construction.TorusMetric
namespace YangMills.Construction.EuclideanFunctionals.SharpNormC1
theorem sharpNorm_comp_le {f : R4 → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (s : SharpScale) (p : ℂ →L[ℝ] ℝ) (hp : ∀ a, ‖p a‖ ≤ ‖a‖) : s.sharpNorm (fun x => p (f x)) ≤ s.sharpNorm f := by
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hc
  have hbdd : BddAbove (Set.range fun x => ‖f x‖) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hsup : TestFunctions.uniformNorm (fun x => p (f x)) ≤ TestFunctions.uniformNorm f :=
    ciSup_le fun x => (hp _).trans (le_ciSup hbdd x)
  refine max_le_max hsup (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 40 * s.M by linarith [s.one_le]))
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hc hf one_ne_zero
  refine csInf_le_csInf ⟨0, fun _ hK => hK.1⟩ ⟨K, K.2, fun x y => ?_⟩ ?_
  · have h := hK.dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Moments.norm_le_euclidNormVec _) K.2)
  refine fun D hD => ⟨hD.1, fun x y => ?_⟩; rw [← map_sub]; exact (hp _).trans (hD.2 x y)
theorem reImParts_holds (s : SharpScale) : ReImParts s := fun h hh => by
  exact ⟨InsertionForm.re_mem_C1c hh, InsertionForm.im_mem_C1c hh, Set.union_subset (InsertionForm.supp_re_subset h)
    (InsertionForm.supp_im_subset h), sharpNorm_comp_le hh.1 hh.2 s Complex.reCLM Complex.abs_re_le_norm,
    sharpNorm_comp_le hh.1 hh.2 s Complex.imCLM Complex.abs_im_le_norm⟩
open ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
/-- If every first partial of the difference is bounded by δ, its Lipschitz
constant in four dimensions is at most 2δ. -/
theorem sharpTendstoOfC1_holds (s : SharpScale) : SharpTendstoOfC1 s := fun hs h hmem hh hconv => by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
    ha.trans_le (Moments.sharp_nonneg s _), fun a ha => ?_⟩
  have hM := s.one_le
  let δ := a / (2 * (80 * s.M + 1)); have hδ : 0 < δ := by positivity
  have hδa : δ * (80 * s.M + 1) = a / 2 := by unfold δ; field_simp
  filter_upwards [eventually_ge_atTop 1, Metric.tendstoUniformly_iff.1 hconv.1 δ hδ,
    eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hconv.2 i) δ hδ] with j hj h0 hd
  have h₁ := (hmem j hj).1.differentiable one_ne_zero; have h₂ := hh.1.differentiable one_ne_zero
  have hs₀ : TestFunctions.uniformNorm (hs j - h) ≤ δ := ciSup_le fun x => by
    simpa only [dist_eq_norm, Pi.sub_apply] using (dist_comm _ _).trans_le (h0 x).le
  have hs₁ : TestFunctions.lipConstR4 (hs j - h) ≤ 2 * δ := by
    refine csInf_le ⟨0, fun _ hK => hK.1⟩ ⟨by positivity,
      norm_sub_le_two_mul_of_fderiv_coord_bound (h₁.sub h₂) hδ.le (@fun z i => ?_)⟩
    rw [fderiv_sub (h₁ z) (h₂ z)]; simpa only [dist_eq_norm] using! (dist_comm _ _).trans_le (hd i z).le
  exact max_lt (hs₀.trans_lt (by nlinarith))
    ((mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 40 * s.M by linarith)).trans_lt (by nlinarith))

theorem main_holds : Main := fun s => ⟨reImParts_holds s, sharpTendstoOfC1_holds s⟩
end YangMills.Construction.EuclideanFunctionals.SharpNormC1
