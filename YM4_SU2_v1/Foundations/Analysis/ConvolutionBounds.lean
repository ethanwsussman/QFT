import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Convolution

namespace YangMills.Construction.ConvolutionBounds

variable {G A B F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A directional derivative can be evaluated on the compactly supported factor. -/
theorem fderiv_apply [NormedSpace ℝ G] (L : A →L[ℝ] B →L[ℝ] F) {f : G → A} {g : G → B}
    (hf : LocallyIntegrable f μ) (hg : ContDiff ℝ 1 g) (hk : HasCompactSupport g) (x v : G) :
    fderiv ℝ (f ⋆[L, μ] g) x v = (f ⋆[L, μ] fun y => fderiv ℝ g y v) x := by
  rw [(hk.hasFDerivAt_convolution_right L hf hg x).fderiv]
  exact convolution_precompR_apply L hf (hk.fderiv ℝ) (hg.continuous_fderiv one_ne_zero) x v

/-- Normalized nonnegative kernels with shrinking support approximate uniformly continuous functions. -/
theorem tendstoUniformly_of_shrinking [SecondCountableTopology G] [CompleteSpace F] {I : Type*} {l : Filter I}
    {k : I → G → ℝ} {r : I → ℝ} (hr : Tendsto r l (𝓝 0)) (hsupp : ∀ i, Function.support (k i) ⊆ ball 0 (r i))
    (hnn : ∀ i y, 0 ≤ k i y) (hmass : ∀ i, ∫ y, k i y ∂μ = 1) {g : G → F} (hg : UniformContinuous g) :
    TendstoUniformly (fun i => k i ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) g l := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨s, hs, hgs⟩ := Metric.uniformContinuous_iff.1 hg (ε / 2) (half_pos hε)
  filter_upwards [hr.eventually (gt_mem_nhds hs)] with i hi y
  rw [dist_comm]
  exact (dist_convolution_le (half_pos hε).le (hsupp i) (hnn i) (hmass i)
    hg.continuous.aestronglyMeasurable (fun x hx => (hgs ((mem_ball.1 hx).trans hi)).le)).trans_lt (half_lt_self hε)

end YangMills.Construction.ConvolutionBounds
