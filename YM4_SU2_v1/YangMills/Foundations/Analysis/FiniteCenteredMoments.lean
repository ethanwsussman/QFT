import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace YangMills.Construction.Probability
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

noncomputable def finiteCenteredMoment {I : Type*} [Fintype I] (μ : Measure X) (f : I → X →ᵇ ℝ) : ℝ :=
  ∫ x, ∏ i, (f i x - ∫ y, f i y ∂μ) ∂μ

variable {J : Type*} {l : Filter J} {μ : J → Measure X} {ν : Measure X} [∀ j, IsProbabilityMeasure (μ j)]
  (h : ∀ g : X →ᵇ ℝ, Tendsto (fun j => ∫ x, g x ∂μ j) l (𝓝 (∫ x, g x ∂ν)))

include h in
private theorem tendsto_integral_varying {f : J → X →ᵇ ℝ} {g : X →ᵇ ℝ} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun j => ∫ x, f j x ∂μ j) l (𝓝 (∫ x, g x ∂ν)) := by
  have hd : Tendsto (fun j => (∫ x, f j x ∂μ j) - (∫ x, g x ∂μ j)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) (show Tendsto (fun j => ‖f j - g‖) l (𝓝 0) by
      simpa using (hf.sub (tendsto_const_nhds (x := g))).norm)
    rw [← integral_sub ((f j).integrable _) (g.integrable _)]; exact (f j - g).norm_integral_le_norm _
  simpa only [zero_add, sub_add_cancel] using hd.add (h g)

include h in
private theorem tendsto_centered {I : Type*} [Fintype I] {f : J → I → X →ᵇ ℝ} {g : I → X →ᵇ ℝ}
    (hf : ∀ i, Tendsto (fun j => f j i) l (𝓝 (g i))) :
    Tendsto (fun j => finiteCenteredMoment (μ j) (f j)) l (𝓝 (finiteCenteredMoment ν g)) := by
  have ht := tendsto_integral_varying h (tendsto_finsetProd Finset.univ fun i _ =>
    (hf i).sub ((tendsto_integral_varying h (hf i)).smul (tendsto_const_nhds (x := (1 : X →ᵇ ℝ)))))
  simpa [finiteCenteredMoment, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.coe_one] using ht

include h in
/-- Joint continuity in the law and the finitely many weights gives uniform
convergence over each compact box of weights, simultaneously through order N. -/
theorem eventually_finiteCenteredMoment_near [IsProbabilityMeasure ν] {P : Type*} [Fintype P] (f : P → X →ᵇ ℝ) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in l, ∀ n ≤ N, ∀ w : Fin n → P → ℝ, (∀ i p, ‖w i p‖ ≤ (N : ℝ)) → ‖finiteCenteredMoment
    (μ j) (fun i => ∑ p, w i p • f p) - finiteCenteredMoment ν (fun i => ∑ p, w i p • f p)‖ ≤ ε := by
  simp only [← Finset.mem_range_succ_iff, eventually_all_finset]
  intro n _; let W := Fin n → P → ℝ
  let G (w : W) (i : Fin n) := ∑ p, w i p • f p; let B := Metric.closedBall (0 : W) N
  have hu : ∀ᶠ z in l ×ˢ 𝓝ˢ B, ‖finiteCenteredMoment (μ z.1) (G z.2) - finiteCenteredMoment ν (G z.2)‖ ≤ ε := by
    rw [(isCompact_closedBall (0 : W) N).prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]; intro w _
    have hw (i : Fin n) : Tendsto (fun z : J × W => G z.2 i) (l ×ˢ 𝓝 w) (𝓝 (G w i)) :=
      (show Continuous (fun u : W => G u i) by unfold G; fun_prop).continuousAt.tendsto.comp tendsto_snd
    have h₁ := tendsto_centered (μ := fun z : J × W => μ z.1) (f := fun z => G z.2) (fun g => (h g).comp tendsto_fst) hw
    have h₂ := tendsto_centered (μ := fun _ : J × W => ν) (ν := ν) (f := fun z => G z.2)
      (fun _ => tendsto_const_nhds) hw
    exact ((h₁.sub h₂).norm.eventually (ge_mem_nhds (by simpa using hε)))
  filter_upwards [hu.curry] with j hj w hw
  apply hj.self_of_nhdsSet w
  simpa only [B, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
    (Nat.cast_nonneg N : (0:ℝ) ≤ N)] using hw

end YangMills.Construction.Probability
