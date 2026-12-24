import YangMills.Polymers.Contours.MatchingClasses
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.ChartMarkMeasurability
open TorusFields TorusLumps ColdStepAtMirrorFrames StepSettings StepCosts BlockAverages
open scoped Classical
attribute [local instance] quaternionBorel quaternionBorelSpace
theorem measurable_cutoff_of_nonnegative {ρ : ℝ} {p : ℝ → ℝ} (hc : ContinuousOn p (Set.Ico 0 ρ)) {Ξ : Type} [MeasurableSpace Ξ]
    {u : Ξ → ℝ} (hu : Measurable u) (h0 : ∀ ξ, 0 ≤ u ξ) : Measurable fun ξ => cutoffFactor ρ p (u ξ) := by
  have hcont : ContinuousOn (fun v => Real.exp (- p v)) (Set.Ico 0 ρ) := hc.neg.rexp
  have hg : Measurable ((Set.Ico 0 ρ).piecewise (fun v => Real.exp (- p v)) fun _ => (0 : ℝ)) :=
    ContinuousOn.measurable_piecewise hcont continuousOn_const measurableSet_Ico
  convert hg.comp hu using 1
  funext ξ; simp [Function.comp, cutoffFactor, Set.piecewise, Set.mem_Ico, h0 ξ]
variable {R : StepSetup} {n : ℕ} [NeZero n] {α : Type} [MeasurableSpace α]
theorem measurable_bondMark (hcut : IsCutoff R.ballRadius R.barrierFn) (hch : ChartCoordMeasurable)
    {v : α → TorusField n} (hv : Measurable v) {W : α → TorusField (n * R.params.side)} (hW : Measurable W)
    (b : TorusBond (n * R.params.side)) (hf : MeasurableQuaternion fun a =>
    ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a) b : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun a => bondMark R (v a) (W a) b := by
  have hc := Measurable.comp (hch R.params n b) (hv.prodMk hW)
  exact measurable_cutoff_of_nonnegative hcut.smooth.continuousOn (hc.sub hf).norm fun _ => norm_nonneg _
theorem measurable_bondMark_fixed (hcut : IsCutoff R.ballRadius R.barrierFn) (hch : ChartCoordMeasurable)
    (V : TorusField n) (b : TorusBond (n * R.params.side)) : Measurable fun W : TorusField (n * R.params.side) =>
    bondMark R V W b := measurable_bondMark hcut hch measurable_const measurable_id b measurable_const
theorem measurable_product_of_marks {ι : Type} [DecidableEq ι] (S bad : Finset ι) (f : α → ι → ℝ)
    (hf : ∀ b ∈ S, Measurable fun x => f x b) :
    Measurable fun x => ∏ b ∈ S, if b ∈ bad then 1 - f x b else f x b := by
  refine Finset.measurable_fun_prod _ fun b hb => ?_; have hm := hf b hb
  split_ifs
  · exact measurable_const.sub hm
  · exact hm
theorem measurable_product_marks (hcut : IsCutoff R.ballRadius R.barrierFn) (hch : ChartCoordMeasurable)
    (V : TorusField n) (S bad : Finset (TorusBond (n * R.params.side))) :
    Measurable fun W : TorusField (n * R.params.side) =>
      ∏ b ∈ S, if b ∈ bad then 1 - bondMark R V W b else bondMark R V W b :=
  measurable_product_of_marks S bad (bondMark R V) fun b _ => measurable_bondMark_fixed hcut hch V b
end YangMills.Construction.ChartMarkMeasurability
