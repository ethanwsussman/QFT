import Solution.Geometry.Charts.WilsonVariation
namespace YangMills.GaugeGroups.Fine  open Matrix Construction LineCalculus Filter Topology  variable {I : Type} [Fintype I] [DecidableEq I]
theorem hessian_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 f x) (v : V) : deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hd : deriv (fun t : ℝ => x + t • v) = fun _ => v := funext fun t => (hasDerivAt_affineLine x v t).deriv
  simpa only [Function.comp_def,hd,deriv_const',map_zero,add_zero] using
    second_deriv_comp_curve h (show ContDiffAt ℝ 2 (fun t : ℝ => x + t • v) 0 by fun_prop)
      (by simp)
