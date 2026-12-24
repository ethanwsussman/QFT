import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.Liouville
import YangMills.Continuum.Symmetry.TwoPointFunctionDecidesRotationInvariance
import YangMills.Response.Symmetry.MomentsAndConnectedFunctionsUnderAnOrthogonalMap
open MeasureTheory Filter
open scoped Topology
namespace YangMills.Construction
open ReflectionPositivity.AxisMirror RealPlane ForwardTube
namespace EuclideanFunctionals.TwoPointTopFrequency
theorem rotate_apply_zero (t : ℝ) (y : RealPlane) :
    rotate t y 0 = y 0 * Real.cos t - y 1 * Real.sin t := by simp [RealPlane.rotate]
theorem generic_directions {n : ℕ} {y : Fin n → RealPlane} (hy : Function.Injective y) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Function.Injective fun i => rotate (Real.arctan s) (y i) 0 := by
  have hbad := (Set.finite_range fun p : Fin n × Fin n =>
    (y p.1 0 - y p.2 0) / (y p.1 1 - y p.2 1)).eventually_cofinite_notMem
  filter_upwards [hbad.filter_mono ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))] with s hs
  intro i j hij; have hc := (Real.cos_arctan_pos s).ne'
  have hsin : Real.sin (Real.arctan s) = s * Real.cos (Real.arctan s) :=
    (div_eq_iff hc).mp (by rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan])
  simp only [rotate_apply_zero, hsin] at hij
  have he : y i 0 - y j 0 = s * (y i 1 - y j 1) := by apply mul_left_cancel₀ hc; linear_combination hij
  by_cases hn : y i 1 - y j 1 = 0
  · rw [hn, mul_zero] at he; apply hy; ext u
    fin_cases u
    · simpa using sub_eq_zero.mp he
    · simpa using sub_eq_zero.mp hn
  · exact False.elim (hs ⟨(i,j), (div_eq_iff hn).mpr he⟩)
end EuclideanFunctionals.TwoPointTopFrequency
end YangMills.Construction
