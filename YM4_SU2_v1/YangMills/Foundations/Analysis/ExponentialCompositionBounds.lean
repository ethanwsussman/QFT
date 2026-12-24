import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv


namespace YangMills.Construction.ExponentialCompositionBounds

/-- The pointwise outer derivative bound for `exp` is its value at the point. -/
theorem norm_iteratedFDeriv_exp_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (hB : IsOpen B) {f : E → ℝ} {N : WithTop ℕ∞} (hf : ContDiffOn ℝ N f B) {n : ℕ} (hn : (n : WithTop ℕ∞) ≤ N) {x : E}
    (hx : x ∈ B) {C D : ℝ} (hC : Real.exp (f x) ≤ C) (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (fun z => Real.exp (f z)) x‖ ≤ (n.factorial : ℝ) * C * D ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen n hB hx]
  refine norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := f) (n := n)
    (x := x) (t := Set.univ) Real.contDiff_exp.contDiffOn hf hn uniqueDiffOn_univ hB.uniqueDiffOn
    (Set.mapsTo_univ _ _) hx ?_ ?_
  · intro i _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hC
  · intro i hi hin; simpa only [iteratedFDerivWithin_of_isOpen i hB hx] using hD i hi hin

end YangMills.Construction.ExponentialCompositionBounds
