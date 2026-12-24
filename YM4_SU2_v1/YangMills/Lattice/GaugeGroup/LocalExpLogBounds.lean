import YangMills.Foundations.Analysis.ExponentialPowerBounds
import YangMills.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus
noncomputable section
open scoped Matrix.Norms.L2Operator Topology NNReal
open Filter
open Topology MeasureTheory

namespace YangMills.Construction.Matrices.ComplexMatrix2
def CompactLogAt (f : ComplexMatrix2 → ComplexMatrix2) (U : ComplexMatrix2) : Prop :=
  U ∈ specialUnitary → ∃ H ∈ hermitianTraceless, f U = Complex.I • H ∧ matExp (Complex.I • H) = U
def LocalExpLogBounds : Prop :=
  ∃ f : ComplexMatrix2 → ComplexMatrix2, ContDiffAt ℝ 2 f 1 ∧ f 1 = 0 ∧ ∀ᶠ U in 𝓝 1, CompactLogAt f U
end YangMills.Construction.Matrices.ComplexMatrix2

namespace YangMills.Construction.Matrices.ComplexMatrix2.ExpLogEstimates

/-- Use the local inverse to the exponential. Uniqueness near zero makes
its values on SU(2) skew-Hermitian, and the determinant forces zero trace. -/
theorem holds : ComplexMatrix2.LocalExpLogBounds := by
  have hc : ContDiffAt ℝ 2 matExp 0 := (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  let e := ContinuousLinearEquiv.refl ℝ ComplexMatrix2
  have hd : HasFDerivAt matExp e.toContinuousLinearMap 0 := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := ComplexMatrix2)
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let f := hc.localInverse hd hn
  have he : matExp 0 = 1 := NormedSpace.exp_zero; have hf : ContDiffAt ℝ 2 f 1 := he ▸ hc.to_localInverse hd hn
  have hz : f 1 = 0 := he ▸ hc.localInverse_apply_image hd hn
  have hr : ∀ᶠ X in 𝓝 1, matExp (f X) = X := he ▸ (hc.hasStrictFDerivAt' hd hn).eventually_right_inverse
  have hl : ∀ᶠ Y in 𝓝 0, f (matExp Y) = Y := (hc.hasStrictFDerivAt' hd hn).eventually_left_inverse
  have ht : Tendsto f (𝓝 1) (𝓝 0) := hz ▸ hf.continuousAt.tendsto
  have hs : Tendsto (fun X => star (f X)) (𝓝 1) (𝓝 0) := by simpa only [star_zero] using ht.star
  have hneg : Tendsto (fun X => -f X) (𝓝 1) (𝓝 0) := by simpa only [neg_zero] using ht.neg
  let T := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap
  have hi : Tendsto (fun X => (T (f X)).im) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, Complex.zero_im] using
      Complex.continuous_im.continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp ht)
  refine ⟨f, hf, hz, ?_⟩
  filter_upwards [hr, hs.eventually hl, hneg.eventually hl,
    hi.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)] with A ha hs hn hi
  intro hu
  have hstar : star (f A) = -f A := by
    suffices h : matExp (star (f A)) = matExp (-f A) from hs.symm.trans ((congrArg f h).trans hn)
    rw [← inv_matExp, show matExp (star (f A)) = star (matExp (f A)) from (NormedSpace.star_exp _).symm,
      ha, inv_eq_star_of_mem_specialUnitary hu]
  have htr : fullTrace (f A) = 0 := by
    change -Real.pi < (fullTrace (f A)).im ∧ (fullTrace (f A)).im < Real.pi at hi
    rw [← Complex.log_exp hi.1 hi.2.le, ← det_matExp_eq_exp_fullTrace, ha,
      (Matrix.mem_specialUnitaryGroup_iff.mp hu).2, Complex.log_one]
  let H := (-Complex.I) • f A; have hh : star H = H := by simp [H, star_smul, Complex.star_def, hstar]
  have hlog : f A = Complex.I • H := by simp [H, smul_smul, Complex.I_mul_I]
  refine ⟨H, ⟨hh.symm, ?_⟩, hlog, hlog ▸ ha⟩; unfold fullTrace at htr ⊢
  rw [show H = (-Complex.I) • f A from rfl, Matrix.trace_smul, htr, smul_zero]
end YangMills.Construction.Matrices.ComplexMatrix2.ExpLogEstimates
