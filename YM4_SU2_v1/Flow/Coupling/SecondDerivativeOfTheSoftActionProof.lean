import YangMills.Polymers.Chains.VariationsAlongAMisfit
import YangMills.Flow.Coupling.FormAfterTheChangeOfGaugeProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Filter
open scoped Topology Matrix.Norms.L2Operator ContDiff
namespace YangMills.Construction.RunningCouplingSlope
namespace ChainActionHessian
open Matrices
variable {L n k : ℕ}
private noncomputable abbrev chainLine (U : Tower.Edge L n k 0 → ComplexMatrix2) (ξ : LevelForms L n k) (u : ℝ) :
    ChainPoint L n k := expMove (u • ξ) (quietPoint U)
private noncomputable def tr : ComplexMatrix2 →L[ℝ] ℝ :=
  (1/2 : ℝ) • LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ)
private theorem tr_apply (g : ComplexMatrix2) : tr g = (ComplexMatrix2.halfTrace g).re := by
  change (1/2 : ℝ) * (Matrix.trace g).re = _
  simp [ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace,Complex.mul_re]
private theorem traceDefect_expLine {X : ComplexMatrix2} (hX : X ∈ ComplexMatrix2.hermitianTraceless) :
    AnalyticAt ℝ (fun u : ℝ => traceDefect (ComplexMatrix2.matExp (Complex.I • (u • X)) * 1)) 0 ∧
    traceDefect (ComplexMatrix2.matExp (Complex.I • ((0 : ℝ) • X)) * 1) = 0 ∧ deriv
    (fun u : ℝ => traceDefect (ComplexMatrix2.matExp (Complex.I • (u • X)) * 1)) 0 = 0 ∧ deriv (deriv fun u : ℝ =>
    traceDefect (ComplexMatrix2.matExp (Complex.I • (u • X)) * 1)) 0 = (ComplexMatrix2.halfTrace (X * X)).re := by
  let A := Complex.I • X
  have hfun : (fun u : ℝ => traceDefect (ComplexMatrix2.matExp (Complex.I • (u • X)) * 1)) =
      fun u : ℝ => 1 - tr (NormedSpace.exp (u • A)) := funext fun u => by
    rw [traceDefect, mul_one, tr_apply, ComplexMatrix2.matExp, smul_comm]
  have hh : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (NormedSpace.exp (u • A) * A) u := fun u => hasDerivAt_exp_smul_const (𝕂 := ℝ) A u
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => 1 - tr (NormedSpace.exp (u • A)))
    (-tr (NormedSpace.exp (u • A) * A)) u := (tr.hasFDerivAt.comp_hasDerivAt u (hh u)).const_sub 1
  have htr : tr A = 0 := by
    change (1/2 : ℝ) * (Matrix.trace (Complex.I • X)).re = 0
    simp [Matrix.trace_smul, (hX.2 : Matrix.trace X = 0)]
  have hAA : A * A = -(X * X) := by simp [A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfun]
    have h1 : AnalyticAt ℝ (fun u : ℝ => u • A) 0 := analyticAt_id.smul analyticAt_const
    have h2 := AnalyticAt.comp_of_eq (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : ComplexMatrix2)) h1 (by simp)
    exact analyticAt_const.sub ((tr.analyticAt _).comp h2)
  · simp [traceDefect,ComplexMatrix2.matExp,ComplexMatrix2.halfTrace,ComplexMatrix2.fullTrace]
  · rw [hfun, (hd 0).deriv]; simp [htr]
  · have d : deriv (fun u : ℝ => 1 - tr (NormedSpace.exp (u • A))) =
        fun u => -tr (NormedSpace.exp (u • A) * A) := funext fun u => (hd u).deriv
    rw [hfun,d]; have d2 := (tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hh 0).mul_const A)).neg
    rw [← tr_apply]; simpa [Function.comp_def,hAA] using d2.deriv

end ChainActionHessian
open ChainActionHessian Matrices Tower BlockAverages.ChartFit in
/-- At zero noise the chain force is exactly the Wilson force, and the
remaining curvature is diagonal in the noise slots. -/
theorem quiet_derivatives {L n k : ℕ} [NeZero L] {U : Edge L n k 0 → ComplexMatrix2}
    (hx : IsCompactValued (quietPoint U)) (a : ℝ) (ξ : LevelForms L n k) :
    RunningCouplingSlope.leftDeriv (chainAction a) (quietPoint U) ξ = Tower.leftDeriv (plaquetteAction L n k) U ξ.1 ∧
    RunningCouplingSlope.leftSecondDeriv (chainAction a) (quietPoint U) ξ ξ =
      Tower.leftSecondDeriv (plaquetteAction L n k) U ξ.1 ξ.1 + a * ∑ i : Fin k, ∑ᶠ c : PositiveEdge L n k (i + 1),
          (meanRadius (meanIterate U i) c.1).re * (ComplexMatrix2.halfTrace ((ξ.2 i).1 c.1 * (ξ.2 i).1 c.1)).re := by
  classical
  let : ∀ i, Fintype (PositiveEdge L n k i) := fun _ => Fintype.ofFinite _
  have hU0 : U ∈ fieldSpace L n k 0 := hx.2 0 (Nat.zero_le _)
  have hz : chainLine U ξ 0 = quietPoint U :=
    SharedProofs.expMove_zero (X := quietPoint U) (Tower.LevelwiseMeans.mem_fieldsIn_of_mem hU0) ξ
  have hX : IsCompactValued (chainLine U ξ 0) := hz.symm ▸ hx
  have hzero (i : ℕ) : levelField (chainLine U ξ 0) i = meanIterate U i := by rw [hz]
  have hb (b) : ContDiffAt ℝ ω (fun r => (chainLine U ξ r).fine b) 0 :=
    Tower.RealLinearMaps.contDiffAt_expTwist_line hU0 ξ.1.val 0 ω b
  have hN (i c) : ContDiffAt ℝ ω (fun r => (chainLine U ξ r).noise i c) 0 := (SmoothChain.contDiffAt_matExp_I
    (f := fun r : ℝ => r • (ξ.2 i).1 c.1) (contDiffAt_id.smul contDiffAt_const)).mul contDiffAt_const
  have hchain : RunningCouplingSlope.leftSecondDeriv (chainAction a) (quietPoint U) ξ ξ =
      deriv (deriv fun u => chainAction a (chainLine U ξ u)) 0 := by
    simpa only [chainLine,RunningCouplingSlope.leftSecondDeriv,add_smul] using
      GaugeChangeHessian.diag_second (fun r => chainAction a (chainLine U ξ r))
  have hact : Tower.leftSecondDeriv (Tower.plaquetteAction L n k) U
      (ξ.1 : Tower.Edge L n k 0 → ComplexMatrix2) (ξ.1 : Tower.Edge L n k 0 → ComplexMatrix2) =
      deriv (deriv fun u => Tower.plaquetteAction L n k (chainLine U ξ u).fine) 0 := by
    have h := GaugeChangeHessian.diag_second
      (fun r : ℝ => Tower.plaquetteAction L n k (PeriodicLattice.expTwist (r • ξ.1.val) U))
    simp only [add_smul] at h
    simpa only [Tower.leftSecondDeriv,Tower.mixedDirectionalDeriv,Complex.coe_algebraMap,Complex.coe_smul] using! h
  set r : (i : Fin k) → Tower.PositiveEdge L n k (i + 1) → ℝ → ℝ := fun i c u =>
    (meanRadius (levelField (chainLine U ξ u) i) c.1).re with hr
  set e : (i : Fin k) → Tower.PositiveEdge L n k (i + 1) → ℝ → ℝ := fun i c u =>
    traceDefect ((chainLine U ξ u).noise i c) with he
  have hg : (fun u => chainAction a (chainLine U ξ u)) = fun u =>
      Tower.plaquetteAction L n k (chainLine U ξ u).fine +
      a * ∑ i : Fin k, ∑ c : Tower.PositiveEdge L n k (i + 1), r i c u * e i c u := funext fun u => by
    simp only [chainAction]; congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [finsum_eq_sum_of_fintype]
  have hs : SmoothChain.SmoothAt (chainLine U ξ) ω 0 := ⟨hb,hN,hX⟩
  have hrA (i) (c) : AnalyticAt ℝ (r i c) 0 := (Complex.reCLM.analyticAt _).comp (hs.radius i c).analyticAt
  -- The trace defect has a double zero. Hence only the value of the radius
  -- enters the second jet of its product with the defect.
  have jet (i : Fin k) (c : PositiveEdge L n k (i+1)) : TwoJet (fun u => r i c u * e i c u) 0 0
        (r i c 0 * (ComplexMatrix2.halfTrace ((ξ.2 i).1 c.1 * (ξ.2 i).1 c.1)).re) := by
    have hj : TwoJet (e i c) 0 0 (ComplexMatrix2.halfTrace ((ξ.2 i).1 c.1 * (ξ.2 i).1 c.1)).re :=
      traceDefect_expLine ((ξ.2 i).2.1 c.1 c.2)
    simpa only [mul_zero, add_zero, zero_add] using (TwoJet.of_analyticAt (hrA i c)).mul hj
  have hsum := (TwoJet.sum (Finset.univ : Finset (Fin k)) fun i _ =>
    TwoJet.sum (Finset.univ : Finset (PositiveEdge L n k (i + 1))) fun c _ => jet i c).smul a
  have h₁ : AnalyticAt ℝ (fun u => Tower.plaquetteAction L n k (chainLine U ξ u).fine) 0 := by
    simpa only [chainAction, zero_mul, add_zero] using (hs.action 0).analyticAt
  have h := (TwoJet.of_analyticAt h₁).add hsum
  constructor
  · change deriv (fun u => chainAction a (chainLine U ξ u)) 0 = _; rw [hg]
    simpa only [Tower.leftDeriv, directionalDeriv, Complex.coe_algebraMap, Complex.coe_smul,
      Finset.sum_const_zero, smul_zero, add_zero] using! h.2.2.1
  · rw [hchain, hg, hact]; simpa only [hr, hzero, smul_eq_mul, finsum_eq_sum_of_fintype] using! h.2.2.2
end YangMills.Construction.RunningCouplingSlope
