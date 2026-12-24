import YangMills.Flow.Coupling.SmoothChainAction
import YangMills.Flow.Coupling.PlainCovariantMaps
import YangMills.Flow.Coupling.PlainDifferentialAtOneOnComplexFormsProof
import YangMills.Flow.Towers.CurvesReadInTheChartAtOneProof
import YangMills.Flow.Towers.LinearMapsOnTheRealSpacesProof

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace YangMills.Construction.RunningCouplingSlope.MeanIteratesHolomorphicOfNear
open Set Filter
open scoped Matrix.Norms.L2Operator
open Tower Matrices

/-! Only ambient derivatives at the flat field are needed. Differentiating
the common analytic family with one extra scalar parameter covers both
the normalized mean and the contour transport. -/
local notation "M" => ComplexMatrix2
variable {L n k j : ℕ} [Fintype (Edge L n k j)] [Finite (Vertex L n k j)]

theorem mean_at_one (hD : NormalizedMeanAtOne) (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hn : 0 < n) (hj : j < k) (c : Edge L n k (j+1)) (hc : c.IsPositivelyOriented) :
    AnalyticAt ℂ (fun W => meanRadius W c) 1 ∧ AnalyticAt ℂ (fun W => normalizedMean W c) 1 := by
  obtain ⟨h,hr,_⟩ := hD L hL n k j hn hj c hc
  exact SmoothChain.analyticAt_contour_normalization 1 (fun _ => by simp) c
    (by simpa only [show contourMean 1 c = 1 from h, Matrix.det_one] using Complex.one_mem_slitPlane)
    (by simpa only [show meanRadius 1 c = 1 from hr] using (one_ne_zero : (1 : ℂ) ≠ 0))
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P}

private theorem deriv_slice {H : P × ℂ → M} (hH : AnalyticAt ℂ H (p, 0)) :
    AnalyticAt ℂ (fun v => deriv (fun t => H (v,t)) 0) p := by
  have hi : AnalyticAt ℂ (fun v : P => ((v,0) : P × ℂ)) p := analyticAt_id.prod analyticAt_const
  have hd : AnalyticAt ℂ (fun v : P => fderiv ℂ H (v,0)) p := AnalyticAt.comp (g := fderiv ℂ H) hH.fderiv hi
  refine (((ContinuousLinearMap.apply ℂ M ((0,1) : P × ℂ)).analyticAt _).comp hd).congr ?_
  filter_upwards [hi.continuousAt.eventually hH.eventually_analyticAt] with v hv
  have ht : HasDerivAt (fun t : ℂ => ((v,t) : P × ℂ)) ((0,1) : P × ℂ) 0 :=
    (hasDerivAt_const (0 : ℂ) v).prodMk (hasDerivAt_id (0 : ℂ))
  exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℂ => ((v,t) : P × ℂ)) 0
    hv.differentiableAt.hasFDerivAt ht).deriv.symm
variable {V B : P → Edge L n k j → M}

private theorem log_derivative {Φ : (Edge L n k j → M) → M} (hΦ : AnalyticAt ℂ Φ 1)
    (h1 : Φ 1 = 1) (hV : AnalyticAt ℂ V p) (hv : V p = 1) (hB : AnalyticAt ℂ B p) : AnalyticAt ℂ
    (fun v => logDirectionalDeriv (fun X => Φ (PeriodicLattice.expTwist X (V v))) (Φ (V v)) (B v)) p := by
  let W (z : P × ℂ) := PeriodicLattice.expTwist (z.2 • B z.1) (V z.1)
  have hw : W (p,0) = 1 := funext fun b => by simp [W,PeriodicLattice.expTwist,ComplexMatrix2.matExp,hv]
  have hV' : AnalyticAt ℂ (fun z : P × ℂ => V z.1) (p,0) := hV.comp (f := Prod.fst) (x := (p,(0:ℂ))) analyticAt_fst
  have hB' : AnalyticAt ℂ (fun z : P × ℂ => B z.1) (p,0) := hB.comp (f := Prod.fst) (x := (p,(0:ℂ))) analyticAt_fst
  have hW : AnalyticAt ℂ W (p,0) := by
    have h (b : Edge L n k j) : AnalyticAt ℂ (fun z : P × ℂ =>
        ComplexMatrix2.matExp (Complex.I • (z.2 • B z.1 b)) * V z.1 b) (p,0) := by
      have hb : AnalyticAt ℂ (fun z : P × ℂ => Complex.I • (z.2 • B z.1 b)) (p,0) :=
        (analyticAt_const (v := Complex.I)).smul (analyticAt_snd.smul (analyticAt_pi_iff.1 hB' b))
      exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hb).mul (analyticAt_pi_iff.1 hV' b)
    refine AnalyticAt.pi fun b => ?_; by_cases hb : b.IsPositivelyOriented
    · simpa only [W,PeriodicLattice.expTwist,if_pos hb,Pi.smul_apply] using h b
    · simp only [W,PeriodicLattice.expTwist,if_neg hb,Pi.smul_apply]
      exact ComplexMatrix2.analyticAt_inv (h b.opposite) (by simp [ComplexMatrix2.matExp,hv])
  let Z (z : P × ℂ) := Φ (W z) * (Φ (V z.1))⁻¹
  have hZ : AnalyticAt ℂ Z (p,0) := (hΦ.comp_of_eq hW hw).mul
    (ComplexMatrix2.analyticAt_inv (hΦ.comp_of_eq hV' hv) (by simp [hv,h1]))
  exact (analyticAt_const (v := Complex.I⁻¹)).smul (deriv_slice hZ)

theorem drift_analytic (hV : AnalyticAt ℂ V p) (hv : V p = 1) (hB : AnalyticAt ℂ B p)
    (y : Vertex L n k (j+1)) : AnalyticAt ℂ (fun v => contourLogDrift (V v) (B v) y) p := by
  have hf : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y :
      Set (Vertex L n k j)).Finite := Set.toFinite _
  simp only [contourLogDrift,finsum_mem_eq_finite_toFinset_sum _ hf]
  refine (analyticAt_const (v := PeriodicLattice.inverseFourthPowerWeight L)).smul
    (Finset.analyticAt_fun_sum _ fun x _ => ?_)
  exact log_derivative (V:=V) (B:=B) (Φ := fun U => PeriodicLattice.anchorMeanContourHolonomy U y x)
    (PeriodicLattice.analyticAt_anchorMeanContourHolonomy 1 y x) (TrivialFieldProof.contour_one y x) hV hv hB

theorem average_analytic {l : P → Vertex L n k j → M} (hV : AnalyticAt ℂ V p) (hv : V p = 1) (hl : ∀ x, AnalyticAt ℂ
    (fun v => l v x) p) (y : Vertex L n k (j+1)) : AnalyticAt ℂ (fun v => adjointCubeAverage (V v) (l v) y) p := by
  have hf : (PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y :
      Set (Vertex L n k j)).Finite := Set.toFinite _
  simp only [adjointCubeAverage,finsum_mem_eq_finite_toFinset_sum _ hf]
  refine (analyticAt_const (v := PeriodicLattice.inverseFourthPowerWeight L)).smul
    (Finset.analyticAt_fun_sum _ fun x _ => ?_)
  have h := (PeriodicLattice.analyticAt_anchorMeanContourHolonomy (V p) y x).comp hV
  refine (h.mul (hl x)).mul (ComplexMatrix2.analyticAt_inv h ?_)
  change IsUnit (PeriodicLattice.anchorMeanContourHolonomy (V p) y x).det
  rw [hv,show PeriodicLattice.anchorMeanContourHolonomy (1 : Edge L n k j → M) y x = 1
    from TrivialFieldProof.contour_one y x,Matrix.det_one]
  exact isUnit_one

theorem step_analytic (hD : NormalizedMeanAtOne) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (hj : j < k) (hV : AnalyticAt ℂ V p) (hv : V p = 1) (hB : AnalyticAt ℂ B p) (c : Edge L n k (j+1))
    (hc : c.IsPositivelyOriented) : AnalyticAt ℂ (fun v => meanCovariantStep (V v) (B v) c) p := by
  have h := (mean_at_one hD hL hn hj c hc).2
  have h1 : normalizedMean 1 c = 1 := (hD L hL n k j hn hj c hc).2.2.1
  have hnrm := h.comp_of_eq hV hv
  simp only [meanCovariantStep,Pi.add_apply,holLeftDifferential,covDiff,extendOddly,if_pos hc]
  exact (log_derivative h h1 hV hv hB).add (((hnrm.mul (drift_analytic hV hv hB _)).mul
      (ComplexMatrix2.analyticAt_inv hnrm (by simp [hv,h1]))).sub (drift_analytic hV hv hB _))
end YangMills.Construction.RunningCouplingSlope.MeanIteratesHolomorphicOfNear
