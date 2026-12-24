import YangMills.Calibration.ResponseAtSmallCurvature
import YangMills.Calibration.StoppedTorusTail
namespace YangMills.BranchHot
open Filter MeasureTheory ProbabilityTheory
open Construction RenormalizationStepParameters WeightedResponses ResponseInTheExpansion
open FreeEnergies TorusLumps

def StageDecayAt (Tb : ParameterAssignment) (Kr : ResponseParameters) (y : ℝ) : Prop :=
  let p := Tb.stepParameters y
  ∀ (ell A : ℝ), 8 ≤ ell → 1 ≤ A → ∀ ε > (0:ℝ),
    ∀ᶠ q : ℕ in atTop, ∀ (T : StageTower p) (S : ScoredStageTower T) (β : ℝ) (k m : ℕ),
      S.params = Kr → S.ControlledFlow β k → IsImageTower Tb y T β k → CouplingsAboveFloor p β k →
      ((2*p.side^m:ℕ):ℝ) = ell*q → 2*p.side ∣ 2*p.side^m →
      (q:ℝ)^92 ≤ flowCouplings p β k → flowCouplings p β k ≤ A*(q:ℝ)^92 →
      ∀ f : Fin 2 → FinePlaquetteFunction, StoppedWeights p.side k m ((6/5:ℝ)*q) f →
      |cov[curvatureObservable (fineWeight (f 0) (fineSide p.side k (2*p.side^m))),
           curvatureObservable (fineWeight (f 1) (fineSide p.side k (2*p.side^m)));
           wilsonLaw β (fineSide p.side k (2*p.side^m))]| ≤ ε

end YangMills.BranchHot

namespace YangMills.Solution
open MeasureTheory Filter Set
open Filter YangMills.Construction.RenormalizationStepParameters
open Construction TorusFields TorusLumps WeightedResponses FreeEnergies ResponseInTheExpansion
  RenormalizationStepParameters TheStatementsProvedTogether

/-- Outside the bad event use the uniform bound. On it, pay for the response
with the event probability and the fourth moment of the score. -/
private theorem terminal_second_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Set Ω) (R S : Ω → ℝ)
    {G A M U : ℝ} (hbad : μ.real B ≤ Real.exp (-U)) (hgood : ∀ᵐ ω ∂μ, ω ∉ B → |R ω| ≤ G)
    (hscore : Integrable (fun ω => S ω ^ 4) μ ∧ (∫ ω, S ω ^ 4 ∂μ) ≤ M)
    (hR : ∀ᵐ ω ∂μ, |R ω| ≤ A * S ω) : ∫ ω, R ω ^ 2 ∂μ ≤ G ^ 2 + A ^ 2 * (1 + M) * Real.exp (-U / 2) := by
  let t := Real.exp (-U / 2)
  have ht : 0 < t := Real.exp_pos _
  obtain ⟨D, hBD, hD, hμ⟩ := exists_measurable_superset μ B
  have hm : μ.real D ≤ Real.exp (-U) := by simpa only [measureReal_def, hμ] using hbad
  have hi := (integrable_const (μ := μ) t⁻¹).indicator hD
  have hs := hscore.1.const_mul t
  have hcost := (hi.fun_add hs).const_mul (A ^ 2)
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg (R ω))
    ((integrable_const (G ^ 2)).fun_add hcost) ?_).trans ?_
  · filter_upwards [hgood, hR] with ω hg hr
    by_cases h : ω ∈ D
    · rw [Set.indicator_of_mem h]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hr 2; rw [sq_abs, mul_pow] at hsq
      refine hsq.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A)) (le_add_of_nonneg_left (sq_nonneg G)))
      rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_inv_cancel₀ ht.ne']
      nlinarith only [sq_nonneg (t * S ω ^ 2 - 1 / 2)]
    · rw [Set.indicator_of_notMem h]; refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg fun hb => h (hBD hb)) 2
  · rw [integral_add (integrable_const _) hcost, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_add hi hs, integral_indicator_const _ hD, smul_eq_mul, integral_const_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr ht.le))
      (mul_le_mul_of_nonneg_left hscore.2 ht.le)) (sq_nonneg A))).trans_eq ?_
    have he : Real.exp (-U) = t ^ 2 := by simp only [t, Real.exp_half, Real.sq_sqrt (Real.exp_pos (-U)).le]
    rw [he, sq t, mul_assoc t, mul_inv_cancel₀ ht.ne']
    change _ = G ^ 2 + A ^ 2 * (1 + M) * t; ring

/-- The exceptional event uses exactly the marked hull and torus curvature. -/
noncomputable def terminalBad {p : StepParameters} (T : StageTower p) (k n : ℕ) [NeZero n] (t : ℝ) :
    Set (MarkedSample p k n) :=
  {w | (stageState T k n w).2.1 ≠ ∅ ∨ ∃ z i j, t < curvature (stageState T k n w).1 z i j}

open scoped Topology

/-- The score product and fourth moment have uniform bounds E and D.
Only the volume factor in the bad-event estimate still depends on q. -/
theorem eventually_small_stopped_errors (ell B C D E c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) : ∀ᶠ q : ℝ in atTop,
      ((B+1)*(ell*q)^4)^2 * (1+D) * Real.exp (-q/2) + C * Real.exp (-(c * (6/5*q))) * E ≤ ε := by
  have decay (n : ℕ) (b : ℝ) (hb : 0 < b) : Tendsto (fun q : ℝ => q^n * Real.exp (-b*q)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) b hb
  have h := ((decay 8 (1/2) (by norm_num)).const_mul (((B+1)*ell^4)^2 * (1+D))).add
    ((decay 0 (c*(6/5)) (by positivity)).const_mul (C*E))
  simp only [mul_zero, zero_add, pow_zero, one_mul] at h
  filter_upwards [h.eventually_le_const hε] with q hq
  rw [show -q/2 = -(1/2:ℝ)*q by ring, show -(c*(6/5*q)) = -(c*(6/5:ℝ))*q by ring]
  exact le_trans (le_of_eq (by ring)) hq

end YangMills.Solution

namespace YangMills.Construction.ResponseInTheExpansion
open FreeEnergies TheStatementsProvedTogether

/-- The genuine Wilson two-point covariance is bounded by the two fitted-response second
moments and an exponentially small separation error, uniformly in the stopping level. -/
theorem stoppedWilsonCovariance : AtResponseParameters separatedPairCovarianceAt :=
  separatedPairCovarianceAt_of_products
    markedMoments_below_level two_point_function_total_covariance completed_observables_bounded
    separated_supports_products_multiscale fitted_response_eq_conditional_mean

end YangMills.Construction.ResponseInTheExpansion

open MeasureTheory ProbabilityTheory Filter Set
namespace YangMills.Solution
open Construction TorusFields TorusLumps WeightedResponses FreeEnergies ResponseInTheExpansion
  RenormalizationStepParameters TheStatementsProvedTogether ReferenceCalibration

theorem stopped_covariance_vanishes : AtResponseParameters BranchHot.StageDecayAt := by
  rw [atResponseParameters_iff]
  filter_upwards [atResponseParameters_iff.mp stoppedWilsonCovariance,
    atResponseParameters_iff.mp score_mean_bound,
    atResponseParameters_iff.mp flow_states_are_ground_states,
    atResponseParameters_iff.mp (atResponseParameters_of_family GoodTerminal.fittedSuppression),
    atResponseParameters_iff.mp (atResponseParameters_of_family hull_rare_at_site),
    atResponseParameters_iff.mp (atResponseParameters_of_family
      (reference_family_of_admissible simultaneous_hot_plaquettes_rare)),
    responseFilter_admissible] with ⟨Tb, Kr, y⟩ hCov hMom hGr hGood hHull hHot hData
  let p := Tb.stepParameters y; have hfit := hData.1.fits y hData.2
  intro ell A hell hA ε hε
  obtain ⟨A₀,d,hA₀,hd,Hcov⟩ := hCov; obtain ⟨E,hE,htwo⟩ := hMom 2 (by decide)
  obtain ⟨D,hD,hfour⟩ := hMom 4 (by decide); obtain ⟨C,Hgood⟩ := hGood Kr
  have had : 0 < p.decayRate := div_pos hfit.rt_pos (by norm_num)
  have hnat : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hgzero := GoodTerminal.goodEnvelope_vanishes ell C p.decayRate had
  have hg := (hgzero.pow 2).eventually_le_const (show (0:ℝ)^2 < ε/2 by simpa using half_pos hε)
  have herr := eventually_small_stopped_errors ell Kr.C₀ A₀ D E d (ε/2) hd (half_pos hε)
  obtain ⟨a, ha, hhull⟩ := hHull; obtain ⟨C₁, t₀, xP, ht₀, hp⟩ := hHot
  have htail := eventually_small_reference_torus_tail ha hData.1.cK_pos ell C₁
  have htend : Tendsto (fun q : ℝ => ((q^16)⁻¹)^2) atTop (nhds 0) := by
    have h : Tendsto (fun q : ℝ => (q^16)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (n:=16) (by decide))
    simpa using h.pow 2
  have hgeom := stopping_torus_geometry p hA hell hfit.σ_pos
  filter_upwards [hgeom, hnat.eventually htail, hnat.eventually hg, hnat.eventually herr,
    hnat.eventually (htend.eventually (gt_mem_nhds ht₀)), hnat.eventually_ge_atTop xP,
    hnat.eventually_ge_atTop 1] with q hqgeo hqtail hqgood hqerr htq hx0 hq1
  intro T S β k m hK hS hImage hfloor hsize hdiv hlo hhi f hf
  let n := 2*p.side^m; let x := flowCouplings p β k
  let t := ((q:ℝ)^16)⁻¹; let μ := markedSampleLaw T β k n
  let Q (i : Fin 2) (w : MarkedSample p k n) := scoreMeanOver S (f i) k n (stageState T k n w)
  let F (i : Fin 2) (w : MarkedSample p k n) := fittedResponse S (f i) k n (stageState T k n w)
  have hx : (q:ℝ) ≤ x := (le_self_pow₀ hq1 (by decide : 92 ≠ 0)).trans hlo
  obtain ⟨hb,hr1,hrng,hrpos,hrn,hthr,hσ,hmass,hbase,hsep⟩ := hqgeo n x hsize hdiv hlo hhi
  obtain ⟨hprob,-⟩ := two_point_function_total_covariance p hfit hfit.depth_lt T hS.isCutoff_bottom
    hS.marksMeasurable β S.coeffs k n
  let : IsProbabilityMeasure μ := hprob
  have htpos : 0 < t := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hq1) _)
  have hEq : (T.stage k).coupling = x := (hS.isFlowStep k le_rfl).coupling_eq
  have hpBad : μ.real (terminalBad T k n t) ≤ Real.exp (-q : ℝ) := by
    have hT : IsTowerAtParameters Tb y T β k := hS.towerAtCutoff le_rfl
    have hAt : HullTrees.HullChainAtLevel Tb y 1 β k m T k n :=
      ⟨⟨hb.2, hS.isCutoff_bottom, hS.marksMeasurable, hImage⟩, le_rfl,
        by simp only [HullTrees.torusSideAtLevel, Nat.sub_self, fineSide, n, p]; rfl⟩
    have hHullAt := hhull T β k m k n hAt
    have hfield (u : MarkedSample p k n) : (stageState T k n u).1 = topField p k n u := by cases k <;> rfl
    have hres := bad_reference_torus_measure μ (fun u => (stageState T k n u).1)
      (fun u => (stageState T k n u).2.1) t (Real.exp (-(a*x)))
      (Real.exp (C₁*(Real.log x+1)*(n:ℝ)^4-Tb.coercivity*(x/q^32))) htpos.le (Real.exp_pos _).le
      (fun z => by simpa only [hEq] using hHullAt z) (by
        intro z i j hij; simp only [hfield]
        have h := hp T β k n hT hS.marksMeasurable (hx0.trans hx) hb
          {z} (by simp [HullTrees.Separated]) i j hij (t^2) (by positivity) htq.le
        simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.mem_singleton, forall_eq] at h
        convert h using 2
        dsimp [t, x, flowCouplings]; field_simp
        ring)
    exact hres.trans (hsize ▸ hqtail x hlo)
  have pair : Integrable (fun w => Q 0 w * Q 1 w) μ ∧ (∫ w, Q 0 w * Q 1 w ∂μ) ≤ E := by
    simpa only [Fin.prod_univ_two] using htwo T S β k m n f hK hS hImage rfl hb.2
  have hh := Hcov S hK hS hfloor hb hr1 hsep hf pair.1
  let good := ((ell*(q:ℝ))^4 * (|C| * Real.sqrt t + Real.exp (-(p.decayRate*q))))^2
  let bad := ((Kr.C₀+1)*(ell*(q:ℝ))^4)^2 * (1+D) * Real.exp (-(q:ℝ)/2)
  have hresp := hS.isAdmissible k le_rfl
  have hparams : (S.setup k).responseParams = Kr := (hS.params_eq k).trans hK
  have hlive := ((hGr β T S k hK hS hfloor).2 n hb).1 k le_rfl
  have hKr : Kr.Admissible p := hparams ▸ hresp.params_admissible
  have hC₀ := zero_le_one.trans (hKr.one_le_C₀ hfit.a_ge)
  have hm (i : Fin 2) : ∫ w, F i w ^ 2 ∂μ ≤ good + bad := by
    let count : ℝ := (functionSites p.side (f i) k n).card
    refine (terminal_second_moment μ (terminalBad T k n t) (F i) (Q i)
      (G := count * (|C| * Real.sqrt t + Real.exp (-(p.decayRate*q))))
      (A := (Kr.C₀+1)*count) (M := D) hpBad ?_ ?_ ?_).trans ?_
    · filter_upwards [hlive] with w hw hgoodw
      obtain ⟨hempty, hcurv⟩ : (stageState T k n w).2.1 = ∅ ∧ ∀ z i j, curvature (stageState T k n w).1 z i j ≤ t := by
        simpa [terminalBad, not_or, not_lt] using hgoodw
      change IsLiveState p (T.stage k).coupling (T.stage k).labelWeight (stageState T k n w).1
        (stageState T k n w).2.1 (stageState T k n w).2.2 at hw
      dsimp only [F]; generalize hq : stageState T k n w = state at hw hempty hcurv ⊢
      rcases state with ⟨W,Y,ω⟩; change Y = ∅ at hempty; subst Y
      exact Hgood β k n q T S (f i) W ω t hS (hq1.trans hx) hK hb
        (fun z i j _ => (hcurv z i j).trans_lt hthr) (htpos.trans hthr) hw
        (by simpa only [hEq] using hrng) hrpos hrn htpos.le hσ hmass hcurv (hf.size i)
    · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        hfour T S β k m n (fun _ => f i) hK hS hImage rfl hb.2
    · filter_upwards [hlive] with w hw
      apply _root_.YangMills.Construction.StateLaws.abs_fittedResponse_le S (f i) k n
        hC₀ hresp.price.nonneg (stageState T k n w)
      intro z
      have hsize' := hresp.bounds.size_hull n hb z _ _ _ hw (fineWeight (f i) _); rw [hparams] at hsize'
      have he : (T.stage k).depth = k := (hS.isFlowStep k le_rfl).depth_eq
      have hw' : weightNorm p.side (T.stage k).depth
          (fineWeight (f i) (fineSide p.side (T.stage k).depth n)) ≤ 1 := by rw [he]; exact hf.size i
      have hscore0 : 0 ≤ siteScore (S.setup k).score (stageState T k n w).2.1 (stageState T k n w).2.2 z :=
        WeightedResponses.siteScore_nonneg_of_nonneg hresp.price.nonneg _ _ _
      exact hsize'.trans (mul_le_of_le_one_right (add_nonneg hC₀ hscore0) hw')
    have hcard : count ≤ (n:ℝ)^4 := by
      have hh := (functionSites p.side (f i) k n).card_le_univ
      simpa [TorusSite, Fintype.card_pi, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α:=ℝ).mpr hh)
    dsimp only [good, bad]; rw [← hsize]; gcongr
  have hmean : ((∫ w, F 0 w ^ 2 ∂μ) + ∫ w, F 1 w ^ 2 ∂μ) / 2 ≤ good + bad := by linarith only [hm 0, hm 1]
  refine hh.trans ((add_le_add hmean
    (mul_le_mul_of_nonneg_left pair.2 (mul_nonneg hA₀.le (Real.exp_pos _).le))).trans ?_)
  rw [add_assoc]; exact (add_le_add hqgood hqerr).trans_eq (add_halves ε)

end YangMills.Solution
