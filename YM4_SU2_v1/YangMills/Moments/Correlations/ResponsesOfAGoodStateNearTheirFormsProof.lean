import YangMills.Moments.Correlations.MomentsOfTheColdGroundProof
import YangMills.Moments.Correlations.MeansOfFormsAtAWeight
import YangMills.Moments.Correlations.CompletedFormAcrossAStepProof
import YangMills.Response.Observables.ResponseOfAStepKeepsTheGaugeProof
import YangMills.Expansion.Observables.PartsOfTheGasAreColdMeansProof
import YangMills.Moments.Correlations.ClassicalFormsNearTheResponsesProof
noncomputable section
open Filter
namespace YangMills.Construction.MomentLaw
open StepSettings StepGas TorusFields TorusLumps StepCosts RenormalizationStepParameters
  BlockAverages ColdStepAtMirrorFrames LinearResponse MomentMethod WeightedResponses
  ResponseInTheExpansion ColdCoordinateLaw ColdImage.EvaluationMaps

section Chart
variable {R : StepSetup} {n : ℕ} [NeZero n] {V : TorusField n}

def chartGradientBound (R : StepSetup) (u : ℕ) (V : TorusField n) (δ K₀ : ℝ) : Prop :=
  ∀ (k : BondField (ChartBondIndex R.params.side u n)), (∀ b, ‖k b‖ < R.ballRadius) →
    ∀ j : Fin 3 × ChartBondIndex R.params.side u n,
    |fderiv ℝ (chartPotential R u V) k (unitVariation j) - R.coupling * ∑ r : ChartBondIndex R.params.side u n × Fin 3,
        bondCoordinateHessian (chartedEnergyAt R.params.coupling
          (frameCoordField false R.params.coupling R.anchorRadius R.frameReach (readAtLevel (torusFrame R.params.side u n) (torusFrame R.params.side u n).top V))
          (readAtLevel (torusFrame R.params.side u n) (torusFrame R.params.side u n).top V)) (j.2, j.1) r * k r.1 r.2| ≤
      K₀ * (1 + R.coupling *
        (∑ b, Real.exp (-(δ / 2 * chordBondDist (torusFrame R.params.side u n) j.2 b)) * ‖k b‖) ^ 2)
abbrev ChartNearHessian (R : StepSetup) (V : TorusField n) (lam κ Dc W K₀ δ : ℝ) : Prop :=
  IsNearHessian R.ballRadius lam R.coupling κ Dc W K₀ (chordBondDist (stepTorusFrame R n))
      (fun b b' => Real.exp (-(δ / 2 * chordBondDist (stepTorusFrame R n) b b'))) (exponentAt R n 1 V)
      (bondCoordinateHessian (chartedEnergyAt R.params.coupling
        (frameCoordField false R.params.coupling R.anchorRadius R.frameReach (topField (R := R) V))
        (topField (R := R) V)))
end Chart
theorem potentialInputs_at_parameters (hData : coldCoordinateDataStatement) :
    ForAllParameters fun Λ => Λ.table.Admissible ∧ Λ.table.floorMin ≤ Λ.floor ∧ ColdCoordinateDataAt Λ.table Λ.floor ∧
      ∃ c q, Λ.table.Compatible c ∧ StepNearHessianAt (Λ.table.stepParamsAt c q Λ.floor) := by
  refine @fun a _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, ?_⟩
  intro L _ _ T _ _ hD hS hSelected _ _ K _
  obtain ⟨y₁, h₁⟩ := hData T hD hS; obtain ⟨c, q, hcomp, hnear⟩ := hSelected
  refine ⟨max y₁ (max T.floorMin T.yC), fun y hy _ _ g _ _ k _ _ _ R d _ => ?_⟩
  obtain ⟨hy₁, hy₀, hyC⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  exact ⟨hD, hy₀, h₁ y hy₁, c, q, hcomp, (hnear y hyC).nearHessian⟩

/-- Both the derivative and the fluctuation law use this same chart and Hessian. -/
def goodStatePotentialNearHessianStatement : Prop :=
  ForAllParameters fun Λ => Λ.table.Admissible ∧ ∃ Dc W K₀ X₀ C : ℝ, 0 ≤ Dc ∧ 0 ≤ W ∧ 0 ≤ K₀ ∧ Λ.floor ≤ X₀ ∧
    ∀ S : MomentPoint Λ, X₀ ≤ S.scaleCoupling →
    ∀ (d n : ℕ) [NeZero n], d < S.logIndex → n = S.levelSide (S.lastSeparated + d + 1) →
    ∀ (V : TorusField n) (Y : Finset (TorusSite n)), S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
      let R := (S.tower.stage (S.lastSeparated + d)).toStepSetup
      let U := S.smoothedField (S.lastSeparated + d + 1) n V
      FrameWindowFacts S d n V C ∧ ColdCoordinateData R n Λ.table.lam U ∧ 1 ≤ R.coupling ∧
        ChartNearHessian R U Λ.table.lam Λ.stepParams.rt Dc W K₀ Λ.table.δ₁

theorem goodStatePotentialNearHessian (hData : coldCoordinateDataStatement) (hRow : ColdExpansionRegular)
    (hFrames : framesNearResponseStatement) : goodStatePotentialNearHessianStatement := by
  classical
  unfold framesNearResponseStatement at hFrames
  unfold goodStatePotentialNearHessianStatement
  refine ForAllParameters.mono_on (ForAllParameters.inter (potentialInputs_at_parameters hData) hFrames) ?_
  rintro Λ _ ⟨⟨hD, hy, hC, cc, q, hcmp, Dc, W, K₀, hDc, hW, hK, hN⟩, _, Xf, C, _, _, hF⟩
  refine ⟨hD, Dc, W, K₀, max Λ.floor Xf, C, hDc, hW, hK, le_max_left _ _, ?_⟩
  intro S hx d n _ hd hn V Y hg; have facts := (hF S ((le_max_right _ _).trans hx) d n hd hn V Y hg).1
  let t := S.lastSeparated + d; let R := (S.tower.stage t).toStepSetup
  let U := S.smoothedField (t + 1) n V
  have hon : R.OnParameters Λ.table Λ.floor := facts.onParameters
  have hside : Λ.table.n₀ ≤ n := (S.n₀_le_levelSide (t + 1)).trans_eq hn.symm
  have hcold : IsCold (9 / 8 * Λ.table.threshold) U := fun z μ ν h =>
    (facts.cold z μ ν h).trans_le (by linarith [hD.σ_pos])
  have hrow := hRow _ R.depth R.coupling R.functional R.density (hD.fits Λ.floor hy) rfl hon.isStep.1.1
  have htop : IsCubicTopTorus Λ.table.side R.depth Λ.table.n₀ (stepTorusFrame R n) := ⟨rfl, rfl, n, fun _ => rfl, hside⟩
  have hU : IsSmallCurvature (9 / 8 * Λ.table.threshold) (topField (R := R) U) := by
    exact SharedProofs.isSmallCurvature_readAtLevel (L := R.params.side) (t := R.depth) hcold
  obtain ⟨hxR, hN'⟩ := hN R.depth R.coupling (localFamilyOfDensity R.density)
    (stepTorusFrame R n) (topField U) hon.le_coupling hrow htop hU
  simp only [ParameterAssignment.stepParamsAt] at hN'
  rw [hcmp.2.2.1.trans hon.anchorRadius_eq.symm, hcmp.2.1, hcmp.1] at hN'
  exact ⟨facts, hC R hon n hside U hcold, hxR, hN'⟩

end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
namespace ForgetsRotatedField
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]

open StepSettings TorusFields ClusterExpansionOfAStep.DeepCutoff
private theorem reads_eq_of_agree {s : StepSettings.ChartSetting R n} {U : TorusFields.TorusField n} {o : TorusFields.TorusSite n} {k mm : ℕ}
    (hkm : k ≤ mm) (hfit : R.params.Admissible) (hn : 2 ≤ n) (hc : s.free ⊆ StepCosts.chartBonds R.params.side n)
    (hk : 1 ≤ k)
    (hag : StepSettings.SettingsAgreeNear s (StepSettings.coldChartSetting R U) o o mm) {η : StepSettings.FreeCoords s.free}
    {A : Finset (TorusFields.TorusSite (n * R.params.side))} {M : ℝ}
    {f : TorusFields.TorusField (n * R.params.side) → Finset (TorusFields.TorusSite (n * R.params.side)) → ℝ}
    (hA : ∀ z ∈ A, TorusFields.supDist z (StepSettings.fineSite R.params.side o 0 0) + 1 + R.params.side ≤ R.params.side * k)
    (hf : ReadsBasedGaugeInvariantly A M f) : f (s.field η) s.support = f ((StepSettings.coldChartSetting R U).field
      (extendByIndex (coldChartSetting R U) o k (s.coordsByIndex o η))) ∅ := by
  let y := fineSite R.params.side o 0 0
  have h0 := BlockAverages.centredCube_origin (Nat.pos_of_ne_zero (NeZero.ne R.params.side))
  have repr (z) (hz : z ∈ A) : ∃ h oo : Fin 4 → ℤ, oo ∈ BlockAverages.centredCube R.params.side ∧
      (∀ i, |h i| + 1 ≤ (k : ℤ)) ∧ z = fineSite R.params.side o h oo := by
    have hd : OffsetInBox (R.params.side * k - R.params.side) (MirrorDensities.offset y z) := fun i =>
      (MirrorDensities.abs_offset_le y z i).trans (by
        exact_mod_cast (show TorusFields.supDist z y ≤ R.params.side * k - R.params.side from by
          have := hA z hz; dsimp [y]
          omega))
    obtain ⟨h, oo, ho, hh, he⟩ := BlockOffsets.exists_fineSite_add hfit.L_odd hk h0 hd
    refine ⟨h, oo, ho, hh, ?_⟩; simpa only [zero_add, y, MirrorDensities.add_siteOfInt_offset] using he n o 0
  refine hf.depends _ _ _ _ (fun c hz _ => ?_) ?_
  · obtain ⟨h, oo, ho, hh, he⟩ := repr c.1 hz; rw [he]
    exact BlockOffsets.field_fineSite_eq hfit.L_odd hn hn hc hag hkm
      (fun q hq => (coordsAgreeNear_extendByIndex (s := coldChartSetting R U) (s' := s)
        (Y := o) (Y' := o) hfit.L_odd hag.lt_extent' (fun b hb => (hag.free_iff b hb).symm) hkm η q hq).symm)
      h oo c.2 ho hh
  · ext z; simp only [Finset.mem_inter, Finset.notMem_empty, false_and, iff_false, not_and]
    intro hz hzA; obtain ⟨h, oo, ho, hh, rfl⟩ := repr z hzA
    have := (hag.support_iff h oo (fun i => by have := hh i; omega) ho).mp hz
    exact Finset.notMem_empty _ this
end ForgetsRotatedField
open ForgetsRotatedField ResponseInTheExpansion.StepResponseGauge ClusterExpansionOfAStep.DeepCutoff
open ResponseInTheExpansion.CasesAwayFromBall StepSettings StepGas TorusLumps
open WeightedResponses (IsMeasurableCaseFunction chartDensity configSetting lawDensity_partPotential_one)
open ResponseInTheExpansion (blocksNearFreeCores quietSettingAgreement)
private theorem based_case_invariant (R : StepSettings.StepSetup) {n : ℕ} [NeZero n]
    {A : Finset (TorusFields.TorusSite (n * R.params.side))} {M : ℝ}
    {f : TorusFields.TorusField (n * R.params.side) → Finset (TorusFields.TorusSite (n * R.params.side)) → ℝ}
    (hf : ReadsBasedGaugeInvariantly A M f) :
    WeightedResponses.IsGaugeInvariantCase (R := R) (n := n) (fun W Yt _ _ _ => f W Yt) := by
  intro W Yt _ _ _ u _ _ hcentres; refine hf.based_invariant u ?_ W Yt
  have hc := hcentres 0
  have hLpos : 0 < R.params.side := NeZero.pos _
  have he : (((R.params.side - 1) / 2 : ℕ) : ℤ) = ((R.params.side : ℤ) - 1) / 2 := by omega
  simp only [StepSettings.blockSite, Pi.zero_apply, ZMod.cast_zero, mul_zero, zero_add, he, sub_self] at hc
  change u (TorusFields.siteOfInt (0 : Fin 4 → ℤ)) = 1 at hc; rwa [TorusLumps.siteOfInt_zero_offset] at hc

private theorem quietWindowBounds {r d m n : ℕ} (hd : d = r / 2048) (hr : 2 ^ 40 ≤ r)
    (hrm : 2 ^ 12 * r ≤ m) (hmn : 8 * m ≤ n) :
    0 < d ∧ r ≤ m - d - 1 ∧ 2 ≤ n ∧ 1 ≤ m / 8 ∧ m / 8 ≤ m - d - 1 ∧
    2 * (m - d - 1) + 2 < n ∧ m / 8 ≤ (m - d - 1) / 4 ∧
    d + 1 < m ∧ 4 * d + 5 < n ∧ 2 * m + 2 < n := by omega

theorem forgetsRotatedField_holds (hCM₀ : WeightedResponses.caseMeanEqGasMeanStatement) (hCol₀ : ClusterExpansionOfAStep.GasColumnsSmall)
    (hGr₀ : StepGas.HullStateIsHotCase)
    (hS₀ : ClusterExpansionOfAStep.LocalMeansClose) (hCold₀ : StepSettings.ColdChartSettingIsAdmissible)
    (hU : WeightedResponses.boundedCaseFunctionIntegrableStatement) (hFg : StepFrames.FrameCovariance)
    (hHaar : FieldHaar.HaarInvariantUnderSymmetries)
    (hLab : ClusterExpansionOfAStep.CoarseLabelsStandard) (hZ : ClusterExpansionOfAStep.CoarseWeightZeroOfFactorZero) :
    forgetsRotatedFieldStatement := by
  refine AtSmallStepRate.mono ((AtSmallStepRate.and hCM₀ hCol₀).and hS₀) ?_
  rintro T hT ⟨⟨⟨y1, h1⟩, ⟨y2, h2⟩⟩, ⟨y4, h4⟩⟩
  obtain ⟨y5, h5⟩ := hGr₀ T hT; obtain ⟨y7, h7⟩ := hCold₀ T hT
  refine ⟨max (max (max y1 y2) y4) (max y5 y7),
    fun y hy R hOn hF hx n m _ V U q o g hb hull hpos hrm hmn hdis hUc hbase hUg A M f hA hf => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨e1, e2⟩, e4⟩, e5, e7⟩ := hy
  have hfit := hF.admissible; have hLpos : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne _)
  have hm₀def : R.frameReach = R.range / 2048 := rfl
  have hrL : 2 ^ 40 ≤ R.range := (Nat.le_mul_of_pos_right _ hLpos).trans hF.range_ge_side
  obtain ⟨hm₀pos, hrm₁, hn2, hk1, hkm, hself, hk4, hreach, hside₁, hside₂⟩ :=
    quietWindowBounds hm₀def hrL hrm hmn
  have hr' : (R.range : ℝ) / (4 * T.side) ≤ ((m - R.frameReach - 1 : ℕ) : ℝ) := by
    rw [← hOn.side_eq]
    exact (div_le_self (Nat.cast_nonneg R.range)
      (by linarith [(show (1 : ℝ) ≤ R.params.side by exact_mod_cast hLpos)] : (1 : ℝ) ≤ 4 * R.params.side)).trans
        (Nat.cast_le.mpr hrm₁)
  have hTn : T.n₀ ≤ n := hOn.n₀_eq ▸ hb.coarse_floor
  have hσ0 : 0 < R.params.threshold := hfit.σ_pos
  let k := m / 8; let s := StepSettings.coldChartSetting R U
  let test (z : StepSettings.NearBondIndex → EuclideanSpace ℝ (Fin 3)) := f (s.field (extendByIndex s o k z)) ∅
  have hFm : Measurable test :=
    (hf.measurable ∅).comp ((ClusterExpansionOfAStep.ChartSetting.measurable_field _).comp (measurable_extendByIndex s o k))
  have hdep : StepSettings.DependsWithin R.params.side k test :=
    fun z z' h => congrArg (fun η => f (s.field η) ∅) (extendByIndex_congr s o le_rfl h)
  have hcoldU : TorusFields.IsCold (9 / 8 * R.params.threshold) U := fun x μ ν h => (hUc x μ ν h).trans_le (by linarith)
  have hsU : s.IsAdmissible := h7 y e7 R hOn n hTn U (by rw [← hOn.threshold_eq]; exact hcoldU)
  have hread (t : ChartSetting R n) (ht : t.IsAdmissible) (hag : SettingsAgreeNear t s o o (m - R.frameReach - 1)) :
      weightedMean (chartDensity t) (fun η => f (t.field η) t.support) = localTestMean t o test :=
    WeightedMean.congr_support fun η _ => reads_eq_of_agree hkm hfit hn2 ht.subset_chart hk1 hag (η := η) hA hf
  have hread0 : coldExpectation R U (fun η => f (s.field η) ∅) = localTestMean s o test :=
    hread s hsU (settingsAgreeNear_refl s hsU o hself)
  have hFF := hOn.coldChainFits hT
  let Vg := TorusFields.gaugeTransform g V; let qg := q.gaugeTransform g
  let Hf : WeightedResponses.CaseFunction R n := fun W Yt _ _ _ => f W Yt
  have hL := hLab R (le_trans (by norm_num) hfit.L_ge)
  have hsit : StepMarks.IsStepSituation R.params R.nextRange V
      (Finset.univ \ TorusLumps.thickening LumpContours.lumpRange (TorusLumps.torusHotSites R.params V))
      (StepSettings.hotCoreSites R V) R.params.threshold := Or.inl ⟨hb, rfl, rfl, rfl⟩
  have he := ClusterExpansionOfAStep.coarseStateWeight_gauge hL hF hFF hFg TorusLumps.KernelGaugeInvariance.holds hHaar hb.coarse_floor V hsit g q
  have he' := caseIntegral_gauge hL hF hFF hFg TorusLumps.KernelGaugeInvariance.holds hHaar hb.coarse_floor V hsit g q Hf Hf
    (fun W Yt _ _ _ _ _ => hf.based_invariant _ hbase W Yt)
  have hC' : StepSettings.hotCoreSites R Vg = StepSettings.hotCoreSites R V := by
    unfold Vg StepSettings.hotCoreSites TorusLumps.torusHotSites
    rw [ClusterExpansionOfAStep.torusHotLumps_gaugeTransform (R := R) hfit hb.1]
  have hg : WeightedResponses.caseMean R (StepSettings.hotCoreSites R Vg) Vg qg Hf =
    WeightedResponses.caseMean R (StepSettings.hotCoreSites R V) V q Hf := by
    rw [hC']; exact congrArg₂ (· / ·) he' he
  have hp : 0 < StepSettings.coarseStateWeight R (StepSettings.hotCoreSites R Vg) Vg qg := by
    rw [hC']; exact hpos.trans_eq he.symm
  have hHull : TorusLumps.IsHullState R.params R.nextRange Vg qg.1 :=
    (ClusterExpansionOfAStep.isHullState_gaugeTransform_iff (R := R) hfit hb.1 g V _ _).mpr hull
  have hu : TorusLumps.FieldsAgreeNear Vg U o o m := by
    rintro ⟨v, i⟩ ⟨hv, hi⟩; apply Eq.symm
    refine hUg (TorusLumps.bondFrom o (v, i)) (ResponseInTheExpansion.QuietAgreement.add_mem_supBall o hv) ?_
    change o + TorusFields.siteOfInt v + TorusFields.unitStep n i ∈ _
    rw [TorusLumps.unitStep_eq_siteOfInt, add_assoc, ← TorusFields.siteOfInt_add]
    exact ResponseInTheExpansion.QuietAgreement.add_mem_supBall o hi
  have hnear : DependsWithin T.side ((m - R.frameReach - 1) / 4) test := by
    rw [← hOn.side_eq]
    exact @fun z z' hag => hdep z z' fun i hi => hag i
      ⟨fun j => (hi.1 j).trans (by exact_mod_cast hk4), hi.2⟩
  let G := hotCaseGround R Vg qg
  have hΦ : ∀ X ∈ chainComponents R.nextRange qg.1, coarseFactor Vg qg X ≠ 0 :=
    fun X hX h0 => hp.ne' (hZ R hF n hb Vg qg hHull ⟨X, hX, h0⟩)
  have hG : G.IsCanonicalGround := Or.inr (h5 y e5 R hOn hF n hb Vg qg hHull hΦ)
  obtain ⟨hNM, -, -, hratio, hbounds⟩ := ClusterExpansionOfAStep.partitionRatioBounds R n G T.gasRate (h2 y e2 R hOn hx n G hG)
  have hfin : coarseStateMass R (hotCoreSites R Vg) Vg qg ≠ ⊤ := (ENNReal.toReal_ne_zero.mp hp.ne').2
  have hHm : IsMeasurableCaseFunction Hf := fun Yt _ _ => (hf.measurable Yt).comp measurable_fst
  have hint := hU R hF n hb.coarse_floor _ _ _ hfin Hf M hHm (fun W Yt _ _ _ => hf.abs_le W Yt)
  have hcm := h1 y e1 R hOn hx n G hG
  have hgiCase : WeightedResponses.IsGaugeInvariantCase Hf := based_case_invariant R (n := n) hf
  obtain ⟨hgi, hmean⟩ := hcm.expectation Hf hHm hgiCase hint; have hprob := hcm.prob
  have hFB (z) : |test z| ≤ M := hf.abs_le _ _; have hM : 0 ≤ M := (abs_nonneg _).trans (hFB 0)
  have hMB : |localTestMean s o test| ≤ M :=
    WeightedMean.abs_le hM (ResponseInTheExpansion.FarSpin.chartDensity_nonneg _) (fun _ _ => hFB _)
  change |WeightedResponses.caseMean R (hotCoreSites R V) V q Hf - coldExpectation R U (fun η => f (s.field η) ∅)| ≤ _
  rw [← hg, hread0]
  change |WeightedResponses.caseMean R G.cut G.coarse G.state Hf - _| ≤ _; rw [hmean]
  unfold WeightedResponses.gasExpectationOfCase GasGround.expectation
  refine abs_integral_sub_le_of_rare hgi (blocksNearFreeCores R.params.side R.range (ResponseInTheExpansion.supBall o m))
    G.NoSpinMeets hNM (fun Y _ => ?_) ?_ ?_ hMB (by positivity) hM
  · rw [hratio ∅ Y]; exact (hbounds ∅ Y).1
  · filter_upwards [hcm.ae] with σ hσ' hσ
    have ht := hcm.settings σ hσ'.1
    have hag := quietSettingAgreement R n m Vg U qg (G.familyOf σ) o hfit hm₀pos
      hreach hside₁ hside₂ hHull hdis (fun _ hθ => core_disjoint_of_quiet hσ hθ) hu
    change |weightedMean (chartDensity (configSetting G σ))
      (fun η => f ((configSetting G σ).field η) (configSetting G σ).support) - _| ≤ _
    rw [hread (configSetting G σ) ht hag]
    have hclose := h4 y e4 R hOn n n hTn hTn _ _ o o (m - R.frameReach - 1) ht hsU hag hr' _ _
      (ClusterExpansionOfAStep.AlikePotentials.part_potential 1 zero_le_one le_rfl) test (2 * M) hFm hnear
      (fun z z' _ _ => (abs_sub _ _).trans ((add_le_add (hFB z) (hFB z')).trans_eq (two_mul _).symm))
    simpa only [lawDensity_partPotential_one] using hclose
  · exact Filter.Eventually.of_forall fun σ =>
    WeightedMean.abs_le hM (ResponseInTheExpansion.FarSpin.chartDensity_nonneg _) (fun _ _ => hf.abs_le _ _)
end YangMills.Construction.MomentLaw
namespace YangMills.Construction.MomentLaw
open TorusFields BlockAverages WeightedResponses AbelianSecondOrder UnitSphereBounds
variable {n : ℕ} [NeZero n] {G : TorusField n → ℝ} {B : TorusBond n → imaginaryQuaternions}

private theorem expField_zero : expField 0 B = trivialField n := funext fun x => funext fun i => by
  simp [expField, trivialField, TorusFields.expUnit_zero]

private theorem alongForm_iteratedDeriv (hC : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ContDiffThreeAt G (expField v B)) :
    (∀ v ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 (fun t => G (expField t B)) v) ∧
    ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, j ≤ 3 → iteratedDeriv j (fun t => G (expField t B)) v =
        ∑ c : Fin j → TorusBond n, mixedDeriv G (expField v B) c (B ∘ c) := by
  let a : TorusBond n → ℝ := fun _ => 1
  have hfield (v : ℝ) : expField v B = fieldAlongByBond B (v • a) := by
    funext x i; simp [expField, fieldAlongByBond, a]
  have hc (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : ContDiffThreeAt G (fieldAlongByBond B (v • a)) :=
    hfield v ▸ hC v hv.1 hv.2
  have hs (v) (hv) := contDiffAt_valueAlongByBond G B (v • a) (hc v hv)
  rw [show (fun t => G (expField t B)) = fun t => valueAlongByBond G B (t • a) from
    funext fun t => congrArg G (hfield t)]
  refine ⟨fun v hv => (hs v hv).comp (f := fun t : ℝ => t • a) v
    (contDiffAt_id.smul contDiffAt_const), fun v hv j hj => ?_⟩
  rw [iteratedDeriv_along_line _ a v hj (hs v hv), multilinear_apply_const_eq_sum, hfield v]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mixedDeriv_fieldAlongByBond G B (v • a) (hc v hv) hj c]; simp [a]

private theorem sum_mixedDeriv_le {j : ℕ} {V : TorusField n} (B : TorusBond n → imaginaryQuaternions)
    {D : (Fin j → TorusBond n) → ℝ} (hD : ∀ c X, AreUnitVectors X → |mixedDeriv G V c X| ≤ D c) :
    |∑ c : Fin j → TorusBond n, mixedDeriv G V c (B ∘ c)| ≤ ∑ c : Fin j → TorusBond n, (∏ i, ‖B (c i)‖) * D c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  let X (i : Fin j) := normalizeWith unitGenerator (B (c i))
  have hu : AreUnitVectors X := fun _ => norm_normalizeWith unitGenerator TrivialHessian.norm_unitGenerator _
  have he : B ∘ c = fun i => ‖B (c i)‖ • X i := funext fun _ => (norm_smul_normalizeWith unitGenerator _).symm
  have hn : 0 ≤ ∏ i, ‖B (c i)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [he, mixedDeriv_scale_directions, smul_eq_mul, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hD c X hu) hn

theorem abs_expField_sub_trivial_le_of_deriv {E : ℝ} (hC : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ContDiffThreeAt G (expField v B))
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ (b : Fin 1 → TorusBond n) X, AreUnitVectors X →
      |mixedDeriv G (expField v B) b X| ≤ E) :
    |G (expField 1 B) - G (trivialField n)| ≤ E * ∑ b, ‖B b‖ := by
  obtain ⟨hs, he⟩ := alongForm_iteratedDeriv hC
  rw [← expField_zero (B := B), ← Real.norm_eq_abs]
  let F : ℝ → ℝ := fun v => G (expField v B)
  refine norm_image_sub_le_of_norm_deriv_le_segment_01' (f := F) (f' := deriv F)
    (fun v hv => ((hs v hv).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt) (@fun v hv => ?_)
  have hv' := Set.Ico_subset_Icc_self hv; rw [Real.norm_eq_abs, ← iteratedDeriv_one, he v hv' 1 (by decide)]
  refine (sum_mixedDeriv_le B (D := fun _ : Fin 1 → TorusBond n => E) (hD v hv'.1 hv'.2)).trans_eq ?_
  rw [← Finset.sum_mul, mul_comm]; simp only [Fin.prod_univ_one]
  exact congrArg (E * ·) (Equiv.sum_comp (Equiv.funUnique (Fin 1) (TorusBond n)) (fun b => ‖B b‖))

theorem taylorAlongForm (D : (Fin 3 → TorusBond n) → ℝ) (hC : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ContDiffThreeAt G (expField v B))
    (hD : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ c X, AreUnitVectors X → |mixedDeriv G (expField v B) c X| ≤ D c)
    (hF : HasQuadraticFormAtIdentity G) : |G (expField 1 B) - G (trivialField n) -
        1 / 2 * colourEval (hessianAtIdentity G) (toColourForm B) (toColourForm B)| ≤
      ∑ c : Fin 3 → TorusBond n, (∏ l, ‖B (c l)‖) * D c := by
  obtain ⟨hφ, he⟩ := alongForm_iteratedDeriv hC
  let φ : ℝ → ℝ := fun v => G (expField v B)
  have h3 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedDeriv 3 φ v| ≤ ∑ c : Fin 3 → TorusBond n, (∏ l, ‖B (c l)‖) * D c := by
    rw [he v hv 3 le_rfl]; exact sum_mixedDeriv_le B (hD v hv.1 hv.2)
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have d1 : iteratedDeriv 1 φ 0 = 0 := by
    rw [he 0 h0 1 (by decide), expField_zero]; exact Finset.sum_eq_zero fun c _ => hF.1 c (B ∘ c)
  let q := hessianAtIdentity G
  have d2 : iteratedDeriv 2 φ 0 = colourEval q (toColourForm B) (toColourForm B) := by
    rw [he 0 h0 2 (by decide), expField_zero]
    have hterm (l : Fin 2 → TorusBond n) : mixedDeriv G (trivialField n) l (B ∘ l) =
        ∑ c : Fin 3, imaginaryComponent c (B (l 0)) * q (l 0) (l 1) * imaginaryComponent c (B (l 1)) := by
      have ec : l = ![l 0, l 1] := by funext m; fin_cases m <;> rfl
      have eX : B ∘ l = ![B (l 0), B (l 1)] := by funext m; fin_cases m <;> rfl
      rw [eX, ec, hF.2.2.2, Finset.sum_mul]; exact Finset.sum_congr rfl fun c _ => mul_right_comm _ _ _
    simp only [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    let f (b b' : TorusBond n) := imaginaryComponent c (B b) * q b b' * imaginaryComponent c (B b')
    change ∑ l : Fin 2 → TorusBond n, f (l 0) (l 1) = ∑ b, ∑ b', f b b'; rw [← Fintype.sum_prod_type' (f := f)]
    exact Equiv.sum_comp (finTwoArrowEquiv (TorusBond n)) (fun p => f p.1 p.2)
  have t := taylor_second_order_bound φ zero_lt_one hφ h3; rw [d1, d2] at t
  have hn := (abs_nonneg _).trans (h3 0 h0)
  simpa only [φ, expField_zero, mul_zero, sub_zero, one_pow, mul_one] using
    t.trans (div_le_self (mul_nonneg hn (by positivity)) (by norm_num))
end YangMills.Construction.MomentLaw
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps WeightedResponses
open BlockAverages hiding unitStep
/-- Spend one third of the decay on each bond.  The whole Taylor majorant
is then the cube of a single weighted sum of the cutoff coordinates. -/
private theorem sum_triple_bonds_weight_le {p : TorusLumps.StepParameters} (hr : 0 < p.weightRate) : ∃ Cs : ℝ,
    0 ≤ Cs ∧ ∀ {n : ℕ} [NeZero n] (y : TorusSite n) {R v C : ℝ} (B : TorusBond n → imaginaryQuaternions),
    0 ≤ R → 0 ≤ v → 0 ≤ C → (∀ b, ‖B b‖ ≤ 4 * v * (R + 1 + (TorusFields.supDist b.1 y : ℝ))) → ∑ c : Fin 3 →
    TorusBond n, (∏ l, ‖B (c l)‖) * (C / p.weight (supportDiam y c)) ≤ 64 * v ^ 3 * C * (Cs * (R + 1) ^ 3) := by
  let θ := p.weightRate / 3
  have hθ : 0 < θ := by unfold θ; positivity
  let Z := (2 * (((1 : ℕ) : ℝ) + 1) / θ + 1) ^ 1 * (4 * ExponentialSums.expLatticeSum (θ / 2))
  refine ⟨(max Z 0) ^ 3, by positivity, fun {n} _ y {R v C} B hR hv hC hB => ?_⟩
  let f (b : TorusBond n) := ‖B b‖ * Real.exp (-θ * TorusFields.supDist b.1 y)
  have hsum : ∑ b, f b ≤ 4 * v * (R + 1) * max Z 0 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((LatticeSums.sum_torusBonds_pow_mul_exp_le hθ 1 y).trans (le_max_left _ _)) (by positivity))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
    rw [pow_one, ← mul_assoc, mul_assoc (4 * v)]
    exact mul_le_mul_of_nonneg_right ((hB b).trans (mul_le_mul_of_nonneg_left
      (by nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ TorusFields.supDist b.1 y)]) (by positivity))) (Real.exp_pos _).le
  refine le_trans (b := C * (∑ b, f b) ^ 3) ?_ ?_
  · rw [Fintype.sum_pow, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ => ?_
    unfold f; rw [Finset.prod_mul_distrib, mul_left_comm C, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left ((MirrorDensities.div_weight_le_mul_exp p hC _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hd : -p.weightRate * (supportDiam y c : ℝ) =
        ∑ _ : Fin 3, -θ * (supportDiam y c : ℝ) := by simp [θ]; ring
    rw [hd]; refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hθ.le)
    rw [supDist_comm]; exact_mod_cast MirrorDensities.supDist_le_supportDiam y c l
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun b _ => by unfold f; positivity) hsum 3) hC).trans_eq ?_
    ring
private theorem colourEval_sub {n : ℕ} [NeZero n] (q q' : BondBilinear n) (X : ColourForm n) :
    colourEval (fun b b' => q b b' - q' b b') X X = colourEval q X X - colourEval q' X X := by
  simp only [colourEval, bilinearEval, mul_sub, sub_mul, Finset.sum_sub_distrib]
-- Floors
private theorem eventually_floor_bounds {σ a : ℝ} (hσ : 0 < σ) : ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
    64 * x ^ (-(1 / 4) : ℝ) < σ ∧ a ≤ x ^ ((1 : ℝ) / 100) ∧ 8 * x ^ ((1 : ℝ) / 50) + 3 < x ^ 4 := by
  have e1 : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-(1 / 4) : ℝ) < σ / 64 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ x : ℝ in Filter.atTop, a ≤ x ^ ((1 : ℝ) / 100) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop a
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max X 3, (by norm_num : (1 : ℝ) ≤ 3).trans (le_max_right _ _), fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨p1, p2⟩ := hX x ((le_max_left _ _).trans hx); refine ⟨by linarith, p2, ?_⟩
  · have h1 := calc x ^ ((1 : ℝ) / 50) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    suffices h2 : 27 * x ≤ x ^ 4 by nlinarith
    · nlinarith [(pow_le_pow_left₀ (by norm_num) hx3 3 : (3 : ℝ) ^ 3 ≤ x ^ 3)]
private theorem abs_sum_sub_half_sum_le {ι : Type} (A : Finset ι) {a b sc : ι → ℝ} {E Ka Kb Cs r v xh : ℝ}
    (hE : 0 ≤ E) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) (hCs : 0 ≤ Cs) (hr : 1 ≤ r) (hv : 0 ≤ v)
    (hxh : 0 ≤ xh) (hsc : ∀ y ∈ A, 0 ≤ sc y)
    (h1 : ∀ y ∈ A, |a y - 1 / 2 * b y| ≤ (1 + sc y) * E + Ka * r ^ 3 * v ^ 3 + Kb * r ^ 2 * xh * v ^ 2)
    (hA : (A.card : ℝ) ≤ Cs * r ^ 4) : |∑ y ∈ A, a y - 1 / 2 * ∑ y ∈ A, b y| ≤
        Cs * (Ka + Kb + 1) * (r ^ 7 * v ^ 3 + r ^ 6 * xh * v ^ 2 +
          r ^ 4 * E * (1 + (A.card : ℝ)⁻¹ * ∑ y ∈ A, sc y)) := by
  have hS : 0 ≤ ∑ y ∈ A, sc y := Finset.sum_nonneg hsc
  set N := 1 + (A.card : ℝ)⁻¹ * ∑ y ∈ A, sc y with hN
  have hsum : ∑ y ∈ A, (1 + sc y) = (A.card : ℝ) * N := by
    have he := Finset.card_mul_expect A sc
    rw [Finset.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm _ ((A.card : ℝ)⁻¹)] at he
    simp only [N, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, mul_one, he]
  let K := Ka + Kb + 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  simp only [Finset.sum_const, nsmul_eq_mul]; rw [← one_mul ((A.card : ℝ) * N * E)]
  calc
    _ ≤ K * (Cs * r ^ 4 * N * E) + Cs * r ^ 4 * (K * r ^ 3 * v ^ 3) + Cs * r ^ 4 * (K * r ^ 2 * xh * v ^ 2) := by
      dsimp [K]
      gcongr <;> linarith
    _ = _ := by unfold K; ring
variable {n : ℕ} [NeZero n] in
private theorem norm_cutoffCoords_le {p : _root_.YangMills.Construction.TorusLumps.StepParameters} {W : TorusField n} {o y : TorusSite n} {m rd : ℕ} {v : ℝ}
    (hm : 1 ≤ m) (hv : 0 ≤ v) (cut1 : ∀ c : TorusBond n, c.1 ∈ ResponseInTheExpansion.supBall o (2 * m) →
      c.1 + unitStep n c.2 ∈ ResponseInTheExpansion.supBall o (2 * m) →
      ‖(axialCoords p W o c : Quaternion ℝ)‖ ≤ 4 * ((TorusFields.supDist c.1 o : ℝ) + 1) * v)
    (hyo : TorusFields.supDist y o ≤ rd) (b : TorusBond n) :
    ‖cutoffCoords p W o m b‖ ≤ 4 * v * ((rd : ℝ) + 1 + (TorusFields.supDist b.1 y : ℝ)) := by
  have hd : (TorusFields.supDist b.1 o : ℝ) ≤ (TorusFields.supDist b.1 y : ℝ) + rd := by
    have := (supDist_triangle b.1 y o).trans (Nat.add_le_add_left hyo _); exact_mod_cast this
  refine (CutoffProfile.norm_cutoffCoords_bounds p W o hm hv cut1 b).1.trans ?_
  rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
private theorem abs_sub_half_le_of_three {a b c d e1 e2 e3 : ℝ} (h1 : |a - b| ≤ e1) (h2 : |b - 1 / 2 * c| ≤ e2)
    (h3 : |c - d| ≤ e3) : |a - 1 / 2 * d| ≤ e1 + e2 + 1 / 2 * e3 := by
  obtain ⟨p1, q1⟩ := abs_le.1 h1; obtain ⟨p2, q2⟩ := abs_le.1 h2
  exact match abs_le.1 h3 with | ⟨p3, q3⟩ => abs_le.2 ⟨by linarith, by linarith⟩
section Point
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem abs_centeredHull_sub_centeredResponse_le (t n : ℕ) [NeZero n]
    {y : TorusSite n} {h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)}
    {q : StageState S.tower t n} {g : TorusSite n → UnitQuaternion} {m' : ℕ}
    (hrow : (S.resp t).HasControl) (hb : IsBlockTorusSide Λ.stepParams n) (hn₀ : Λ.stepParams.n₀ ≤ n)
    (hlive : IsLiveState Λ.stepParams (S.tower.stage t).coupling (S.tower.stage t).labelWeight q.1 q.2.1 q.2.2)
    (hcold : IsCold Λ.stepParams.threshold (S.smoothedField t n q.1))
    (cut4 : ∀ c : TorusBond n, c.1 ∈ ResponseInTheExpansion.supBall (S.originSite t n) S.rangeSq →
      c.1 + unitStep n c.2 ∈ ResponseInTheExpansion.supBall (S.originSite t n) S.rangeSq →
      S.smoothedField t n q.1 c.1 c.2 = ResponseInTheExpansion.gaugeTransform g q.1 c)
    (hnh : Disjoint q.2.1 (ResponseInTheExpansion.supBall (S.originSite t n) (8 * S.rangeSq)))
    (hyo : TorusFields.supDist y (S.originSite t n) ≤ S.radius) (hmle : m' + S.radius ≤ S.rangeSq)
    (hrange : (clusterRange (S.tower.stage t).coupling : ℝ) / 64 ≤ m') (hside : 2 * m' + 2 < n) :
    |centeredHullResponse (S.resp t).cold (S.resp t).hull n y q.1 q.2.1 q.2.2 h -
        centeredResponse (S.resp t).cold n y (S.smoothedField t n q.1) h| ≤
      (1 + siteScore (S.resp t).score q.2.1 q.2.2 y) * Real.exp (-Λ.stepParams.decayRate * m') *
        weightNorm Λ.stepParams.side (S.tower.stage t).depth h := by
  let W' := TorusFields.gaugeTransform (fun z => (g z)⁻¹) (S.smoothedField t n q.1)
  have hW' : IsCold Λ.stepParams.threshold W' := fun x μ ν hμ => by
    simpa only [W', TorusFields.curvature_gaugeTransform] using hcold x μ ν hμ
  have hres : centeredResponse (S.resp t).cold n y W' h =
      centeredResponse (S.resp t).cold n y (S.smoothedField t n q.1) h := by
    unfold centeredResponse; rw [hrow.bounds.cold_gauge _ hn₀ y _ _ hcold h]
  have hmem (e : Fin 4 → ℤ) (he : OffsetInBox m' e) :
      y + siteOfInt e ∈ ResponseInTheExpansion.supBall (S.originSite t n) S.rangeSq := by
    have hd := supDist_add_siteOfInt_le y e m' fun i => Int.ofNat_le.mp (by simpa only [Int.abs_eq_natAbs] using he i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_le.mpr
      ((TorusFields.supDist_triangle_left _ y _).trans ((Nat.add_le_add hd hyo).trans hmle))⟩
  have hnot : ∀ e : Fin 4 → ℤ, OffsetInBox m' e → y + siteOfInt e ∉ q.2.1 := fun e he hz =>
    Finset.disjoint_left.1 hnh hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (hmem e he)).2.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))⟩)
  have hagree : FieldsAgreeNear q.1 W' y y m' := by
    rintro ⟨e, i⟩ ⟨h1, h2⟩
    have c2 : y + siteOfInt e + unitStep n i ∈ ResponseInTheExpansion.supBall (S.originSite t n) S.rangeSq := by
      have := hmem (e + Pi.single i 1) h2
      rwa [siteOfInt_add, ← TorusLumps.unitStep_eq_siteOfInt, ← add_assoc] at this
    show q.1 (y + siteOfInt e) i = (g (y + siteOfInt e))⁻¹ *
      S.smoothedField t n q.1 (y + siteOfInt e) i * ((g (y + siteOfInt e + unitStep n i))⁻¹)⁻¹
    rw [cut4 (y + siteOfInt e, i) (hmem e h1) c2]; simp [ResponseInTheExpansion.gaugeTransform, mul_assoc]
  let ω' : (∅ : Finset (TorusSite n)) → (S.tower.stage t).labels.Ω := fun z => (Finset.notMem_empty _ z.2).elim
  have hsa : StatesAgreeNear Λ.stepParams q.1 W' q.2.1 ∅ q.2.2 ω' y y m' := by
    refine ⟨hside, hside, hagree, fun e he => ⟨fun hz => absurd hz (hnot e he), fun hz => by simp at hz⟩, ?_, ?_⟩
    · intro e _ _ hz'; simp at hz'
    · exact fun ⟨e, he, hz⟩ => absurd hz (hnot e he)
  have fc := hrow.bounds.forget_cold _ _ hb hn₀ q.1 W' q.2.1 q.2.2 ω' y y m' h h hlive hW' hrange hsa
    (fun _ _ _ _ _ => rfl)
  rwa [hres] at fc
private theorem scale_bounds {Cs : ℝ} (hCs : 1 ≤ Cs) (hxone : 1 ≤ S.scaleCoupling)
    (fa : 2 * Cs ≤ S.scaleCoupling ^ ((1 : ℝ) / 100))
    (fc : 8 * S.scaleCoupling ^ ((1 : ℝ) / 50) + 3 < S.scaleCoupling ^ 4) (hrd : (S.radius : ℝ) ≤ Cs * S.range)
    (hxt' : |S.coupling S.lastSeparated - S.scaleCoupling| ≤ S.scaleCoupling / 2)
    (hsd : S.scaleCoupling ^ 4 ≤ (S.levelSide S.lastSeparated : ℝ)) (htK : S.lastSeparated ≤ S.data.windowLevel) :
    (1 : ℝ) ≤ S.range ∧ 1 ≤ S.rangeSq ∧
      S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ) ≤ 2 * S.scaleCoupling ^ (-(1 / 2) : ℝ) ∧
      0 < S.coupling S.lastSeparated ∧ ∃ m' : ℕ, m' + S.radius ≤ S.rangeSq ∧ (S.range : ℝ) ^ 2 / 2 ≤ m' ∧
        (clusterRange (S.tower.stage S.lastSeparated).coupling : ℝ) / 64 ≤ m' ∧
        2 * m' + 2 < S.levelSide S.lastSeparated := by
  have hxpos : 0 < S.scaleCoupling := by linarith
  have hy1 : (1 : ℝ) ≤ S.scaleCoupling ^ ((1 : ℝ) / 100) := Real.one_le_rpow hxone (by norm_num)
  have hrl : S.scaleCoupling ^ ((1 : ℝ) / 100) ≤ (S.range : ℝ) := Nat.le_ceil _
  have hr1 : (1 : ℝ) ≤ S.range := hy1.trans hrl
  have hmr : ((S.rangeSq : ℕ) : ℝ) = (S.range : ℝ) ^ 2 := by simp [MomentPoint.rangeSq]
  have hrdm : (S.radius : ℝ) ≤ (S.range : ℝ) ^ 2 / 2 := by
    exact hrd.trans (by nlinarith [mul_le_mul_of_nonneg_right (fa.trans hrl) (Nat.cast_nonneg S.range)])
  have hrdn : S.radius ≤ S.rangeSq := Nat.cast_le.mp (hrdm.trans ((half_le_self (sq_nonneg _)).trans_eq hmr.symm))
  have hm1 : 1 ≤ S.rangeSq := Nat.one_le_pow 2 S.range (clusterRange_pos_of_pos hxpos)
  obtain ⟨m', hm'd⟩ : ∃ m' : ℕ, m' = S.rangeSq - S.radius := ⟨_, rfl⟩
  have hm' : (m' : ℝ) = (S.range : ℝ) ^ 2 - S.radius := by rw [hm'd, Nat.cast_sub hrdn, hmr]
  have hm2 : (S.range : ℝ) ^ 2 / 2 ≤ m' := by rw [hm']; linarith
  have hmle : m' + S.radius ≤ S.rangeSq := by omega
  have hxtl : S.scaleCoupling / 2 ≤ S.coupling S.lastSeparated := by linarith [(abs_le.1 hxt').1]
  have hxtu : S.coupling S.lastSeparated ≤ 2 * S.scaleCoupling := by linarith [(abs_le.1 hxt').2]
  have hxtp : 0 < S.coupling S.lastSeparated := by linarith
  have hxp : S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ) ≤ 2 * S.scaleCoupling ^ (-(1 / 2) : ℝ) :=
    ResponseInTheExpansion.ResponseSubShare.rpow_neg_half_le_two_mul hxtp hxpos (by linarith)
  have hrange : (clusterRange (S.tower.stage S.lastSeparated).coupling : ℝ) / 64 ≤ m' := by
    rw [(S.storedStageOnFlow htK).coupling_eq]
    have hr : (clusterRange (S.coupling S.lastSeparated) : ℝ) ≤ 2 * (S.range : ℝ) := by
      exact_mod_cast clusterRange_le_two_mul_of_le_two_mul hxtp.le hxpos.le hxtu
    change (clusterRange (S.coupling S.lastSeparated) : ℝ) / 64 ≤ m'; nlinarith only [hr1, hr, hm2]
  suffices hside : 2 * m' + 2 < S.levelSide S.lastSeparated from ⟨hr1, hm1, hxp, hxtp, m', hmle, hm2, hrange, hside⟩
  · have h6 : (S.range : ℝ) ^ 2 ≤ 4 * S.scaleCoupling ^ ((1 : ℝ) / 50) := by
      convert clusterRange_pow_le hxone 2 using 1 <;> norm_num [MomentPoint.range]
    suffices h8 : ((2 * m' + 2 : ℕ) : ℝ) < ((S.levelSide S.lastSeparated : ℕ) : ℝ) by exact_mod_cast h8
    · push_cast; linarith
end Point
attribute [local irreducible] TorusLumps.StepParameters.weight in
theorem supportTotalNearQuadraticStatement_holds (hCl : classicalFormsApproxStatement)
    (hCut : goodConfigCutoffStatement) (hWin : scaleWindowStatement) (hWt : weightsSitesBelowScaleStatement)
    (hSi : farLevelSupportSitesStatement) : supportTotalNearQuadraticStatement := by
  unfold supportTotalNearQuadraticStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, ForAllPoints.eventually hCl,
    ForAllPoints.eventually hCut, ForAllPoints.eventually formsReadCurvature_proof,
    ForAllPoints.eventually hWin, ForAllPoints.eventually hWt,
    ForAllPoints.eventually hSi] with Λ cond ⟨C₁, _, _, _, _, h₁⟩
    ⟨_, _, X₃, _, _, h₃⟩ ⟨C₄, _, _, _, _, h₄⟩ ⟨C₇, _, X₇, _, _, h₇⟩ ⟨_, _, _, _, _, h₈⟩ ⟨C₉, _, _, _, _, h₉⟩
  have hfit : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  have hrate : 0 < Λ.stepParams.weightRate := div_pos hfit.rt_pos (by positivity)
  have hforget : 0 < Λ.stepParams.decayRate := div_pos hfit.rt_pos (by positivity)
  obtain ⟨Ctr, hCtr0, hCtr⟩ := sum_triple_bonds_weight_le (p := Λ.stepParams) hrate
  let Ct : ℝ := max (C₁ 0) 0; have hCt0 : 0 ≤ Ct := le_max_right _ _
  let Cn : ℝ := max (C₁ 2) 0 + 1
  have hCn0 : 0 < Cn := by have : 0 ≤ max (C₁ 2) 0 := le_max_right _ _; simp only [Cn]; linarith
  let Cf : ℝ := max (C₄ 1) 0; have hCf0 : 0 ≤ Cf := le_max_right _ _
  let Cs : ℝ := |C₉ 0| + 1
  have hCs1 : 1 ≤ Cs := by have := abs_nonneg (C₉ 0); simp only [Cs]; linarith
  let Ka : ℝ := 64 * Ct * Ctr * (Cs + 1) ^ 3; have hKa0 : 0 ≤ Ka := by positivity
  let Kb : ℝ := Cf * Cn * (Cs + 1) ^ 2; have hKb0 : 0 ≤ Kb := by positivity
  obtain ⟨X₆, hX₆1, hX₆⟩ := eventually_floor_bounds (a := 2 * Cs) (σ := Λ.stepParams.threshold) hfit.σ_pos
  refine ⟨fun _ => Cs * (Ka + Kb + 1), Λ.stepParams.decayRate / 2,
    max X₃ (max X₇ (max X₆ Λ.floor)), by positivity,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), fun S hx i q hlive hgood => ?_⟩
  simp only [max_le_iff] at hx; obtain ⟨hx3, hx7, hx6, _⟩ := hx
  have hxpos : 0 < S.scaleCoupling := by linarith
  obtain ⟨fσ, fa, fc⟩ := hX₆ S.scaleCoupling hx6; obtain ⟨-, -, fb, hwin, hu⟩ := h₇ S hx7
  have htK : S.lastSeparated ≤ S.data.windowLevel := by omega
  have hts : S.lastSeparated ≤ S.data.scaleLevel := S.lastSeparated_le_scaleLevel
  obtain ⟨hxt, hsd⟩ := hu S.lastSeparated le_rfl (by omega)
  have hlev := S.stage_depth S.lastSeparated
  have hrow := MomentLaw.MomentPoint.resp_admissible S htK
  have hb := S.blockSide_of_lt (u := S.lastSeparated) (by omega)
  have hn₀ := S.n₀_le_levelSide S.lastSeparated; obtain ⟨hs1, hs2, hs3⟩ := h₉ S
  have hCs : C₉ 0 ≤ Cs := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hrd : (S.radius : ℝ) ≤ Cs * S.range := hs2.trans (mul_le_mul_of_nonneg_right hCs (Nat.cast_nonneg _))
  obtain ⟨hr1, hm1, hxp, hxtp, m', hmle, hm2, hrange, hside⟩ :=
    scale_bounds S hCs1 (hX₆1.trans hx6) fa fc hrd (hxt.trans fb) hsd htK
  obtain ⟨cut1, cut2, cut3, g, _, cut4⟩ :=
    h₃ S hx3 S.lastSeparated le_rfl (by omega) (S.levelSide S.lastSeparated) rfl q.1 q.2.1 hgood
  have hv0 := S.localCurvature_nonneg S.lastSeparated (S.levelSide S.lastSeparated) q.1
  have hvx := hgood.curvature_le
  have hcold : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → IsCold Λ.stepParams.threshold
      (expField w (S.cutoffLie S.lastSeparated (S.levelSide S.lastSeparated) q.1)) :=
    fun w h0 h1 x μ ν hμ => lt_of_le_of_lt (cut3 w h0 h1 x μ ν hμ) (by linarith)
  let h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage S.lastSeparated).depth
      (S.levelSide S.lastSeparated)) :=
    S.weight i (fineSide Λ.stepParams.side (S.tower.stage S.lastSeparated).depth (S.levelSide S.lastSeparated))
  have hsz1 : weightNorm Λ.stepParams.side (S.tower.stage S.lastSeparated).depth h ≤ 1 := by
    unfold h; rw [hlev]; exact (h₈ S S.lastSeparated hts i).1
  have hsz0 := weightNorm_nonneg Λ.stepParams.side (S.tower.stage S.lastSeparated).depth h
  have hsites : ResponseInTheExpansion.weightSupportSites Λ.stepParams.side (S.tower.stage S.lastSeparated).depth
      (S.levelSide S.lastSeparated) h = S.supportAt S.lastSeparated (S.levelSide S.lastSeparated) i := by
    unfold h MomentPoint.supportAt; rw [hlev]
  have hsc (y) : 0 ≤ siteScore (S.resp S.lastSeparated).score q.2.1 q.2.2 y := by
    exact _root_.YangMills.Construction.WeightedResponses.siteScore_nonneg_of_nonneg hrow.price.nonneg _ _ _
  have hweight := WilsonExpansion.weight_pos Λ.stepParams
  have hxh : 0 ≤ S.scaleCoupling ^ (-(1 / 2) : ℝ) := by positivity
  have hcard : ((S.supportAt S.lastSeparated (S.levelSide S.lastSeparated) i).card : ℝ) ≤
      Cs * (S.range : ℝ) ^ 4 := (hs1 i).trans (mul_le_mul_of_nonneg_right hCs (by positivity))
  rw [MomentPoint.supportTotal, ResponseInTheExpansion.supportResponseTotal]; unfold MomentPoint.supportForm
  erw [hsites, colourEval_sum _ (fun y =>
    classicalQuadratic S.tower S.resp S.lastSeparated (S.levelSide S.lastSeparated) h y)]
  refine abs_sum_sub_half_sum_le (S.supportAt S.lastSeparated (S.levelSide S.lastSeparated) i)
    (a := fun y => centeredHullResponse (S.resp S.lastSeparated).cold (S.resp S.lastSeparated).hull
      (S.levelSide S.lastSeparated) y q.1 q.2.1 q.2.2 h)
    (b := fun y => colourEval (classicalQuadratic S.tower S.resp S.lastSeparated (S.levelSide S.lastSeparated) h y)
      (S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1)
      (S.cutoffColourForm S.lastSeparated (S.levelSide S.lastSeparated) q.1))
    (sc := fun y => siteScore (S.resp S.lastSeparated).score q.2.1 q.2.2 y)
    (E := Real.exp (-(Λ.stepParams.decayRate / 2 * (S.range : ℝ) ^ 2)))
    (Ka := Ka) (Kb := Kb) (Cs := Cs) (r := S.range)
    (v := S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1)
    (xh := S.scaleCoupling ^ (-(1 / 2) : ℝ))
    (Real.exp_pos _).le hKa0 hKb0 (by linarith) hr1 hv0 hxh (fun y _ => hsc y) ?_ hcard
  intro y hy; have hyo := hs3 i y hy
  have ht := h₁ S S.lastSeparated htK (S.levelSide S.lastSeparated) hn₀ y h
  have hform : HasQuadraticFormAtIdentity (fun W => (S.resp S.lastSeparated).cold (S.levelSide S.lastSeparated) y W h) :=
    InvariantFunctionForm.of_cold_gauge hfit.σ_pos
      (fun W hW g => hrow.bounds.cold_gauge _ hn₀ y g W hW h)
      (ht.1 _ (ResponseInTheExpansion.TermCalculus.isCold_trivialField hfit.σ_pos _)).1
  have hC2 : C₁ 0 * weightNorm Λ.stepParams.side (S.tower.stage S.lastSeparated).depth h ≤ Ct := by
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hsz0).trans (mul_le_of_le_one_right hCt0 hsz1)
  have tay := (taylorAlongForm (fun c => Ct / Λ.stepParams.weight (supportDiam y c))
    (G := fun W' => (S.resp S.lastSeparated).cold (S.levelSide S.lastSeparated) y W' h)
    (B := S.cutoffLie S.lastSeparated (S.levelSide S.lastSeparated) q.1) (fun w a b => (ht.1 _ (hcold w a b)).1)
    (fun w a b c X hX => ((ht.1 _ (hcold w a b)).2 c X hX).trans (div_le_div_of_nonneg_right hC2 (hweight _).le))
    hform).trans (hCtr y _ (Nat.cast_nonneg S.radius) hv0 hCt0 (fun b => norm_cutoffCoords_le hm1 hv0 cut1 hyo b))
  have hsz : 0 < Cn * S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ) := by positivity
  have hsize : IsDecayingAbout Λ.stepParams (Cn * S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ)) y (fun b b' =>
      hessianAtIdentity (fun W' => (S.resp S.lastSeparated).cold (S.levelSide S.lastSeparated) y W' h) b b' -
        classicalQuadratic S.tower S.resp S.lastSeparated (S.levelSide S.lastSeparated) h y b b') := fun b b' => by
    refine (ht.2 b b').2.trans (div_le_div_of_nonneg_right ?_ (hweight _).le)
    have hxq : 0 ≤ S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ) := by positivity
    have a1 : C₁ 2 ≤ Cn := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1 hxq) hsz0).trans
      (mul_le_of_le_one_right hsz.le hsz1)
  have rd1 := (h₄ S S.lastSeparated htK (S.levelSide S.lastSeparated) rfl y _ _ hsz hsize).2
    (S.cutoffLie S.lastSeparated (S.levelSide S.lastSeparated) q.1) _ S.radius hv0 (Nat.cast_nonneg _)
    (fun b => norm_cutoffCoords_le hm1 hv0 cut1 hyo b)
  rw [colourEval_sub] at rd1
  have fg := abs_centeredHull_sub_centeredResponse_le S S.lastSeparated (S.levelSide S.lastSeparated)
    (y := y) (h := h) (q := q) (g := g) (m' := m') hrow hb
    hn₀ hlive (hcold 1 zero_le_one le_rfl) cut4 hgood.disjoint_lumps hyo hmle hrange hside
  have hC4 : C₄ 1 ≤ Cf := le_max_left _ _
  have hv2 : 0 ≤ S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1 ^ 2 := by positivity
  have hRadius : (S.radius : ℝ) + 1 ≤ (Cs + 1) * S.range := by linarith
  refine (abs_sub_half_le_of_three fg tay rd1).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have hsc1 := add_nonneg zero_le_one (hsc y)
    refine (mul_le_of_le_one_right (mul_nonneg hsc1 (Real.exp_pos _).le) hsz1).trans (mul_le_mul_of_nonneg_left ?_ hsc1)
    apply Real.exp_le_exp.2; linarith only [mul_le_mul_of_nonneg_left hm2 hforget.le]
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRadius 3) hCtr0)
      (by positivity : 0 ≤ 64 * S.localCurvature S.lastSeparated (S.levelSide S.lastSeparated) q.1 ^ 3 * Ct)).trans_eq ?_
    unfold Ka; ring
  · have a1 : C₄ 1 * (Cn * S.coupling S.lastSeparated ^ (-(1 / 2) : ℝ)) ≤ Cf *
      (Cn * (2 * S.scaleCoupling ^ (-(1 / 2) : ℝ))) := (mul_le_mul_of_nonneg_right hC4 hsz.le).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxp hCn0.le) hCf0)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul a1 (pow_le_pow_left₀ (by positivity) hRadius 2) (by positivity) (by positivity)) hv2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    unfold Kb; ring
end YangMills.Construction.MomentLaw
