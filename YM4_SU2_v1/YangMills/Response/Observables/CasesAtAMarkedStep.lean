import YangMills.Polymers.Observables.ChainStatesAndDensities
import YangMills.Foundations.Analysis.SignedProductIntegrals
import YangMills.Response.Observables.ColdImageIsLinearProof
namespace YangMills.Construction.WeightedResponses
open scoped ENNReal
open MeasureTheory
open StepGas StepSettings TorusLumps TorusFields StepCosts RenormalizationStepParameters LumpContours ColdStepAtMirrorFrames
  BlockZones BlockAverages Dobrushin
open scoped Classical
namespace CaseMeanProof
-- Parts
private theorem integral_integral_eq_posPart_sub_negPart {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {g : X → Y → ℝ}
    (hg : Integrable (fun p : X × Y => g p.1 p.2) (μ.prod ν)) : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂ν ∂μ) ≠
    ⊤ ∧ (∫⁻ x, ∫⁻ y, ENNReal.ofReal (-g x y) ∂ν ∂μ) ≠ ⊤ ∧ ∫ x, ∫ y, g x y ∂ν ∂μ =
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g x y) ∂ν ∂μ).toReal - (∫⁻ x, ∫⁻ y, ENNReal.ofReal (-g x y) ∂ν ∂μ).toReal := by
  have epos := lintegral_prod (fun p : X × Y => ENNReal.ofReal (g p.1 p.2)) hg.1.aemeasurable.ennreal_ofReal
  have eneg := lintegral_prod (fun p : X × Y => ENNReal.ofReal (-g p.1 p.2)) hg.1.aemeasurable.neg.ennreal_ofReal
  simp only at epos eneg; rw [← epos, ← eneg]
  refine ⟨hg.lintegral_lt_top.ne, hg.neg.lintegral_lt_top.ne, ?_⟩
  rw [← integral_prod (fun p : X × Y => g p.1 p.2) hg]
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def posPart (F : CaseFunction R n) : ClusterExpansionOfAStep.CaseFunctional R n :=
  fun W Yt ω bad b => ENNReal.ofReal (F W Yt ω bad b)
noncomputable def negate (F : CaseFunction R n) : CaseFunction R n := fun W Yt ω bad b => -F W Yt ω bad b
theorem parts_isCaseFunctional {F : CaseFunction R n} (hF : IsMeasurableCaseFunction F) (hg : IsGaugeInvariantCase F) :
    ClusterExpansionOfAStep.IsCaseFunctional (posPart F) ∧ ClusterExpansionOfAStep.IsCaseFunctional (posPart (negate F)) :=
  ⟨⟨fun Yt bad b => (hF Yt bad b).ennreal_ofReal,
      fun W Yt ωt bad b u hh hpos h1 h2 => congrArg ENNReal.ofReal (hg W Yt ωt bad b u ⟨hh, hpos⟩ h1 h2)⟩,
    ⟨fun Yt bad b => (hF Yt bad b).neg.ennreal_ofReal, fun W Yt ωt bad b u hh hpos h1 h2 =>
      congrArg (fun v => ENNReal.ofReal (-v)) (hg W Yt ωt bad b u ⟨hh, hpos⟩ h1 h2)⟩⟩
variable (G : GasGround R n) (F : CaseFunction R n)
-- Cases
private theorem sum_signed {ι : Type} {s : Finset ι} {f : ι → ℝ} {p m : ι → ENNReal}
    (h : ∀ i ∈ s, p i ≠ ⊤ ∧ m i ≠ ⊤ ∧ f i = (p i).toReal - (m i).toReal) :
    ∑ i ∈ s, p i ≠ ⊤ ∧ ∑ i ∈ s, m i ≠ ⊤ ∧ ∑ i ∈ s, f i = (∑ i ∈ s, p i).toReal - (∑ i ∈ s, m i).toReal := by
  have hp := fun i hi => (h i hi).1
  have hm := fun i hi => (h i hi).2.1; refine ⟨ENNReal.sum_ne_top.mpr hp, ENNReal.sum_ne_top.mpr hm, ?_⟩
  rw [ENNReal.toReal_sum hp, ENNReal.toReal_sum hm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2.2
theorem caseIntegral_eq_parts (hrow : R.HasExpansions) (hside : IsBlockTorusSide R.params (n * R.params.side))
    (hcut : IsCutoff R.ballRadius R.barrierFn) (hI : CaseIntegrable R G.cut G.coarse G.state F) :
    G.caseMass ∅ (posPart F) ≠ ⊤ ∧ G.caseMass ∅ (posPart (negate F)) ≠ ⊤ ∧ caseIntegral R G.cut G.coarse G.state F =
        (G.caseMass ∅ (posPart F)).toReal - (G.caseMass ∅ (posPart (negate F))).toReal := by
  rw [GasGround.caseMass_empty_eq, GasGround.caseMass_empty_eq]; unfold caseIntegral
  refine sum_signed fun bad hbad => sum_signed fun Yt _ => sum_signed fun b _ => ?_
  have hw (W) (ν : G.state.unlabelled Yt → R.labels.Ω) (hh : IsHullState R.params R.range (G.state.fieldWithStoredLinks W) Yt) :=
    R.stepWeight_nonneg_of_labelWeight_nonneg hcut G.cut G.coarse bad b
      (hrow.2.nonneg _ hside _ Yt (G.state.fillLabels Yt ν) hh)
  have ep (H : CaseFunction R n) (W) (ν) : G.caseIntegrand (posPart H) bad Yt b W ν =
      ENNReal.ofReal (caseTerm R G.cut G.coarse G.state H bad Yt b W ν) := by
    unfold GasGround.caseIntegrand caseTerm posPart; split_ifs with h
    · rw [ENNReal.ofReal_mul' (hw W ν h.1)]
    · simp
  have en (W) (ν) : G.caseIntegrand (posPart (negate F)) bad Yt b W ν =
      ENNReal.ofReal (-caseTerm R G.cut G.coarse G.state F bad Yt b W ν) := by
    simpa only [caseTerm, negate, neg_mul, neg_ite, neg_zero] using ep (negate F) W ν
  simp only [GasGround.caseIntegral, ep F, en]
  exact integral_integral_eq_posPart_sub_negPart
    (g := fun W ν => caseTerm R G.cut G.coarse G.state F bad Yt b W ν) (hI bad hbad Yt b)
-- Gas
private theorem integral_chartDensity (σ : G.Config) (ha : G.pairConstraint.IsAdmissible σ)
    (hd : AEStronglyMeasurable (chartDensity (configSetting G σ)) volume)
    (hd0 : ∀ η, 0 ≤ chartDensity (configSetting G σ) η) : ∫ η, chartDensity (configSetting G σ) η = G.weight σ := by
  have hw : G.weight σ = (settingMass (configSetting G σ)).toReal := if_pos ha
  rw [hw, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hd0) hd]; rfl
end CaseMeanProof
open CaseMeanProof in
theorem caseMean_eq_gasExpectation (hP : ClusterExpansionOfAStep.CaseMassEqGasMass) (hI : coarseStateGasStatement)
    (hW : ClusterExpansionOfAStep.GasIsActivityBounded) (hA : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting)
    (hC : SettingMassEqIntegral) (hB : gasIntegrandMeasurableStatement) : caseMeanEqGasMeanStatement := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hI (AtSmallStepRate.and hW hC)) ?_
  rintro T hD ⟨⟨y₁, I₁⟩, ⟨y₂, W₁⟩, ⟨y₃, C₁⟩⟩
  obtain ⟨y₄, P₁⟩ := hP T hD; obtain ⟨y₅, A₁⟩ := hA T hD
  obtain ⟨y₆, B₁⟩ := hB T hD
  refine ⟨max (max (max y₁ y₂) (max y₃ y₄)) (max y₅ y₆), fun y hy R hR hxx n _ G hG => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨hy1, hy2⟩, hy3, hy4⟩, hy5, hy6⟩ := hy
  have hn₀ := GasGround.canonical_side_le hG; have hnT : T.n₀ ≤ n := hR.n₀_eq ▸ hn₀
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn₀
  have hcut : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hD
  have hrow := hR.isStep.1; have hD0 := hR.functional_trivial_pos hD hside.coarse_floor
  have hΦ0 := G.coarseFactorProduct_pos hG hrow hcut
  set c : ℝ≥0∞ := ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
    ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) with hcd
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr hD0).ne' (ENNReal.ofReal_pos.mpr hΦ0).ne'
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hWt := W₁ y hy2 R hR hxx n G hG fun j => j.1.Touches ∅; have hset := A₁ y hy5 R hR hxx n G hG
  have hsd : ∀ σ : G.Config, G.pairConstraint.IsAdmissible σ → Integrable (chartDensity (configSetting G σ)) :=
    fun σ ha => (C₁ y hy3 R hR n hnT _ (hset σ ha)).1
  have hm := B₁ y hy6 R hR hxx n G hG
  have hmass (A F) (hF : ClusterExpansionOfAStep.IsCaseFunctional F) : G.caseMass A F = c * G.gasMass A F :=
    P₁ y hy4 R hR hxx n G hG A F hF (hm F hF)
  have hsn (σ : G.Config) (η : FreeCoords (configSetting G σ).free) : 0 ≤ chartDensity (configSetting G σ) η :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => ClusterExpansionOfAStep.cutoffFactor_nonneg _) (Real.exp_pos _).le
  refine ⟨isProbabilityMeasure_gibbsLaw hWt, (ae_isAdmissible_gibbsLaw hWt).mono (fun σ ha => ⟨ha, ?_⟩),
    hset, hsd, ?_, fun F hFm hg hint => ?_⟩
  · exact lt_of_lt_of_eq (hWt.pos_of_admissible σ ha)
      (integral_chartDensity G σ ha (hsd σ ha).aestronglyMeasurable (hsn σ)).symm
  · intro h0 F hF
    rw [hmass _ _ hF, GasGround.gasMass, ClusterExpansionOfAStep.GroundDensityMeasurability.pi_referenceMeasure_univ,
      lintegral_dirac' _ (hm F hF), hcd, h0]
    simp [chainComponents]
  obtain ⟨hwP, hwN⟩ := parts_isCaseFunctional hFm hg
  have hmP := hm (posPart F) hwP; have hmN := hm (posPart (negate F)) hwN
  obtain ⟨hcP, hcN, hci⟩ := caseIntegral_eq_parts G F hrow hside hcut hint; rw [hmass _ _ hwP] at hcP hci
  rw [hmass _ _ hwN] at hcN hci
  have hfp : G.gasMass ∅ (posPart F) ≠ ⊤ := fun h => hcP (by rw [h, ENNReal.mul_top hc0])
  have hfn : G.gasMass ∅ (posPart (negate F)) ≠ ⊤ := fun h => hcN (by rw [h, ENNReal.mul_top hc0])
  obtain ⟨hi, he⟩ := DensityReweighting.integrable_and_integral_of_signed_parts
    (H := fun σ => weightedMean (chartDensity (configSetting G σ)) fun η =>
      F ((configSetting G σ).field η) (configSetting G σ).support (configSetting G σ).labelling
        (G.badBondsOf σ) (configSetting G σ).bases)
    hWt.measurable_weightDensity (ae_of_all _ fun σ => lt_top_iff_ne_top.mpr (weightDensity_ne_top σ))
    hmP hmN hfp hfn (by
      filter_upwards [ae_lt_top hmP hfp, ae_lt_top hmN hfn] with σ hp hn
      by_cases ha : G.pairConstraint.IsAdmissible σ
      · have hpos := hWt.pos_of_admissible σ ha; have hd := (hsd σ ha).aestronglyMeasurable
        let s := configSetting G σ
        have hfm : Measurable fun η => F (s.field η) s.support s.labelling (G.badBondsOf σ) s.bases :=
          (hFm s.support (G.badBondsOf σ) s.bases).comp
            ((ClusterExpansionOfAStep.ChartSetting.measurable_field s).prodMk measurable_const)
        simp only [smul_eq_mul, PairConstraint.weightDensity, GasGround.gasIntegrand, if_pos ha,
          ENNReal.toReal_ofReal hpos.le] at hp hn ⊢
        unfold weightedMean; rw [integral_chartDensity G σ ha hd (hsn σ), mul_div_cancel₀ _ hpos.ne']
        have hd0 := hsn σ; unfold chartDensity configSetting at hd0
        simp only [StepSettings.ChartSetting.settingIntegral, CaseMeanProof.posPart, CaseMeanProof.negate,
          ← ENNReal.ofReal_mul' (hd0 _), neg_mul] at hp hn ⊢
        exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          (SignedProductIntegrals.integrable_of_finite_parts_ae (hfm.aestronglyMeasurable.mul hd) hp.ne hn.ne)
      · simp [PairConstraint.weightDensity, GasGround.gasIntegrand, ha])
  have hlaw : G.gibbsLaw ∅ = (G.partitionFunction ∅)⁻¹ •
      (Measure.pi (G.referenceMeasure ∅)).withDensity (G.pairConstraint.weightDensity G.weight) := rfl
  refine ⟨?_, ?_⟩
  · exact hlaw.symm ▸ hi.smul_measure (ENNReal.inv_ne_top.mpr (lintegral_weightDensity_pos hWt).ne')
  have hgas : gasExpectationOfCase G F = (G.partitionFunction ∅)⁻¹.toReal *
      ((G.gasMass ∅ (posPart F)).toReal - (G.gasMass ∅ (posPart (negate F))).toReal) := by
    unfold gasExpectationOfCase GasGround.expectation
    rw [hlaw, integral_smul_measure, he, smul_eq_mul] <;> rfl
  have hZ : coarseStateWeight R G.cut G.coarse G.state = (c * G.partitionFunction ∅).toReal := by
    rw [coarseStateWeight, (I₁ y hy1 R hR hxx n G hG).2.2.2.1]
  have hc' : c.toReal ≠ 0 := (ENNReal.toReal_pos hc0 hct).ne'
  show caseMean R G.cut G.coarse G.state F = gasExpectationOfCase G F
  rw [hgas]; unfold caseMean
  have ht (m : ℝ≥0∞) : (c * m).toReal = c.toReal * m.toReal := ENNReal.toReal_mul
  rw [hci, hZ, ht, ht, ht, ENNReal.toReal_inv, ← mul_sub, mul_div_mul_left _ _ hc', div_eq_inv_mul]
end YangMills.Construction.WeightedResponses
noncomputable section
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps WeightedResponses StepSettings
variable {ℓ : StepParameters} {T : StageTower ℓ}
variable (T)
def caseOnState (s n : ℕ) [NeZero n] (F : TorusField n → CaseFunction (T.stage s).toStepSetup n)
    (x : StageState T s (n * ℓ.side) × StepOutcome ℓ n) : ℝ := F x.2.2.1 x.1.1 x.1.2.1 x.1.2.2 x.2.2.2 x.2.1
def caseLift (s n : ℕ) [NeZero n] (F : TorusField n → CaseFunction (T.stage s).toStepSetup n)
    (x : MarkedSample ℓ (s + 1) n) : ℝ := F x.2.2.1 (topField ℓ s (n * ℓ.side) x.1)
    (stageState T s (n * ℓ.side) x.1).2.1 (stageState T s (n * ℓ.side) x.1).2.2 x.2.2.2 x.2.1
def caseMeanAtSample (s n : ℕ) [NeZero n] (F : TorusField n → CaseFunction (T.stage s).toStepSetup n)
    (x : MarkedSample ℓ (s + 1) n) : ℝ := caseMean (T.stage s).toStepSetup
    (hotCoreSites (T.stage s).toStepSetup x.2.2.1) x.2.2.1 (stageState T (s + 1) n x).2 (F x.2.2.1)
def CaseIntegrableAtSample (s n : ℕ) [NeZero n] (F : TorusField n → CaseFunction (T.stage s).toStepSetup n)
    (x : MarkedSample ℓ (s + 1) n) : Prop := CaseIntegrable (T.stage s).toStepSetup
    (hotCoreSites (T.stage s).toStepSetup x.2.2.1) x.2.2.1 (stageState T (s + 1) n x).2 (F x.2.2.1)
open MeasureTheory
abbrev BoundedCaseMeansAt (T : StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n] : Prop :=
  ∀ F : TorusField n → CaseFunction (T.stage s).toStepSetup n,
    Measurable (caseOnState T s n F) → (∃ C : ℝ, ∀ u, |caseOnState T s n F u| ≤ C) → Measurable (caseLift T s n F) ∧
    (markedSampleLaw T β (s + 1) n)[caseLift T s n F | stageSigma T (s + 1) n]
      =ᵐ[markedSampleLaw T β (s + 1) n] caseMeanAtSample T s n F
end YangMills.Construction.FreeEnergies

open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.TorusFields YangMills.Construction.StepSettings YangMills.Construction.StepCosts
abbrev StepCaseState (R : StepSetup) (m : ℕ) : Type := TorusField m × (Σ Y : Finset (TorusSite m), (Y → R.labels.Ω))
def stepJointLaw (R : StepSetup) (n : ℕ) [NeZero n] {A : Type} [MeasurableSpace A] (μ : Measure A)
    (st : A → StepCaseState R (n * R.params.side)) : Measure (A × StepOutcome R.params n) :=
  (μ.prod (stepReferenceMeasure R.params n)).withDensity fun u => ENNReal.ofReal (stepOutcomeDensity R (st u.1).1 u.2)
theorem stepJointLaw_stage {ℓ : TorusLumps.StepParameters} (T : StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n] :
    stepJointLaw (T.stage s).toStepSetup n (markedSampleLaw T β s (n * ℓ.side))
      (stageState T s (n * ℓ.side)) = markedSampleLaw T β (s + 1) n := by
  simp only [stepJointLaw, markedSampleLaw, MarkedSample.stageState_fst]
def stepImage (R : StepSetup) {n : ℕ} [NeZero n] (q : StepCaseState R (n * R.params.side))
    (d : StepOutcome R.params n) : TorusField n × CoarseState R n :=
  (d.2.1, coarseStateOf R (hotCoreSites R d.2.1) q.1 q.2.1 q.2.2 d.2.2 d.1)
def HasStateDensity (R : StepSetup) (n : ℕ) [NeZero n] (Z : ENNReal) {A : Type} [MeasurableSpace A]
    (μ : Measure A) (st : A → StepCaseState R (n * R.params.side)) : Prop := ∀ G : StepCaseState R
    (n * R.params.side) → ENNReal, Measurable G → Z * ∫⁻ a, G (st a) ∂μ = ∫⁻ W, (open Classical in ∑ Y ∈
    Finset.univ.filter (TorusLumps.IsHullState R.params R.range W), ∫⁻ ω, G (W, ⟨Y, ω⟩) * ENNReal.ofReal
    (R.labelWeight (n * R.params.side) W Y ω) ∂(Measure.pi fun _ : Y => R.labels.μ)) ∂(fieldHaar (n * R.params.side))
end YangMills.Construction.WeightedResponses
end
