import YangMills.Expansion.FreeEnergy.FittedResponsesAreMeansProof
section
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open StepSettings StepCosts TorusFields TorusLumps ClusterExpansionOfAStep WeightedResponses
open scoped Classical
noncomputable def configurationMassWith (R : StepSetup) {n : ℕ} [NeZero n] (C : Finset (TorusSite n)) (V : TorusField n)
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n)
    (g : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) (q : CoarseState R n) : ENNReal :=
  ∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω, HullLocality.fillWeight q C V bad Yt b (W, ν) *
      g (q.fieldWithStoredLinks W) (q.fillLabels Yt ν)
      ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {C : Finset (TorusSite n)} {V : TorusField n} {H : CaseFunction R n}
  {bad : Finset (TorusBond (n * R.params.side))} {Yt : Finset (TorusSite (n * R.params.side))}
  {b : BaseChoice R.params.side n}
theorem configurationMass_le_coarseStateMass (q : CoarseState R n) (hbad : bad ∈ (markedBonds R C).powerset) :
    configurationMass R C V bad Yt b q ≤ coarseStateMass R C V q := by
  let M B Y b' := configurationMass R C V B Y b' q
  have hb := Finset.single_le_sum (f := M bad Yt) (fun _ _ => zero_le) (Finset.mem_univ b)
  have hY := Finset.single_le_sum (f := fun Y => ∑ b', M bad Y b') (fun _ _ => zero_le) (Finset.mem_univ Yt)
  have hB := Finset.single_le_sum (f := fun B => ∑ Y, ∑ b', M B Y b') (fun _ _ => zero_le) hbad
  exact hb.trans (hY.trans hB)
theorem configurationMassWith_le_mul_configurationMass (hw : ConfigurationWeightMeasurable)
    (hR : R.IsWellPosed) (hn : R.params.n₀ ≤ n) (q : CoarseState R n)
    (g : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) {k : ENNReal} (hg : ∀ W ω, g W ω ≤ k) :
    configurationMassWith R C V bad Yt b g q ≤ configurationMass R C V bad Yt b q * k := by
  have hm := HullLocality.measurable_fillWeight hw hR hn q C V bad Yt b
  unfold configurationMassWith
  change _ ≤ (∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω, HullLocality.fillWeight q C V bad Yt b (W, ν)
    ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))) * k
  rw [← lintegral_mul_const k (hm.lintegral_prod_right' (ν := Measure.pi fun _ : q.unlabelled Yt => R.labels.μ))]
  refine lintegral_mono fun W => ?_; erw [← lintegral_mul_const k (hm.comp (measurable_prodMk_left (x := W)))]
  exact lintegral_mono fun ν => mul_le_mul' le_rfl (hg _ _)
/-- Integrability and the signed mass formula on a fixed coarse-state fibre. -/
theorem signedCaseTerm_on_coarseState (hw : ConfigurationWeightMeasurable)
    (hR : R.IsWellPosed) (hn : R.params.n₀ ≤ n) (q : CoarseState R n)
    (g : TorusField (n * R.params.side) × (Yt → R.labels.Ω) → ℝ) (hg : Measurable g)
    (heq : ∀ W ω, IsLiveState R.params R.coupling R.labelWeight W Yt ω → H W Yt ω bad b = g (W, ω))
    (hp : configurationMassWith R C V bad Yt b (fun W ω => ENNReal.ofReal (g (W, ω))) q ≠ ⊤)
    (hm : configurationMassWith R C V bad Yt b (fun W ω => ENNReal.ofReal (-g (W, ω))) q ≠ ⊤) :
    Integrable (fun p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω) =>
        caseTerm R C V q H bad Yt b p.1 p.2)
      ((fieldHaar (n * R.params.side)).prod (Measure.pi fun _ => R.labels.μ)) ∧
    ∫ W, ∫ ν, caseTerm R C V q H bad Yt b W ν ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) =
      (configurationMassWith R C V bad Yt b (fun W ω => ENNReal.ofReal (g (W, ω))) q).toReal -
        (configurationMassWith R C V bad Yt b (fun W ω => ENNReal.ofReal (-g (W, ω))) q).toReal := by
  let v (p : TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω)) := caseTerm R C V q H bad Yt b p.1 p.2
  have term (p) : v p = (HullLocality.fillWeight q C V bad Yt b p).toReal * g (HullLocality.fill q Yt p) := by
    unfold v caseTerm HullLocality.fillWeight HullLocality.fill; split_ifs with hh
    · have hw0 := R.stepWeight_nonneg_of_labelWeight_nonneg hR.isCutoff C V bad b
        (hR.hasExpansions.2.nonneg _ (IsBlockTorusSide.of_coarse_floor hn) _ _ (q.fillLabels Yt p.2) hh.1)
      rw [ENNReal.toReal_ofReal hw0, mul_comm (stepWeight _ _ _ _ _ _ _ _)]
      exact ColdStepLinear.mul_stepWeight_congr hR.hasExpansions hn hh.1 fun hl _ => heq _ _ hl
    · simp
  have hvm : Measurable v := by
    rw [funext term]
    exact (HullLocality.measurable_fillWeight hw hR hn q C V bad Yt b).ennreal_toReal.mul
      (hg.comp (HullLocality.measurable_fill q Yt))
  let μ := (fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : q.unlabelled Yt => R.labels.μ)
  have mass (s : ℝ) : configurationMassWith R C V bad Yt b (fun W ω => ENNReal.ofReal (s * g (W, ω))) q =
      ∫⁻ p, ENNReal.ofReal (s * v p) ∂μ := by
    unfold μ configurationMassWith
    rw [lintegral_prod (fun p => ENNReal.ofReal (s * v p))
      ((measurable_const (a := s)).mul hvm).ennreal_ofReal.aemeasurable]
    refine lintegral_congr fun W => lintegral_congr fun ν => ?_; rw [term]
    unfold HullLocality.fillWeight HullLocality.fill; split_ifs
    · rw [mul_left_comm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    · simp
  have e1 := mass 1; have e2 := mass (-1)
  simp only [one_mul] at e1
  simp only [neg_one_mul] at e2
  have hi : Integrable v μ := SignedProductIntegrals.integrable_of_finite_parts hvm (e1 ▸ hp) (e2 ▸ hm)
  refine ⟨hi, ?_⟩; rw [← integral_prod _ hi, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, e1, e2]
end YangMills.Construction.ResponseInTheExpansion

open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.WeightedResponses
open StepSettings TorusFields StepCosts
def boundedCaseFunctionIntegrableStatement : Prop :=
  ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n),
    coarseStateMass R C V q ≠ ⊤ → ∀ (F : CaseFunction R n) (K : ℝ),
    (∀ (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
      (b : BaseChoice R.params.side n),
      Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => F p.1 Yt p.2 bad b) →
    (∀ W Yt ωt bad b, |F W Yt ωt bad b| ≤ K) → CaseIntegrable R C V q F
open TorusFields TorusLumps StepSettings StepGas StepCosts BlockPlaces ColdStepAtMirrorFrames
  ClusterExpansionOfAStep ResponseInTheExpansion
theorem boundedCaseFunctionIntegrable (hWB : ConfigurationWeightMeasurable) :
    boundedCaseFunctionIntegrableStatement := by
  classical
  intro R hR n _ hn C V q hfin F K hFm hK bad hbad Yt b
  let g (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) := F p.1 Yt p.2 bad b
  have hM : configurationMass R C V bad Yt b q ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ResponseInTheExpansion.configurationMass_le_coarseStateMass q hbad)
  have hKmass (g' : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal)
      (hg' : ∀ W ω, g' W ω ≤ ENNReal.ofReal K) : configurationMassWith R C V bad Yt b g' q ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top)
      (ResponseInTheExpansion.configurationMassWith_le_mul_configurationMass hWB hR hn q g' hg')
  refine (ResponseInTheExpansion.signedCaseTerm_on_coarseState (H := F) hWB hR hn q g (hFm Yt bad b) (fun _ _ _ => rfl)
    (hKmass _ fun W ω => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hK W Yt ω bad b)))
    (hKmass _ fun W ω => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hK W Yt ω bad b)))).1
end YangMills.Construction.WeightedResponses
end
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion.StepMeanOfStates
open StepSettings StepCosts TorusFields TorusLumps StepGas WeightedResponses ColdStepAtMirrorFrames ClusterExpansionOfAStep StateMeasurability
-- Model
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem stepTransitionDensity_eq (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) (V : TorusField n) :
    stepTransitionDensity R.params R.coupling W b V = baseLaw (R := R) W b * ∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
      bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W) (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c := by
  unfold stepTransitionDensity baseLaw
  split_ifs <;> simp
theorem _root_.YangMills.SharedProofs.stepWeight_eq (C : Finset (TorusSite n)) (V : TorusField n) (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
    (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    stepWeight R C V W Yt ωt bad b = R.labelWeight (n * R.params.side) W Yt ωt * stepTransitionDensity R.params R.coupling W b V * markProduct R C V W bad := by
  rw [stepWeight, stepTransitionDensity_eq]; ring
end YangMills.Construction.ResponseInTheExpansion.StepMeanOfStates
end

open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.StepSettings YangMills.Construction.StepCosts YangMills.Construction.TorusLumps YangMills.Construction.TorusFields YangMills.Construction.LumpContours YangMills.Construction.WeightedResponses
theorem stageStates_measurable : StageStatesMeasurableStatement := by
  intro ℓ hf T s
  induction s with
  | zero =>
    intro n _
    have hY (a) : MeasurableSet
        {W : TorusField n | thickening (2 * clusterRange T.base.coupling) (torusHotSites ℓ W) = a} :=
      MeasurableFibres.measurableSet_predicate (torusHotSites ℓ) (FreeEnergiesOfTheFlow.measurableSet_torusHotSites_eq ℓ n)
        (fun H => thickening (2 * clusterRange T.base.coupling) H = a)
    have h := MeasurableFibres.measurable_of_countable_fibres
      (fun W : TorusField n => thickening (2 * clusterRange T.base.coupling) (torusHotSites ℓ W)) hY (fun a W =>
      (⟨a, fun _ => T.basePoint⟩ : Σ Y : Finset (TorusSite n), (Y → T.base.labels.Ω))) (fun a => measurable_const)
    exact measurable_id.prodMk h
  | succ s ih =>
    intro n _
    have hp : Measurable fun u : MarkedSample ℓ (s + 1) n => (stageState T s (n * ℓ.side) u.1, u.2) :=
      ((ih (n * ℓ.side)).comp measurable_fst).prodMk measurable_snd
    exact (FreeEnergiesOfTheFlow.measurableNextStageState_holds ℓ hf T s n).comp hp
end YangMills.Construction.ResponseInTheExpansion
