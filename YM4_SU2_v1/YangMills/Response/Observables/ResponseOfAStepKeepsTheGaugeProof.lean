import YangMills.Response.Observables.ColdImageIsLinearProof
import YangMills.Polymers.Contours.ImageStateKeepsTheGaugeProof
open scoped Classical
namespace YangMills.Construction.ResponseInTheExpansion
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Set
open StepSettings TorusLumps TorusFields StepCosts StepMarks StepGas StepFrames FieldHaar BlockAverages GaugeFixing
  LumpContours ColdStepAtMirrorFrames TorusContours TopLevelSites QuaternionLog BlockPlaces ClusterExpansionOfAStep WeightedResponses
  RenormalizationStepParameters ColdChain
namespace StepResponseGauge
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem integral_labels_gauge (Λ : LabelSpace) {m : ℕ} [NeZero m] (G : TorusSite m → UnitQuaternion)
    {S S' : Finset (TorusSite m)} (h : S' = S) (f' : (S' → Λ.Ω) → ℝ) (f : (S → Λ.Ω) → ℝ)
    (hf : ∀ ν ν', (∀ z hz hz', ν' ⟨z, hz⟩ = Λ.act S G ν ⟨z, hz'⟩) → f' ν' = f ν) :
    ∫ ν', f' ν' ∂(Measure.pi fun _ : S' => Λ.μ) = ∫ ν, f ν ∂(Measure.pi fun _ : S => Λ.μ) := by
  subst h; rw [← (Λ.act_keeps S' G).integral_comp (Λ.gaugeMeasurableEquiv S' G).measurableEmbedding f']
  exact integral_congr_ae (ae_of_all _ fun ν => hf ν _ fun _ _ _ => rfl)
variable (hl : CoarseLabelFacts R) (hR : R.IsWellPosed) (hF : R.ColdChainFits)
    (hfr : FrameCovariance) (hk : KernelGaugeInvariance) (hh : HaarInvariantUnderSymmetries)
    (hn : R.params.n₀ ≤ n) {S C : Finset (TorusSite n)} {s : ℝ} (V : TorusField n)
    (hsit : IsStepSituation R.params R.nextRange V S C s) (g : TorusSite n → UnitQuaternion)
include hl hR hF hfr hk hh hn S C s V hsit g
theorem caseIntegral_gauge (q : CoarseState R n) (Fn Fn' : CaseFunction R n)
    (hFF : ∀ (W : TorusField (n * R.params.side)) (Yt' : Finset (TorusSite (n * R.params.side))) (ωt : Yt' → R.labels.Ω)
      (bad' : Finset (TorusBond (n * R.params.side))) (b' : BaseChoice R.params.side n),
      IsLiveState R.params R.coupling R.labelWeight W Yt' ωt →
      b' ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) →
      Fn' (TorusFields.gaugeTransform (blockConstantGauge R.params.side g) W) Yt'
        (R.labels.act Yt' (blockConstantGauge R.params.side g) ωt) bad' b' = Fn W Yt' ωt bad' b') :
    caseIntegral R C (TorusFields.gaugeTransform g V) (q.gaugeTransform g) Fn' = caseIntegral R C V q Fn := by
  refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  have hL6 := hR.readsCaseTests.side_le_six_mul_range
  have hLn' : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  let G := blockConstantGauge R.params.side g
  rw [← ((hh _).1 G).integral_comp (TorusLumps.gaugeMeasurableEquiv G).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  have hrest : (q.gaugeTransform g).unlabelled Yt = q.unlabelled Yt := by
    rw [unlabelled_eq_sdiff, unlabelled_eq_sdiff, labelSet_gaugeTransform]
  refine integral_labels_gauge R.labels (blockConstantGauge R.params.side g) hrest _ _ fun ν ν' hν => ?_
  unfold caseTerm; by_cases hfit : FitsWithin q Yt
  · have hf := ClusterExpansionOfAStep.fieldWithStoredLinks_gaugeTransform q g W
    have hlab := ClusterExpansionOfAStep.fillLabels_gaugeTransform q g Yt hfit.1 hfit.2 ν ν' hν
    rw [hf, hlab, ClusterExpansionOfAStep.coarseStateOf_gaugeTransform hL6,
      ClusterExpansionOfAStep.isHullState_gaugeTransform_iff (R := R) hR.admissible hLn' (blockConstantGauge R.params.side g) _ R.range Yt]
    simp only [gaugeState_eq_iff hl g]
    by_cases h : IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
        coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q
    · simp only [if_pos h, stepWeight_gaugeTransform_of_stepSituation hR hF hfr hk hn V hsit g _ Yt _ bad b h.1]
      exact ColdStepLinear.mul_stepWeight_congr hR.hasExpansions hn h.1 (hFF _ Yt _ bad b)
    · simp only [if_neg h]
  · have impossible {p : CoarseState R n} (hp : ¬ FitsWithin p Yt) (F L) :
        coarseStateOf R C F Yt L bad b ≠ p := fun h => hp (h ▸ fitsWithin_coarseStateOf hL6 C F Yt L bad b)
    simp only [impossible hfit, impossible (mt (fitsWithin_gaugeTransform_iff q g Yt).mp hfit), and_false, if_false]
end StepResponseGauge
open StepResponseGauge in
theorem stepResponseGaugeInvariant_holds (hfr : FrameCovariance) (hk : KernelGaugeInvariance)
    (hh : HaarInvariantUnderSymmetries) (hsg : BondScoreGaugeInvariantStatement) : StepResponseGaugeInvariant := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ K => ⟨0, fun y _ R A _ hAt hS hL => ?_⟩⟩
  have hfit := hS.admissible; have hF := hAt.onFamily.coldChainFits hT
  have transport {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n) {S C : Finset (TorusSite n)}
      {s : ℝ} (W : TorusField n) (hsit : IsStepSituation R.params R.nextRange W S C s)
      (g : TorusSite n → UnitQuaternion) (q : CoarseState R n) (y' : TorusSite n)
      (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
      caseMean R C (TorusFields.gaugeTransform g W) (q.gaugeTransform g) (caseResponse A (TorusFields.gaugeTransform g W) y' h) =
        caseMean R C W q (caseResponse A W y' h) := by
    unfold caseMean; refine congrArg₂ (· / ·) ?_ (coarseStateWeight_gauge hL hS hF hfr hk hh hn W hsit g q)
    refine caseIntegral_gauge hL hS hF hfr hk hh hn W hsit g q
      (caseResponse A W y' h) (caseResponse A (TorusFields.gaugeTransform g W) y' h) ?_
    intro W' Yt ωt bad b hl hb; unfold caseResponse
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => ?_) ?_
    · exact hAt.admissible.bounds.hull_gauge _ (IsBlockTorusSide.of_coarse_floor hn) z
        (blockConstantGauge R.params.side g) W' Yt ωt hl h
    · unfold blockBondScores; refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
      exact congrArg₂ (· + ·) (hsg R.params hfit R.coupling n g W' W b (y', i) hb)
        (hsg R.params hfit R.coupling n g W' W b (y' - TorusFields.unitStep n i, i) hb)
  refine ⟨fun n _ hn y' g W hc h => ?_, fun n _ hn y' g W Y ω hl h => ?_⟩
  · have hsit : IsStepSituation R.params R.nextRange W Finset.univ ∅ (9 / 8 * R.params.threshold) :=
      Or.inr ⟨hn, fun x μ ν h => (hc x μ ν h).trans (by linarith [hfit.σ_pos]), rfl, rfl, rfl⟩
    have hq : (emptyCoarseState R (n := n)).gaugeTransform g = emptyCoarseState R := by
      unfold emptyCoarseState StepSettings.CoarseState.gaugeTransform; congr 1
      exact funext fun z => absurd z.2 (Finset.notMem_empty _)
    have e := transport hn W hsit g (emptyCoarseState R) y' h; rwa [hq] at e
  · have hC : hotCoreSites R (TorusFields.gaugeTransform g W) = hotCoreSites R W := by
      unfold hotCoreSites torusHotSites
      rw [_root_.YangMills.Construction.ClusterExpansionOfAStep.torusHotLumps_gaugeTransform (R := R) hfit hn.1]
    have e := transport hn.coarse_floor W (S := Finset.univ \ thickening lumpRange (torusHotSites R.params W))
      (C := hotCoreSites R W) (Or.inl ⟨hn, rfl, rfl, rfl⟩) g ⟨Y, ω⟩ y' h
    unfold ResponseSetup.hullStep; rwa [hC]
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses TorusLumps TorusFields StepCosts
theorem bondScoreGaugeInvariant_holds (hS : BondScoreProperties) : BondScoreGaugeInvariantStatement := by
  intro ℓ hfit x n _ g W V b c hb; have hs := (hS ℓ hfit x n b c).2.1; rw [hs, hs]
  have h := KernelGauge.bondObservable_gauge
    (fun r q => r * (deriv partitionFn (ℓ.coupling * x * r) / partitionFn (ℓ.coupling * x * r)) - q)
    hfit g W V b hb (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
  simp only [KernelGauge.bondObservable, TorusLumps.coarseLevelField, WeightedResponses.readAtLevel_torusSiteInFrame] at h
  exact h
end YangMills.Construction.ResponseInTheExpansion
