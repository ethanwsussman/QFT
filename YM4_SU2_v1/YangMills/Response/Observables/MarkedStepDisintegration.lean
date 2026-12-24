import YangMills.Response.Observables.TowerAtTheParameters
import YangMills.Response.Observables.PairsAtALevel
import YangMills.Response.Observables.CasesAtAMarkedStep
import YangMills.Response.Observables.LevelsOfAFlow
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open BlockAverages LumpContours ColdStepAtMirrorFrames WeightedResponses StepSettings TorusLumps TorusFields
abbrev ConditionalMeanOfCasesAt (Tb : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) : Prop :=
  ∀ (T : StageTower (Tb.stepParameters y)) (β : ℝ) (s n : ℕ) [NeZero n],
    IsTowerAtParameters Tb y T β s → IsCutoff ((Tb.stepParameters y).threshold / 64) T.base.barrierFn → T.MarksMeasurable →
    (T.stage s).toStepSetup.IsWellPosed → IsBlockTorusSide (Tb.stepParameters y) (n * (Tb.stepParameters y).side) →
    (Tb.stepParameters y).side ∣ n → FreeEnergies.BoundedCaseMeansAt T β s n
def conditionalMeanIsCaseMeanStatement : Prop := HoldsAtAdmissibleParameters ConditionalMeanOfCasesAt
theorem stageState_weight_pos_of_condMean_one {ℓ : TorusLumps.StepParameters} (T : StageTower ℓ) (β : ℝ)
    (s n : ℕ) [NeZero n] [IsProbabilityMeasure (markedSampleLaw T β (s + 1) n)]
    (hm : stageSigma T (s + 1) n ≤ markedSampleMeasurableSpace ℓ (s + 1) n)
    (hMean : ((markedSampleLaw T β (s + 1) n)[fun _ => (1 : ℝ) | stageSigma T (s + 1) n])
      =ᵐ[markedSampleLaw T β (s + 1) n] fun u =>
        caseMean (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup u.2.2.1) u.2.2.1
          (stageState T (s + 1) n u).2 (fun _ _ _ _ _ => 1)) :
    ∀ᵐ u ∂markedSampleLaw T β (s + 1) n,
      0 < coarseStateWeight (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup u.2.2.1)
        u.2.2.1 (stageState T (s + 1) n u).2 := by
  rw [condExp_const (μ := markedSampleLaw T β (s + 1) n) hm (1 : ℝ)] at hMean
  filter_upwards [hMean] with u hu
  let R := (T.stage s).toStepSetup; let V := u.2.2.1
  let q : CoarseState R n := (stageState T (s + 1) n u).2
  have hnz : coarseStateWeight R (hotCoreSites R V) V q ≠ 0 := fun h0 => by
    change (1 : ℝ) = caseMean R (hotCoreSites R V) V q (fun _ _ _ _ _ => 1) at hu
    rw [caseMean, h0, div_zero] at hu; exact one_ne_zero hu
  exact lt_of_le_of_ne ENNReal.toReal_nonneg hnz.symm
end YangMills.Construction.ResponseInTheExpansion

noncomputable section
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps StepSettings StepCosts

instance (ℓ : StepParameters) (n : ℕ) [NeZero n] : SFinite (stepReferenceMeasure ℓ n) := by
  unfold stepReferenceMeasure; infer_instance

theorem lintegral_stepReferenceMeasure {ℓ : StepParameters} {n : ℕ} [NeZero n]
    {g : StepOutcome ℓ n → ENNReal} (hg : Measurable g) : ∫⁻ d, g d ∂(stepReferenceMeasure ℓ n) =
      ∑ b : BaseChoice ℓ.side n, ∫⁻ V : TorusField n, ∑ bad : BondSet (n * ℓ.side), g (b, V, bad) ∂(fieldHaar n) := by
  unfold stepReferenceMeasure; rw [lintegral_prod _ hg.aemeasurable, lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_prod (fun y : TorusField n × BondSet (n * ℓ.side) => g (b, y))
    (hg.comp measurable_prodMk_left).aemeasurable]
  exact lintegral_congr fun V => by rw [lintegral_count, tsum_fintype]

theorem lintegral_lintegral_stepReferenceMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {ℓ : StepParameters} {n : ℕ} [NeZero n] {g : X × StepOutcome ℓ n → ENNReal}
    (hg : Measurable g) : ∫⁻ x, ∫⁻ d, g (x, d) ∂(stepReferenceMeasure ℓ n) ∂μ = ∫⁻ V : TorusField n,
    ∑ bad : BondSet (n * ℓ.side), ∑ b : BaseChoice ℓ.side n, ∫⁻ x, g (x, (b, V, bad)) ∂μ ∂(fieldHaar n) := by
  have hm : Measurable fun d => ∫⁻ x, g (x, d) ∂μ := hg.lintegral_prod_left'
  have hb (b : BaseChoice ℓ.side n) (bad : BondSet (n * ℓ.side)) : Measurable fun V : TorusField n =>
    ∫⁻ x, g (x, (b, V, bad)) ∂μ := hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [lintegral_lintegral_swap (μ := μ) (ν := stepReferenceMeasure ℓ n)
    (f := fun x d => g (x, d)) hg.aemeasurable, lintegral_stepReferenceMeasure hm]
  rw [← lintegral_finsetSum _ fun b _ => Finset.measurable_sum _ fun bad _ => hb b bad]
  exact lintegral_congr fun _ => Finset.sum_comm

theorem lintegral_marked_step {R : StepSetup} {n : ℕ} [NeZero n] {K : (Y : Finset (TorusSite (n * R.params.side))) →
      TorusField (n * R.params.side) → (Y → R.labels.Ω) → StepOutcome R.params n → ENNReal}
    (hK : ∀ Y : Finset (TorusSite (n * R.params.side)),
      Measurable fun p : (TorusField (n * R.params.side) × (Y → R.labels.Ω)) × StepOutcome R.params n =>
        K Y p.1.1 p.1.2 p.2) :
    ∫⁻ W, ∑ Y : Finset (TorusSite (n * R.params.side)), ∫⁻ ω : Y → R.labels.Ω,
      ∫⁻ d, K Y W ω d ∂(stepReferenceMeasure R.params n) ∂(Measure.pi fun _ => R.labels.μ)
        ∂(fieldHaar (n * R.params.side)) =
    ∫⁻ V : TorusField n, ∑ bad : BondSet (n * R.params.side), ∑ Y : Finset (TorusSite (n * R.params.side)),
      ∑ b : BaseChoice R.params.side n, ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, K Y W ω (b, V, bad)
        ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) ∂(fieldHaar n) := by
  classical
  let μ := fieldHaar (n * R.params.side)
  let ν := fun Y : Finset (TorusSite (n * R.params.side)) => Measure.pi fun _ : Y => R.labels.μ
  have hin (Y : Finset (TorusSite (n * R.params.side))) : Measurable fun p : TorusField (n * R.params.side) × (Y → R.labels.Ω) =>
      ∫⁻ d, K Y p.1 p.2 d ∂(stepReferenceMeasure R.params n) := (hK Y).lintegral_prod_right'
  have hr (Y) : Measurable fun d : StepOutcome R.params n =>
      ∫⁻ p : TorusField (n * R.params.side) × (Y → R.labels.Ω), K Y p.1 p.2 d ∂(μ.prod (ν Y)) :=
    (hK Y).lintegral_prod_left'
  have he (Y) (d : StepOutcome R.params n) : ∫⁻ p : TorusField (n * R.params.side) × (Y → R.labels.Ω),
    K Y p.1 p.2 d ∂(μ.prod (ν Y)) = ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, K Y W ω d ∂(ν Y) ∂μ :=
    lintegral_prod _ ((hK Y).comp measurable_prodMk_right).aemeasurable
  have hpart (Y) (b : BaseChoice R.params.side n) (bad : BondSet (n * R.params.side)) :
      Measurable fun V : TorusField n => ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, K Y W ω (b, V, bad) ∂(ν Y) ∂μ := by
    simp_rw [← he]; exact (hr Y).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [lintegral_finsetSum _ fun Y _ => (hin Y).lintegral_prod_right']
  have hs (Y) : ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, ∫⁻ d, K Y W ω d ∂(stepReferenceMeasure R.params n) ∂(ν Y) ∂μ =
        ∫⁻ V : TorusField n, ∑ bad : BondSet (n * R.params.side), ∑ b : BaseChoice R.params.side n,
          ∫⁻ W, ∫⁻ ω : Y → R.labels.Ω, K Y W ω (b, V, bad) ∂(ν Y) ∂μ ∂(fieldHaar n) := by
    rw [← lintegral_prod _ (hin Y).aemeasurable, lintegral_lintegral_stepReferenceMeasure (μ.prod (ν Y)) (hK Y)]
    simp only [he]
  refine (Finset.sum_congr rfl fun Y _ => hs Y).trans ?_
  rw [← lintegral_finsetSum _ fun Y _ => Finset.measurable_sum _ fun bad _ =>
    Finset.measurable_sum _ fun b _ => hpart Y b bad]
  exact lintegral_congr fun _ => Finset.sum_comm

def StageMassStep : Prop := ∀ (ℓ : StepParameters) (T : StageTower ℓ) (β : ℝ) (s n : ℕ) [NeZero n],
    (T.stage s).toStepSetup.IsWellPosed → ℓ.n₀ ≤ n → ℓ.side ∣ n → T.MarksMeasurable →
    Measurable (stageState T s (n * ℓ.side)) → ∀ c : ENNReal,
    (∀ G : StageState T s (n * ℓ.side) → ENNReal, Measurable G →
      c * ∫⁻ u, G (stageState T s (n * ℓ.side) u) ∂(markedSampleLaw T β s (n * ℓ.side)) =
      ∫⁻ W, (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange (T.stage s).coupling) W),
        ∫⁻ ω, G (W, ⟨Y, ω⟩) * ENNReal.ofReal ((T.stage s).labelWeight (n * ℓ.side) W Y ω)
          ∂(Measure.pi fun _ : Y => (T.stage s).labels.μ)) ∂(fieldHaar (n * ℓ.side))) →
    ∀ G : StageState T (s + 1) n → ENNReal, Measurable G →
      c * ∫⁻ u, G (stageState T (s + 1) n u) ∂(markedSampleLaw T β (s + 1) n) =
      ∫⁻ V, ∑ Y : Finset (TorusSite n), ∫⁻ ω, G (V, ⟨Y, ω⟩) *
        coarseStateMass (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup V) V ⟨Y, ω⟩
          ∂(Measure.pi fun _ : Y => coarseLabelMeasure (T.stage s).labels.μ ℓ.side) ∂(fieldHaar n)
end YangMills.Construction.WeightedResponses
