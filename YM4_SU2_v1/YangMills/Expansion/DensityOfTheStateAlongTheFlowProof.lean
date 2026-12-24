import YangMills.Expansion.Observables.ManyLevelsOfSeveralSupportsProof
import YangMills.Response.Observables.MarkedStepDisintegration
import YangMills.Expansion.FreeEnergy.FittedResponsesAreMeansProof
import YangMills.Expansion.DensityOfTheStateAlongTheFlow
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.StageDensity
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts WeightedResponses ResponseInTheExpansion
  ClusterExpansionOfAStep StepReturn RenormalizationStepParameters StepFloors ColdStepAtMirrorFrames

variable {R : StepSetup} {n : ℕ} [NeZero n] in
private theorem sum_over_hulls_eq (hC : ConfigurationSupportedOnCoarseHull)
    (hA : ConfigurationWeightsSum) (hH : CoarseHullIsHullState) (hR : R.IsWellPosed)
    (hside : IsBlockTorusSide R.params n) {G : TorusField n × CoarseState R n → ENNReal} (V : TorusField n) :
    ∑ Y : Finset (TorusSite n), ∫⁻ ω, G (V, ⟨Y, ω⟩) * coarseStateMass R (hotCoreSites R V) V ⟨Y, ω⟩
      ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) =
    (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState R.params R.nextRange V),
      ∫⁻ ω, G (V, ⟨Y, ω⟩) * ENNReal.ofReal (coarseWeightExpansion R n V Y ω)
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)) := by
  refine (Finset.sum_subset (Finset.filter_subset (IsHullState R.params R.nextRange V) _) ?_).symm.trans ?_
  · refine @fun Y hy hY => (lintegral_congr fun ω => ?_).trans lintegral_zero
    refine mul_eq_zero_of_right _ ?_; rw [ClusterExpansionOfAStep.coarseStateMass_eq_sum]
    refine Finset.sum_eq_zero fun bad _ => Finset.sum_eq_zero fun Yt _ => Finset.sum_eq_zero fun b _ => ?_
    refine (hC R hR n hside.coarse_floor (hotCoreSites R V) V bad Yt b).1 ⟨Y, ω⟩ fun e => hY ?_
    change Y = coarseHull R.params.side R.range R.nextRange bad Yt (hotCoreSites R V) at e
    exact Finset.mem_filter.mpr ⟨hy, e.symm ▸
      hH R.params hR.admissible R.range R.nextRange hR.range_le hR.nextRange_ge n hside.1 V bad Yt⟩
  · refine Finset.sum_congr rfl fun Y hY => lintegral_congr_ae ?_
    exact (coarseStateMass_ae_lt_top hC hA hH hR hside V Y hY).mono fun ω hω =>
      congrArg (_ * ·) (by
        simp only [coarseWeightExpansion, NeZero.ne n, dite_false]
        exact (ENNReal.ofReal_toReal hω.ne).symm)

variable {ℓ : TorusLumps.StepParameters} in
private theorem density_base (T : WeightedResponses.StageTower ℓ) (β : ℝ)
    (hst : ResponseInTheExpansion.StageTower.StartsAtWilson T β) (n : ℕ) [NeZero n]
    (hm : Measurable (wilsonWeight β n)) (hpos : 0 < ∫ W, wilsonWeight β n W ∂(fieldHaar n))
    (hB : Measurable (stageState T 0 n)) {G : StageState T 0 n → ENNReal} (hG : Measurable G) :
    ENNReal.ofReal (∫ W, wilsonWeight β n W ∂(fieldHaar n)) * ∫⁻ u, G (stageState T 0 n u) ∂(markedSampleLaw T β 0 n) =
    ∫⁻ W, (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState ℓ (clusterRange T.base.coupling) W),
      ∫⁻ ω, G (W, ⟨Y, ω⟩) * ENNReal.ofReal (T.base.labelWeight n W Y ω)
        ∂(Measure.pi fun _ : Y => T.base.labels.μ)) ∂(fieldHaar n) := by
  set c := ∫ W, wilsonWeight β n W ∂(fieldHaar n) with hc
  have hlaw : wilsonLaw β n = (fieldHaar n).withDensity fun W => ENNReal.ofReal (wilsonWeight β n W / c) := by
    simp [wilsonLaw, hc, wilsonWeight, NeZero.ne n]
  have hf : Measurable fun u : TorusField n => G (stageState T 0 n u) := hG.comp hB
  have hu : ({T.basePoint} : Set T.base.labels.Ω) = Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_singleton_iff.mpr (hst.eq_basePoint ω)
  have : IsProbabilityMeasure T.base.labels.μ := ⟨hu ▸ hst.measure_basePoint⟩
  change ENNReal.ofReal c * (∫⁻ W : TorusField n, G (stageState T 0 n W) ∂(wilsonLaw β n)) = _
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ (hm.div_const c).ennreal_ofReal hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun W => ?_
  let Y := thickening (2 * clusterRange T.base.coupling) (torusHotSites ℓ W)
  rw [Finset.sum_eq_single_of_mem Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, minimalHull_isHullState⟩)]
  · have hconst (ω : Y → T.base.labels.Ω) : G (W, ⟨Y, ω⟩) * ENNReal.ofReal (T.base.labelWeight n W Y ω) =
          G (stageState T 0 n W) * ENNReal.ofReal (wilsonWeight β n W) := by
      rw [hst.labelWeight_eq n W _ ω, if_pos rfl, show ω = fun _ => T.basePoint from funext fun z => hst.eq_basePoint (ω z)]
      rfl
    rw [lintegral_congr hconst, lintegral_const, measure_univ, mul_one, Pi.mul_apply,
      ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne', mul_comm]
  · intro Z _ hZ; simp [hst.labelWeight_eq, hZ, Y]
theorem stageStateDensity_holds (hStep : StageMassStep)
    (hC : ConfigurationSupportedOnCoarseHull) (hA : ConfigurationWeightsSum) (hH : CoarseHullIsHullState)
    (hB : StageStatesMeasurableStatement) (hLaw : ChainIsProbabilityLaw)
    : stageStateDensityStatement := fun a ha => by
  refine ⟨0, fun _ => 1, fun _ => one_pos, fun L _ _ Tb _ _ hT _ => ?_⟩
  obtain ⟨yF, hWell⟩ := StateMass.eventually_wellPosed hT
  refine ⟨max Tb.floorMin yF, fun y hy hret hwil T β k => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hy; have hfit : (Tb.stepParameters y).Admissible := hT.fits y h1
  induction k with
  | zero =>
    intro n _ hst _ hs G hG; have hβ : y ≤ β := hst.le_flowCouplings (Nat.zero_le _)
    exact density_base T β hst.startsAtWilson n ((hwil β hβ).1 n hs.coarse_floor).1
      (hLaw _ hfit hfit.depth_lt β (fun _ => 0) 0 n).1 (hB _ hfit T 0 n) hG
  | succ j ih =>
    intro n _ hst hcoin hs G hG
    have hj := Nat.le_succ j; have hon := hst.onFamily j hj
    have hβ : y ≤ β := hst.le_flowCouplings (Nat.zero_le _)
    obtain ⟨hrow, hm⟩ := SmallTorusCopies.couplingFlow_expansion_and_step_bound hret (hwil β hβ) j
      fun i hi => hst.le_flowCouplings (hi.trans hj)
    rw [← hst.coupling_eq (j + 1) (by omega), ← hst.coupling_eq j (by omega)] at hm
    rw [← hst.stage_functional_eq j (by omega)] at hrow; have hR := hWell h2 hon hm hrow.1
    refine (hStep _ T β j n hR hs.coarse_floor hs.1 hcoin (hB _ hfit T j _) _
      (ih (n * (Tb.stepParameters y).side) (hst.mono hj) hcoin hs.mul_side) G hG).trans ?_
    exact lintegral_congr fun V => sum_over_hulls_eq hC hA hH hR hs (G := G) V
end YangMills.Construction.StageDensity
