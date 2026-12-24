import YangMills.Expansion.Frames.PropertiesOfTheDensitiesProof
import YangMills.Polymers.Contours.ActionAlongMovesProof
import YangMills.Response.Contours.ClassesOfAStepAreCountedProof
import YangMills.Response.Contours.DensitiesInCoordinatesForm
import YangMills.Response.Contours.ImageFactorIsBorelProof
import YangMills.Polymers.Contours.SlopeAtTheFramesProof
import YangMills.Polymers.Contours.LogOfTheHaarDensityIsSmoothProof
import YangMills.Flow.Observables.ImageOfOneAtABlockProof
import YangMills.Expansion.Observables.ExponentIsLocalProof
import YangMills.Polymers.Contours.HaarOfFieldsIsKeptProof
import YangMills.Polymers.Contours.IsometriesCarryTheKernelProof
import YangMills.Expansion.Bounds.MeanOnTwoToriProof
import YangMills.Expansion.Bounds.TheScaledPartsAreSmoothProofForm
import YangMills.Expansion.Bounds.ConvergenceOfTheStepCoefficient
import YangMills.Expansion.Frames.LimitFormOfAColdExpansionProof
import YangMills.Polymers.Contours.TopOfACurvedChainIsAbelianProofForm
import YangMills.Polymers.Chains.FlatTopCostsNothingProof
import YangMills.Response.Frames.HaarMeasureInLogarithmicCoordinatesProof
import YangMills.StepBounds.ExpansionsBetweenCompareProof
import YangMills.Response.Frames.BlockEnergyUnderGaugesAndShiftsProof
import YangMills.Response.Frames.LeastFieldFromACriticalJetProof
import YangMills.Flow.LinearFieldInTheChartProof
import YangMills.Expansion.Contours.FormOfTheSharesProof
namespace YangMills.Construction.TheStatementsProvedTogether
theorem response_near_flat_top : ResponseInTheExpansion.nearUniformTopResponseStatement :=
  ResponseInTheExpansion.nearUniformTopResponseStatement_holds axial_gauge_bond_bound frame_gauge_covariant
    cubic_torus_cell_geometry secondDeriv_along_motions_close
    deriv_bound_along_flow near_motion_components_two_tops
    motion_above_frames_bound cutoff_near_flat_field
    derivs_near_uniformTop interpolated_frames_controlled frame_bounds_eventually
alias second_order_along_motion := ColdStepAtMirrorFrames.secondOrderAlongMotionFormula_proof
theorem second_order_kills_gradients : ColdStepAtMirrorFrames.SecondDerivGradientInvariant :=
  ColdStepAtMirrorFrames.secondDerivGradientInvariant_holds second_order_along_motion gauge_along_motion
theorem parallelTransport_along_line : ColdStepAtMirrorFrames.expansionTransportStatement :=
  ColdStepAtMirrorFrames.expansionTransportStatement_holds transport_conditions_eventually
    response_near_flat_top transport_bounds_six_derivs expansion_locality.1
    (ColdStepAtMirrorFrames.expansionSecondDerivFlat_holds flat_response_sum_bound
       axial_response_of_minimizers flat_response_scalar second_order_along_motion
       ColdStepAtMirrorFrames.firstDerivVanishesAtUniform second_order_kills_gradients motion_above_frames_bound)
theorem family_transport_everyScale : Interpolation.TransportAtEveryScale :=
  Interpolation.TransportOfFamily.transportAtEveryScale_of_scaling parallelTransport_along_line
alias second_order_on_side_multiples := AbelianSecondOrder.secondOrderOnMultiplesOfSide
alias constant_curvature_chain_abelian := ColdStepAtMirrorFrames.constantCurvatureChain_abelian
theorem flatLimit_of_expansion : ColdStepAtMirrorFrames.FlatLimitFromExpansion :=
  ColdStepAtMirrorFrames.flatLimit_of_expansion second_order_on_side_multiples
    (ColdStepAtMirrorFrames.constantCurvatureTopOnTorus_of_abelian constant_curvature_chain_abelian) ColdStepAtMirrorFrames.topFamilyOnTori_holds
theorem frame_density_is_curvature_family : ColdStepAtMirrorFrames.expansionAtFrameIsCurvatureFamily :=
  ColdStepAtMirrorFrames.expansionAtFrameIsCurvatureFamily_of_topFamilyOnTori ColdStepAtMirrorFrames.topFamilyOnTori_holds
theorem constant_curvature_minimal_action : ColdStepAtMirrorFrames.ConstantCurvatureMinimalAction :=
  ColdStepAtMirrorFrames.constantCurvatureMinimalAction_holds constant_curvature_chain_abelian
    minimalAction_gauge_invariant ColdStepAtMirrorFrames.linearFieldChartGauge_holds
    (ColdStepAtMirrorFrames.minimalOfCriticalJet_holds contDiff_log_conj_exp)
    (ColdStepAtMirrorFrames.criticalAtExactFit form_composition_jet)
theorem flat_form_at_minimizer : ColdStepAtMirrorFrames.flatLimitAtMinimizerStatement :=
  ColdStepAtMirrorFrames.flatLimitAtMinimizer second_order_on_side_multiples flatLimit_of_expansion
    frame_density_is_curvature_family ColdStepAtMirrorFrames.localFamilyOnTori_holds
    (ColdStepAtMirrorFrames.expansionAtMinimizingChainField_holds constant_curvature_minimal_action
      constant_curvature_chain_abelian)
    (ColdStepAtMirrorFrames.constantCurvatureLevelOnTorus_holds constant_curvature_chain_abelian)
theorem flat_limit_above_frame : ColdStepAtMirrorFrames.flatLimitAboveFrameStatement :=
  ColdStepAtMirrorFrames.flatLimitAboveFrameStatement_holds parallelTransport_along_line
    frame_bounds_eventually flat_form_at_minimizer
    (ColdStepAtMirrorFrames.expansionAtFrameIsLocalDensity_of_chartEquivariance chart_gauge_shift_equivariant)
theorem mirror_frame_exponent_convex : ColdStepAtMirrorFrames.exponentConvexityStatement :=
  ColdStepAtMirrorFrames.ExponentConvexity.exponentConvexity_holds convex_above_chart_point frame_bounds_eventually

theorem admissible_moment_bounds : ColdStepAtMirrorFrames.AdmissibleMomentBoundsHold :=
  ColdStepAtMirrorFrames.admissibleMomentBoundsHold_of_cutoff convex_measure_moment_bound
    normalizedBallLaw_isProbabilityMeasure
theorem frozen_potential_expectation_factorizes : ColdStepAtMirrorFrames.FrozenPotentialExpectationFactorizes :=
  ColdStepAtMirrorFrames.frozenPotentialExpectationFactorizes_of_cutoff normalizedBallLaw_isProbabilityMeasure
alias interpolated_gibbs_mean_smooth := GibbsInterpolation.interpolatedGibbsMeanSmooth
theorem secondOrder_abelianFields : TorusLumps.SecondOrderAtAbelianFields :=
  TorusLumps.SecondOrderAtAbelianFields.of_secondOrderOnMultiplesOfSide second_order_on_side_multiples
theorem block_energy_gauge_shift_invariant : ColdStepAtMirrorFrames.CellEnergyShareInvariant :=
  ColdStepAtMirrorFrames.CellEnergyShareInvariance.cellEnergyShareInvariant_holds cold_estimates_at_every_depth
alias iteratedFDeriv_param_diff := Calculus.iteratedFDerivParamDiff_holds

theorem cold_expansion_regular : ColdStepAtMirrorFrames.ColdExpansionRegular :=
  ColdStepAtMirrorFrames.coldExpansionRegular_of_limitForm ColdStepAtMirrorFrames.limitFormVanishesOnLinearPotentials_proof
theorem frame_near_cutoff_minimizer : StepFrames.FrameNearMinimizer :=
  StepFrames.frameNearMinimizer_holds isRegular_compl_thickening
theorem cold_plaquette_of_small_frame_deviation : StepFrames.coldPlaquette_of_small_frameDeviation :=
  StepFrames.coldPlaquette_of_small_frameDeviation_holds isRegular_compl_thickening frame_near_cutoff_minimizer
theorem family_admission : ClusterExpansionOfAStep.FamilyAdmissionAtParameters :=
  GroundWeight.familyAdmissionAtParameters_holds cold_plaquette_of_small_frame_deviation frame_near_cutoff_minimizer Assembled.charted_field_contour_bound
theorem cold_chart_bounds : StepSettings.ColdChartSettingIsCold ∧ ClusterExpansionOfAStep.ContourMeanAtColdField :=
  ColdChartFields.coldChartBounds family_admission
theorem smallFieldChart_setting_isSmallField : StepSettings.ColdChartSettingIsCold := cold_chart_bounds.1
theorem contour_mean_at_cold_field : ClusterExpansionOfAStep.ContourMeanAtColdField := cold_chart_bounds.2
alias weyl_integration_formula_su2 := ColdStepAtMirrorFrames.weylIntegrationFormula_holds
theorem constant_curvature_min_action : ColdStepAtMirrorFrames.constantCurvatureMinimalActionStatement := by apply TheStatementsProvedTogether.constant_curvature_minimal_action
theorem constant_curvature_chain_top_abelian : TorusLumps.TopOfConstantCurvatureChainIsAbelian :=
  ClusterExpansionOfAStep.ConstantCurvatureTop.topOfConstantCurvatureChainIsAbelian_holds constant_curvature_chain_abelian
theorem least_action_plane_field : PlaneFields.LeastActionAtPlaneField :=
  PlaneFieldAction.leastActionAtPlaneField_of constant_curvature_min_action constant_curvature_chain_top_abelian Assembled.exists_admissible_parameters
alias abelian_field_of_angles_curvature := TorusLumps.abelianFieldOfAngles_hasCurvature
theorem invariantFamily_curvatureForm : TorusLumps.InvariantFamilyCurvatureForm :=
  TorusLumps.invariantFamilyCurvatureForm_of_secondOrder secondOrder_abelianFields abelian_field_of_angles_curvature
theorem flat_top_vanishes : BlockAverages.flatTopVanishingStatement :=
  BlockAverages.flatTopVanishing Assembled.exists_minimal_block_chain
theorem shares_sum_eq_action : StepCosts.SharesSumToAction :=
  StepCosts.sharesSumToAction Assembled.exists_minimal_block_chain
theorem level_shares_curvature_family : ShareFamilies.LevelSharesFormCurvatureFamily :=
  ShareFamilies.CurvatureFamilyProof.levelSharesFormCurvatureFamily_proof potential_sums_finite
    shares_sum_eq_action flat_top_vanishes
theorem block_factor_curvature_form : ShareFamilies.LevelSharesHaveUnitCurvatureForm :=
  ShareFamilies.levelSharesHaveUnitCurvatureForm_of_parts invariantFamily_curvatureForm secondOrder_abelianFields level_shares_curvature_family least_action_plane_field
theorem freezing_expectation_comparison : Freezing.expectationComparisonBound :=
  Freezing.expectationComparisonBound_holds admissible_potential_stable admissible_moment_bounds
    convex_observable_covariance_ball normalizedBallLaw_isProbabilityMeasure
theorem frozenExpectation_sub_bound : Freezing.frozenExpectationDifferenceBound :=
  Freezing.frozenExpectationDifferenceBound_holds admissible_potential_stable admissible_moment_bounds
    convex_observable_covariance_ball normalizedBallLaw_isProbabilityMeasure
theorem matchedCellParts_gradient_le : TorusComparison.matchedCellPartsGradientBound :=
  TorusComparison.matchedCellPartsGradientBound_holds interpolated_slopes_compare gap_parts_compare
    haar_densities_comparable interpolated_densities_compare cell_offset_dist
theorem torus_freezing_expectation_decouples : TorusFreezing.expectationDecouples :=
  TorusFreezing.expectationDecouples_of_parts frozen_law_local_decomposition matchedCellParts_gradient_le frozenExpectation_sub_bound freezing_expectation_comparison frozen_potential_expectation_factorizes CellCounting.expDecaySumBounded_holds card_cell_bonds_le cell_offset_dist
alias coupling_ge_one := SummableBounds.couplingAtLeastOne
theorem flat_limit_of_family : Interpolation.flatLimitOfFamilyStatement :=
  Interpolation.FlatLimitOfFamily.flatLimitOfFamily_of_aboveFrame flat_limit_above_frame
theorem block_expectation_decouples : TorusFreezing.blockExpansionExpectationDecouples :=
  TorusComparison.blockExpansionExpectationDecouples_holds interpolated_frames transport_bounds_six_derivs
    interpolated_densities_compare normalizedBallLaw_isProbabilityMeasure cell_offset_dist CellCounting.expDecaySumBounded_holds
    card_cell_bonds_le card_sites_cell_le_pow jointly_contDiff_of_displacement_balls
    bonds_near_cell_pair_by_offsets torus_freezing_expectation_decouples
theorem finite_sum_size_le : WeightedResponses.FiniteSumSizeBound :=
  WeightedResponses.finiteSumSizeBound_holds normalizedBallLaw_isProbabilityMeasure
theorem response_exponent_local : WeightedResponses.exponentLocalityStatement :=
  ResponseInTheExpansion.exponentLocality_holds finite_sum_size_le iteratedFDeriv_param_diff interpolated_frames cell_exponents_bounded centred_layer_bounds cubic_torus_cell_geometry
section
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames WeightedResponses Interpolation Cumulants ConvexObservables
open ResponseInTheExpansion TorusComparison
theorem slot_mean_at_order {ord : ℕ} (hlo : 2 ≤ ord) (hhi : ord ≤ 3) :
    WeightedResponses.slotMeanAtOrderStatement ord := by
  classical
  intro Cq hCq
  obtain ⟨Cm, Cz, Cr, hP⟩ := interpolated_frames; obtain ⟨Cp, A, hCp, hA, hLoc⟩ := response_exponent_local
  obtain ⟨T₀, hcumulant⟩ := SecondOrderSlotMean.exists_coldLaw_cumulantBounds cumulant_decay_bound card_cell_bonds_le
  have h64 : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 64 1
  let B₃ := fun U : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters =>
    |T₀ (4 * U.L ^ 4) U.κ U.chainParams.lam * (sizeConstantSum (Cq U) 2 *
      sizeConstantSum (Cp (sizeParameters U)) 2 * A U) + U.Cs * (1 + ∑ q ∈ Finset.range 7, Cq U q) * U.energyRatio|
  refine ⟨fun U => |TiltedMeans.GibbsCalculus.slotCount * (T₀ (4 * U.L ^ 4) U.κ U.chainParams.lam * (sizeConstantSum (Cq U) 4 *
      (sizeConstantSum (Cp (sizeParameters U)) 4 * (1 + A U)) ^ 3) + B₃ U)|, fun T => abs_nonneg _, ?_⟩
  refine EventuallyInParameters.mono_ordered
    (hP.and (h64.and (hLoc.and (EventuallyInParameters.and third_order_covariance_bound
      (EventuallyInParameters.and cell_exponents_bounded centred_layer_bounds))))) ?_
  rintro T hDr ⟨hPT, ⟨h64', hy1⟩, hLocT, hTWT, hXb, hRb⟩
  intro t x h f F V Y K hst hrow hh hsl; have hfl := hst.coupling_le
  have hρ := ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of (T := T) hDr.σ_pos
  have hx := zero_lt_one.trans_le (hy1.trans hfl); have hκ := hDr.κ_pos
  set Q := coldHalfLawAt T x f with hQ
  obtain ⟨hconv, -, -⟩ := singleColdLaw_bounds (hPT t x hfl) hst
  obtain ⟨hT₀, hfin, -, Ψ', hΨc, hd, cb⟩ := hcumulant hDr h64' hx hst.torus hconv
  obtain ⟨hprob, hmean, hint, hball, -⟩ :=
    normalizedBallLaw_isProbabilityMeasure _ T.ballRadius T.p Ψ' hρ hDr.cutoff hΨc
  have hR := hRb t x f F V false hfl hrow hst.torus hst.small_curvature
  have hres := ResponseInTheExpansion.SlotExpectation.slot_expectation_deriv_bound
    hlo hhi cutoff_mean_eq_gibbs_mean
    T hρ hDr.cutoff hDr.κ_pos
    (Cq := Cq (parametersBeforeSide T)) (Cp := Cp (sizeParameters T)) (fun q => hCq _ q) (fun q => (hCp _ q).le)
    (hA (parametersBeforeSide T)) (show 0 ≤ B₃ (parametersBeforeSide T) from abs_nonneg _) hT₀
    (Y := Y) (K := K) hst hrow hh.le hfin
    Ψ' hd cb hXb hRb hLocT (by
      intro hord c X hX; subst ord
      have hthird := ResponseInTheExpansion.ThirdOrderSlot.abs_covariance_bondDeriv_exponent_le
        lowOrder_cumulant_formulas T hκ
        (Cq := Cq (parametersBeforeSide T)) (Cz := Cp (sizeParameters T)) (fun q => hCq _ q)
        (fun q => (hCp _ q).le) hT₀ (hA (parametersBeforeSide T)) hh hst hrow hfin Ψ' hd hρ
        ⟨hprob, hmean, hint, hball⟩ cb hXb hR hLocT (hTWT _ fun q => hCq _ q) hsl c X hX
      refine hthird.trans ?_; have hE := (Real.exp_pos (-(T.κ / 2 ^ 5 * (bondSpan Y c : ℝ)))).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le) hE) (Or.inl ⟨iteratedFDeriv_param_diff, hsl⟩)
  refine ⟨hres.1, fun k c X h1 h3 hX => (hres.2 k c X h1 h3 hX).trans ?_⟩
  have hE := (Real.exp_pos (-(T.κ / 2 ^ 5 * (bondSpan Y c : ℝ)))).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hh.le) hE
theorem slot_expectation_deriv : WeightedResponses.slotExpectationDerivStatement :=
  fun Cq hCq => slot_mean_at_order (ord := 3) (by decide) le_rfl
    (fun T => Cq (sizeParameters T)) (fun _ => hCq _)
end
theorem remainder_expansion_above_frame : WeightedResponses.remainderExpansionAboveFramesStatement :=
  WeightedResponses.remainderExpansionAboveFrames_proof transport_bounds_six_derivs jointly_contDiff_of_displacement_balls
theorem comparison_of_gradient_bound : WeightedResponses.comparisonFromGradientBoundsStatement :=
  WeightedResponses.comparisonFromGradientBounds_holds interpolated_frames normalizedBallLaw_isProbabilityMeasure cell_offset_dist CellCounting.expDecaySumBounded_holds card_cell_bonds_le coupling_ge_one transport_conditions_eventually
theorem response_remainders_slot_form : ResponseInTheExpansion.remaindersAreSlotsStatement :=
  ResponseInTheExpansion.remaindersAreSlots remainder_expansion_above_frame
    interpolated_densities_compare
    interpolated_frames comparison_of_gradient_bound normalizedBallLaw_isProbabilityMeasure
    card_sites_cell_le_pow cubic_torus_cell_geometry
theorem expectation_bounded : ResponseInTheExpansion.expectationBoundedStatement :=
  WeightedResponses.expectationBounded normalizedBallLaw_isProbabilityMeasure interpolated_frames
theorem single_torus_block_mean : BlockMeans.singleTorusMeanStatement := BlockMeans.singleTorusMean_holds
    interpolated_frames family_transport_everyScale ColdStepAtMirrorFrames.adjointActionLinearIsometry_holds chart_gauge_shift_equivariant
    slot_expectation_deriv response_remainders_slot_form
    expectation_bounded
theorem two_torus_block_mean : BlockMeans.twoTorusMeanStatement :=
  BlockMeans.twoTorusMeanStatement_holds single_torus_block_mean block_expectation_decouples family_transport_everyScale ColdStepAtMirrorFrames.uniformAboveFrame
    deriv_diff_le_of_close_along_lines
theorem meanHessian_flat : SummableBounds.meanHessianAtUniformStatement :=
  SummableBounds.meanHessianAtUniform_holds single_torus_block_mean flat_limit_of_family family_transport_everyScale
theorem blockMean_condexp : BlockMeans.conditionalMeanStatement :=
  BlockMeans.conditionalMean single_torus_block_mean two_torus_block_mean meanHessian_flat
theorem charted_energy_at_minimizer_smooth : ReferenceDensity.chartedEnergyAtMinimizerRegular :=
  ChartedEnergyRegularity.chartedEnergyAtMinimizerRegular_holds Assembled.charted_field_contour_bound interpolated_frames interpolation_kernel_bound
theorem rescaled_exponent_eq : ScaledVariables.RescaledExponentAgrees :=
  ScaledVariables.rescaledExponentAgrees_of_regular_of_logTail charted_energy_at_minimizer_smooth haar_gap_log_tail
    interpolated_parts_smooth
alias bonds_per_cell_bounded := CellCounting.bondsPerCellBounded_holds
theorem rescaled_parts_smooth : StepDensities.rescaledPartsSmoothStatement :=
  RescaledParts.rescaledPartsSmooth_proof Assembled.charted_field_contour_bound interpolated_frames interpolation_kernel_bound haar_gap_tail_smooth bonds_per_cell_bounded
theorem densities_at_scale_zero : ScaledVariables.DensitiesAtScaleZero :=
  ScaledVariables.densitiesAtScaleZero_of_regular charted_energy_at_minimizer_smooth
theorem curvatureCoefficient_of_sum_of_four : TorusLumps.CurvatureCoefficientOfSum :=
  TorusLumps.SumOfFourCurvature.curvatureCoefficientOfSum_holds invariantFamily_curvatureForm potential_sums_finite
alias field_haar_invariant_under_symmetries := FieldHaar.haarInvariantUnderSymmetries_holds
alias isometry_preserves_averagedKernel := IsometryInvariance.isometriesPreserveAveragedKernel

alias bondKernel_measurable := KernelMeasurability.bondKernelBorel_holds
theorem interpolated_birth_bounds : Interpolation.interpolatedBirthBoundsStatement :=
  InterpolatedBirths.interpolatedBirthBoundsStatement_holds interpolated_frames interpolated_parts_smooth
    (TorusFreezing.remainderExpectationDecouples_holds interpolated_frames
       interpolated_slopes_compare gap_parts_compare haar_densities_comparable
       normalizedBallLaw_isProbabilityMeasure CellCounting.expDecaySumBounded_holds card_cell_bonds_le
       cell_offset_dist bonds_near_cell_pair_by_offsets torus_freezing_expectation_decouples)
    (Interpolation.remainderMeansInvariant_holds interpolated_frames chart_gauge_shift_equivariant
       ColdStepAtMirrorFrames.adjointActionLinearIsometry_holds)
    (Interpolation.PartsSizes.exponentPartsSizes_holds iteratedFDeriv_param_diff
       moment_bound_of_quadratic_bound ColdStepAtMirrorFrames.ExpDecaySum.expDecaySumBounded_holds
       CellCounting.expDecaySumBounded_holds card_cell_bonds_le)
    (Interpolation.partMeanDerivBound cumulant_decay_bound cutoff_mean_eq_gibbs_mean
       normalizedBallLaw_isProbabilityMeasure)
    cutoff_mean_eq_gibbs_mean interpolated_gibbs_mean_smooth
    card_cell_bonds_le deriv_diff_le_of_close_along_lines
theorem blockingDensity_bounds : ColdStepAtMirrorFrames.stepDensityBoundsStatement :=
  ColdStepAtMirrorFrames.stepDensityBounds_of_components
    ColdStepAtMirrorFrames.stepMeasuresRegular
    (ColdStepAtMirrorFrames.frameDensityBoundsEventually_holds mirror_frames_bound_by_minimizer
       (ColdStepAtMirrorFrames.frameDensityOnTorus_holds cell_energy_kernel_bound)
       shares_contours_agree_two_tori block_energy_gauge_shift_invariant deriv_diff_le_of_close_along_lines)
    interpolated_birth_bounds
    (BlockMeans.segmentMeanStatement_proof blockMean_condexp meanHessian_flat cell_exponents_bounded
       transport_bounds_six_derivs cutoff_mean_eq_gibbs_mean interpolated_gibbs_mean_smooth)
theorem birth_limit_at_fixed_size : ColdStepAtMirrorFrames.EventuallyOrdered ScaleZeroLimit.BirthLimitAtFixedSize :=
  ScaleZeroLimit.birthLimitAtFixedSize interpolated_frames densities_at_scale_zero
    rescaled_exponent_eq rescaled_parts_smooth interpolated_birth_bounds
theorem step_density_low_order : TorusLumps.stepDensityLowOrderStatement :=
  ScaleZeroLimit.stepDensityLowOrder_holds interpolated_birth_bounds birth_limit_at_fixed_size
alias top_family_torus := TopFamilyEvaluations.topFamilyOnTori_holds
theorem coldChart_setting_admissible : StepSettings.ColdChartSettingIsAdmissible :=
  ClusterExpansionOfAStep.coldChartSettingIsAdmissible_holds smallFieldChart_setting_isSmallField contour_mean_at_cold_field
theorem perturb_locally_reparametrized : BondMoves.PerturbLocallyReparametrized :=
  BondMoves.perturbLocallyReparametrized_of QuaternionExponential.iteratedDerivBounded_holds
alias frameAlongMove_bounds := MovedTopMarks.frameAlongMoveBounds_holds
alias cluster_sum_le := ClusterCounting.clusterSumBound_holds

alias dobrushin_activity_conditional_laws := Dobrushin.activityConditionalLawsStatement_proof
theorem gasConfig_isAdmissible : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting :=
  ClusterExpansionOfAStep.gasConfigIsAdmissibleSetting_holds family_admission
alias exists_coupling_floor := TorusLumps.couplingFloorExists_holds
alias chart_potential_convex := ClusterExpansionOfAStep.chartPotentialConvex_of_extension
theorem action_smooth_along_motion : LevelAction.ActionSmoothAlongMoves :=
  LevelAction.actionSmoothAlongMoves_of_minimalChain Assembled.exists_minimal_block_chain
theorem cost_hessian_lower_bound : ClusterExpansionOfAStep.CostHessianFloor :=
  ClusterExpansionOfAStep.costHessianFloor_of_parts shares_sum_eq_action whole_cell_cost_eq_minimal_action level_action_is_cut_action action_smooth_along_motion isRegular_compl_thickening frame_near_cutoff_minimizer
alias log_haar_density_contDiffOn_ball := HaarDensity.logHaarDensityContDiffOnBall_holds
alias contour_mean_depends_two_blocks := TorusLumps.contourMeanReadsTwoBlocks_holds
theorem log_jacobian_potential_term : ClusterExpansionOfAStep.LogJacobianIsPotentialPiece :=
  ClusterExpansionOfAStep.logJacobianIsPotentialPiece_holds contour_mean_depends_two_blocks ColdStepAtMirrorFrames.scaledGapBounds weyl_integration_formula_su2 haar_gap_smooth log_haar_density_contDiffOn_ball
theorem settings_uniformly_convex : ClusterExpansionOfAStep.SettingsUniformlyConvex :=
  ClusterExpansionOfAStep.settingsUniformlyConvex_of_pieces cost_hessian_lower_bound
    (StepSettings.totalDensityPieceBound_holds action_smooth_along_motion isRegular_compl_thickening)
    log_jacobian_potential_term
alias bond_kernel_local := TorusLumps.bondKernelLocality
end YangMills.Construction.TheStatementsProvedTogether
