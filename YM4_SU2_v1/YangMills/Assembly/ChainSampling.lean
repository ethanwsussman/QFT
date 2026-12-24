import YangMills.Moments.FreeEnergy.EachTowerHasARuleOfTheNoisesProof
import YangMills.Moments.FreeEnergy.BadBlocksArePaidProof
import YangMills.Moments.FreeEnergy.ChessboardOnABareGridProof
import YangMills.Moments.FreeEnergy.ClassesOfAHullAreShortProof
import YangMills.Moments.FreeEnergy.LocalHullLiesInTheHullProof
import YangMills.Moments.FreeEnergy.MomentsOfTheSizesOfAHullProof
import YangMills.Moments.FreeEnergy.PlacesFarApartAreRareProof
import YangMills.Moments.FreeEnergy.ReachOfTheLocalHullProof
import YangMills.Assembly.ObservableDensities
import YangMills.Moments.Observables.WideMomentsOfTheMeanScoresProof
import YangMills.Moments.Observables.LevelsBelowATupleProof
import YangMills.Moments.Correlations.ObservablesOfTheExpansionCoincideProof
namespace YangMills.Construction.TheStatementsProvedTogether
theorem chain_measurable : ResponseInTheExpansion.chainMeasurabilityStatement :=
  ⟨fun R n _ a => SharedProofs.measurableSet_hotCoreSites_eq R n a, StepCosts.measurableQuaternion_minimalLog,
    fun _ hf hfl T hcut hmark β s n _ =>
      ⟨WeightedResponses.markedSampleLaw_isProbability step_transition_density_bounds score_product_step_mean
        hf hfl T hcut hmark β s n,
       WeightedResponses.measurePreserving_fst_markedSample step_transition_density_bounds score_product_step_mean
        hf hfl T hcut hmark β s n⟩⟩

theorem chessboard_estimate_bare_grid : YangMills.Construction.ChessboardGrids.chessboardEstimateStatement :=
  ChessboardGrids.chessboardEstimate_from_periodicGrid chessboard_grid_basic chessboard_estimate_reflection_grid
theorem chain_drawn_by_rule : YangMills.Construction.ChainNoise.ruleDrawsChainStatement :=
  ChainNoise.ruleDrawsChainStatement_holds
    TheStatementsProvedTogether.step_transition_density_bounds
    TheStatementsProvedTogether.chain_measurable
theorem exists_noise_rule : YangMills.Construction.ChainNoise.existsNoiseRuleStatement :=
  ChainNoise.existsNoiseRule bondKernel_measurable HullTrees.translationCarriesBases
theorem chain_noise_representation : YangMills.Construction.ChainNoise.noiseRepresentationStatement :=
  ChainNoise.noiseRepresentation
    TheStatementsProvedTogether.exists_noise_rule
    TheStatementsProvedTogether.chain_drawn_by_rule
theorem chain_translate_copies_bound : YangMills.Construction.ChainNoise.translatedCopiesBoundStatement :=
  ChainNoise.translatedCopiesBound_of_evenTranslatesBound
    (ChessboardGrids.evenTranslatesBound_holds TheStatementsProvedTogether.field_haar_invariant_under_symmetries)
alias functional_le_lump_price := TorusLumps.functionalBoundByLumpPrice_holds
theorem farApart_places_rare : YangMills.Construction.HullTrees.separatedUnitsRareStatement :=
  HullsInEveryVolume.separatedUnitsRare box_law_state_density hull_free_energy_lower_bound
    (HullsInEveryVolume.badBlocksPaidByEnergy_holds frame_near_cutoff_minimizer stepLevels_hole_saving_bound)
    flow_functional_integral functional_le_lump_price
    TorusLumps.logPartitionGap_logGrowth step_transition_density_bounds chain_measurable
theorem hull_class_radius_tail : YangMills.Construction.HullTrees.hullClassRadiusTailStatement :=
  HullTrees.hullClassRadiusTail (HullTrees.unitOrSeparatedChildren_of_eventuallyFloorConditions)
    (HullsInEveryVolume.separatedUnitsBound chessboard_estimate_bare_grid
       HullTrees.unitIndicatorLocal_holds
       farApart_places_rare chain_translate_copies_bound
       (HullsInEveryVolume.unitTranslationStatement_holds frame_gauge_translation_covariant)
       chain_noise_representation chain_measurable)
    chain_measurable
theorem hull_total_size_exp_moment : YangMills.Construction.HullTrees.totalSizeExpMomentStatement :=
  HullTrees.totalSizeExpMoment
    TheStatementsProvedTogether.box_law_state_density
    TheStatementsProvedTogether.hull_free_energy_lower_bound
    TheStatementsProvedTogether.flow_functional_integral
    TheStatementsProvedTogether.scored_component_price_bound
    TheStatementsProvedTogether.class_exponent_le_step_cost
theorem local_hull_moment_le : YangMills.Construction.HullTrees.localHullMomentBound :=
  HullsInEveryVolume.localHullMomentBound_proof
    TheStatementsProvedTogether.chessboard_estimate_bare_grid
    TheStatementsProvedTogether.chain_translate_copies_bound
    HullTrees.localHullSubset
    (HullsInEveryVolume.localHullLocality TheStatementsProvedTogether.frame_gauge_translation_covariant)
    TheStatementsProvedTogether.hull_total_size_exp_moment
    TheStatementsProvedTogether.chain_noise_representation
    TheStatementsProvedTogether.chain_measurable
theorem level_shares_uniform : ResponseInTheExpansion.levelSharesUniformStatement :=
  ResponseInTheExpansion.levelSharesUniform
    (ShareFamilies.wilsonSharesFormCurvatureFamily_holds WeightedResponses.plaquetteEnergySmoothBound_holds)
    level_shares_curvature_family flat_top_vanishes
theorem hessian_at_flat_colour_diagonal : FlatHessian.HessianAtFlatIsColourDiagonal :=
  FlatHessian.hessianAtFlatIsColourDiagonal chartEnergy_kernel_bound chart_gauge_shift_equivariant Assembled.blocks_cover_lower_level
theorem hull_rare_at_site : ResponseInTheExpansion.HoldsOnParameterFamilies HullTrees.largeTorusHullRarityAt :=
  HullTrees.largeTorusHullRarity hull_class_radius_tail weighted_response_returns

theorem score_mean_bound : SmallTorusCopies.scoreMeanBoundStatement := ResponseInTheExpansion.scoreMeanBound_holds
    (HullTrees.uniformSiteSizeMomentStatement_holds hull_class_radius_tail HullTrees.localHullSubset
       local_hull_moment_le chain_states_measurable chain_measurable)
    weighted_response_returns two_point_function_total_covariance
theorem reflectedMean_bound_twoCellTorus : SmallTorusCopies.reflectedMeanBoundOnTwoCellTorus :=
  SmallTorusCopies.reflectedMeanBoundOnTwoCellTorus_holds response_along_flow coarse_labels_standard
    (SmallTorusCopies.reflectedMeanAtRadiusLevel_holds field_haar_invariant_under_symmetries
       separated_supports_products_multiscale box_law_state_density
       two_point_function_total_covariance markedMoments_below_level mark_law_measurable
       coarse_labels_standard)
    score_mean_bound SmallTorusCopies.reflectedMeanWithoutLevel_holds SmallTorusCopies.couplingAtRadiusLevel
theorem sixteen_copy_bound : SmallTorusCopies.sixteenCopyBoundForAdmissibleFlows :=
  SmallTorusCopies.sixteenCopyBoundForAdmissibleFlows_of_twoCellTorus reflectedMean_bound_twoCellTorus
    (SmallTorusCopies.tiledMeanEqReflectedMean isometries_transport_links_supports_plaquettes
       reflection_group_coordinatewise ChessboardTori.ProjOnEdgesAndFaces.holds)
theorem small_torus_copy_inequality : SmallTorusCopies.copyInequalityForAdmissibleFlows :=
  SmallTorusCopies.copyInequalityForAdmissibleFlows_of_bounds sixteen_copy_bound inequality_of_sixteen_reflected_copies reflected_copies_ratio_bounded

theorem rgStep_hessian_posDef : ResponseInTheExpansion.stepHessianPosDefStatement :=
  ResponseInTheExpansion.stepHessian_posDef chartEnergy_kernel_bound
alias wilson_measure_torus := ClusterExpansionOfAStep.wilsonMeasureOnTorusFields
theorem torus_ursell_eq_weighted_curvature : FourPointCondition.torusUrsellEqWeightedCurvatureStatement :=
  FourPointCondition.torusUrsellEqWeightedCurvature wilson_measure_torus
end YangMills.Construction.TheStatementsProvedTogether
