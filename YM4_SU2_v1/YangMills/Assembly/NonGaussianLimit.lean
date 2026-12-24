import YangMills.Moments.Correlations.PointsOfTheLawAtTheHullsProof
import YangMills.Assembly.GreenFunctions
import YangMills.Moments.Model.TheLawAtEightPointsInAVolumeFirstLimitProof
import YangMills.Assembly.HotPlaquettes
namespace YangMills.Construction.TheStatementsProvedTogether

theorem exists_moment_points : MomentLaw.momentPointsExistStatement :=
  MomentLaw.momentPointsExist hull_levels_returning_response wilson_weight_single_label mark_law_measurable coarse_labels_standard
open TestFunctions TopAux.NonemptyTestClasses in
open scoped ContDiff in
theorem short_distance_law_not_gaussian : TotalDensities.ShortDistanceLimitNonGaussian := by
  let j : Fin 2 → Fin 4 := ![0, 2]; have hd : 0 < (6 / 5 : ℝ) := by norm_num
  obtain ⟨hX, _⟩ := bumpQuadruple_comp_mem hd j (by decide)
  let X : TestSpaces.SepTupleOfCard 2 := ⟨fun i => bumpQuadruple (6 / 5) (j i), hX⟩
  refine ⟨⟨X, fun i => scaledBump_contDiff _ _, ?_⟩, TotalDensities.exists_smooth_positive_four_cycle⟩
  simpa only [TotalDensities.shortDistanceLimit, X, j, one_mul] using cyclicReferencePair_pos (a := 1) one_pos

private theorem finite_good_envelopes : MomentLaw.finiteGoodEnvelopesStatement := MomentLaw.finiteGoodEnvelopes_holds
    (ResponseInTheExpansion.finitePlaquette
      simultaneous_hot_plaquettes_rare
      chessboard_estimate_bare_grid chain_translate_copies_bound chain_drawn_by_rule exists_noise_rule)
    hull_rare_at_site
    point_states_live weights_sites_below_scale farLevel_support_sites scale_window score_mean_bound
    chain_measurable

private theorem finite_bottom_moments : MomentLaw.finiteBottomMomentComparisonStatement :=
  MomentLaw.finiteBottomMomentComparison_holds finite_good_envelopes
    moments_near_product_at_separated_scale response_near_quadratic
    form_means_at_weight form_means_formula form_product_mean_step scale_window good_config_cutoff
    point_states_live chain_measurable sample_below_law
    conditional_mean_eq_case_mean

private theorem finite_moment_comparison : MomentLaw.finiteMomentComparisonStatement :=
  MomentLaw.finiteMomentComparison_of_finiteMoments finite_bottom_moments moment_chain_built_downward
    cumulant_approx_free
    (MomentLaw.freeCumulantValue_of_components (MomentLaw.curvatureKernelBoundsStatement_holds
          TheStatementsProvedTogether.torus_curvature_proj_eq_curl_green
          TheStatementsProvedTogether.torus_second_diff_near_continuum) scale_window)
    two_point_function_total_covariance

theorem short_distance_law_few_points : TotalDensitySystem.ShortDistanceLawAtFewPoints.Statement :=
  TotalDensitySystem.ShortDistanceLawAtFewPoints.holds response_parameters_admissible exists_coupling_flow_bound
    weighted_response_returns exists_moment_points finite_moment_comparison
    ⟨cutoff_cover_periodic_lift, functions_of_link_subsets, LatticeSymmetries.wilsonWeight_gauge_invariant,
      WilsonLaw.liftedWilsonMeasure_isProbability, torus_ursell_eq_weighted_curvature,
      gibbsLimit_inherits_bounds, limit_representative_identifications⟩

theorem volume_limits_and_constants : TotalDensities.VolumeLimitsAndConstants :=
  TotalDensities.volumeLimitsAndConstants_of_bounds window_limit_inputs bounds_on_runs
    short_distance_law_few_points short_distance_law_not_gaussian

theorem cubic_torus_embeds_in_lattice (L m K n : ℕ) [NeZero n] (hn : n = 2 * L ^ (m + K)) (hgt : 2 < n) :
    QuaternionModel.CubicTorusEmbedsInLattice L m K n :=
  QuaternionModel.cubicTorusEmbedsInLattice wilson_measure_torus L m K n hn hgt
end YangMills.Construction.TheStatementsProvedTogether
