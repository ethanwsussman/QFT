import YangMills.Expansion.Coupling.DensityOfTheStepIsLocalProof
import YangMills.Flow.Coupling.PlainStepOnTheFormsProof
import YangMills.Expansion.Bounds.DerivativeAlongAMovingFieldProof
import YangMills.StepBounds.TowerAction
namespace YangMills.Construction.TheStatementsProvedTogether
open Assembled (blocks_cover_lower_level charted_field_contour_bound exists_admissible_parameters sum_cellShare_eq_action)
alias iterated_deriv_along_list_rules := IteratedDerivative.derivAlongRulesHold_proof
alias chartedField_lipschitz := ChartLipschitz.chartedFieldLipschitz_holds
theorem deriv_diff_le_of_close_along_lines : DerivativeInterpolation.DerivDiffLeOfCloseAlongLines :=
  DerivativeInterpolation.derivDiffLeOfCloseAlongLines_of_landauKolmogorov
theorem bonds_near_cell_pair_by_offsets : TorusComparison.bondsNearCellsPairStatement :=
  TorusComparison.bondsNearCellsPairStatement_of_blocksCover blocks_cover_lower_level
theorem shares_contours_agree_two_tori : ChartResponse.SharesAndContoursAgreeOnTwoTori :=
  ColdStepAtMirrorFrames.TwoTori.sharesAndContoursAgree cold_estimates_at_every_depth
alias cell_offset_dist := Estimates.cellOffsetStatement_holds
theorem chart_energy_deriv_bounds : ColdStepAtMirrorFrames.ChartEnergyDerivBounds :=
  ColdStepAtMirrorFrames.chartEnergyDerivBounds_of_kernelBound chartEnergy_kernel_bound
theorem hessianEntry_lipschitz : ChartResponse.HessianEntryLipschitz :=
  ChartResponse.hessianEntryLipschitz_of_kernelBound chartEnergy_kernel_bound
theorem cell_energy_kernel_bound : ColdStepAtMirrorFrames.CellEnergyKernelBound :=
  ColdStepAtMirrorFrames.cellEnergyKernelBound_of_estimates cold_estimates_at_every_depth
    translated_chart_composite_bound block_fit_analytic_along_translates
alias potential_sums_finite := TorusLumps.PotentialSums.potentialSumsFinite
theorem step_hessian_posDef : RunningCouplingSlope.stepHessianPosDefStatement := by
  intro T hT t n _ hn
  have hL : Conventions.IsAdmissibleBlockingFactor T.side := ⟨hT.L_odd, le_trans (by norm_num) hT.L_ge⟩
  obtain ⟨-, -, -, hr, hr1, -⟩ := hT.chain
  letI : RunningCouplingSlope.HasColdData T.coupling T.side := ⟨T,hT,rfl,rfl⟩
  exact (minimizer_near_trivial_field T.coupling (zero_lt_one.trans_le hT.a_ge) T.side hL
    t n T.ρA hn hr hr1).2.mono fun _ h => h.2.2.1
theorem total_eq_sum_density_of_hessian_posDef : RunningCouplingSlope.StepTotalEqDensitySum :=
  RunningCouplingSlope.stepTotalEqDensitySum_of_stepHessianPosDef step_hessian_posDef
theorem step_gauge_total_indep_cutoff : SlopeCoefficient.StepGaugeTotalIndependentOfCutoff :=
  RunningCouplingSlope.stepGaugeTotal_independent_of_cutoff minimizer_near_trivial_field
theorem normalized_mean_deriv_at_one : RunningCouplingSlope.NormalizedMeanAtOne :=
  RunningCouplingSlope.NormalizedMeanAtOneProof.normalizedMeanAtOne torus_block_paths
end YangMills.Construction.TheStatementsProvedTogether
