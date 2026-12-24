import YangMills.Flow.Coupling.ExcessFormIsTheHessianOfTheChartProof
import YangMills.Flow.Coupling.LeastChainsAndExcessAction
import YangMills.Flow.Coupling.ChainTangentCoordinates
import YangMills.Flow.Coupling.PlainMeanReadsAnyFrameProof
import YangMills.Flow.Coupling.SecondDerivativeOfTheSoftActionProof
import YangMills.Flow.Coupling.RelationsOfTheChainAtARealPointProof
import YangMills.Flow.Coupling.CovarianceOfThePlainAverageProof
import YangMills.StepBounds.ChartDerivatives
namespace YangMills.Construction.TheStatementsProvedTogether
theorem plain_average_gauge_covariant : RunningCouplingSlope.ContourMeanGaugeCovariant :=
  RunningCouplingSlope.contourMeanGaugeCovariant_holds torus_block_paths
theorem covariant_difference_step_relations : Tower.CovDiffStepRelations :=
  RunningCouplingSlope.ChainRelationsProof.contourDriftAtCompactPoint torus_block_paths tower_block_structure
theorem vertex_functions_euclidean : FormOnAFibre.VertexFunctionsAreEuclidean.Statement :=
  fun L n k j hL _ _ => by
    let : NeZero L := ⟨hL.pos.ne'⟩; let _ := Fintype.ofFinite (Tower.Vertex L n k j)
    obtain ⟨Γ, _, hp⟩ := RunningCouplingSlope.PauliCoordinates.vertexCoordinates L n k j
    refine RunningCouplingSlope.PauliCoordinates.euclidean Γ
      (fun f g => (Tower.traceFinsumPairing f.val g.val).re) fun f g => ?_
    rw [hp, Complex.ofReal_re] <;> rfl
theorem contourMean_eq_frame : RunningCouplingSlope.ContourMeanMatchesFrame :=
  RunningCouplingSlope.contourMeanMatchesFrame_holds torus_lattice_coordinate_description
theorem chain_maps_at_compact_point : RunningCouplingSlope.ChainMapsAtCompactPoints :=
  RunningCouplingSlope.ChainRelationsProof.chainMapsAtCompactPoints plain_average_gauge_covariant
    covariant_difference_step_relations (Tower.adjointCubeAverageMulTranspose_proof tower_block_structure)
theorem fibre_hessian_eq_sum_scales : RunningCouplingSlope.FibreHessianSumOverSteps :=
  RunningCouplingSlope.fibreHessianSumOverSteps (RunningCouplingSlope.excessHessianEqChartHessian_holds
       minimizer_near_trivial_field Assembled.blockAverage_gauge_covariant)
    (RunningCouplingSlope.chainAction_eq_sum_excessEnergy contourMean_eq_frame)
    minimizer_near_trivial_field chain_maps_at_compact_point
end YangMills.Construction.TheStatementsProvedTogether
