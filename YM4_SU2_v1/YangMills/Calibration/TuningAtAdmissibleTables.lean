import YangMills.Calibration.SlopeOfTheRun
import YangMills.Assembly.ChainSampling

open Filter YangMills.Construction.RenormalizationStepParameters
namespace YangMills.ContinuumLimit
open YangMills.Construction YangMills.Construction.WeightedResponses
open YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.TheStatementsProvedTogether

theorem run_table_at_admissible_tables :
    TotalDensities.HoldsAtAdmissibleParameters fun T y => ∃ (c₅ : ℝ), RunTable T y c₅ := by
  apply response_parameters_admissible; change ∀ᶠ T in assignmentFilter, _
  filter_upwards [eventually_linear_descent coupling_flow_descends_at_selected_parameters,
    assignmentFilter_admissible] with T hDesc hT
  obtain ⟨lam, c₅, hlam, hDesc⟩ := hDesc; apply eventually_atTop.1
  filter_upwards [hDesc, eventually_ge_atTop T.floorMin] with y hDesc hy
  intro hR hW
  refine ⟨c₅, hT, hy, hR, hW, ?_⟩
  intro β k hβ i hi
  have hd := hDesc ⟨hR, hW⟩ β hβ.1 k hβ.2 i hi
  change lam * ((k : ℝ) - i) - c₅ ≤
    flowCouplings (T.stepParameters y) β i - flowCouplings (T.stepParameters y) β k at hd
  linarith [mul_nonneg hlam.le (sub_nonneg.mpr (Nat.cast_le (α := ℝ) |>.mpr hi))]

noncomputable def runFloor (T : RenormalizationStepParameters.ParameterAssignment) (y c₅ : ℝ) : ℝ :=
  y + 2 * T.B + |c₅| + 1

variable {T : RenormalizationStepParameters.ParameterAssignment} {y c₅ : ℝ}

theorem tuned_at_runFloor (h : RunTable T y c₅) (K : ℕ) (P : ℝ) (hP : runFloor T y c₅ ≤ P) : ∃ β : ℝ, flowCouplings
    (T.stepParameters y) β K = P ∧ ∀ b ≥ β, b ∈ runDomain T y K ∧ P ≤ flowCouplings (T.stepParameters y) b K := by
  let F := y + 2 * T.B
  have hF : F < P - c₅ := by
    change F + |c₅| + 1 ≤ P at hP; linarith [le_abs_self c₅]
  have hdesc (b : ℝ) (hb : b ∈ cutoffDomain F (runFlow T y) K) (j : ℕ) (hj : j ≤ K) :
      runFlow T y K b ≤ runFlow T y j b + c₅ := sub_le_iff_le_add.mp (h.lower (above_of_mem_domain h hb) hj)
  have htail := large_bare_cutoff_tail (f := y) (F := F) (B := 2*T.B) (P := P) (x := runFlow T y)
    K runFlow_zero fun j b hb =>
      (SmallTorusCopies.couplingFlow_expansion_and_step_bound h.returns (h.bare b (hb 0 (Nat.zero_le _))) j hb).2
  exact exists_trial_with_cold_tail (x := runFlow T y) runFlow_zero hF (fun j _ => continuousOn_runFlow
      weighted_response_chain_isProbabilityMeasure least_action_plane_field h j) hdesc htail

end YangMills.ContinuumLimit
