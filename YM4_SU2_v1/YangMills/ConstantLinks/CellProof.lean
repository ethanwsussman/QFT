import YangMills.ConstantLinks.ModeTopBound
import YangMills.ConstantLinks.WaveCellLog
import YangMills.ConstantLinks.TrialSectors

/-! The fixed-depth comparison and uniform estimate give the common slope. -/
namespace YangMills.Construction.RunningCouplingSlope.Helix.CellMove
open Matrix Filter Topology HelixRank Metric
open scoped Matrix.Norms.L2Operator
open Tower Quiet Quiet.Orbit RankTransport TheStatementsProvedTogether
variable {L k : ℕ} [NeZero L] {a : ℝ}

private theorem saddle_bound (a : ℝ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w : Input L k in 𝓝 0, ∀ n : ℕ, ∀ hn : 0 < n, ∀ [∀ j, Fintype (Vertex L n k j)]
    [∀ j, Fintype (PositiveEdge L n k j)] [∀ j, DecidableEq (PositiveEdge L n k j)]
    (P : PauliCoordinates L n k), Jet (fun y => cellSaddle hL hn P a (w+y)) 5 C := by
  have hf := uniform_point_facts hL hk
  obtain ⟨B,hB,hAction⟩ := action_bound_of_facts a hL hk hf
  obtain ⟨D,hD,hTop⟩ := top_bound_of_facts hL hk hf
  obtain ⟨G,hG,hResidual⟩ := residual_bound hL hk
  obtain ⟨K,hK,hAxis⟩ := axis_of_points hL hk hf
  refine ⟨joinPrice 5 (joinPrice 5 (B+D+G) K) (joinPrice 5 K 0),
    by unfold joinPrice; positivity,?_⟩
  filter_upwards [hAction,hTop,hResidual,hAxis,eventually_eventually_nhds.mpr hf]
    with w hAction hTop hResidual hAxis hw n hn _ _ _ P
  apply ((((hAction n hn P).add (hTop n hn P).neg).add (hResidual n hn P)).bordered (hAxis n hn P)).congr
  filter_upwards [(tendsto_translate_zero w).eventually hw] with z h
  simp only [cellSaddle,localPolar,saddle_rows,polar_parts _ _ _ _ (full_operator hL hk hn (h n hn) a _),
    Pi.add_apply,Pi.neg_apply]

private theorem cost_bound (ha : 0 < a) [FlatMode.WideBlock a L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hk : 1 ≤ k) : CostBound a hL k := by
  classical
  obtain ⟨G,hG,hg⟩ := ghostMatrix_jet hL hk; obtain ⟨B,hB,he⟩ := saddle_bound a hL hk
  obtain ⟨H,hH,hGhost⟩ := ghost_inverse_uniform hL hk
  obtain ⟨D,hD,hInv⟩ := full_inverse ha hL hk; obtain ⟨M,hM,hr⟩ := radius_bound hL hk
  let C := 1 + G+B+H+D
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨r,h₁,h₂⟩ := Metric.mem_nhds_iff.mp (hg.and he)
  let K := |-(1/2:ℝ)| * (saddleCount L k * traceBound (2*C) 4) + |(3/2:ℝ)| * M + ghostCount L k * traceBound (2*C) 4
  refine ⟨K,by unfold K saddleCount ghostCount traceBound; rw [invPrice]; positivity,?_⟩
  filter_upwards [hr,ball_mem_nhds (0 : Input L k) (stableRadius_pos h₁ hc)]
    with w hw hx n hn
  let _ : ∀ j, Fintype (Vertex L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (Tower.Edge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, Fintype (PositiveEdge L n k j) := fun _ => Fintype.ofFinite _
  let _ : ∀ j, DecidableEq (PositiveEdge L n k j) := fun _ => Classical.typeDecidableEq _
  let _ : DecidableEq (GhostCoordIndex L n k) := Classical.typeDecidableEq _
  let _ : DecidableEq (SaddlePointIndex L n k) := inferInstance
  obtain ⟨P⟩ := PauliCoordinates.nonempty_pauliCoordinates (k:=k) hL hn
  have hu : UniformJet (ghostMatrix hL hn P) r C := fun v hv =>
    ((h₂ hv).1 hn P).mono (show G ≤ C by unfold C;linarith)
  have hv : UniformJet (cellSaddle hL hn P a) r C := fun v hv =>
    ((h₂ hv).2 n hn P).mono (show B ≤ C by unfold C;linarith)
  have hp : 0 < ((2*L^n:ℕ):ℝ)^4 := by have hl := hL.pos; positivity
  have h₃ := hGhost n hn P; have h₄ := hInv n hn P
  rw [← ghostMatrix_zero hL hn P] at h₃
  rw [← cellSaddle_zero hL hn P a] at h₄
  have h₅ := hu.log_cost hc h₃.1 (h₃.2.trans (by unfold C;linarith)) hp
    (cells_card hL (ghostIndex hL hn k)) hx
  have h₆ := hv.log_cost hc h₄.1 (h₄.2.trans (by unfold C;linarith)) hp
    (cells_card hL (saddleCells hL hn k)) hx
  have hb := ((h₆.mul (-(1/2:ℝ))).add ((hw n hn).cost.mul (3/2))).add h₅
  simp_rw [cell_energy a hL hn P]; exact hb
end YangMills.Construction.RunningCouplingSlope.Helix.CellMove

namespace YangMills.Construction.TheStatementsProvedTogether
open Filter RenormalizationStepParameters SlopeCoefficient RunningCouplingSlope Helix CellMove

/-- Compare the two physical sectors and identify each step coefficient by
the local density and cutoff theorems. -/
theorem independent_slope :
    ∀ a : ℝ, 1 ≤ a → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsAdmissibleParametersAt a L → CommonOneLoopSlopeAt a L := by
  intro a ha
  obtain ⟨L₁,H⟩ := stepDensity_isLocal_with_total_at_large_sides step_density_low_order
    Assembled.exists_admissible_parameters ColdStepAtMirrorFrames.existsCutoff_holds
    total_eq_sum_density_of_hessian_posDef a ha
  obtain ⟨L₂,h₂⟩ := exists_nat_gt (FlatMode.edgePrice a * a⁻¹ * 6); refine ⟨max L₁ L₂, fun L hL hT => ?_⟩
  obtain ⟨hL₁,hL₂⟩ := max_le_iff.mp hL; let : FlatMode.WideBlock a L := ⟨h₂.le.trans (Nat.cast_le.mpr hL₂)⟩
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hL : Conventions.IsAdmissibleBlockingFactor L := by
    obtain ⟨T,hA,-,rfl⟩ := hT; exact ⟨hA.L_odd, le_trans (by norm_num) hA.L_ge⟩
  let : HasColdData a L := ⟨hT⟩; let : NeZero L := ⟨hL.pos.ne'⟩
  have hm := measured_of_cost ha0 hL (fun _ hk => cost_bound ha0 hL hk)
  have htransfer := transfer_of_measured ha0 hL hm (Winding.velocities ha0 hL)
  obtain ⟨C,hC,hd⟩ := of_probes hL.two_le htransfer (row_bound ha0 hL)
  refine ⟨C,hC,?_⟩; rintro T hA rfl rfl
  apply hd; intro t
  obtain ⟨-, -, -, hr, hr1, -⟩ := hA.chain; obtain ⟨hl, he⟩ := H T hA rfl hL₁ t
  have hc := step_gauge_total_indep_cutoff _ ha0 _ hL t T.ρA 1 hr hr1 one_pos le_rfl
  apply CoefficientFromDensity.hasSlopeCoefficient_of_density hl
  filter_upwards [he, hc] with n hn hc
  filter_upwards [hn, hc] with V h eq using h.trans eq
end YangMills.Construction.TheStatementsProvedTogether
