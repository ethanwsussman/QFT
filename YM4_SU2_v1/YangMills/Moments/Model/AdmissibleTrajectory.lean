import YangMills.Moments.Model.GlueAtDrawnParameters
import YangMills.Flow.Coupling.TheCouplingAtADistance

namespace YangMills.Construction.TotalDensities
open TrajectoryData

theorem trajectoryData_at_admissibleSchedules (hD : CouplingFlow.FlowEstimateExists) :
    HoldsAtAdmissibleParameters fun T y => ∃ D : TrajectoryParameters T y, D.Admissible := by
  obtain ⟨Q, hQ, floorL, ceilRt, ceilσ, floorN, floorCs, C₀, h1, h2, hT'⟩ := hD
  refine ⟨⟨Q, floorL, fun _ => C₀, ceilRt, ceilσ, floorN, floorCs, fun _ => 0⟩, ⟨hQ, h1, h2⟩, fun T hDr hM =>
    ?_⟩
  obtain ⟨y₀, hFloor⟩ := hT' T hDr hM.side_ge hM.rt_le hM.threshold_le hM.n₀_ge hM.Cs_ge hM.derivBound_ge hM.holds
  refine ⟨y₀, fun y hy => ?_⟩
  obtain ⟨c, X, hb⟩ := hFloor y hy; exact ⟨⟨c, X⟩, ⟨hb⟩⟩

end YangMills.Construction.TotalDensities

namespace YangMills.Construction.TopAux
open Set
theorem TopWithFlowBound.intervalAboveFloor (y₂ : ℝ) :
    ∃ γ : ℝ, γ ∈ Ioo (0 : ℝ) 1 ∧ ∀ g ∈ Ioc 0 γ, y₂ ≤ g ^ (-2 : ℤ) := by
  have hx : (1 : ℝ) < max 2 y₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hp := zero_lt_one.trans hx
  refine ⟨(max 2 y₂)⁻¹, ⟨inv_pos.2 hp, inv_lt_one_of_one_lt₀ hx⟩, fun g hg => ?_⟩
  have h : max 2 y₂ ≤ g⁻¹ := (le_inv_comm₀ hp hg.1).2 hg.2
  calc
    y₂ ≤ g⁻¹ := (le_max_right _ _).trans h
    _ ≤ (g⁻¹) ^ 2 := le_self_pow₀ (hx.le.trans h) (by decide)
    _ = g ^ (-2 : ℤ) := by simp only [inv_pow, zpow_neg, zpow_ofNat]
end YangMills.Construction.TopAux
