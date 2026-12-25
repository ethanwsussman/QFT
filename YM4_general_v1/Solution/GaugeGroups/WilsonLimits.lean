import Solution.Ultraviolet.ScaleLimits.UVCompactConclusion

namespace YangMills.GaugeGroups

theorem continuum_limit (G : SimpleModel) : Wilson.ContinuumLimitFor G.traceModel := by
  rw [G.traceModel_eq_model]
  induction G using SimpleModel.byCarrier with
  | h hs => exact SimpleModel.RG.continuum_limit_for_simple hs

open IndependenceOfTheSide

theorem strong_uv (G : SimpleModel) :
    ∃ κ : ℝ, ∀ (n : ℕ) (φ : Fin n → UnitTorus → ℝ), 2 ≤ n → IsUnitTuple φ →
      ∃! S : ℝ → ℂ, Wilson.StrongUV G.traceModel κ φ S := by
  induction G using SimpleModel.byCarrier with
  | h hs => exact strong_uv_for_simple hs

end YangMills.GaugeGroups
