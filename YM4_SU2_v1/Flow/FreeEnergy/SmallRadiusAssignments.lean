import YangMills.Flow.FreeEnergy.FiltersOnAssignments
import YangMills.Response.Observables.RunningCouplingSlope

namespace YangMills.Construction.RenormalizationStepParameters
open Filter FreeEnergies WeightedResponses

/-- The slope and offset are uniform in the floor of the flow for each eventual assignment. -/
theorem eventually_linear_descent (h : FlowDescendsAtSelectedParameters) : ∀ᶠ T in assignmentFilter, ∃ lam c₅ : ℝ, 0 <
    lam ∧ ∀ᶠ y : ℝ in atTop, ExpansionHolds (T.stepParameters y) → HasLinearDescent (T.stepParameters y) lam c₅ := by
  intro a ha
  obtain ⟨L₀, r, hr, h⟩ := h a ha; refine ⟨L₀, r, 0, hr, fun L ho hL T hTa hTL hT _ hOn ht _ => ?_⟩
  obtain ⟨lam, c₅, hlam, h⟩ := h L ho hL; refine ⟨lam, c₅, hlam, ?_⟩
  exact (eventually_atTop.2 (h T hTa hTL hT hOn ht)).mono fun y hy hE => hy hE.returns_at hE.wilson_expansion

end YangMills.Construction.RenormalizationStepParameters
