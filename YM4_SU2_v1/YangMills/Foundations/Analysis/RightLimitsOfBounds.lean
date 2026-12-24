import Mathlib


namespace YangMills.Construction.RightLimits

/-- A lower bound on an open real half-line persists at its endpoint by right continuity. -/
theorem le_at_endpoint {α : Type*} [TopologicalSpace α] [Preorder α] [OrderClosedTopology α]
    {p : ℝ} {b : α} {f : ℝ → α} (h : ∀ t, p < t → b ≤ f t) (hf : ContinuousWithinAt f (Set.Ioi p) p) : b ≤ f p :=
  ContinuousWithinAt.closure_le (f := fun _ => b) (by simp [closure_Ioi]) continuousWithinAt_const hf h

open Filter


end YangMills.Construction.RightLimits
