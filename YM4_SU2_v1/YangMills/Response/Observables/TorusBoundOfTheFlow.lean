import YangMills.Polymers.Contours.FlowOfTheExpansion
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.TorusLumps
/-- Control of a finite RG run. Only the endpoint has an upper bound. -/
def IsBoundedFlow (p : StepParameters) (Ξ β : ℝ) (K : ℕ) : Prop :=
  (∀ i ≤ K, p.y₁ ≤ (couplingFlow p β i).1) ∧ (couplingFlow p β K).1 ≤ Ξ
noncomputable def terminalCap (B g : ℝ) : ℝ := g ^ (-2 : ℤ) + B
noncomputable def couplingWindowTop (p : StepParameters) (g : ℝ) : ℝ := terminalCap (2 * p.B) g
end YangMills.Construction.WeightedResponses
