import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
import YangMills.Polymers.FreeEnergyDefs
import YangMills.Response.Observables.TheChainIsALawProof
namespace YangMills.Construction.FreeEnergies
open TorusLumps ClusterExpansionOfAStep
def partitionPowerBoundAt (p : StepParameters) (C : ℝ) : Prop := ∀ (β : ℝ) (t : ℕ), CouplingsAboveFloor p β t →
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'], IsBlockTorusSide p n → IsBlockTorusSide p n' → n ≤ n' →
      clusterRange (flowCoupling p β t) + 1 ≤ n → torusPartition p β t n ^ ((n' : ℝ) ^ 4 / (n : ℝ) ^ 4) ≤
          Real.exp (C * (1 + Real.log (flowCoupling p β t)) * (n' : ℝ) ^ 4) * torusPartition p β t n'
def partitionPowerBound : Prop :=
  HoldsForAdmissibleParameters fun T y => ∃ C : ℝ, 0 ≤ C ∧ partitionPowerBoundAt (T.stepParameters y) C

open MeasureTheory in
def flowFunctionalIntegral : Prop := ∀ p : TorusLumps.StepParameters, p.Admissible → ∀ (β : ℝ) (t n : ℕ) [NeZero n],
    Integrable (ClusterExpansionOfAStep.flowFunctional p β t n) (TorusFields.fieldHaar n) ∧
      (∀ V, 0 < ClusterExpansionOfAStep.flowFunctional p β t n V) ∧
      ∫ V, ClusterExpansionOfAStep.flowFunctional p β t n V ∂(TorusFields.fieldHaar n) = torusPartition p β t n ∧
      0 < torusPartition p β t n

def logFlowAtTrivialTwoTori : Prop := HoldsForAdmissibleParameters fun T y => ∃ C : ℝ, ∀ (β : ℝ) (t : ℕ),
    CouplingsAboveFloor (T.stepParameters y) β t → ∀ (n n' : ℕ) [NeZero n] [NeZero n'], TorusLumps.IsBlockTorusSide
    (T.stepParameters y) n → TorusLumps.IsBlockTorusSide (T.stepParameters y) n' → n ≤ n' → clusterRange
    (flowCoupling (T.stepParameters y) β t) + 1 ≤ n → Real.log (flowFunctionalAtTrivial (T.stepParameters y) β t n) /
    (n : ℝ) ^ 4 - Real.log (flowFunctionalAtTrivial (T.stepParameters y) β t n') / (n' : ℝ) ^ 4 ≤ C

theorem ExpansionHolds.at_level {p : StepParameters} {β : ℝ} {u k : ℕ}
    (h : ExpansionHolds p) (hr : CouplingsAboveFloor p β k) (hu : u ≤ k) :
    HasExpansion p u (flowCoupling p β u) (flowFunctional p β u) ∧
      |flowCoupling p β (u + 1) - flowCoupling p β u| ≤ 2 * p.B :=
  SmallTorusCopies.couplingFlow_expansion_and_step_bound h.returns_at
    (h.wilson_expansion β (hr 0 (Nat.zero_le _))) u (fun i hi => hr i (hi.trans hu))

open MeasureTheory TorusFields TorusLumps ClusterExpansionOfAStep WeightedResponses
theorem chainFunctional_flowCoupling (ℓ : StepParameters) (β : ℝ) :
    ∀ s : ℕ, chainFunctional ℓ β (flowCoupling ℓ β) s = flowFunctional ℓ β s
  | 0 => rfl
  | s + 1 => congrArg (kernelImage ℓ (flowCoupling ℓ β s)) (chainFunctional_flowCoupling ℓ β s)
theorem flowFunctionalIntegral_of_chainLaw (hL : ChainIsProbabilityLaw) : flowFunctionalIntegral := by
  intro ℓ hadm β t n _; obtain ⟨hZ, -, hpos, -, hmass⟩ := hL ℓ hadm hadm.depth_lt β (flowCoupling ℓ β) t n
  rw [chainFunctional_flowCoupling] at hpos hmass
  exact ⟨Integrable.of_integral_ne_zero (by rw [hmass]; exact hZ.ne'), hpos, hmass, hZ⟩
end YangMills.Construction.FreeEnergies
