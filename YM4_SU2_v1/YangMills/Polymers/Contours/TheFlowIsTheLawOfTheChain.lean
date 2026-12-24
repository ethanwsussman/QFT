import YangMills.Polymers.Observables.JointLawOfTheChain
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusLumps TorusFields WeightedResponses
def flowCoupling (ℓ : StepParameters) (β : ℝ) (j : ℕ) : ℝ := (couplingFlow ℓ β j).1
def flowFunctional (ℓ : StepParameters) (β : ℝ) (j : ℕ) : TorusFunctional := (couplingFlow ℓ β j).2
def wilsonPartition (β : ℝ) (m : ℕ) [NeZero m] : ℝ := ∫ W, wilsonWeight β m W ∂(fieldHaar m)
end YangMills.Construction.ClusterExpansionOfAStep
end
