import YangMills.Polymers.Observables.ExpansionOfTheResponse
import YangMills.Polymers.Observables.CurvatureOnTheBareTorus
import YangMills.Polymers.Observables.JointLawOfTheChain
noncomputable section

namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps StepCosts BlockAverages WeightedResponses
def wilsonColdResponse (L : ℕ) : ColdResponse L 0 := fun _ _ y W h => siteResponse y W h
def wilsonHullResponse (L : ℕ) (Ω : Type) : HullResponse L 0 Ω := fun _ _ y W _ _ h => siteResponse y W h
def bondBlockMean (L : ℕ) [NeZero L] (t n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide L t n))
    (c : TorusBond n) : ℝ := (blockMean L t n c.1 h + blockMean L t n (c.1 + TorusFields.unitStep n c.2) h) / 2
end YangMills.Construction.ResponseInTheExpansion
