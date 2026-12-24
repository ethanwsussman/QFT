import YangMills.Expansion.Coupling.NumberOfALocalDensityProof
import YangMills.Response.Bounds.NumbersOfFamilies


namespace YangMills.Construction.RunningCouplingSlope
open RenormalizationStepParameters SlopeCoefficient CouplingFlow

def CommonOneLoopSlopeAt (a : ℝ) (L : ℕ) : Prop := ∃ cH : ℝ, 0 ≤ cH ∧ ∀ T : ParameterAssignment, T.Admissible →
    T.coupling = a → T.side = L → HasAverageSlope (FamilyNorms.ParameterAssignment.oneLoop T) (slopeConst L) cH
end YangMills.Construction.RunningCouplingSlope
