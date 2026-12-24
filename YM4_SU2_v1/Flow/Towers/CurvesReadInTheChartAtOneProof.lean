import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Polymers.ChartAtOneOnTheConfigurationsProof
open YangMills.Construction.Matrices
namespace YangMills.Construction.Tower.IdentityChartCurves
variable {L n k j : ℕ}
instance instNonemptyPositiveEdge : Nonempty (PositiveEdge L n k j) :=
  ⟨⟨PeriodicLattice.Bond.forwardFrom 0 0, 0, by simp [PeriodicLattice.Bond.forwardFrom]⟩⟩
theorem extendOddly_of_pos (f : Edge L n k j → ComplexMatrix2) {b : Edge L n k j}
    (h : b.IsPositivelyOriented) : extendOddly f b = f b := if_pos h
end YangMills.Construction.Tower.IdentityChartCurves
