import YangMills.Expansion.Coupling.SoftChainOnATower
import YangMills.Polymers.CovariantAveragesAtTheTrivialConfigurationProof
namespace YangMills.Construction.RunningCouplingSlope
noncomputable section
variable {L n k j : ℕ}
def quietPoint (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) : ChainPoint L n k := ⟨U, fun _ _ => 1⟩
abbrev meanIterate (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) (j : ℕ) :
    Tower.Edge L n k j → Matrices.ComplexMatrix2 := levelField (quietPoint U) j

abbrev iterAverageLinear (L n k : ℕ) (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) :=
  composedCubeAverageLinear (quietPoint U)

abbrev iterAverageRealTranspose (L n k : ℕ) (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) :=
  composedTranspose (quietPoint U)

def gaugeSliceResidual (U : Tower.Edge L n k 0 → Matrices.ComplexMatrix2) (B : Tower.edgeFormSpace L n k 0) :
    Tower.vertexFunctionSpace L n k 0 := Tower.covDiffRealTranspose L n k U B - ((L : ℝ) ^ (4 * k)) •
    iterAverageRealTranspose L n k U (iterAverageLinear L n k U (Tower.covDiffRealTranspose L n k U B))

def meanCovariantStep (V B : Tower.Edge L n k j → Matrices.ComplexMatrix2) :
    Tower.Edge L n k (j + 1) → Matrices.ComplexMatrix2 :=
  Tower.holLeftDifferential normalizedMean V B + Tower.covDiff (normalizedMean V) (Tower.contourLogDrift V B)

open Tower Matrices
def tangentForms (U : Edge L n k 0 → ComplexMatrix2) (ξ : LevelForms L n k) : (j : ℕ) → Edge L n k j → ComplexMatrix2
  | 0 => ξ.1
  | j + 1 =>
    meanCovariantStep (meanIterate U j) (tangentForms U ξ j) +
      if h : j < k then (ξ.2 ⟨j, h⟩ : Edge L n k (j + 1) → ComplexMatrix2) else 0
end
end YangMills.Construction.RunningCouplingSlope
