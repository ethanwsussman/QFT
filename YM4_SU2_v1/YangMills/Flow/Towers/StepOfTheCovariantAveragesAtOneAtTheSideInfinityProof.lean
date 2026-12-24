import YangMills.Expansion.Towers.ComplexAveragesFormedLevelByLevelProof
namespace YangMills.Construction.Tower.FullSpace.StepAtTrivial
open Matrices
theorem conjugateBy_one (X : ComplexMatrix2) : ComplexMatrix2.conjugateBy 1 X = X := by
  simp [ComplexMatrix2.conjugateBy]
end YangMills.Construction.Tower.FullSpace.StepAtTrivial
