import YangMills.Continuum.Schwinger.CentredFunctionalOnComplexTuples
open scoped ComplexConjugate
namespace YangMills.Construction.LimitSequences
open EuclideanFunctionals
/-- The diagonal mirror used to test positivity in the time-space plane. -/
noncomputable def diagonalMirror : EuclidMotion :=
  ofSignedFrame (Equiv.swap 0 3, fun i => if i = 0 ∨ i = 3 then -1 else 1)
theorem diagonalMirror_apply (x : R4) : diagonalMirror x = ![-x 3,x 1,x 2,-x 0] := by
  rw [diagonalMirror, ofSignedFrame_apply]; funext i
  fin_cases i <;> simp [PeriodicLattice.SignedFrame.actOnVector, Equiv.swap_apply_def]
def CenteredMirrorGram (S : ConnFamily) : Prop := ∀ {ι : Type} [Fintype ι] (c : ι → ℂ) (f : ι → R4 → ℝ),
    (∀ i, [f i] ∈ sepIn {x : R4 | 0 < x 0 + x 3}) →
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * centeredFnFree S (toFree [diagonalMirror.actFn (f i), f j])).re
end YangMills.Construction.LimitSequences
