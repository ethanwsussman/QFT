import Mathlib
open Set Filter
namespace YangMills.Construction.OneLoopNotation
section Operators
variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev BddOp : Type := H →L[ℂ] H
variable (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
variable {H H'}
end Operators
def IsTwoSidedInverse {M : Type} [Monoid M] (x y : M) : Prop := x * y = 1 ∧ y * x = 1
end YangMills.Construction.OneLoopNotation
