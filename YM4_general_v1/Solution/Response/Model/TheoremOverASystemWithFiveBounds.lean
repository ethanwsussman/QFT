import Solution.Continuum.Limits.BoundsAndRotationAtFixedConstants  import Solution.Response.Model.SystemWithFiveBounds  set_option autoImplicit false
open Filter MeasureTheory Set  open scoped ComplexOrder InnerProductSpace NNReal Topology  noncomputable section  namespace YangMills.Construction.SystemsWithFiveBounds  open LimitTheorem SeparatedTuples
abbrev HasSchwingerSequence := LimitTheorem.HasSchwingerSequence
abbrev SatisfiesGrowth := LimitTheorem.SatisfiesGrowth
section Requirements  variable (K : LimitConstants)
structure LimitConditions (S : CumulantFamily) : Prop where
  growth : GrowthBound K (centredOf S)
  cumulants_eq : HasCumulants (centredOf S) S
structure LimitProperties (S : CumulantFamily) : Prop where
  symmetries : TupleSymmetries (centredOf S)
  sepFunctional : TestSpaces.IsSepFunctional (evalOnMap (centredOf S))
  conditions : LimitConditions K S
  rotationInv : IsO4InvariantFunctional (centredOf S)
end Requirements
abbrev OSAxioms := LimitTheorem.OSConditions
variable (K : LimitConstants)
def ComponentProperties (σ : TupleFunctional) : Prop := ∃ T, HasSchwingerSequence σ T ∧ OSAxioms K T
structure ErgodicDecompositionConclusion (S : CumulantFamily) : Prop where
  limit : LimitProperties K S
  decomposition : ∃ A : DecompositionData, A.IsMixtureOf (centredOf S) ∧ (∀ ξ, TupleSymmetries (A.comp ξ)) ∧ ∀ ξ, ComponentProperties K (A.comp ξ)
