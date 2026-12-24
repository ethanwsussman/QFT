import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Continuum.Fields.RepresentativeOfATupleAtACutoff
open MeasureTheory
open scoped ComplexConjugate
namespace YangMills.Construction.InfiniteLattice.CutoffRepresentative
def CentredProductMulConj (L K : ℕ) (ν : Measure (CutoffLattice.FieldsAt L K)) : Prop :=
  (∀ Φ Ψ : SeparatedTuples.FormalSpan, R4TupleForms.FormalMulDefined Φ Ψ → centredProductLinear L K ν
    (SeparatedTuples.formalMul Φ Ψ) = centredProductLinear L K ν Φ * centredProductLinear L K ν Ψ) ∧
    ∀ (Φ : SeparatedTuples.FormalSpan) (A : CutoffLattice.FieldsAt L K),
    conj (centredProductLinear L K ν Φ A) = centredProductLinear L K ν (SeparatedTuples.conjugation Φ) A
def CentredProductCalculus : Prop :=
  ∀ s : Conventions.StandingParameters, ∀ ν : Measure (CutoffLattice.FieldsAt s.L s.K),
    CentredProductMulConj s.L s.K ν ∧ (∀ g : LatticeSymmetry (CutoffLattice.spacingAt s.L s.K), IsSymmetricUnder ν g →
      ∀ Φ : SeparatedTuples.FormalSpan, g.actOn (centredProductLinear s.L s.K ν Φ) =
        centredProductLinear s.L s.K ν (SeparatedTuples.pushSpan g.toFun Φ)) ∧
    ∀ (t : halfSpacingTimes (CutoffLattice.spacingAt s.L s.K)) (δ : ℝ), CutoffLattice.spacingAt s.L s.K / 2 < δ →
      ∀ Φ ∈ SeparatedTuples.spanIn {x : AmbientSpace | (t : ℝ) + δ ≤ x timeAxis},
        centredProductLinear s.L s.K ν Φ ∈ localObsAbove t
end YangMills.Construction.InfiniteLattice.CutoffRepresentative
