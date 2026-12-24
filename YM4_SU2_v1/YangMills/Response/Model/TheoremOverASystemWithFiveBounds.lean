import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
import YangMills.Response.Model.SystemWithFiveBounds
open Filter MeasureTheory Set
open scoped ComplexOrder InnerProductSpace NNReal Topology
noncomputable section
namespace YangMills.Construction.SystemsWithFiveBounds
open LimitTheorem
open TestSpaces (SepTupleOfCard)
open SeparatedTuples
open InfiniteLattice (GaugeField IsInfiniteVolumeLimit smearedEnergyCumulant)
abbrev HasSchwingerSequence := LimitTheorem.HasSchwingerSequence
abbrev SatisfiesGrowth := LimitTheorem.SatisfiesGrowth
structure PairSequence (L : ℕ) (IsPair : ℕ+ → ℝ → Prop) where
  cutoff : ℕ+ → ℕ+
  tendsto_cutoff : Tendsto (fun j => (cutoff j : ℕ)) atTop atTop
  coupling : ℕ+ → ℝ
  pair : ∀ j, IsPair (cutoff j) (coupling j)
  state : ∀ j, Measure (GaugeField (PeriodicLattice.meshSize L (((cutoff j : ℕ)) : ℤ)))
  isLimit : ∀ j, IsInfiniteVolumeLimit L (cutoff j) (coupling j) (state j)
namespace PairSequence
variable {L : ℕ} {IsPair : ℕ+ → ℝ → Prop} (Q : PairSequence L IsPair)
def subseq (φ : ℕ+ → ℕ+) (hφ : Tendsto φ atTop atTop) : PairSequence L IsPair where
  cutoff j := Q.cutoff (φ j)
  tendsto_cutoff := Q.tendsto_cutoff.comp hφ
  coupling j := Q.coupling (φ j)
  pair j := Q.pair (φ j)
  state j := Q.state (φ j)
  isLimit j := Q.isLimit (φ j)
def Defines (S : CumulantFamily) : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (X : SepTupleOfCard n),
    Tendsto (fun j => smearedEnergyCumulant (Q.state j) X.1) atTop (𝓝 ((S n hn X : ℝ) : ℂ))
end PairSequence
section Requirements
variable (K : LimitConstants)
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
section Assertions
variable (K : LimitConstants)
def ComponentProperties (σ : TupleFunctional) : Prop := ∃ T, HasSchwingerSequence σ T ∧ OSAxioms K T
structure ErgodicDecompositionConclusion (S : CumulantFamily) : Prop where
  limit : LimitProperties K S
  decomposition : ∃ A : DecompositionData, A.IsMixtureOf (centredOf S) ∧
    (∀ ξ, TupleSymmetries (A.comp ξ)) ∧ ∀ ξ, ComponentProperties K (A.comp ξ)
end Assertions
end YangMills.Construction.SystemsWithFiveBounds
end
