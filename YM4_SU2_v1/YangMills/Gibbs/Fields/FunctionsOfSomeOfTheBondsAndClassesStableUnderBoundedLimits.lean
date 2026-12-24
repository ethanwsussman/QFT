import YangMills.Gibbs.Fields.ResamplingAndCylinderFunctions
open MeasureTheory Set Filter YangMills.Construction.InfiniteLattice
open scoped Topology ComplexConjugate
namespace YangMills.Construction.FieldsAtSpacing
variable {a : ℝ}
def IsLinkMeasurable (L : Set (Link a)) (F : GaugeField a → ℂ) : Prop := Measurable[linkSigma L] F
def DependsOnlyOnLinks (L : Set (Link a)) (F : GaugeField a → ℂ) : Prop :=
  ∀ U V : GaugeField a, (∀ ℓ ∈ L, U ℓ = V ℓ) → F U = F V
def ContainsCorners (S : Set AmbientSpace) (p : ElementaryPlaquette a) : Prop :=
  ∀ y ∈ p.cornerSet, (y : AmbientSpace) ∈ S
def FaceFunctionProperties (a : ℝ) : Prop :=
  (∀ (p : ElementaryPlaquette a) (U : GaugeField a), faceEnergy U p ∈ Icc (0 : ℝ) 2) ∧
  (∀ Q : Set AmbientSpace, Bornology.IsBounded Q → {p : ElementaryPlaquette a | p.center ∈ Q}.Finite) ∧
  ∀ (v : AmbientSpace → ℂ), {p : ElementaryPlaquette a | v p.center ≠ 0}.Finite →
    ∀ S : Set AmbientSpace, (∀ p : ElementaryPlaquette a, v p.center ≠ 0 → ContainsCorners S p) →
      (smearedEnergy v : GaugeField a → ℂ) ∈ boundedRegionObservables a S
def LinkFunctionsStatement : Prop := ∀ (a : ℝ), 0 < a →
    borel (GaugeField a) = linkSigma (positiveLinkSet a) ∧ FaceFunctionProperties a
end YangMills.Construction.FieldsAtSpacing
