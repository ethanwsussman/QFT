import YangMills.Continuum.Fields.RepresentativeOfATupleAtACutoff
import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants
open Filter MeasureTheory Set
open scoped Topology
namespace YangMills.Construction.SystemsWithFiveBounds
open LimitTheorem
namespace GibbsLimitInheritance
open InfiniteLattice (AmbientSpace smearedEnergyCumulant smearedEnergy)
open CutoffLattice (FieldsAt)
open InfiniteLattice.CutoffRepresentative (centredProduct)
open TestSpaces (SepTupleOfCard)
open SeparatedTuples (TupleFunctional)
abbrev ConfigMeasures (L : ℕ) (K : ℕ+ → ℕ+) : Type := ∀ k, Measure (FieldsAt L (K k))
variable {L : ℕ} {K : ℕ+ → ℕ+}
def IsRepresentativeLimit (ρ ν : ConfigMeasures L K) (σ : TupleFunctional) : Prop := ∀ X : TestSpaces.SepTuple,
    Tendsto (fun k => ∫ U, centredProduct L (K k) (ν k) X U ∂ρ k) atTop (𝓝 (evalOnMap σ X))
noncomputable abbrev cumulantFamilyOf (σ : TupleFunctional) : CumulantFamily := fun _ _ X => connectedFn σ X
def CumulantsAreLimits (ρ : ConfigMeasures L K) (σ : TupleFunctional) : Prop := ∀ n, 2 ≤ n → ∀ X : SepTupleOfCard n,
    Tendsto (fun k => smearedEnergyCumulant (ρ k) X.1) atTop (𝓝 ((connectedFn σ X : ℝ) : ℂ))
def InheritanceTheorem : Prop := ∀ (L : ℕ), Conventions.IsAdmissibleBlockingFactor L → ∀ (K : ℕ+ → ℕ+)
      (ρ ν : ConfigMeasures L K) (σ : TupleFunctional),
      (∀ k, IsProbabilityMeasure (ρ k)) → IsRepresentativeLimit ρ ν σ → CumulantsAreLimits ρ σ
end GibbsLimitInheritance
end YangMills.Construction.SystemsWithFiveBounds
