import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
noncomputable section
open MeasureTheory Set Filter YangMills.Construction.InfiniteLattice
open scoped ENNReal Topology

namespace YangMills.Construction.GibbsAtFixedSpacing
variable {a : ℝ}
def linfNorm (x : AmbientSpace) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
def HasNoOppositePairs (S : Set (Link a)) : Prop := ∀ e ∈ S, e.opposite ∉ S
open Classical in
def overwriteLinks {S : Set (Link a)} (hS : HasNoOppositePairs S)
    (V : LinkVariables S) (U : GaugeField a) : GaugeField a :=
  ⟨fun e => if he : e ∈ S then V ⟨e, he⟩
    else if ho : e.opposite ∈ S then (V ⟨e.opposite, ho⟩)⁻¹ else U e, linkReplacement_opposite hS V U⟩
def boundedMeasurableIn (a : ℝ) (R : Set AmbientSpace) : Set (GaugeField a → ℂ) :=
  {F | Measurable[regionSigma R] F ∧ ∃ C : ℝ, ∀ U, ‖F U‖ ≤ C}
def continuousFns (a : ℝ) : Set (GaugeField a → ℂ) := {F | Continuous F}
def continuousLocal (a : ℝ) : Set (GaugeField a → ℂ) :=
  {F | Continuous F ∧ IsBoundedObservable F ∧ IsLocalObservable F}
section Dependence
variable {E : Type*}
def IsIndependentOfLinks {S : Set (Link a)} (hS : HasNoOppositePairs S) (F : GaugeField a → E) : Prop :=
  ∀ (V : LinkVariables S) (U : GaugeField a), F (overwriteLinks hS V U) = F U
end Dependence
def BorelProb (a : ℝ) : Type := {ν : Measure (GaugeField a) // IsProbabilityMeasure ν}
namespace BorelProb
def integral (ν : BorelProb a) (F : GaugeField a → ℂ) : ℂ := ∫ U, F U ∂ν.1
end BorelProb
def edgesOf (p : ElementaryPlaquette a) : Set (Link a) :=
  {e | e ∈ positiveLinkSet a ∧ e.initial ∈ p.cornerSet ∧ e.terminal ∈ p.cornerSet}
structure BoundaryCycle (p : ElementaryPlaquette a) where
  v₁ : LatticePoint a
  v₂ : LatticePoint a
  v₃ : LatticePoint a
  v₄ : LatticePoint a
  corners_eq : ({v₁, v₂, v₃, v₄} : Set (LatticePoint a)) = p.cornerSet
  adj₁₂ : ∃ μ : Fin 4, v₂ - v₁ = axisStep a μ ∨ v₂ - v₁ = -axisStep a μ
  adj₂₃ : ∃ μ : Fin 4, v₃ - v₂ = axisStep a μ ∨ v₃ - v₂ = -axisStep a μ
  adj₃₄ : ∃ μ : Fin 4, v₄ - v₃ = axisStep a μ ∨ v₄ - v₃ = -axisStep a μ
  adj₄₁ : ∃ μ : Fin 4, v₁ - v₄ = axisStep a μ ∨ v₁ - v₄ = -axisStep a μ
def BoundaryCycle.holonomy {p : ElementaryPlaquette a} (c : BoundaryCycle p) (U : GaugeField a) :
    Matrices.ComplexMatrix2.specialUnitary :=
  U ⟨c.v₁, c.v₂, c.adj₁₂⟩ * U ⟨c.v₂, c.v₃, c.adj₂₃⟩ * U ⟨c.v₃, c.v₄, c.adj₃₄⟩ * U ⟨c.v₄, c.v₁, c.adj₄₁⟩

def linkKernel (Λ : Finset (Link a)) (hΛ : HasNoOppositePairs (Λ : Set (Link a)))
    (W : GaugeField a → ℝ) (F : GaugeField a → ℂ) (U : GaugeField a) : ℂ := (∫ V, F (overwriteLinks hΛ V U) *
    (Real.exp (-W (overwriteLinks hΛ V U)) : ℂ) ∂LinkVariables.haarMeasure (Λ : Set (Link a))) /
    ((∫ V, Real.exp (-W (overwriteLinks hΛ V U)) ∂LinkVariables.haarMeasure (Λ : Set (Link a)) : ℝ) : ℂ)
def plaquettesTouching (Λ : Finset (Link a)) : Set (ElementaryPlaquette a) :=
  {p | ∃ e ∈ edgesOf p, e ∈ Λ ∨ e.opposite ∈ Λ}
def wilsonLinkEnergy (β : ℝ) (Λ : Finset (Link a)) (U : GaugeField a) : ℝ :=
  β * ∑ᶠ p ∈ plaquettesTouching Λ, faceEnergy U p
def wilsonLinkKernel (β : ℝ) (Λ : Finset (Link a)) (hΛ : HasNoOppositePairs (Λ : Set (Link a)))
    (F : GaugeField a → ℂ) (U : GaugeField a) : ℂ := linkKernel Λ hΛ (wilsonLinkEnergy β Λ) F U
end YangMills.Construction.GibbsAtFixedSpacing
