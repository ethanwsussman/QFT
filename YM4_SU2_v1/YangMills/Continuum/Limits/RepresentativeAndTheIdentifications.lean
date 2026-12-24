import YangMills.Gibbs.Fields.ConnectedCorrelations
import YangMills.Continuum.Fields.RepresentativeOfATupleAtACutoff
import YangMills.Continuum.Limits.FunctionalDefs
open Filter MeasureTheory
open scoped Topology
namespace YangMills.Construction.LimitTheorem
namespace CutoffRepresentatives
open InfiniteLattice CutoffLattice
open TestSpaces (SepTuple SepTupleOfCard sepRestrict)
def UrsellTendsto (L : ℕ) (K : ℕ+ → ℕ+) (μ : ∀ j, Measure (FieldsAt L (K j))) (S : CumulantFamily) : Prop := ∀ (m : ℕ)
    (hm : 2 ≤ m) (X : SepTupleOfCard m), Tendsto (fun j => ursellFunction (μ j) m X.1) atTop (𝓝 ((S m hm X : ℝ) : ℂ))
def RepresentativesTendsto (L : ℕ) (K : ℕ+ → ℕ+) (μ : ∀ j, Measure (FieldsAt L (K j)))
    (S : CumulantFamily) : Prop := ∀ X : SepTuple, Tendsto
    (fun j => ∫ U, CutoffRepresentative.centredProduct L (K j) (μ j) X U ∂μ j) atTop (𝓝 (evalOnMap (centredOf S) X))
def IdentificationsHold : Prop := ∀ (L : ℕ), Conventions.IsAdmissibleBlockingFactor L → ∀ (K : ℕ+ → ℕ+)
    (μ : ∀ j, Measure (FieldsAt L (K j))), (∀ j, IsProbabilityMeasure (μ j)) →
    ∀ S : CumulantFamily, UrsellTendsto L K μ S → RepresentativesTendsto L K μ S
end CutoffRepresentatives
end YangMills.Construction.LimitTheorem
