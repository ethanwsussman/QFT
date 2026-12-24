import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
import YangMills.Lattice.Coordinates.SignedPermutationMatricesAndAffineHypercubicMaps
open Set
namespace YangMills.Construction.InfiniteLattice
def FieldSpace.SymmetryProperties : Prop := ∀ a : ℝ, 0 < a →
    (∀ (r : LatticeSymmetry a) (S : Set AmbientSpace) (F : GaugeField a → ℂ), F ∈ regionObservables a S →
        r.actOn F ∈ regionObservables a (r.imageSet S)) ∧
    (∀ r : LatticeSymmetry a, Function.Injective r.pointMap) ∧
    Function.Injective (ElementaryPlaquette.cornerSet : ElementaryPlaquette a → Set (LatticePoint a)) ∧
    (∀ r : LatticeSymmetry a, (∀ p : ElementaryPlaquette a, (r.plaquetteMap p).cornerSet = r.pointMap '' p.cornerSet) ∧
      Function.Bijective r.plaquetteMap)
end YangMills.Construction.InfiniteLattice
