import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Fields.CylinderKernels
open Set
namespace YangMills.Construction
namespace GibbsAtFixedSpacing
open YangMills.Construction.InfiniteLattice
def SymmetriesTransportPlaquettes (a : ℝ) : Prop := ∀ r : LatticeSymmetry a,
    (∀ p : ElementaryPlaquette a, (∃! q : ElementaryPlaquette a, q.cornerSet = r.pointMap '' p.cornerSet) ∧
      (r.plaquetteMap p).cornerSet = r.pointMap '' p.cornerSet) ∧
    Function.Bijective r.plaquetteMap ∧ (∀ (r' : LatticeSymmetry a) (p : ElementaryPlaquette a),
      (r.comp r').plaquetteMap p = r.plaquetteMap (r'.plaquetteMap p)) ∧
    (∀ p : ElementaryPlaquette a,
      r.actOn (fun U : GaugeField a => faceEnergy U p) = fun U : GaugeField a => faceEnergy U (r.plaquetteMap p)) ∧
    ∀ p : ElementaryPlaquette a, (r.plaquetteMap p).center = r.toFun p.center
def SymmetriesTransportLinksSupportsAndPlaquettes : Prop := ∀ a : ℝ, 0 < a → SymmetriesTransportPlaquettes a
end GibbsAtFixedSpacing
end YangMills.Construction
