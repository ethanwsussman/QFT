import YangMills.Gibbs.Fields.LatticeMirrorGeometry
import YangMills.Gibbs.Fields.SixteenFamiliesHeightsPositionsAndSides
open YangMills.Construction.NormalFamilies YangMills.Construction.LatticeConventions
open scoped ComplexConjugate Matrix
namespace YangMills.Construction.InfiniteLattice
def LatticeMirrorNaming.DescriptionsAgree (a : ℝ) : Prop := ∀ (Q : NormalHyperplane) (hQ : Q.IsLatticeMirror a),
    ∃ (P : NormalLevelPair a) (ς : ℤˣ), Q.reflect = reflectAcross P.normal P.level ∧ (∀ F : GaugeField a → ℂ,
    IsBoundedObservable F → (fun U => conj ((NormalHyperplane.reflectSymmetry hQ).actOn F U)) =
    P.conjReflectObservable F) ∧ regionObservables a Q.upperHalfSpace = halfSpaceObservables a P.normal P.level ς ∧
    regionObservables a Q.lowerHalfSpace = halfSpaceObservables a P.normal P.level (-ς)
def LatticeMirrorNaming.Statement : Prop := ∀ a : ℝ, 0 < a → LatticeMirrorNaming.DescriptionsAgree a
end YangMills.Construction.InfiniteLattice
