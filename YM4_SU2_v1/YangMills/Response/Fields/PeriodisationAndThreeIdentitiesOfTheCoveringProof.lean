import YangMills.Gibbs.MeanInAPeriodicExtensionProof
import YangMills.Response.IsometriesAreOrthogonalMotionsProof
open MeasureTheory Set Filter Topology
namespace YangMills.Construction.PeriodizationIdentities
open InfiniteLattice (AmbientSpace liftCompactField smearedEnergy)
open TestFunctions (latticeTranslate periodize)
open FieldsAtSpacing in
variable {a : ℝ} in
lemma finite_faces_center_support {E : Type*} [NormedAddCommGroup E]
    (hR : FaceFunctionProperties a) {v : AmbientSpace → E} (hc : HasCompactSupport v) :
    {p : InfiniteLattice.ElementaryPlaquette a | v p.center ≠ 0}.Finite :=
  (hR.2.1 _ hc.isCompact.isBounded).subset fun _ hp => subset_tsupport v hp
-- Lift Identities
open InfiniteLattice.CutoffCoverLift
variable {L m K : ℕ}
lemma smearedEnergy_lift_of_faceEnergy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hS : InfiniteLattice.Covering.PeriodLattice_le L m K) (hP : FacesCovered L m K)
    (hE : InfiniteLattice.Covering.FaceEnergyOfLift L m K)
    (hR : FieldsAtSpacing.FaceFunctionProperties (PeriodicLattice.meshSize L (K : ℤ)))
    (hℓ : 0 < PeriodicLattice.torusSide L m) {v : AmbientSpace → E} (hc : HasCompactSupport v)
    (U : PeriodicLattice.CompactGaugeField L m (K : ℤ)) : smearedEnergy v (liftCompactField U) =
      PeriodicLattice.smearedObservable (periodize (PeriodicLattice.torusSide L m) v) U.1 := by
  exact (finsum_congr fun p => by rw [hE p U]).trans
    (PeriodicExtension.finsum_projectFace_eq_finsum_periodize_smul hS hP hℓ
      (fun q => PeriodicLattice.plaquetteCost U.1 q) v (finite_faces_center_support hR hc))
end YangMills.Construction.PeriodizationIdentities
