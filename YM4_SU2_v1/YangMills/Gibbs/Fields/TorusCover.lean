import YangMills.Gibbs.Fields.PeriodicFieldDescent
import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Reflection.AxisMirrorData
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
open Set
open MeasureTheory Function

namespace YangMills.Construction.InfiniteLattice.Covering
def FaceEnergyOfLift (L m K : ℕ) : Prop := ∀ (p : ElementaryPlaquette (CutoffLattice.spacingAt L K))
    (U : PeriodicLattice.CompactGaugeField L m (K : ℤ)),
    faceEnergy (liftCompactField U) p = PeriodicLattice.plaquetteCost U.1 (CutoffLattice.projectFace L m K p)
def PeriodLattice_le (L m K : ℕ) : Prop := latticeSubgroup (PeriodicLattice.torusSide L m) ≤ CutoffLattice.latticeAt L K
end YangMills.Construction.InfiniteLattice.Covering
namespace YangMills.Construction.InfiniteLattice.CutoffCoverLift
open MeasureTheory CutoffLattice

def FacesCovered (L m K : ℕ) : Prop := (∀ q : ElementaryPlaquette (spacingAt L K), (projectFace L m K q).barycenter =
    torusCover L m q.center) ∧ Function.Surjective (projectFace L m K) ∧ ∀ q q' : ElementaryPlaquette (spacingAt L K),
    projectFace L m K q = projectFace L m K q' ↔ (q.lowAxis, q.highAxis) = (q'.lowAxis, q'.highAxis) ∧
    (q'.corner : AmbientSpace) - (q.corner : AmbientSpace) ∈ latticeSubgroup (PeriodicLattice.torusSide L m)

def Statement : Prop := ∀ s : Conventions.StandingParameters,
    Covering.PeriodLattice_le s.L s.m s.K ∧ FacesCovered s.L s.m s.K ∧ Covering.FaceEnergyOfLift s.L s.m s.K
end YangMills.Construction.InfiniteLattice.CutoffCoverLift

namespace YangMills.Construction.LatticeCovering
open InfiniteLattice
variable {L m : ℕ} {j : ℤ}
variable (U : PeriodicLattice.CompactGaugeField L m j) (p : ElementaryPlaquette (PeriodicLattice.meshSize L j))
theorem faceHolonomy_liftCompactField :
    ((faceHolonomy (liftCompactField U) p : Matrices.ComplexMatrix2.specialUnitary) : Matrices.ComplexMatrix2) =
    PeriodicLattice.plaquetteHolonomy U.1 (TorusLifts.projectPlaquette L m j p) := by
  have e (x : LatticePoint (PeriodicLattice.meshSize L j)) (κ : Fin 4) : liftCompactField U (Link.forwardFrom x κ) =
        U.linkValue (PeriodicLattice.Bond.forwardFrom (projectPoint L m j x) κ) := by
    rw [liftCompactField_apply, InfiniteLattice.TorusCovering.projectLink_forwardFrom]
  have hr (b : PeriodicLattice.Bond L m j) :
      (((U.linkValue b)⁻¹ : Matrices.ComplexMatrix2.specialUnitary) : Matrices.ComplexMatrix2) = U.1 b.opposite := by
    rw [← U.linkValue_opposite b]; rfl
  simp only [faceHolonomy, e, InfiniteLattice.TorusCovering.projectPoint_add, projectPoint_axisStep,
    PeriodicLattice.plaquetteHolonomy, PeriodicLattice.pathHolonomy, PeriodicLattice.Plaquette.boundaryBonds,
    TorusLifts.projectPlaquette, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Submonoid.coe_mul, hr]
  simp only [mul_assoc]; rfl
theorem faceEnergy_liftCompactField : faceEnergy (liftCompactField U) p =
      PeriodicLattice.plaquetteCost U.1 (TorusLifts.projectPlaquette L m j p) := by
  simp only [faceEnergy, PeriodicLattice.plaquetteCost, faceHolonomy_liftCompactField U p]
end YangMills.Construction.LatticeCovering
