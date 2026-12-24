import YangMills.Gibbs.Fields.IsometriesAndPlaquetteMeans
import YangMills.Gibbs.Fields.PeriodicGibbsStatesAndDilation
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
import YangMills.Gibbs.Fields.MovesOfBondsSupportsAndPlaquettes
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
import YangMills.Gibbs.Chessboard.StandingConventions
import YangMills.Gibbs.Reflection.SpaceOfConfigurationsAndPlaquetteEnergiesAtOneCutoff
import YangMills.Gibbs.Coordinates.WilsonMeasureIsometryInvarianceProof
open MeasureTheory Set Function
namespace YangMills.Construction
namespace InfiniteLattice.CubicSublatticeFineMesh
section Plaquettes
variable {a : ℝ}
private noncomputable def plaquetteShift (p : ElementaryPlaquette a) (γ : LatticePoint a) : ElementaryPlaquette a :=
  ⟨p.corner + γ, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
theorem cornerSet_plaquetteShift (p : ElementaryPlaquette a) (γ : LatticePoint a) :
    (plaquetteShift p γ).cornerSet = (shift γ).pointMap '' p.cornerSet := by
  have hs (x) : (shift γ).pointMap x = x + γ := Subtype.ext rfl
  simp only [ElementaryPlaquette.cornerSet, image_insert_eq, image_singleton, hs, plaquetteShift]
  have e1 : p.corner + γ + axisStep a p.lowAxis = p.corner + axisStep a p.lowAxis + γ := by abel
  have e3 : p.corner + γ + axisStep a p.highAxis = p.corner + axisStep a p.highAxis + γ := by abel
  have e2' : p.corner + axisStep a p.lowAxis + γ + axisStep a p.highAxis =
      p.corner + axisStep a p.lowAxis + axisStep a p.highAxis + γ := by abel
  rw [e1, e2', e3]
end Plaquettes
end InfiniteLattice.CubicSublatticeFineMesh
end YangMills.Construction
