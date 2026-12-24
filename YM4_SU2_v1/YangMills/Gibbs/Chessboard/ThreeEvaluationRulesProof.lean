import YangMills.Gibbs.Chessboard.ChessboardEstimate
import YangMills.Gibbs.Fields.PeriodicFieldDescent
open Set MeasureTheory Function
namespace YangMills.Construction.ChessboardTori.LiftingRules
open InfiniteLattice (AmbientSpace)
open Matrices (ComplexMatrix2)
variable (D : ChessboardSetup)
theorem imageLink_projLink {r : D.LatticeSym} {r' : D.Torus → D.Torus}
    (h : D.proj ∘ r.toFun = r' ∘ D.proj) (b : D.Link) : D.imageLink r' (D.projLink b) = D.projLink (r.linkMap b) := by
  have h1 : ((D.projLink (r.linkMap b)).source : D.Torus) = r' (D.projLink b).source :=
    congrFun h (b.initial : AmbientSpace)
  have h2 : ((D.projLink (r.linkMap b)).target : D.Torus) = r' (D.projLink b).target :=
    congrFun h (b.terminal : AmbientSpace)
  have hs := Classical.epsilon_spec (p := fun b' : D.PeriodicLink => (b'.source : D.Torus) =
    r' (D.projLink b).source ∧ (b'.target : D.Torus) = r' (D.projLink b).target) ⟨_, h1, h2⟩
  exact PeriodicLattice.Bond.ext (Subtype.ext (hs.1.trans h1.symm)) (Subtype.ext (hs.2.trans h2.symm))
theorem inducedMapRespectsFields (hsurj : Surjective D.projLink) (r : D.LatticeSym) (r' : D.Torus → D.Torus)
    (h : D.proj ∘ r.toFun = r' ∘ D.proj) : D.InducedMapRespectsFields r r' := fun U hU => by
  have hreal : D.pullbackField r' U ∈ D.compactFields := by
    refine ⟨fun b _ => hU.1 _ (mem_univ _), fun b _ => ?_⟩; obtain ⟨c, rfl⟩ := hsurj b
    change U (D.imageLink r' (D.projLink c.opposite)) = (U (D.imageLink r' (D.projLink c)))⁻¹
    rw [imageLink_projLink D h, imageLink_projLink D h]; exact hU.2 (D.projLink (r.linkMap c)) (mem_univ _)
  refine ⟨Subtype.ext (funext fun c => Subtype.ext ?_), hreal⟩
  exact (InfiniteLattice.liftField_apply_of_mem hU (r.linkMap c)).trans
    ((congrArg U (imageLink_projLink D h c).symm).trans (InfiniteLattice.liftField_apply_of_mem hreal c).symm)
theorem holds (hLifts : TorusLifts.ProjectionSurjectivity) : Statement := fun D => by
  have hlsurj := (hLifts D.toStandingParameters).1; exact ⟨hlsurj, inducedMapRespectsFields D hlsurj⟩
end YangMills.Construction.ChessboardTori.LiftingRules
