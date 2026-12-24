import YangMills.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
import YangMills.Response.Bounds.CumulantConditionsFromTheInequalityProof
open Set
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace TorusInducedSymmetries
variable {D : ChessboardSetup}
theorem statement_proof (h₁ : ReflectionGroupCoordinates.Statement) :
    TorusInducedSymmetries.Statement := fun D g _ r hr => by
  have hind (x y : AmbientSpace) (h : D.proj x = D.proj y) : D.proj (r x) = D.proj (r y) := funext fun μ => by
    have hμ := congrFun h μ; change (↑(x μ) : AddCircle (PeriodicLattice.torusSide D.L D.m)) = ↑(y μ) at hμ
    change (↑(r x μ) : AddCircle (PeriodicLattice.torusSide D.L D.m)) = ↑(r y μ)
    rcases (h₁ D g).1 r hr μ with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hshift (z) : r z μ = z μ + 2 * t * g.cellSide := by
        have := ht z; unfold ReflectionGrid.coordShift at this; linarith
      rw [hshift, hshift, AddCircle.coe_add, AddCircle.coe_add, hμ]
    · have hreflect (z) : r z μ = 2 * (g.origin μ + t * g.cellSide) - z μ := by
        have := ht z; unfold ReflectionGrid.coordReflect at this; linarith
      rw [hreflect, hreflect, AddCircle.coe_sub, AddCircle.coe_sub, hμ]
  exact ⟨fun u => D.proj (r (TestFunctions.liftPoint u)),
    funext fun x => hind _ _ (TestFunctions.torusProj_liftPoint _).symm⟩
end TorusInducedSymmetries
end YangMills.Construction.ChessboardTori
