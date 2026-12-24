import YangMills.Lattice.GaugeGroup.LocalExpLogBounds
import YangMills.Lattice.Coordinates.SchemesOfTheOneStepToolbox
import YangMills.Gibbs.Coordinates.AveragingMapContinuousOnEachCaseSetProof
namespace YangMills.Construction.PeriodicLattice
open YangMills.Construction.Matrices
variable {L m : ℕ} {j : ℤ}
theorem _root_.YangMills.SharedProofs.inv_mul_of_mem_complexGaugeGroup {M : ComplexMatrix2} (hM : M ∈ complexGaugeGroup) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((show M.det = 1 from hM).symm ▸ isUnit_one)
theorem pathHolonomy_gaugeTransform_of_isGaugeMap (U : Bond L m j → ComplexMatrix2)
    (u : Site L m j → ComplexMatrix2) (hu : IsGaugeMap complexGaugeGroup u) (Γ : List (Bond L m j)) :
    ∀ x x' : Site L m j, IsBondPathFromTo Γ x x' →
      pathHolonomy (gaugeTransform u U) Γ = u x * pathHolonomy U Γ * (u x')⁻¹ := fun x x' hpath => by
  have hunit (z : Site L m j) : IsUnit (u z).det := (show (u z).det = 1 from hu z).symm ▸ isUnit_one
  exact pathHolonomy_gaugeTransform_of_isUnit U u Γ x x' hpath (hunit x) (fun b _ => hunit b.target)
private theorem boundaryBonds_isBondPathFromTo (p : Plaquette L m j) :
    IsBondPathFromTo p.boundaryBonds p.origin p.origin := by
  simp [IsBondPathFromTo, Plaquette.boundaryBonds, Bond.forwardFrom, Bond.opposite, add_right_comm]
theorem plaquetteHolonomy_gaugeTransform (U : Bond L m j → ComplexMatrix2)
    (u : Site L m j → ComplexMatrix2) (hu : IsGaugeMap complexGaugeGroup u) (p : Plaquette L m j) :
    plaquetteHolonomy (gaugeTransform u U) p = u p.origin * plaquetteHolonomy U p * (u p.origin)⁻¹ :=
  pathHolonomy_gaugeTransform_of_isGaugeMap U u hu p.boundaryBonds p.origin p.origin (boundaryBonds_isBondPathFromTo p)
end YangMills.Construction.PeriodicLattice
