import YangMills.Gibbs.Towers.TowersOfLattices
import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.CovariantAdjointsBySummationByParts
import YangMills.Lattice.Coordinates.LayerBondsCoarseSpacesAndAverages
namespace YangMills.Construction.GradLaplacianCommutation
open Set PeriodicLattice SeparatedSequences
theorem plaquette_finite {L m : ℕ} {j : ℤ} [Finite (Site L m j)] : Finite (Plaquette L m j) :=
  Finite.of_injective (fun p : Plaquette L m j => (p.origin, p.firstAxis, p.secondAxis)) (by
    rintro ⟨a, b, c, _⟩ ⟨a', b', c', _⟩ h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)
end YangMills.Construction.GradLaplacianCommutation
