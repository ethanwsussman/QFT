import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Fields.GaugeFieldsAndStates
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
open Set Function

namespace YangMills.Construction.TorusLifts
noncomputable def projectPlaquette (L m : ℕ) (j : ℤ) (p : InfiniteLattice.ElementaryPlaquette (PeriodicLattice.meshSize L j)) :
    PeriodicLattice.Plaquette L m j :=
  ⟨InfiniteLattice.projectPoint L m j p.corner, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
def ProjectionSurjectivity : Prop := ∀ s : Conventions.StandingParameters, Surjective
    (InfiniteLattice.projectLink s.L s.m ((s.K : ℕ) : ℤ)) ∧ Surjective (projectPlaquette s.L s.m ((s.K : ℕ) : ℤ))

theorem projectionSurjectivity : ProjectionSurjectivity := fun s => by
  refine ⟨InfiniteLattice.PeriodicFieldDescent.exists_projectLink_eq, fun q => ?_⟩
  obtain ⟨z, hz⟩ := InfiniteLattice.TorusCovering.exists_projectPoint_eq q.origin
  exact ⟨⟨z, q.firstAxis, q.secondAxis, q.firstAxis_lt_secondAxis⟩, PeriodicLattice.Plaquette.ext hz rfl rfl⟩
end YangMills.Construction.TorusLifts
