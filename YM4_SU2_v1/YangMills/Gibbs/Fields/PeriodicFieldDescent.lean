import YangMills.Gibbs.Fields.CylinderKernels
import YangMills.Gibbs.Fields.CutoffLattice
import YangMills.Gibbs.Coordinates.BondsOfTheTorusLatticeAndThePeriodicExtension
open Set

namespace YangMills.Construction.InfiniteLattice.TorusCovering
section Points
variable {L m : ℕ}
theorem torusProj_add (x y : InfiniteLattice.AmbientSpace) :
    TorusMetric.torusProj (PeriodicLattice.torusSide L m) (x + y) =
      TorusMetric.torusProj (PeriodicLattice.torusSide L m) x +
        TorusMetric.torusProj (PeriodicLattice.torusSide L m) y :=
  funext fun μ => by simp [TorusMetric.torusProj]
end Points
section Sites
variable {L m : ℕ} {j : ℤ}
theorem projectPoint_add (x y : InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L j)) :
    InfiniteLattice.projectPoint L m j (x + y) = InfiniteLattice.projectPoint L m j x +
    InfiniteLattice.projectPoint L m j y := Subtype.ext (torusProj_add _ _)
theorem projectPoint_eq_iff (x x' : InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L j)) :
    InfiniteLattice.projectPoint L m j x = InfiniteLattice.projectPoint L m j x' ↔
    (x : InfiniteLattice.AmbientSpace) - (x' : InfiniteLattice.AmbientSpace) ∈ InfiniteLattice.latticeSubgroup
    (PeriodicLattice.torusSide L m) := Subtype.ext_iff.trans (InfiniteLattice.torusProj_eq_iff_sub_mem _ _ _)
theorem projectLink_forwardFrom (x : InfiniteLattice.LatticePoint (PeriodicLattice.meshSize L j)) (κ : Fin 4) :
    InfiniteLattice.projectLink L m j (InfiniteLattice.Link.forwardFrom x κ) =
      PeriodicLattice.Bond.forwardFrom (InfiniteLattice.projectPoint L m j x) κ :=
  PeriodicLattice.Bond.ext rfl (by
    show InfiniteLattice.projectPoint L m j (x + InfiniteLattice.axisStep _ κ) =
      InfiniteLattice.projectPoint L m j x + PeriodicLattice.unitStep L m j κ
    rw [projectPoint_add, InfiniteLattice.projectPoint_axisStep])
end Sites
end YangMills.Construction.InfiniteLattice.TorusCovering

namespace YangMills.Construction.InfiniteLattice.PeriodicFieldDescent
open PeriodicLattice (meshSize torusSide CompactGaugeField)
variable {L m : ℕ} {j : ℤ}
private theorem norm_link_step {a : ℝ} (ha : 0 ≤ a) (b : Link a) :
    ‖((b.terminal - b.initial : LatticePoint a) : AmbientSpace)‖ = a := by
  obtain ⟨μ, h | h⟩ := b.isAdjacent <;> rw [h] <;>
    simp [axisStep, Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg ha]
theorem abs_terminal_sub_initial_le {a : ℝ} (ha : 0 ≤ a) (b : Link a) (ν : Fin 4) :
    |(b.terminal : AmbientSpace) ν - (b.initial : AmbientSpace) ν| ≤ a :=
  (norm_le_pi_norm ((b.terminal - b.initial : LatticePoint a) : AmbientSpace) ν).trans_eq (norm_link_step ha b)
theorem exists_shift_linkMap_eq (ha : 0 ≤ meshSize L j) (hs : 2 * meshSize L j < torusSide L m)
    {b b' : Link (meshSize L j)} (h : projectLink L m j b = projectLink L m j b') : ∃ v : LatticePoint (meshSize L j),
    (∃ n : Fin 4 → ℤ, ∀ μ, (v : AmbientSpace) μ = (n μ : ℝ) * torusSide L m) ∧ (shift v).linkMap b = b' := by
  have ht : projectPoint L m j b.initial = projectPoint L m j b'.initial := congrArg PeriodicLattice.Bond.source h
  have hh : projectPoint L m j b.terminal = projectPoint L m j b'.terminal := congrArg PeriodicLattice.Bond.target h
  refine ⟨b'.initial - b.initial, (TorusCovering.projectPoint_eq_iff _ _).mp ht.symm, ?_⟩
  have hd : projectPoint L m j (b'.terminal - b'.initial) = projectPoint L m j (b.terminal - b.initial) := by
    rw [projectPoint_sub, projectPoint_sub, ht, hh]
  obtain ⟨n, hn⟩ := (TorusCovering.projectPoint_eq_iff _ _).mp hd
  have he : b'.terminal - b'.initial = b.terminal - b.initial := by
    apply Subtype.ext; apply sub_eq_zero.mp; by_contra hne
    have hbig := TorusMetric.le_norm_of_intPeriod hn (TorusMetric.periodCoefficients_ne_zero hn hne)
    apply hs.not_ge
    exact (hbig.trans (norm_sub_le _ _)).trans_eq (by
      rw [norm_link_step ha b', norm_link_step ha b, two_mul])
  refine Link.ext (add_sub_cancel b.initial b'.initial) ?_
  change b.terminal + (b'.initial - b.initial) = b'.terminal
  rw [sub_eq_iff_eq_add.mp he]; abel
end YangMills.Construction.InfiniteLattice.PeriodicFieldDescent
