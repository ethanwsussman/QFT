import YangMills.Lattice.Coordinates.GaugeFieldSpacesAndRealAnalyticMaps
import YangMills.Lattice.Kernel.MeanInTheComplexGroup
namespace YangMills.Construction.PeriodicLattice.BlockPaths
def ForAverages : Prop := ∀ L m K : ℕ, Odd L → 13 ≤ L → 0 < m → ∀ n : ℕ, n < K → (∀ y : SiteAtLevel L m K (n + 1),
      (sitesInBlock (levelDepth K n) y).ncard = L ^ 4 ∧ ∀ x ∈ sitesInBlock (levelDepth K n) y,
        (∀ σ : Equiv.Perm (Fin 4), (orderedContour y x σ).length ≤ 2 * (L - 1)) ∧ ContourCoordinates y x) ∧
    ∀ c : BondAtLevel L m K (n + 1), c.IsPositivelyOriented →
      ∀ x ∈ sitesInBlock (levelDepth K n) c.source, shiftAcross c x ∈ sitesInBlock (levelDepth K n) c.target ∧
        IsBondPathFromTo (crossingPath c x) x (shiftAcross c x) ∧ (crossingPath c x).length = L

theorem block_count (hb : ForAverages) {L m K j : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (hm : 0 < m)
    (hj : j < K) (y : SiteAtLevel L m K (j + 1)) :
    (sitesInBlock (levelDepth K j) y).Finite ∧ (sitesInBlock (levelDepth K j) y).ncard = L ^ 4 := by
  have hc := ((hb L m K hL.1 hL.2 hm j hj).1 y).1
  exact ⟨Set.finite_of_ncard_pos (hc.symm ▸ pow_pos hL.pos 4), hc⟩
end YangMills.Construction.PeriodicLattice.BlockPaths

namespace YangMills.Construction.PeriodicLattice
variable {L m : ℕ}
theorem _root_.YangMills.SharedProofs.coe_toSublattice (hL : 0 < L) {j j' : ℤ} (hj : j ≤ j') (y : Site L m j) :
    ((y.toSublattice j' : Site L m j') : FourTorus L m) = y :=
  Classical.epsilon_spec (p := fun x : Site L m j' => (x : FourTorus L m) = y) ⟨⟨y, sublattice_mono hL m hj y.2⟩, rfl⟩
open scoped Matrix.Norms.L2Operator
variable {j' : ℤ}
theorem _root_.YangMills.SharedProofs.pathHolonomy_trivial (γ : List (Bond L m j')) :
    pathHolonomy trivialGaugeField γ = 1 := by
  induction γ with
  | nil => rfl
  | cons b γ ih => simpa [pathHolonomy, trivialGaugeField] using ih
end YangMills.Construction.PeriodicLattice
