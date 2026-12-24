import YangMills.Lattice.Coordinates.WilsonGibbsMeasure
namespace YangMills.Construction.PeriodicLattice
def SiteAndPlaquetteCounts : Prop := ∀ (L m : ℕ) (j : ℤ), 0 < L → -(m : ℤ) ≤ j →
    Nat.card (Site L m j) = (2 * L ^ ((m : ℤ) + j).toNat) ^ 4 ∧ Nat.card (Plaquette L m j) =
    6 * (2 * L ^ ((m : ℤ) + j).toNat) ^ 4 ∧ (1 < L → 0 < (m : ℤ) + j → IsCompact (compactGaugeFields L m j))
end YangMills.Construction.PeriodicLattice
