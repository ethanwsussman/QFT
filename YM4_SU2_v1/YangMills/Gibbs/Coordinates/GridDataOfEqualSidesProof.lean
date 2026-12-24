import YangMills.Gibbs.GridDataAtEveryExponentProofForm
namespace YangMills.Construction.EqualSideGrids
open EqualSideGridsAtEveryExponent
theorem statement_holds : Statement := fun s => by
  have hm (U : BoxTorus.GaugeConfig s.L ((s.K : ℕ) : ℤ) (sides s.L s.m)) :
      toBondField s.L s.m ((s.K : ℕ) : ℤ) U ∈ PeriodicLattice.compactGaugeFields s.L s.m ((s.K : ℕ) : ℤ) := by
    rw [← gaugeFieldOfPositive_restrict]
    have hL : 1 < s.L := by have := s.isAdmissible.2; omega
    exact PeriodicLattice.HaarWilsonInvarianceProof.gaugeFieldOfPositive_mem
      (fun _ => PeriodicLattice.Bond.opposite_not_isPositivelyOriented hL
        (by have := s.K.pos; omega)) _
  exact ⟨gaugeFields_correspond s.L s.m ((s.K : ℕ) : ℤ) hm, faceHolonomy_eq_plaquetteHolonomy s.L s.m ((s.K : ℕ) : ℤ) hm⟩
end YangMills.Construction.EqualSideGrids
