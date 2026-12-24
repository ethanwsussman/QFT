import YangMills.Gibbs.Towers.WilsonActionOnTowers
open MeasureTheory Set YangMills.Construction.Matrices
namespace YangMills.Construction.PeriodicLattice.BlockAverageBorel
variable {L m K k : ℕ}
theorem _root_.YangMills.SharedProofs.pathHolonomy_mem {j : ℤ} {U : Bond L m j → ComplexMatrix2}
    (hU : U ∈ compactGaugeFields L m j) (Γ : List (Bond L m j)) : pathHolonomy U Γ ∈ ComplexMatrix2.specialUnitary :=
  pathHolonomy_mem_submonoid Matrices.ComplexMatrix2.specialUnitary (fun b _ => hU.1 b (mem_univ b))
end YangMills.Construction.PeriodicLattice.BlockAverageBorel
