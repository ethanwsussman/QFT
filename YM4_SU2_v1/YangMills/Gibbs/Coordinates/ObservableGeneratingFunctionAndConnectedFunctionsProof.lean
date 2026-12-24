import YangMills.Lattice.Analysis.BoundedRealRandomVariable
import YangMills.Gibbs.GridDataAtEveryExponentProofForm
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.TorusBound.ObservableCumulants
open YangMills.Construction.PeriodicLattice
-- Plaquette Sums
variable {L m : ℕ} {j : ℤ}
variable [Fintype (Plaquette L m j)]
theorem smearedObservable_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (w : FourTorus L m → E) (U : Bond L m j → Matrices.ComplexMatrix2) :
    smearedObservable w U = ∑ p : Plaquette L m j, plaquetteCost U p • w p.barycenter := finsum_eq_sum_of_fintype _
theorem continuous_smearedObservable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (w : FourTorus L m → E) :
    Continuous fun U : Bond L m j → Matrices.ComplexMatrix2 => smearedObservable w U := by
  simp only [smearedObservable_eq_sum]
  exact continuous_finsetSum _ fun p _ => (EqualSideGridsAtEveryExponent.continuous_plaquetteCost p).smul continuous_const
end YangMills.Construction.TorusBound.ObservableCumulants
end
