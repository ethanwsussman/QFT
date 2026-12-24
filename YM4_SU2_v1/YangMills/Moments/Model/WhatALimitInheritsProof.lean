import YangMills.Continuum.Limits.WhatPassesToTheLimitProof
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import YangMills.Continuum.CumulantsMomentsAndCentredMoments
import YangMills.Continuum.ConditionsUsedOfALimitAlongStates
import YangMills.Response.Model.WhatALimitInheritsForm
import YangMills.Response.IsometriesAreOrthogonalMotionsProof
open Filter MeasureTheory Set
namespace YangMills.Construction.SystemsWithFiveBounds.GibbsLimitInheritance
open InfiniteLattice (smearedEnergy smearedEnergyCumulant)
open InfiniteLattice.CutoffRepresentative (centredSmearedField)
/-- Shift invariance and the partition expansion reduce convergence of the
cumulant to convergence of the representative moment for each block. -/
theorem inheritanceTheorem_holds (hC : Cumulants.CumulantMomentRelations)
    (hM : SmearedObservablesWellDefined) : InheritanceTheorem := by
  intro L hL K ρ ν σ hρ h n hn X; let Y (j) (i : Fin n) := centredSmearedField (ν j) (X.1 i)
  have e : (fun j => InfiniteLattice.smearedEnergyCumulant (ρ j) X.1) = fun j =>
      ∑ π : SetPartition.PartitionsFin n, (-1 : ℂ) ^ (SetPartition.blockCount π - 1) *
        ((SetPartition.blockCount π - 1).factorial : ℂ) *
          ∏ J ∈ π.parts, Cumulants.finsetMoment (ρ j) (Y j) J := funext fun j => by
    have := hρ j
    let Z (i : Fin n) := fun U => smearedEnergy (X.1 i) (U : CutoffLattice.FieldsAt L (K j))
    have hb (i) : Probability.IsBoundedRealRV (Z i) := by
      obtain ⟨hc,hs,-⟩ := X.2.1 i
      exact hM _ (CutoffLattice.spacingAt_pos hL (K j)) (X.1 i)
        ⟨hc.continuous.measurable, hs.exists_bound_of_continuous hc.continuous, hs⟩
    have heq : Y j = Cumulants.shiftTuple Z (fun i => -∫ U, Z i U ∂ν j) := by funext i U; exact sub_eq_add_neg _ _
    have hshift : Cumulants.mixedCumulant (ρ j) (Y j) = smearedEnergyCumulant (ρ j) X.1 := by
      rw [heq]; exact (hC _ (ρ j) n Z hb).2.2.1 n Z _ hn hb
    exact hshift.symm.trans ((hC _ (ρ j) n (Y j) (fun i => (hb i).sub_const (∫ U, Z i U ∂ν j))).2.2.2.2.2 (by omega))
  rw [e, LimitTheorem.connectedFn, TestSpaces.cumulant_eq_sum_partitions]; push_cast
  refine tendsto_finsetSum _ fun π _ => (tendsto_finsetProd _ fun J hJ => ?_).const_mul _
  refine (h ⟨J.card, TestSpaces.sepRestrict X J⟩).ofReal.congr fun j => ?_
  rw [Cumulants.finsetMoment, ite_eq_right (π.nonempty_of_mem_parts hJ).ne_empty,
    Probability.complexExpectation, integral_complex_ofReal]
  refine congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun U => ?_))
  exact LimitSpaces.Ambient.LimitPassage.prod_comp_orderEmbOfFin J (fun i => Y j i U)
end YangMills.Construction.SystemsWithFiveBounds.GibbsLimitInheritance
