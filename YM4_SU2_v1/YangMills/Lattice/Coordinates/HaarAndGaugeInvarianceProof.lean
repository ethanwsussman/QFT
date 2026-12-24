import YangMills.Lattice.Coordinates.IntegralsOfTheWilsonMeasure
import YangMills.Lattice.StandingParameters
import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
open MeasureTheory Set
namespace YangMills.Construction
open Matrices
namespace PeriodicLattice.HaarWilsonInvarianceProof
theorem eq_haarProb_of_isMulLeftInvariant (μ : Measure ComplexMatrix2.specialUnitary)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : μ = ComplexMatrix2.haarProb :=
  ((Measure.haarMeasure_eq_iff ⊤ μ).mpr (by simp)).symm
theorem haarProb_isMulRightInvariant : ComplexMatrix2.haarProb.IsMulRightInvariant :=
  ⟨fun h => eq_haarProb_of_isMulLeftInvariant (ComplexMatrix2.haarProb.map (· * h))⟩
theorem haarProb_inv : ComplexMatrix2.haarProb.inv = ComplexMatrix2.haarProb := by
  have := haarProb_isMulRightInvariant
  suffices IsProbabilityMeasure ComplexMatrix2.haarProb.inv from eq_haarProb_of_isMulLeftInvariant _
  · unfold Measure.inv; infer_instance
variable {L m : ℕ} {j : ℤ}
theorem gaugeFieldOfPositive_mem (hnp : ∀ b : Bond L m j, b.IsPositivelyOriented → ¬ b.opposite.IsPositivelyOriented)
    (v : PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) :
    gaugeFieldOfPositive v ∈ compactGaugeFields L m j := by
  refine ⟨fun b _ => ?_, fun b _ => ?_⟩ <;> unfold gaugeFieldOfPositive
  · by_cases h : b.IsPositivelyOriented
    · rw [dif_pos h]; exact (v _).2
    · rw [dif_neg h, dif_pos (Bond.opposite_isPositivelyOriented h), ← coe_inv]
      exact (_ : ComplexMatrix2.specialUnitary).2
  · by_cases h : b.IsPositivelyOriented
    · have h' : b.opposite.opposite.IsPositivelyOriented := h
      rw [dif_neg (hnp b h), dif_pos h', dif_pos h]; rfl
    · have h' := Bond.opposite_isPositivelyOriented h
      rw [dif_pos h', dif_neg h, dif_pos h', ← coe_inv, ← coe_inv, inv_inv]
theorem gaugeFieldOfPositive_injective : Function.Injective (gaugeFieldOfPositive :
      (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) → Bond L m j → ComplexMatrix2) := fun ⦃v⦄ ⦃v'⦄ h => by
  funext b; have hb := congrFun h b.1
  simp only [gaugeFieldOfPositive, dif_pos b.2] at hb; exact Subtype.ext hb
theorem measurableEmbedding_gaugeFieldOfPositive : MeasurableEmbedding (gaugeFieldOfPositive :
      (PositivelyOrientedBond L m j → ComplexMatrix2.specialUnitary) → Bond L m j → ComplexMatrix2) :=
  (continuous_gaugeFieldOfPositive.isClosedEmbedding gaugeFieldOfPositive_injective).measurableEmbedding
theorem continuous_wilsonAction [Finite (Plaquette L m j)] :
    Continuous (wilsonAction : (Bond L m j → ComplexMatrix2) → ℝ) := by
  have := Fintype.ofFinite (Plaquette L m j)
  have hsum : (wilsonAction : (Bond L m j → ComplexMatrix2) → ℝ) =
      fun U => ∑ p, plaquetteCost U p := funext fun U => finsum_eq_sum_of_fintype _
  refine hsum.symm ▸ continuous_finsetSum _ fun p _ => ?_
  unfold plaquetteCost plaquetteHolonomy pathHolonomy Plaquette.boundaryBonds
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hb (b : Bond L m j) : Continuous fun U : Bond L m j → ComplexMatrix2 => U b := continuous_apply b
  exact continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
    (((hb _).matrix_mul ((hb _).matrix_mul ((hb _).matrix_mul (hb _)))).matrix_trace)))
end PeriodicLattice.HaarWilsonInvarianceProof
end YangMills.Construction
