import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Gibbs.Coordinates.EuclideanIsometries
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
import YangMills.Lattice.Coordinates.ToriLatticesNormsAndFunctionsOfFinitelyManyVariables
open MeasureTheory Set
namespace YangMills.Construction
namespace PeriodicLattice
variable {L m : ℕ} {j : ℤ}
namespace CompactGaugeField
theorem linkValue_opposite (U : CompactGaugeField L m j) (b : Bond L m j) :
    U.linkValue b.opposite = (U.linkValue b)⁻¹ :=
  Subtype.ext (by
    rw [InfiniteLattice.specialUnitary_coe_inv]
    exact U.2.2 b (mem_univ b))
end CompactGaugeField
theorem isClosed_compactGaugeFields (L m : ℕ) (j : ℤ) : IsClosed (compactGaugeFields L m j) := by
  have hG : IsClosed (compactGaugeGroup : Set Matrices.ComplexMatrix2) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace Matrices.ComplexMatrix2.specialUnitary)).isClosed
  have hinv : ∀ A ∈ compactGaugeGroup, A⁻¹ = star A := fun A hA =>
    Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup hA))
  have hset : compactGaugeFields L m j =
      ⋂ b : Bond L m j, {U | U b ∈ compactGaugeGroup} ∩ {U | U b.opposite = star (U b)} := by
    ext U
    simp only [compactGaugeFields, IsGaugeField, mem_ofPred_eq, mem_univ, forall_const, mem_iInter, mem_inter_iff]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨h₁, h₂⟩ b; exact ⟨h₁ b, (h₂ b).trans (hinv _ (h₁ b))⟩
    · exact ⟨fun b => (h b).1, fun b => (h b).2.trans (hinv _ (h b).1).symm⟩
  rw [hset]
  exact isClosed_iInter fun b =>
    (hG.preimage (continuous_apply b)).inter
      (isClosed_eq (continuous_apply _) (continuous_star.comp (continuous_apply b)))
end PeriodicLattice
namespace InfiniteLattice
open PeriodicLattice (CompactGaugeField)
variable {L m : ℕ} {j : ℤ}
noncomputable def liftCompactField (U : CompactGaugeField L m j) : GaugeField (PeriodicLattice.meshSize L j) :=
  liftField L m j U.1
theorem liftField_apply_of_mem {U : PeriodicLattice.Bond L m j → Matrices.ComplexMatrix2}
    (hU : U ∈ PeriodicLattice.compactGaugeFields L m j) (b : Link (PeriodicLattice.meshSize L j)) :
    (liftField L m j U b : Matrices.ComplexMatrix2) = U (projectLink L m j b) := by erw [liftField, dif_pos hU]
theorem liftCompactField_apply (U : CompactGaugeField L m j) (b : Link (PeriodicLattice.meshSize L j)) :
    liftCompactField U b = U.linkValue (projectLink L m j b) := Subtype.ext (liftField_apply_of_mem U.2 b)
theorem measurable_liftField (L m : ℕ) (j : ℤ) : Measurable (liftField L m j) := by
  refine measurable_of_restrict_of_restrict_compl
    (PeriodicLattice.isClosed_compactGaugeFields L m j).measurableSet ?_ ?_
  · suffices hc : Continuous fun U : PeriodicLattice.compactGaugeFields L m j =>
        liftField L m j U.1 from hc.measurable
    refine GaugeField.continuous_of_links fun b => ?_
    have h : (fun U : PeriodicLattice.compactGaugeFields L m j => liftField L m j U.1 b) =
        fun U => ⟨U.1 (projectLink L m j b), U.2.1 _ (mem_univ _)⟩ :=
      funext fun U => Subtype.ext (liftField_apply_of_mem U.2 b)
    rw [h]; exact Continuous.subtype_mk ((continuous_apply _).comp continuous_subtype_val) _
  · have h : (fun U : ((PeriodicLattice.compactGaugeFields L m j)ᶜ : Set _) => liftField L m j U.1) =
        fun _ => trivialField (PeriodicLattice.meshSize L j) :=
      funext fun U => by
        erw [trivialField, liftField, dif_neg (show U.1 ∉ PeriodicLattice.compactGaugeFields L m j from U.2)]
    change Measurable (fun U : ((PeriodicLattice.compactGaugeFields L m j)ᶜ : Set _) => liftField L m j U.1)
    rw [h]; exact measurable_const
end InfiniteLattice
end YangMills.Construction
