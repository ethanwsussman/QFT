import YangMills.Response.Coordinates.WilsonWeightGaugeInvarianceProof
import YangMills.Gibbs.Coordinates.ObservableGeneratingFunctionAndConnectedFunctionsProof
import YangMills.Lattice.GaugeGroup.FiniteProductOfSpecialUnitary
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.CutoffMirrors.FieldSpaceAndFaceEnergies
open YangMills.Construction.Matrices
theorem relabelInvert_measurePreserving (hH : ComplexMatrix2.HaarInvarianceProperties) :
    RelabelInvertMeasurePreserving := by
  intro X X' _ _ σ s
  have hs (i : X') : (s i : ℤ) = 1 ∨ (s i : ℤ) = -1 := by
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  exact ⟨ComplexMatrix2.HaarRelabel.relabelInvert_homeomorph σ _ hs,
    ComplexMatrix2.HaarRelabel.map_haarPi_relabelInvert hH σ _ hs⟩
open PeriodicLattice in
theorem holds (hC : SiteAndPlaquetteCounts) (hH : ComplexMatrix2.HaarInvarianceProperties) : Statement := by
  refine ⟨relabelInvert_measurePreserving hH, fun s β _ => ?_⟩
  have hL : 1 < s.L := lt_of_lt_of_le (by norm_num) s.isAdmissible.2
  have hw := WilsonWeightGaugeInvariance.statement_holds s.L s.m s.K β hL s.m.pos s.K.pos
  refine ⟨hw.probability, hw.supported, fun f => ?_⟩; have hL0 : 0 < s.L := by omega
  have hK : 0 < ((s.m : ℕ) : ℤ) + ((s.K : ℕ) : ℤ) := by positivity [s.m.pos, s.K.pos]
  obtain ⟨_, hcard, hcompact⟩ := hC s.L s.m ((s.K : ℕ) : ℤ) hL0 (by omega)
  have : Finite (Bond s.L s.m ((s.K : ℕ) : ℤ)) := Counting.bond_finite hL0 (by omega)
  have : Finite (Plaquette s.L s.m ((s.K : ℕ) : ℤ)) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  letI := Fintype.ofFinite (Plaquette s.L s.m ((s.K : ℕ) : ℤ))
  have hc := TorusBound.ObservableCumulants.continuous_smearedObservable
    (L := s.L) (m := s.m) (j := ((s.K : ℕ) : ℤ)) f
  obtain ⟨C, hbound⟩ := (hcompact hL hK).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable.comp measurable_subtype_coe, C, fun U => hbound U.1 U.2⟩
end YangMills.Construction.ReflectionPositivity.CutoffMirrors.FieldSpaceAndFaceEnergies
end
