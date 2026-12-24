import YangMills.Response.Model.ConditionsOfTheMainStatement
import YangMills.Gibbs.Fields.CutoffLattice
import YangMills.Lattice.Coordinates.LatticeAsAProbabilitySpace
open Filter MeasureTheory Set
open YangMills.Construction.TestFunctions YangMills.Construction.TorusMetric
open scoped ContDiff

namespace YangMills.Construction.QuaternionicWilsonModel.TopLimitsRealNonzero
theorem log_inv_meshSize {L : ℕ} (hL : 0 < L) (K : ℕ) :
    Real.log (1 / PeriodicLattice.meshSize L (K : ℤ)) = K * Real.log L := by
  simp [PeriodicLattice.meshSize, Real.log_pow, zpow_neg]
end YangMills.Construction.QuaternionicWilsonModel.TopLimitsRealNonzero

namespace YangMills.Construction.NonGaussianLimits
open YangMills.Construction.TotalDensitySystem YangMills.Construction.TotalDensities YangMills.Construction.TorusLumps
open YangMills.Construction.TestSpaces (SepTupleOfCard SepTuple sepRestrict)
theorem disjoint_of_le_setDistR4 {A B : Set (Fin 4 → ℝ)} {d : ℝ} (hd : 0 < d)
    (h : ENNReal.ofReal d ≤ setDistR4 A B) : Disjoint A B := Set.disjoint_left.mpr fun a ha hb => by
  have hzero : setDistR4 A B ≤ ENNReal.ofReal (euclidNormVec (a - a)) := (iInf₂_le a ha).trans (iInf₂_le a hb)
  exact (ENNReal.ofReal_pos.mpr hd).not_ge (h.trans (by simpa [euclidNormVec] using hzero))
theorem dyadicRescale_mem {n : ℕ} (i : ℕ) (X : SepTupleOfCard n) :
    dyadicRescale i X.1 ∈ TestSpaces.disjointSupportTuples (Set.univ : Set (Fin 4 → ℝ)) n := by
  have h2 : (2 : ℝ) ^ i ≠ 0 := by positivity
  let e : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) := Homeomorph.smulOfNeZero ((2 : ℝ) ^ i) h2
  have he (k) : dyadicRescale i X.1 k = X.1 k ∘ e := rfl
  refine ⟨fun k => ⟨(X.2.1 k).1.comp (by fun_prop), ?_, Set.subset_univ _⟩, fun k l hkl => ?_⟩
  · rw [he]; exact (X.2.1 k).2.1.comp_homeomorph e
  · refine Set.disjoint_of_subset ?_ ?_ ((X.2.2 hkl).preimage e) <;> rw [he]
    · exact tsupport_comp_subset_preimage _ e.continuous
    · exact tsupport_comp_subset_preimage _ e.continuous
alias log_inv_meshSize := _root_.YangMills.Construction.QuaternionicWilsonModel.TopLimitsRealNonzero.log_inv_meshSize
end YangMills.Construction.NonGaussianLimits
