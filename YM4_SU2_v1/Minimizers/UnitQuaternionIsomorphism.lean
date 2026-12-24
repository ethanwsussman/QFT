import YangMills.Lattice.Kernel.QuaternionsAsMatrices
import YangMills.Minimizers.FieldsOnATorus
noncomputable section
open scoped Quaternion

namespace YangMills.Construction.UnitQuaternions
noncomputable abbrev quatMatrix := SoftAverages.quaternionToMatrix
theorem quatMatrix_star (q : ℍ[ℝ]) : quatMatrix (star q) = star (quatMatrix q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMatrix, SoftAverages.quaternionToMatrix]
theorem det_quatMatrix (q : ℍ[ℝ]) : (quatMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  apply Complex.ext <;> simp [quatMatrix, SoftAverages.quaternionToMatrix, pow_two] <;> ring
theorem quatMatrix_mem_specialUnitary (u : BlockAverages.UnitQuaternion) :
    quatMatrix (u : ℍ[ℝ]) ∈ Matrices.ComplexMatrix2.specialUnitary := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ← quatMatrix_star,
    det_quatMatrix, Quaternion.normSq_eq_norm_mul_self, CStarRing.norm_coe_unitary u, one_mul,
    quatMatrix, ← SoftAverages.quaternionToMatrix_mul, (Unitary.mem_iff.mp u.2).2, SoftAverages.quaternionToMatrix_one]
  simp
noncomputable def toSpecialUnitaryHom : BlockAverages.UnitQuaternion →* Matrices.ComplexMatrix2.specialUnitary where
  toFun u := ⟨quatMatrix (u : ℍ[ℝ]), quatMatrix_mem_specialUnitary u⟩
  map_one' := Subtype.ext SoftAverages.quaternionToMatrix_one
  map_mul' _ _ := Subtype.ext (SoftAverages.quaternionToMatrix_mul _ _)
theorem toSpecialUnitaryHom_surjective : Function.Surjective toSpecialUnitaryHom := by
  rintro ⟨A, hA⟩; have hD : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hA).2
  obtain ⟨c11, c10⟩ := Matrices.ComplexMatrix2.quaternion_entries_of_mem_specialUnitary hA
  let q : ℍ[ℝ] := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  have hM : quatMatrix q = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [q, quatMatrix, SoftAverages.quaternionToMatrix, c10, c11]
  suffices hn : Quaternion.normSq q = 1 from ⟨⟨_, mem_unitary_of_normSq_eq_one _ hn⟩, Subtype.ext hM⟩
  have := det_quatMatrix q; rw [hM, hD] at this; exact_mod_cast this.symm
end YangMills.Construction.UnitQuaternions

namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages SoftAverages Matrices
alias quaternionToMatrix_star := UnitQuaternions.quatMatrix_star
alias det_quaternionToMatrix := UnitQuaternions.det_quatMatrix
alias quaternionToMatrix_mem_specialUnitary := UnitQuaternions.quatMatrix_mem_specialUnitary
theorem quaternionToMatrix_injective : Function.Injective quaternionToMatrix := quaternionToMatrixRingHom.injective
abbrev unitQuaternionToSpecialUnitary := UnitQuaternions.toSpecialUnitaryHom
theorem unitQuaternionToSpecialUnitary_bijective : Function.Bijective unitQuaternionToSpecialUnitary :=
  ⟨fun _ _ h => Subtype.ext (quaternionToMatrix_injective (congrArg Subtype.val h)),
    UnitQuaternions.toSpecialUnitaryHom_surjective⟩
def unitQuaternionEquivSpecialUnitary : UnitQuaternion ≃ₜ* ComplexMatrix2.specialUnitary :=
  let e := MulEquiv.ofBijective unitQuaternionToSpecialUnitary unitQuaternionToSpecialUnitary_bijective
  have hc : Continuous e := by
    refine Continuous.subtype_mk (continuous_quaternionToMatrix.comp continuous_subtype_val) _
  { e with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).symm.continuous }
theorem coe_unitQuaternionEquivSpecialUnitary (u : UnitQuaternion) :
    ((unitQuaternionEquivSpecialUnitary u : ComplexMatrix2.specialUnitary) : ComplexMatrix2) =
      quaternionToMatrix (u : ℍ[ℝ]) := rfl
open MeasureTheory TorusFields MeasureTheory.Measure
open scoped Matrix.Norms.L2Operator
namespace UnitQuaternionMatrices
private theorem map_haarUnit : haarUnit.map unitQuaternionEquivSpecialUnitary = ComplexMatrix2.haarProb := by
  have : (haarUnit.map unitQuaternionEquivSpecialUnitary).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map haarUnit unitQuaternionEquivSpecialUnitary
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
private theorem fullTrace_quaternionToMatrix (q : ℍ[ℝ]) :
    ComplexMatrix2.fullTrace (quaternionToMatrix q) = ((2 * q.re : ℝ) : ℂ) := by
  simp [ComplexMatrix2.fullTrace, Matrix.trace_fin_two, quaternionToMatrix] <;> ring
private theorem star_mul_quaternionToMatrix (q : ℍ[ℝ]) : star (quaternionToMatrix q) * quaternionToMatrix q =
      ((Quaternion.normSq q : ℝ) : ℂ) • (1 : ComplexMatrix2) := by
  rw [← quaternionToMatrix_star, ← quaternionToMatrix_mul, Quaternion.star_mul_self]; ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix]
private theorem operatorNorm_quaternionToMatrix (q : ℍ[ℝ]) :
    ComplexMatrix2.operatorNorm (quaternionToMatrix q) = ‖q‖ := by
  have h := CStarRing.norm_star_mul_self (x := quaternionToMatrix q)
  rw [star_mul_quaternionToMatrix, norm_smul, norm_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Quaternion.normSq_nonneg), Quaternion.normSq_eq_norm_mul_self] at h
  exact (mul_self_inj_of_nonneg (norm_nonneg _) (norm_nonneg _)).mp h.symm
end UnitQuaternionMatrices
open UnitQuaternionMatrices in
theorem unitQuaternionHaarTraceNorm_holds : haarUnit.map unitQuaternionEquivSpecialUnitary = ComplexMatrix2.haarProb ∧
      (∀ u : BlockAverages.UnitQuaternion,
        (u : ℍ[ℝ]).re = (1 / 2) * (ComplexMatrix2.fullTrace (unitQuaternionEquivSpecialUnitary u : ComplexMatrix2)).re ∧
          (ComplexMatrix2.fullTrace (unitQuaternionEquivSpecialUnitary u : ComplexMatrix2)).im = 0) ∧
      ∀ q : ℍ[ℝ], ComplexMatrix2.operatorNorm (quaternionToMatrix q) = ‖q‖ := by
  refine ⟨map_haarUnit, fun v => ?_, operatorNorm_quaternionToMatrix⟩
  rw [coe_unitQuaternionEquivSpecialUnitary, fullTrace_quaternionToMatrix]; constructor
  · simp
  · exact Complex.ofReal_im _
end YangMills.Construction.ClusterExpansionOfAStep
