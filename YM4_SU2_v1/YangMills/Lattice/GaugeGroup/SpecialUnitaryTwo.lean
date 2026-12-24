import YangMills.Lattice.GaugeGroup.DeterminantDerivative
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace YangMills.Construction.Matrices
abbrev ComplexMatrix2 : Type := Matrix (Fin 2) (Fin 2) ℂ
namespace ComplexMatrix2
abbrev fullTrace (X : ComplexMatrix2) : ℂ := Matrix.trace X
abbrev halfTrace (X : ComplexMatrix2) : ℂ := (1 / 2 : ℂ) * fullTrace X
abbrev operatorNorm (X : ComplexMatrix2) : ℝ := ‖X‖
abbrev specialUnitary : Submonoid ComplexMatrix2 := Matrix.specialUnitaryGroup (Fin 2) ℂ
instance : CompleteSpace ComplexMatrix2 := FiniteDimensional.complete ℂ ComplexMatrix2
instance secondCountableMatrix : SecondCountableTopology ComplexMatrix2 :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
instance secondCountableSpecialUnitary : SecondCountableTopology specialUnitary :=
  TopologicalSpace.Subtype.secondCountableTopology _

theorem quaternion_entries_of_mem_specialUnitary {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : g 1 1 = star (g 0 0) ∧ g 1 0 = -star (g 0 1) := by
  have hu : g * star g = 1 := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 hg).1
  have hd : g.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hg).2
  have hadj : Matrix.adjugate g = star g := by
    calc Matrix.adjugate g = Matrix.adjugate g * (g * star g) := by rw [hu, mul_one]
      _ = star g := by rw [← mul_assoc, Matrix.adjugate_mul, hd]; simp
  have h00 := congrFun (congrFun hadj 0) 0
  have h10 := congrFun (congrFun hadj 1) 0
  simp only [Matrix.adjugate_fin_two, Matrix.star_apply] at h00 h10; simp at h00 h10
  refine ⟨h00, ?_⟩; rw [← neg_eq_iff_eq_neg]; simpa using h10

theorem fullTrace_eq_two_re {g : ComplexMatrix2} (hg : g ∈ specialUnitary) :
    fullTrace g = ((2 * (g 0 0).re : ℝ) : ℂ) := by
  rw [fullTrace, Matrix.trace_fin_two, (quaternion_entries_of_mem_specialUnitary hg).1,
    Complex.star_def, Complex.add_conj]

theorem fullTrace_re_mem_Icc {g : ComplexMatrix2} (hg : g ∈ specialUnitary) : (fullTrace g).re ∈ Icc (-2 : ℝ) 2 := by
  have h := entry_norm_bound_of_unitary (Matrix.specialUnitaryGroup_le_unitaryGroup hg) 0 0
  rw [fullTrace_eq_two_re hg, Complex.ofReal_re]
  exact abs_le.mp (by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
                      exact mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans h))

theorem traceEnergy_mem_Icc {g : ComplexMatrix2} (hg : g ∈ specialUnitary) :
    1 - (1 / 2) * (fullTrace g).re ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨hl, hu⟩ := fullTrace_re_mem_Icc hg
  constructor <;> linarith

section
variable {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1))
include hM
theorem det_quaternionMatrix : M.det = ((Complex.normSq (M 0 0) + Complex.normSq (M 0 1) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hM; rw [Matrix.det_fin_two, h1, h2]
  simp only [Complex.star_def, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]; ring

theorem det_quaternionMatrix_mem_slitPlane (h : M.det ≠ 0) : M.det ∈ Complex.slitPlane := by
  rw [det_quaternionMatrix hM] at h ⊢
  have hnn : 0 ≤ Complex.normSq (M 0 0) + Complex.normSq (M 0 1) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hne : Complex.normSq (M 0 0) + Complex.normSq (M 0 1) ≠ 0 := fun h0 => by exact h (by rw [h0]; simp)
  exact Complex.ofReal_mem_slitPlane.2 (lt_of_le_of_ne hnn hne.symm)

theorem normalize_quaternionMatrix_mem_specialUnitary (h : M.det ≠ 0) :
    (M.det ^ (1 / 2 : ℂ))⁻¹ • M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hdet := det_quaternionMatrix hM
  obtain ⟨h1, h2⟩ := hM
  set D : ℝ := Complex.normSq (M 0 0) + Complex.normSq (M 0 1) with hD
  have hDp : 0 < D := by
    have hp : 0 ≤ D := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    refine lt_of_le_of_ne hp fun h0 => h ?_; rw [hdet, ← h0]; simp
  have hr : M.det ^ (1 / 2 : ℂ) = ((Real.sqrt D : ℝ) : ℂ) := by
    rw [hdet, Real.sqrt_eq_rpow, Complex.ofReal_cpow hDp.le]; simp
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDp.le
  have hs0 : (Real.sqrt D) ≠ 0 := (Real.sqrt_pos.2 hDp).ne'
  have hsc : ((Real.sqrt D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs0
  have hsq : ((Real.sqrt D : ℝ) : ℂ) * ((Real.sqrt D : ℝ) : ℂ) = (D : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, hs]
  rw [hr]
  have hMs : M * star M = (D : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h1, h2, hD,
        Complex.normSq_eq_conj_mul_self] <;> ring
  refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hMs, smul_smul, smul_smul]
    have hx : (((Real.sqrt D : ℝ) : ℂ))⁻¹ * (star (((Real.sqrt D : ℝ) : ℂ))⁻¹ * (D : ℂ)) = 1 := by
      rw [← hsq]; simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]; field_simp
    rw [← mul_assoc] at hx; rw [hx, one_smul]
  · rw [Matrix.det_smul, hdet]; simp only [Fintype.card_fin]
    rw [inv_pow, pow_two, hsq]; have : (D : ℂ) ≠ 0 := by exact_mod_cast hDp.ne'
    field_simp

end
def unitDeterminant : Set ComplexMatrix2 := {X | X.det = 1}
def hermitianTraceless : Submodule ℝ ComplexMatrix2 where
  carrier := {A | A = A.conjTranspose ∧ fullTrace A = 0}
  add_mem' := by
    rintro A B ⟨hA, tA⟩ ⟨hB, tB⟩
    exact ⟨by rw [Matrix.conjTranspose_add, ← hA, ← hB], by simp [fullTrace, Matrix.trace_add, tA, tB]⟩
  zero_mem' := by simp [fullTrace]
  smul_mem' := by
    rintro c A ⟨hA, tA⟩; refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, ← hA]; simp
    · simp only [fullTrace] at tA ⊢; rw [Matrix.trace_smul, tA, smul_zero]
def traceless : Submodule ℂ ComplexMatrix2 where
  carrier := {A | fullTrace A = 0}
  add_mem' := by
    intro A B tA tB
    simp only [mem_ofPred_eq, fullTrace] at tA tB ⊢; rw [Matrix.trace_add, tA, tB, add_zero]
  zero_mem' := by simp [fullTrace]
  smul_mem' := by
    intro c A tA
    simp only [mem_ofPred_eq, fullTrace] at tA ⊢; rw [Matrix.trace_smul, tA, smul_zero]
def conjugateBy (V A : ComplexMatrix2) : ComplexMatrix2 := V * A * V⁻¹
abbrev matExp (Z : ComplexMatrix2) : ComplexMatrix2 := NormedSpace.exp Z
theorem inv_matExp (Z : ComplexMatrix2) : (matExp Z)⁻¹ = matExp (-Z) := (Matrix.exp_neg Z).symm
theorem det_matExp_eq_exp_fullTrace (Z : ComplexMatrix2) : (matExp Z).det = Complex.exp (fullTrace Z) :=
  Determinant.det_exp_eq_exp_trace Z
instance : ContinuousInv specialUnitary where
  continuous_inv := by
    suffices h : Continuous fun U : specialUnitary => star (U : ComplexMatrix2) from h.subtype_mk fun U => (U⁻¹).2
    · exact (Continuous.matrix_conjTranspose continuous_subtype_val)
instance : IsTopologicalGroup specialUnitary where
instance : MeasurableSpace specialUnitary := borel specialUnitary
instance : BorelSpace specialUnitary := ⟨rfl⟩
def haarProb : Measure specialUnitary := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure haarProb := ⟨Measure.haarMeasure_self⟩
instance : haarProb.IsHaarMeasure := by unfold haarProb; infer_instance
instance haarProb_regular : haarProb.Regular := by unfold haarProb; infer_instance
def haarPi (ι : Type) [Countable ι] : Measure (ι → specialUnitary) := Measure.infinitePi fun _ => haarProb
instance probPi (I : Type) [Countable I] : IsProbabilityMeasure (haarPi I) := by unfold haarPi; infer_instance
section Gram
open scoped ComplexOrder

theorem trace_mul_conjTranspose_eq_ofReal (X : ComplexMatrix2) :
    Matrix.trace (X * X.conjTranspose) = ((∑ i, ∑ j, Complex.normSq (X i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

theorem halfTrace_mul_conjTranspose_eq_ofReal (X : ComplexMatrix2) :
    halfTrace (X * X.conjTranspose) = (((∑ i, ∑ j, Complex.normSq (X i j)) / 2 : ℝ) : ℂ) := by
  rw [halfTrace, fullTrace, trace_mul_conjTranspose_eq_ofReal]; push_cast; ring

theorem re_halfTrace_mul_conjTranspose_nonneg (X : ComplexMatrix2) : 0 ≤ (halfTrace (X * X.conjTranspose)).re := by
  rw [halfTrace_mul_conjTranspose_eq_ofReal, Complex.ofReal_re]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (by norm_num)

theorem eq_zero_of_re_halfTrace_mul_conjTranspose {X : ComplexMatrix2}
    (h : (halfTrace (X * X.conjTranspose)).re = 0) : X = 0 := by
  rw [halfTrace_mul_conjTranspose_eq_ofReal, Complex.ofReal_re] at h
  have hz : (∑ i, ∑ j, Complex.normSq (X i j)) = 0 := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [trace_mul_conjTranspose_eq_ofReal, hz, Complex.ofReal_zero]

end Gram

def LieElement : Type := hermitianTraceless
namespace LieElement
instance : AddCommGroup LieElement := inferInstanceAs (AddCommGroup hermitianTraceless)
instance : Module ℝ LieElement := inferInstanceAs (Module ℝ hermitianTraceless)
def toMatrix (Y : LieElement) : ComplexMatrix2 := Subtype.val (p := (· ∈ hermitianTraceless)) Y
@[instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ LieElement where
  inner A B := (halfTrace (A.toMatrix * B.toMatrix)).re
  conj_inner_symm A B := by simp only [conj_trivial, halfTrace, fullTrace]; rw [Matrix.trace_mul_comm]
  re_inner_nonneg A := by
    have e : A.toMatrix.conjTranspose = A.toMatrix := A.2.1.symm
    simpa only [e, RCLike.re_to_real] using re_halfTrace_mul_conjTranspose_nonneg A.toMatrix
  add_left A B C := by
    have : (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl
    simp only [this, add_mul, halfTrace, fullTrace, Matrix.trace_add, mul_add, Complex.add_re]
  smul_left A B c := by
    have : (c • A).toMatrix = c • A.toMatrix := rfl
    simp only [this, Matrix.smul_mul, halfTrace, fullTrace, Matrix.trace_smul, conj_trivial]
    simp [Complex.mul_re]; ring
  definite A h := by
    have e : A.toMatrix.conjTranspose = A.toMatrix := A.2.1.symm
    have hz : (halfTrace (A.toMatrix * A.toMatrix.conjTranspose)).re = 0 := by rwa [e]
    exact Subtype.ext (eq_zero_of_re_halfTrace_mul_conjTranspose hz)
instance : NormedAddCommGroup LieElement :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ LieElement _ _ _ innerProductCore
instance : InnerProductSpace ℝ LieElement := InnerProductSpace.ofCore innerProductCore.toCore
instance : FiniteDimensional ℝ LieElement := inferInstanceAs (FiniteDimensional ℝ hermitianTraceless)
instance : MeasurableSpace LieElement := borel LieElement
instance : BorelSpace LieElement := ⟨rfl⟩
end LieElement
end ComplexMatrix2
end YangMills.Construction.Matrices

namespace YangMills.Construction.SpinHarmonics
open YangMills.Construction.Matrices YangMills.Construction.Matrices.ComplexMatrix2
theorem det_matExp_of_trace_eq_zero {Z : ComplexMatrix2} (hz : fullTrace Z = 0) : (matExp Z).det = 1 := by
  rw [det_matExp_eq_exp_fullTrace, hz, Complex.exp_zero]
end YangMills.Construction.SpinHarmonics
