import YangMills.Lattice.GaugeGroup.UnitaryLogarithmClosedFormProof

/-! Traceless Hermitian matrices square to scalar matrices. Diagonalization
therefore gives a closed formula for the two-colour probe. -/
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.Matrices.ComplexMatrix2
private theorem mul_self_of_fullTrace_eq_zero (A : ComplexMatrix2) (h : fullTrace A = 0) :
    A * A = (-A.det) • (1 : ComplexMatrix2) := by
  have h₁ : A 1 1 = -A 0 0 := by
    have h₂ : A 0 0 + A 1 1 = 0 := by simpa [fullTrace, Matrix.trace_fin_two] using h
    linear_combination h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, h₁] <;> ring
open scoped ComplexOrder in
theorem mul_self_eq_norm_sq_smul (Y : ComplexMatrix2) (hY : Y ∈ hermitianTraceless) :
    Y * Y = ((‖Y‖ : ℂ) ^ 2) • (1 : ComplexMatrix2) := by
  obtain ⟨hh, ht⟩ := hY
  have hm := mul_self_of_fullTrace_eq_zero Y ht
  -- The scalar in Y*Y is nonnegative since it is a diagonal entry of YᴴY.
  have hd : 0 ≤ -Y.det := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self Y).diag_nonneg (i := 0)
    simpa only [← hh, hm, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h
  have hn := CStarRing.norm_star_mul_self (x := Y)
  rw [Matrix.star_eq_conjTranspose, ← hh, hm, norm_smul, norm_one, mul_one, ← sq] at hn
  rw [hm, Complex.eq_coe_norm_of_nonneg hd, hn, Complex.ofReal_pow]
theorem matExp_I_smul (Y : ComplexMatrix2) (hY : Y ∈ hermitianTraceless) : matExp (Complex.I • Y) =
      (Real.cos ‖Y‖ : ℂ) • (1 : ComplexMatrix2) + (Complex.I * (Real.sinc ‖Y‖ : ℂ)) • Y := by
  obtain ⟨W, hW, l, hdiag, -⟩ := ExpSurjective.exists_unitary_diagonalization
    (A := Y) (show Y.IsHermitian from hY.1.symm)
  let φ := Unitary.conjStarAlgAut ℂ ComplexMatrix2 ⟨W, hW⟩
  let D := Matrix.diagonal fun i => (l i : ℂ)
  have hD : φ D = Y := hdiag.symm
  -- In an eigenbasis both eigenvalues square to the same scalar.
  have hsq : D * D = ((‖Y‖ : ℂ) ^ 2) • (1 : ComplexMatrix2) := by
    apply (show Function.Injective φ from φ.injective)
    rw [map_mul, map_smul, map_one, hD, mul_self_eq_norm_sq_smul Y hY]
  have hentry (i) : Complex.exp (Complex.I * (l i : ℂ)) =
      (Real.cos ‖Y‖ : ℂ) + Complex.I * (Real.sinc ‖Y‖ : ℂ) * (l i : ℂ) := by
    have hi := congrFun (congrFun hsq i) i
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sq] at hi
    have hl : l i ^ 2 = ‖Y‖ ^ 2 := by rw [sq, sq]; exact_mod_cast hi
    have htrig : Real.cos (l i) = Real.cos ‖Y‖ ∧ Real.sinc (l i) = Real.sinc ‖Y‖ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hl with h | h <;> simp [h]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← PeriodicLattice.ElementaryStepFacts.sinc_mul_self_eq_sin, htrig.1, htrig.2, Complex.ofReal_mul]
    ring
  suffices hexp : matExp (Complex.I • Y) = φ ((Real.cos ‖Y‖ : ℂ) • (1 : ComplexMatrix2) +
         (Complex.I * (Real.sinc ‖Y‖ : ℂ)) • D) by rw [hexp, map_add, map_smul, map_one, map_smul, hD]
  conv_lhs => rw [hdiag, ExpSurjective.I_smul_conj_diagonal, ExpSurjective.matExp_unitary_conj_diagonal hW]
  apply congrArg φ; ext i j
  by_cases h : i = j <;> simp [D, Matrix.diagonal, h, hentry]
end YangMills.Construction.Matrices.ComplexMatrix2
