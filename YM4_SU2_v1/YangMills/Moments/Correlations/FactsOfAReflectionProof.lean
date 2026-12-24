import YangMills.Response.Correlations.CyclicFormulaOfTheLaw
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
namespace YangMills.Construction.CyclicFormula
open TestFunctions in
def InversionMatrixProperties : Prop := (∀ x : EuclideanFourSpace, (inversionMatrix x).transpose = inversionMatrix x) ∧
  (∀ x : EuclideanFourSpace, inversionMatrix x * inversionMatrix x = 1) ∧
  (∀ (c : ℝ) (x : EuclideanFourSpace), c ≠ 0 → inversionMatrix (c • x) = inversionMatrix x) ∧ exteriorSquareTrace 1 = 6

private theorem abs_entry_le_one (A : Matrix (Fin 4) (Fin 4) ℝ) (h : A * A.transpose = 1) (a b : Fin 4) :
    |A a b| ≤ 1 := by
  have h1 : ∑ e, A a e * A a e = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun h a) a
  have h2 : A a b * A a b ≤ ∑ e, A a e * A a e :=
    Finset.single_le_sum (f := fun e => A a e * A a e) (fun e _ => mul_self_nonneg _) (Finset.mem_univ b)
  rw [h1] at h2; exact abs_le_one_iff_mul_self_le_one.mpr h2
private theorem abs_exteriorSquareTrace_le (A : Matrix (Fin 4) (Fin 4) ℝ) (h : A * A.transpose = 1) :
    |exteriorSquareTrace A| ≤ ∑ _p : OrderedDirectionPair, (2 : ℝ) := by
  simp only [exteriorSquareTrace, Matrix.trace, Matrix.diag, exteriorSquareMap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have minor (i j k l : Fin 4) : |A i j * A k l| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (abs_entry_le_one A h i j) (abs_nonneg _) (abs_entry_le_one A h k l)
  exact (abs_sub _ _).trans ((add_le_add (minor _ _ _ _) (minor _ _ _ _)).trans_eq (by norm_num))
theorem abs_cycleKernel_le {n : ℕ} [NeZero n] (hF : InversionMatrixProperties)
    (σ : Equiv.Perm (Fin n)) (a : Fin n) (x : Fin n → TestFunctions.EuclideanFourSpace)
    {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (h1 : ∀ k, d ≤ ‖x (σ k) - x (σ (k + 1))‖) (h2 : D ≤ ‖x (σ a) - x (σ (a + 1))‖) :
    |cycleKernel σ x| ≤ (Real.pi ^ 2 * D ^ 4)⁻¹ *
      (((Real.pi ^ 2 * d ^ 4)⁻¹) ^ (n-1) * ∑ _p : OrderedDirectionPair, (2 : ℝ)) := by
  obtain ⟨hT, hI, -, -⟩ := hF
  have h3 : |exteriorSquareTrace (List.ofFn fun c : Fin n => inversionMatrix (x (σ c) - x (σ (c + 1)))).prod| ≤
      ∑ _p : OrderedDirectionPair, (2 : ℝ) := by
    refine abs_exteriorSquareTrace_le _ ?_
    rw [← Matrix.mem_orthogonalGroup_iff]; refine list_prod_mem fun A hA => ?_
    obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).mp hA
    rw [Matrix.mem_orthogonalGroup_iff, hT, hI]
  rw [cycleKernel, abs_mul, ← mul_assoc]; refine mul_le_mul ?_ h3 (abs_nonneg _) (by positivity)
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le h2 4) (by positivity))
  calc
    _ ≤ ∏ _k ∈ Finset.univ.erase a, (Real.pi ^ 2 * d ^ 4)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_; rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (h1 k) 4) (by positivity))
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem vecMulVec_mul_self (x : TestFunctions.EuclideanFourSpace) :
    Matrix.vecMulVec (fun a => x a) (fun a => x a) * Matrix.vecMulVec (fun a => x a) (fun a => x a) =
      (‖x‖ ^ 2) • Matrix.vecMulVec (fun a => x a) (fun a => x a) := by
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, sq]
private theorem inversionMatrix_mul_self (x : TestFunctions.EuclideanFourSpace) :
    inversionMatrix x * inversionMatrix x = 1 := by
  by_cases hx : x = 0
  · simp [hx, inversionMatrix]
  have h2 : (2 / ‖x‖ ^ 2) * ((2 / ‖x‖ ^ 2) * ‖x‖ ^ 2) = 2 / ‖x‖ ^ 2 + 2 / ‖x‖ ^ 2 := by field_simp; ring
  simp only [inversionMatrix, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_self, smul_smul, smul_sub, h2, add_smul]
  abel
private theorem inversionMatrix_smul (c : ℝ) (x : TestFunctions.EuclideanFourSpace) (hc : c ≠ 0) :
    inversionMatrix (c • x) = inversionMatrix x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_ne_zero_iff.mpr hx; ext a b
  simp only [inversionMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply]
  field_simp
theorem inversionMatrix_properties : InversionMatrixProperties := by
  refine ⟨fun x => ?_, inversionMatrix_mul_self, inversionMatrix_smul, ?_⟩
  · simp [inversionMatrix, Matrix.transpose_vecMulVec]
  · have hcard : Fintype.card OrderedDirectionPair = 6 := by decide
    have h : exteriorSquareTrace 1 = ∑ _p : OrderedDirectionPair, (1 : ℝ) := by
      unfold exteriorSquareTrace Matrix.trace
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Matrix.diag, exteriorSquareMap, Matrix.one_apply, ne_of_lt p.2]
    rw [h]; simp [hcard]

end YangMills.Construction.CyclicFormula
