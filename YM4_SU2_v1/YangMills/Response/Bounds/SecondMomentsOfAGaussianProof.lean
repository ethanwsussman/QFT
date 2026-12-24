import YangMills.Foundations.Analysis.ExponentialPowerBounds
import YangMills.Polymers.Frames.ConvexLawsOnBalls
open MeasureTheory
namespace YangMills.Construction.GaussianMoments
noncomputable def quadForm {ι : Type} [Fintype ι] (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ)
    (ζ : ι → EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i, ∑ j, A i j * (ζ i.1 i.2 * ζ j.1 j.2)
noncomputable def gaussianWeight {ι : Type} [Fintype ι] (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ)
    (ζ : ι → EuclideanSpace ℝ (Fin 3)) : ℝ := Real.exp (-(1 / 2 * quadForm A ζ))
variable {ι : Type}
open ColdStepAtMirrorFrames (bondBasisVector bondBasisVector_apply)
private noncomputable def coordCLM (i : ι × Fin 3) : (ι → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i.2).comp (ContinuousLinearMap.proj i.1)
private theorem coordCLM_apply (i : ι × Fin 3) (x : ι → EuclideanSpace ℝ (Fin 3)) : coordCLM i x = x i.1 i.2 := rfl
variable [Fintype ι]
private theorem hasFDerivAt_quadForm (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (quadForm A) (∑ i, ∑ j, A i j • (coordCLM i x • coordCLM j + coordCLM j x • coordCLM i)) x := by
  have h : quadForm A = fun x => ∑ i, ∑ j, A i j * (coordCLM i x * coordCLM j x) := rfl
  refine h.symm ▸ HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
  exact HasFDerivAt.const_mul ((coordCLM i).hasFDerivAt.mul (coordCLM j).hasFDerivAt) _
private theorem fderiv_quadForm_coordBasis [DecidableEq ι] (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (hA : A.IsSymm)
    (x : ι → EuclideanSpace ℝ (Fin 3)) (k : ι × Fin 3) :
    fderiv ℝ (quadForm A) x (bondBasisVector k) = 2 * ∑ j, A k j * x j.1 j.2 := by
  rw [(hasFDerivAt_quadForm A x).fderiv]
  simp only [sum_apply, smul_apply, add_apply, coordCLM_apply, bondBasisVector_apply,
    Prod.mk.eta, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [two_mul]; exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by rw [hA.apply i k])
private theorem integrable_mul_gaussianWeight (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (m : ℝ) (hm : 0 < m)
    (hlow : ∀ x : ι → EuclideanSpace ℝ (Fin 3), m * ∑ b, ‖x b‖ ^ 2 ≤ quadForm A x)
    (M : ℕ) (f : (ι → EuclideanSpace ℝ (Fin 3)) → ℝ) (hf : Continuous f)
    (hbound : ∀ x, |f x| ≤ (1 + ‖x‖) ^ M) : Integrable fun x => f x * gaussianWeight A x := by
  have hi := ExponentialPowerBounds.integrable_one_add_norm_pow_mul_coordinate_gaussian
    (volume : Measure (ι → EuclideanSpace ℝ (Fin 3))) (show 0 < m / 2 by positivity) le_rfl M
  have hw : Continuous (gaussianWeight A) := Real.continuous_exp.comp
    ((continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_quadForm A x).continuousAt).const_mul _).neg
  refine hi.mono' (hf.mul hw).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ gaussianWeight A x from (Real.exp_pos _).le)]
  exact mul_le_mul (hbound x) (Real.exp_le_exp.2 (by nlinarith only [hlow x])) (Real.exp_pos _).le (by positivity)
theorem covarianceEqInverse_holds :
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (m : ℝ), 0 < m → A.IsSymm →
    (∀ ζ : ι → EuclideanSpace ℝ (Fin 3), m * ∑ b, ‖ζ b‖ ^ 2 ≤ quadForm A ζ) →
    IsUnit A.det ∧ Integrable (gaussianWeight A) ∧ 0 < ∫ ζ, gaussianWeight A ζ ∧
      (∀ i j : ι × Fin 3, Integrable fun ζ : ι → EuclideanSpace ℝ (Fin 3) =>
        ζ i.1 i.2 * ζ j.1 j.2 * gaussianWeight A ζ) ∧
      ∀ i j : ι × Fin 3, (∫ ζ, ζ i.1 i.2 * ζ j.1 j.2 * gaussianWeight A ζ) / (∫ ζ, gaussianWeight A ζ) = A⁻¹ i j := by
  intro ι _ _ A m hm hA hlow
  have hcoord (x : ι → EuclideanSpace ℝ (Fin 3)) (i : ι × Fin 3) : |x i.1 i.2| ≤ 1 + ‖x‖ := by
    rw [← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le (x i.1) i.2).trans (norm_le_pi_norm x i.1)).trans (le_add_of_nonneg_left zero_le_one)
  have hint0 : Integrable (gaussianWeight A) := by
    simpa using integrable_mul_gaussianWeight A m hm hlow 0 (fun _ => 1) continuous_const (by simp)
  have hint1 (i : ι × Fin 3) : Integrable fun x => coordCLM i x * gaussianWeight A x :=
    integrable_mul_gaussianWeight A m hm hlow 1 _ (coordCLM i).continuous fun x => by
      simpa [coordCLM_apply] using hcoord x i
  have hint2 (i j : ι × Fin 3) : Integrable fun x : ι → EuclideanSpace ℝ (Fin 3) =>
      x i.1 i.2 * x j.1 j.2 * gaussianWeight A x := by
    refine integrable_mul_gaussianWeight A m hm hlow 2 _
      ((coordCLM i).continuous.mul (coordCLM j).continuous) fun x => ?_
    rw [abs_mul, sq]; exact mul_le_mul (hcoord x i) (hcoord x j) (abs_nonneg _) (by positivity)
  have hZ : 0 < ∫ x, gaussianWeight A x := integral_exp_pos hint0
  set Z : ℝ := ∫ x, gaussianWeight A x
  have hibp (i k : ι × Fin 3) : ∑ j : ι × Fin 3, A k j * ∫ x, x j.1 j.2 * x i.1 i.2 * gaussianWeight A x =
      if k = i then Z else 0 := by
    have hw (x) : HasFDerivAt (gaussianWeight A) (gaussianWeight A x • -((1 / 2 : ℝ) • fderiv ℝ (quadForm A) x)) x :=
      (((hasFDerivAt_quadForm A x).differentiableAt.hasFDerivAt.const_mul (1 / 2 : ℝ)).neg).exp
    have hfd (x) : fderiv ℝ (coordCLM i) x (bondBasisVector k) = if k = i then 1 else 0 := by
      rw [(coordCLM i).hasFDerivAt.fderiv, coordCLM_apply, bondBasisVector_apply]
    have heq (x) : coordCLM i x * fderiv ℝ (gaussianWeight A) x (bondBasisVector k) =
        -∑ j, A k j * (x j.1 j.2 * x i.1 i.2 * gaussianWeight A x) := by
      rw [(hw x).fderiv]
      simp only [smul_apply, neg_apply, smul_eq_mul,
        fderiv_quadForm_coordBasis A hA, coordCLM_apply, Finset.mul_sum, mul_neg]
      congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have hs (j : ι × Fin 3) (_ : j ∈ Finset.univ) := (hint2 j i).const_mul (A k j)
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := coordCLM i) (g := gaussianWeight A) (v := bondBasisVector k) (by simp only [hfd]; exact hint0.const_mul _)
      (by simp only [heq]; exact (integrable_finsetSum _ hs).neg)
      (hint1 i) (fun x _ => (coordCLM i).differentiableAt) (fun x _ => (hw x).differentiableAt)
    simp only [heq, hfd, integral_neg, integral_finsetSum _ hs, integral_const_mul, neg_inj] at hparts
    simpa [ite_mul] using hparts
  have hmat : A * (Matrix.of fun i j : ι × Fin 3 => (∫ x, x i.1 i.2 * x j.1 j.2 * gaussianWeight A x) / Z) = 1 := by
    ext k i; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, hibp]
    split_ifs <;> simp [hZ.ne']
  refine ⟨Matrix.isUnit_det_of_right_inverse hmat, hint0, hZ, hint2, fun i j => ?_⟩
  rw [Matrix.inv_eq_right_inv hmat]; rfl
end YangMills.Construction.GaussianMoments
