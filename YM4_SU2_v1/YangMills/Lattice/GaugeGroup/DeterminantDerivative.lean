import Mathlib

namespace YangMills.Construction.Matrices.Determinant
variable {n : Type} [Fintype n] [DecidableEq n] {𝕂 : Type*} [RCLike 𝕂]
theorem hasDerivWithinAt_det_of_entries (I : Set ℝ) (M M' : ℝ → Matrix n n 𝕂) (t : ℝ) (hM : ∀ i j, HasDerivWithinAt
    (fun s => M s i j) (M' t i j) I t) : HasDerivWithinAt (fun s => (M s).det) ((M t).adjugate * M' t).trace I t := by
  have hval : ((M t).adjugate * M' t).trace = ∑ i, ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : 𝕂) *
        ((∏ j ∈ Finset.univ.erase i, M t (σ j) j) * M' t (σ i) i) := by
    simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((M t).adjugate * M' t) i i = Matrix.cramer (M t) (fun k => M' t k i) i := by
      rw [Matrix.cramer_eq_adjugate_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, Matrix.cramer_apply, Matrix.det_apply']; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1; rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]; congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [Matrix.updateCol_apply, if_neg (Finset.ne_of_mem_erase hj)]
    · simp
  rw [hval, Finset.sum_comm]; simp only [Matrix.det_apply']
  refine HasDerivWithinAt.fun_sum fun σ _ => ?_
  rw [← Finset.mul_sum]; refine HasDerivWithinAt.const_mul _ ?_
  simpa [smul_eq_mul] using (HasDerivWithinAt.fun_finsetProd (u := Finset.univ)
    (f := fun i s => M s (σ i) i) (f' := fun i => M' t (σ i) i) (fun i _ => hM (σ i) i) :)
theorem hasDerivWithinAt_det_jacobi (I : Set ℝ) (M M' : ℝ → Matrix n n 𝕂) (t : ℝ)
    (hM : ∀ i j, HasDerivWithinAt (fun s => M s i j) (M' t i j) I t) (hu : IsUnit (M t).det) :
    HasDerivWithinAt (fun s => (M s).det) ((M t).det * ((M t)⁻¹ * M' t).trace) I t := by
  convert hasDerivWithinAt_det_of_entries I M M' t hM using 1
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.trace_smul, Ring.inverse_eq_inv, smul_eq_mul,
    mul_inv_cancel_left₀ hu.ne_zero]


theorem hasDerivAt_det_jacobi {M : ℝ → Matrix n n 𝕂} {M' : Matrix n n 𝕂} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) (hu : IsUnit (M t).det) :
    HasDerivAt (fun s => (M s).det) ((M t).det * ((M t)⁻¹ * M').trace) t := hasDerivWithinAt_univ.mp
    (hasDerivWithinAt_det_jacobi Set.univ M (fun _ => M') t (fun i j => (hM i j).hasDerivWithinAt) hu)
end YangMills.Construction.Matrices.Determinant

namespace YangMills.Construction.Matrices.Determinant
variable {ι : Type} [Fintype ι]
theorem hasDerivAt_mul_entry {X Y : ℝ → Matrix ι ι ℂ} {X' Y' : Matrix ι ι ℂ} {t : ℝ}
    (hX : ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t) (hY : ∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) t)
    (i j : ι) : HasDerivAt (fun s => (X s * Y s) i j) ((X' * Y t + X t * Y') i j) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply]; rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ => (hX i l).mul (hY l j)
theorem hasDerivAt_matrix_trace {Z : ℝ → Matrix ι ι ℂ} {Z' : Matrix ι ι ℂ} {t : ℝ}
    (hZ : ∀ i j, HasDerivAt (fun s => Z s i j) (Z' i j) t) : HasDerivAt (fun s => (Z s).trace) Z'.trace t := by
  simp only [Matrix.trace, Matrix.diag_apply]; exact HasDerivAt.fun_sum fun i _ => hZ i i
theorem hasDerivAt_ringInverse_comp {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R]
    [CompleteSpace R] [NormedAlgebra 𝕜 R] {f : 𝕜 → R} {f' : R} {t : 𝕜} (hf : HasDerivAt f f' t) (hu : IsUnit (f t)) :
    HasDerivAt (fun s => Ring.inverse (f s)) (-(Ring.inverse (f t) * f' * Ring.inverse (f t))) t := by
  have h := (hasFDerivAt_ringInverse (𝕜 := 𝕜) hu.unit).comp_hasDerivAt_of_eq t hf hu.unit_spec
  exact h.congr_deriv (congrArg (fun a : R => -(a * f' * a)) (Ring.inverse_unit hu.unit).symm)
variable [DecidableEq ι]
open scoped Matrix.Norms.Operator in
theorem hasDerivAt_inv_apply {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {t₀ : ℝ}
    (hM' : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) t₀) (hM : IsUnit (M t₀).det) (i j : ι) :
    HasDerivAt (fun t => (M t)⁻¹ i j) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀ := by
  letI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  let A := (Matrix.ofLinearEquiv ℝ : (ι → ι → ℂ) ≃ₗ[ℝ] Matrix ι ι ℂ).toLinearMap.toContinuousLinearMap
  have hgrid : HasDerivAt (fun t a b => M t a b) (fun a b => M' a b) t₀ :=
    hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 (hM' a)
  have hmat : HasDerivAt M M' t₀ := A.hasFDerivAt.comp_hasDerivAt t₀ hgrid
  have hinv : HasDerivAt (fun t => (M t)⁻¹) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹)) t₀ := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact hasDerivAt_ringInverse_comp hmat ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  let L : Matrix ι ι ℂ →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t₀ hinv
end YangMills.Construction.Matrices.Determinant

namespace YangMills.Construction.Matrices.Determinant
variable {n : Type} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Operator in
theorem det_exp_eq_exp_trace (K : Matrix n n ℂ) : (NormedSpace.exp K).det = Complex.exp K.trace := by
  have hent (t : ℝ) (i j : n) : HasDerivWithinAt
      (fun s : ℝ => NormedSpace.exp (s • K) i j) ((NormedSpace.exp (t • K) * K) i j) Set.univ t := by
    let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const K t)).hasDerivWithinAt
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • K)).det)
      ((NormedSpace.exp (t • K)).det * K.trace) t := by
    have h := hasDerivWithinAt_det_of_entries Set.univ (fun s : ℝ => NormedSpace.exp (s • K))
      (fun s : ℝ => NormedSpace.exp (s • K) * K) t (hent t)
    rw [hasDerivWithinAt_univ, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at h
    exact h
  let L := (ContinuousLinearMap.mul ℝ ℂ).flip K.trace
  have he : (fun t : ℝ => (NormedSpace.exp (t • K)).det) = fun t : ℝ => NormedSpace.exp (t • K.trace) :=
    ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ) (t₀ := 0)
      (f := fun t => (NormedSpace.exp (t • K)).det) (g := fun t => NormedSpace.exp (t • K.trace))
      (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨hder t, Set.mem_univ _⟩)
      (fun t => ⟨hasDerivAt_exp_smul_const K.trace t, Set.mem_univ _⟩) (by simp [NormedSpace.exp_zero])
  simpa only [one_smul, Complex.exp_eq_exp_ℂ] using congrFun he 1
end YangMills.Construction.Matrices.Determinant
