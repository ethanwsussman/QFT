import YangMills.GaugeGroups.SkewHermitianExponential  import YangMills.GaugeGroups.GaugeGroup.Carrier
open scoped Matrix RealInnerProductSpace  noncomputable section  namespace YangMills.GaugeGroups  namespace GaugeGroup  variable [GaugeGroup]
private def trace (A : Mat) : ℂ := Matrix.trace (normalizedDatum.toMatrix A)
private theorem trace_add (A B : Mat) : trace (A + B) = trace A + trace B := Matrix.trace_add _ _
private theorem trace_sub (A B : Mat) : trace (A - B) = trace A - trace B := Matrix.trace_sub _ _
private theorem trace_neg (A : Mat) : trace (-A) = -trace A := Matrix.trace_neg _
private theorem trace_one : trace (1 : Mat) = degree := by simp [trace]
private theorem trace_mul_comm (A B : Mat) : trace (A * B) = trace (B * A) := Matrix.trace_mul_comm (normalizedDatum.toMatrix A) (normalizedDatum.toMatrix B)
private theorem trace_star (A : Mat) : trace (star A) = star (trace A) := Matrix.trace_conjTranspose _
private theorem inner_eq_re_trace (A B : Mat) : ⟪A, B⟫ = (degree : ℝ)⁻¹ * (trace (star A * B)).re := rfl
def re (A : Mat) : ℝ := ⟪(1 : Mat), A⟫
def reCLM : Mat →L[ℝ] ℝ := innerSL ℝ (1 : Mat)
theorem reCLM_apply (A : Mat) : reCLM A = re A := rfl
private theorem re_eq_re_trace (A : Mat) : re A = (degree : ℝ)⁻¹ * (trace A).re := by rw [re, inner_eq_re_trace, star_one, one_mul]
theorem re_add (A B : Mat) : re (A + B) = re A + re B := inner_add_right _ _ _
theorem re_sub (A B : Mat) : re (A - B) = re A - re B := inner_sub_right _ _ _
theorem re_neg (A : Mat) : re (-A) = -re A := inner_neg_right _ _
theorem re_smul (r : ℝ) (A : Mat) : re (r • A) = r * re A := real_inner_smul_right _ _ _
theorem re_zero : re (0 : Mat) = 0 := inner_zero_right _
theorem re_one : re (1 : Mat) = 1 := by rw [re_eq_re_trace, trace_one, Complex.natCast_re]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr degree_pos.ne')
theorem norm_mat_one : ‖(1 : Mat)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (show ‖(1 : Mat)‖ ^ 2 = 1 ^ 2 by rw [← real_inner_self_eq_norm_sq, one_pow]; exact re_one)
theorem continuous_re : Continuous re := continuous_const.inner continuous_id
theorem re_star (A : Mat) : re (star A) = re A := by rw [re_eq_re_trace, re_eq_re_trace, trace_star, Complex.star_def, Complex.conj_re]
theorem re_mul_comm (A B : Mat) : re (A * B) = re (B * A) := by rw [re_eq_re_trace, re_eq_re_trace, trace_mul_comm]
theorem inner_eq_re_mul_star (A B : Mat) : ⟪A, B⟫ = re (A * star B) := by
  rw [re_eq_re_trace, inner_eq_re_trace, trace_mul_comm A (star B), show star B * A = star (star A * B) by rw [star_mul, star_star], trace_star, Complex.star_def, Complex.conj_re]
instance instStarModuleReal : StarModule ℝ Mat := inferInstanceAs (StarModule ℝ (Matrix (Fin degree) (Fin degree) ℂ))
theorem inner_coe_mul_coe_mul (g : G) (A B : Mat) : ⟪(g : Mat) * A, (g : Mat) * B⟫ = ⟪A, B⟫ := by
  rw [inner_eq_re_trace, inner_eq_re_trace, star_mul,
    show star A * star (g : Mat) * ((g : Mat) * B) = star A * (star (g : Mat) * (g : Mat)) * B by
      simp only [mul_assoc], star_coe_mul_coe, mul_one]
theorem inner_mul_coe_mul_coe (g : G) (A B : Mat) : ⟪A * (g : Mat), B * (g : Mat)⟫ = ⟪A, B⟫ := by
  rw [inner_eq_re_trace, inner_eq_re_trace, star_mul, mul_assoc, trace_mul_comm (star (g : Mat)),
    show star A * (B * (g : Mat)) * star (g : Mat) = star A * B * ((g : Mat) * star (g : Mat)) by
      simp only [mul_assoc], coe_mul_star_coe, mul_one]
theorem inner_star_star (A B : Mat) : ⟪star A, star B⟫ = ⟪A, B⟫ := by rw [inner_eq_re_trace, star_star, ← re_eq_re_trace, ← inner_eq_re_mul_star]
private theorem norm_eq_of_inner_self_eq {A B : Mat} (h : ⟪A, A⟫ = ⟪B, B⟫) : ‖A‖ = ‖B‖ := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
theorem norm_coe_mul (g : G) (A : Mat) : ‖(g : Mat) * A‖ = ‖A‖ := norm_eq_of_inner_self_eq (inner_coe_mul_coe_mul g A A)
theorem norm_mul_coe (g : G) (A : Mat) : ‖A * (g : Mat)‖ = ‖A‖ := norm_eq_of_inner_self_eq (inner_mul_coe_mul_coe g A A)
theorem norm_star_mat (A : Mat) : ‖star A‖ = ‖A‖ := norm_eq_of_inner_self_eq (inner_star_star A A)
theorem norm_coe (g : G) : ‖(g : Mat)‖ = 1 := by rw [← mul_one (g : Mat), norm_coe_mul, norm_mat_one]
abbrev lieAlgebra : Submodule ℝ Mat := normalizedDatum.traceLieAlgebra
abbrev dim : ℕ := normalizedDatum.dim
theorem star_eq_neg_of_mem_lieAlgebra {X : Mat} (hX : X ∈ lieAlgebra) : star X = -X := normalizedDatum.star_eq_neg_of_mem_lieAlgebra hX
theorem exp_eq_exp_matrix (A : Mat) : NormedSpace.exp A = normalizedDatum.toMatrix.symm (NormedSpace.exp (normalizedDatum.toMatrix A)) := by
  have h : HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • normalizedDatum.toMatrix A ^ n)
      (NormedSpace.exp (normalizedDatum.toMatrix A)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) _
  rw [NormedSpace.exp_eq_tsum_rat]; exact (h.map matrixEquiv.symm matrixEquiv.symm.continuous).tsum_eq
theorem toMatrix_exp (A : Mat) : normalizedDatum.toMatrix (NormedSpace.exp A) = NormedSpace.exp (normalizedDatum.toMatrix A) := by rw [exp_eq_exp_matrix]; rfl
theorem exp_eq_normedSpace_exp (A : Mat) : normalizedDatum.exp A = NormedSpace.exp A := (exp_eq_exp_matrix A).symm
theorem mem_lieAlgebra_iff {X : Mat} : X ∈ lieAlgebra ↔ ∀ t : ℝ, NormedSpace.exp (t • X) ∈ G := by rw [← SetLike.mem_coe, normalizedDatum.coe_lieAlgebra]; simp only [← exp_eq_normedSpace_exp]; exact Iff.rfl
theorem exp_mem_G {X : Mat} (hX : X ∈ lieAlgebra) : NormedSpace.exp X ∈ G := by simpa using mem_lieAlgebra_iff.mp hX 1
theorem mul_sub_mul_mem_lieAlgebra {X Y : Mat} (hX : X ∈ lieAlgebra) (hY : Y ∈ lieAlgebra) : X * Y - Y * X ∈ lieAlgebra := normalizedDatum.mul_sub_mul_mem_lieAlgebra hX hY
theorem lie_mem_lieAlgebra {X Y : Mat} (hX : X ∈ lieAlgebra) (hY : Y ∈ lieAlgebra) : ⁅X, Y⁆ ∈ lieAlgebra := by rw [Ring.lie_def]; exact mul_sub_mul_mem_lieAlgebra hX hY
theorem inner_lie_left {X : Mat} (hX : star X = -X) (Y Z : Mat) : ⟪⁅X, Y⁆, Z⟫ = -⟪Y, ⁅X, Z⁆⟫ := by rw [inner_eq_re_trace, inner_eq_re_trace, (show trace (star ⁅X, Y⁆ * Z) = -trace (star Y * ⁅X, Z⁆) by have hc : trace (X * (star Y * Z)) = trace (star Y * (Z * X)) := (by rw [trace_mul_comm, mul_assoc]); simp only [Ring.lie_def, star_sub, star_mul, hX, add_mul, mul_sub, neg_mul, mul_neg, sub_neg_eq_add, mul_assoc, trace_sub, trace_neg, trace_add, hc]; ring), Complex.neg_re, mul_neg]
def adjointAction (g : G) : Mat ≃ₐ[ℝ] Mat where
  toFun A := (g : Mat) * A * star (g : Mat)
  invFun A := star (g : Mat) * A * (g : Mat)
  left_inv A := by simp only [← mul_assoc]; rw [star_coe_mul_coe, one_mul, mul_assoc, star_coe_mul_coe, mul_one]
  right_inv A := by simp only [← mul_assoc]; rw [coe_mul_star_coe, one_mul, mul_assoc, coe_mul_star_coe, mul_one]
  map_mul' A B := by simp only [mul_assoc]; rw [← mul_assoc (star (g : Mat)) (g : Mat), star_coe_mul_coe, one_mul]
  map_add' A B := by simp only [mul_add, add_mul]
  map_smul' r X := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
theorem adjointAction_apply (g : G) (A : Mat) : adjointAction g A = (g : Mat) * A * star (g : Mat) := rfl
theorem adjointAction_symm_apply (g : G) (A : Mat) : (adjointAction g).symm A = star (g : Mat) * A * (g : Mat) := rfl
private theorem smul_conj (r : ℝ) (g : G) (X : Mat) : r • ((g : Mat) * X * star (g : Mat)) = (g : Mat) * (r • X) * star (g : Mat) := by rw [mul_smul_comm, smul_mul_assoc]
theorem exp_conj (g : G) (A : Mat) : NormedSpace.exp ((g : Mat) * A * star (g : Mat)) = (g : Mat) * NormedSpace.exp A * star (g : Mat) := by apply normalizedDatum.toMatrix.injective; rw [toMatrix_exp, GaugeDatum.toMatrix_mul, GaugeDatum.toMatrix_mul, GaugeDatum.toMatrix_mul, GaugeDatum.toMatrix_mul, toMatrix_exp]; let U : (Matrix (Fin degree) (Fin degree) ℂ)ˣ := ⟨normalizedDatum.toMatrix (g : Mat), normalizedDatum.toMatrix (star (g : Mat)), coe_mul_star_coe g, star_coe_mul_coe g⟩; have h2 : ((U⁻¹ : (Matrix (Fin degree) (Fin degree) ℂ)ˣ) : Matrix (Fin degree) (Fin degree) ℂ) = normalizedDatum.toMatrix (star (g : Mat)) := rfl; have h := Matrix.exp_units_conj U (normalizedDatum.toMatrix A); rw [(show (U : Matrix (Fin degree) (Fin degree) ℂ) = normalizedDatum.toMatrix (g : Mat) from rfl), h2] at h; exact h
theorem adjointAction_mem_lieAlgebra (g : G) {X : Mat} (hX : X ∈ lieAlgebra) : adjointAction g X ∈ lieAlgebra := by rw [mem_lieAlgebra_iff] at hX ⊢; intro t; rw [adjointAction_apply, smul_conj, exp_conj]; exact G.mul_mem (G.mul_mem g.2 (hX t)) (star_mem_G g.2)
def lieBasis : OrthonormalBasis (Fin dim) ℝ lieAlgebra := stdOrthonormalBasis ℝ lieAlgebra
theorem lieBasis_mem (a : Fin dim) : (lieBasis a : Mat) ∈ lieAlgebra := (lieBasis a).2
theorem orthonormal_lieBasis : Orthonormal ℝ fun a => (lieBasis a : Mat) := lieBasis.orthonormal.comp_linearIsometry lieAlgebra.subtypeₗᵢ
theorem star_lieBasis (a : Fin dim) : star (lieBasis a : Mat) = -(lieBasis a : Mat) := star_eq_neg_of_mem_lieAlgebra (lieBasis a).2
