import Solution.GaugeGroups.SimpleModel
noncomputable section  namespace YangMills.GaugeGroups  open scoped RealInnerProductSpace Matrix  namespace GaugeDatum  variable {D : GaugeDatum}
attribute [local instance 100] LieRing.ofAssociativeRing
/-- Restrict the commutator to the real Lie algebra of the subgroup. -/ def lieAd (x : D.traceLieAlgebra) : Module.End ℝ D.traceLieAlgebra := (D.ad x).toLinearMap.restrict fun _ h => D.mul_sub_mul_mem_lieAlgebra x.property h
theorem lieAd_swap (x y : D.traceLieAlgebra) : lieAd x y = -lieAd y x := Subtype.ext (lie_skew (x : D.TraceMatrix) (y : D.TraceMatrix)).symm
theorem lieAd_bracket (x y : D.traceLieAlgebra) : lieAd (lieAd x y) = ⁅lieAd x, lieAd y⁆ := LinearMap.ext fun z => Subtype.ext (lie_lie (x : D.TraceMatrix) (y : D.TraceMatrix) (z : D.TraceMatrix))
theorem lieAd_skew (z x y : D.traceLieAlgebra) : ⟪x, lieAd z y⟫ = -⟪lieAd z x, y⟫ := by have hz : (D.toMatrix z)ᴴ = -D.toMatrix z := (by rw [← toMatrix_star, D.star_eq_neg_of_mem_lieAlgebra z.property, toMatrix_neg]); change ⟪x.val, z.val * y.val - y.val * z.val⟫ = -⟪z.val * x.val - x.val * z.val, y.val⟫; simp only [inner_def, toMatrix_sub, toMatrix_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hz, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_neg, ← Matrix.mul_assoc]; rw [Matrix.trace_mul_cycle (D.toMatrix x)ᴴ (D.toMatrix y) (D.toMatrix z)]; simp only [Complex.sub_re, Complex.neg_re]; ring
end GaugeDatum  namespace SimpleModel  open GaugeDatum  variable (S : SimpleModel)
def casimirOperator : Module.End ℝ S.D.traceLieAlgebra := ∑ i, -(lieAd (S.basis i) * lieAd (S.basis i))
theorem inner_casimir (x y : S.D.traceLieAlgebra) : ⟪x, S.casimirOperator y⟫ = ∑ i, ⟪lieAd (S.basis i) x, lieAd (S.basis i) y⟫ := by simp only [casimirOperator, LinearMap.sum_apply, LinearMap.neg_apply, Module.End.mul_apply, inner_sum, inner_neg_right]; exact Finset.sum_congr rfl fun i _ => by rw [lieAd_skew (S.basis i), neg_neg]
/-- The quadratic form is the negative Killing form in any orthonormal basis. -/ theorem inner_casimir_trace (x y : S.D.traceLieAlgebra) : ⟪x, S.casimirOperator y⟫ = -LinearMap.trace ℝ _ (lieAd x * lieAd y) := by rw [S.inner_casimir, LinearMap.trace_eq_sum_inner _ S.basis, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Module.End.mul_apply, lieAd_skew x (S.basis i), neg_neg, lieAd_swap x (S.basis i), lieAd_swap y (S.basis i), inner_neg_left, inner_neg_right, neg_neg]
theorem casimir_symmetric : S.casimirOperator.IsSymmetric := by intro x y; rw [real_inner_comm y, S.inner_casimir_trace, S.inner_casimir_trace, LinearMap.trace_mul_comm]
theorem casimir_commutes (z y : S.D.traceLieAlgebra) : S.casimirOperator (lieAd z y) = lieAd z (S.casimirOperator y) := by apply ext_inner_left ℝ; intro x; rw [S.inner_casimir_trace, lieAd_bracket, ← LinearMap.trace_lie_mul_eq, ← lieAd_bracket, ← S.inner_casimir_trace, lieAd_swap x z, inner_neg_left, lieAd_skew z]
/-- On a simple Lie algebra every symmetric operator commuting with the adjoint action is scalar. -/ theorem invariant_scalar {A : Module.End ℝ S.D.traceLieAlgebra} (hs : A.IsSymmetric) (hc : ∀ z y, A (lieAd z y) = lieAd z (A y)) : A = (LinearMap.trace ℝ _ A / S.D.dim) • (1 : Module.End ℝ S.D.traceLieAlgebra) := by
  let i : Fin S.D.dim := ⟨0, S.dim_pos⟩; let r := hs.eigenvalues (n := S.D.dim) rfl i; have hr : A.HasEigenvalue r := hs.hasEigenvalue_eigenvalues (n := S.D.dim) rfl i; let E := A.eigenspace r; have inj := Submodule.map_injective_of_injective S.D.traceLieAlgebra.subtype_injective
  rcases S.simple.2 _ (show S.D.IsLieIdeal (E.map S.D.traceLieAlgebra.subtype) by
    refine ⟨S.D.traceLieAlgebra.map_subtype_le E, ?_⟩; rintro z hz _ ⟨y, hy, rfl⟩; refine ⟨lieAd (D := S.D) ⟨z, hz⟩ y, ?_, rfl⟩
    apply Module.End.mem_eigenspace_iff.mpr; rw [hc, Module.End.mem_eigenspace_iff.mp hy, map_smul]) with hb | ht
  · exact ((Module.End.hasEigenvalue_iff.mp hr) (inj (hb.trans (Submodule.map_bot _).symm))).elim
  have ht' : A.eigenspace r = ⊤ := inj (ht.trans S.D.traceLieAlgebra.map_subtype_top.symm)
  rw [(show A = r • (1 : Module.End ℝ S.D.traceLieAlgebra) by
    refine LinearMap.ext fun x => ?_; change A x = r • x; apply Module.End.mem_eigenspace_iff.mp
    rw [ht']; exact Submodule.mem_top), map_smul, LinearMap.trace_one, smul_eq_mul]
  rw [show Module.finrank ℝ S.D.traceLieAlgebra = S.D.dim from rfl, mul_div_cancel_right₀ _ (show (S.D.dim : ℝ) ≠ 0 by exact_mod_cast S.dim_pos.ne')]
theorem trace_casimir : LinearMap.trace ℝ _ S.casimirOperator = ∑ i, ∑ j, ‖⁅(S.basis i : S.D.TraceMatrix), (S.basis j : S.D.TraceMatrix)⁆‖ ^ 2 := by rw [LinearMap.trace_eq_sum_inner _ S.basis]; simp_rw [S.inner_casimir, real_inner_self_eq_norm_sq]; exact Finset.sum_comm
theorem casimir_scalar : S.casimirOperator = S.casimir • (1 : Module.End ℝ S.D.traceLieAlgebra) := (S.invariant_scalar S.casimir_symmetric S.casimir_commutes).trans (by rw [S.trace_casimir]; rfl)
/-- The adjoint contraction for arbitrary Lie algebra elements, in Wilson trace units. -/ theorem killing_form (x y : S.D.traceLieAlgebra) : -LinearMap.trace ℝ _ (lieAd x * lieAd y) = S.model.adjointCasimir * ⟪x, y⟫ := show _ = S.casimir * ⟪x, y⟫ by rw [← S.inner_casimir_trace, S.casimir_scalar, LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_right]
