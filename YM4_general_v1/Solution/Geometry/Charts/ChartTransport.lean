import Solution.Geometry.Charts.ChartNatural
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel  open Matrix GaugeDatum.ExponentialLocalCharts  variable (S : SimpleModel)
/-- In the moving chart a variation of exp(w) is multiplied on the left. The right translation of the differential changes by Ad(exp(w)). -/ def expColumn (w : S.D.traceLieAlgebra) := S.colourTurn (expToGroup w) * LinearMap.toMatrix S.basis.toBasis S.basis.toBasis (S.D.lieTheta w : S.D.traceLieAlgebra →ₗ[ℝ] S.D.traceLieAlgebra)
theorem expColumn_gram (w : S.D.traceLieAlgebra) (hw : ‖w‖ ≤ S.D.logRadius) : ((S.expColumn w)ᵀ * S.expColumn w).det = Real.exp (2 * S.D.logJacobian w) := by rw [expColumn,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (S.colourTurn _)ᵀ, S.colourTurn_transpose,← S.colourTurn_mul,inv_mul_cancel,S.colourTurn_one,Matrix.one_mul, Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,GaugeDatum.logJacobian, two_mul,Real.exp_add,Real.exp_log (GaugeDatum.det_lieTheta_pos w.property ((S.D.exists_pos_norm_exp_sub_one_le_and_opNorm_lt_pi.choose_spec.2 w (lt_of_le_of_lt hw (half_lt_self S.D.exists_pos_norm_exp_sub_one_le_and_opNorm_lt_pi.choose_spec.1))).2.2))]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def expColumns (w : I → S.D.traceLieAlgebra) := (blockDiagonal (S.expColumn ∘ w)).submatrix (Equiv.prodComm I _) (Equiv.prodComm I _)
/-- Pull the moving-frame Hessian back to the displaced logarithm chart. -/
def displaced (e : I ≃ J) (w : I → S.D.traceLieAlgebra) (H : Matrix (J × Fin S.D.dim) (J × Fin S.D.dim) ℝ) := let f := Equiv.prodCongr e (Equiv.refl (Fin S.D.dim))
  (S.expColumns w)ᵀ * (H.submatrix f f * S.expColumns w)
theorem displaced_det (e : I ≃ J) (w : I → S.D.traceLieAlgebra) (hw : ∀ i, ‖w i‖ ≤ S.D.logRadius) (H : Matrix (J × Fin S.D.dim) (J × Fin S.D.dim) ℝ) : (S.displaced e w H).det = H.det * Real.exp (2 * ∑ i, S.D.logJacobian (w i)) := by
  rw [displaced,← (show ((S.expColumns w)ᵀ * S.expColumns w).det = Real.exp (2 * ∑ i, S.D.logJacobian (w i)) by
    rw [expColumns,Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv, Matrix.det_submatrix_equiv_self,blockDiagonal_transpose,← blockDiagonal_mul, Matrix.det_blockDiagonal,Finset.mul_sum,Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => S.expColumn_gram _ (hw i)),Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_submatrix_equiv_self]; ring
