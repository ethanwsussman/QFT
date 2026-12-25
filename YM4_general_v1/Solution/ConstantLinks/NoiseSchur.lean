import Mathlib.LinearAlgebra.Matrix.SchurComplement  import Mathlib.Data.Matrix.ColumnRowPartitioned  set_option autoImplicit false
namespace YangMills.Construction.RunningCouplingSlope.Quiet  open Matrix  variable {R : Type} [CommRing R] {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] {J : Type} [Fintype J] [DecidableEq J]
/-- Eliminate the noise variables with any invertible quadratic form. The resulting covariance acts only on the top variables. -/ theorem det_schur_noise (X' : Matrix I I R) (Mq : Matrix T I R) (Mn : Matrix T J R) (W : Matrix J J R) (hW : IsUnit W) : det (fromBlocks (fromBlocks X' 0 0 W) (fromCols Mq Mn).transpose (fromCols Mq Mn) (0 : Matrix T T R)) = W.det * det (fromBlocks X' Mq.transpose Mq (-(Mn * W⁻¹ * Mn.transpose))) := by
  let _ : Invertible W := hW.invertible; let e := (Equiv.sumCongr (Equiv.sumComm I J) (Equiv.refl T)).trans (Equiv.sumAssoc J I T)
  rw [(show fromBlocks (fromBlocks X' 0 0 W) (fromCols Mq Mn).transpose (fromCols Mq Mn) (0 : Matrix T T R) = (fromBlocks W (fromCols 0 Mn.transpose) (fromRows 0 Mn) (fromBlocks X' Mq.transpose Mq 0)).submatrix e e by
    ext x y
    rcases x with (i | j) | t <;> rcases y with (i' | j') | t' <;> simp [e,Equiv.sumCongr_apply]), det_submatrix_equiv_self, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2; ext x y
  rcases x with i | t <;> rcases y with i' | t' <;>
    simp [Matrix.mul_apply]
