import Solution.GaugeGroups.ColourAlgebra  import Solution.Geometry.Hessians.CriticalGraph
noncomputable section  namespace YangMills.GaugeGroups  open scoped RealInnerProductSpace Matrix  open ColourJet  namespace GaugeGroup  variable [GaugeGroup]
def ad (X : Mat) : Mat →ₗ[ℝ] Mat where
  toFun Y := X * Y - Y * X
  map_add' Y Z := by simp only [mul_add, add_mul]; abel
  map_smul' r Y := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]
theorem ad_apply_eq_lie (X Y : Mat) : ad X Y = ⁅X, Y⁆ := (Ring.lie_def X Y).symm
def adjointColourMatrix (X : Mat) : Matrix (Fin dim) (Fin dim) ℝ := Matrix.of fun a b => ⟪(lieBasis a : Mat), ad X (lieBasis b : Mat)⟫
def representationColourMatrix (X : Mat) : Matrix (Fin dim) (Fin dim) ℝ := Matrix.of fun a b => ⟪X * (lieBasis a : Mat), X * (lieBasis b : Mat)⟫
theorem adjointColourMatrix_apply (X : Mat) (a b : Fin dim) : adjointColourMatrix X a b = ⟪(lieBasis a : Mat), ad X (lieBasis b : Mat)⟫ := rfl
theorem representationColourMatrix_apply (X : Mat) (a b : Fin dim) : representationColourMatrix X a b = ⟪X * (lieBasis a : Mat), X * (lieBasis b : Mat)⟫ := rfl
theorem transpose_adjointColourMatrix {X : Mat} (hX : X ∈ lieAlgebra) : (adjointColourMatrix X)ᵀ = -adjointColourMatrix X := by ext a b; rw [Matrix.transpose_apply, Matrix.neg_apply, adjointColourMatrix_apply, adjointColourMatrix_apply, ad_apply_eq_lie, ad_apply_eq_lie, real_inner_comm ⁅X, (lieBasis a : Mat)⁆ (lieBasis b : Mat), inner_lie_left (star_eq_neg_of_mem_lieAlgebra hX)]
theorem trace_adjointColourMatrix {X : Mat} (hX : X ∈ lieAlgebra) : (adjointColourMatrix X).trace = 0 := by have h := congrArg Matrix.trace (transpose_adjointColourMatrix hX); rw [Matrix.trace_transpose, Matrix.trace_neg] at h; linarith
theorem transpose_representationColourMatrix (X : Mat) : (representationColourMatrix X)ᵀ = representationColourMatrix X := by ext a b; exact real_inner_comm (X * (lieBasis a : Mat)) (X * (lieBasis b : Mat))
abbrev HasColourJetAlong (X : Mat) {J I : Type*} (F : ℝ → Matrix (J × Fin dim) (I × Fin dim) ℝ) (c : Coefficients J I) : Prop := HasColourJet (adjointColourMatrix X) (representationColourMatrix X) F c
namespace HasColourJetAlong  variable {X : Mat} {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem transpose (hX : X ∈ lieAlgebra) {F : ℝ → Matrix (J × Fin dim) (I × Fin dim) ℝ} {c : Coefficients J I} (hF : HasColourJetAlong X F c) : HasColourJetAlong X (fun s => (F s)ᵀ) c.transpose := HasColourJet.transpose (transpose_adjointColourMatrix hX) (transpose_representationColourMatrix X) hF
omit [Fintype J] [DecidableEq J] in
theorem deriv_logDet_eq_zero (hX : X ∈ lieAlgebra) {F : ℝ → Matrix (I × Fin dim) (I × Fin dim) ℝ} {c : Coefficients I I} (hF : HasColourJetAlong X F c) (hc : 0 < c.constant.det) : deriv (fun s => Real.log (F s).det) 0 = 0 := HasColourJet.deriv_logDet_eq_zero hF hc (trace_adjointColourMatrix hX)
