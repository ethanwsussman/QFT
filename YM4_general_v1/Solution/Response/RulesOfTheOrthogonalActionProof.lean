import Solution.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  import Solution.Continuum.Tests.SharpNormOfATestFunctionAndNeighbourhoodsOfDisjointCompactSetsProof  import Solution.Gibbs.Reflection.ReflectionFormsAndContraction  import Solution.Polymers.Reflection.ReconstructionOfAFunctionalProof  import Solution.Response.Reflection.MovingTestFunctionsProof  set_option autoImplicit false
open Matrix MeasureTheory  namespace YangMills.Construction  open Orthogonal SeparatedTuples  namespace OrthogonalAction  open InfiniteLattice (AmbientSpace)  namespace Laws
theorem matMap_mul (Q Q' : orthogonalGroupFour) (x : AmbientSpace) : matMap (Q * Q') x = matMap Q (matMap Q' x) := show (Q.1 * Q'.1) *ᵥ x = Q.1 *ᵥ (Q'.1 *ᵥ x) by rw [Matrix.mulVec_mulVec]
theorem matMap_one (x : AmbientSpace) : matMap 1 x = x := show (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x = x by rw [Matrix.one_mulVec]
theorem matMap_matMap_inv (Q : orthogonalGroupFour) (x : AmbientSpace) : matMap Q (matMap Q⁻¹ x) = x := by rw [← matMap_mul, mul_inv_cancel, matMap_one]
theorem contDiff_matMap (Q : orthogonalGroupFour) : ContDiff ℝ 1 (matMap Q) := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q.1)).contDiff
noncomputable def matHomeomorph (Q : orthogonalGroupFour) : AmbientSpace ≃ₜ AmbientSpace :=
  ⟨⟨matMap Q,matMap Q⁻¹,fun x => by simpa using matMap_matMap_inv Q⁻¹ x,matMap_matMap_inv Q⟩,
   (contDiff_matMap Q).continuous,(contDiff_matMap Q⁻¹).continuous⟩
theorem push_matMap_coe (Q : orthogonalGroupFour) (X : SepTuple) : (push (matMap Q) X).1 = X.1.map (orthogonalAct Q) := by have hinv : invMap (matMap Q) = matMap Q⁻¹ := Function.invFun_eq_of_injective_of_rightInverse (f := matMap Q) (matHomeomorph Q).injective (matMap_matMap_inv Q); have h : pushList (matMap Q) X.1 = X.1.map (orthogonalAct Q) := (by rw [pushList, hinv]; rfl); have hs : IsDisjointlySupported (pushList (matMap Q) X.1) := (by rw [h]; exact ReflectionPositivity.RepresentativeCovariance.isDisjointlySupported_map_comp (matHomeomorph Q) (contDiff_matMap Q⁻¹) X.2); unfold push; rwa [dif_pos hs]
theorem measurePreserving_matMap (Q : orthogonalGroupFour) : MeasurePreserving (matMap Q) volume volume := ⟨(contDiff_matMap Q).continuous.measurable, by
  have hd : |Q.val.det| = 1 := (Real.norm_eq_abs _).symm.trans (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary (A:=Q.val) Q.property))
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (Matrix.UnitaryGroup.det_isUnit Q).ne_zero; rw [abs_inv,hd,inv_one,ENNReal.ofReal_one,one_smul] at h; exact h⟩
theorem integral_orthogonalAct (Q : orthogonalGroupFour) (f : RealValued) : ∫ x, orthogonalAct Q f x = ∫ x, f x := (measurePreserving_matMap Q⁻¹).integral_comp (matHomeomorph Q⁻¹).measurableEmbedding f
