import YangMills.Gibbs.Tests.CubicGroupAndHypercubicMapsKeepingTheTimeAxis
import YangMills.Continuum.Tests.SharpNormOfATestFunctionAndNeighbourhoodsOfDisjointCompactSetsProof
import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
import YangMills.Continuum.Tests.RulesOfTheOrthogonalAction
import YangMills.Polymers.Fields.FivePointInequality
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
import YangMills.Response.Reflection.FactsOnSeparatedTuplesOfFourSpaceProof
open Matrix MeasureTheory
namespace YangMills.Construction
open Orthogonal SeparatedTuples
namespace OrthogonalAction
open InfiniteLattice (AmbientSpace)
namespace Laws
theorem matMap_mul (Q Q' : orthogonalGroupFour) (x : AmbientSpace) :
    matMap (Q * Q') x = matMap Q (matMap Q' x) := show (Q.1 * Q'.1) *ᵥ x = Q.1 *ᵥ (Q'.1 *ᵥ x) by
  rw [Matrix.mulVec_mulVec]
theorem matMap_one (x : AmbientSpace) : matMap 1 x = x := show (1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ x = x by
  rw [Matrix.one_mulVec]
theorem matMap_matMap_inv (Q : orthogonalGroupFour) (x : AmbientSpace) :
    matMap Q (matMap Q⁻¹ x) = x := by rw [← matMap_mul, mul_inv_cancel, matMap_one]
theorem contDiff_matMap (Q : orthogonalGroupFour) : ContDiff ℝ 1 (matMap Q) :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q.1)).contDiff
noncomputable def matHomeomorph (Q : orthogonalGroupFour) : AmbientSpace ≃ₜ AmbientSpace where
  toFun := matMap Q
  invFun := matMap Q⁻¹
  left_inv x := by rw [← matMap_mul, inv_mul_cancel, matMap_one]
  right_inv := matMap_matMap_inv Q
  continuous_toFun := (contDiff_matMap Q).continuous
  continuous_invFun := (contDiff_matMap Q⁻¹).continuous
theorem push_matMap_coe (Q : orthogonalGroupFour) (X : SepTuple) :
    (push (matMap Q) X).1 = X.1.map (orthogonalAct Q) := by
  have hinv : invMap (matMap Q) = matMap Q⁻¹ := Function.invFun_eq_of_injective_of_rightInverse (f := matMap Q)
      (matHomeomorph Q).injective (matMap_matMap_inv Q)
  have h : pushList (matMap Q) X.1 = X.1.map (orthogonalAct Q) := by rw [pushList, hinv]; rfl
  have hs : IsDisjointlySupported (pushList (matMap Q) X.1) := by
    rw [h]
    exact ReflectionPositivity.RepresentativeCovariance.isDisjointlySupported_map_comp
      (matHomeomorph Q) (contDiff_matMap Q⁻¹) X.2
  unfold push; rwa [dif_pos hs]
theorem measurePreserving_matMap (Q : orthogonalGroupFour) :
    MeasurePreserving (matMap Q) volume volume := ⟨(contDiff_matMap Q).continuous.measurable, by
  have hsq := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 Q.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hsq; have hd := left_ne_zero_of_mul_eq_one hsq
  have habs : |(Q.1.det)⁻¹| = 1 := by rw [abs_inv, ← Real.sqrt_sq_eq_abs, sq, hsq, Real.sqrt_one, inv_one]
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi hd; rw [habs, ENNReal.ofReal_one, one_smul] at this
  exact this⟩
theorem integral_orthogonalAct (Q : orthogonalGroupFour) (f : RealValued) : ∫ x, orthogonalAct Q f x = ∫ x, f x :=
  (measurePreserving_matMap Q⁻¹).integral_comp (matHomeomorph Q⁻¹).measurableEmbedding f
end Laws
end OrthogonalAction
end YangMills.Construction
