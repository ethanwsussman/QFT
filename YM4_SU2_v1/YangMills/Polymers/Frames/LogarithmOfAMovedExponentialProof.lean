import YangMills.Minimizers.Chains.LogarithmNearOne
import YangMills.Polymers.Frames.SitesOfABlock
noncomputable section
open scoped Quaternion ContDiff
open YangMills.Construction.BlockAverages NormedSpace
open YangMills.Construction.QuaternionLog (qlog qlog_one qlogRadii_spec rightRadius re_qlog
  hasStrictFDerivAt_qlog_one)
namespace YangMills.Construction.ColdStepAtMirrorFrames
def imaginaryPartLinear : ℍ[ℝ] →ₗ[ℝ] imaginaryQuaternions where
  toFun q := ⟨q - (q.re : ℍ[ℝ]), by show (q - (q.re : ℍ[ℝ])).re = 0; simp⟩
  map_add' a b := by apply Subtype.ext; ext <;> simp
  map_smul' c a := by apply Subtype.ext; ext <;> simp
theorem imaginaryPartLinear_coe_of_re_eq_zero (q : ℍ[ℝ]) (hq : q.re = 0) :
    ((imaginaryPartLinear q : imaginaryQuaternions) : ℍ[ℝ]) = q := show q - (q.re : ℍ[ℝ]) = q by
  simp [hq]
theorem contDiff_quaternion_exp {k : WithTop ℕ∞} : ContDiff ℝ k (exp : ℍ[ℝ] → ℍ[ℝ]) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
private abbrev LogArgs := imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions
open ContinuousLinearMap in
private def leftExponent : LogArgs →L[ℝ] ℍ[ℝ] := imaginaryQuaternions.subtypeL.comp (fst ℝ _ _)
open ContinuousLinearMap in
private def middleExponent : LogArgs →L[ℝ] ℍ[ℝ] := imaginaryQuaternions.subtypeL.comp ((fst ℝ _ _).comp (snd ℝ _ _))
open ContinuousLinearMap in
private def rightExponent : LogArgs →L[ℝ] ℍ[ℝ] := -(imaginaryQuaternions.subtypeL.comp ((snd ℝ _ _).comp (snd ℝ _ _)))
def conjugatedExpProduct (z : LogArgs) : ℍ[ℝ] := exp (leftExponent z) * exp (middleExponent z) * exp (rightExponent z)
theorem smooth_conjugatedExpProduct {k : WithTop ℕ∞} : ContDiff ℝ k conjugatedExpProduct :=
  ((contDiff_quaternion_exp.comp leftExponent.contDiff).mul (contDiff_quaternion_exp.comp middleExponent.contDiff)).mul
    (contDiff_quaternion_exp.comp rightExponent.contDiff)
theorem contDiff_conjugatedExpProduct : ContDiff ℝ 3 conjugatedExpProduct := smooth_conjugatedExpProduct
theorem conjugatedExpProduct_diagonalTriple (a : imaginaryQuaternions) :
    conjugatedExpProduct (diagonalTriple a) = 1 := by
  have h : expUnit a * expUnit 0 * expUnit (-a) = 1 := by
    rw [BlockAverages.expUnit_at_zero, BlockAverages.expUnit_line_neg, mul_one, mul_inv_cancel]
  exact congrArg (fun q : UnitQuaternion => (q : ℍ[ℝ])) h
theorem fderiv_conjugatedExpProduct_zero (z : LogArgs) :
    fderiv ℝ conjugatedExpProduct 0 z = (z.1 : ℍ[ℝ]) + (z.2.1 : ℍ[ℝ]) - (z.2.2 : ℍ[ℝ]) := by
  have derivative (ℓ : LogArgs →L[ℝ] ℍ[ℝ]) : HasFDerivAt (fun y => exp (ℓ y)) ℓ 0 := by
    have h0 : HasFDerivAt (exp : ℍ[ℝ] → ℍ[ℝ]) (1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (ℓ 0) := by
      rw [map_zero]; exact hasFDerivAt_exp_zero (𝕂 := ℝ)
    exact (h0.comp (0 : LogArgs) ℓ.hasFDerivAt).congr_fderiv (by ext x <;> rfl)
  have hf : conjugatedExpProduct = ((fun y => exp (leftExponent y)) * fun y => exp (middleExponent y)) *
      fun y => exp (rightExponent y) := rfl
  rw [hf, (((derivative leftExponent).mul' (derivative middleExponent)).mul' (derivative rightExponent)).fderiv]
  simp [leftExponent, middleExponent, rightExponent, sub_eq_add_neg] <;> abel
theorem expUnit_log_conjugatedExpProduct (z) (hz : ‖conjugatedExpProduct z - 1‖ < rightRadius) : expUnit
    (imaginaryPartLinear (qlog (conjugatedExpProduct z))) = expUnit z.1 * expUnit z.2.1 * (expUnit z.2.2)⁻¹ := by
  rw [← BlockAverages.expUnit_line_neg]; apply Subtype.ext
  change exp ((imaginaryPartLinear (qlog (conjugatedExpProduct z)) : imaginaryQuaternions) : ℍ[ℝ]) =
    conjugatedExpProduct z
  rw [imaginaryPartLinear_coe_of_re_eq_zero _ (re_qlog (g := conjugatedExpProduct z)
    (BlockAverages.norm_coe_unitQuaternion
    (expUnit z.1 * expUnit z.2.1 * expUnit (-z.2.2))) hz),
    qlogRadii_spec.exp_qlog _ hz]
local instance normedAlgebraRatQuaternion : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
open YangMills.Construction.QuaternionLog (hasFDerivAt_exp_zero_refl exp_zero_eq_one) in
theorem analyticAt_qlog_one : AnalyticAt ℝ qlog 1 := by
  have hω : ContDiffAt ℝ ω (exp : ℍ[ℝ] → ℍ[ℝ]) 0 := (exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt
  have := hω.to_localInverse hasFDerivAt_exp_zero_refl (by simp)
  rw [exp_zero_eq_one] at this; exact this.analyticAt
theorem conjugatedExpLogSmooth_holds : ConjugatedExpLogSmooth := by
  let V₁ := Metric.ball (1 : ℍ[ℝ]) rightRadius; have hVo : IsOpen V₁ := Metric.isOpen_ball
  have h1V : (1 : ℍ[ℝ]) ∈ V₁ := Metric.mem_ball_self qlogRadii_spec.right_pos
  have hV {q : ℍ[ℝ]} (hq : q ∈ V₁) : ‖q - 1‖ < rightRadius := by simpa [V₁, Metric.mem_ball, dist_eq_norm] using hq
  let P : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap imaginaryPartLinear
  let Θ : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions → imaginaryQuaternions :=
    fun z => P (qlog (conjugatedExpProduct z))
  let U : Set (imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) := conjugatedExpProduct ⁻¹' V₁
  have hUo : IsOpen U := hVo.preimage contDiff_conjugatedExpProduct.continuous
  have hdiag (a) : diagonalTriple a ∈ U := by
    show conjugatedExpProduct _ ∈ V₁; rw [conjugatedExpProduct_diagonalTriple]; exact h1V
  have hΘa : ∀ z ∈ U, ContDiffAt ℝ 3 Θ z := fun z hz =>
    P.contDiff.contDiffAt.comp z ((qlogRadii_spec.contDiffAt _ (hV hz)).comp z
      contDiff_conjugatedExpProduct.contDiffAt)
  have hΘc : ContDiffOn ℝ 3 Θ U := fun z hz => (hΘa z hz).contDiffWithinAt
  have hexp (z) (hz : z ∈ U) : expUnit (Θ z) = expUnit z.1 * expUnit z.2.1 * (expUnit z.2.2)⁻¹ :=
    expUnit_log_conjugatedExpProduct z (hV hz)
  have hΘ0 (a) : Θ (diagonalTriple a) = 0 := by
    show P (qlog (conjugatedExpProduct _)) = 0; rw [conjugatedExpProduct_diagonalTriple, qlog_one, map_zero]
  let ι : imaginaryQuaternions →L[ℝ] imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions :=
    (ContinuousLinearMap.id ℝ imaginaryQuaternions).prod
      ((0 : imaginaryQuaternions →L[ℝ] imaginaryQuaternions).prod (ContinuousLinearMap.id ℝ imaginaryQuaternions))
  have hKU : ι '' Metric.closedBall 0 1 ⊆ U := by rintro _ ⟨a, _, rfl⟩; exact hdiag a
  obtain ⟨C, hC, hbound⟩ :=
    ScaleDerivatives.exists_uniform_derivative_bound (n := 3) (F := Θ) ((isCompact_closedBall (0 : imaginaryQuaternions) 1).image ι.continuous)
      fun z hz => hΘa z (hKU hz)
  have hall (a : imaginaryQuaternions) (j : ℕ) (ha : ‖a‖ ≤ 1) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j Θ (diagonalTriple a)‖ ≤ C :=
    hbound j hj _ ⟨a, by simpa using ha, rfl⟩
  have hfd (z : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) :
      fderiv ℝ Θ 0 z = z.1 + z.2.1 - z.2.2 := by
    have hM : HasFDerivAt conjugatedExpProduct (fderiv ℝ conjugatedExpProduct 0) 0 :=
      (contDiff_conjugatedExpProduct.differentiable (by norm_num) 0).hasFDerivAt
    have hM1 : conjugatedExpProduct 0 = 1 := conjugatedExpProduct_diagonalTriple 0
    have hL' : HasFDerivAt qlog (1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (conjugatedExpProduct 0) := by
      simpa only [hM1] using hasStrictFDerivAt_qlog_one.hasFDerivAt
    have hcomp := (hL'.comp (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) hM)
    have hP := P.hasFDerivAt.comp (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) hcomp
    have hval : fderiv ℝ Θ 0 = P.comp ((1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).comp (fderiv ℝ conjugatedExpProduct 0)) := hP.fderiv
    rw [hval]; simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self, fderiv_conjugatedExpProduct_zero]
    apply Subtype.ext; show (((imaginaryPartLinear _ : imaginaryQuaternions)) : ℍ[ℝ]) = _
    rw [imaginaryPartLinear_coe_of_re_eq_zero]
    · simp
    · have hre (x : imaginaryQuaternions) : (x : ℍ[ℝ]).re = 0 := x.2
      rw [Quaternion.re_sub, Quaternion.re_add, hre, hre, hre, add_zero, sub_zero]
  have hdiagAnalytic (r) : AnalyticAt ℝ Θ (diagonalTriple r) := by
    have hq : AnalyticAt ℝ qlog (conjugatedExpProduct (diagonalTriple r)) := by
      rw [conjugatedExpProduct_diagonalTriple]; exact analyticAt_qlog_one
    have hp : AnalyticAt ℝ conjugatedExpProduct (diagonalTriple r) :=
      (smooth_conjugatedExpProduct (k := ω)).contDiffAt.analyticAt
    exact (P.analyticAt _).comp (hq.comp hp)
  have smooth : ContDiff ℝ 1 (fun a => fderiv ℝ Θ (ι a)) :=
    contDiff_iff_contDiffAt.mpr fun a =>
      ((hΘa (ι a) (hdiag a)).fderiv_right (m := 1) (by norm_num)).comp a ι.contDiff.contDiffAt
  obtain ⟨D, hD⟩ := smooth.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 1) (isCompact_closedBall _ _)
  refine ⟨Θ, U, max C (D : ℝ), hUo, hC.le.trans (le_max_left _ _), hdiag, hΘc, hexp, hΘ0,
    fun a j ha hj => (hall a j ha hj).trans (le_max_left _ _), hfd, hdiagAnalytic, fun a z ha => ?_⟩
  have h := hD.dist_le_mul a (by simpa using ha) 0 (Metric.mem_closedBall_self zero_le_one)
  simp only [map_zero, dist_eq_norm, sub_zero] at h
  exact ((fderiv ℝ Θ (ι a) - fderiv ℝ Θ 0).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (norm_nonneg _))
end YangMills.Construction.ColdStepAtMirrorFrames
end
