import YangMills.Polymers.Contours.LeastLogOfTheGroup
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
namespace RightTranslationSmooth
def imaginaryPartCLM : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap imaginaryPartLinear
end RightTranslationSmooth

-- Differentiate the same logarithm chart along every right translate, including
-- the translate at the identity. The cut locus is outside the open π-ball.
open RightTranslationSmooth QuaternionLog in
theorem rightTranslationSmooth_holds : rightTranslationSmooth := by
  let E (w : imaginaryQuaternions) := (expUnit w : ℍ[ℝ])
  let L (q : ℍ[ℝ]) := imaginaryPartCLM (polarLog q)
  let Th (w : imaginaryQuaternions) : imaginaryQuaternions →L[ℝ] imaginaryQuaternions :=
    (fderiv ℝ L (E w)).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (E w)).comp imaginaryQuaternions.subtypeL)
  have hL (g : UnitQuaternion) : L g = ⟨unitQuaternionLog g, re_unitQuaternionLog g⟩ := by
    unfold L polarLog; rw [BlockLines.polarUnit_coe]
    exact Subtype.ext (imaginaryPartLinear_coe_of_re_eq_zero _ (re_unitQuaternionLog g))
  have hLE (w : imaginaryQuaternions) (hw : ‖w‖ < Real.pi) : L (E w) = w := by
    unfold E; rw [hL]
    refine QuaternionExp.expUnitLipschitzInjective_holds.2 _ _ ?_ hw (expUnit_unitQuaternionLog _)
    change ‖unitQuaternionLog (expUnit w)‖ < Real.pi; change ‖(w : ℍ[ℝ])‖ < Real.pi at hw
    rwa [norm_unitQuaternionLog, GaugeFixing.re_coe_expUnit, Real.arccos_cos (norm_nonneg _) hw.le]
  have hlog (w : imaginaryQuaternions) (hw : ‖w‖ < Real.pi) : ContDiffAt ℝ 40 L (E w) := by
    have ha : (polarUnit (E w) : ℍ[ℝ]).re ≠ -1 := by
      unfold E; rw [BlockLines.polarUnit_coe, GaugeFixing.re_coe_expUnit]
      change ‖(w : ℍ[ℝ])‖ < Real.pi at hw
      simpa only [Real.cos_pi] using (Real.cos_lt_cos_of_nonneg_of_le_pi (norm_nonneg _) le_rfl hw).ne'
    exact imaginaryPartCLM.contDiff.contDiffAt.comp (E w)
      (contDiffAt_polarLog (coe_unitQuaternion_ne_zero (expUnit w)) ha)
  have hE : ContDiff ℝ ((4 : ℕ) : WithTop ℕ∞) E :=
    (contDiff_quaternion_exp (k := (4 : ℕ))).comp imaginaryQuaternions.subtypeL.contDiff
  have hsmooth (w : imaginaryQuaternions) (hw : ‖w‖ < Real.pi) : ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) Th w := by
    have hd := ((hlog w hw).fderiv_right (m := 4) (by norm_num)).comp w hE.contDiffAt
    exact hd.clm_comp (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp hE).contDiffAt.clm_comp contDiffAt_const)
  have : ProperSpace imaginaryQuaternions := FiniteDimensional.proper_real imaginaryQuaternions
  have hπ (w : imaginaryQuaternions) (hw : ‖w‖ ≤ 1) : ‖w‖ < Real.pi := lt_of_le_of_lt hw (by linarith [Real.pi_gt_three])
  obtain ⟨C, hC, hbound⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := 4)
    (F := Th) (isCompact_closedBall (0 : imaginaryQuaternions) 1) (fun w hw => hsmooth w (hπ w (by simpa using hw)))
  refine ⟨Th, C, hC.le, fun w X hw => ?_, hsmooth, fun w j hw hj => hbound j hj w (by simpa using hw)⟩
  intro φ Y h0 hφ; let p (t : ℝ) := E (φ t)
  let g (t : ℝ) := expUnit (φ t) * expUnit (t • X); let q (t : ℝ) : ℍ[ℝ] := g t
  have hp0 : p 0 = E w := congrArg E h0
  have hq0 : q 0 = E w := by simp [q, g, E, h0, expUnit_at_zero]
  refine ⟨fun t => L (q t), by simp only [hq0, hLE w hw], ?_, fun t => ?_⟩
  · let D := fderiv ℝ L (E w)
    have hD : HasFDerivAt L D (E w) := ((hlog w hw).differentiableAt (by norm_num)).hasFDerivAt
    have hp : DifferentiableAt ℝ p 0 := (hE.differentiable (by norm_num) _).comp 0 hφ.differentiableAt
    have he : D (deriv p 0) = Y := by
      have hDp : HasFDerivAt L D (p 0) := by rw [hp0]; exact hD
      refine (hDp.comp_hasDerivAt 0 hp.hasDerivAt).unique (hφ.congr_of_eventuallyEq ?_)
      have hπ : ‖φ 0‖ < Real.pi := by rwa [h0]
      filter_upwards [hφ.continuousAt.tendsto.norm.eventually_lt_const hπ] with t ht using hLE _ ht
    have hq : HasDerivAt q (deriv p 0 + E w * (X : ℍ[ℝ])) 0 := by
      have hX : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : ℍ[ℝ]))) (X : ℍ[ℝ]) 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : ℍ[ℝ]) (0 : ℝ)
      simpa only [zero_smul, NormedSpace.exp_zero, mul_one, hp0] using! hp.hasDerivAt.mul hX
    have hDq : HasFDerivAt L D (q 0) := by rw [hq0]; exact hD
    exact (hDq.comp_hasDerivAt 0 hq).congr_deriv (by rw [map_add, he] <;> rfl)
  · change expUnit (L (g t)) = g t; rw [hL]; exact expUnit_unitQuaternionLog _
end YangMills.Construction.Interpolation
end
