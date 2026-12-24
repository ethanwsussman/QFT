import YangMills.Minimizers.Chains.LogarithmNearOne
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Polymers.Frames.IntegrandOfTheColdStep
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.QuaternionLog
open BlockAverages TorusFields
def imPartLinear : ℍ[ℝ] →ₗ[ℝ] imaginaryQuaternions where
  toFun q := ⟨q.im, Quaternion.re_im q⟩
  map_add' a b := Subtype.ext (Quaternion.im_add a b)
  map_smul' c a := Subtype.ext (Quaternion.im_smul a c)
def imPartL : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap imPartLinear
theorem coe_imPartL (q : ℍ[ℝ]) : ((imPartL q : imaginaryQuaternions) : ℍ[ℝ]) = q.im := rfl
theorem contDiff_quaternionExp {k : WithTop ℕ∞} : ContDiff ℝ k (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) :=
  AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
def logNearOne : ℍ[ℝ] → imaginaryQuaternions := fun q => imPartL (qlog q)
theorem logNearOne_one : logNearOne 1 = 0 := by rw [logNearOne, qlog_one, map_zero]
theorem contDiffAt_logNearOne : ContDiffAt ℝ 3 logNearOne 1 := imPartL.contDiff.contDiffAt.comp 1 contDiffAt_qlog_one
theorem exp_logNearOne : ∀ᶠ q in nhds (1 : ℍ[ℝ]), ‖q‖ = 1 →
    NormedSpace.exp ((logNearOne q : imaginaryQuaternions) : ℍ[ℝ]) = q := by
  filter_upwards [Metric.ball_mem_nhds (1 : ℍ[ℝ]) qlogRadii_spec.right_pos] with q hq hunit
  have hnear : ‖q - 1‖ < rightRadius := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  have hre := re_qlog hunit hnear
  have him : ((imPartL (qlog q) : imaginaryQuaternions) : ℍ[ℝ]) = qlog q := by
    rw [coe_imPartL]
    ext <;> simp [hre]
  rw [logNearOne, him, qlogRadii_spec.exp_qlog q hnear]
end YangMills.Construction.QuaternionLog
namespace YangMills.Construction.BondCoordinates
open BlockAverages ColdStepAtMirrorFrames QuaternionLog TorusFields
def toImaginaryCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] imaginaryQuaternions :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
theorem toImaginary_zero : toImaginary 0 = 0 := bondImaginaryIsometry.map_zero
def bondMove (w : imaginaryQuaternions) (t : UnitQuaternion) (u : EuclideanSpace ℝ (Fin 3)) : UnitQuaternion :=
  t⁻¹ * expUnit (w + toImaginary u) * (expUnit w)⁻¹ * t
def bondLogMove (w : imaginaryQuaternions) (t : UnitQuaternion) (u : EuclideanSpace ℝ (Fin 3)) : imaginaryQuaternions :=
  logNearOne ((bondMove w t u : UnitQuaternion) : ℍ[ℝ])
/-- Extend the conjugating quaternion to an ambient coordinate for differentiation. -/
private def ambientMove (p : imaginaryQuaternions × ℍ[ℝ]) (u : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] :=
  star p.2 * NormedSpace.exp ((p.1 : ℍ[ℝ]) + (toImaginaryCLM u : ℍ[ℝ])) * star (NormedSpace.exp (p.1 : ℍ[ℝ])) * p.2
private theorem ambientMove_eq (w : imaginaryQuaternions) (t : UnitQuaternion) :
    ambientMove (w, (t : ℍ[ℝ])) = fun u => ((bondMove w t u : UnitQuaternion) : ℍ[ℝ]) := funext fun u => by
  simp only [ambientMove, bondMove, Submonoid.coe_mul, TorusFields.coe_inv_unitQuaternion]; rfl
private theorem ambientMove_smooth : ContDiff ℝ 3 (Function.uncurry ambientMove) := by
  have hw : ContDiff ℝ 3 (fun z : (imaginaryQuaternions × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 3) => (z.1.1 : ℍ[ℝ])) :=
    imaginaryQuaternions.subtypeL.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have ht : ContDiff ℝ 3 (fun z : (imaginaryQuaternions × ℍ[ℝ]) × EuclideanSpace ℝ (Fin 3) => z.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hs : ContDiff ℝ 3 (star : ℍ[ℝ] → ℍ[ℝ]) := ChartCoordinates.starCLM.contDiff
  have he : ContDiff ℝ 3 (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) := contDiff_quaternionExp
  have hu := (imaginaryQuaternions.subtypeL.comp toImaginaryCLM).contDiff.comp
    (contDiff_snd (𝕜 := ℝ) (E := imaginaryQuaternions × ℍ[ℝ]) (n := 3))
  exact (((hs.comp ht).mul (he.comp (hw.add hu))).mul (hs.comp (he.comp hw))).mul ht
private theorem bondMove_smooth (w : imaginaryQuaternions) (t : UnitQuaternion) :
    ContDiff ℝ 3 (fun u => ((bondMove w t u : UnitQuaternion) : ℍ[ℝ])) := by
  rw [← ambientMove_eq]
  have h := ambientMove_smooth.comp
    (contDiff_prodMk_right (𝕜 := ℝ) (n := 3) (F := EuclideanSpace ℝ (Fin 3)) (w, (t : ℍ[ℝ])))
  exact h
theorem bondMove_zero (w : imaginaryQuaternions) (t : UnitQuaternion) : bondMove w t 0 = 1 := by
  simp [bondMove, toImaginary_zero]
theorem contDiffAt_bondLogMove (w : imaginaryQuaternions) (t : UnitQuaternion) :
    ContDiffAt ℝ 3 (bondLogMove w t) 0 := by
  exact (show ContDiffAt ℝ 3 logNearOne ((bondMove w t 0 : UnitQuaternion) : ℍ[ℝ]) from by
    rw [bondMove_zero]
    exact contDiffAt_logNearOne).comp (0 : EuclideanSpace ℝ (Fin 3)) (bondMove_smooth w t).contDiffAt
theorem expUnit_bondLogMove (w : imaginaryQuaternions) (t : UnitQuaternion) :
    ∀ᶠ u in nhds (0 : EuclideanSpace ℝ (Fin 3)), expUnit (bondLogMove w t u) = bondMove w t u := by
  have h1 : Filter.Tendsto (fun u => ((bondMove w t u : UnitQuaternion) : ℍ[ℝ])) (nhds 0) (nhds 1) := by
    simpa [bondMove_zero] using ((bondMove_smooth w t).continuous.tendsto (0 : EuclideanSpace ℝ (Fin 3)))
  filter_upwards [h1.eventually exp_logNearOne] with u hu
  apply Subtype.ext; exact hu (norm_unitQuaternion _)
theorem exists_bound_deriv_bondLogMove : ∃ C : ℝ, 0 < C ∧ ∀ (w : imaginaryQuaternions) (t : UnitQuaternion),
    ‖w‖ ≤ 3 → (∀ u, ‖fderiv ℝ (bondLogMove w t) 0 u‖ ≤ C * ‖u‖) ∧
      ∀ u v, ‖fderiv ℝ (fderiv ℝ (bondLogMove w t)) 0 u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let K := (isCompact_closedBall (0 : imaginaryQuaternions) 3).prod isCompact_unitary_quaternion
  obtain ⟨C, hC, hb⟩ := LineCalculus.exists_bound_partial_derivatives
    (fun p u => logNearOne (ambientMove p u)) (K.prod (isCompact_singleton (x := 0))) (by
      rintro ⟨⟨w, q⟩, u⟩ ⟨⟨_, hq⟩, hu⟩; obtain rfl : u = 0 := hu
      let t : UnitQuaternion := ⟨q, hq⟩
      have h : ContDiffAt ℝ 3 logNearOne (ambientMove (w, (t : ℍ[ℝ])) 0) := by
        simp only [ambientMove_eq, bondMove_zero, Submonoid.coe_one]; exact contDiffAt_logNearOne
      exact h.comp ((w, q), 0) ambientMove_smooth.contDiffAt)
  refine ⟨C, hC, fun w t hw => ?_⟩
  simpa only [ambientMove_eq] using! LineCalculus.directions_of_iteratedFDeriv_bound
    (hb ((w, (t : ℍ[ℝ])), 0) ⟨⟨by simpa using hw, t.2⟩, rfl⟩)
end YangMills.Construction.BondCoordinates
end
