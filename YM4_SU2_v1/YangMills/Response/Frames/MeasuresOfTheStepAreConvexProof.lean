import YangMills.Response.Frames.ChartVariationOnABond
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
namespace YangMills.Construction.ColdStepAtMirrorFrames.ExponentConvexity
open BlockAverages
theorem frameCoordField_chart_bounds {T : StepParameters} {F : BlockFrame} {V : F.GaugeField F.top}
    {C x : ℝ} {star : Bool} {m : ℕ} (hσ : 0 ≤ T.σ) (hFL : F.blockSide = T.L)
    (hsize : C * T.σ + T.σ / 64 ≤ 1 / (64 * (T.L : ℝ))) (hcont : C * T.σ + 5 * (T.L : ℝ) * (T.σ / 64) ≤ 1 / 2)
    (hs : FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk m V)
    {ω : ℝ} (hx : 1 ≤ x) (hn : FrameSlopes T.a T.chainParams.ρA T.chainParams.δ₂ C ω x m V) :
    IsChartBasePoint T (frameCoordField star T.a T.chainParams.ρA m V) V ∧
    ∀ (b : ChordBond F) (e : BondVector), ‖e‖ = 1 →
      x * |bondPartialDeriv (chartedEnergyAt T.a (frameCoordField star T.a T.chainParams.ρA m V) V) b 0 e| ≤ 1 := by
  refine ⟨⟨hs.norm_add_le, fun b hb => ?_, fun p hp => ?_, fun c h π hh => ?_⟩,
    mul_abs_bondPartialDeriv_le_one (fun b hb e he => ?_)⟩
  · exact (add_le_add (hs.norm_le b hb) (le_refl (T.σ / 64))).trans hsize
  · exact (hs.small_curvature p hp).trans_le
      (mul_le_mul_of_nonneg_right (by split <;> norm_num) hσ)
  · exact (add_le_add (hs.holonomy_ratio c h π (hFL ▸ hh)) (le_refl (5 * T.L * (T.σ / 64)))).trans hcont
  · refine (mul_le_mul_of_nonneg_right (show x ≤ x ^ 2 by nlinarith) (abs_nonneg _)).trans ?_
    have h := (hn (if star then 0 else 1) (by cases star <;> simp)).norm_sq_le b hb e he
    cases star <;> simpa [Interpolation.interpolatedSlope, Interpolation.interpolatedFrame] using! h
theorem exponentConvexity_holds (hA : ConvexAboveChartPoint) (hFr : FrameBoundsEventually) : exponentConvexityStatement := by
  apply EventuallyInParameters.mono_ordered (EventuallyInParameters.and hA hFr)
  rintro T hT ⟨hAt, _, _, _, _, _, _, _, _, _, _, hsz, hcn, _, hy1, _, hframes⟩
  intro t x f F V star ν hx hrow hF hV hν0 hν1
  obtain ⟨_, hsm, hst, _⟩ := hframes t x F V hx hF hV
  obtain ⟨hpt, hslope⟩ := frameCoordField_chart_bounds (T := T) hT.σ_pos.le hF.1 hsz hcn
    (hsm star) (hy1.trans hx) hst
  exact (hAt t x f F V _ ν hx ⟨hrow.smooth, hrow.decay⟩ hF hV hpt hslope hν0 hν1).1
end YangMills.Construction.ColdStepAtMirrorFrames.ExponentConvexity
