import YangMills.Polymers.Chessboard.BoundsOnWilsonsMass
import YangMills.Flow.Observables.SharesOfALevelAreBoundedProof
open MeasureTheory
namespace YangMills.Construction.ReflectedCopies
open TorusFields TorusFrame TorusLumps ClusterExpansionOfAStep HaarBalls BlockAverages
/-- Integrate a pointwise lower bound over the ball of radius c / √x.
Its Haar mass accounts for the same logarithmic loss in both partition functions. -/
theorem logMass_nearOne {n : ℕ} [NeZero n] {f : TorusField n → ℝ} {x c c' V₀ D : ℝ}
    (hx : 1 ≤ x) (hc : 0 < c) (hc1 : c ≤ 1) (hc' : 0 < c')
    (hball : ∀ e : ℝ, 0 < e → e ≤ 1 → c' * e ^ 3 ≤ (haarUnit (closedBallAtOne e)).toReal)
    (hv : 0 < V₀) (hI : Integrable f (fieldHaar n)) (hf : ∀ W, 0 < f W)
    (hpoint : ∀ e : ℝ, 0 < e → e ≤ c → x * e ^ 2 = c ^ 2 → ∀ W : TorusField n,
      (∀ z μ ν, curvature W z μ ν ≤ 4 * e) → V₀ * Real.exp (-(D * (n : ℝ) ^ 4)) ≤ f W) :
    0 < (∫ W, f W ∂fieldHaar n) ∧ Real.log V₀ - (D - 4 * Real.log c' - 12 * Real.log c + 6 * Real.log x) * (n : ℝ) ^ 4 ≤
        Real.log (∫ W, f W ∂fieldHaar n) := by
  have hs := Real.one_le_sqrt.mpr hx
  have hs0 : 0 < Real.sqrt x := zero_lt_one.trans_le hs
  set e := c / Real.sqrt x with hedef
  have he : 0 < e := div_pos hc hs0
  have hec : e ≤ c := div_le_self hc.le hs
  have heq : x * e ^ 2 = c ^ 2 := by rw [hedef, div_pow, Real.sq_sqrt (zero_lt_one.trans_le hx).le]; field_simp
  have hK : 0 < V₀ * Real.exp (-(D * (n : ℝ) ^ 4)) := mul_pos hv (Real.exp_pos _)
  have hfin := ResponseInTheExpansion.StageMass.lower_integral_nearOne
    (by positivity) (hball e he (hec.trans hc1)) hK.le hI (fun W => (hf W).le)
    fun W hW => hpoint e he hec heq W fun _ _ _ =>
      ResponseInTheExpansion.StageMass.norm_plaquette_word_sub_one_le _ _ _ _ (hW _ _) (hW _ _) (hW _ _) (hW _ _)
  have hpos : 0 < (∫ W, f W ∂fieldHaar n) := lt_of_lt_of_le (by positivity) hfin; refine ⟨hpos, ?_⟩
  have hlog := Real.log_le_log (by positivity) hfin
  rw [Real.log_mul hK.ne' (by positivity), Real.log_pow, Real.log_mul hv.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_mul hc'.ne' (by positivity), Real.log_pow] at hlog
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 4 := by simp [TorusSite, ZMod.card]
  have hle : Real.log e = Real.log c - Real.log x / 2 := by
    rw [hedef, Real.log_div hc.ne' hs0.ne', Real.log_sqrt (zero_le_one.trans hx)]
  rw [hle] at hlog; push_cast at hlog
  rw [hcard] at hlog; linarith only [hlog]

theorem wilsonPartitionBounds (hH : HaarMassCubicLowerBound) : WilsonPartitionBounds := by
  obtain ⟨c', hc', hball⟩ := hH; refine ⟨128 - 4 * Real.log c', fun β hβ n _ => ?_⟩
  have hβ0 : 0 < β := by linarith
  set f : TorusField n → ℝ := fun U => Real.exp (-β * wilsonAction Finset.univ U) with hf
  have hcont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonAction _))
  have hA0 (U : TorusField n) : 0 ≤ wilsonAction Finset.univ U :=
    Finset.sum_nonneg fun p _ => plaquetteEnergy_nonneg U _ _ _
  have hf1 (U) : f U ≤ 1 := Real.exp_le_one_iff.mpr (show -β * wilsonAction Finset.univ U ≤ 0 by nlinarith [hA0 U])
  have hfpos (U) : 0 < f U := Real.exp_pos _
  have hI : Integrable f (fieldHaar n) := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ : wilsonPartition β n = ∫ U, f U ∂(fieldHaar n) :=
    integral_congr_ae (Filter.Eventually.of_forall fun U => by simp [wilsonWeight, hf, NeZero.ne n])
  have hpoint (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (hβε : β * ε ^ 2 = 1 ^ 2)
      (U : TorusField n) (hU : ∀ z μ ν, curvature U z μ ν ≤ 4 * ε) : 1 * Real.exp (-(128 * (n : ℝ) ^ 4)) ≤ f U := by
    rw [one_mul]; refine Real.exp_le_exp.mpr ?_
    calc
      _ = -β * (8 * (4 * ε) ^ 2 * (n : ℝ) ^ 4) := by linear_combination (128 * (n : ℝ) ^ 4) * hβε
      _ ≤ _ := mul_le_mul_of_nonpos_left
        (wilsonAction_le_of_curvature U _ fun x μ ν _ => hU x μ ν) (neg_nonpos.mpr hβ0.le)
  obtain ⟨hpos, hlog⟩ := logMass_nearOne (D := 128) hβ one_pos le_rfl hc' hball one_pos hI hfpos hpoint
  rw [hZ]; refine ⟨hpos, ?_, ?_⟩
  · exact (integral_mono hI (integrable_const 1) hf1).trans_eq (by simp)
  · simpa only [Real.log_one, mul_zero, sub_zero, zero_sub] using hlog
end YangMills.Construction.ReflectedCopies
