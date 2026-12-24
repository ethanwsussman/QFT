import YangMills.Expansion.Coupling.CoefficientOfALocalDensityProof
import YangMills.Response.Coupling.BlockMaps
namespace YangMills.Construction.RunningCouplingSlope
open TorusFields TorusLumps SlopeCoefficient LocalDensityCoefficient Filter Topology

/-- A single finite difference in frequency at the trivial gauge field.
Subtracting the zero mode inside the sum avoids a separate rate for the zero mode. -/
noncomputable def finiteProbe (H : GaugeTotal) (s : ℕ) [NeZero s] (t : ℝ) : ℝ :=
  ∑ x : TorusSite s, hessianAtTrivial H s (0, secondAxis) (x, secondAxis)
    quaternionI quaternionI * ((Real.cos (t * (siteCoords x 0 : ℝ)) - 1) / t ^ 2)

private theorem probe_factor_le {w : Fin 4 → ℤ} {t : ℝ} (ht : t ≠ 0) :
    |(Real.cos (t * (w 0 : ℝ)) - 1) / t ^ 2| ≤ (1 + (offsetNorm w : ℝ)) ^ 4 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := t * (w 0 : ℝ))
  have h2 := Real.cos_le_one (t * (w 0 : ℝ))
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hw : (w 0 : ℝ) ^ 2 ≤ (1 + (offsetNorm w : ℝ)) ^ 4 := by
    calc
      _ = |(w 0 : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (1 + (offsetNorm w : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le_offsetNorm w 0).trans (by linarith)) 2
      _ ≤ _ := pow_le_pow_right₀ (by simp) (by norm_num)
  rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2, abs_of_nonpos (by linarith)]
  rw [mul_pow] at h1; nlinarith [mul_le_mul_of_nonneg_left hw ht2.le, mul_nonneg ht2.le (sq_nonneg (w 0 : ℝ))]

/-- The slope is the limit of the probe for any simultaneous growth of
torus side and decay of frequency, with fixed chain length. -/
theorem finiteProbe_tendsto {H : GaugeTotal} {v : ℝ} (hv : HasSlopeCoefficient atTop H v) {s : ℕ → ℕ}
    [∀ n, NeZero (s n)] (hs : Tendsto s atTop atTop) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] 0)) :
    Tendsto (fun n => finiteProbe H (s n) (t n)) atTop (𝓝 v) := by
  classical
  obtain ⟨K,hK,hv⟩ := hv; obtain ⟨M, θ, hθ, hM⟩ := hK.exp_decay
  let G (n : ℕ) (x : TorusSite (s n)) := hessianAtTrivial H (s n) (0, secondAxis)
      (x, secondAxis) quaternionI quaternionI * ((Real.cos (t n * (siteCoords x 0 : ℝ)) - 1) / t n ^ 2)
  rw [← hv.tsum_eq]
  suffices h : Tendsto (fun n => ∑ᶠ x, G n x) atTop (𝓝 (∑' w, secondMomentTerm K w)) by
    simpa only [finsum_eq_sum_of_fintype, G, finiteProbe] using h
  refine tendsto_site_sum hs G (B := fun w => |M| * expPolyWeight θ w) ((summable_expPolyWeight hθ).mul_left _)
    (fun w => mul_nonneg (abs_nonneg _) (expPolyWeight_nonneg θ w)) ?_ ?_
  · intro w; have hk := (hK.tendsto_kernel (0, secondAxis) (w, secondAxis) quaternionI quaternionI).comp hs
    rw [TopAux.inner_quaternionUnitI_self, one_mul] at hk
    have hp := hk.mul (((Calculus.tendsto_one_sub_cos_mul_div_sq (w 0 : ℝ)).comp ht).neg)
    rw [show secondMomentTerm K w = K (0, secondAxis) (w, secondAxis) * -((w 0 : ℝ)^2 / 2)
          by unfold secondMomentTerm; ring]
    refine hp.congr' ?_; filter_upwards [hs.eventually_gt_atTop (2 * offsetNorm w + 1)] with n hn
    have hz : (siteOfInt 0 : TorusSite (s n)) = 0 := by ext i; simp [siteOfInt]
    simp only [G, Function.comp, bondFrom, zero_add, hz, siteCoords_siteOfInt hn]; ring
  · filter_upwards [hs.eventually hM, ht.eventually self_mem_nhdsWithin] with n hn ht0 x
    change t n ≠ 0 at ht0
    have hbd := hn (0, secondAxis) (x, secondAxis) quaternionI quaternionI
      FamilyNorms.norm_quaternionI FamilyNorms.norm_quaternionI
    simp only [LocalDensityCoefficient.supDist_zero_left] at hbd
    unfold G; rw [Real.norm_eq_abs, abs_mul, expPolyWeight, ← mul_assoc]
    exact mul_le_mul (hbd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
      (probe_factor_le ht0) (abs_nonneg _) (by positivity)

end YangMills.Construction.RunningCouplingSlope
