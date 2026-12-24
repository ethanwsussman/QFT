import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.JacobianOneDim
import YangMills.Polymers.Bounds.KernelsAtTheFramesBetween
import YangMills.Polymers.Bounds.ReferenceAtParameters
import YangMills.Response.Frames.ChartVariationOnABond
import YangMills.Response.Bounds.SecondMomentsOfAGaussianProof
noncomputable section
namespace YangMills.Construction
namespace ScaledVariables
open ColdStepAtMirrorFrames
def HaarGapLogTail : Prop := ∀ s : ℝ, 0 < s → haarGap s = 3 / 2 * Real.log s + haarGapTail (1 / s)
def HaarGapTailSmooth : Prop := ∃ h : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ (∀ u, 0 ≤ u → 0 < h u) ∧
    ∀ u, 0 ≤ u → haarGapTail u = -Real.log (h u)
end ScaledVariables

namespace HaarGapTailRegularity
open Set Filter Topology MeasureTheory
open scoped Interval
/-- The substitution v = t / (1 + (u/2 - 1)t) puts the whole positive part on
(0,1), with a fixed square-root weight even at u = 0. -/
private def denom (p : ℝ × ℝ) := 1 + (p.2 / 2 - 1) * p.1
private def profile (p : ℝ × ℝ) :=
  if 0 < denom p then Real.exp (-(p.1 / denom p)) / denom p ^ 3 else 0
private def weight (t : ℝ) := Real.sqrt (2 * t * (1 - t))

private theorem denom_pos {t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hu : 0 ≤ u) : 0 < denom (t, u) := by
  simp only [denom]; nlinarith [ht.2, mul_nonneg hu ht.1.le]

private theorem profile_smooth (n : ℕ) (u t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ n profile (t, u) := by
  have hd : ContDiffAt ℝ n denom (t, u) := by unfold denom; fun_prop
  rcases ht.1.eq_or_lt with h | h
  · have h0 : 0 < denom (t, u) := by simp [denom, ← h]
    refine (((contDiffAt_fst.div hd h0.ne').neg.exp).div (hd.pow 3) (pow_ne_zero _ h0.ne')).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h0)] with p hp
    simp only [profile, if_pos hp, Pi.div_apply, Pi.pow_apply, Pi.neg_apply]
  · -- At the moving edge use the smooth extension of y⁻³ exp(-1/y).
    have hf : ContDiff ℝ n (fun y : ℝ => (y⁻¹) ^ 3 * expNegInvGlue y) := by
      have he : (fun y : ℝ => (y⁻¹) ^ 3 * expNegInvGlue y) =
          fun y => ((Polynomial.X : Polynomial ℝ) ^ 3).eval y⁻¹ * expNegInvGlue y :=
        funext fun y => congrArg (· * expNegInvGlue y) (Polynomial.eval_X_pow (x := y⁻¹) 3).symm
      rw [he]; exact expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := (n : ℕ∞)) _
    have ht' : ContDiffAt ℝ n Prod.fst (t, u) := contDiffAt_fst
    refine ((hf.contDiffAt.comp (t, u) (hd.div ht' h.ne')).div (ht'.pow 3)
      (pow_ne_zero _ h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [ht'.continuousAt.eventually (lt_mem_nhds h)] with p hp
    change 0 < p.1 at hp
    change profile p = ((denom p / p.1)⁻¹ ^ 3 * expNegInvGlue (denom p / p.1)) / p.1 ^ 3
    by_cases hD : 0 < denom p
    · simp only [profile, if_pos hD, expNegInvGlue, if_neg (div_pos hD hp).not_ge, inv_div]; field_simp
    · simp [profile, hD, expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hD) hp.le)]

private theorem transform {u : ℝ} (hu : 0 ≤ u) : (∫ v in Ioi (0 : ℝ), Real.exp (-v) *
    Real.sqrt v * Real.sqrt (2 - u * v)) = ∫ t in (0 : ℝ)..1, weight t • profile (t, u) := by
  let f (t : ℝ) := t / denom (t, u)
  have hd (t) (ht : t ∈ Ioo (0 : ℝ) 1) := denom_pos ht hu
  have hder (t) (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt f (denom (t, u) ^ 2)⁻¹ (Ioo (0 : ℝ) 1) t := by
    have hD : HasDerivAt (fun v => denom (v, u)) (u / 2 - 1) t := by
      simpa [denom] using (((hasDerivAt_id' t).const_mul (u / 2 - 1)).const_add 1)
    refine HasDerivAt.hasDerivWithinAt (((hasDerivAt_id' t).fun_div hD (hd t ht).ne').congr_deriv ?_)
    rw [show 1 * denom (t, u) - t * (u / 2 - 1) = 1 by simp only [denom]; ring, one_div]
  have hm : MonotoneOn f (Ioo (0 : ℝ) 1) := by
    intro t ht s hs h
    exact (div_le_div_iff₀ (hd t ht) (hd s hs)).mpr (by simp only [denom]; linarith)
  have hs : f '' Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := by rintro _ ⟨t, ht, rfl⟩; exact div_pos ht.1 (hd t ht)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs,
    integral_image_eq_integral_deriv_smul_of_monotoneOn
      (f' := fun t => (denom (t, u) ^ 2)⁻¹) measurableSet_Ioo hder hm]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_; have hD := hd t ht
    have hgap : 2 - u * f t = 2 * (1 - t) / denom (t, u) := by
      unfold f; field_simp
      simp only [denom]; ring
    have hroot : Real.sqrt (f t) * Real.sqrt (2 - u * f t) = weight t / denom (t, u) := by
      rw [hgap]; unfold f weight
      rw [← Real.sqrt_mul (div_pos ht.1 hD).le, div_mul_div_comm,
        Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self hD.le,
        show t * (2 * (1 - t)) = 2 * t * (1 - t) by ring]
    rw [smul_eq_mul, smul_eq_mul, mul_assoc (Real.exp _), hroot, profile, if_pos hD]
    unfold f; ring
  · intro v hv; have hv0 : 0 < v := hv.1
    suffices h : 2 - u * v ≤ 0 by rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero]
    by_contra! h; apply hv.2
    let t := v / (1 - (u / 2 - 1) * v); have hb : v < 1 - (u / 2 - 1) * v := by linarith
    have hb0 := hv0.trans hb; have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hv0 hb0, (div_lt_one hb0).mpr hb⟩
    refine ⟨t, ht, (div_eq_iff (hd t ht).ne').mpr ?_⟩
    have he : t * (1 - (u / 2 - 1) * v) = v := div_mul_cancel₀ _ hb0.ne'
    simp only [denom]; linarith only [he]

theorem haarGapTail_smooth : ScaledVariables.HaarGapTailSmooth := by
  have hw : Continuous weight := by unfold weight; fun_prop
  refine ⟨fun u => 2 / Real.pi * ∫ t in (0 : ℝ)..1, weight t • profile (t, u), ?_, ?_, ?_⟩
  · refine contDiff_infty.2 fun n => contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun u => ?_)
    exact IteratedDerivative.ParametricIntegral.contDiffAt_weighted_parametric_integral n hw profile u
      (profile_smooth n u)
  · refine @fun u hu => mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ⟨1 / 2, by constructor <;> norm_num, ?_⟩
    · intro t ht; have ht' : ContinuousAt (fun s : ℝ => (s, u)) t := by fun_prop
      exact (hw.continuousAt.smul ((profile_smooth 0 u t ht).continuousAt.comp (f := fun s => (s, u)) ht')).continuousWithinAt
    · intro t _; simp only [profile, weight, smul_eq_mul]
      split <;> positivity
    · have hd := denom_pos (t := 1 / 2) (by constructor <;> norm_num) hu
      simp only [profile, weight, smul_eq_mul, if_pos hd]
      positivity
  · intro u hu; rw [ScaledVariables.haarGapTail, transform hu]
end HaarGapTailRegularity

namespace ScaledVariables
open BlockAverages ColdStepAtMirrorFrames
open scoped Topology
variable {F : BlockFrame}
def MemScaledBalls (ρ l : ℝ) (ζ : StepVariable (finiteCells F)) : Prop := ∀ b, l * ‖ζ b‖ < ρ
theorem memScaledBalls_zero_scale {ρ : ℝ} (hρ : 0 < ρ) (ζ : StepVariable (finiteCells F)) :
    MemScaledBalls ρ 0 ζ := fun _ => by simpa only [zero_mul] using hρ


theorem eventually_memScaledBalls_nhdsGT {ρ : ℝ} (hρ : 0 < ρ)
    (ζ : StepVariable (finiteCells F)) : ∀ᶠ l in 𝓝[>] (0 : ℝ), MemScaledBalls ρ l ζ :=
  Filter.eventually_all.2 fun b => by
    have hc : ContinuousAt (fun l : ℝ => l * ‖ζ b‖) 0 := continuousAt_id.mul continuousAt_const
    exact (hc.eventually (gt_mem_nhds (memScaledBalls_zero_scale hρ ζ b))).filter_mono nhdsWithin_le_nhds

def observableGaussianMean (a ρ lam : ℝ) (f : LocalFamily) (law : StepLaw) (Ob : ℝ → StepVariable (finiteCells F) →
    F.GaugeField F.top → ℝ) (V : F.GaugeField F.top) : ℝ := gaussianMean a ρ lam f V law fun ζ => Ob 0 ζ V
end ScaledVariables

namespace RescaledParts
open BlockAverages ColdStepAtMirrorFrames ScaledVariables
variable {F : BlockFrame}
def scaledObservable (Ob : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (p : (ℝ × StepVariable (finiteCells F)) ×
    (Fin k → ℝ)) : ℝ := Ob p.1.1 p.1.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X p.2) V)
def closedScaleBallSet (F : BlockFrame) (ρ : ℝ) : Set (ℝ × StepVariable (finiteCells F)) :=
  {p | ∀ b, |p.1| * ‖p.2 b‖ ≤ ρ}
structure IsDecayingPart (ρ : ℝ) (V : F.GaugeField F.top)
    (Ob : ℝ → StepVariable (finiteCells F) → F.GaugeField F.top → ℝ)
    (Bd : StepVariable (finiteCells F) → ℝ) : Prop where
  smooth_closed : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    ∀ p ∈ closedScaleBallSet F ρ, ContDiffAt ℝ (6 : ℕ) (scaledObservable Ob V c X) (p, 0)
  deriv_le : ∀ (i : ℕ) (l : ℝ) (ζ : StepVariable (finiteCells F)), i ≤ 1 → 0 < l → l ≤ 1 →
    MemScaledBalls ρ l ζ → |iteratedDeriv i (fun s => Ob s ζ V) l| ≤ Bd ζ
end RescaledParts

namespace StepDensities
open BlockAverages ColdStepAtMirrorFrames ScaledVariables RescaledParts
def rescaledPartsSmoothStatement : Prop := EventuallyOrdered fun T => ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℕ) (F : BlockFrame)
    (V : F.GaugeField F.top) (Y : F.Cell), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
    IsDecayingPart T.ballRadius V (fun l ζ V' => rescaledCellRemainder T.a T.ρA T.lam l Y V' ζ)
    (fun ζ => K * (1 + (Fintype.card (FrameChordBond F) : ℝ)) ^ 3 * (1 + ‖ζ‖)^3)
end StepDensities

namespace ScaledVariables
open BlockAverages ColdStepAtMirrorFrames
def RescaledExponentAgrees : Prop :=
  EventuallyOrdered fun T =>
    ∀ (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top) (f : LocalFamily) (θ l : ℝ)
      (ζ : StepVariable (finiteCells F)), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
      0 < l → T.coupling ≤ l⁻¹ ^ 2 → MemScaledBalls T.ballRadius l ζ →
      stepLawExponent T.a T.ρA T.lam (l⁻¹ ^ 2) f V (.interpolated θ) (l • ζ) =
        rescaledLawExponent T.a T.ρA T.lam f l V (.interpolated θ) ζ ∧
      ∀ Y : F.Cell, cellExponent true T.a T.ρA (l⁻¹ ^ 2) 0 Y V (l • ζ) -
        cellQuadratic T.lam (l⁻¹ ^ 2) Y (l • ζ) = rescaledCellRemainder T.a T.ρA T.lam l Y V ζ

def DensitiesAtScaleZero : Prop :=
  EventuallyOrdered fun T =>
    ∀ (t : ℕ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell), IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (5 / 4 * T.σ) V → (-∫ τ in (0 : ℝ)..1, observableGaussianMean T.a T.ρA T.lam f (.interpolated τ)
          (fun l ζ V' => rescaledCellRemainder T.a T.ρA T.lam l Y V' ζ) V) =
        ReferenceDensity.stepDensity T.a T.ρA T.lam Y V ∧
      IntervalIntegrable (fun τ => observableGaussianMean T.a T.ρA T.lam f (.interpolated τ)
        (fun l ζ V' => rescaledCellRemainder T.a T.ρA T.lam l Y V' ζ) V) MeasureTheory.volume 0 1 ∧
      ((∀ (z : F.Cell) (ζ : StepVariable (finiteCells F)),
          ContDiffThreeAlongBonds (fun W => rescaledCellRemainder T.a T.ρA T.lam 0 z W ζ) V) →
        ContDiffThreeAlongBonds (ReferenceDensity.stepDensity T.a T.ρA T.lam Y) V)
end ScaledVariables

namespace ReferenceDensity
open BlockAverages ColdStepAtMirrorFrames
def chartedEnergyAtMinimizerRegular : Prop :=
  EventuallyOrdered fun T =>
    ∀ (t : ℕ) (F : BlockFrame) (V : F.GaugeField F.top), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
      ContDiffOn ℝ 2 (chartedEnergyAtMinimizer T.a T.ρA V) {η | ∀ b, ‖η b‖ < T.ballRadius} ∧
      fderiv ℝ (chartedEnergyAtMinimizer T.a T.ρA V) 0 = 0 ∧
      (∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → ∀ c ∈ innerBonds (finiteCells F) F.top,
        0 < ‖contourAverage (fieldAboveFrame true T.a T.ρA 0 V η) c‖) ∧
      0 < T.lam ∧ ∀ η u : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) →
        T.lam * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong (chartedEnergyAtMinimizer T.a T.ρA V) η u u
end ReferenceDensity

namespace ScaledVariables
open BlockAverages ColdStepAtMirrorFrames ReferenceDensity MeasureTheory Set
variable {F : BlockFrame}
private theorem smul_norm_lt_of_mem_Icc {X : Type} [Fintype X] {r : ℝ} {η : BondField X}
    (hη : ∀ b, ‖η b‖ < r) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ∀ b, ‖(v • η) b‖ < r := fun b => by
  exact (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hv (η b)).trans_lt (hη b)
private theorem integral_fderiv_segment_eq_integral_second {X : Type} [Fintype X] [DecidableEq X]
    (E : BondField X → ℝ) (r : ℝ) (hE : ContDiffOn ℝ 2 E {η | ∀ b, ‖η b‖ < r}) (η d : BondField X)
    (hη : ∀ b, ‖η b‖ < r) (h0 : fderiv ℝ E 0 = 0) :
    ∫ v in (0 : ℝ)..1, fderiv ℝ E (v • η) d = ∫ v in (0 : ℝ)..1, (1 - v) * secondDerivAlong E (v • η) d η := by
  set G : BondField X → ℝ := fun ζ => fderiv ℝ E ζ d with hG
  have hs (v) (hv : v ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 1 G (v • η) := by
    have h := hE.contDiffAt ((YangMills.isOpen_coordinateNorm_lt r).mem_nhds (smul_norm_lt_of_mem_Icc hη hv))
    exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd (v) (hv : v ∈ uIcc (0 : ℝ) 1) := IteratedDerivative.RayGradient.hasDerivAt_ray
    ((hs v (by rwa [uIcc_of_le zero_le_one] at hv)).differentiableAt one_ne_zero)
  have hlin (v) (_ : v ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => 1 - t) (-1) v := (hasDerivAt_id v).const_sub 1
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u' := fun _ => -1) hlin hd
    intervalIntegrable_const (IteratedDerivative.RayGradient.intervalIntegrable_fderiv_ray hs η)
  simpa [secondDerivAlong, hG, h0] using hparts.symm
private theorem integral_quadratic_term_rescaled (E : StepVariable (finiteCells F) → ℝ)
    (r l : ℝ) (hl : 0 < l) (hE : ContDiffOn ℝ 2 E {η | ∀ b, ‖η b‖ < r}) (h0 : fderiv ℝ E 0 = 0)
    (ζ : StepVariable (finiteCells F)) (hη : ∀ b, ‖(l • ζ) b‖ < r) (b : FrameChordBond F) :
    l⁻¹ ^ 2 * ∫ v in (0 : ℝ)..1, fderiv ℝ E (v • (l • ζ)) (bondVariation b ((l • ζ) b)) =
      ∫ v in (0 : ℝ)..1, (1 - v) * secondDerivAlong E ((v * l) • ζ) (bondVariation b (ζ b)) ζ := by
  rw [integral_fderiv_segment_eq_integral_second E r hE (l • ζ) _ hη h0, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ⦃v⦄ _ => ?_
  have hd : (fun x => fderiv ℝ E x (bondVariation b ((l • ζ) b))) =
      l • (fun x => fderiv ℝ E x (bondVariation b (ζ b))) := funext fun x => by
    simp only [bondVariation, Pi.smul_apply, Pi.single_smul', map_smul]
  unfold secondDerivAlong
  rw [hd, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply, map_smul, smul_smul v l ζ]
  simp only [smul_eq_mul]; field_simp
private theorem haarGap_sub_eq_haarGapShift (tail : ∀ s : ℝ, 0 < s → haarGap s =
    3 / 2 * Real.log s + haarGapTail (1 / s)) (a l r : ℝ) (ha : 0 < a) (hl : 0 < l) (hr : 0 < r) :
    haarGap (a * l⁻¹ ^ 2 * r) - haarGap (a * l⁻¹ ^ 2) = haarGapShift a l r := by
  have hx : 0 < a * l⁻¹ ^ 2 := by positivity
  rw [tail _ (by positivity), tail _ hx, Real.log_mul hx.ne' hr.ne', haarGapShift, Real.exp_log hr]
  have h1 : 1 / (a * l⁻¹ ^ 2 * r) = l ^ 2 / (a * r) := by field_simp
  rw [h1, (show 1 / (a * l⁻¹ ^ 2) = l ^ 2 / a from by field_simp)]; ring
private theorem chartedSlope_minimizer (a r : ℝ) (V : F.GaugeField F.top)
    (z : StepVariable (finiteCells F))
    (hd : DifferentiableAt ℝ (chartedEnergyAtMinimizer a r V) z)
    (b : FrameChordBond F) (e : BondVector) :
    chartedSlope a (coordsAboveFrame true a r 0 V z) V b.1 (toImaginary e) =
      fderiv ℝ (chartedEnergyAtMinimizer a r V) z (bondVariation b e) := by
  rw [← hd.lineDeriv_eq_fderiv, ← ExponentConvexity.imaginaryCLM_apply]
  simp only [chartedSlope, lineDeriv, chartedEnergyAtMinimizer]
  refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun t => ?_)
  rw [← ExponentConvexity.add_stepCoordinates_eq_update _ b e]
  exact congrArg (fun w => chartedEnergy a w V) (shiftCoordinates_add F
    (fun x i => stepFrame true a r 0 (x, i) V) z (t • bondVariation b e))
open Interpolation in
theorem rescaledExponentAgrees_of_regular_of_logTail (hreg : chartedEnergyAtMinimizerRegular)
    (htail : HaarGapLogTail) (hP : interpolatedPartsSmoothStatement) : RescaledExponentAgrees := by
  unfold chartedEnergyAtMinimizerRegular EventuallyOrdered at hreg
  unfold interpolatedPartsSmoothStatement at hP; unfold RescaledExponentAgrees EventuallyOrdered
  refine EventuallyInParameters.mono (EventuallyInParameters.and hreg hP) ?_
  rintro T ⟨hE, hP⟩ hT hn; intro t F V f θ l ζ hF hV hl hx hζ
  obtain ⟨hC, hcrit, hr, -⟩ := hE hT hn t F V hF hV; have ha : 0 < T.a := by linarith [hT.one_le_a]
  have hη (b) : ‖(l • ζ) b‖ < T.ballRadius := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hl]; exact hζ b
  have hdiff (v) (hv : v ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (chartedEnergyAtMinimizer T.a T.ρA V) (v • (l • ζ)) := by
    exact (hC.differentiableOn (by norm_num)).differentiableAt
      ((YangMills.isOpen_coordinateNorm_lt T.ballRadius).mem_nhds (smul_norm_lt_of_mem_Icc hη hv))
  have hgap (c) (hc : c ∈ innerBonds (finiteCells F) F.top) :
      haarGapExcess T.a (l⁻¹ ^ 2) (fieldAboveFrame true T.a T.ρA 0 V (l • ζ)) c =
        haarGapShift T.a l ‖contourAverage (fieldAboveFrame true T.a T.ρA 0 V (l • ζ)) c‖ := by
    exact haarGap_sub_eq_haarGapShift htail T.a l _ ha hl (hr _ hη c hc)
  have hquad (b : FrameChordBond F) : l⁻¹ ^ 2 * ∫ v in (0 : ℝ)..1, chartedSlope T.a
    (coordsAboveFrame true T.a T.ρA 0 V (v • (l • ζ))) V b.1 (toImaginary ((l • ζ) b)) = ∫ v in (0 : ℝ)..1,
    (1 - v) * secondDerivAlong (chartedEnergyAtMinimizer T.a T.ρA V) ((v * l) • ζ) (bondVariation b (ζ b)) ζ := by
    rw [← integral_quadratic_term_rescaled _ T.ballRadius l hl hC hcrit ζ hη b]; congr 1
    refine intervalIntegral.integral_congr fun ⦃v⦄ hv => ?_; rw [uIcc_of_le zero_le_one] at hv
    exact chartedSlope_minimizer T.a T.ρA V _ (hdiff v hv) b _
  have hcell (Y : F.Cell) : cellExponent true T.a T.ρA (l⁻¹ ^ 2) 0 Y V (l • ζ) = rescaledCellTerm T.a T.ρA l Y V ζ := by
    unfold cellExponent rescaledCellTerm; congr 1
    · congr 1
      · simp only [Finset.mul_sum, mul_ite, mul_zero, hquad]
      · exact Finset.sum_congr rfl fun c hc => hgap c (Finset.mem_filter.mp hc).1
  have hq (b : FrameChordBond F) : l⁻¹ ^ 2 * T.lam / 2 * ‖(l • ζ) b‖ ^ 2 = T.lam / 2 * ‖ζ b‖ ^ 2 := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hl.le]; field_simp
  refine ⟨?_, fun Y => ?_⟩
  · let x := l⁻¹ ^ 2; have hsum := (hP t x F V (segmentEnd true) hx hF hV le_rfl zero_le_one).sum_eq _ hη
    simp only [interpolatedExponent, interpolatedCoords_segmentEnd, interpolatedField_segmentEnd,
      interpolatedBlockExponent_segmentEnd] at hsum
    have he : stepExponent true T.a T.ρA (l⁻¹ ^ 2) 0 f 0 V (l • ζ) = rescaledExponent T.a T.ρA f 0 l V ζ := by
      unfold stepExponent rescaledExponent; congr 1
      exact hsum.trans (Finset.sum_congr rfl fun Z _ => hcell Z)
    simp only [stepLawExponent, rescaledLawExponent, he, totalQuadratic, hq, Finset.mul_sum]
  · rw [hcell Y, rescaledCellRemainder, cellQuadratic, Finset.mul_sum]; simp only [mul_ite, mul_zero, hq]

private theorem secondDerivAlong_eq_hessian_sum (a ρ : ℝ) (V : F.GaugeField F.top)
    (hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer a ρ V)) 0) (u v : StepVariable (finiteCells F)) :
    secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 u v =
      ∑ i, ∑ j, chartedHessian a ρ V 0 i j * (u i.1 i.2 * v j.1 j.2) := secondDerivAlong_eq_basis_sum _ 0 u v hd
private theorem sum_norm_sq_eq_sum_coords (x : StepVariable (finiteCells F)) :
    ∑ b, ‖x b‖ ^ 2 = ∑ i : ChartCoord F, (x i.1 i.2) ^ 2 := by
  simp only [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq]
private theorem cell_sum_norm_sq_eq (x : StepVariable (finiteCells F)) (Y : F.Cell) :
    (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then ‖x b‖ ^ 2 else 0) =
      ∑ i : ChartCoord F, if enclosingCell i.1.1.1 = Y then (x i.1 i.2) ^ 2 else 0 := by
  simp only [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, Finset.sum_ite_irrel, Finset.sum_const_zero]
private theorem rescaledCellTerm_zero (a ρ : ℝ) (V : F.GaugeField F.top)
    (hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer a ρ V)) 0) (Y : F.Cell)
    (x : StepVariable (finiteCells F)) : rescaledCellTerm a ρ 0 Y V x =
      (∑ i : ChartCoord F, if enclosingCell i.1.1.1 = Y then
        ∑ j, chartedHessian a ρ V 0 i j * (x i.1 i.2 * x j.1 j.2) / 2 else 0) + rescaledCellTerm a ρ 0 Y V 0 := by
  rw [← sub_eq_iff_eq_add, ZeroScale.cellTerm_sub_zero]
  have hq (b : FrameChordBond F) : 1 / 2 * secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0
    (bondVariation b (x b)) x = ∑ k, ∑ j, chartedHessian a ρ V 0 (b, k) j * (x b k * x j.1 j.2) / 2 := by
    rw [one_div_mul_eq_div, secondDerivAlong_eq_hessian_sum a ρ V hd, Fintype.sum_prod_type, Fintype.sum_eq_single b]
    · simp only [bondVariation, Pi.single_eq_same, Finset.sum_div]
    · intro i h; simp [bondVariation, Pi.single_eq_of_ne h]
  rw [Fintype.sum_prod_type]; simp only [hq, Finset.sum_ite_irrel, Finset.sum_const_zero]
private theorem stepDensity_eq (a ρ lam : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) : stepDensity a ρ lam Y V =
    -(1 / 2) * (∫ t in (0 : ℝ)..1, hessianCellShare a ρ lam Y V t) - rescaledCellTerm a ρ 0 Y V 0 := by
  rw [stepDensity, Finset.mul_sum]
  simp [rescaledCellTerm, secondDerivAlong, haarGapShift]
  <;> ring
private theorem quadForm_interp (M : Matrix (ChartCoord F) (ChartCoord F) ℝ) (τ c : ℝ)
    (x : StepVariable (finiteCells F)) :
    GaussianMoments.quadForm (τ • M + (1 - τ) • c • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)) x =
      τ * GaussianMoments.quadForm M x + (1 - τ) * (c * ∑ b, ‖x b‖ ^ 2) := by
  unfold GaussianMoments.quadForm
  rw [sum_norm_sq_eq_sum_coords, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, add_mul, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, mul_assoc, sq]
private theorem gaussianWeight_interpolated (a ρ lam τ : ℝ) (f : LocalFamily) (V : F.GaugeField F.top)
    (hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer a ρ V)) 0) (hF : ∀ i, F.extent i ≠ 0)
    (x : StepVariable (finiteCells F)) :
    ScaledVariables.gaussianWeight a ρ lam f V (.interpolated τ) x = GaussianMoments.gaussianWeight
      (τ • chartedHessian a ρ V 0 + (1 - τ) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)) x := by
  unfold ScaledVariables.gaussianWeight GaussianMoments.gaussianWeight
  rw [quadForm_interp]; congr 1; simp only [rescaledLawExponent]
  have h := ZeroScale.sum_cellTerm_sub_zero (F.finite_cell_of_extent_ne_zero hF) a ρ V hd x
  rw [secondDerivAlong_eq_hessian_sum a ρ V hd] at h
  have h0 : ∑ b : FrameChordBond F, ‖(0 : StepVariable (finiteCells F)) b‖ ^ 2 = 0 := by simp
  simp only [h0, rescaledExponent, GaussianMoments.quadForm, zero_mul, sub_zero]
  rw [eq_add_of_sub_eq h]; ring
private theorem observableGaussianMean_interpolated (a ρ lam τ : ℝ) (f : LocalFamily) (V : F.GaugeField F.top)
    (Y : F.Cell) (hlam : 0 < lam) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer a ρ V)) 0) (hF : ∀ i, F.extent i ≠ 0)
    (hM : (chartedHessian a ρ V 0).IsSymm) (hfl : ∀ x : StepVariable (finiteCells F),
      lam * ∑ b, ‖x b‖ ^ 2 ≤ GaussianMoments.quadForm (chartedHessian a ρ V 0) x)
    :
    (τ • chartedHessian a ρ V 0 + (1 - τ) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)).det ≠ 0 ∧
    observableGaussianMean a ρ lam f (.interpolated τ) (fun l x V' => rescaledCellRemainder a ρ lam l Y V' x) V =
      rescaledCellTerm a ρ 0 Y V 0 + 1 / 2 * hessianCellShare a ρ lam Y V τ := by
  set M := chartedHessian a ρ V 0
  set A := τ • M + (1 - τ) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ) with hA
  have hI : (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ).IsSymm := Matrix.isSymm_one
  have hsymm : A.IsSymm := (hM.smul τ).add ((hI.smul lam).smul (1 - τ))
  obtain ⟨hdet, hw, hZ, hm, hinv⟩ := GaussianMoments.covarianceEqInverse_holds (FrameChordBond F) A lam hlam hsymm
    (fun x => by
      rw [hA, quadForm_interp]; simp only [M]
      linarith only [mul_le_mul_of_nonneg_left (hfl x) hτ.1])
  refine ⟨hdet.ne_zero, ?_⟩; let c₀ := rescaledCellTerm a ρ 0 Y V 0
  set e : ChartCoord F → ChartCoord F → ℝ := fun i j =>
    if enclosingCell i.1.1.1 = Y then (M - lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)) i j / 2 else 0
    with he
  have hH (x : StepVariable (finiteCells F)) : rescaledCellRemainder a ρ lam 0 Y V x =
      c₀ + ∑ i, ∑ j, e i j * (x i.1 i.2 * x j.1 j.2) := by
    rw [rescaledCellRemainder, rescaledCellTerm_zero a ρ V hd, cell_sum_norm_sq_eq]
    rw [add_comm _ (rescaledCellTerm a ρ 0 Y V 0), add_sub_assoc]; apply congrArg (c₀ + ·)
    symm; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; simp only [he]
    by_cases h : enclosingCell i.1.1.1 = Y
    · simp only [if_pos h, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        div_mul_eq_mul_div, sub_mul, sub_div, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        ite_div, zero_div, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    · simp [if_neg h]
  have hint (i j : ChartCoord F) : Integrable fun x : StepVariable (finiteCells F) =>
      e i j * (x i.1 i.2 * x j.1 j.2 * GaussianMoments.gaussianWeight A x) := (hm i j).const_mul _
  have hmean : gaussianMean a ρ lam f V (.interpolated τ) (fun x => rescaledCellRemainder a ρ lam 0 Y V x) =
      c₀ + ∑ i, ∑ j, e i j * A⁻¹ i j := by
    unfold gaussianMean
    have hwt : (fun x => ScaledVariables.gaussianWeight a ρ lam f V (.interpolated τ) x) =
        GaussianMoments.gaussianWeight A := funext fun x => gaussianWeight_interpolated a ρ lam τ f V hd hF x
    simp only [hwt, hH, add_mul, Finset.sum_mul, mul_assoc (e _ _)]
    rw [integral_add (hw.const_mul _) (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j),
      integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    simp only [integral_finsetSum _ fun j _ => hint _ j, integral_const_mul]
    simp only [add_div, mul_div_assoc, div_self hZ.ne', mul_one, Finset.sum_div, hinv]
  have hshare : ∑ i, ∑ j, e i j * A⁻¹ i j = 1 / 2 * hessianCellShare a ρ lam Y V τ := by
    unfold hessianCellShare; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [he]; by_cases h : enclosingCell i.1.1.1 = Y
    · simp only [if_pos h]; rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; rw [← hsymm.inv.apply i j]; ring
    · simp [if_neg h]
  show gaussianMean a ρ lam f V (.interpolated τ) (fun x => rescaledCellRemainder a ρ lam 0 Y V x) = _
  rw [hmean, hshare]
section Matrices
variable {ι P : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
private theorem det_contDiffAt (N : P → Matrix ι ι ℝ) (p₀ : P) (n : WithTop ℕ∞)
    (h : ∀ i j, ContDiffAt ℝ n (fun p => N p i j) p₀) : ContDiffAt ℝ n (fun p => (N p).det) p₀ := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
private theorem inv_apply_contDiffAt (N : P → Matrix ι ι ℝ) (p₀ : P) (n : WithTop ℕ∞) (h : ∀ i j, ContDiffAt ℝ n
    (fun p => N p i j) p₀) (hd : (N p₀).det ≠ 0) (i j : ι) : ContDiffAt ℝ n (fun p => (N p)⁻¹ i j) p₀ := by
  have e : (fun p => (N p)⁻¹ i j) = fun p => ((N p).det)⁻¹ * (N p).adjugate i j := funext fun p => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']; simp
  refine e.symm ▸ (ContDiffAt.inv (det_contDiffAt N p₀ n h) hd).mul ?_
  simp only [Matrix.adjugate_apply]; refine det_contDiffAt _ p₀ n fun a b => ?_
  rcases (open Classical in Decidable.em (a = j)) with rfl | hab
  · simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simpa only [Matrix.updateRow_ne hab] using h a b
end Matrices
open scoped Topology
open IteratedDerivative.ParametricIntegral
/-- Recover the Hessian by polarization, then differentiate the finite trace. -/
private theorem smooth_of_remainders {a ρ lam : ℝ} (V : F.GaugeField F.top) (Y : F.Cell) (hf : Finite F.Cell)
    (hact : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
      ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ), ContDiffAt ℝ 2
        (chartedEnergyAtMinimizer a ρ (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)) 0)
    (hdet : ∀ τ ∈ Icc (0:ℝ) 1, (τ • chartedHessian a ρ V 0 +
      (1 - τ) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)).det ≠ 0)
    (hG : ∀ (z : F.Cell) (ζ : StepVariable (finiteCells F)),
      ContDiffThreeAlongBonds (fun W => rescaledCellRemainder a ρ lam 0 z W ζ) V) :
    ContDiffThreeAlongBonds (stepDensity a ρ lam Y) V := fun k c X => by
  let W := fun τ => leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V
  let H := fun τ => chartedHessian a ρ (W τ) 0
  have hcell (z) (x : StepVariable (finiteCells F)) : ContDiffAt ℝ 3 (fun τ => rescaledCellTerm a ρ 0 z (W τ) x) 0 := by
    have h := (hG z x k c X).add (contDiffAt_const (c := lam / 2 *
      ∑ b : FrameChordBond F, if enclosingCell b.1.1 = z then ‖x b‖ ^ 2 else 0))
    simpa only [rescaledCellRemainder, sub_add_cancel] using h
  let Q := fun x τ => ∑ z ∈ finiteCells F, rescaledCellTerm a ρ 0 z (W τ) x
  have hsmooth (x) : ContDiffAt ℝ 3 (Q x) 0 := ContDiffAt.sum fun z _ => hcell z x
  have hQ (x) : ContDiffAt ℝ 3 (fun τ => Q x τ - Q 0 τ) 0 := (hsmooth x).sub (hsmooth 0)
  have hH (i j : ChartCoord F) : ContDiffAt ℝ 3 (fun τ => H τ i j) 0 := by
    let u := bondBasisVector i; let v := bondBasisVector j
    refine (((hQ (u+v)).sub (hQ u)).sub (hQ v)).congr_of_eventuallyEq ?_
    filter_upwards [hact k c X] with τ hc
    change ContDiffAt ℝ 2 (chartedEnergyAtMinimizer a ρ (W τ)) 0 at hc
    have hd := (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h (x) := ZeroScale.sum_cellTerm_sub_zero hf a ρ (W τ) hd x
    change secondDerivAlong (chartedEnergyAtMinimizer a ρ (W τ)) 0 u v =
      (Q (u+v) τ - Q 0 τ) - (Q u τ - Q 0 τ) - (Q v τ - Q 0 τ)
    rw [h (u+v), h u, h v]; simp only [secondDerivAlong_of_differentiableAt _ _ _ _ hd, map_add, add_apply]
    have hs := hc.isSymmSndFDerivAt (by norm_num) u v; linarith
  have hI : ContDiffAt ℝ 3 (fun τ => ∫ t in (0 : ℝ)..1, hessianCellShare a ρ lam Y (W τ) t) 0 := by
    let A := fun p : ℝ × (Fin k → ℝ) => hessianCellShare a ρ lam Y (W p.2) p.1
    refine contDiffAt_parametric_integral 3 A 0 fun t ht => ?_
    let N := fun p : ℝ × (Fin k → ℝ) => p.1 • H p.2 + (1 - p.1) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)
    have hMp (i j) : ContDiffAt ℝ 3 (fun p : ℝ × (Fin k → ℝ) => H p.2 i j) (t, 0) :=
      ContDiffAt.comp (t, (0 : Fin k → ℝ)) (hH i j) contDiffAt_snd
    have hN (i j) : ContDiffAt ℝ 3 (fun p => N p i j) (t, 0) := by
      simp only [N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (contDiffAt_fst.mul (hMp i j)).add ((contDiffAt_const.sub contDiffAt_fst).mul contDiffAt_const)
    have hn : (N (t, 0)).det ≠ 0 := by simpa only [N, H, W, leftTranslate_bondSpread_at_zero] using hdet t ht
    unfold A hessianCellShare; refine ContDiffAt.sum fun i _ => ?_
    by_cases h : enclosingCell i.1.1.1 = Y
    · simp only [if_pos h, Matrix.mul_apply, Matrix.sub_apply]
      exact ContDiffAt.sum fun j _ => ((hMp i j).sub contDiffAt_const).mul (inv_apply_contDiffAt N _ _ hN hn j i)
    · simp only [if_neg h]; exact contDiffAt_const
  simp_rw [stepDensity_eq]; exact ((contDiffAt_const (c := -(1/2:ℝ))).mul hI).sub (hcell Y 0)
theorem densitiesAtScaleZero_of_regular (h₁ : chartedEnergyAtMinimizerRegular) : DensitiesAtScaleZero := by
  refine EventuallyOrdered.mono h₁ ?_
  intro T hT hn hE t f F V Y hF hV; obtain ⟨hC, hcrit, -, hlam, hfloor⟩ := hE t F V hF hV
  have hρ : 0 < T.ballRadius := div_pos hT.σ_pos (by norm_num)
  have hside : ∀ i, F.extent i ≠ 0 := hF.extent_ne_zero (by omega)
  have hBo : IsOpen {η : StepVariable (finiteCells F) | ∀ b, ‖η b‖ < T.ballRadius} :=
    YangMills.isOpen_coordinateNorm_lt T.ballRadius
  have h0B : (0 : StepVariable (finiteCells F)) ∈
      {η : StepVariable (finiteCells F) | ∀ b, ‖η b‖ < T.ballRadius} := fun b => by simpa using hρ
  have hc2 : ContDiffAt ℝ 2 (chartedEnergyAtMinimizer T.a T.ρA V) 0 := hC.contDiffAt (hBo.mem_nhds h0B)
  have hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer T.a T.ρA V)) 0 :=
    (hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hM : (chartedHessian T.a T.ρA V 0).IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_; show secondDerivAlong _ 0 _ _ = secondDerivAlong _ 0 _ _
    rw [secondDerivAlong_of_differentiableAt _ _ _ _ hd, secondDerivAlong_of_differentiableAt _ _ _ _ hd]
    exact hc2.isSymmSndFDerivAt (by norm_num) _ _
  have hfl (x : StepVariable (finiteCells F)) :
      T.lam * ∑ b, ‖x b‖ ^ 2 ≤ GaussianMoments.quadForm (chartedHessian T.a T.ρA V 0) x := by
    rw [GaussianMoments.quadForm, ← secondDerivAlong_eq_hessian_sum T.a T.ρA V hd]; exact hfloor 0 x h0B
  let A := fun τ : ℝ => τ • chartedHessian T.a T.ρA V 0 + (1 - τ) • T.lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)
  have hmean (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) :=
    observableGaussianMean_interpolated T.a T.ρA T.lam τ f V Y hlam hτ hd hside hM hfl
  have hdet (τ) (hτ : τ ∈ Icc (0 : ℝ) 1) : (A τ).det ≠ 0 := (hmean τ hτ).1
  have hshare : ContinuousOn (hessianCellShare T.a T.ρA T.lam Y V) (Icc 0 1) := by
    have hA : Continuous A := by unfold A; fun_prop
    have hinv : ContinuousOn (fun τ => (A τ)⁻¹) (Icc 0 1) := fun τ hτ => by
      have hd' : ContinuousAt Ring.inverse (A τ).det := by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hdet τ hτ)
      exact ((continuousAt_matrix_inv _ hd').comp hA.continuousAt).continuousWithinAt
    refine continuousOn_finsetSum _ fun i _ => ?_; split_ifs
    · have he : Continuous (fun M : Matrix (ChartCoord F) (ChartCoord F) ℝ => M i i) := continuous_apply_apply i i
      exact he.comp_continuousOn (hinv.const_mul (chartedHessian T.a T.ρA V 0 -
        T.lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)))
    · exact continuousOn_const
  have hint := hshare.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (fun ⦃τ⦄ hτ => (hmean τ (by rwa [uIcc_of_le zero_le_one] at hτ)).2),
      intervalIntegral.integral_add intervalIntegrable_const (hint.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, stepDensity_eq, sub_zero, one_smul]
    ring
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact (continuousOn_const.add (continuousOn_const.mul hshare)).congr fun τ hτ => (hmean τ hτ).2
  · let : Finite F.Cell := F.finite_cell_of_extent_ne_zero hside
    refine smooth_of_remainders V Y inferInstance ?_ hdet
    · intro k c X; filter_upwards [eventually_isSmallCurvature_of_bondSpread hV c X] with τ hτ
      exact (hE t F _ hF hτ).1.contDiffAt (hBo.mem_nhds h0B)
end ScaledVariables
end YangMills.Construction
end
