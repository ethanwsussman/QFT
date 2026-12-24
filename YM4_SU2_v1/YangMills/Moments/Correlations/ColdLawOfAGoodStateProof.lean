import YangMills.Moments.Correlations.ResponsesOfAGoodStateNearTheirFormsProof
import YangMills.Moments.Correlations.WhatTheMeansOfFormsReadProof

namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
noncomputable def chartColourForm {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n] (k : ColdStepAtMirrorFrames.BondField
    (ChartBondIndex L u n)) : ColourForm (n * L) := fun e => extendChart fun b => k b e
def goodStateColdLawStatement : Prop :=
  ForAllPoints fun Λ C _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d < S.logIndex →
    n = S.levelSide (S.lastSeparated + d + 1) →
    (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 (S.lastSeparated + d) n).PosSemidef ∧ (∀ q : ℕ, 1 ≤ q →
      weightedCurvatureNorm (fluctuationGaussian Λ.stepParams.coupling Λ.stepParams.side 1 (S.lastSeparated + d) n)
        (fun _ => 1) (q : ENNReal) (fun ζ => extendFluctuation ζ) ≤ ENNReal.ofReal (C q)) ∧
    ∀ (V : TorusFields.TorusField n) (Y : Finset (TorusFields.TorusSite n)),
      S.IsGoodConfig (S.lastSeparated + d + 1) n V Y →
    ∃ (ρ : ℝ) (p : ℝ → ℝ)
      (Ψ : ColdStepAtMirrorFrames.BondField (ChartBondIndex Λ.stepParams.side (S.lastSeparated + d) n) → ℝ),
      0 < ρ ∧ ColdStepAtMirrorFrames.IsCutoff ρ p ∧ ContDiff ℝ 1 Ψ ∧ (∀ Φ : ColourForm (n * Λ.stepParams.side) → ℝ,
        coldExpectation (S.tower.stage (S.lastSeparated + d)).toStepSetup
            (S.smoothedField (S.lastSeparated + d + 1) n V)
            (fun η => Φ (freeCoordForm (coldSettingOver (S.tower.stage (S.lastSeparated + d)).toStepSetup
              (S.smoothedField (S.lastSeparated + d + 1) n V)) η)) =
          ∫ k, Φ (chartColourForm k) ∂ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ) ∧
      (∀ q : ℕ, 1 ≤ q →
        weightedCurvatureNorm (ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ)
            (fun _ => 1) (q : ENNReal) (fun k => chartColourForm k) ≤
          ENNReal.ofReal (C q * S.scaleCoupling ^ (-(1 / 2) : ℝ))) ∧
      ∀ j : Fin 3 × ChartBondIndex Λ.stepParams.side (S.lastSeparated + d) n,
        eLpNorm (fun k => MomentMethod.driftCoord
            (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side S.scaleCoupling
              (S.lastSeparated + d) n) p Ψ k j) (8 * (Λ.k : ENNReal))
            (ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ) ≤
          ENNReal.ofReal (C 0 * S.scaleCoupling⁻¹ * (1 + (1 + (TorusFields.supDist
            (TorusLumps.toTorusSite (n * Λ.stepParams.side) j.2.1.1)
            (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) : ℝ) + (S.range : ℝ)) *
            S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature (S.lastSeparated + d + 1) n V))
end YangMills.Construction.MomentLaw

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace YangMills.Construction
open MeasureTheory ProbabilityTheory
open StepSettings StepGas TorusFields TorusLumps RenormalizationStepParameters StepCosts TopLevelSites BlockAverages ColdStepAtMirrorFrames
  ConvexObservables Estimates WeightedResponses ResponseInTheExpansion ClusterExpansionOfAStep MomentMethod
namespace MomentLaw
namespace GoodStateColdLaw
open FiniteProductMoments LinearResponse
open scoped Classical
section Bounds
variable {Ω : Type} [MeasurableSpace Ω]
private theorem lpBound_of_integral_pow {μ : Measure Ω} {f : Ω → ℝ} {Q : ℕ} (hQ : Q ≠ 0)
    (hf : AEStronglyMeasurable f μ) (hI : Integrable (fun x => |f x| ^ Q) μ) {K : ℝ} (hK : ∫ x, |f x| ^ Q ∂μ ≤ K) :
    HasLpBound μ Q f (K ^ ((Q : ℝ)⁻¹)) := by
  have hK0 : 0 ≤ K := (integral_nonneg fun x => by positivity : 0 ≤ ∫ x, |f x| ^ Q ∂μ).trans hK
  refine HasLpBound.of_moment hQ hf (Real.rpow_nonneg hK0 _) hI ?_; rwa [Real.rpow_inv_natCast_pow hK0 hQ]
private theorem weightedLp {κ : Type} [Fintype κ] {μ : Measure Ω} {q : ℕ} (hq : 1 ≤ q)
    (c : κ → ℝ) {F : ℝ} (f : κ → Ω → ℝ) (hc : ∀ i, 0 ≤ c i) (h : ∀ i, HasLpBound μ q (f i) F) :
    HasLpBound μ q (fun ω => ∑ i, c i * f i ω) ((∑ i, c i) * F) := by
  rw [Finset.sum_mul]
  refine HasLpBound.sum hq Finset.univ (F := fun i ω => c i * f i ω) (B := fun i => c i * F) ?_
  intro i _; simpa only [abs_of_nonneg (hc i)] using (h i).const_mul (c i)
end Bounds
section Chart
variable {R : StepSetup} {n : ℕ} [NeZero n]
open ColdImage.EvaluationMaps in
private theorem coldExpectation_eq_stepMean {V : TorusField n} {lam : ℝ}
    (c : ColdCoordinateLaw.ColdCoordinateData R n lam V) (Φ : ColourForm (n * R.params.side) → ℝ) :
    coldExpectation R V (fun η => Φ (freeCoordForm (coldSettingOver R V) η)) =
      ballExpectation (cutoffFactor R.ballRadius R.barrierFn) (exponentAt R n 1 V) (fun k => Φ (chartColourForm k)) := by
  let s := coldChartSetting R V
  have hForm (η : FreeCoords s.free) : freeCoordForm s η = chartColourForm (toStepVariable c.odd_side V η) := by
    funext i b; unfold freeCoordForm chartColourForm
    by_cases hb : b ∈ s.free
    · rw [dif_pos hb, extendChart_read (c := b) (b := freeBondsEquivChord (R := R) c.odd_side V ⟨b, hb⟩) rfl,
        toStepVariable_apply]
    · rw [dif_neg hb, extendChart_of_not_mem c.odd_side c.two_le _ hb]
  change weightedMean (chartDensity s) (fun η => Φ (freeCoordForm s η)) = _; simp only [hForm]
  rw [ColdCoordinateLaw.weightedMean_freeToStep c (fun k => Φ (chartColourForm k))]
  exact ColdCoordinateLaw.coldStepMean_eq_ballExpectation _

private def chartLawMomentBounds (R : StepSetup) (u : ℕ) (V : TorusField n) (lam W : ℝ) (Cr : ℕ → ℝ) : Prop :=
    ∃ Ψ : BondField (ChartBondIndex R.params.side u n) → ℝ, ContDiff ℝ 1 Ψ ∧
      (∀ Φ : ColourForm (n * R.params.side) → ℝ, coldExpectation R V (fun η => Φ (freeCoordForm (coldSettingOver R V) η)) =
        ∫ k, Φ (chartColourForm k) ∂normalizedBallLaw (cutoffFactor R.ballRadius R.barrierFn) Ψ) ∧
      (∀ k, (∀ b, ‖k b‖ < R.ballRadius) → fderiv ℝ Ψ k = fderiv ℝ (chartPotential R u V) k) ∧
      BallLawMoments R.ballRadius R.coupling R.barrierFn
        (normalizedBallLaw (cutoffFactor R.ballRadius R.barrierFn) Ψ) (gaussianMomentConst W lam) Cr
end Chart
private theorem rpow_div_pow_inv (A x : ℝ) (hA : 0 ≤ A) (hx : 0 < x) (q : ℕ) (hq : 1 ≤ q) :
    (A / x ^ q) ^ (((2 * q : ℕ) : ℝ)⁻¹) = A ^ (((2 * q : ℕ) : ℝ)⁻¹) * x ^ (-(1 / 2) : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity [(hq : 0 < q)]
  rw [Real.div_rpow hA (by positivity), ← Real.rpow_natCast x q, ← Real.rpow_mul hx.le, div_eq_mul_inv,
    ← Real.rpow_neg hx.le]
  congr 2; push_cast; field_simp
/-- The same doubled moment controls both the coordinate and its square. -/
private theorem chartLpBound {κ : Type} [Fintype κ] {μ : Measure (BondField κ)}
    [IsProbabilityMeasure μ] {ρ x t A : ℝ} {q : ℕ} (hae : ∀ᵐ k ∂μ, ∀ b, ‖k b‖ < ρ) (c : κ) (hq : 1 ≤ q) (hx : 0 < x)
    (ht : x / 2 ≤ t) (hA : 0 ≤ A) (hk : ∫ k, ‖k c‖ ^ (2 * q) ∂μ ≤ A * (t ^ q)⁻¹) : HasLpBound μ (2 * q) (fun k => ‖k c‖)
      ((A * 2 ^ q) ^ (((2 * q : ℕ) : ℝ)⁻¹) * x ^ (-(1 / 2) : ℝ)) := by
  rw [← rpow_div_pow_inv (A * 2 ^ q) x (by positivity) hx q hq]
  have hc : Continuous fun k : BondField κ => ‖k c‖ := by fun_prop
  refine lpBound_of_integral_pow (K := A * 2 ^ q / x ^ q) (by omega) hc.aestronglyMeasurable ?_ ?_
  · simp only [abs_norm]
    refine Integrable.mono' (integrable_const (ρ ^ (2 * q))) (hc.pow _).aestronglyMeasurable (hae.mono fun k h => ?_)
    rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (h c).le _
  · simp only [abs_norm]; refine hk.trans ?_
    rw [← div_eq_mul_inv, show A * 2 ^ q / x ^ q = A / (x / 2) ^ q by rw [div_pow]; field_simp]
    exact div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ (by positivity) ht q)
-- Small
private theorem abs_cutoffRadialDeriv_le (p : ℝ → ℝ) (e v : BondVector) :
    |cutoffRadialDeriv p e v| ≤ |deriv p ‖e‖| * ‖v‖ := by
  rw [cutoffRadialDeriv, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [abs_div, abs_norm]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ((abs_real_inner_le_norm e v).trans_eq (mul_comm _ _))
private theorem coupling_ratio_bound {x xs cn : ℝ} (hx : 0 < xs) (hc : 0 ≤ cn) (hnear : |x - xs| ≤ cn * Real.log xs) :
    |x / xs - 1| * xs ^ ((1 : ℝ) / 2) ≤ 2 * cn := by
  have hh : 0 < xs ^ ((1 : ℝ) / 2) := by positivity
  have he : xs ^ ((1 : ℝ) / 2) * xs ^ ((1 : ℝ) / 2) = xs := by rw [← Real.rpow_add hx]; norm_num
  have hlog := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [div_div_eq_mul_div, div_one, mul_comm] at hlog
  have hgap := hnear.trans (mul_le_mul_of_nonneg_left hlog hc)
  rw [show x / xs - 1 = (x - xs) / xs by field_simp, abs_div, abs_of_pos hx, div_mul_eq_mul_div, div_le_iff₀ hx]
  linarith only [mul_le_mul_of_nonneg_right hgap hh.le, congrArg (fun y => 2 * cn * y) he]
private theorem drift_constant_le {c0 xs h K₁ K₂ sr D v r Sw SG d cn : ℝ} (hc0 : 0 ≤ c0) (hx : 0 < xs) (hh : 0 < h)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hsr : 0 ≤ sr) (hD : 0 ≤ D) (hv : 0 ≤ v) (hr : 0 ≤ r) (hSw : Sw ≤ c0)
    (hSG : SG ≤ c0 * xs⁻¹) (hc : 0 ≤ cn) (hd : |d - 1| * h ≤ 2 * cn) :
    2 * (c0 * xs⁻¹ + c0 * Sw * (K₂ * xs⁻¹) + c0 * (D * v) * Sw * (K₁ * (xs⁻¹ * h)) + SG * sr) +
      |d - 1| * (K₁ * (xs⁻¹ * h)) ≤
      (2 * (c0 * (1 + c0 * K₂ + sr) + c0 ^ 2 * K₁) + 2 * cn * K₁) * xs⁻¹ * (1 + (D + r) * h * v) := by
  have e₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSw hc0) (show 0 ≤ K₂ * xs⁻¹ by positivity)
  have e₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSw (show 0 ≤ c0 * (D * v) by positivity))
    (show 0 ≤ K₁ * (xs⁻¹ * h) by positivity)
  linarith only [e₁, e₂, mul_le_mul_of_nonneg_right hSG hsr,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ K₁ * xs⁻¹ by positivity),
    show 0 ≤ cn * K₁ * xs⁻¹ * ((D + r) * h * v) by positivity,
    show 0 ≤ c0 * (1 + c0 * K₂ + sr) * xs⁻¹ * ((D + r) * h * v) by positivity,
    show 0 ≤ c0 ^ 2 * K₁ * xs⁻¹ * (1 + r * h * v) by positivity]
-- Requirements
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open FiniteProductMoments in
private theorem eLpNorm_driftCoord_le {μ : Measure (BondField ι)} [IsProbabilityMeasure μ] {ρ : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hae : ∀ᵐ k ∂μ, ∀ b, ‖k b‖ < ρ) (p : ℝ → ℝ) (Ψ U : BondField ι → ℝ)
    (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (j : Fin 3 × ι) (w : ι → ℝ) (hw0 : ∀ b, 0 ≤ w b) {c0 xs Dv F1 F2 F3 : ℝ}
    (hc0 : 0 ≤ c0) (hx : 0 < xs) (hDv : 0 ≤ Dv) (hΨ : ContDiff ℝ 1 Ψ)
    (hder : ∀ k : BondField ι, (∀ b, ‖k b‖ < ρ) → fderiv ℝ Ψ k = fderiv ℝ U k)
    (hbd : ∀ k : BondField ι, (∀ b, ‖k b‖ < ρ) → |∑ i, G j i * fderiv ℝ U k (unitVariation i) - k j.2 j.1| ≤
      c0 * xs⁻¹ * (1 + xs * ∑ b, w b * (‖k b‖ ^ 2 + Dv * ‖k b‖)))
    (h1 : ∀ b, HasLpBound μ q (fun k : BondField ι => ‖k b‖ ^ 2) F1)
    (h2 : ∀ b, HasLpBound μ q (fun k : BondField ι => ‖k b‖) F2)
    (h3 : ∀ b, HasLpBound μ q (fun k : BondField ι => |deriv p ‖k b‖|) F3)
    (G' : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (d : ℝ) (hd : |d| ≤ 2) (hG : ∀ i, G' j i = d * G j i) :
    eLpNorm (fun k => driftCoord G' p Ψ k j) q μ ≤
      ENNReal.ofReal (2 * (c0 * xs⁻¹ + c0 * (∑ b, w b) * F1 + c0 * Dv * (∑ b, w b) * F2 +
        (∑ i, |G j i|) * F3) + |d - 1| * F2) := by
  -- The nonlinear and Hessian errors have the same convolution kernel.
  have hsum := weightedLp (μ := μ) hq w (fun b k => ‖k b‖ ^ 2 + Dv * ‖k b‖) hw0
    (fun b => HasLpBound.add hq (h1 b) ((h2 b).const_mul Dv))
  have hmain := (HasLpBound.add hq (HasLpBound.const (μ := μ) (Nat.ne_of_gt hq) 1)
    (hsum.const_mul xs)).const_mul (c0 * xs⁻¹)
  have hrim := weightedLp (μ := μ) hq (fun i => |G j i|) (fun i k => |deriv p ‖k i.2‖|)
    (fun _ => abs_nonneg _) (fun i => h3 i.2)
  -- Changing the covariance by d leaves a single linear correction to the drift.
  have htotal := HasLpBound.add hq ((HasLpBound.add hq hmain hrim).const_mul 2) ((h2 j.2).const_mul |d - 1|)
  refine (eLpNorm_mono_ae_real (MomentMethod.measurable_driftCoord G' p Ψ hΨ j).aestronglyMeasurable
    ?_).trans (htotal.2.2.trans_eq ?_)
  · filter_upwards [hae] with k hk
    have heq : driftCoord G' p Ψ k j = d * driftCoord G p Ψ k j + (d - 1) * k j.2 j.1 := by
      simp only [driftCoord, hG, mul_assoc, ← Finset.mul_sum]; ring
    rw [heq, Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; refine mul_le_mul hd ?_ (abs_nonneg _) (by norm_num)
      unfold driftCoord MomentMethod.gradientCoord; rw [hder k hk]
      conv_lhs => simp only [mul_add, Finset.sum_add_distrib, add_sub_right_comm]
      refine (abs_add_le _ _).trans (add_le_add (hbd k hk) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      simpa using abs_cutoffRadialDeriv_le p (k i.2) (EuclideanSpace.single i.1 1)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le (k j.2) j.1) (abs_nonneg _)
  · rw [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one, abs_of_nonneg hDv,
      abs_of_pos hx, abs_of_nonneg (show 0 ≤ c0 * xs⁻¹ by positivity),
      mul_add (c0 * xs⁻¹) 1, mul_one, ← mul_assoc (c0 * xs⁻¹) xs,
      mul_assoc c0 xs⁻¹ xs, inv_mul_cancel₀ hx.ne', mul_one]
    congr 1; ring
end GoodStateColdLaw
open scoped Topology
open TorusFrame TorusBalls LinearResponse
namespace GradientBoundSteps
-- Numbers
section Chart
variable {L u n : ℕ} [NeZero L] [NeZero n]
private theorem enclosingCell_eq_parentBlock (b : ChartBondIndex L u n) :
    enclosingCell b.1.1 = torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top (parentBlock L (toTorusSite (n * L) b.1.1)) := by
  have e := torusSiteInFrame_toTorusSite (CongruentAdmission.torusFrame_period_depth L u n) b.1.1
  have : NeZero (n * (torusFrame L u n).blockSide) := inferInstanceAs (NeZero (n * L))
  have h := enclosingCell_torusSiteInFrame (F := torusFrame L u n) (n := n) (fun _ => rfl) (toTorusSite (n * L) b.1.1)
  exact (congrArg enclosingCell e).symm.trans h
private theorem chordBondDist_le (hL : 2 ≤ L) (b b' : ChartBondIndex L u n) :
    chordBondDist (torusFrame L u n) b b' ≤ (TorusFields.supDist (toTorusSite (n * L) b.1.1) (toTorusSite (n * L) b'.1.1) : ℝ) := by
  rw [chordBondDist, enclosingCell_eq_parentBlock, enclosingCell_eq_parentBlock, cellSupDist_torusFrame,
    siteOfCell_torusSiteInFrame, siteOfCell_torusSiteInFrame]
  exact_mod_cast SharedProofs.supDist_parentBlock_le hL _ _
end Chart
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem weighted_drift_bound (Hf Hi : Matrix ι ι ℝ) (H : Matrix (ι × Fin 3) (ι × Fin 3) ℝ) (hHi : Hi * Hf = 1)
    {x xs K₀ Sκ Ah P₁ v fj Z : ℝ} (p : ι) (hx : 0 < x) (hxs : 0 < xs) (hxi : x⁻¹ ≤ 2 * xs⁻¹) (hK₀ : 0 ≤ K₀) (hSκ : 0 ≤ Sκ)
    (hP₁ : 0 ≤ P₁) (hv : 0 ≤ v) (hfj : 0 ≤ fj) (dj : ι → ℝ) (hdj : ∀ b, 0 ≤ dj b) (κ : ι → ι → ℝ)
    (hκ0 : ∀ b b', 0 ≤ κ b b') (hκS : ∀ b, ∑ b', κ b b' ≤ Sκ)
    (hH1 : ∑ b, |Hi p b| ≤ Ah) (hZ1 : 2 * K₀ * Ah ≤ Z) (hZ2 : K₀ * Sκ ≤ Z) (hZ3 : 3 * P₁ ≤ Z)
    (k : BondField ι) (g : Fin 3 × ι → ℝ)
    (hg : ∀ j : Fin 3 × ι, |g j - x * ∑ r : ι × Fin 3, H (j.2, j.1) r * k r.1 r.2| ≤
      K₀ * (1 + x * (∑ b, κ j.2 b * ‖k b‖) ^ 2))
    (hD : ∀ (b : ι) (e : Fin 3) (r : ι × Fin 3), |H (b, e) r - (if r.2 = e then Hf b r.1 else 0)| ≤
      P₁ * (1 + fj) * (1 + dj b) * κ b r.1 * v) (e : Fin 3) :
    |(∑ i : Fin 3 × ι, (if e = i.1 then x⁻¹ * Hi p i.2 else 0) * g i) - k p e| ≤
      Z * xs⁻¹ * (1 + xs * ∑ b', (∑ b, |Hi p b| * κ b b' * (1 + dj b)) * (‖k b'‖ ^ 2 + (1 + fj) * v * ‖k b'‖)) := by
  -- Combine the nonlinear and Hessian errors before applying the inverse.
  let W b b' := κ b b' * (1 + dj b)
  let A b := ‖k b‖ ^ 2 + (1 + fj) * v * ‖k b‖
  have hZ : 0 ≤ Z := le_trans (by positivity) hZ2
  have hrow (b : ι) : |x⁻¹ * g (e, b) - ∑ b', Hf b b' * k b' e| ≤ x⁻¹ * K₀ + Z * ∑ b', W b b' * A b' := by
    let m := ∑ r : ι × Fin 3, H (b, e) r * k r.1 r.2
    have h₁ : |x⁻¹ * g (e, b) - m| ≤ x⁻¹ * K₀ + K₀ * Sκ * ∑ b', κ b b' * ‖k b'‖ ^ 2 := by
      rw [show x⁻¹ * g (e, b) - m = x⁻¹ * (g (e, b) - x * m) by field_simp, abs_mul, abs_of_pos (inv_pos.mpr hx)]
      refine (mul_le_mul_of_nonneg_left (hg (e, b)) (inv_pos.mpr hx).le).trans ?_
      rw [← mul_assoc, mul_add, mul_one, ← mul_assoc, mul_right_comm x⁻¹ K₀ x,
        inv_mul_cancel₀ hx.ne', one_mul, mul_assoc K₀]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (FinitePowerEstimates.weighted_sum_sq_le Finset.univ (κ b) (fun b' => ‖k b'‖)
          (fun b' _ => hκ0 b b') (hκS b)) hK₀)
    let D b' := P₁ * (1 + fj) * (1 + dj b) * κ b b' * v
    have h₂ : |m - ∑ b', Hf b b' * k b' e| ≤ 3 * ∑ b', D b' * ‖k b'‖ := by
      have hdiag : ∑ r : ι × Fin 3, (if r.2 = e then Hf b r.1 else 0) * k r.1 r.2 =
          ∑ b', Hf b b' * k b' e := by simp [Fintype.sum_prod_type, ite_mul]
      unfold m; rw [← hdiag, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
        (b := ∑ r : ι × Fin 3, D r.1 * ‖k r.1‖) (Finset.sum_le_sum fun r _ => ?_) ?_)
      · rw [← sub_mul, abs_mul]
        exact mul_le_mul (hD b e r) (show |k r.1 r.2| ≤ ‖k r.1‖ by simpa using PiLp.norm_apply_le (k r.1) r.2)
          (abs_nonneg _) ((abs_nonneg _).trans (hD b e r))
      · simp [Fintype.sum_prod_type, Finset.mul_sum]
    refine (abs_sub_le _ m _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [add_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun b' _ => ?_)
    have hκ := hκ0 b b'; have hd := hdj b
    dsimp only [W, D, A]
    have hK := mul_le_mul_of_nonneg_right hZ2 (show 0 ≤ κ b b' * ‖k b'‖ ^ 2 by positivity)
    have hP := mul_le_mul_of_nonneg_right hZ3 (show 0 ≤ κ b b' * (1 + dj b) * (1 + fj) * v * ‖k b'‖ by positivity)
    linarith only [hK, hP, show 0 ≤ Z * κ b b' * dj b * ‖k b'‖ ^ 2 by positivity]
  have s1 : ∑ i : Fin 3 × ι, (if e = i.1 then x⁻¹ * Hi p i.2 else 0) * g i = x⁻¹ * ∑ b, Hi p b * g (e, b) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [ite_mul, Finset.mul_sum, mul_assoc]
  have s2 : k p e = ∑ b, Hi p b * ∑ b', Hf b b' * k b' e := by
    have h1 := congrFun (Matrix.mulVec_mulVec (fun b' => k b' e) Hi Hf) p
    rw [hHi, Matrix.one_mulVec] at h1; simpa [Matrix.mulVec, dotProduct] using h1.symm
  have he : (∑ i : Fin 3 × ι, (if e = i.1 then x⁻¹ * Hi p i.2 else 0) * g i) - k p e =
      ∑ b, Hi p b * (x⁻¹ * g (e, b) - ∑ b', Hf b b' * k b' e) := by
    rw [s1, s2, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [he]
  have hb (b : ι) := (abs_mul (Hi p b) _).le.trans (mul_le_mul_of_nonneg_left (hrow b) (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => hb b).trans ?_)
  simp only [mul_add _ (x⁻¹ * K₀), Finset.sum_add_distrib]
  rw [mul_add (Z * xs⁻¹), mul_one, ← Finset.sum_mul, ← mul_assoc (Z * xs⁻¹) xs, mul_assoc Z xs⁻¹ xs, inv_mul_cancel₀ hxs.ne', mul_one]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ Ah * (2 * xs⁻¹ * K₀) := mul_le_mul hH1 (mul_le_mul_of_nonneg_right hxi hK₀)
        (by positivity) ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hH1)
      _ = 2 * K₀ * Ah * xs⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hZ1 (by positivity)
  · simp only [W, A, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => by ring)
end GradientBoundSteps
open GradientBoundSteps GoodStateColdLaw FiniteProductMoments in
set_option exponentiation.threshold 2000 in
theorem goodStateColdLaw (hHF : hessianOverExpFieldStatement) (hFl : gaussianChainFluctuationsStatement)
    (hHess : stepHessianPosDefStatement) (hNH : goodStatePotentialNearHessianStatement)
    (hMo : GaussianMomentBound) (hRm : cutoffDerivMomentsStatement) : goodStateColdLawStatement := by
  unfold gaussianChainFluctuationsStatement ForAllPoints at hFl
  unfold goodStatePotentialNearHessianStatement at hNH
  unfold goodStateColdLawStatement ForAllPoints
  refine ForAllParameters.mono_on (ForAllParameters.inter ForAllParameters.cold_regime
    (ForAllParameters.inter hNH (ForAllParameters.inter (forAllParameters_of_holdsOnParameters hHess) hFl))) ?_
  rintro Λ _ ⟨⟨c, _, hties, -⟩, ⟨hD, Dc, W, K₀, Xc, Cw, hDc, hW, hK₀, hyc, hChart⟩, hH, _, cf, _, hcf, _, hfl⟩
  -- Use the same exponential decay rate in the Hessian and gradient estimates.
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, hc⟩ := hties; have hL : Odd Λ.stepParams.side := hD.L_odd
  have hL40 : 2 ^ 40 ≤ Λ.stepParams.side := hD.L_ge
  have hL2 : 2 ≤ Λ.stepParams.side := by omega
  have hc' : c.Admissible Λ.stepParams.coupling Λ.stepParams.side := hc
  have hσ : 0 < Λ.table.threshold := hD.σ_pos
  have hlam : 0 < Λ.table.lam := hD.chain.2.2.1
  have hLp : (1 : ℝ) ≤ Λ.table.side := by exact_mod_cast hD.L_odd.pos
  have hN0 : 0 < c.N 0 := hc.positivity.2.2.2.2.2.1 0
  have hN0' : 0 < Λ.table.N 0 := by rw [← t6]; exact hN0
  set e₀ : ℝ := Λ.table.N 0 * Λ.table.threshold with he₀; have he₀0 : 0 ≤ e₀ := by positivity
  have hroom : e₀ ≤ 1 / (64 * (Λ.table.side : ℝ)) := by
    rw [le_div_iff₀ (by positivity), he₀]
    nlinarith only [hD.σ_L, show 0 < Λ.table.threshold * Λ.table.side by positivity,
      show 0 < Λ.table.N 0 * Λ.table.threshold * Λ.table.side by positivity]
  have hcold1 : Λ.table.threshold + 8 * e₀ < c.σA := by
    rw [t4, he₀]; linarith only [hD.cold_le, hD.ballRadius_pos, hσ]
  obtain ⟨P, hP, hmat⟩ := hHF Λ.stepParams.coupling Λ.stepParams.side c hD.a_ge hL hL40 hc' Λ.table.threshold e₀
    (64 * c.N 0) hσ he₀0 hroom hcold1 (by positivity)
  have hδ : 0 < Λ.table.δ₁ := hD.δ₁_pos
  obtain ⟨S₁, hS₁0, hS₁⟩ := CellCounting.expWeightSumsBounded Λ.stepParams.side (Λ.table.δ₁ / 2) hL (by positivity)
  rw [t1] at hmat
  obtain ⟨S₃, hS₃0, hS₃⟩ := CellCounting.expWeightSumsBounded Λ.stepParams.side cf hL hcf
  set Ah : ℝ := 2 / Λ.table.lam * (1 + 1 / cf) * S₃ with hAhd
  let c0 := max (max (2 * K₀ * Ah) (K₀ * S₁)) (max (3 * P) (max (Ah * S₁) (2 * Ah)))
  obtain ⟨hZA, hZB⟩ := max_le_iff.mp (show c0 ≤ c0 from le_rfl); obtain ⟨hZ1, hZ2⟩ := max_le_iff.mp hZA
  obtain ⟨hZ3, hZ4, hZ5⟩ := (max_le_iff.mp hZB).imp id max_le_iff.mp
  have hc00 : 0 ≤ c0 := (show 0 ≤ 3 * P by positivity).trans hZ3
  obtain ⟨Xσ, hσx⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_lt_const
      (show 0 < Λ.table.threshold / 128 by positivity))
  have hCrq := fun r : ℕ => hRm (Λ.stepParams.threshold / 64) Λ.table.cutoff
    Λ.table.lam Dc W hD.ballRadius_pos hD.cut hlam hDc hW 1 (2 * max r 1) 0 le_rfl
    (by have := le_max_right r 1; omega)
  choose Crq hCr0 hCr using hCrq
  let r := 4 * Λ.k; let Q := 2 * r
  have hr : 1 ≤ r := Nat.mul_pos (by decide : 0 < 4) (NeZero.pos Λ.k)
  have hQ : 1 ≤ Q := Nat.mul_pos (by decide : 0 < 2) hr
  let Cr := (Crq r) ^ ((Q : ℝ)⁻¹); have hCr' : 0 ≤ Cr := Real.rpow_nonneg (hCr0 r) _
  set lam := Λ.table.lam with hlamd; let Mq := gaussianMomentConst W lam
  have hMq (q) : 0 ≤ Mq q := div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
  let cn := |Cw|
  let K (q : ℕ) := (Mq q * 2 ^ q) ^ (((2 * q : ℕ) : ℝ)⁻¹)
  let K₁ := K Q; let K₂ := K₁ ^ 2
  set Kd := 2 * (c0 * (1 + c0 * K₂ + Cr) + c0 ^ 2 * K₁) + 2 * cn * K₁ with hKd
  set Cq : ℕ → ℝ := fun q => if q = 0 then Kd else
    max (12 * (Real.sqrt (2 / lam) * (eLpNorm id (q : ENNReal) (gaussianReal 0 1)).toReal)) (12 * K q) with hCqd
  refine ⟨Cq, 1, max (max Xc Xσ) 1,
    one_pos, hyc.trans ((le_max_left _ _).trans (le_max_left _ _)), @fun S hx d n _ hd hn => ?_⟩
  obtain ⟨⟨hxc, hxσ⟩, hx1⟩ := (max_le_iff.mp hx).imp max_le_iff.mp id; have hx0 := zero_lt_one.trans_le hx1
  have hh0 : 0 < S.scaleCoupling ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have hside : Λ.table.n₀ ≤ n := (S.n₀_le_levelSide (S.lastSeparated + d + 1)).trans_eq hn.symm
  have hn₀ : 4096 ≤ Λ.table.n₀ := hD.n₀_ge; have h64 : 64 ≤ n := by omega
  let H := trivialHessian Λ.stepParams.coupling Λ.stepParams.side (S.lastSeparated + d) n
  have hHn : H.PosDef := hH (S.lastSeparated + d) n hside; refine ⟨fluctuationCov_posSemidef hHn, ?_, ?_⟩
  · intro q hq; have hq0 : q ≠ 0 := by omega
    have hdiag : ∀ b, H⁻¹ b b ≤ 2 / lam := fun b => by
      simpa [lam, supDist_self] using (le_abs_self _).trans (hfl S (S.lastSeparated + d) n h64 b b)
    refine (weightedCurvatureNorm_fluctuation_le (lam := lam) (by exact_mod_cast hq) (ENNReal.natCast_ne_top q) hHn hdiag).trans
      (ENNReal.ofReal_le_ofReal ?_)
    simp only [hCqd, if_neg hq0]; exact le_max_left _ _
  intro V Y hg; obtain ⟨facts, coord, hxR, hNear⟩ := hChart S hxc d n hd hn V Y hg
  let R := (S.tower.stage (S.lastSeparated + d)).toStepSetup
  let U := S.smoothedField (S.lastSeparated + d + 1) n V
  have hon : R.OnParameters Λ.table Λ.floor := facts.onParameters; have hcutR := hon.cutoff_at_ball hD
  have hCrR : ∀ r, CutoffDerivMomentBoundAt R.ballRadius R.barrierFn lam Dc W 1 (2 * max r 1) 0 (Crq r) := by
    simpa only [hon.barrierFn_eq] using! hCr
  have hCharts : chartLawMomentBounds R R.depth U lam W Crq := by
    obtain ⟨Ψ, hΨ3, hΨe, _, hmean, hF⟩ :=
      hNear.normalizedLaw_moments hMo ConvexObservables.normalizedBallLaw_isProbability
        ColdStepAtMirrorFrames.cutoffFactor_isRadialCutoff coord.radius_pos hcutR hlam hxR hD.rt_pos.le hCrR
    refine ⟨Ψ, hΨ3.of_le (by norm_num), fun Φ => ?_, fun k hk => fderiv_eq_of_eqOn_balls hΨe hk, hF⟩
    rw [hmean, coldExpectation_eq_stepMean coord]
    unfold ballExpectation; rw [CutoffExpectation.density_congr hΨe]
  have hRt : R.depth = S.lastSeparated + d := S.stage_depth _
  obtain ⟨Ψ, hC1, hrepr, hder, hmom⟩ := hRt ▸ hCharts
  have hρR : 0 < (S.tower.stage (S.lastSeparated + d)).toStepSetup.ballRadius := hD.ballRadius_pos
  obtain ⟨hprob, -, hint, hae, -, -, -, -, -, -, -⟩ := ConvexObservables.normalizedBallLaw_isProbability _ _ _ Ψ hρR hcutR hC1.continuous
  let μ := normalizedBallLaw (cutoffFactor R.ballRadius R.barrierFn) Ψ
  let ι := ChartBondIndex Λ.stepParams.side (S.lastSeparated + d) n
  have hf (q : ℕ) (hq : 1 ≤ q) (b : ι) : HasLpBound μ (2 * q) (fun k => ‖k b‖)
    (K q * S.scaleCoupling ^ (-(1 / 2) : ℝ)) := chartLpBound hae b hq hx0 facts.half (hMq q) (hmom.norm_moment_le q b)
  have hK0 (q) : 0 ≤ K q := Real.rpow_nonneg (mul_nonneg (hMq q) (by positivity)) _
  refine ⟨_, _, Ψ, hρR, hcutR, hC1, hrepr, @fun q hq => ?_, fun j => ?_⟩
  · have hp : 0 ≤ S.scaleCoupling ^ (-(1 / 2) : ℝ) := by positivity
    have hq0 : q ≠ 0 := by omega
    have hq' : (1 : ENNReal) ≤ (q : ENNReal) := by exact_mod_cast hq
    refine (weightedCurvatureNorm_extendChart_le (u := S.lastSeparated + d) (L := Λ.stepParams.side)
      (m := n) (ω := fun _ => 1) (V := K q * S.scaleCoupling ^ (-(1 / 2) : ℝ)) μ hq' (fun k e b => k b e) ?_ ?_).trans ?_
    · exact fun e b => ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp (continuous_apply b)).aestronglyMeasurable
    · intro e b _ _; rw [ENNReal.ofReal_one, one_mul]
      exact le_trans (eLpNorm_mono_real
        ((EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp (continuous_apply b)).aestronglyMeasurable
        fun k => by simpa using PiLp.norm_apply_le (k b) e)
        ((hf q hq b).mono_exponent (show q ≤ 2 * q by omega)).2.2
    · rw [← mul_assoc]; simp only [hCqd, if_neg hq0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  · have hRx : R.coupling = S.coupling (S.lastSeparated + d) :=
      (S.storedStageOnFlow (Nat.le_of_succ_le facts.nextLevel)).coupling_eq
    have hhalf := facts.half.trans_eq hRx
    have hxu0 : 0 < S.coupling (S.lastSeparated + d) := lt_of_lt_of_le (by positivity) hhalf
    have hxi : (S.coupling (S.lastSeparated + d))⁻¹ ≤ 2 * S.scaleCoupling⁻¹ := by
      rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ hxu0 hx0]; linarith only [hhalf]
    have hinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hHn.det_pos.ne')
    obtain ⟨hax, -, hcurv, -⟩ := facts.cutoff
    have hv0 := S.localCurvature_nonneg (S.lastSeparated + d + 1) n V
    have h32v : 32 * (S.rangeSq : ℝ) * S.localCurvature (S.lastSeparated + d + 1) n V < Λ.table.threshold := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg.curvature_le (by positivity)) ?_
      have hr := range_pow_times_power_le hx1 (Nat.cast_nonneg S.range)
        (TorusLumps.clusterRange_le_two_mul_rpow_hundredth hx1) 2 (-(1 / 4)) (-(1 / 5)) (by norm_num)
      rw [show S.rangeSq = S.range ^ 2 from rfl, Nat.cast_pow]; linarith only [hr, hσx _ hxσ]
    have h64v := facts.small
    have hB := CutoffProfile.norm_cutoffCoords_bounds Λ.stepParams V (S.originSite (S.lastSeparated + d + 1) n)
      facts.range hv0 hax
    have hσA : Λ.table.threshold < c.σA := by linarith only [hcold1, he₀0]
    have hρ1 : c.ρA ≤ 1 := t3.symm ▸ hD.chain.2.2.2.2.1
    have hw2 : ∀ dd : (torusFrame Λ.stepParams.side (S.lastSeparated + d) n).Site (S.lastSeparated + d) × Fin 4,
        ‖frameCoordField false Λ.stepParams.coupling Λ.table.ρA (S.tower.stage (S.lastSeparated + d)).toStepSetup.frameReach
          (readAtLevel (torusFrame Λ.stepParams.side (S.lastSeparated + d) n) (torusFrame Λ.stepParams.side (S.lastSeparated + d) n).top
            (S.smoothedField (S.lastSeparated + d + 1) n V)) dd.1 dd.2‖ ≤
            64 * c.N 0 * S.localCurvature (S.lastSeparated + d + 1) n V := fun dd => by
      let v := 64 * S.localCurvature (S.lastSeparated + d + 1) n V
      have hlim : Filter.Tendsto id (𝓝[>] v) (𝓝 v) := Filter.tendsto_id.mono_left nhdsWithin_le_nhds
      rw [mul_comm 64 (c.N 0), mul_assoc]; refine ge_of_tendsto (hlim.const_mul (c.N 0)) ?_
      filter_upwards [Ioc_mem_nhdsGT (h64v.trans hσA)] with s hs
      have hs0 : 0 < s := lt_of_le_of_lt (by unfold v; positivity) hs.1
      have h1 := ResponseInTheExpansion.SharedEstimates.norm_bondFrameCoord_le
        ColdStepAtMirrorFrames.reflectedField_smallCurvature hL hc' hρ1
        (G := torusFrame Λ.stepParams.side (S.lastSeparated + d) n) rfl _ facts.reach
        (fun _ => facts.room) (readAtLevel (torusFrame Λ.stepParams.side (S.lastSeparated + d) n)
          (torusFrame Λ.stepParams.side (S.lastSeparated + d) n).top U) s hs0 hs.2
        (SharedProofs.isSmallCurvature_readAtLevel (V := U) fun x μ ν hq => (hcurv 1 zero_le_one le_rfl x μ ν hq).trans_lt hs.1) dd
      rwa [t3] at h1
    have hw1 := fun dd => (hw2 dd).trans (show
        64 * c.N 0 * S.localCurvature (S.lastSeparated + d + 1) n V ≤ e₀ from by
      rw [he₀, ← t6]
      linarith only [mul_le_mul_of_nonneg_left h64v.le hN0.le])
    have hDm := fun b e q => hmat (S.lastSeparated + d) n h64
      (S.cutoffLie (S.lastSeparated + d + 1) n V) (S.originSite (S.lastSeparated + d + 1) n)
      (S.localCurvature (S.lastSeparated + d + 1) n V) (8 * (S.rangeSq : ℝ) * S.localCurvature (S.lastSeparated + d + 1) n V) hv0
      (fun dd => (hB dd).1) (fun dd => (hB dd).2) (by linarith only [h32v]) _ hw1 hw2 b e q
    let F := torusFrame Λ.stepParams.side (S.lastSeparated + d) n
    let κ (b b' : ι) := Real.exp (-(Λ.table.δ₁ / 2 * chordBondDist F b b'))
    have hκS (b : ι) : ∑ b', κ b b' ≤ S₁ := by
      have h := (hS₁ F rfl (enclosingCell b.1.1)).1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun b' _ => ?_)) h
      unfold κ chordBondDist; rw [BlockLines.cellSupDist_comm]
    have hpoint : chartGradientBound R (S.lastSeparated + d) U Λ.table.δ₁ K₀ :=
      hRt ▸ fun k hk j => hNear.deriv_near_linear k hk (j.2, j.1)
    have hRa : R.anchorRadius = Λ.table.ρA := hon.anchorRadius_eq
    let dj (b : ι) : ℝ :=
      TorusFields.supDist (toTorusSite (n * Λ.stepParams.side) j.2.1.1) (toTorusSite (n * Λ.stepParams.side) b.1.1)
    have hdj0 (b : ι) : 0 ≤ dj b := Nat.cast_nonneg _
    have hAh : ∑ b, |H⁻¹ j.2 b| * (1 + dj b) ≤ Ah := by
      have hs3 := (hS₃ F rfl (enclosingCell j.2.1.1)).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs3 (show 0 ≤ 2 / Λ.table.lam * (1 + 1 / cf) by positivity))
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
      have h1 := hfl S (S.lastSeparated + d) n h64 j.2 b
      have h2 := HessianOverExpFieldSteps.one_add_mul_exp_le (δ := 4 * cf) (by positivity) (hdj0 b)
      rw [show 4 * cf / 2 = 2 * cf by ring, show 4 / (4 * cf) = 1 / cf by field_simp,
        show 4 * cf / 4 = cf by ring] at h2
      have h3 : (cellSupDist (enclosingCell b.1.1) (enclosingCell j.2.1.1) : ℝ) ≤ dj b := by
        rw [BlockLines.cellSupDist_comm]; exact chordBondDist_le (L := Λ.stepParams.side) hL2 j.2 b
      have h4 := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h3 hcf.le))
      refine (mul_le_mul_of_nonneg_right h1 (add_nonneg zero_le_one (hdj0 b))).trans ?_
      rw [mul_assoc (2 / Λ.table.lam), mul_comm (Real.exp _) (1 + dj b), mul_assoc (2 / Λ.table.lam) (1 + 1 / cf)]
      exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (by positivity)
    have hh1 : ∑ b, |H⁻¹ j.2 b| ≤ Ah := by
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) hAh
      exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (hdj0 b))
    -- One convolution controls both errors in the drift.
    let w (b' : ι) := ∑ b, |H⁻¹ j.2 b| * κ b b' * (1 + dj b)
    have hw0 (b' : ι) : 0 ≤ w b' := Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (add_nonneg zero_le_one (hdj0 b))
    have hwsum : ∑ b', w b' ≤ c0 := by
      unfold w; rw [Finset.sum_comm]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right hAh hS₁0).trans hZ4); rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hκS b) (mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (hdj0 b)))
    let G := fluctuationCov Λ.stepParams.coupling Λ.stepParams.side (S.coupling (S.lastSeparated + d))
      (S.lastSeparated + d) n
    have hGs : ∑ i, |G j i| ≤ c0 * S.scaleCoupling⁻¹ := by
      change ∑ i : Fin 3 × ι, |if j.1 = i.1 then
        (S.coupling (S.lastSeparated + d))⁻¹ * H⁻¹ j.2 i.2 else 0| ≤ _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [apply_ite (abs : ℝ → ℝ), abs_zero, Fintype.sum_ite_eq, abs_mul,
        abs_of_pos (inv_pos.2 hxu0), ← Finset.mul_sum]
      have h1 := mul_le_mul hxi hh1 (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      rw [mul_right_comm (2 : ℝ) S.scaleCoupling⁻¹ Ah] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hZ5 (by positivity))
    have hbd (k : BondField ι) (hk : ∀ b, ‖k b‖ < R.ballRadius) :
        |∑ i, G j i * fderiv ℝ (chartPotential R (S.lastSeparated + d) U) k (unitVariation i) - k j.2 j.1| ≤
        c0 * S.scaleCoupling⁻¹ * (1 + S.scaleCoupling * ∑ b, w b * (‖k b‖ ^ 2 +
          (1 + (TorusFields.supDist (toTorusSite (n * Λ.stepParams.side) j.2.1.1)
            (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) : ℝ)) * S.localCurvature (S.lastSeparated + d + 1) n V * ‖k b‖)) := by
      have hg' := hpoint k hk; rw [show R.coupling = S.coupling (S.lastSeparated + d) from hRx, hRa] at hg'
      refine weighted_drift_bound H H⁻¹ _ hinv j.2 hxu0 hx0 hxi hK₀ hS₁0 hP hv0 (Nat.cast_nonneg _)
        dj hdj0 κ (fun _ _ => (Real.exp_pos _).le) hκS hh1 hZ1 hZ2 hZ3 k _ hg' ?_ j.1
      refine @fun b e q => (hDm b e q).trans ?_
      let x := toTorusSite (n * Λ.stepParams.side) b.1.1
      let y := toTorusSite (n * Λ.stepParams.side) j.2.1.1
      let o := S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)
      let o' := S.originSite (S.lastSeparated + d + 1) n
      have hcb : (TorusFields.supDist (parentBlock Λ.stepParams.side x) o' : ℝ) ≤
          (TorusFields.supDist y x : ℝ) + (TorusFields.supDist y o : ℝ) := by
        have hp := SharedProofs.supDist_parentBlock_le hL2 x (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side))
        rw [S.parentBlock_originSite hL] at hp; exact_mod_cast hp.trans (TorusFields.supDist_triangle_left x y o)
      have hdist : 1 + (TorusFields.supDist (parentBlock Λ.stepParams.side x) o' : ℝ) ≤
          (1 + (TorusFields.supDist y o : ℝ)) * (1 + (TorusFields.supDist y x : ℝ)) := by
        linarith only [hcb, mul_nonneg (Nat.cast_nonneg (α := ℝ) (TorusFields.supDist y o))
          (Nat.cast_nonneg (α := ℝ) (TorusFields.supDist y x))]
      dsimp only [x, y, o, o'] at hdist; dsimp only [κ, dj, F]
      rw [enclosingCell_eq_parentBlock b, cellSupDist_torusFrame, siteOfCell_torusSiteInFrame, siteOfCell_torusSiteInFrame]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdist (mul_nonneg hP (Real.exp_pos _).le)) hv0).trans_eq (by ring)
    have f1 (b : ι) : HasLpBound μ Q (fun k => ‖k b‖ ^ 2) (K₂ * S.scaleCoupling⁻¹) := by
      have h := HasLpBound.pow (p := 2) (k := Q) (by decide) (hf Q hQ b)
      rwa [mul_pow, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt hx0.le] at h
    have f2 (b : ι) : HasLpBound μ Q (fun k => ‖k b‖)
        (K₁ * (S.scaleCoupling⁻¹ * S.scaleCoupling ^ ((1 : ℝ) / 2))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx0, show (-1 : ℝ) + 1 / 2 = -(1 / 2) by norm_num]
      exact (hf Q hQ b).mono_exponent (by omega)
    have f3 (b : ι) : HasLpBound μ Q (fun k => |deriv R.barrierFn ‖k b‖|) Cr := by
      have hc : Continuous fun k : BondField ι => ‖k b‖ := by fun_prop
      refine lpBound_of_integral_pow (K := Crq r) (Nat.ne_of_gt hQ)
        (((measurable_deriv R.barrierFn).comp hc.measurable).abs).aestronglyMeasurable ?_ ?_
      · simpa only [abs_abs] using! hmom.integrable_deriv_pow r b hr
      · simpa only [abs_abs] using! hmom.deriv_moment_le r b hr
    have hK₁' : 0 ≤ K₁ := hK0 Q; have hK₂' : 0 ≤ K₂ := sq_nonneg _
    have hq' : 8 * (Λ.k : ENNReal) = (Q : ENNReal) := by
      unfold Q r; push_cast; ring
    rw [hq', show Cq 0 = Kd by simp [hCqd], hKd]
    have hnear := facts.near.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hx1))
    let d₀ := S.coupling (S.lastSeparated + d) / S.scaleCoupling
    have hd₀ : |d₀| ≤ 2 := by
      rw [abs_of_pos (show 0 < d₀ from div_pos hxu0 hx0)]
      exact (div_le_iff₀ hx0).mpr (hRx.symm.le.trans facts.upper)
    refine (eLpNorm_driftCoord_le hQ hae R.barrierFn Ψ (chartPotential R (S.lastSeparated + d) U)
      G j w hw0 hc00 hx0 (mul_nonneg (by positivity) hv0) hC1 hder hbd f1 f2 f3 _ d₀ hd₀ (fun i => ?_)).trans
      (ENNReal.ofReal_le_ofReal (drift_constant_le hc00 hx0 hh0 hK₁' hK₂' hCr' (by positivity)
        hv0 (Nat.cast_nonneg S.range) hwsum hGs (abs_nonneg _) (coupling_ratio_bound hx0 (abs_nonneg _) hnear)))
    simp only [G, d₀, fluctuationCov]
    split_ifs <;> field_simp <;> ring
end MomentLaw
end YangMills.Construction
