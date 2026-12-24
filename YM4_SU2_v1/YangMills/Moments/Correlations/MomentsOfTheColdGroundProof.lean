import YangMills.Moments.Correlations.CurlComparison
import YangMills.Moments.Correlations.GaussianFluctuationMoments
import YangMills.Flow.Observables.ImageOfOneAtABlockProof
namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
open BlockAverages MomentMethod TorusFields StepSettings ResponseInTheExpansion
namespace ColdFineFieldAux
open scoped Classical
-- Numbers
private theorem bound_curl_aux {K d v y ω ε r B : ℝ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hω : 0 ≤ ω) (hωy : ω ≤ y ^ 2) (hε : 0 ≤ ε) (hr : 1 ≤ r) (hεr : ε ≤ r * y) (hB : 0 ≤ B) :
    K * ((d + 2) * (v + ω + ε)) ^ 2 + 4 * ω ≤ (16 * K + 4 + 1 + 4 * B) * (1 + d) ^ 2 * (r ^ 2 * (v + y) ^ 2) := by
  have hω' : ω ≤ y := hωy.trans (by nlinarith)
  have hV : v + ω + ε ≤ 2 * r * (v + y) := by
    linarith only [hω', hεr, le_mul_of_one_le_left hy hr, le_mul_of_one_le_left hv hr, hv]
  have hU : (d + 2) * (v + ω + ε) ≤ 4 * ((1 + d) * r * (v + y)) :=
    (mul_le_mul (show d + 2 ≤ 2 * (1 + d) by linarith) hV (by positivity) (by positivity)).trans_eq (by ring)
  have hW : ω ≤ ((1 + d) * r * (v + y)) ^ 2 := hωy.trans
    (pow_le_pow_left₀ hy ((le_add_of_nonneg_left hv).trans (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by linarith) hr))) 2)
  calc
    _ ≤ K * (4 * ((1 + d) * r * (v + y))) ^ 2 + 4 * ((1 + d) * r * (v + y)) ^ 2 := by gcongr
    _ = (16 * K + 4) * (1 + d) ^ 2 * (r ^ 2 * (v + y) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity)
private theorem exists_large_scale (G κ : ℝ) (hκ : 0 ≤ κ) : ∃ Z₀ : ℝ, 200 ≤ Z₀ ∧
    ∀ z m v : ℝ, Z₀ ≤ z → 0 ≤ m → m ≤ 4 * z ^ 2 → 0 ≤ v → v ≤ (z ^ 25)⁻¹ → 10 ^ 4 *
    G ^ 2 * (2 * m + 6 + 3) ^ 2 * (v + (z ^ 200)⁻¹ + (z ^ 49)⁻¹) ≤ 1 ∧ κ * ((2 * m + 6 + 1) * v) ≤
    1 / 64 ∧ 2 * (2 * m + 6) + 2 < z ^ 50 ∧ v / 2 + 8 * (z ^ 49)⁻¹ + 5 * (z ^ 200)⁻¹ ≤ (z ^ 25)⁻¹ := by
  have hG0 : 0 ≤ 10 ^ 4 * G ^ 2 * 3 := by positivity
  refine ⟨10 ^ 4 * G ^ 2 * 3 + 64 * κ + 200, by linarith, ?_⟩
  intro z m v hz hm0 hm hv0 hv; have hz200 : 200 ≤ z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  -- One extra power of the scale absorbs each fixed coefficient.
  have absorb {a : ℝ} {i j : ℕ} (ha : a ≤ z) (hij : i < j) : a * z ^ i ≤ z ^ j := by
    calc
      _ ≤ z * z ^ i := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = z ^ (i + 1) := (pow_succ' z i).symm
      _ ≤ _ := pow_le_pow_right₀ hz1 hij
  have shift {a : ℝ} {i j : ℕ} (h : a * z ^ i ≤ z ^ j) : a * (z ^ j)⁻¹ ≤ (z ^ i)⁻¹ := by
    rwa [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), mul_comm]
  have hA : 2 * m + 6 + 3 ≤ z ^ 3 := by
    have h := absorb (i := 2) (j := 3) (show (17 : ℝ) ≤ z by linarith) (by decide)
    linarith [one_le_pow₀ hz1 (n := 2)]
  have h200 := inv_anti₀ (pow_pos hz0 49) (pow_le_pow_right₀ hz1 (show 49 ≤ 200 by decide))
  have h26 := shift (absorb (i := 25) (j := 49) (show (26 : ℝ) ≤ z by linarith) (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : v + (z ^ 200)⁻¹ + (z ^ 49)⁻¹ ≤ 3 * (z ^ 25)⁻¹ := by linarith [show 0 ≤ (z ^ 49)⁻¹ by positivity]
    calc
      _ ≤ 10 ^ 4 * G ^ 2 * (z ^ 3) ^ 2 * (3 * (z ^ 25)⁻¹) := by gcongr
      _ = (10 ^ 4 * G ^ 2 * 3 * z ^ 6) * (z ^ 25)⁻¹ := by ring
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity), one_mul]; exact absorb (by linarith) (by decide)
  · have hA' : 2 * m + 6 + 1 ≤ z ^ 3 := by linarith
    calc
      _ ≤ κ * (z ^ 3 * (z ^ 25)⁻¹) := by gcongr
      _ ≤ 1 / 64 := by
        rw [← mul_assoc, mul_inv_le_iff₀ (by positivity)]
        linarith [absorb (i := 3) (j := 25) (show 64 * κ ≤ z by linarith) (by decide)]
  · have h := absorb (i := 2) (j := 50) (show (31 : ℝ) ≤ z by linarith) (by decide)
    linarith [one_le_pow₀ hz1 (n := 2)]
  · linarith [show 0 ≤ (z ^ 49)⁻¹ by positivity]
private theorem tail_count_le {z m x Cm : ℝ} (k N : ℕ) (hk : k = 50 * N + 10) (hz : 1 ≤ z) (hx : x = z ^ 100) (hm0 : 0 ≤ m) (hm : m ≤ 4 * z ^ 2) (hC : 0 ≤ Cm) (xu : ℝ)
    (hxu : x / 2 ≤ xu) : (4 * (4 * m + 13) ^ 4) * ((Cm * (xu ^ k)⁻¹) / ((z ^ 49)⁻¹) ^ (2 * k)) ≤
      (4 * 29 ^ 4 * 2 ^ k * Cm) * x ^ (-(N : ℝ)) := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have h1 : 4 * m + 13 ≤ 29 * z ^ 2 := by linarith [one_le_pow₀ hz (n := 2)]
  have hu : (xu ^ k)⁻¹ ≤ 2 ^ k * (x ^ k)⁻¹ := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hxu k)).trans_eq ?_
    rw [div_pow, inv_div, div_eq_mul_inv]
  -- Count the block and the threshold against the available moment in one power comparison.
  have hpow : z ^ 8 * z ^ (98 * k) * (x ^ k)⁻¹ ≤ x ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg hx0.le, Real.rpow_natCast, mul_inv_le_iff₀ (by positivity),
      le_inv_mul_iff₀ (by positivity), hx, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ hz (by omega)
  have he : (((z ^ 49)⁻¹) ^ (2 * k))⁻¹ = z ^ (98 * k) := by rw [inv_pow, inv_inv, ← pow_mul, ← Nat.mul_assoc]
  rw [div_eq_mul_inv, he]
  calc
    _ ≤ 4 * (29 * z ^ 2) ^ 4 * (Cm * (2 ^ k * (x ^ k)⁻¹) * z ^ (98 * k)) := by
      have hxu0 : 0 < xu := lt_of_lt_of_le (by positivity) hxu
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 4) (by norm_num))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC) (by positivity))
        (by positivity) (by positivity)
    _ = (4 * 29 ^ 4 * 2 ^ k * Cm) * (z ^ 8 * z ^ (98 * k) * (x ^ k)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
section Forms
variable {m : ℕ}
private theorem freeCoordForm_eq_toColourForm {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) :
    freeCoordForm s η = toColourForm (freeImaginaryCoord s η) := by
  funext e b; unfold freeCoordForm toColourForm freeImaginaryCoord; split_ifs with h
  · exact (imaginaryComponent_toImaginary e _).symm
  · exact (imaginaryComponentLinear e).map_zero.symm
private theorem curlNorm_indicator_le {X : Type} (E : Set X) (F : X → ColourForm m) (η : X) (p : TorusPlaquette m) :
    curlNorm (Set.indicator E F η) p ≤ curlNorm (F η) p := by
  if h : η ∈ E then rw [Set.indicator_of_mem h] else ?neg
  · rw [Set.indicator_of_notMem h, curlNorm_zero]; exact Real.sqrt_nonneg _
end Forms
open FiniteProductMoments
-- Law
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem freeCoordSize_nonneg (s : ChartSetting R n) (η : FreeCoords s.free) (c : TorusBond (n * R.params.side)) :
    0 ≤ freeCoordSize s η c := by
  unfold freeCoordSize; split_ifs
  · exact norm_nonneg _
  · exact le_rfl
private theorem measurable_freeCoordSize (s : ChartSetting R n) (c : TorusBond (n * R.params.side)) :
    Measurable fun η : FreeCoords s.free => freeCoordSize s η c := by
  unfold freeCoordSize; by_cases h : c ∈ s.free
  · simp only [dif_pos h, ClusterExpansionOfAStep.coordNorm_eq_norm]
    exact measurable_norm.comp (measurable_pi_apply _)
  · simp only [dif_neg h]; exact measurable_const
private theorem curlNorm_sub {m : ℕ} (a M Nf : TorusBond m → imaginaryQuaternions) (p : TorusPlaquette m) :
    curlNorm (fun e b => toColourForm a e b - (fun e b => toColourForm M e b + toColourForm Nf e b) e b) p =
      ‖lieFormCurl a p - lieFormCurl M p - lieFormCurl Nf p‖ := by
  rw [toColourForm_add M Nf, toColourForm_sub a (fun b => M b + Nf b), curlNorm_toColourForm]; congr 1
  simp only [lieFormCurl]; module
private theorem curlNorm_add {m : ℕ} (M Nf : TorusBond m → imaginaryQuaternions) (p : TorusPlaquette m) :
    curlNorm (fun e b => toColourForm M e b + toColourForm Nf e b) p = ‖lieFormCurl M p + lieFormCurl Nf p‖ := by
  rw [toColourForm_add M Nf, curlNorm_toColourForm]; congr 1
  simp only [lieFormCurl]; module
private theorem free_constant_aux {c B w : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hc : 1 + 4 * B ≤ c) : w / 16 + 4 * B * 1 ≤ c * (1 + w) := by
  nlinarith [(mul_le_mul_of_nonneg_right hc (by linarith) : (1 + 4 * B) * (1 + w) ≤ c * (1 + w)),
    (mul_nonneg hB hw : 0 ≤ B * w)]
private noncomputable def momentConstant (K : ℝ) (B : ℕ → ℝ) (q : ℕ) : ℝ := 16 * K + 4 + 1 + 4 * B q
private theorem measure_ge_le_of_moment {Y : Type} [MeasurableSpace Y] (μ₀ : Measure Y) (f : Y → ℝ) (hf : Measurable f)
    (k : ℕ) (ε Q : ℝ) (hε : 0 < ε) (hm : ∫⁻ y, ENNReal.ofReal (f y ^ (2 * k)) ∂μ₀ ≤ ENNReal.ofReal Q) :
    μ₀ {y | ε ≤ f y} ≤ ENNReal.ofReal (Q / ε ^ (2 * k)) := by
  have hpos : 0 < ε ^ (2 * k) := pow_pos hε _
  have hsub : {y | ε ≤ f y} ⊆ {y | ENNReal.ofReal (ε ^ (2 * k)) ≤ ENNReal.ofReal (f y ^ (2 * k))} := fun y hy =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hy _)
  refine (measure_mono hsub).trans ?_
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (f y ^ (2 * k))) μ₀ := (hf.pow_const _).ennreal_ofReal.aemeasurable
  refine (meas_ge_le_lintegral_div hmeas ((ENNReal.ofReal_pos.2 hpos).ne') ENNReal.ofReal_ne_top).trans ?_
  rw [ENNReal.ofReal_div_of_pos hpos]; exact ENNReal.div_le_div_right hm _
end ColdFineFieldAux
open ColdFineFieldAux FiniteProductMoments in
theorem coldFineField_proof (hFN : framesNearResponseStatement) (hFF : fineFieldOverCutTopStatement)
    (hMo : coldGroundMomentsStatement) (hP : curlOverReferenceStatement) : coldFineFieldStatement := by
  unfold framesNearResponseStatement at hFN
  unfold coldFineFieldStatement ForAllPoints
  refine (ForAllParameters.inter hFN (forAllParameters_of_holdsOnParameters hMo)).mono_on fun Λ hΛ h => ?_
  have hf := hΛ.table; obtain ⟨⟨κ, X₁, _, hκ, hX₁, hFNs⟩, hMom⟩ := h
  unfold coldGroundMomentsAt at hMom; choose Cm hCm0 hCm using hMom
  have hσ0 : 0 < Λ.table.threshold := hf.σ_pos
  have hσ1 : Λ.table.threshold ≤ 1 := hf.σ_one
  obtain ⟨Z₀, hZ₀, hnum⟩ := exists_large_scale (100 * κ ^ 2) κ (by linarith)
  let Bm (q : ℕ) := 2 * (|Cm q| + 1); let Kc := 2 * 10 ^ 5 * (100 * κ ^ 2) ^ 2
  let Ci (N : ℕ) := 4 * 29 ^ 4 * 2 ^ (50 * N + 10) * Cm (50 * N + 10)
  have hBm0 (q) : 0 ≤ Bm q := by unfold Bm; positivity
  have hcf0 (k) : 0 ≤ momentConstant Kc Bm k := by unfold momentConstant Kc; positivity [hBm0 k]
  have hCi0 (N) : 0 ≤ Ci N := by unfold Ci; positivity [hCm0 (50 * N + 10)]
  refine ⟨fun k => momentConstant Kc Bm k + Ci k, 1, max X₁ (max Λ.floor (Z₀ ^ 100)), one_pos,
    (le_max_left _ _).trans (le_max_right _ _), fun S hx d n _ hd hn V Y hg => ?_⟩
  obtain ⟨hx1, hx'⟩ := max_le_iff.mp hx
  have hxpos : 0 < S.scaleCoupling := zero_lt_one.trans_le (hX₁.trans hx1)
  obtain ⟨⟨hOn, _, _, hxuR, _, _, _, _, hsideScale, _, _, _, _, hcold⟩, hNear⟩ := hFNs S hx1 d n hd hn V Y hg
  have hxR0 : 0 < (S.tower.stage (S.lastSeparated + d)).coupling := lt_of_lt_of_le (by positivity) hxuR
  let z := S.scaleCoupling ^ ((1 : ℝ) / 100)
  have hpow (k : ℕ) : z ^ k = S.scaleCoupling ^ ((1 : ℝ) / 100 * k) := (Real.rpow_mul_natCast hxpos.le _ k).symm
  have hzx : S.scaleCoupling = z ^ 100 := by rw [hpow]; norm_num
  have hzZ₀ : Z₀ ≤ z := TorusLumps.le_rpow_hundredth_of_pow_le (by linarith) (max_le_iff.mp hx').2
  have hz200 : 200 ≤ z := hZ₀.trans hzZ₀; have hz1 : 1 ≤ z := by linarith
  have h4 : S.scaleCoupling ^ (-(1 / 4) : ℝ) = (z ^ 25)⁻¹ := by rw [hpow, Real.rpow_neg hxpos.le]; norm_num
  have h2 : S.scaleCoupling ^ (-2 : ℝ) = (z ^ 200)⁻¹ := by rw [hpow, Real.rpow_neg hxpos.le]; norm_num
  have hp12 : S.scaleCoupling ^ ((1 : ℝ) / 2) = z ^ 50 := by rw [hpow]; norm_num
  have h12 : S.scaleCoupling ^ (-(1 / 2) : ℝ) = (z ^ 50)⁻¹ := by rw [Real.rpow_neg hxpos.le, hp12]
  have hn₀ : Λ.table.n₀ ≤ n := (S.n₀_le_levelSide _).trans_eq hn.symm
  have hv0 : 0 ≤ (S.localCurvature (S.lastSeparated + d + 1) n V) := Real.iSup_nonneg fun p => norm_nonneg _
  have hvs : (S.localCurvature (S.lastSeparated + d + 1) n V) ≤ (z ^ 25)⁻¹ := h4 ▸ hg.curvature_le
  have hmR : (S.rangeSq : ℝ) ≤ 4 * z ^ 2 := by
    have hr : (S.range : ℝ) ≤ 2 * z := TorusLumps.clusterRange_le_two_mul_rpow_hundredth (hX₁.trans hx1)
    change ((S.range ^ 2 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ (by positivity) hr 2).trans_eq (by ring)
  obtain ⟨n1, n2, n3, n4⟩ := hnum z (S.rangeSq : ℝ) (S.localCurvature (S.lastSeparated + d + 1) n V) hzZ₀ (by positivity) hmR hv0 hvs
  have hρ1 : (S.tower.stage (S.lastSeparated + d)).toStepSetup.ballRadius ≤ 1 / 64 :=
    div_le_div_of_nonneg_right hσ1 (by norm_num : (0 : ℝ) ≤ 64)
  have hz3 : (200 : ℝ) ≤ z ^ 200 := hz200.trans (le_self_pow₀ hz1 (by norm_num))
  have hω0 : 0 ≤ S.scaleCoupling ^ (-2 : ℝ) := by positivity
  have hω1 : S.scaleCoupling ^ (-2 : ℝ) ≤ 1 / 64 := by
    rw [h2, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hM := fun q => hCm q (S.tower.stage (S.lastSeparated + d)).toStepSetup hOn hxR0 n hn₀
    (expField 1 (S.cutoffLie (S.lastSeparated + d + 1) n V)) hcold
  have hside : 2 * (2 * S.rangeSq + 6) + 2 < n * Λ.stepParams.side := by
    have h1 : ((2 * (2 * S.rangeSq + 6) + 2 : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
    have h2' : 2 * (2 * S.rangeSq + 6) + 2 < n := by exact_mod_cast h1
    exact h2'.trans_le (Nat.le_mul_of_pos_right n hf.L_odd.pos)
  let v := S.localCurvature (S.lastSeparated + d + 1) n V
  let ω := S.scaleCoupling ^ (-2 : ℝ); let ε := (z ^ 49)⁻¹
  let y := S.scaleCoupling ^ (-(1 / 2) : ℝ); let xh := S.scaleCoupling ^ ((1 : ℝ) / 2)
  have hnear := hFF _ n _ _ _ _ _ _ κ hNear hκ hv0 hω0 hω1 hρ1 (by push_cast; exact n2)
  have hv1 : v ≤ 1 := hg.curvature_le.trans (Real.rpow_le_one_of_one_le_of_nonpos (hX₁.trans hx1) (by norm_num))
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hκ1 : 1 ≤ 100 * κ ^ 2 := (one_le_pow₀ hκ).trans (le_mul_of_one_le_left (sq_nonneg κ) (by norm_num))
  have hscale : 10 ^ 4 * (100 * κ ^ 2) ^ 2 * (((2 * S.rangeSq + 6 : ℕ) : ℝ) + 3) ^ 2 * (v + ω + ε) ≤ 1 := by
    push_cast; unfold ω
    rw [h2]; exact n1
  have hy0 : 0 ≤ S.scaleCoupling ^ (-(1 / 2) : ℝ) := by positivity
  have hy1 : S.scaleCoupling ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hX₁.trans hx1) (by norm_num)
  have hxy : S.scaleCoupling ^ ((1 : ℝ) / 2) * S.scaleCoupling ^ (-(1 / 2) : ℝ) = 1 := by
    rw [h12, hp12]; exact mul_inv_cancel₀ (by positivity)
  have hωy : S.scaleCoupling ^ (-2 : ℝ) ≤ (S.scaleCoupling ^ (-(1 / 2) : ℝ)) ^ 2 := by
    rw [h2, h12, inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz1 (by norm_num))
  have hxu2 : (S.tower.stage (S.lastSeparated + d)).coupling ^ (-(1 / 2) : ℝ) ≤ 2 * S.scaleCoupling ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_neg hxR0.le, ← Real.sqrt_eq_rpow, h12, ← div_eq_mul_inv, ← inv_div]
    refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
    rw [show (z ^ 50 / 2) ^ 2 = S.scaleCoupling / 4 by rw [hzx]; ring]
    linarith
  let R := (S.tower.stage (S.lastSeparated + d)).toStepSetup
  let W := S.smoothedField (S.lastSeparated + d + 1) n V
  let s := coldSettingOver R W; let μ := coldFreeLaw R W
  let o := S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)
  -- Use the high coordinate moments to choose the exceptional set below.
  have hcoord (q : ℕ) (hq : 1 ≤ q) (c : TorusBond (n * R.params.side)) :
      ∫⁻ η, ENNReal.ofReal (freeCoordSize s η c ^ (2 * q)) ∂μ ≤ ENNReal.ofReal (Cm q * (R.coupling ^ q)⁻¹) := by
    by_cases h : c ∈ s.free
    · simpa only [freeCoordSize, dif_pos h] using! (hM q).2 ⟨c, h⟩
    · simp [freeCoordSize, h, zero_pow (show 2 * q ≠ 0 by omega)]
  have hmom (q) (hq : 1 ≤ q) (c : TorusBond (n * R.params.side)) : eLpNorm (fun η => freeCoordSize s η c)
    ((2 * q : ℕ) : ENNReal) μ ≤ ENNReal.ofReal (Bm q * S.scaleCoupling ^ (-(1 / 2) : ℝ)) := by
    rw [eLpNorm_eq_eLpNorm' (by exact_mod_cast (show 2 * q ≠ 0 by omega)) (ENNReal.natCast_ne_top _)
      (measurable_freeCoordSize s c).aestronglyMeasurable, ENNReal.toReal_natCast]
    refine (MomentMethod.momentBound _ μ (fun η => freeCoordSize s η c) q (Cm q) R.coupling hq hxR0
      (fun η => freeCoordSize_nonneg s η c) (hcoord q hq c)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul_of_nonneg_left hxu2 (show 0 ≤ |Cm q| + 1 by positivity)).trans_eq (by ring)
  have hXc := pushColours_toColourForm Λ.stepParams.side n Λ.stepParams.coupling Λ.table.ρA
    (S.lastSeparated + d) (S.cutoffLie (S.lastSeparated + d + 1) n V)
  have hom := S.distanceWeight_le_one hf.rt_pos.le (S.lastSeparated + d) (n * Λ.stepParams.side)
  -- On this box, requiring all free coordinates below x^(-49/100) costs one power of
  -- the range per free link. The 2(50N + 10)-th moment makes its complement O(x⁻ᴺ).
  let B := (TorusLumps.thickening (2 * S.rangeSq + 6) {o}) ×ˢ (Finset.univ : Finset (Fin 4))
  let E : Set (FreeCoords s.free) := (⋃ c ∈ B, {η | (z ^ 49)⁻¹ ≤ freeCoordSize s η c})ᶜ
  have hEm : MeasurableSet E := (MeasurableSet.biUnion B.countable_toSet fun c _ =>
    measurableSet_le measurable_const (measurable_freeCoordSize s c)).compl
  have hsmall (η) (h : η ∈ E) (c : TorusBond (n * Λ.stepParams.side)) (hc : TorusFields.supDist c.1 o ≤ 2 * S.rangeSq + 6) :
      freeCoordSize s η c < (z ^ 49)⁻¹ := by
    have hb : c ∈ B := Finset.mem_product.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, o, Finset.mem_singleton_self o, hc⟩, Finset.mem_univ _⟩
    exact lt_of_not_ge fun he => h (Set.mem_iUnion₂.mpr ⟨c, hb, he⟩)
  have hr : z ≤ (S.range : ℝ) := Nat.le_ceil _
  have hεr : (z ^ 49)⁻¹ ≤ (S.range : ℝ) * S.scaleCoupling ^ (-(1 / 2) : ℝ) := by
    rw [h12]; refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [show z ^ 50 = z ^ 49 * z from pow_succ z 49, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
  -- Apply the reference estimate once on E. Both its box and its curl bounds
  -- use the same small-coordinate hypothesis.
  have href (η : FreeCoords s.free) (hη : ∀ b, coordNorm (η b) < R.ballRadius) (h : η ∈ E) :=
    hP Λ.stepParams _ o _ _ _ _ _ _ _ _ _ (hnear η fun b => (hη b).le)
      hκ1 hv0 hω0 hε hside hscale (fun c hc => (hsmall η h c hc).le)
  let Xc := pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
    (toColourForm (S.cutoffLie (S.lastSeparated + d + 1) n V))
  haveI : IsProbabilityMeasure μ := (hM 1).1.isProb
  have hK : 0 ≤ Kc := by unfold Kc; positivity
  have hxh : 0 ≤ xh := by unfold xh; positivity
  have hXm : Measurable (fun η : FreeCoords s.free => fun e c => Xc e c + freeCoordForm s η e c) :=
    (measurable_const (a := Xc)).add (measurable_freeCoordForm s)
  have hAm : Measurable (fun η : FreeCoords s.free => toColourForm (axialCoords R.params (s.field η) o)) :=
    (measurable_toColourForm_axialCoords StepCosts.measurableQuaternion_minimalLog R.params o).comp
      (ClusterExpansionOfAStep.ChartSetting.measurable_field s)
  have hc (η : FreeCoords s.free) (hη : ∀ b, coordNorm (η b) < R.ballRadius)
    (x : TorusSite (n * R.params.side)) (μ ν : Fin 4) (hμν : μ < ν) : curlNorm
    (fun a c => Xc a c + freeCoordForm s η a c) (x, μ, ν) ≤ v / 16 + plaquetteSum (freeCoordSize s η) x μ ν := by
    have h1 := hnear η fun b => (hη b).le
    unfold Xc; rw [hXc, freeCoordForm_eq_toColourForm, curlNorm_add]
    refine (norm_add_le _ _).trans (add_le_add (h1.curl_le x μ ν hμν) ?_)
    refine (CutoffCurlSteps.norm_lieFormCurl_le_logSize (freeImaginaryCoord s η) x μ ν).trans ?_
    rw [CutoffCurlSteps.plaquetteSum_eq_four]
    exact add_le_add (add_le_add (add_le_add (h1.free_le _) (h1.free_le _)) (h1.free_le _)) (h1.free_le _)
  refine ⟨E, hEm, ?_, (hM 1).1, fun η hη p => ?_, fun N => ?_, fun p q hq hd => ?_, fun q hq => ?_⟩
  · intro η hη h
    have hXb : (S.localCurvature (S.lastSeparated + d + 1) n V) / 2 + 8 * (z ^ 49)⁻¹ + 5 * S.scaleCoupling ^ (-2 : ℝ) ≤
        S.scaleCoupling ^ (-(1 / 4) : ℝ) := by
      rw [h2, h4]; exact n4
    refine Real.iSup_le (fun p => ?_) (by positivity); obtain ⟨⟨x, μ, ν⟩, hμν, hcor⟩ := p
    have hx : TorusFields.supDist x o ≤ 2 * S.rangeSq := by
      exact_mod_cast (Finset.mem_filter.1 (hcor x (by simp [TorusFields.plaquetteVertices]))).2
    exact ((href η hη h).1 x μ ν hμν (by omega)).trans hXb
  · obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p; refine (hc η hη x μ ν hμν).trans ?_
    rw [CutoffCurlSteps.plaquetteSum_eq_four]
    have hb (c) : freeCoordSize s η c ≤ 1 / 64 := by
      unfold freeCoordSize; split_ifs with h
      · exact (hη _).le.trans hρ1
      · norm_num
    exact (add_le_add (div_le_div_of_nonneg_right hv1 (by norm_num))
      (add_le_add (add_le_add (add_le_add (hb _) (hb _)) (hb _)) (hb _))).trans (by norm_num)
  · let k := 50 * N + 10
    have hk1 : 1 ≤ k := by unfold k; omega
    have htail (c : TorusBond (n * Λ.stepParams.side)) : μ {η | (z ^ 49)⁻¹ ≤ freeCoordSize s η c} ≤
          ENNReal.ofReal (Cm k * (R.coupling ^ k)⁻¹ / ((z ^ 49)⁻¹) ^ (2 * k)) :=
      measure_ge_le_of_moment μ _ (measurable_freeCoordSize s c) k _ _ (by positivity) (hcoord k hk1 c)
    unfold E; erw [compl_compl]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun c _ => htail c).trans ?_)
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (B.card : ℝ) ≤ 4 * (4 * (S.rangeSq : ℝ) + 13) ^ 4 := by
      unfold B; rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have h := (Nat.cast_le (α := ℝ)).mpr (TorusBalls.card_thickening_singleton_le (2 * S.rangeSq + 6) o)
      push_cast at h ⊢; linarith
    have hT0 : 0 ≤ Cm k * (R.coupling ^ k)⁻¹ / ((z ^ 49)⁻¹) ^ (2 * k) := by positivity [hCm0 k]
    refine (mul_le_mul_of_nonneg_right hcard hT0).trans ?_
    refine (tail_count_le k N rfl hz1 hzx (by positivity) hmR (hCm0 k) R.coupling hxuR).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hcf0 N)) (by positivity)
  · change TorusFields.supDist p.1.1 o + 1 ≤ S.rangeSq at hd
    have hd' : TorusFields.supDist p.1.1 o + 3 ≤ 2 * S.rangeSq + 6 := by omega
    obtain ⟨⟨x, μ, ν⟩, hμν⟩ := p
    refine le_trans (eLpNorm_le_of_ae_bound
      (C := Kc * (((TorusFields.supDist x o : ℝ) + 2) * (v + ω + ε)) ^ 2 + 4 * ω)
      (((CurvatureMoments.curlNorm_measurable (x, μ, ν)).comp (hAm.sub hXm)).indicator hEm).aestronglyMeasurable ?_) ?_
    · filter_upwards [(hM 1).1.balls] with η hη
      by_cases h : η ∈ E
      · have pc := (href η hη h).2 x μ ν hμν hd'
        rw [Set.indicator_of_mem h, Real.norm_of_nonneg (CurvatureMoments.curlNorm_nonneg _ _)]
        change curlNorm (fun e b => toColourForm (axialCoords Λ.stepParams (s.field η) o) e b -
          (Xc e b + freeCoordForm s η e b)) _ ≤ _
        unfold Xc; rw [hXc]
        erw [freeCoordForm_eq_toColourForm s η, curlNorm_sub]; exact pc
      · rw [Set.indicator_of_notMem h, norm_zero]; unfold ω v; positivity
    · rw [measure_univ, ENNReal.one_rpow, one_mul]
      refine ENNReal.ofReal_le_ofReal ((bound_curl_aux hK (by positivity) hv0 hy0 hy1 hω0 hωy hε
        (hz1.trans hr) hεr (hBm0 q)).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hCi0 q)) (sq_nonneg _)) (by positivity)
  · have hBq := hBm0 q
    have he (c) : HasLpBound μ (2 * q) (fun η => freeCoordSize s η c) (Bm q * y) := ⟨mul_nonneg hBq hy0,
      memLp_iff_eLpNorm_of_isFiniteMeasure.mpr ((hmom q hq c).trans_lt ENNReal.ofReal_lt_top), hmom q hq c⟩
    refine le_trans (b := ENNReal.ofReal (xh * (v / 16 + 4 * (Bm q * y)))) ?_ (ENNReal.ofReal_le_ofReal ?_)
    · rw [ENNReal.ofReal_mul hxh]; refine mul_le_mul' le_rfl (iSup_le fun p => ?_)
      refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (hom p.1))).trans ?_
      obtain ⟨⟨x, i, ν⟩, hμν⟩ := p
      have hs := (sumAlong_bound (by omega) he (plaquetteBonds x i ν)).mono_exponent (show q ≤ 2 * q by omega)
      have hb := ((HasLpBound.const (μ := μ) (k := q) (by omega) (v / 16)).add hq hs).2.2
      rw [abs_of_nonneg (show 0 ≤ v / 16 by positivity),
        show (plaquetteBonds x i ν).length = 4 from rfl, Nat.cast_ofNat] at hb
      refine le_trans ?_ hb
      refine eLpNorm_mono_ae_real
        ((CurvatureMoments.curlNorm_measurable (x, i, ν)).comp (hXm.indicator hEm)).aestronglyMeasurable ?_
      filter_upwards [(hM 1).1.balls] with η hη
      rw [Real.norm_of_nonneg (CurvatureMoments.curlNorm_nonneg _ _)]
      exact (curlNorm_indicator_le E _ η _).trans (hc η hη x i ν hμν)
    · have e : xh * (v / 16 + 4 * (Bm q * y)) = xh * v / 16 + 4 * Bm q * (xh * y) := by ring
      rw [e, hxy]; apply free_constant_aux (mul_nonneg hxh hv0) hBq
      unfold momentConstant; linarith only [hK, hCi0 q]
end YangMills.Construction.MomentLaw
namespace YangMills.Construction.MomentLaw
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.RenormalizationStepParameters YangMills.Construction.StepSettings YangMills.Construction.TorusFields
abbrev ColdCoordinateDataAt (T : ParameterAssignment) (y : ℝ) := ∀ R : StepSetup, R.OnParameters T y →
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V →
      ColdCoordinateLaw.ColdCoordinateData R n T.lam V
def coldCoordinateDataStatement : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ColdCoordinateDataAt T y
end YangMills.Construction.MomentLaw
noncomputable section
open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts RenormalizationStepParameters
namespace ColdCoordinateLaw
abbrev stepTopFrame := @ColdImage.EvaluationMaps.stepTorusFrame
abbrev freeBondEquiv := @ColdImage.EvaluationMaps.freeBondsEquivChord
abbrev freeToStep := @ColdImage.EvaluationMaps.toStepVariable
open ResponseInTheExpansion WeightedResponses Interpolation
variable {R : StepSetup} {n : ℕ} [NeZero n] {lam : ℝ} {V : TorusField n}
theorem coldStepMean_eq_ballExpectation (H : StepVariable (finiteCells (stepTopFrame R n)) → ℝ) : coldStepMean R V H =
      ballExpectation (cutoffFactor R.ballRadius R.barrierFn) (ColdImage.EvaluationMaps.exponentAt R n 1 V) H := by
  simp only [coldStepMean, ColdStepAtMirrorFrames.cutoffMean, Interpolation.familyLawExponent_one]; rfl
theorem weightedMean_freeToStep (c : ColdCoordinateData R n lam V)
    (H₀ : StepVariable (finiteCells (stepTopFrame R n)) → ℝ) : weightedMean
    (chartDensity (coldChartSetting R V)) (fun η => H₀ (freeToStep c.odd_side V η)) = coldStepMean R V H₀ := by
  rw [coldStepMean_eq_ballExpectation]; exact ColdImage.EvaluationMaps.weightedMean_chart c H₀
end ColdCoordinateLaw
end YangMills.Construction
end
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open BlockAverages ColdStepAtMirrorFrames StepSettings TorusFields TorusLumps RenormalizationStepParameters WeightedResponses
  Interpolation TopLevelSites
variable {S : StepSetup} {n : ℕ} [NeZero n]
private theorem normalizedLaw_facts (V : TorusField n)
    (hp : 0 < ∫ η, chartDensity (coldSettingOver S V) η) : ColdLawFacts S V := by
  let s := coldSettingOver S V
  have hI : Integrable (chartDensity s) := .of_integral_ne_zero hp.ne'
  have hmass : ∫⁻ η, ENNReal.ofReal (chartDensity s η) = ENNReal.ofReal (∫ η, chartDensity s η) :=
    (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (ResponseInTheExpansion.FarSpin.chartDensity_nonneg s))).symm
  have hm0 : ∫⁻ η, ENNReal.ofReal (chartDensity s η) ≠ 0 := hmass.symm ▸ (ENNReal.ofReal_pos.2 hp).ne'
  have hmT : ∫⁻ η, ENNReal.ofReal (chartDensity s η) ≠ ⊤ := hmass.symm ▸ ENNReal.ofReal_ne_top
  have hfm := hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  refine ⟨⟨?_⟩, fun G => ?_, ?_⟩
  · rw [coldFreeLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hm0 hmT
  · rw [coldExpectation, coldFreeLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hfm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    unfold weightedMean; rw [ENNReal.toReal_inv, hmass, ENNReal.toReal_ofReal hp.le, div_eq_inv_mul, smul_eq_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun η => ?_)
    simp only [ENNReal.toReal_ofReal (ResponseInTheExpansion.FarSpin.chartDensity_nonneg s η), smul_eq_mul]; ring
  · refine Measure.ae_smul_measure ((ae_withDensity_iff' hfm).mpr (ae_of_all _ fun η h => ?_)) _
    have hd : chartDensity s η ≠ 0 := fun hz => h (by rw [hz, ENNReal.ofReal_zero])
    exact ClusterExpansionOfAStep.GainMean.coordNorm_lt_of_cutoffProduct_ne_zero s (left_ne_zero_of_mul hd)
theorem coldGroundMoments_proof
    (hMe : coldCoordinateDataStatement) (hLaw : ResponseInTheExpansion.coldHalfLawIsLawStatement)
    (hRow : ColdExpansionRegular) : coldGroundMomentsStatement := by
  refine @fun a _ => ⟨0, fun _ => 1, 0, fun _ => one_pos, fun L _ _ T _ _ hD hS hH _ _ => ?_⟩
  obtain ⟨cn, idx, hties, hMA⟩ := hH
  obtain ⟨y₁, g₁⟩ := hMe T hD hS; obtain ⟨y₂, g₂⟩ := hLaw T hD hS
  refine ⟨max T.floorMin (max y₁ y₂), fun y hy _ _ q => ?_⟩
  obtain ⟨hy₀, hy₁, hy₂⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  obtain ⟨Ca, hCa⟩ := (hMA y ((le_max_left _ _).trans hy₀)).normMoments q
  refine ⟨|Ca|, abs_nonneg _, fun S hS hx0 n _ hn V hV => ?_⟩; have hadm := hD.fits y hy₀
  have hV' : IsCold (9 / 8 * T.threshold) V := TopFamilyEvaluations.isCold_mono (by linarith [hD.σ_pos]) hV
  have coord := g₁ y hy₁ S hS n hn V hV'; let e := ColdCoordinateLaw.freeBondEquiv (R := S) coord.odd_side V
  have hmean := ColdCoordinateLaw.weightedMean_freeToStep coord
  obtain ⟨hlaw, -⟩ := g₂ y hy₂ S hS n hn V hV'
  have hgpos : 0 < ∫ η, chartDensity (coldChartSetting S V) η := by
    have h1 := hmean fun _ => 1
    have h2 : ResponseInTheExpansion.coldStepMean S V (fun _ => 1) = 1 := Dilation.ballExpectation_const hlaw 1
    rw [h2] at h1
    have h3 : (∫ η, chartDensity (coldChartSetting S V) η) ≠ 0 := fun h0 => by
      unfold weightedMean at h1; rw [h0] at h1; simp at h1
    exact lt_of_le_of_ne (integral_nonneg fun η => ResponseInTheExpansion.FarSpin.chartDensity_nonneg _ η) h3.symm
  have hmom : ∀ b, weightedMean (chartDensity (coldChartSetting S V)) (fun η => ‖η b‖ ^ (2 * q)) ≤ |Ca| * (S.coupling ^ q)⁻¹ := fun b => by
    have h1 := hmean fun k => ‖k (e b)‖ ^ (2 * q)
    simp only [ColdCoordinateLaw.freeToStep, ColdCoordinateLaw.freeBondEquiv, e, ColdImage.EvaluationMaps.toStepVariable, Equiv.symm_apply_apply] at h1
    rw [h1, ColdCoordinateLaw.coldStepMean_eq_ballExpectation]
    obtain ⟨t, x, x', D, f, Λ, Dq, Φ, φ, rfl⟩ := hS.exists_fixed_setup
    have hx : y ≤ x := hS.le_coupling
    have hbelow := hRow (T.stepParameters y) t x D f hadm rfl hS.isStep.1.1
    have hcoldV : IsSmallCurvature (9 / 8 * T.threshold)
        (readAtLevel (torusFrame (T.stepParameters y).side t n) (torusFrame (T.stepParameters y).side t n).top V) := by
      rintro ⟨z, μ, ν⟩ hq
      rw [plaquetteDefect_readAtLevel_eq (period_top_of_extent (F := torusFrame (T.stepParameters y).side t n) (n := n) fun _ => rfl)]
      exact hV' (toTorusSite n z) μ ν hq
    have h2 := hCa t x (localFamilyOfDensity f) (torusFrame (T.stepParameters y).side t n)
      (readAtLevel (torusFrame (T.stepParameters y).side t n) (torusFrame (T.stepParameters y).side t n).top V) (e b) hx hbelow
      ⟨rfl, rfl, n, fun _ => rfl, hn⟩ hcoldV
    change cutoffMean (T.threshold / 64) T.cutoff
      (stepExponent false T.coupling cn.ρA x (frameRadius x) (localFamilyOfDensity f) 1
        (readAtLevel (torusFrame (T.stepParameters y).side t n) (torusFrame (T.stepParameters y).side t n).top V))
      (fun k => ‖k (e b)‖ ^ (2 * q)) ≤ Ca * (x ^ q)⁻¹ at h2
    rw [hties.2.2.1] at h2; exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have law := normalizedLaw_facts V hgpos; refine ⟨law, fun b => ?_⟩
  letI := law.isProb
  have hi : Integrable (fun η => ‖η b‖ ^ (2 * q)) (coldFreeLaw S V) := by
    refine Integrable.mono' (integrable_const (S.ballRadius ^ (2 * q)))
      (((continuous_apply b).norm.pow _).aestronglyMeasurable) (law.balls.mono fun η he => ?_)
    have h := he b; rw [ClusterExpansionOfAStep.coordNorm_eq_norm] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) h.le _
  simp only [ClusterExpansionOfAStep.coordNorm_eq_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun η => by positivity), ← law.expectation]
  exact ENNReal.ofReal_le_ofReal (hmom b)
end YangMills.Construction.MomentLaw
