import YangMills.Moments.Correlations.ColdLawOfAGoodStateProof
import YangMills.Moments.Correlations.MeanAtTheCutOfAGoodStateProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open CurvatureMoments (curlNorm_nonneg)
open YangMills.Construction.MomentMethod YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.WeightedResponses YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.ConvexObservables
section Chart
variable {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n]
private noncomputable def chartLinearMap : BondField (ChartBondIndex L u n) →L[ℝ] ColourForm (n * L) :=
  LinearMap.toContinuousLinearMap
    { toFun := chartColourForm
      map_add' := fun k k' => funext fun e =>
        (extendChartLinear (L := L) u n).map_add (fun b => k b e) (fun b => k' b e)
      map_smul' := fun a k => funext fun e =>
        (extendChartLinear (L := L) u n).map_smul a (fun b => k b e) }
private theorem chartLinearMap_apply (k : BondField (ChartBondIndex L u n)) : chartLinearMap k = chartColourForm k := rfl
private theorem continuous_extendFluctuation : Continuous (extendFluctuation : StepFluctuation L u n →
    ColourForm (n * L)) := (GaussianDescent.extendLin (L := L) u n).continuous_of_finiteDimensional
private theorem extendFluctuation_smul (c : ℝ) (ζ : StepFluctuation L u n) :
    extendFluctuation (c • ζ) = c • extendFluctuation ζ := (GaussianDescent.extendLin (L := L) u n).map_smul c ζ
end Chart
section Gaussian
variable (a : ℝ) (L : ℕ) [NeZero L] (u n : ℕ)
private theorem fluctuationCov_scale (x : ℝ) : fluctuationCov a L x u n = x⁻¹ • fluctuationCov a L 1 u n := by
  ext i j; simp only [fluctuationCov, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp
open Classical in
private theorem fluctuationGaussian_map_smul (x : ℝ) (hx : 0 < x) (hS : (fluctuationCov a L 1 u n).PosSemidef) :
    (fluctuationCov a L x u n).PosSemidef ∧ MeasurePreserving (fun ζ => x ^ (-(1 / 2) : ℝ) • ζ)
      (fluctuationGaussian a L 1 u n) (fluctuationGaussian a L x u n) := by
  have hS' : (fluctuationCov a L x u n).PosSemidef := (fluctuationCov_scale a L u n x).symm ▸ hS.smul (inv_pos.2 hx).le
  refine ⟨hS', measurable_const_smul _, ?_⟩
  have hc : (x ^ (-(2⁻¹ : ℝ))) * (x ^ (-(2⁻¹ : ℝ))) = x⁻¹ := by
    rw [← Real.rpow_add hx, ← Real.rpow_neg_one x]; norm_num
  unfold fluctuationGaussian; apply Measure.ext_of_charFun; funext t
  rw [charFun_map_smul, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS',
    fluctuationCov_scale a L u n x]
  congr 1; simp [Matrix.smul_mulVec, dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct]
  suffices hc3 : ((x ^ (-(2⁻¹ : ℝ)) : ℝ) : ℂ) * ((x ^ (-(2⁻¹ : ℝ)) : ℝ) : ℂ) = (x : ℂ)⁻¹ by rw [← mul_assoc, hc3]
  · exact_mod_cast hc
end Gaussian
open Filter Topology in
private theorem form_direction_bound {Ω : Type} [MeasurableSpace Ω] {m : ℕ} [NeZero m] (P : Measure Ω)
    (ω : TorusPlaquette m → ℝ) (q : ENNReal) (hq : 1 ≤ q)
    {F : ColourForm m → ℝ} (hF : Differentiable ℝ F) {A R : Ω → ColourForm m} (hA : Measurable A) (hR : Measurable R)
    {a r T h : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hT : 0 ≤ T) (hh : 0 ≤ h) (k : ℕ)
    (h1 : weightedCurvatureNorm P ω q A ≤ ENNReal.ofReal a) (h2 : weightedCurvatureNorm P ω q R ≤ ENNReal.ofReal r)
    (hs : ∀ X : Ω → ColourForm m, Measurable X → ∫⁻ z, ENNReal.ofReal |F (X z) - F (A z)| ∂P ≤
        ENNReal.ofReal T * weightedCurvatureNorm P ω q (fun z => X z - A z) *
          (1 + ENNReal.ofReal h * (weightedCurvatureNorm P ω q X + weightedCurvatureNorm P ω q A)) ^ k) :
    ∫⁻ z, ‖fderiv ℝ F (A z) (R z)‖ₑ ∂P ≤ ENNReal.ofReal (T * r * (1 + h * (a + a)) ^ k) := by
  let X (t : ℝ) (z : Ω) := A z + t • R z
  have hm (t) : Measurable (X t) := hA.add (hR.const_smul t)
  let g (t : ℝ) (z : Ω) := ‖t⁻¹ * (F (X t z) - F (A z))‖ₑ
  have hg (t) : Measurable (g t) :=
    (((hF.continuous.measurable.comp (hm t)).sub (hF.continuous.measurable.comp hA)).const_mul _).enorm
  have hl (z) : Tendsto (fun t => g t z) (𝓝[≠] 0) (𝓝 ‖fderiv ℝ F (A z) (R z)‖ₑ) := by
    exact ((hF (A z)).hasFDerivAt.hasLineDerivAt (R z)).tendsto_slope_zero.enorm
  refine (lintegral_mono (fun z => (hl z).liminf_eq.symm.le)).trans ((lintegral_liminf_le hg).trans ?_)
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (T * r * (1 + h * (a + |t| * r + a)) ^ k))
      (𝓝[≠] 0) (𝓝 (ENNReal.ofReal (T * r * (1 + h * (a + a)) ^ k))) := by
    apply ENNReal.tendsto_ofReal
    simpa only [abs_zero, zero_mul, add_zero] using (show Continuous (fun t : ℝ => T * r * (1 + h * (a + |t| * r + a)) ^ k) by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ) |>.tendsto
  refine ht.liminf_eq ▸ liminf_le_liminf ?_; filter_upwards [self_mem_nhdsWithin] with t ht0
  have htp := abs_pos.mpr (show t ≠ 0 from ht0)
  have hw := (CurvatureMoments.curvNorm_const_mul_le P ω q t R).trans (mul_le_mul' le_rfl h2)
  have hx := (CurvatureMoments.curvNorm_add_le P ω hq hA (hR.const_smul t)).trans (add_le_add h1 hw)
  have hb := hs (X t) (hm t)
  rw [show (fun z => X t z - A z) = fun z => t • R z by funext z; simp [X]] at hb
  simp only [g, Real.enorm_eq_ofReal_abs, abs_mul, abs_inv, ENNReal.ofReal_mul (by positivity : 0 ≤ |t|⁻¹)]
  rw [lintegral_const_mul (f := fun z => ENNReal.ofReal |F (X t z) - F (A z)|) _ (((hF.continuous.measurable.comp (hm t)).sub
    (hF.continuous.measurable.comp hA)).abs.ennreal_ofReal)]
  refine (mul_le_mul' le_rfl (hb.trans (mul_le_mul' (mul_le_mul' le_rfl hw)
    (pow_le_pow_left' (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hx h1))) k)))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ T * r), ENNReal.ofReal_mul hT,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul hh, ENNReal.ofReal_add (by positivity) ha, ENNReal.ofReal_add ha (by positivity),
    ENNReal.ofReal_mul htp.le, ← mul_assoc, mul_left_comm (ENNReal.ofReal |t|⁻¹), ← mul_assoc (ENNReal.ofReal |t|⁻¹),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ |t|⁻¹), inv_mul_cancel₀ htp.ne', ENNReal.ofReal_one, one_mul]
private theorem weight_mul_exp_le {m : ℕ} [NeZero m] {a b : TorusSite m} (o : TorusSite m)
    (hab : TorusFields.supDist a b ≤ 1) {c rd rr h v cr : ℝ} (hc : 0 < c) (hrd : 0 ≤ rd)
    (hr : 1 ≤ rr) (hz : 0 ≤ h * v) (hcr : rd ≤ cr * rr) : (1 + (1 + (TorusFields.supDist a o : ℝ) + rr) * h * v) *
      Real.exp (-(c * max 0 ((TorusFields.supDist b o : ℝ) - rd))) ≤ (4 + cr + 2 / c) * rr * (1 + h * v) := by
  rw [mul_assoc _ h v]; set t := max 0 ((TorusFields.supDist b o : ℝ) - rd) with ht
  have hdt : (TorusFields.supDist a o : ℝ) ≤ 1 + (rd + t) := by
    have hd : (TorusFields.supDist a o : ℝ) ≤ 1 + (TorusFields.supDist b o : ℝ) := by
      exact_mod_cast (TorusFields.supDist_triangle a b o).trans (Nat.add_le_add_right hab _)
    linarith [le_max_right 0 ((TorusFields.supDist b o : ℝ) - rd)]
  -- Pay for the excess distance using one exponential, uniformly in the field size.
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_right_comm _ (1 + h * v)]
  refine le_trans (b := (1 + (TorusFields.supDist a o : ℝ) + rr) * (1 + h * v)) ?_
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one hz))
  · rw [mul_add, mul_one]
    exact add_le_add (by linarith [Nat.cast_nonneg (α := ℝ) (TorusFields.supDist a o)]) le_rfl
  have ht0 : 0 ≤ t := le_max_left _ _
  have htE : 1 + t ≤ (1 + 1 / c) * Real.exp (c * t) := by
    simpa only [div_one] using ExponentialPowerBounds.one_add_le_mul_exp_div hc one_pos ht0
  have hB : 1 + rd + rr + (1 + 1 / c) ≤ (4 + cr + 2 / c) * rr := by
    have hi : 1 / c ≤ 2 / c * rr :=
      (div_le_div_of_nonneg_right (by norm_num) hc.le).trans (le_mul_of_one_le_right (by positivity) hr)
    linarith only [hi, hcr, hr]
  linarith only [hdt, htE, mul_le_mul_of_nonneg_right hB (Real.exp_pos (c * t)).le,
    le_mul_of_one_le_right (by linarith : 0 ≤ 1 + rd + rr) (Real.one_le_exp (mul_nonneg hc.le ht0))]
section Core
variable {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n]
private theorem weightedCurvatureNorm_rotation_le (μ : Measure (BondField (ChartBondIndex L u n)))
    [IsProbabilityMeasure μ] (γ : Measure (StepFluctuation L u n)) [IsProbabilityMeasure γ]
    (ω : TorusPlaquette (n * L) → ℝ) (hω0 : ∀ p, 0 ≤ ω p) (hω1 : ∀ p, ω p ≤ 1) (q : ENNReal) (hq : 1 ≤ q)
    (A₀ : ColourForm (n * L)) (s b₁ b₂ : ℝ) (hs : 0 ≤ s) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hcar : ∀ pp : OrientedPlaquette (n * L), ω pp.1 * curlNorm A₀ pp.1 ≤ s)
    (h₁ : weightedCurvatureNorm μ (fun _ => 1) q chartColourForm ≤ ENNReal.ofReal b₁)
    (h₂ : weightedCurvatureNorm γ (fun _ => 1) q extendFluctuation ≤ ENNReal.ofReal b₂) (θ : ℝ) :
    Measurable (fun z : BondField (ChartBondIndex L u n) × StepFluctuation L u n =>
      A₀ + chartColourForm (Real.cos θ • z.1 + Real.sin θ • fieldOfCoordinates z.2)) ∧
    weightedCurvatureNorm (μ.prod γ) ω q
        (fun z => A₀ + chartColourForm (Real.cos θ • z.1 + Real.sin θ • fieldOfCoordinates z.2)) ≤
      ENNReal.ofReal (s + (b₁ + b₂)) := by
  simp only [← chartLinearMap_apply, map_add, map_smul]
  have hchart : Measurable (chartColourForm : BondField (ChartBondIndex L u n) → ColourForm (n * L)) :=
    (chartLinearMap (L := L) (u := u) (n := n)).continuous.measurable
  have hext : Measurable (extendFluctuation : StepFluctuation L u n → ColourForm (n * L)) :=
    continuous_extendFluctuation.measurable
  have hY := ((hchart.const_smul (Real.cos θ)).comp measurable_fst).add
    ((hext.const_smul (Real.sin θ)).comp measurable_snd)
  refine ⟨measurable_const.add hY, ?_⟩
  have hA : weightedCurvatureNorm (μ.prod γ) ω q (fun _ => A₀) ≤ ENNReal.ofReal s := iSup_le fun p => by
    rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hq)) (IsProbabilityMeasure.ne_zero _)]
    simp only [measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal (curlNorm_nonneg _ _),
      ← ENNReal.ofReal_mul (hω0 p.1)]
    exact ENNReal.ofReal_le_ofReal (hcar p)
  rw [ENNReal.ofReal_add hs (add_nonneg hb₁ hb₂), ENNReal.ofReal_add hb₁ hb₂]
  refine (CurvatureMoments.curvNorm_add_le _ ω hq measurable_const hY).trans
    (add_le_add hA ((CurvatureMoments.curvNorm_weight_mono _ (ω' := fun _ => 1) hω1 q _).trans ?_))
  refine (CurvatureMoments.prod_add_smul_le μ γ (fun _ => 1) hq (hchart.const_smul (Real.cos θ)) hext (Real.sin θ)).trans ?_
  have hmul := CurvatureMoments.curvNorm_const_mul_le μ (fun _ => 1) q (Real.cos θ) chartColourForm
  exact add_le_add (hmul.trans ((mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Real.abs_cos_le_one θ))).trans h₁))
    ((mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (Real.abs_sin_le_one θ))).trans h₂)
private theorem gaussianComparison_shifted (hK : rotationComparisonStatement) (ρ : ℝ) (p : ℝ → ℝ)
    (Ψ : BondField (ChartBondIndex L u n) → ℝ) (hρ : 0 < ρ) (hcut : IsCutoff ρ p) (hΨ : ContDiff ℝ 1 Ψ)
    (Gc : Matrix (Fin 3 × ChartBondIndex L u n) (Fin 3 × ChartBondIndex L u n) ℝ) (hGc : Gc.PosSemidef)
    [IsProbabilityMeasure (normalizedBallLaw (cutoffFactor ρ p) Ψ)]
    [IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 3 × ChartBondIndex L u n)) Gc)]
    (G₀ : ColourForm (n * L) → ℝ) (hG : Function.HasTemperateGrowth G₀)
    (A₀ : ColourForm (n * L)) (ω : TorusPlaquette (n * L) → ℝ) (q : ENNReal)
    (hω : ∀ p, 0 ≤ ω p) (hq : 2 ≤ q) (w : ChartBondIndex L u n → ℝ)
    (α W T h b : ℝ) (hα : 0 ≤ α) (hW : 0 ≤ W) (hT : 0 ≤ T) (hh : 0 ≤ h) (hb : 0 ≤ b) (m : ℕ)
    (hwω : ∀ (b : ChartBondIndex L u n) (p : TorusPlaquette (n * L)),
      TorusFields.supDist (toTorusSite (n * L) b.1.1) p.1 ≤ 1 → w b * ω p ≤ W)
    (hdrift : ∀ j : Fin 3 × ChartBondIndex L u n,
      eLpNorm (fun k => driftCoord Gc p Ψ k j) q (normalizedBallLaw (cutoffFactor ρ p) Ψ) ≤ ENNReal.ofReal (α * w j.2))
    (hs : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X A : Ω → ColourForm (n * L)),
      Measurable X → Measurable A → ∫⁻ z, ENNReal.ofReal |G₀ (X z) - G₀ (A z)| ∂μ ≤
        ENNReal.ofReal T * weightedCurvatureNorm μ ω q (fun z => X z - A z) *
          (1 + ENNReal.ofReal h * (weightedCurvatureNorm μ ω q X + weightedCurvatureNorm μ ω q A)) ^ m)
    (hcurv : ∀ θ : ℝ,
      Measurable (fun z : BondField (ChartBondIndex L u n) × StepFluctuation L u n =>
        A₀ + chartColourForm (Real.cos θ • z.1 + Real.sin θ • fieldOfCoordinates z.2)) ∧
      weightedCurvatureNorm
      ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 Gc)) ω q
      (fun z => A₀ + chartColourForm (Real.cos θ • z.1 + Real.sin θ • fieldOfCoordinates z.2)) ≤ ENNReal.ofReal b) :
    |(∫ k, G₀ (A₀ + chartColourForm k) ∂normalizedBallLaw (cutoffFactor ρ p) Ψ) -
        ∫ ζ, G₀ (A₀ + extendFluctuation ζ) ∂multivariateGaussian 0 Gc| ≤ T * (12 * (α * W)) * (1 + h * (b + b)) ^ m := by
  set Lm := chartLinearMap (L := L) (u := u) (n := n) with hLm
  have hF : Function.HasTemperateGrowth (fun k => G₀ (A₀ + chartColourForm k)) :=
    hG.comp ((Function.HasTemperateGrowth.const A₀).add Lm.hasTemperateGrowth)
  have hm j := (measurable_driftCoord Gc p Ψ hΨ j).aestronglyMeasurable
    (μ := normalizedBallLaw (cutoffFactor ρ p) Ψ)
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  refine hK (ChartBondIndex L u n) ρ p Ψ (fun k => G₀ (A₀ + chartColourForm k)) Gc _
    hρ hcut hΨ hGc hF (by positivity)
    (fun j => memLp_iff_eLpNorm_of_isFiniteMeasure.mpr
      (((eLpNorm_le_eLpNorm_of_exponent_le hq).trans (hdrift j)).trans_lt ENNReal.ofReal_lt_top)) ?_
  intro θ _ _; obtain ⟨hAm, hrot⟩ := hcurv θ
  have hR : Measurable (driftField Gc p Ψ) := Measurable.of_eval fun b =>
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp
      (Measurable.of_eval fun e => measurable_driftCoord Gc p Ψ hΨ (e, b))
  have hr := GoodStateColdLaw.weightedCurvatureNorm_extendChart_le (u := u) (L := L) (m := n)
    (ω := ω) (V := α * W) ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 Gc)) hq1
    (fun z e b => driftCoord Gc p Ψ z.1 (e, b))
    (fun e b => ((measurable_driftCoord Gc p Ψ hΨ (e, b)).comp measurable_fst).aestronglyMeasurable)
    (fun e j pl hj => by
      refine (mul_le_mul' le_rfl ((eLpNorm_comp_measurePreserving (hm (e, j)) measurePreserving_fst).le.trans
        (hdrift (e, j)))).trans ?_
      rw [← ENNReal.ofReal_mul (hω pl)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (hwω j pl hj) hα))
  have hfd (k v : BondField (ChartBondIndex L u n)) : fderiv ℝ (fun k => G₀ (A₀ + chartColourForm k)) k v =
      fderiv ℝ G₀ (A₀ + chartColourForm k) (chartColourForm v) := by
    have hd0 := ((hG.1.differentiable (by simp)) (A₀ + Lm k)).hasFDerivAt
    exact congrArg (fun D : BondField (ChartBondIndex L u n) →L[ℝ] ℝ => D v)
      (hd0.comp k (Lm.hasFDerivAt.const_add A₀ : HasFDerivAt (fun k => A₀ + Lm k) Lm k)).fderiv
  simp_rw [hfd]
  exact form_direction_bound _ ω q hq1 (hG.1.differentiable (by simp)) hAm (Lm.continuous.measurable.comp (hR.comp measurable_fst))
    hb (by positivity) hT hh m hrot hr (fun X hX => hs _ _ X _ hX hAm)
end Core
private theorem combined_bound_le {cc cm D₃ ca cq D r x h e v : ℝ} {m kk b : ℕ}
    (hcc : 0 ≤ cc) (hcm : 0 ≤ cm) (hD₃ : 0 ≤ D₃) (hca : 0 ≤ ca) (hcq : 0 ≤ cq)
    (hD : D = 1 + 2 * ca + 6 * cq) (hv : 0 ≤ v) (hh : 0 < h) (he : 0 < e) (hhe : h * e = 1)
    (hx : x⁻¹ = e * e) (hmk : m ≤ 2 * kk) (hr : 1 ≤ r) : cm * r ^ b * h * (12 * (cc * x⁻¹ * (D₃ * r * (1 + h * v)))) *
      (1 + h * ((ca * v + (cq * e + e * cq)) + (ca * v + (cq * e + e * cq)))) ^ m ≤
      12 * cc * cm * D₃ * D ^ (2 * kk) * r ^ (b + 1) * e * (1 + h * v) ^ (m + 1) := by
  have hD1 : 1 ≤ D := by linarith
  have hs : 1 + h * ((ca * v + (cq * e + e * cq)) + (ca * v + (cq * e + e * cq))) ≤ D * (1 + h * v) := by
    rw [hD]
    nlinarith [show 0 ≤ h * v by positivity, show 0 ≤ cq * h * v by positivity, congrArg (fun a => cq * a) hhe]
  rw [hx]; refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs m) (by positivity)).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hD1 hmk) (by positivity)) (by positivity)).trans_eq ?_
  rw [pow_succ, pow_succ]
  linear_combination (12 * cc * cm * D₃ * D ^ (2 * kk) * r ^ b * r * e * (1 + h * v) ^ m * (1 + h * v)) * hhe

theorem fluctuationMeanOfGoodState (hK : rotationComparisonStatement)
    (hC : goodStateColdLawStatement) (hA : framesNearResponseStatement) (hM : formMeansAtWeightStatement)
    (hW : formMeansStatement) (hR : farLevelSupportSitesStatement) : fluctuationMeanOfGoodStateStatement := by
  unfold fluctuationMeanOfGoodStateStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, ForAllPoints.eventually hC, forAllParameters_iff.mp hA,
    ForAllPoints.eventually hM, ForAllPoints.eventually hW,
    ForAllPoints.eventually hR] with Λ cond ⟨Cc, _, Xc, _, _, hc⟩ ⟨_, Xa, _, _, _, ha⟩
    ⟨Cm, _, Xm, _, _, hm⟩ ⟨Cw, _, _, _, _, hw⟩ ⟨Cr, _, _, _, _, hr⟩
  have hrate : 0 < Λ.stepParams.weightRate := div_pos cond.table.rt_pos (by positivity)
  set cr := |Cr 0| with hcr; set cq := |Cc (8 * Λ.k)| with hcq
  let ca : ℝ := 1 / 16; set cc := |Cc 0| with hcc
  set cm := |Cm 0| with hcm; set cw := Λ.stepParams.weightRate / 8 with hcw
  set D := 1 + 2 * ca + 6 * cq with hD; set D₃ := 4 + cr + 2 / cw with hD₃
  set K := 12 * cc * cm * D₃ * D ^ (2 * Λ.k) with hKdef
  refine ⟨fun _ => K, 1, max (max Xc (max Xa Xm)) (max Λ.floor 1), one_pos,
    (le_max_left _ _).trans (le_max_right _ _), ?_⟩
  intro S hx d n _ hd hn V Y hg; simp only [max_le_iff] at hx
  obtain ⟨⟨hxc, hxa, hxm⟩, _, hx1⟩ := hx; obtain ⟨facts, frame⟩ := ha S hxa d n hd hn V Y hg
  have hnL : n * Λ.stepParams.side = S.levelSide (S.lastSeparated + d) := by
    rw [hn]; exact S.data.sideAt_succ_mul_side Λ.stepParams.side _ facts.nextLevel
  refine ⟨hnL, fun B => ?_⟩; have hx0 : 0 < S.scaleCoupling := by linarith
  have hGd := FormPolynomials.formProductMean_regular S d (n * Λ.stepParams.side) B
  obtain ⟨hPSD, hGauss, hV⟩ := hc S hxc d n hd hn
  obtain ⟨ρ, p, Ψ, hρ, hcut, hΨ, hmean, hnorm, hdrift⟩ := hV V Y hg
  obtain ⟨hmeans, -⟩ := hm S hxm; obtain ⟨-, -, hstep, -⟩ := hw S
  obtain ⟨-, hrd, -⟩ := hr S
  have hh0 : 0 < S.scaleCoupling ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have hhe : S.scaleCoupling ^ ((1 : ℝ) / 2) * S.scaleCoupling ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hx0]; norm_num
  have hω0 (p) : 0 ≤ S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side) p := (Real.exp_pos _).le
  have hω1 := S.distanceWeight_le_one cond.table.rt_pos.le (S.lastSeparated + d) (n * Λ.stepParams.side)
  have hk1 : 1 ≤ 8 * Λ.k := Nat.mul_pos (by decide) (NeZero.pos Λ.k)
  have hq : (8 * (Λ.k : ENNReal)) = ((8 * Λ.k : ℕ) : ENNReal) := by push_cast; rfl
  have hq1 : (1 : ENNReal) ≤ 8 * (Λ.k : ENNReal) := hq.symm ▸ (by exact_mod_cast hk1)
  have hμp : IsProbabilityMeasure (normalizedBallLaw (cutoffFactor ρ p) Ψ) := (ConvexObservables.normalizedBallLaw_isProbability _ ρ p Ψ hρ hcut hΨ.continuous).1
  have N1 := hnorm (8 * Λ.k) hk1
  have N2 := hGauss (8 * Λ.k) hk1; rw [← hq] at N1 N2
  clear hc ha hm hw hr hGauss hnorm
  have hv0 := S.localCurvature_nonneg (S.lastSeparated + d + 1) n V
  have hr1 : (1 : ℝ) ≤ (S.range : ℝ) := Nat.one_le_cast.mpr (TorusLumps.clusterRange_pos_of_pos hx0)
  have hcq0 : 0 ≤ cq := abs_nonneg _; have hca0 : 0 ≤ ca := by norm_num [ca]
  have hcc0 : 0 ≤ cc := abs_nonneg _; have hcm0 : 0 ≤ cm := abs_nonneg _
  have hcw0 : 0 < cw := div_pos hrate (by norm_num)
  have hD₃0 : 0 ≤ D₃ := by rw [hD₃]; positivity
  set e := S.scaleCoupling ^ (-(1 / 2) : ℝ) with he
  set h := S.scaleCoupling ^ ((1 : ℝ) / 2) with hh
  set v := S.localCurvature (S.lastSeparated + d + 1) n V with hvdef
  have he0 : 0 < e := Real.rpow_pos_of_pos hx0 _
  set A₀ : ColourForm (n * Λ.stepParams.side) := fun e b => pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
    (S.cutoffColourForm (S.lastSeparated + d + 1) n V) e b with hA₀
  have hcar (pp : OrientedPlaquette (n * Λ.stepParams.side)) :
      S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side) pp.1 * curlNorm A₀ pp.1 ≤ ca * v := by
    refine (mul_le_of_le_one_left (curlNorm_nonneg _ _) (hω1 _)).trans ?_
    change curlNorm (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side
      (S.lastSeparated + d) (toColourForm (S.cutoffLie (S.lastSeparated + d + 1) n V))) pp.1 ≤ _
    rw [pushColours_toColourForm, curlNorm_toColourForm, show ca * v = v / 16 by unfold ca; ring]
    exact frame.curl_le pp.1.1 pp.1.2.1 pp.1.2.2 pp.2
  have hcav : 0 ≤ ca * v := mul_nonneg hca0 hv0
  have hm1 (Φ₀ : ColourForm (n * Λ.stepParams.side) → ℝ) :
      (coldExpectation (S.tower.stage (S.lastSeparated + d)).toStepSetup
        (S.smoothedField (S.lastSeparated + d + 1) n V) fun η =>
      Φ₀ (fun e b => A₀ e b + freeCoordForm (coldSettingOver (S.tower.stage (S.lastSeparated + d)).toStepSetup
        (S.smoothedField (S.lastSeparated + d + 1) n V)) η e b)) =
      ∫ k, Φ₀ (A₀ + chartColourForm k) ∂normalizedBallLaw (cutoffFactor ρ p) Ψ := hmean fun Z => Φ₀ (A₀ + Z)
  rw [hm1 (S.formProductMean d (n * Λ.stepParams.side) B), hstep d n B]
  change |(∫ k, S.formProductMean d (n * Λ.stepParams.side) B (A₀ + chartColourForm k) ∂normalizedBallLaw (cutoffFactor ρ p) Ψ) -
    ∫ η, S.formProductMean d (n * Λ.stepParams.side) B (A₀ + e • extendFluctuation η)
      ∂fluctuationGaussian Λ.stepParams.coupling Λ.stepParams.side 1 (S.lastSeparated + d) n| ≤
    K * (S.range : ℝ) ^ (4 * B.card + 1) * e * (1 + h * v) ^ (2 * B.card)
  have hz0 : 0 ≤ h * v := mul_nonneg hh0.le hv0; have hy1 : 1 ≤ 1 + h * v := by linarith only [hz0]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hγ₁ := GaussianDescent.fluctuationGaussian_prob Λ.stepParams.coupling Λ.stepParams.side
      1 (S.lastSeparated + d) n
    simp only [MomentPoint.formProductMean, MomentPoint.formProduct, Finset.prod_empty,
      integral_const, probReal_univ, one_smul, sub_self, abs_zero]
    rw [hKdef]; positivity
  obtain ⟨m, hm⟩ : ∃ m, 2 * B.card = m + 1 := ⟨2 * B.card - 1, by have := hB.card_pos; omega⟩
  have hmsub : 2 * B.card - 1 = m := by omega
  have hmk : m ≤ 2 * Λ.k := by
    have : B.card ≤ Λ.k := by simpa using Finset.card_le_univ B
    omega
  have hexx : S.scaleCoupling⁻¹ = e * e := by rw [he, ← Real.rpow_add hx0]; norm_num [Real.rpow_neg_one]
  have hrd' : (S.radius : ℝ) ≤ cr * (S.range : ℝ) :=
    le_trans hrd (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith only [hr1]))
  set y := 1 + h * v with hy; set W := D₃ * (S.range : ℝ) * y with hW
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hD₃0 (by linarith only [hr1])) (by linarith only [hy1])
  let w (b : ChartBondIndex Λ.stepParams.side (S.lastSeparated + d) n) :=
    1 + (1 + (TorusFields.supDist (toTorusSite (n * Λ.stepParams.side) b.1.1)
      (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side)) : ℝ) + (S.range : ℝ)) * h * v
  have hw0 (b) : 0 ≤ w b := by unfold w; positivity
  obtain ⟨hPSDx, hmγ⟩ := fluctuationGaussian_map_smul Λ.stepParams.coupling Λ.stepParams.side (S.lastSeparated + d) n
    S.scaleCoupling hx0 hPSD
  have N2' := CurvatureMoments.curvNorm_comp _ _ hmγ (fun _ => 1) (8 * (Λ.k : ENNReal))
    continuous_extendFluctuation.measurable
  simp only [extendFluctuation_smul] at N2'
  have hR := gaussianComparison_shifted hK ρ p Ψ hρ hcut hΨ
    (fluctuationCov Λ.stepParams.coupling Λ.stepParams.side S.scaleCoupling (S.lastSeparated + d) n) hPSDx
    (S.formProductMean d (n * Λ.stepParams.side) B) hGd A₀ (S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side))
    (8 * (Λ.k : ENNReal)) hω0 (hq.symm ▸ (by
      exact_mod_cast (by have := NeZero.pos Λ.k; omega : 2 ≤ 8 * Λ.k)))
    w
    (cc * S.scaleCoupling⁻¹) W (cm * (S.range : ℝ) ^ (4 * B.card) * h) h (ca * v + (cq * e + e * cq))
    (by positivity) hW0 (by positivity) hh0.le (by positivity) m
    (fun b pl hb => weight_mul_exp_le (S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side))
      hb hcw0 (Nat.cast_nonneg _) hr1 hz0 hrd')
    (fun j => (hdrift j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_pos.2 hx0).le) (hw0 _)))) ?_
    (fun θ => weightedCurvatureNorm_rotation_le _ _ _ hω0 hω1 _ hq1 A₀ (ca * v) (cq * e) (e * cq) hcav
      (by positivity) (by positivity) hcar
      (N1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) he0.le))) (by
        refine N2'.symm.le.trans ((CurvatureMoments.curvNorm_const_mul_le _ _ _ e extendFluctuation).trans ?_)
        rw [abs_of_pos he0, ENNReal.ofReal_mul he0.le]
        exact mul_le_mul' le_rfl (N2.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))) θ)
  swap
  · intro Ω _ μ' _ X A hX hA
    have h1 := (hmeans d (n * Λ.stepParams.side) (by omega) hnL B Ω μ' X A hX hA).2.2; rw [hmsub] at h1
    refine h1.trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hh0.le
  have hscale := hmγ.map_eq; unfold fluctuationGaussian at hscale
  have hi : Continuous fun ζ : StepFluctuation Λ.stepParams.side (S.lastSeparated + d) n =>
      S.formProductMean d (n * Λ.stepParams.side) B (A₀ + extendFluctuation ζ) :=
    hGd.1.continuous.comp (continuous_const.add continuous_extendFluctuation)
  rw [← hscale, integral_map hmγ.measurable.aemeasurable hi.aestronglyMeasurable] at hR
  simp only [extendFluctuation_smul] at hR
  conv_rhs => rw [hm]
  exact hR.trans (combined_bound_le hcc0 hcm0 hD₃0 hca0 hcq0 hD hv0 hh0 he0 hhe hexx hmk hr1)
end YangMills.Construction.MomentLaw
