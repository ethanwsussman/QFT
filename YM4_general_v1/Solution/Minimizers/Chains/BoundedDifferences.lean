import Mathlib  import Solution.Foundations.LinearAlgebra.BoundsFromTheUnitSphere  import Solution.Foundations.Analysis.CompositionAtAPoint  import Solution.Foundations.Analysis.ExponentialCompositionBounds  import Solution.Foundations.Analysis.CoordinateNormBalls  set_option autoImplicit false
section  open MeasureTheory Metric  open scoped ContDiff  namespace YangMills.GaugeGroups  namespace LaplaceTransform  variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Type}
theorem integrable_of_continuous [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {V : Type} [NormedAddCommGroup V] (μ : Measure X) [IsFiniteMeasure μ] {f : X → V} (hf : Continuous f) : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
noncomputable def weightedTransform [MeasurableSpace X] (μ : Measure X) (e : X → E) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X → V) (Q : E) : V := ∫ x, Real.exp (inner ℝ Q (e x)) • T x ∂μ
noncomputable def raisedWeight (e : X → E) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X → V) (x : X) : E →L[ℝ] V := (innerSL ℝ (e x)).smulRight (T x)
theorem integral_exp_inner_eq_weightedTransform [MeasurableSpace X] (μ : Measure X) (e : X → E) : (fun Q : E => ∫ x, Real.exp (inner ℝ Q (e x)) ∂μ) = weightedTransform μ e (fun _ => (1 : ℝ)) := by funext Q; simp [weightedTransform]
theorem continuous_raisedWeight [TopologicalSpace X] {e : X → E} (he : Continuous e) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : X → V} (hT : Continuous T) : Continuous (raisedWeight e T) := ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E V).continuous.comp ((innerSL ℝ).continuous.comp he)).clm_apply hT
theorem norm_raisedWeight_le (e : X → E) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X → V) (x : X) : ‖raisedWeight e T x‖ ≤ ‖e x‖ * ‖T x‖ := by simp only [raisedWeight, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, le_refl]
theorem hasFDerivAt_exp_inner_smul (a : E) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : V) (q : E) : HasFDerivAt (fun q : E => Real.exp (inner ℝ q a) • w) (Real.exp (inner ℝ q a) • (innerSL ℝ a).smulRight w) q := by
  convert ((show HasFDerivAt (fun q : E => inner ℝ q a) (innerSL ℝ a) q by
    convert ((innerSL ℝ a).hasFDerivAt (x := q)) using 1
    funext y; rw [innerSL_apply_apply, real_inner_comm]).exp.smul_const w) using 1
  ext v; simp [smul_smul]
variable [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem hasFDerivAt_weightedTransform (μ : Measure X) [IsFiniteMeasure μ] {e : X → E} (he : Continuous e) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : X → V} (hT : Continuous T) (Q : E) : HasFDerivAt (weightedTransform μ e T) (weightedTransform μ e (raisedWeight e T) Q) Q := by
  have hcont : ∀ q : E, Continuous (fun x => Real.exp (inner ℝ q (e x)) • T x) := fun q => (continuous_const.inner he).rexp.smul hT
  have hcont' : ∀ q : E, Continuous (fun x => Real.exp (inner ℝ q (e x)) • raisedWeight e T x) := fun q => (continuous_const.inner he).rexp.smul (continuous_raisedWeight he hT)
  show HasFDerivAt (fun q => ∫ x, Real.exp (inner ℝ q (e x)) • T x ∂μ) (∫ x, Real.exp (inner ℝ Q (e x)) • raisedWeight e T x ∂μ) Q
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun q x => Real.exp (inner ℝ q (e x)) • raisedWeight e T x) (bound := fun x => Real.exp ((‖Q‖ + 1) * ‖e x‖) * (‖e x‖ * ‖T x‖)) (ball_mem_nhds Q one_pos) (Filter.Eventually.of_forall fun q => (hcont q).aestronglyMeasurable) (integrable_of_continuous μ (hcont Q)) ((hcont' Q).aestronglyMeasurable) ?_ ?_ ?_
  · refine Filter.Eventually.of_forall fun x q hq => ?_; have hq' : ‖q‖ ≤ ‖Q‖ + 1 := (by have h1 := mem_ball_iff_norm.1 hq; linarith [(norm_sub_norm_le q Q)]); rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]; apply mul_le_mul _ (norm_raisedWeight_le e T x) (norm_nonneg _) (Real.exp_pos _).le; apply Real.exp_le_exp.2
    calc inner ℝ q (e x) ≤ ‖q‖ * ‖e x‖ := real_inner_le_norm _ _
      _ ≤ (‖Q‖ + 1) * ‖e x‖ := by gcongr
  · { exact integrable_of_continuous μ ((continuous_const.mul he.norm).rexp.mul (he.norm.mul hT.norm)) }; · { exact Filter.Eventually.of_forall fun x q _ => hasFDerivAt_exp_inner_smul (e x) (T x) q }
theorem contDiff_weightedTransform_and_norm_iteratedFDeriv_le (μ : Measure X) [IsFiniteMeasure μ] {e : X → E} (he : Continuous e) (k : ℕ) : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (T : X → V), Continuous T → ContDiff ℝ k (weightedTransform μ e T) ∧ ∀ Q : E, ‖iteratedFDeriv ℝ k (weightedTransform μ e T) Q‖ ≤ ∫ x, ‖e x‖ ^ k * ‖T x‖ * Real.exp (inner ℝ Q (e x)) ∂μ := by
  induction k with
  | zero =>
    intro V _ _ T hT; refine ⟨(by rw [Nat.cast_zero, contDiff_zero]; exact (show Differentiable ℝ (weightedTransform μ e T) from fun Q => (hasFDerivAt_weightedTransform μ he hT Q).differentiableAt).continuous), fun Q => ?_⟩
    · rw [norm_iteratedFDeriv_zero]; unfold weightedTransform; refine norm_integral_le_of_norm_le (integrable_of_continuous μ (((he.norm.pow 0).mul hT.norm).mul (continuous_const.inner he).rexp)) (Filter.Eventually.of_forall fun x => ?_)
      · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]; exact le_of_eq (by ring)
  | succ k ih =>
    intro V _ _ T hT; obtain ⟨hc, hb⟩ := ih (E →L[ℝ] V) (raisedWeight e T) (continuous_raisedWeight he hT); have hd : ∀ Q, HasFDerivAt (weightedTransform μ e T) (weightedTransform μ e (raisedWeight e T) Q) Q := hasFDerivAt_weightedTransform μ he hT; have hfd : fderiv ℝ (weightedTransform μ e T) = weightedTransform μ e (raisedWeight e T) := funext fun Q => (hd Q).fderiv; refine ⟨by rw [Nat.cast_succ]; exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, hc, hd⟩, fun Q => ?_⟩
    · rw [← norm_iteratedFDeriv_fderiv, hfd]; refine (hb Q).trans (integral_mono (integrable_of_continuous μ ?_) (integrable_of_continuous μ ?_) fun x => ?_)
      · { exact ((he.norm.pow k).mul (continuous_raisedWeight he hT).norm).mul (continuous_const.inner he).rexp }; · { exact ((he.norm.pow (k + 1)).mul hT.norm).mul (continuous_const.inner he).rexp }
      · exact le_of_le_of_eq (b := ‖e x‖ ^ k * (‖e x‖ * ‖T x‖) * Real.exp (inner ℝ Q (e x))) (by gcongr; exact norm_raisedWeight_le e T x) (by ring)
end LaplaceTransform  open LaplaceTransform  variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem contDiff_integral_exp_inner [FiniteDimensional ℝ E] (μ : Measure X) [IsFiniteMeasure μ] {e : X → E} (he : Continuous e) : ContDiff ℝ ∞ (fun Q : E => ∫ x, Real.exp (inner ℝ Q (e x)) ∂μ) := by rw [integral_exp_inner_eq_weightedTransform, contDiff_infty]; exact fun k => (contDiff_weightedTransform_and_norm_iteratedFDeriv_le μ he k ℝ (fun _ => (1 : ℝ)) continuous_const).1
theorem norm_iteratedFDeriv_integral_exp_inner_le [FiniteDimensional ℝ E] (μ : Measure X) [IsFiniteMeasure μ] {e : X → E} (he : Continuous e) (k : ℕ) (Q : E) : ‖iteratedFDeriv ℝ k (fun Q : E => ∫ x, Real.exp (inner ℝ Q (e x)) ∂μ) Q‖ ≤ ∫ x, ‖e x‖ ^ k * Real.exp (inner ℝ Q (e x)) ∂μ := by rw [integral_exp_inner_eq_weightedTransform]; simpa using ((contDiff_weightedTransform_and_norm_iteratedFDeriv_le μ he k ℝ (fun _ => (1 : ℝ)) continuous_const).2 Q)
end YangMills.GaugeGroups  end  section  open MeasureTheory  namespace YangMills.GaugeGroups  namespace GaussianMoments
theorem summable_succ_pow_mul_exp_neg_mul_sq (m : ℕ) {a : ℝ} (ha : 0 < a) : Summable fun j : ℕ => ((j : ℝ) + 1) ^ m * Real.exp (-a * (j : ℝ) ^ 2) := by have h0 := Real.summable_pow_mul_exp_neg_nat_mul m ha; have h1 : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ m * Real.exp (-a * ((j + 1 : ℕ) : ℝ)) := (summable_nat_add_iff 1).mpr h0; refine (h1.mul_left (Real.exp a)).of_nonneg_of_le (fun j => by positivity) (fun j => ?_); have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := (by exact_mod_cast Nat.le_self_pow two_ne_zero j); have hexp : Real.exp (-a * (j : ℝ) ^ 2) ≤ Real.exp a * Real.exp (-a * ((j : ℝ) + 1)) := (by rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left hj ha.le]); push_cast; exact le_of_le_of_eq (b := ((j : ℝ) + 1) ^ m * (Real.exp a * Real.exp (-a * ((j : ℝ) + 1)))) (mul_le_mul_of_nonneg_left hexp (by positivity)) (by ring)
theorem sq_pow_mul_exp_le_floor (p : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : (u ^ 2) ^ p * Real.exp (-a * u ^ 2) ≤ ((⌊u⌋₊ : ℝ) + 1) ^ (2 * p) * Real.exp (-a * (⌊u⌋₊ : ℝ) ^ 2) := by obtain ⟨h1, h2⟩ := (Nat.lt_floor_add_one u : u < (⌊u⌋₊ : ℝ) + 1), (Nat.floor_le hu : (⌊u⌋₊ : ℝ) ≤ u); exact mul_le_mul (show (u ^ 2) ^ p ≤ ((⌊u⌋₊ : ℝ) + 1) ^ (2 * p) by rw [← pow_mul]; exact pow_le_pow_left₀ hu h1.le _) (show Real.exp (-a * u ^ 2) ≤ Real.exp (-a * (⌊u⌋₊ : ℝ) ^ 2) from Real.exp_le_exp.mpr (by nlinarith [(show (⌊u⌋₊ : ℝ) ^ 2 ≤ u ^ 2 from pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2)])) (Real.exp_pos _).le (by positivity)
private theorem integral_le_tsum_of_cover {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (A : ℕ → Set X) (c : ℕ → ℝ) {d : ℕ → ℝ} (hA : ∀ j, MeasurableSet (A j)) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hpt : ∀ x, ∃ j, x ∈ A j ∧ f x ≤ c j) (hd : Summable d) (hd0 : ∀ j, 0 ≤ d j) (hμ : ∀ j, ENNReal.ofReal (c j) * μ (A j) ≤ ENNReal.ofReal (d j)) : (∫ x, f x ∂μ) ≤ ∑' j, d j := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hf.aestronglyMeasurable]; apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hd0); rw [ENNReal.ofReal_tsum_of_nonneg hd0 hd]
  calc
    _ ≤ ∫⁻ x, ∑' j, (A j).indicator (fun _ => ENNReal.ofReal (c j)) x ∂μ := by refine lintegral_mono fun x => ?_; obtain ⟨j, hx, hle⟩ := hpt x; exact le_trans (by rw [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal hle) (le_tsum (fun j => (A j).indicator (fun _ => ENNReal.ofReal (c j)) x) j)
    _ ≤ _ := by rw [lintegral_tsum (fun j => (measurable_const.indicator (hA j)).aemeasurable)]; exact tsum_le_tsum fun j => by rw [lintegral_indicator_const (hA j)]; exact hμ j
end GaussianMoments
theorem gaussian_moments_bounded_of_measure_lt_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {r : X → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (n : ℕ) (C : ℝ) (hvol : ∀ ρ : ℝ, 0 < ρ → μ {x | r x < ρ} ≤ ENNReal.ofReal (C * ρ ^ n)) : ∀ (p : ℕ) (a : ℝ), 0 < a → ∃ B : ℝ, ∀ s : ℝ, 1 ≤ s → s ^ ((n : ℝ) / 2) * ∫ x, (s * r x ^ 2) ^ p * Real.exp (-a * s * r x ^ 2) ∂μ ≤ B := fun p a ha => by
  let C' := max C 0; have hC' : 0 ≤ C' := le_max_right _ _; let c (j : ℕ) := ((j : ℝ) + 1) ^ (2 * p) * Real.exp (-a * (j : ℝ) ^ 2); let d (j : ℕ) := C' * (((j : ℝ) + 1) ^ (2 * p + n) * Real.exp (-a * (j : ℝ) ^ 2)); have hd : Summable d := (GaussianMoments.summable_succ_pow_mul_exp_neg_mul_sq (2 * p + n) ha).mul_left C'; refine ⟨∑' j, d j, fun s hs => ?_⟩; have hs0 : 0 < s := one_pos.trans_le hs; let t := Real.sqrt s; have ht : 0 < t := Real.sqrt_pos.mpr hs0; have hpow : s ^ ((n : ℝ) / 2) = t ^ n := (by rw [show t = Real.sqrt s from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs0.le]; congr 1; ring); rw [hpow, mul_comm, ← le_div_iff₀ (pow_pos ht n), ← tsum_div_const]
  refine GaussianMoments.integral_le_tsum_of_cover (fun j => {x | r x < ((j : ℝ) + 1) / t}) c (fun _ => measurableSet_lt hr measurable_const) (by fun_prop) (fun x => by positivity)
    ?_ (hd.div_const _) (fun j => by dsimp [d]; positivity) ?_
  · { intro x; refine ⟨⌊t * r x⌋₊, by rw [Set.mem_ofPred_eq, lt_div_iff₀ ht, mul_comm]; exact Nat.lt_floor_add_one _, ?_⟩; have h := GaussianMoments.sq_pow_mul_exp_le_floor p ha (mul_nonneg ht.le (hr0 x)); rw [show (t * r x)^2 = s * r x^2 by rw [mul_pow, Real.sq_sqrt hs0.le]] at h; simpa only [mul_assoc, c] using h }; · { intro j; have hρ : 0 < ((j : ℝ) + 1) / t := (by positivity); have hv := (hvol _ hρ).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hρ.le n))); refine (mul_le_mul_right hv _).trans ?_; rw [← ENNReal.ofReal_mul (show 0 ≤ c j by dsimp [c]; positivity)]; apply le_of_eq; congr 1; simp only [c, d, C', div_pow, pow_add]; ring }
end YangMills.GaugeGroups  namespace YangMills.Construction.FiniteProductMoments
/-- Hölder with a common moment order and the constant function absorbing the remaining exponent. -/ theorem lintegral_prod_le_powers {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) {m : ℕ} (hm : 0 < m) (hs : s.card ≤ m) (f : ι → Ω → ENNReal) (hf : ∀ i ∈ s, AEMeasurable (fun x => f i x ^ (m : ℝ)) μ) : ∫⁻ x, ∏ i ∈ s, f i x ∂μ ≤ μ Set.univ ^ (1 - (s.card : ℝ) / m) * ∏ i ∈ s, (∫⁻ x, f i x ^ (m : ℝ) ∂μ) ^ (m : ℝ)⁻¹ := by have hm' : (0 : ℝ) < m := (by exact_mod_cast hm); have hsum : ∑ _i ∈ s, (m : ℝ)⁻¹ ≤ 1 := (by rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]; exact (div_le_one hm').2 (by exact_mod_cast hs)); have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ) s (g := fun _ => 1) (f := fun i x => f i x ^ (m : ℝ)) aemeasurable_const hf (1 - ∑ _i ∈ s, (m : ℝ)⁻¹) (p := fun _ => (m : ℝ)⁻¹) (by ring) (sub_nonneg.2 hsum) (fun _ _ => by positivity); simp only [(fun (y : ENNReal) => show (y ^ (m : ℝ)) ^ (m : ℝ)⁻¹ = y by rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hm'.ne', ENNReal.rpow_one])] at h; simpa [div_eq_mul_inv] using h
theorem lintegral_prod_le_mass_mul_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) {m : ℕ} (hm : 0 < m) (hs : s.card ≤ m) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) : ∫⁻ x, ∏ i ∈ s, ‖f i x‖ₑ ∂μ ≤ μ Set.univ ^ (1 - (s.card : ℝ) / m) * ∏ i ∈ s, eLpNorm (f i) (m : ENNReal) μ := by
  rw [Finset.prod_congr rfl (fun (i : ι) (hi : i ∈ s) => show eLpNorm (f i) (m : ENNReal) μ = (∫⁻ x, ‖f i x‖ₑ ^ (m : ℝ) ∂μ) ^ (m : ℝ)⁻¹ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _) (hf i hi)]
    simp)]
  exact lintegral_prod_le_powers μ s hm hs (fun i x => ‖f i x‖ₑ) (fun i hi => (hf i hi).eNorm.pow_const _)
theorem lintegral_prod_le_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) {m : ℕ} (hs : s.card ≤ m) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) : ∫⁻ x, ∏ i ∈ s, ‖f i x‖ₑ ∂μ ≤ ∏ i ∈ s, eLpNorm (f i) (m : ENNReal) μ := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  simpa using lintegral_prod_le_mass_mul_eLpNorm μ s (h.card_pos.trans_le hs) hs f hf
theorem memLp_nat_iff_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : AEStronglyMeasurable f μ) : MemLp f k μ ↔ Integrable (fun x => |f x| ^ k) μ := by simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using (integrable_norm_rpow_iff hf (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)).symm
theorem integral_abs_pow_eq_eLpNorm_toReal_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k μ) : ∫ x, |f x| ^ k ∂μ = (eLpNorm f k μ).toReal ^ k := by
  have hn : 0 ≤ ∫ x, |f x| ^ k ∂μ := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hk) (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast]; simp_rw [Real.rpow_natCast, Real.norm_eq_abs]; rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), Real.rpow_inv_natCast_pow hn hk]
theorem eLpNorm_le_ofReal_iff_abs_pow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k μ) {b : ℝ} (hb : 0 ≤ b) : eLpNorm f k μ ≤ ENNReal.ofReal b ↔ ∫ x, |f x| ^ k ∂μ ≤ b ^ k := by rw [← ENNReal.toReal_le_toReal hf.eLpNorm_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb, integral_abs_pow_eq_eLpNorm_toReal_pow hk hf, pow_le_pow_iff_left₀ ENNReal.toReal_nonneg hb hk]
section Bounds  variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {k : ℕ}
/-- A nonnegative real bound on an integer-order moment norm, including measurability. -/ def HasLpBound (μ : Measure Ω) (k : ℕ) (F : Ω → ℝ) (B : ℝ) : Prop := 0 ≤ B ∧ MemLp F k μ ∧ eLpNorm F k μ ≤ ENNReal.ofReal B
theorem HasLpBound.congr_le {F G : Ω → ℝ} {B B' : ℝ} (h : HasLpBound μ k F B) (e : ∀ ω, F ω = G ω) (hB : B ≤ B') : HasLpBound μ k G B' := by obtain rfl : F = G := funext e; exact ⟨h.1.trans hB, h.2.1, h.2.2.trans (ENNReal.ofReal_le_ofReal hB)⟩
theorem HasLpBound.add (hk : 1 ≤ k) {F G : Ω → ℝ} {B B' : ℝ} (h : HasLpBound μ k F B) (h' : HasLpBound μ k G B') : HasLpBound μ k (fun ω => F ω + G ω) (B + B') := by refine ⟨add_nonneg h.1 h'.1, h.2.1.add h'.2.1, (eLpNorm_add_le (f := F) (g := G) (show (1 : ENNReal) ≤ (k : ENNReal) by exact_mod_cast hk)).trans ?_⟩; simpa only [ENNReal.ofReal_add h.1 h'.1] using! add_le_add h.2.2 h'.2.2
theorem HasLpBound.zero : HasLpBound μ k (fun _ => 0) 0 := ⟨le_rfl, MemLp.zero', by simp⟩
theorem HasLpBound.sum (hk : 1 ≤ k) {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} {B : ι → ℝ} (h : ∀ i ∈ s, HasLpBound μ k (F i) (B i)) : HasLpBound μ k (fun ω => ∑ i ∈ s, F i ω) (∑ i ∈ s, B i) := by have hB i hi := (h i hi).1; refine ⟨Finset.sum_nonneg hB, memLp_finsetSum s fun i hi => (h i hi).2.1, ?_⟩; simp only [← Finset.sum_apply, ENNReal.ofReal_sum_of_nonneg hB]; exact (eLpNorm_sum_le (f := F) (s := s) (by exact_mod_cast hk : 1 ≤ (k : ENNReal))).trans (Finset.sum_le_sum fun i hi => (h i hi).2.2)
theorem HasLpBound.const_mul {F : Ω → ℝ} {B : ℝ} (h : HasLpBound μ k F B) (c : ℝ) : HasLpBound μ k (fun ω => c * F ω) (|c| * B) := ⟨mul_nonneg (abs_nonneg c) h.1, h.2.1.const_mul c, by
  have h1 : eLpNorm (c • F) k μ ≤ ‖c‖ₑ * eLpNorm F k μ := eLpNorm_const_smul_le; refine le_trans h1 ?_
  rw [ENNReal.ofReal_mul (abs_nonneg c), Real.enorm_eq_ofReal_abs]; gcongr
  exact h.2.2⟩
theorem HasLpBound.const [IsProbabilityMeasure μ] (hk : k ≠ 0) (c : ℝ) : HasLpBound μ k (fun _ => c) |c| := ⟨abs_nonneg c, memLp_const c, by
  rw [eLpNorm_const c (by exact_mod_cast hk) (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.enorm_eq_ofReal_abs]⟩
theorem HasLpBound.map_iff {f : Ω → Ω'} {g : Ω' → ℝ} {B : ℝ} (hg : AEStronglyMeasurable g (μ.map f)) (hf : AEMeasurable f μ) : HasLpBound (μ.map f) k g B ↔ HasLpBound μ k (g ∘ f) B := by unfold HasLpBound; rw [memLp_map_measure_iff hg hf, eLpNorm_map_measure hg hf]
theorem HasLpBound.moment (hk : k ≠ 0) {F : Ω → ℝ} {B : ℝ} (h : HasLpBound μ k F B) : Integrable (fun ω => |F ω| ^ k) μ ∧ ∫ ω, |F ω| ^ k ∂μ ≤ B ^ k := by exact ⟨(memLp_nat_iff_integrable_abs_pow hk h.2.1.aestronglyMeasurable).1 h.2.1, (eLpNorm_le_ofReal_iff_abs_pow_integral hk h.2.1 h.1).1 h.2.2⟩
theorem HasLpBound.of_moment (hk : k ≠ 0) {F : Ω → ℝ} {B : ℝ} (hF : AEStronglyMeasurable F μ) (hB : 0 ≤ B) (hi : Integrable (fun ω => |F ω| ^ k) μ) (hb : ∫ ω, |F ω| ^ k ∂μ ≤ B ^ k) : HasLpBound μ k F B := by have h := (memLp_nat_iff_integrable_abs_pow hk hF).2 hi; exact ⟨hB, h, (eLpNorm_le_ofReal_iff_abs_pow_integral hk h hB).2 hb⟩
theorem HasLpBound.mono_exponent [IsProbabilityMeasure μ] {p : ℕ} {F : Ω → ℝ} {B : ℝ} (h : HasLpBound μ k F B) (hp : p ≤ k) : HasLpBound μ p F B := ⟨h.1, h.2.1.mono_exponent (by exact_mod_cast hp), (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hp : (p : ENNReal) ≤ k)).trans h.2.2⟩
theorem HasLpBound.pow {p : ℕ} {F : Ω → ℝ} {B : ℝ} (hp : 0 < p) (h : HasLpBound μ (p * k) F B) : HasLpBound μ k (fun ω => F ω ^ p) (B ^ p) := by
  have hm := h.2.1.aestronglyMeasurable; have hpow := eLpNorm_norm_rpow (p := (k : ENNReal)) F hm (by exact_mod_cast hp : (0 : ℝ) < p); rw [ENNReal.ofReal_natCast, mul_comm, ← Nat.cast_mul, ENNReal.rpow_natCast] at hpow; have hb : eLpNorm (fun ω => F ω ^ p) k μ ≤ ENNReal.ofReal (B ^ p) := (by rw [← eLpNorm_norm (fun ω => F ω ^ p) (hm.pow p), ENNReal.ofReal_pow h.1]; simp only [Real.rpow_natCast] at hpow; simp only [norm_pow, hpow]; exact pow_le_pow_left' h.2.2 _); refine ⟨pow_nonneg h.1 _, ?_, hb⟩; by_cases hk : k = 0
  · subst k; have hzero : MemLp F 0 μ := (by simpa using h.2.1); rw [Nat.cast_zero, memLp_zero_iff]; exact ⟨hm.pow p, (measure_mono (fun x => (by simp [Function.mem_support, hp.ne']))).trans_lt (memLp_zero_iff.mp hzero).2⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hk)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
end Bounds
/-- A uniform order controls the product by the product of its individual moment bounds. -/ theorem lintegral_enorm_prod_le_of_moments {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι) {m : ℕ} (hm : s.card ≤ m) (u : ι → Ω → ℝ) (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (hi : ∀ i ∈ s, Integrable (fun ω => |u i ω| ^ m) μ) (hb : ∀ i ∈ s, ∫ ω, |u i ω| ^ m ∂μ ≤ A i ^ m) : ∫⁻ ω, ‖∏ i ∈ s, u i ω‖ₑ ∂μ ≤ ENNReal.ofReal (∏ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hm0 : m ≠ 0 := (hs.card_pos.trans_le hm).ne'; have hu (i) (h : i ∈ s) : HasLpBound μ m (fun ω => |u i ω|) (A i) := by refine HasLpBound.of_moment hm0 ?_ (hA i h) ?_ ?_; · { exact ((hi i h).aemeasurable.pow_const (m : ℝ)⁻¹).aestronglyMeasurable.congr (ae_of_all _ fun ω => Real.pow_rpow_inv_natCast (abs_nonneg (u i ω)) hm0) }; · { simpa only [abs_abs] using hi i h }; · { simpa only [abs_abs] using hb i h }
  have h := lintegral_prod_le_eLpNorm μ s hm (fun i ω => |u i ω|) fun i h => (hu i h).2.1.aestronglyMeasurable
  simpa only [Real.enorm_eq_ofReal_abs, Finset.abs_prod, abs_abs, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _), ENNReal.ofReal_prod_of_nonneg hA] using h.trans (Finset.prod_le_prod fun i hi => (hu i hi).2.2)
end YangMills.Construction.FiniteProductMoments  section  open scoped Classical  namespace YangMills.Construction.MeasurableFibres
theorem measurableSet_sigma_fst {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] (P : ι → Prop) : MeasurableSet {v : Σ i, X i | P v.1} := by refine MeasurableSpace.measurableSet_iInf.2 fun i => ?_; change MeasurableSet {v : X i | P i}; by_cases h : P i <;> simp [h]
theorem measurableSet_predicate {X D : Type} [MeasurableSpace X] [Countable D] (f : X → D) (hf : ∀ d, MeasurableSet {x | f x = d}) (P : D → Prop) : MeasurableSet {x | P (f x)} := by let _ : MeasurableSpace D := ⊤; exact (measurable_to_countable' hf : Measurable f) (show MeasurableSet {d | P d} from trivial)
theorem measurableSet_pair {X A B : Type} [MeasurableSpace X] {f : X → A} {g : X → B} (hf : ∀ a, MeasurableSet {x | f x = a}) (hg : ∀ b, MeasurableSet {x | g x = b}) (p : A × B) : MeasurableSet {x | (f x, g x) = p} := by exact (show {x | (f x, g x) = p} = {x | f x = p.1} ∩ {x | g x = p.2} by ext x; simp [Prod.ext_iff]).symm ▸ (hf _).inter (hg _)
theorem measurableSet_filter_eq {X α : Type} [MeasurableSpace X] (s : Finset α) (c : α → X → Prop) (hc : ∀ p, MeasurableSet {x | c p x}) (inst : ∀ x, DecidablePred fun p => c p x) (A : Finset α) : MeasurableSet {x | s.filter (fun p => c p x) = A} := by
  -- The truth values on s alone determine the filtered set.
  let g : X → (s → Prop) := fun x p => c p x; let E := {x | s.filter (fun p => c p x) = A}; rw [show {x | s.filter (fun p => c p x) = A} = _ from (show E = g ⁻¹' (g '' E) by refine Set.Subset.antisymm (Set.subset_preimage_image g E) ?_; rintro x ⟨y, hy, e⟩; exact (Finset.filter_congr (fun p hp => (iff_of_eq (congrFun e ⟨p, hp⟩)).symm)).trans hy)]; exact (show Measurable g from Measurable.of_eval fun p => measurableSet_setOfPred.mp (hc p)) (Set.to_countable _).measurableSet
theorem measurable_of_eqOn_fibres {X D Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable D] (f : X → D) (hf : ∀ d, MeasurableSet {x | f x = d}) {F : X → Y} (hF : ∀ x₀, ∃ g : X → Y, Measurable g ∧ ∀ x, f x = f x₀ → F x = g x) : Measurable F := by
  intro s hs; rw [← Set.univ_inter (F ⁻¹' s),← Set.biUnion_range_preimage_singleton f,Set.iUnion₂_inter]
  exact MeasurableSet.biUnion (Set.to_countable (Set.range f)) (by rintro _ ⟨x,rfl⟩; obtain ⟨g,hg,he⟩ := hF x; rw [Set.EqOn.inter_preimage_eq (show Set.EqOn F g (f ⁻¹' {f x}) from @fun y h => he y h)]; exact (hf _).inter (hg hs))
theorem measurable_sigmaMk {A : Type*} {β : A → Type*} [∀ a, MeasurableSpace (β a)] (a : A) : Measurable (Sigma.mk a : β a → Sigma β) := measurable_iff_le_map.2 (iInf_le _ a)
theorem measurable_sigma_of_forall {A : Type*} {β : A → Type*} [∀ a, MeasurableSpace (β a)] {γ : Type*} [MeasurableSpace γ] {f : Sigma β → γ} (h : ∀ a, Measurable fun y : β a => f ⟨a, y⟩) : Measurable f := fun _ ht => MeasurableSpace.measurableSet_iInf.2 fun a => h a ht
theorem measurable_of_countable_fibres {X D Z : Type*} [MeasurableSpace X] [Countable D] [MeasurableSpace Z] (f : X → D) (hf : ∀ d, MeasurableSet {x | f x = d}) (G : D → X → Z) (hG : ∀ d, Measurable (G d)) : Measurable fun x => G (f x) x := measurable_of_eqOn_fibres f hf fun x => ⟨G (f x), hG _, fun y hy => by rw [hy]⟩
theorem measurableEmbedding_sigmaMk {ι : Type*} {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : Z i → Sigma Z) := by
  refine ⟨sigma_mk_injective, measurable_sigmaMk i, @fun s hs => MeasurableSpace.measurableSet_iInf.2 fun a => ?_⟩
  show MeasurableSet ((Sigma.mk a : Z a → Sigma Z) ⁻¹' (Sigma.mk i '' s))
  rcases (open Classical in Decidable.em (a = i)) with rfl | h
  · rwa [sigma_mk_injective.preimage_image]
  · suffices (Sigma.mk a : Z a → Sigma Z) ⁻¹' (Sigma.mk i '' s) = ∅ from this.symm ▸ MeasurableSet.empty
    ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]; rintro ⟨w, -, hw⟩; exact h (congrArg Sigma.fst hw).symm
theorem measurable_prod_sigma_of_forall {ι : Type*} [Countable ι] {Z : ι → Type*} [∀ i, MeasurableSpace (Z i)] {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] {f : (A × Sigma Z) × B → E} (h : ∀ i, Measurable fun p : (A × Z i) × B => f ((p.1.1, ⟨i, p.1.2⟩), p.2)) : Measurable f := fun ⦃s⦄ hs => by
  let e : ∀ i, (A × Z i) × B → (A × Sigma Z) × B := fun i p => ((p.1.1, ⟨i, p.1.2⟩), p.2); have he (i) : MeasurableEmbedding (e i) := (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).prodMap MeasurableEmbedding.id; have : f ⁻¹' s = ⋃ i, e i '' ((fun p => f (e i p)) ⁻¹' s) := by ext ⟨⟨a, ⟨i, z⟩⟩, b⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]; exact ⟨fun hf => (⟨i, ((a, z), b), hf, rfl⟩), (fun ⟨j, p, hp, hpe⟩ => hpe ▸ hp)⟩
  exact this.symm ▸ MeasurableSet.iUnion fun i => (he i).measurableSet_image.2 (h i hs)
theorem measurable_prod_sigma {X : Type} [MeasurableSpace X] {A : Type} [Countable A] {β : A → Type} [∀ a, MeasurableSpace (β a)] {γ : Type} [MeasurableSpace γ] {f : X × Sigma β → γ} (h : ∀ a, Measurable fun p : X × β a => f (p.1, ⟨a, p.2⟩)) : Measurable f := by have hs : Measurable fun p : (X × Sigma β) × Unit => f p.1 := measurable_prod_sigma_of_forall fun a => (h a).comp measurable_fst; exact hs.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : X × Sigma β => ())))
end YangMills.Construction.MeasurableFibres  end  namespace YangMills.Construction.Probability  variable {Ω : Type*} [MeasurableSpace Ω]
noncomputable def complexExpectation (μ : Measure Ω) (f : Ω → ℂ) : ℂ := ∫ ω, f ω ∂μ
end YangMills.Construction.Probability  end  namespace YangMills.Construction.Probability  variable {Ω : Type*} [MeasurableSpace Ω]
structure IsBoundedRealRV (x : Ω → ℝ) : Prop where
  measurable : Measurable x
  bounded : ∃ C : ℝ, ∀ ω, |x ω| ≤ C
namespace IsBoundedRealRV  open MeasureTheory
theorem mul_pointwise {X Y : Ω → ℝ} (hX : IsBoundedRealRV X) (hY : IsBoundedRealRV Y) : IsBoundedRealRV fun ω => X ω * Y ω := by obtain ⟨C, hC⟩ := hX.bounded; obtain ⟨D, hD⟩ := hY.bounded; exact ⟨hX.measurable.mul hY.measurable, C * D, fun ω => by rw [abs_mul]; exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))⟩
theorem sub_const {X : Ω → ℝ} (hX : IsBoundedRealRV X) (c : ℝ) : IsBoundedRealRV fun ω => X ω - c := by obtain ⟨C, hC⟩ := hX.bounded; exact ⟨hX.measurable.sub_const c, C + |c|, fun ω => (abs_sub _ _).trans (add_le_add (hC ω) le_rfl)⟩
theorem finset_prod {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, IsBoundedRealRV (X i)) : IsBoundedRealRV fun ω => ∏ i ∈ s, X i ω := by have one : IsBoundedRealRV (fun _ : Ω => 1) := ⟨measurable_const, 1, by simp⟩; simpa only [Finset.prod_fn] using Finset.prod_induction X IsBoundedRealRV (fun _ _ ha hb => ha.mul_pointwise hb) one hX
theorem integrable {X : Ω → ℝ} (hX : IsBoundedRealRV X) (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable X μ := by obtain ⟨C, hC⟩ := hX.bounded; exact Integrable.of_bound hX.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω => by simpa using hC ω)
end IsBoundedRealRV  end YangMills.Construction.Probability  namespace YangMills.Construction.FiniteProductEstimates
private theorem prod_sub_eq_sum_hybrid_on {I A : Type*} [LinearOrder I] [CommRing A] (s : Finset I) (a a' : I → A) : ∏ k ∈ s, a k - ∏ k ∈ s, a' k = ∑ l ∈ s, ∏ k ∈ s, (if k < l then a' k else if k = l then a l - a' l else a k) := by
  have ho := Finset.prod_sub_ordered s a (fun i => a i - a' i); simp only [sub_sub_cancel] at ho; rw [ho, sub_sub_cancel]
  exact Finset.sum_congr rfl fun l hl => by simp only [(fun k => show (if k < l then a' k else if k = l then a l - a' l else a k) = (if k = l then a l - a' l else 1) *
        ((if k < l then a' k else 1) * (if l < k then a k else 1)) by
    rcases lt_trichotomy k l with hk | rfl | hk; · { simp [hk, hk.ne, hk.not_gt] }; · { simp }
    · simp [hk, hk.ne', hk.not_gt]), Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hl]; simp only [Finset.prod_filter, mul_assoc]
theorem prod_sub_eq_sum_hybrid {I A : Type*} [Fintype I] [LinearOrder I] [CommRing A] (a a' : I → A) : ∏ k, a k - ∏ k, a' k = ∑ l, ∏ k, (if k < l then a' k else if k = l then a l - a' l else a k) := prod_sub_eq_sum_hybrid_on Finset.univ a a'
variable {ι R : Type*} [NormedCommRing R] [NormOneClass R]
/-- Each changed factor is multiplied by the common envelopes of the other factors. -/ theorem norm_prod_sub_le_sum [DecidableEq ι] (s : Finset ι) (a b : ι → R) (B D : ι → ℝ) (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ D i) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, D i * ∏ j ∈ s.erase i, B j := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel; rw [prod_sub_eq_sum_hybrid_on]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_); rw [← Finset.mul_prod_erase s _ hi, if_neg (lt_irrefl i), if_pos rfl]; refine (norm_mul_le _ _).trans (mul_le_mul (hd i hi) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hd i hi)))
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_); intro j hj; obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  rw [if_neg hne]; split
  · { exact hb j hmem }; · { exact ha j hmem }
/-- For relative perturbations each summand has the full product as a common envelope. -/ theorem norm_prod_sub_le_relative (s : Finset ι) (a b : ι → R) (B : ι → ℝ) (ε : ℝ) (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ ε * B i) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * ε * ∏ i ∈ s, B i := by
  classical
  refine (norm_prod_sub_le_sum s a b B (fun i => ε * B i) ha hb hd).trans_eq ?_
  calc ∑ i ∈ s, ε * B i * ∏ j ∈ s.erase i, B j = ∑ _i ∈ s, ε * ∏ j ∈ s, B j := Finset.sum_congr rfl fun i hi => by rw [mul_assoc, Finset.mul_prod_erase _ _ hi]
    _ = _ := by simp [mul_assoc]
/-- A common relative factor error controls the signed factorial sum of products. -/ theorem abs_factorial_product_sum_sub_le {κ β : Type*} (s : Finset κ) (parts : κ → Finset β) (a b B : β → ℝ) (ε : ℝ) (ha : ∀ p ∈ s, ∀ j ∈ parts p, |a j| ≤ B j) (hb : ∀ p ∈ s, ∀ j ∈ parts p, |b j| ≤ B j) (hd : ∀ p ∈ s, ∀ j ∈ parts p, |a j - b j| ≤ ε * B j) : |(∑ p ∈ s, (-1 : ℝ) ^ ((parts p).card - 1) * (((parts p).card - 1).factorial : ℝ) * ∏ j ∈ parts p, a j) - (∑ p ∈ s, (-1 : ℝ) ^ ((parts p).card - 1) * (((parts p).card - 1).factorial : ℝ) * ∏ j ∈ parts p, b j)| ≤ ∑ p ∈ s, (((parts p).card - 1).factorial : ℝ) * ((parts p).card * ε * ∏ j ∈ parts p, B j) := by
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_); rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_prod_sub_le_relative (parts p) a b B ε (fun j hj => ha p hp j hj) (fun j hj => hb p hp j hj) (fun j hj => hd p hp j hj)) (Nat.cast_nonneg _)
theorem norm_prod_sub_le_unit (s : Finset ι) (a b : ι → R) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by classical simpa using norm_prod_sub_le_sum s a b (fun _ => 1) (fun i => ‖a i - b i‖) ha hb (fun _ _ => le_rfl)
variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing A] [NormedAlgebra 𝕜 A] {s : Set E} {f g : E → A} {N : WithTop ℕ∞}
theorem iteratedFDerivWithin_mul_le_convolution (hf : ContDiffOn 𝕜 N f s) (hg : ContDiffOn 𝕜 N g s) (hs : UniqueDiffOn 𝕜 s) {x : E} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) {F G : ℕ → ℝ} (hF : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i f s x‖ ≤ F i) (hG : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i g s x‖ ≤ G i) : ‖iteratedFDerivWithin 𝕜 n (fun y => f y * g y) s x‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx hn).trans (Finset.sum_le_sum fun i hi => ?_); obtain ⟨hFi, hc⟩ := hF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), (Nat.cast_nonneg _ : 0 ≤ (n.choose i : ℝ)); exact mul_le_mul (mul_le_mul_of_nonneg_left hFi hc) (hG _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans hFi))
theorem iteratedFDerivWithin_mul_le_pow_add (hf : ContDiffOn 𝕜 N f s) (hg : ContDiffOn 𝕜 N g s) (hs : UniqueDiffOn 𝕜 s) {x : E} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) {p q F G : ℝ} (hF : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i f s x‖ ≤ p ^ i * F) (hG : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i g s x‖ ≤ q ^ i * G) : ‖iteratedFDerivWithin 𝕜 n (fun y => f y * g y) s x‖ ≤ (p + q) ^ n * (F * G) := by exact (iteratedFDerivWithin_mul_le_convolution hf hg hs hx hn hF hG).trans_eq (by rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring)
theorem iteratedFDeriv_mul_le_convolution (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) (x : E) {n : ℕ} (hn : n ≤ N) {F G : ℕ → ℝ} (hF : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ F i) (hG : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i g x‖ ≤ G i) : ‖iteratedFDeriv 𝕜 n (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  revert hF hG
  simpa only [iteratedFDerivWithin_univ] using iteratedFDerivWithin_mul_le_convolution
    hf.contDiffOn hg.contDiffOn uniqueDiffOn_univ (Set.mem_univ x) hn (F := F) (G := G)
theorem iteratedFDeriv_mul_le_pow_add (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) (x : E) {n : ℕ} (hn : n ≤ N) {p q F G : ℝ} (hF : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ p ^ i * F) (hG : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i g x‖ ≤ q ^ i * G) : ‖iteratedFDeriv 𝕜 n (fun y => f y * g y) x‖ ≤ (p + q) ^ n * (F * G) := by
  revert hF hG
  simpa only [iteratedFDerivWithin_univ] using iteratedFDerivWithin_mul_le_pow_add hf.contDiffOn
    hg.contDiffOn uniqueDiffOn_univ (Set.mem_univ x) hn (p := p) (q := q) (F := F) (G := G)
/-- Compare finite cumulant sums from relative moment errors with arbitrary scale envelopes. -/ theorem abs_scaled_finiteCumulant_sub_le {k : ℕ} (m₁ m₂ : Finset (Fin k) → ℝ) (x : ℝ) (U : Finset (Fin k) → ℝ) (e : ℝ) (h₁ : ∀ B, |x ^ B.card * m₁ B| ≤ U B) (h₂ : ∀ B, |m₂ B| ≤ U B) (hd : ∀ B, |x ^ B.card * m₁ B - m₂ B| ≤ e * U B) : |x ^ k * (∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₁ J) - ∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₂ J| ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin k)), ((π.parts.card - 1).factorial : ℝ) * ((π.parts.card : ℝ) * e * ∏ B ∈ π.parts, U B) := by
  classical
  rw [Finset.mul_sum]; have hprod (π : Finpartition (Finset.univ : Finset (Fin k))) : x ^ k * ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₁ J) = (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, x ^ J.card * m₁ J := (by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (show ∑ J ∈ π.parts, J.card = k by simpa using π.sum_card_parts)]; ring); simp only [hprod]; exact abs_factorial_product_sum_sub_le ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k))))) (fun (π : Finpartition (Finset.univ : Finset (Fin k))) => π.parts) (fun J => x ^ J.card * m₁ J) m₂ U e (fun _ _ B _ => h₁ B) (fun _ _ B _ => h₂ B) (fun _ _ B _ => hd B)
end YangMills.Construction.FiniteProductEstimates  section  open Topology Set Filter  namespace YangMills.Construction.ScaleDerivatives  section  variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- One positive constant controls all the derivatives through a fixed order on a compact set. -/ theorem exists_uniform_derivative_bound {n : ℕ} {K : Set E} (hK : IsCompact K) {F : E → G} (hf : ∀ x ∈ K, ContDiffAt ℝ n F x) : ∃ M : ℝ, 0 < M ∧ ∀ j, j ≤ n → ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ M := by
  have hb (j : ℕ) (hj : j ≤ n) : ∃ c : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ c := hK.exists_bound_of_continuousOn fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
  choose! c hc using hb; refine ⟨(∑ j ∈ Finset.range (n + 1), |c j|) + 1, by positivity, fun j hj x hx => ?_⟩; exact ((hc j hj x hx).trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_right zero_le_one))
theorem iteratedFDeriv_comp_continuousAffineMap {n : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E) {x : G} (hf : ContDiffAt ℝ n f (A x)) {i : ℕ} (hi : i ≤ n) : iteratedFDeriv ℝ i (f ∘ A) x = (iteratedFDeriv ℝ i f (A x)).compContinuousLinearMap fun _ => A.contLinear := by obtain ⟨u, hu, hc⟩ := hf.contDiffOn (m := n) le_rfl (by simp); obtain ⟨U, hUu, hUo, hxU⟩ := mem_nhds_iff.1 hu; obtain ⟨ht, hopen⟩ := ((hc.mono hUu).ftaylorSeriesWithin hUo.uniqueDiffOn).comp_continuousAffineMap A, (hUo.preimage A.continuous : IsOpen (A ⁻¹' U)); have h1 := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hopen.uniqueDiffOn (show x ∈ A ⁻¹' U from hxU); rw [iteratedFDerivWithin_of_isOpen i hopen (show x ∈ A ⁻¹' U from hxU)] at h1; rw [← h1]; simp only [ftaylorSeriesWithin]; rw [iteratedFDerivWithin_of_isOpen i hUo hxU]
/-- Each slot of the derivative pays one factor of the linear part's norm. -/ theorem norm_iteratedFDeriv_affine_le_mul {n j : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E) {x : G} {R : ℝ} (hA : ‖A.contLinear‖ ≤ R) (hf : ContDiffAt ℝ n f (A x)) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j f (A x)‖ * R ^ j := by rw [iteratedFDeriv_comp_continuousAffineMap A hf hj]; refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA j) (norm_nonneg _)
/-- Restricting to a contractive affine slice can only decrease the derivative norm. At order zero the product over slots is empty. -/ theorem norm_iteratedFDeriv_affine_le {n j : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E) {x : G} (hA : ‖A.contLinear‖ ≤ 1) (hf : ContDiffAt ℝ n f (A x)) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j f (A x)‖ := by simpa only [one_pow, mul_one] using norm_iteratedFDeriv_affine_le_mul A hA hf hj
theorem exists_bound_on_affine_slices {n : ℕ} {K : Set E} (hK : IsCompact K) {f : E → H} (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) : ∃ M : ℝ, 0 < M ∧ ∀ (A : G →ᴬ[ℝ] E) (x : G), A x ∈ K → ‖A.contLinear‖ ≤ 1 → ∀ j, j ≤ n → ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ M := by obtain ⟨M, hM, h⟩ := exists_uniform_derivative_bound hK hf; exact ⟨M, hM, fun A x hx hA j hj => (norm_iteratedFDeriv_affine_le A hA (hf _ hx) hj).trans (h j hj _ hx)⟩
end
theorem exists_uniform_jet_bound {n : ℕ} {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q] (G : E × Q → ℝ) (x : E) (K : Set Q) (hK : IsCompact K) (hG : ∀ η ∈ K, ContDiffAt ℝ n G (x, η)) : ∃ r M : ℝ, 0 < r ∧ (∀ τ ∈ Metric.ball x r, ContinuousOn (fun η => G (τ, η)) K) ∧ ∀ η ∈ K, ContDiffOn ℝ n (fun τ => G (τ, η)) (Metric.ball x r) ∧ ∀ j, j ≤ n → ∀ τ ∈ Metric.ball x r, ‖iteratedFDeriv ℝ j (fun τ => G (τ, η)) τ‖ ≤ M := by
  have hall : ∀ᶠ τ in 𝓝 x, ∀ η ∈ K, ContDiffAt ℝ n G (τ, η) := hK.eventually_forall_of_forall_eventually fun η hη => (hG η hη).eventually (by simp)
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hall; obtain ⟨M, _, hM⟩ := exists_bound_on_affine_slices (G := E) (n := n) (f := G) ((isCompact_closedBall x r).prod hK) fun z hz => hs hz.1 z.2 hz.2; have sm (η) (hη : η ∈ K) (τ) (hτ : τ ∈ Metric.ball x r) : ContDiffAt ℝ n G (τ, η) := hs (Metric.ball_subset_closedBall hτ) η hη; refine ⟨r, M, hr, fun τ hτ η hη => (((sm η hη τ hτ).continuousAt.comp (f := fun η' : Q => (τ, η')) (by fun_prop)).continuousWithinAt), fun η hη => ?_⟩; refine ⟨fun τ hτ => ((sm η hη τ hτ).comp τ (contDiff_prodMk_left η).contDiffAt).contDiffWithinAt, @fun j hj τ hτ => ?_⟩
  · exact hM ((ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ η))
      τ ⟨Metric.ball_subset_closedBall hτ, hη⟩ (ContinuousLinearMap.norm_inl_le_one ℝ _ _) j hj
end YangMills.Construction.ScaleDerivatives  end  namespace YangMills.Construction.LineCalculus  open scoped Quaternion Topology  open Filter  section AffineLines  variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
theorem hasDerivAt_affineLine (x d : E) (t : 𝕜) : HasDerivAt (fun s : 𝕜 => x + s • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add x
theorem hasDerivAt_comp_add_smul_zero {f : E → F} {x d : E} (hf : DifferentiableAt 𝕜 f x) : HasDerivAt (fun s : 𝕜 => f (x + s • d)) (fderiv 𝕜 f x d) 0 := hf.hasFDerivAt.hasLineDerivAt d
end AffineLines
theorem finOne_single_eq_const {A : Type*} [Zero A] (v : A) : (Pi.single (0 : Fin 1) v : Fin 1 → A) = fun _ => v := funext fun i => by rw [Subsingleton.elim i (0 : Fin 1), Pi.single_eq_same]
theorem hasDerivAt_finOneLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (Fin 1 → ℝ) → E} (hf : DifferentiableAt ℝ f 0) : HasDerivAt (fun t : ℝ => f (fun _ => t)) (iteratedFDeriv ℝ 1 f 0 fun i => Pi.single i 1) 0 := by rw [iteratedFDeriv_one_apply, finOne_single_eq_const]; exact hf.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.2 fun _ => hasDerivAt_id 0)
section AlongLines  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem hasDerivAt_comp_affineLine {f : E → F} {x d : E} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • d)) : HasDerivAt (fun s : ℝ => f (x + s • d)) (fderiv ℝ f (x + t • d) d) t := hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineLine x d t)
theorem eventually_differentiable {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by filter_upwards [(show ContDiffAt ℝ 1 f x from hf.of_le (by norm_num)).eventually (by norm_num)] with y hy using hy.differentiableAt (by norm_num)
theorem eventually_along_affineLine {P : E → Prop} {x d : E} (hP : ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ t in 𝓝 (0 : ℝ), P (x + t • d) := by exact (show Filter.Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) by simpa using (show Continuous fun t : ℝ => x + t • d by fun_prop).tendsto 0).eventually hP
theorem hasFDerivAt_fderiv_of_contDiffAt_two {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := by exact ((show ContDiffAt ℝ 1 (fderiv ℝ f) x from hf.fderiv_right (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
theorem hasDerivAt_fderiv_apply_along_line {f : E → F} {x d e : E} (hf : ContDiffAt ℝ 2 f x) : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • d) e) (fderiv ℝ (fderiv ℝ f) x d e) 0 := (hasDerivAt_comp_add_smul_zero (d := d) (hasFDerivAt_fderiv_of_contDiffAt_two hf).differentiableAt).clm_apply (hasDerivAt_const 0 e) |>.congr_deriv (by simp)
theorem second_deriv_along_line {f : E → F} {x d : E} (hf : ContDiffAt ℝ 2 f x) : deriv (deriv fun t : ℝ => f (x + t • d)) 0 = fderiv ℝ (fderiv ℝ f) x d d := by
  refine (HasDerivAt.congr_of_eventuallyEq (hasDerivAt_fderiv_apply_along_line hf) ?_).deriv
  filter_upwards [eventually_along_affineLine (d := d) (eventually_differentiable hf)]
    with t ht using (hasDerivAt_comp_affineLine ht).deriv
theorem deriv_along_line {f : E → F} {x d : E} (hf : DifferentiableAt ℝ f x) : deriv (fun t : ℝ => f (x + t • d)) 0 = fderiv ℝ f x d := (hasDerivAt_comp_add_smul_zero hf).deriv
end AlongLines  variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem fderiv_of_eventuallyEq_comp {f : E → G} {g : F → G} {h : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g ∘ h) (hg : DifferentiableAt ℝ g (h x)) (hh : DifferentiableAt ℝ h x) : fderiv ℝ f x = (fderiv ℝ g (h x)).comp (fderiv ℝ h x) := by rw [hfg.fderiv_eq]; exact fderiv_comp x hg hh
theorem second_fderiv_of_eventuallyEq_comp {f : E → G} {g : F → G} {h : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g ∘ h) (hg : ContDiffAt ℝ 2 g (h x)) (hh : ContDiffAt ℝ 2 h x) (d e : E) : fderiv ℝ (fderiv ℝ f) x d e = fderiv ℝ (fderiv ℝ g) (h x) (fderiv ℝ h x d) (fderiv ℝ h x e) + fderiv ℝ g (h x) (fderiv ℝ (fderiv ℝ h) x d e) := by
  have hD : fderiv ℝ f =ᶠ[𝓝 x] fun y => ((fderiv ℝ g ∘ h) y).comp (fderiv ℝ h y) := by
    filter_upwards [hh.continuousAt.eventually (eventually_differentiable hg), eventually_differentiable hh, hfg.eventually_nhds]
      with y h1 h2 h3 using fderiv_of_eventuallyEq_comp h3 h1 h2
  have h1 := (hasFDerivAt_fderiv_of_contDiffAt_two hg).comp x (hh.differentiableAt (by norm_num)).hasFDerivAt; rw [hD.fderiv_eq, (h1.clm_comp (hasFDerivAt_fderiv_of_contDiffAt_two hh)).fderiv]; simp [add_comm]
theorem second_fderiv_comp_affine {g : F → G} (p : F) (A : E →L[ℝ] F) {x : E} (hg : ContDiffAt ℝ 2 g (p + A x)) (u v : E) : fderiv ℝ (fderiv ℝ fun y => g (p + A y)) x u v = fderiv ℝ (fderiv ℝ g) (p + A x) (A u) (A v) := by let h := fun y : E => p + A y; have hd : fderiv ℝ h = fun _ => A := funext fun y => (A.hasFDerivAt.const_add p).fderiv; have hc : ContDiffAt ℝ 2 h x := contDiffAt_const.add A.contDiff.contDiffAt; simpa [hd, h, Function.comp_def] using (second_fderiv_of_eventuallyEq_comp (f := g ∘ h) (g := g) (h := h) Filter.EventuallyEq.rfl hg hc u v)
theorem second_fderiv_comp_clm {g : F → G} (A : E →L[ℝ] F) {x : E} (hg : ContDiffAt ℝ 2 g (A x)) (u v : E) : fderiv ℝ (fderiv ℝ (g ∘ A)) x u v = fderiv ℝ (fderiv ℝ g) (A x) (A u) (A v) := by simpa [Function.comp_def] using (second_fderiv_comp_affine (g := g) 0 A (x := x) (by simpa using hg) u v)
theorem second_fderiv_apply_const {g : E → F} {x : E} (hg : ContDiffAt ℝ 2 g x) (u v : E) : fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := by exact congrArg (fun T : E →L[ℝ] F => T u) ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x (hasFDerivAt_fderiv_of_contDiffAt_two hg)).fderiv
theorem second_deriv_comp_curve {G : E → F} {x : E} (hG : ContDiffAt ℝ 2 G x) {h : ℝ → E} (hh : ContDiffAt ℝ 2 h 0) (hx : h 0 = x) : deriv (deriv (G ∘ h)) 0 = fderiv ℝ (fderiv ℝ G) x (deriv h 0) (deriv h 0) + fderiv ℝ G x (deriv (deriv h) 0) := by subst x; have h1 := eventually_differentiable hh; obtain ⟨hev, hd⟩ := hh.continuousAt.eventually (eventually_differentiable hG), (hasFDerivAt_fderiv_of_contDiffAt_two hG).comp_hasDerivAt 0 h1.self_of_nhds.hasDerivAt; refine HasDerivAt.deriv ((hd.clm_apply ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt).congr_of_eventuallyEq ?_); filter_upwards [hev, h1] with t ht hu using (ht.hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv
end YangMills.Construction.LineCalculus  namespace YangMills.Construction.UnitSphereBounds  variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [DecidableEq ι]
theorem bilinear_eq_sum_single (H : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℝ) (x y : ι → V) : H x y = ∑ b, ∑ b', H (Pi.single b (x b)) (Pi.single b' (y b')) := by
  conv_lhs => rw [← Finset.univ_sum_single x, ← Finset.univ_sum_single y]
  simp only [map_sum, _root_.sum_apply]; exact Finset.sum_comm
end YangMills.Construction.UnitSphereBounds  namespace YangMills.Construction.Calculus  variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem contDiffAt_of_comp_add_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {p : E} {k : WithTop ℕ∞} (h : ContDiffAt ℝ k (fun v => g (p + v)) 0) : ContDiffAt ℝ k g p := by simpa [Function.comp_def] using ContDiffAt.comp (f := fun y : E => y - p) p (by simpa using h : ContDiffAt ℝ k (fun v => g (p + v)) (p - p)) (contDiffAt_id.sub contDiffAt_const)
open Set
private theorem slope_attained {h : ℝ} (hh : 0 < h) {f d : ℝ → ℝ} (hd : ∀ x ∈ Icc 0 h, HasDerivAt f (d x) x) : ∃ x ∈ Ioo 0 h, d x = (f h - f 0) / h := by simpa only [sub_zero] using exists_hasDerivAt_eq_slope f d hh (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))
private theorem increment_le {x h M : ℝ} (hx : x ∈ Ioo 0 h) {f d : ℝ → ℝ} (hd : ∀ t ∈ Icc 0 h, HasDerivAt f (d t) t) (hb : ∀ t ∈ Icc 0 h, |d t| ≤ M) : |f x - f 0| ≤ M * h := by have sub : Icc 0 x ⊆ Icc (0 : ℝ) h := Icc_subset_Icc_right hx.2.le; obtain ⟨t, ht, he⟩ := slope_attained hx.1 fun t ht => hd t (sub ht); rw [← (eq_div_iff hx.1.ne').mp he, abs_mul, abs_of_pos hx.1]; exact mul_le_mul (hb t (sub (Ioo_subset_Icc_self ht))) hx.2.le hx.1.le ((abs_nonneg _).trans (hb x (Ioo_subset_Icc_self hx)))
theorem abs_mixed_fderiv_le_of_mixed_difference {G : E → ℝ} {u v : E} {h M e : ℝ} (hh : 0 < h) (hC : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → ContDiffAt ℝ 3 G (s • u + t • v)) (h3u : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → |fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (s • u + t • v) u v u| ≤ M) (h3v : ∀ s t : ℝ, 0 ≤ s → s ≤ h → 0 ≤ t → t ≤ h → |fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (s • u + t • v) v v u| ≤ M) (hd : |G (h • u + h • v) - G (h • u) - G (h • v) + G 0| ≤ e) : |fderiv ℝ (fderiv ℝ G) 0 v u| ≤ e / h ^ 2 + 2 * M * h := by
  let p (s t : ℝ) := s • u + t • v; let D (s t : ℝ) := fderiv ℝ G (p s t) u; let T (s t : ℝ) := fderiv ℝ (fderiv ℝ G) (p s t) v u; let H (s t : ℝ) (w : E) := fderiv ℝ (fderiv ℝ (fderiv ℝ G)) (p s t) w v u; have left (s t : ℝ) : HasDerivAt (fun x => p x t) u s := (by simpa [p] using ((hasDerivAt_id s).smul_const u).add_const (t • v)); have right (s t : ℝ) : HasDerivAt (p s) v t := LineCalculus.hasDerivAt_affineLine (s • u) v t; have hc (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) : ContDiffAt ℝ 3 G (p s t) := hC s t hs.1 hs.2 ht.1 ht.2; have d₁ (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) : HasDerivAt (fun x => G (p x t)) (D s t) s := ((hc s t hs ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (left s t); obtain ⟨ξ, hξ, eξ⟩ := slope_attained hh fun s hs => (d₁ s h hs (right_mem_Icc.2 hh.le)).sub (d₁ s 0 hs (left_mem_Icc.2 hh.le)); have hx := Ioo_subset_Icc_self hξ; have d₂ (t) (ht : t ∈ Icc 0 h) : HasDerivAt (D ξ) (T ξ t) t := (by have hd := ((hc ξ t hx ht).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num); exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t (right ξ t))); obtain ⟨ζ, hζ, eζ⟩ := slope_attained hh d₂; have estimate : |T ξ ζ| ≤ e / h ^ 2 := by simp only [Pi.sub_apply, p, zero_smul, zero_add, add_zero] at eξ; rw [eζ, eξ, div_div, ← sq, abs_div, abs_of_pos (sq_pos_of_pos hh)]; apply div_le_div_of_nonneg_right _ (sq_nonneg h); rwa [show G (h • u + h • v) - G (h • u) - (G (h • v) - G 0) = G (h • u + h • v) - G (h • u) - G (h • v) + G 0 by ring]
  have d₃ (s t) (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) {f : ℝ → E} {w : E} {x : ℝ} (hf : HasDerivAt f w x)
    (he : f x = p s t) : HasDerivAt (fun y => fderiv ℝ (fderiv ℝ G) (f y) v u) (H s t w) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ G)) (f x) := (by rw [he]; exact (((hc s t hs ht).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)); exact (((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v (f x))).clm_apply (hasFDerivAt_const u (f x))).comp_hasDerivAt x hf).congr_deriv (by simp [H, he])
  have hv := increment_le hζ (f := T ξ) (d := fun t => H ξ t v) (fun t ht => d₃ ξ t hx ht (right ξ t) rfl) (fun t ht => h3v ξ t hx.1 hx.2 ht.1 ht.2); have hu := increment_le hξ (f := fun s => T s 0) (d := fun s => H s 0 u) (fun s hs => d₃ s 0 hs (left_mem_Icc.2 hh.le) (left s 0) rfl) (fun s hs => h3u s 0 hs.1 hs.2 le_rfl hh.le)
  simpa [T, p] using (show |T 0 0| ≤ e / h ^ 2 + 2 * M * h by linarith [abs_sub_abs_le_abs_sub (T ξ 0) (T ξ ζ), abs_sub_abs_le_abs_sub (T 0 0) (T ξ 0), abs_sub_comm (T ξ ζ) (T ξ 0), abs_sub_comm (T ξ 0) (T 0 0)])
theorem abs_fderiv_sub_slope_le {G : E → ℝ} {x u : E} {h M : ℝ} (hh : 0 < h) (hC : ∀ s ∈ Icc 0 h, ContDiffAt ℝ 2 G (x + s • u)) (h2 : ∀ s ∈ Icc 0 h, |fderiv ℝ (fderiv ℝ G) (x + s • u) u u| ≤ M) : |fderiv ℝ G x u - (G (x + h • u) - G x) / h| ≤ M * h := by have hAd (s) (hs : s ∈ Icc 0 h) : HasDerivAt (fun t => G (x + t • u)) (fderiv ℝ G (x + s • u) u) s := LineCalculus.hasDerivAt_comp_affineLine ((hC s hs).differentiableAt (by norm_num)); obtain ⟨ξ, hξ, hξe⟩ := slope_attained hh hAd; have hBd (s) (hs : s ∈ Icc 0 h) : HasDerivAt (fun t : ℝ => fderiv ℝ G (x + t • u) u) (fderiv ℝ (fderiv ℝ G) (x + s • u) u u) s := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt s (LineCalculus.hasDerivAt_comp_affineLine (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two (hC s hs)).differentiableAt); have hdiff := increment_le hξ hBd h2; rwa [hξe, zero_smul, add_zero, abs_sub_comm] at hdiff
end YangMills.Construction.Calculus  section  open Topology  namespace YangMills.Construction.Calculus
noncomputable def weightedNorm {N : ℕ} (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ := ∑ n, |x n| * w n
open scoped Classical
theorem weightedNorm_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) (x : Fin N → ℝ) : 0 ≤ weightedNorm w x := Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (hw n)
theorem abs_multilinear_le_prod_weightedNorm {N j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin N → ℝ) ℝ) (K : ℝ) (w : Fin N → ℝ) (hT : ∀ r : Fin j → Fin N, |T (fun i => Pi.single (r i) 1)| ≤ K * ∏ i, w (r i)) (ξ : Fin j → Fin N → ℝ) : |T ξ| ≤ K * ∏ i, weightedNorm w (ξ i) := by
  have hx : ξ = fun i => ∑ n, (ξ i n) • (Pi.single n (1 : ℝ) : Fin N → ℝ) := funext fun i => funext fun l => by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [T.map_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; unfold weightedNorm; rw [Finset.prod_univ_sum, Finset.mul_sum]; simp only [Fintype.piFinset_univ]; refine Finset.sum_le_sum fun r _ => ?_; rw [T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod, Finset.prod_mul_distrib]; exact (mul_le_mul_of_nonneg_left (hT r) (Finset.prod_nonneg fun i _ => abs_nonneg _)).trans_eq (by ring)
theorem hasDerivAt_iteratedFDeriv_along_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ} {p i : ℕ} (hi : i < p) (w : E) (X : Fin i → E) (s : ℝ) (hu : ContDiffAt ℝ p u (s • w)) : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ i u (s • w) X) (iteratedFDeriv ℝ (i + 1) u (s • w) (Fin.cons w X)) s := by have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i u) (s • w) := hu.differentiableAt_iteratedFDeriv (by exact_mod_cast hi); have h1 : HasDerivAt (fun s : ℝ => s • w) w s := (by simpa using (hasDerivAt_id s).smul_const w); refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ X).hasFDerivAt.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s h1)).congr_deriv ?_; rw [iteratedFDeriv_succ_apply_left]; simp [Fin.tail_def]
end YangMills.Construction.Calculus  end  noncomputable section  section  open MeasureTheory  namespace YangMills.Construction.ColdStepAtMirrorFrames
abbrev BondVector : Type := EuclideanSpace ℝ (Fin 3)
abbrev BondField (ι : Type) : Type := ι → BondVector
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def bondVariation (b : ι) (e : BondVector) : BondField ι := Pi.single b e
def bondBasisVector (k : ι × Fin 3) : BondField ι := bondVariation k.1 (EuclideanSpace.single k.2 1)
theorem bondBasisVector_apply (k : ι × Fin 3) (b : ι) (α : Fin 3) : bondBasisVector k b α = if k = (b, α) then 1 else 0 := by rcases k with ⟨i, l⟩; open Classical in exact if h : b = i then (by simp [bondBasisVector, bondVariation, h, PiLp.single_apply, eq_comm]) else (by simp [bondBasisVector, bondVariation, Ne.symm h])
theorem eq_sum_bondBasisVector (u : BondField ι) : u = ∑ k : ι × Fin 3, u k.1 k.2 • bondBasisVector k := funext fun b => by ext α; simp [Finset.sum_apply, bondBasisVector_apply, mul_ite]
-- The coordinate formula is shared by the matrix and Hessian arguments.
private theorem bilinear_basis_sum (H : BondField ι →L[ℝ] BondField ι →L[ℝ] ℝ) (u v : BondField ι) : H v u = ∑ i : ι × Fin 3, ∑ j : ι × Fin 3, H (bondBasisVector j) (bondBasisVector i) * (u i.1 i.2 * v j.1 j.2) := by
  conv_lhs => rw [eq_sum_bondBasisVector u, eq_sum_bondBasisVector v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem posDef_of_bondVariation {H : BondField ι →L[ℝ] BondField ι →L[ℝ] ℝ} (hsymm : ∀ u v, H u v = H v u) (hpd : ∀ v, v ≠ 0 → 0 < H v v) {A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ} (hA : ∀ i j, A i j = H (bondVariation j.1 (EuclideanSpace.single j.2 1)) (bondVariation i.1 (EuclideanSpace.single i.2 1))) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp only [Matrix.conjTranspose_apply, hA, star_trivial]; exact hsymm _ _) (@fun c hc => ?_)
  · let v : BondField ι := fun b => WithLp.toLp 2 fun i => c (b, i)
    refine lt_of_lt_of_eq (hpd v (show v ≠ 0 from fun h => hc (funext fun i => by
      change v i.1 i.2 = 0; rw [h]
      rfl))) ?_; rw [bilinear_basis_sum]
    simp only [dotProduct, Matrix.mulVec, hA, star_trivial, Pi.star_apply, Finset.mul_sum, bondBasisVector]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]
def bondPartialDeriv (f : BondField ι → ℝ) (b : ι) (η : BondField ι) (e : BondVector) : ℝ := fderiv ℝ f η (bondVariation b e)
def bondGradNorm (f : BondField ι → ℝ) (b : ι) (η : BondField ι) : ℝ := ‖(fderiv ℝ f η).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b)‖
theorem bondGradNorm_continuousOn_of_isOpen {O : Set (BondField ι)} (hO : IsOpen O) {f : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f O) (b : ι) : ContinuousOn (bondGradNorm f b) O := ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const).norm
def secondDerivAlong (Ψ : BondField ι → ℝ) (η u v : BondField ι) : ℝ := fderiv ℝ (fun ζ => fderiv ℝ Ψ ζ u) η v
omit [DecidableEq ι] in
theorem secondDerivAlong_of_differentiableAt (E : BondField ι → ℝ) (z u w : BondField ι) (hz : DifferentiableAt ℝ (fderiv ℝ E) z) : secondDerivAlong E z u w = fderiv ℝ (fderiv ℝ E) z w u := by exact congrArg (fun L : BondField ι →L[ℝ] ℝ => L w) ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hz.hasFDerivAt).fderiv
def radialWeightProd (r : ℝ → ℝ) (η : BondField ι) : ℝ := ∏ b, r ‖η b‖
structure IsRadialCutoff (ρ : ℝ) (r : ℝ → ℝ) : Prop where
  pos : ∀ u, 0 ≤ u → u < ρ → 0 < r u
  zero : ∀ u, ρ ≤ u → r u = 0
  one : ∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → r u = 1
  smooth : ContDiff ℝ 1 r
  anti : ∀ u, 0 ≤ u → deriv r u ≤ 0
theorem contDiff_norm_of_const_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) {c a : ℝ} (hc : 0 < c) (h : ∀ u, 0 ≤ u → u < c → f u = a) : ContDiff ℝ k (fun x : E => f ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  open Classical in refine if hx : x = 0 then ?_ else hf.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (show (fun x : E => f ‖x‖) =ᶠ[nhds (0 : E)] fun _ => a by filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with v hv using h _ (norm_nonneg _) (by simpa using hv))
theorem IsRadialCutoff.nonneg {ρ : ℝ} {r : ℝ → ℝ} (hr : IsRadialCutoff ρ r) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r t := by rcases lt_or_ge t ρ with h | h; · { exact (hr.pos t ht h).le }; · { rw [hr.zero t h] }
structure IsPseudoMetricOnBonds (d : ι → ι → ℝ) : Prop where
  self : ∀ b, d b b = 0
  symm : ∀ b b', d b b' = d b' b
  triangle : ∀ b b' b'', d b b'' ≤ d b b' + d b' b''
theorem IsPseudoMetricOnBonds.comp {α : Type} {d : ι → ι → ℝ} (hd : IsPseudoMetricOnBonds d) (i : α → ι) : IsPseudoMetricOnBonds (fun a b => d (i a) (i b)) := ⟨fun a => hd.self (i a), fun a b => hd.symm (i a) (i b), fun a b c => hd.triangle (i a) (i b) (i c)⟩
end YangMills.Construction.ColdStepAtMirrorFrames  end  section  open scoped Quaternion  open NormedSpace  namespace YangMills.Construction.QuaternionLog
local instance instNormedAlgebraRatQuaternion : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
theorem contDiffAt_exp_zero : ContDiffAt ℝ 3 (exp : ℍ[ℝ] → ℍ[ℝ]) 0 := (exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt
theorem hasFDerivAt_exp_zero_refl : HasFDerivAt (exp : ℍ[ℝ] → ℍ[ℝ]) ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 0 := hasFDerivAt_exp_zero (𝕂 := ℝ)
theorem hasStrictFDerivAt_exp_zero_refl : HasStrictFDerivAt (exp : ℍ[ℝ] → ℍ[ℝ]) ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
def qlog : ℍ[ℝ] → ℍ[ℝ] := contDiffAt_exp_zero.localInverse hasFDerivAt_exp_zero_refl (by norm_num)
theorem exp_zero_eq_one : (exp (0 : ℍ[ℝ]) : ℍ[ℝ]) = 1 := exp_zero
theorem contDiffAt_qlog_one : ContDiffAt ℝ 3 qlog 1 := by simpa only [exp_zero_eq_one] using! contDiffAt_exp_zero.to_localInverse hasFDerivAt_exp_zero_refl (by norm_num)
theorem hasStrictFDerivAt_qlog_one : HasStrictFDerivAt qlog (1 : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) 1 := by simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.to_localInverse
theorem eventually_qlog_exp : ∀ᶠ q in nhds (0 : ℍ[ℝ]), qlog (exp q) = q := hasStrictFDerivAt_exp_zero_refl.eventually_left_inverse
theorem eventually_exp_qlog : ∀ᶠ g in nhds (1 : ℍ[ℝ]), exp (qlog g) = g := by simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.eventually_right_inverse
theorem qlog_one : qlog 1 = 0 := by simpa only [exp_zero_eq_one] using! hasStrictFDerivAt_exp_zero_refl.localInverse_apply_image
structure QlogRadii (ρ r : ℝ) : Prop where
  left_pos : 0 < ρ
  right_pos : 0 < r
  qlog_exp : ∀ q : ℍ[ℝ], ‖q‖ < ρ → qlog (exp q) = q
  exp_qlog : ∀ g : ℍ[ℝ], ‖g - 1‖ < r → exp (qlog g) = g
  contDiffAt : ∀ g : ℍ[ℝ], ‖g - 1‖ < r → ContDiffAt ℝ 3 qlog g
theorem exists_qlogRadii : ∃ ρ r : ℝ, QlogRadii ρ r := by obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 eventually_qlog_exp; obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_exp_qlog.and (contDiffAt_qlog_one.eventually (by simp))); exact ⟨ρ, r, hρ, hr, fun q hq => h1 (by simpa using hq), fun g hg => (h (by simpa [dist_eq_norm] using hg)).1, fun g hg => (h (by simpa [dist_eq_norm] using hg)).2⟩
def leftRadius : ℝ := exists_qlogRadii.choose
def rightRadius : ℝ := exists_qlogRadii.choose_spec.choose
theorem qlogRadii_spec : QlogRadii leftRadius rightRadius := exists_qlogRadii.choose_spec.choose_spec
theorem re_qlog {g : ℍ[ℝ]} (hn : ‖g‖ = 1) (hg : ‖g - 1‖ < rightRadius) : (qlog g).re = 0 := by have h2 : ‖exp (qlog g)‖ = 1 := (by rw [qlogRadii_spec.exp_qlog g hg, hn]); rw [Quaternion.norm_exp, ← Real.exp_eq_exp_ℝ, Real.norm_of_nonneg (Real.exp_pos _).le] at h2; exact Real.exp_eq_one_iff _ |>.1 h2
end YangMills.Construction.QuaternionLog  end  section  open MeasureTheory ProbabilityTheory  open scoped ENNReal  namespace YangMills.Construction.Dobrushin  variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
structure PairConstraint (S : I → Type) where
  vacant : ∀ i, S i
  compatible : ∀ i j, S i → S j → Prop
  compatible_symm : ∀ i j (s : S i) (t : S j), compatible i j s t → compatible j i t s
  vacant_compatible : ∀ i j (t : S j), compatible i j (vacant i) t
def PairConstraint.IsAdmissible (A : PairConstraint S) (σ : ∀ i, S i) : Prop := ∀ i j, i ≠ j → A.compatible i j (σ i) (σ j)
def PairConstraint.OscillationBound (A : PairConstraint S) (F : (∀ i, S i) → ℝ) (o : I → ℝ) : Prop := (∀ i, 0 ≤ o i) ∧ ∀ i σ σ', A.IsAdmissible σ → A.IsAdmissible σ' → (∀ j, j ≠ i → σ j = σ' j) → |F σ - F σ'| ≤ o i
structure PairConstraint.IsSpecification (A : PairConstraint S) (μ : Measure (∀ i, S i)) (K : ∀ i, Kernel (∀ j, S j) (S i)) : Prop where
  isMarkovKernel : ∀ i, IsMarkovKernel (K i)
  update_eq : ∀ i σ s, K i (Function.update σ i s) = K i σ
  integral_eq : ∀ i (F : (∀ j, S j) → ℝ), Measurable F → (∃ C, ∀ σ, |F σ| ≤ C) → ∫ σ, F σ ∂μ = ∫ σ, (∫ s, F (Function.update σ i s) ∂(K i σ)) ∂μ
  ae_admissible_update : ∀ i σ, A.IsAdmissible σ → ∀ᵐ s ∂(K i σ), A.IsAdmissible (Function.update σ i s)
  ae_admissible : ∀ᵐ σ ∂μ, A.IsAdmissible σ
def ComparisonStatement : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type) [∀ i, MeasurableSpace (S i)] (A : PairConstraint S) (μ μ' : Measure (∀ i, S i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (K K' : ∀ i, Kernel (∀ j, S j) (S i)) (c : I → I → ℝ) (b w : I → ℝ), MeasurableSet {σ | A.IsAdmissible σ} → A.IsSpecification μ K → A.IsSpecification μ' K' → (∀ i j, 0 ≤ c i j) → (∀ i, 0 ≤ b i) → (∀ i, 0 < w i) → (∀ i j, i ≠ j → ∀ σ σ', A.IsAdmissible σ → A.IsAdmissible σ' → (∀ k, k ≠ j → σ k = σ' k) → ∀ B, MeasurableSet B → (K i σ).real B ≤ (K i σ').real B + c i j / 2) → (∀ i σ, A.IsAdmissible σ → ∀ B, MeasurableSet B → (K i σ).real B ≤ (K' i σ).real B + b i / 2) → (∀ j, ∑ i, w i * c i j ≤ w j / 2) → ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, w i * a i ≤ 2 * ∑ i, w i * b i ∧ ∀ (F : (∀ i, S i) → ℝ) (o : I → ℝ), Measurable F → (∃ C, ∀ σ, |F σ| ≤ C) → A.OscillationBound F o → |∫ σ, F σ ∂μ - ∫ σ, F σ ∂μ'| ≤ ∑ i, a i * o i
open Classical in
def PairConstraint.weightDensity (A : PairConstraint S) (G : (∀ i, S i) → ℝ) (σ : ∀ i, S i) : ℝ≥0∞ := if A.IsAdmissible σ then ENNReal.ofReal (G σ) else 0
def PairConstraint.conditionalMass (A : PairConstraint S) (m : ∀ i, Measure (S i)) (G : (∀ i, S i) → ℝ) (i : I) (σ : ∀ i, S i) : ℝ≥0∞ := ∫⁻ s, A.weightDensity G (Function.update σ i s) ∂m i
def PairConstraint.gibbsLaw (A : PairConstraint S) (m : ∀ i, Measure (S i)) [∀ i, SigmaFinite (m i)] (G : (∀ i, S i) → ℝ) : Measure (∀ i, S i) := (∫⁻ σ, A.weightDensity G σ ∂Measure.pi m)⁻¹ • (Measure.pi m).withDensity (A.weightDensity G)
open Classical in
def PairConstraint.singleSiteLaw (A : PairConstraint S) (m : ∀ i, Measure (S i)) (G : (∀ i, S i) → ℝ) (i : I) (σ : ∀ i, S i) : Measure (S i) := if 0 < A.conditionalMass m G i σ ∧ A.conditionalMass m G i σ ≠ ⊤ then
    (A.conditionalMass m G i σ)⁻¹ • (m i).withDensity fun s => A.weightDensity G (Function.update σ i s)
  else Measure.dirac (A.vacant i)
theorem PairConstraint.measurable_singleSiteLaw (A : PairConstraint S) (m : ∀ i, Measure (S i)) [∀ i, SFinite (m i)] {G : (∀ i, S i) → ℝ} (hd : Measurable (A.weightDensity G)) (i : I) : Measurable (A.singleSiteLaw m G i) := by
  have hj : Measurable fun p : (∀ j, S j) × S i => A.weightDensity G (Function.update p.1 i p.2) := hd.comp measurable_update'; have hmass : Measurable (A.conditionalMass m G i) := hj.lintegral_prod_right'; refine Measure.measurable_of_measurable_coe _ fun B hB => ?_; have hset : MeasurableSet {σ | 0 < A.conditionalMass m G i σ ∧ A.conditionalMass m G i σ ≠ ⊤} := (measurableSet_lt measurable_const hmass).inter (hmass (measurableSet_singleton ⊤)).compl
  have hB' : Measurable fun σ => ∫⁻ s in B, A.weightDensity G (Function.update σ i s) ∂m i := hj.lintegral_prod_right'
  have : (fun σ => A.singleSiteLaw m G i σ B) = fun σ => if 0 < A.conditionalMass m G i σ ∧ A.conditionalMass m G i σ ≠ ⊤ then (A.conditionalMass m G i σ)⁻¹ * ∫⁻ s in B, A.weightDensity G (Function.update σ i s) ∂m i else Measure.dirac (A.vacant i) B := funext fun σ => by unfold PairConstraint.singleSiteLaw; split_ifs with h; · { simp only [Measure.smul_apply, smul_eq_mul]; rw [withDensity_apply _ hB] }; · { rfl }
  exact this.symm ▸ Measurable.ite hset (hmass.inv.mul hB') measurable_const
def PairConstraint.singleSiteKernel (A : PairConstraint S) (m : ∀ i, Measure (S i)) [∀ i, SFinite (m i)] {G : (∀ i, S i) → ℝ} (hd : Measurable (A.weightDensity G)) (i : I) : Kernel (∀ j, S j) (S i) := ⟨A.singleSiteLaw m G i, A.measurable_singleSiteLaw m hd i⟩
structure PairConstraint.IsActivityBounded (A : PairConstraint S) (m : ∀ i, Measure (S i)) (G : (∀ i, S i) → ℝ) (z : I → ℝ) : Prop where
  measurableSet_admissible : MeasurableSet {σ | A.IsAdmissible σ}
  measurable : Measurable G
  pos_of_admissible : ∀ σ, A.IsAdmissible σ → 0 < G σ
  measurableSet_vacant : ∀ i, MeasurableSet {A.vacant i}
  measure_vacant : ∀ i, m i {A.vacant i} = 1
  activity_nonneg : ∀ i, 0 ≤ z i
  lintegral_compl_vacant_le : ∀ i σ, A.IsAdmissible σ → ∫⁻ s in {A.vacant i}ᶜ, A.weightDensity G (Function.update σ i s) ∂m i ≤ ENNReal.ofReal (z i) * A.weightDensity G (Function.update σ i (A.vacant i))
theorem PairConstraint.IsActivityBounded.measurable_weightDensity {A : PairConstraint S} {m : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ} {z : I → ℝ} (h : A.IsActivityBounded m G z) : Measurable (A.weightDensity G) := by classical exact Measurable.ite h.measurableSet_admissible (ENNReal.measurable_ofReal.comp h.measurable) measurable_const
end YangMills.Construction.Dobrushin  end  end  section  open MeasureTheory Set  section  open scoped ENNReal Classical  namespace YangMills.Construction.FiniteProductMeasures
theorem measurePreserving_piSigmaUncurry {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] {X : ∀ i, κ i → Type*} [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j)) [∀ i j, SigmaFinite (μ i j)] : MeasurePreserving (MeasurableEquiv.piCurry X).symm (Measure.pi fun i => Measure.pi (μ i)) (Measure.pi fun p : Σ i, κ i => μ p.1 p.2) := by let e := MeasurableEquiv.piCurry X; refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩; rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]; rw [(show e.symm ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i, j⟩ by ext f; simp [e, Set.mem_pi, Sigma.forall, Sigma.uncurry]), Measure.pi_pi, Fintype.prod_sigma]; simp only [Measure.pi_pi]
theorem measurePreserving_uncurry {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : ι → κ → Measure X) [∀ i j, SigmaFinite (μ i j)] : MeasurePreserving (MeasurableEquiv.curry ι κ X).symm (Measure.pi fun i => Measure.pi (μ i)) (Measure.pi fun p : ι × κ => μ p.1 p.2) := by exact (measurePreserving_piCongrLeft (α := fun _ : (Σ _ : ι, κ) => X) (fun p => μ p.1 p.2) (Equiv.sigmaEquivProd ι κ).symm).symm.comp (measurePreserving_piSigmaUncurry (κ := fun _ : ι => κ) (X := fun _ _ => X) μ)
variable {ι : Type*} [Fintype ι] {A B : ι → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] in
theorem measurePreserving_piProdSplit : MeasurePreserving (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i)) ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  have hmeas : Measurable (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i)) := Measurable.of_eval fun i => (measurable_pi_apply i).prodMap (measurable_pi_apply i); refine ⟨hmeas, ?_⟩; symm
  refine Measure.pi_eq_generateFrom (C := fun i => Set.image2 (· ×ˢ ·) {s : Set (A i) | MeasurableSet s} {t : Set (B i) | MeasurableSet t}) (fun i => generateFrom_prod) (fun i => isPiSystem_prod) (fun i => (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) ?_
  intro s hs; choose a ha b hb hab using hs; have hset : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi fun i => by rw [← hab i]; exact (ha i).prod (hb i)
  rw [Measure.map_apply hmeas hset]; rw [(show (fun p : (∀ i, A i) × (∀ i, B i) => fun i => (p.1 i, p.2 i)) ⁻¹' Set.pi univ s = Set.pi univ a ×ˢ Set.pi univ b by ext ⟨x, y⟩; simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod, ← hab, forall_and]), Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by rw [← hab i, Measure.prod_prod]
section PiIntegrals  variable {I : Type} [Fintype I] {X : I → Type} [∀ i, MeasurableSpace (X i)]
theorem lintegral_pi_prod_apply_eq_prod (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (g : ∀ i, X i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) : ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, g i y ∂μ i := by
  by_cases hne : Nonempty (∀ i, X i)
  · obtain ⟨x₀⟩ := hne; have hm : Measurable fun x : ∀ i, X i => ∏ i, g i (x i) := Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
    have key : ∀ (s : Finset I) (x : ∀ i, X i), (∫⋯∫⁻_s, (fun x : ∀ i, X i => ∏ i, g i (x i)) ∂μ) x =
          (∏ i ∈ s, ∫⁻ y, g i y ∂μ i) * ∏ i ∈ Finset.univ \ s, g i (x i) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact fun x => by simp [lmarginal_empty]
      | insert i s hi ih =>
        intro x; rw [lmarginal_insert _ hm hi]
        simp only [ih, Function.apply_update (β := fun _ => ℝ≥0∞) g x i, Finset.prod_update_of_mem (show i ∈ Finset.univ \ s by simp [hi]), Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_insert]
        rw [Finset.prod_insert hi, lintegral_const_mul _ ((hg i).mul_const _), lintegral_mul_const _ (hg i)]; ring
    rw [lintegral_eq_lmarginal_univ x₀, key]; simp
  · obtain ⟨i, hi⟩ : ∃ i, IsEmpty (X i) := (by by_contra! h; exact hne (Classical.nonempty_pi.mpr h)); have : IsEmpty (∀ i, X i) := not_nonempty_iff.mp hne; rw [Measure.eq_zero_of_isEmpty (Measure.pi μ), lintegral_zero_measure]; symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Measure.eq_zero_of_isEmpty (μ i), lintegral_zero_measure])
theorem pi_withDensity_eq (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (g : ∀ i, X i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) [∀ i, SigmaFinite ((μ i).withDensity (g i))] : Measure.pi (fun i => (μ i).withDensity (g i)) = (Measure.pi μ).withDensity (fun x => ∏ i, g i (x i)) := Measure.pi_eq fun s hs => by rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi, lintegral_pi_prod_apply_eq_prod _ _ hg]; simp_rw [withDensity_apply _ (hs _)]
end PiIntegrals
theorem map_pi_append_dirac {I J : Type*} [Fintype I] [Fintype J] {X : I → Type*} [∀ i, MeasurableSpace (X i)] {Y : J → Type*} [∀ j, MeasurableSpace (Y j)] (e : J → I) (he : Function.Injective e) (default : ∀ i, X i) (v : ∀ j, Y j → X (e j)) (hv : ∀ j, Measurable (v j)) (f : (∀ j, Y j) → ∀ i, X i) (hon : ∀ a j, f a (e j) = v j (a j)) (hoff : ∀ a i, i ∉ Set.range e → f a i = default i) (μ : ∀ j, Measure (Y j)) [∀ j, SigmaFinite (μ j)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (hμ : ∀ j, (μ j).map (v j) = ν (e j)) (hν : ∀ i, i ∉ Set.range e → ν i = Measure.dirac (default i)) : (Measure.pi μ).map f = Measure.pi ν := by
  let C := (Set.range e)ᶜ; let q : J ⊕ C ≃ I := (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl C)).trans (Equiv.Set.sumCompl (Set.range e)); let fixed : ∀ i : C, X i := fun i => default i; have hDirac : (Measure.pi fun i : C => ν i) = Measure.dirac fixed := (by simp_rw [(fun (i : C) => show ν i = Measure.dirac (fixed i) from hν i i.2)]; simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_dirac fixed); have hComponents : MeasurePreserving (fun (a : ∀ j, Y j) j => v j (a j)) (Measure.pi μ) (Measure.pi fun j => ν (e j)) := measurePreserving_pi μ _ fun j => ⟨hv j, hμ j⟩; let join : ((∀ j, X (e j)) × ∀ i : C, X i) → ∀ i, X i := MeasurableEquiv.piCongrLeft X q ∘ (MeasurableEquiv.sumPiEquivProdPi fun a => X (q a)).symm; have hJoin : MeasurePreserving join ((Measure.pi fun j : J => ν (e j)).prod (Measure.pi fun i : C => ν i)) (Measure.pi ν) := (measurePreserving_piCongrLeft ν q).comp (measurePreserving_sumPiEquivProdPi_symm fun a => ν (q a)); have hPair : Measurable (fun a : (∀ j, X (e j)) => (a, fixed)) := measurable_id.prodMk measurable_const; have hMap := hJoin.map_eq; rw [hDirac, Measure.prod_dirac, Measure.map_map hJoin.measurable hPair, ← hComponents.map_eq, Measure.map_map (hJoin.measurable.comp hPair) hComponents.measurable] at hMap; rw [← hMap]; congr 1; funext a i; let combined := (MeasurableEquiv.sumPiEquivProdPi fun u => X (q u)).symm ((fun j => v j (a j)), fixed); change f a i = MeasurableEquiv.piCongrLeft X q combined i; obtain ⟨u, rfl⟩ := q.surjective i
  rw [MeasurableEquiv.piCongrLeft_apply_apply]; rcases u with j | k
  · { exact hon a j }; · { exact hoff a k k.2 }
end YangMills.Construction.FiniteProductMeasures  end  namespace YangMills.Construction.Cumulants.LaplaceTransform  variable {𝕜 : Type*} [RCLike 𝕜] {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsFiniteMeasure ν] {P : Type*} [Fintype P] {X : P → W → 𝕜}
/-- Weighted exponential integral on a finite measure for real or complex coordinates. -/ noncomputable def finiteWeightedLaplace (ν : Measure W) (X : P → W → 𝕜) (Z : W → 𝕜) (t : P → 𝕜) : 𝕜 := ∫ w, Z w * NormedSpace.exp (∑ p, t p * X p w) ∂ν
private theorem measurable_exp_pairing (hXm : ∀ p, Measurable (X p)) (t : P → 𝕜) : Measurable fun w => NormedSpace.exp (∑ p, t p * X p w) := (NormedSpace.exp_continuous (𝔸 := 𝕜)).measurable.comp (Finset.measurable_sum _ fun p _ => measurable_const.mul (hXm p))
private theorem norm_scalar_exp_le (x : 𝕜) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, NormedSpace.exp_eq_tsum_div]; simpa only [norm_div, norm_pow, RCLike.norm_natCast] using norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_div_summable x)
omit [MeasurableSpace W] in
private theorem norm_exp_pairing_le {C : P → ℝ} (hC : ∀ p w, ‖X p w‖ ≤ C p) {R : ℝ} {t : P → 𝕜} (ht : ‖t‖ ≤ R) (w : W) : ‖NormedSpace.exp (∑ p, t p * X p w)‖ ≤ Real.exp (∑ p, R * C p) := by exact (norm_scalar_exp_le _).trans (Real.exp_le_exp.2 (norm_sum_le_of_le _ fun p _ => norm_mul_le_of_le ((norm_le_pi_norm t p).trans ht) (hC p w)))
theorem integrable_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p)) (hC : ∀ p w, ‖X p w‖ ≤ C p) {Z : W → 𝕜} (hZm : Measurable Z) {D : ℝ} (hZ : ∀ w, ‖Z w‖ ≤ D) (t : P → 𝕜) : Integrable (fun w => Z w * NormedSpace.exp (∑ p, t p * X p w)) ν := by refine Integrable.of_bound (hZm.mul (measurable_exp_pairing hXm t)).aestronglyMeasurable (D * Real.exp (∑ p, ‖t‖ * C p)) (ae_of_all _ fun w => ?_); exact norm_mul_le_of_le (hZ w) (norm_exp_pairing_le hC le_rfl w)
theorem hasFDerivAt_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p)) (hC : ∀ p w, ‖X p w‖ ≤ C p) {Z : W → 𝕜} (hZm : Measurable Z) {D : ℝ} (hZ : ∀ w, ‖Z w‖ ≤ D) (x₀ : P → 𝕜) : HasFDerivAt (finiteWeightedLaplace ν X Z) (∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) x₀ • (ContinuousLinearMap.proj p : (P → 𝕜) →L[𝕜] 𝕜)) x₀ := by
  let e : P → ((P → 𝕜) →L[𝕜] 𝕜) := fun p => ContinuousLinearMap.proj p; let F' : (P → 𝕜) → W → ((P → 𝕜) →L[𝕜] 𝕜) := fun t w => ∑ p, (Z w * X p w * NormedSpace.exp (∑ j, t j * X j w)) • e p; have hZXb (p w) : ‖Z w * X p w‖ ≤ D * C p := norm_mul_le_of_le (hZ w) (hC p w)
  have hI : ∀ p, Integrable (fun w => Z w * X p w * NormedSpace.exp (∑ j, x₀ j * X j w)) ν := fun p => integrable_finiteWeightedLaplace hXm hC (hZm.mul (hXm p)) (hZXb p) x₀
  have hint : ∫ w, F' x₀ w ∂ν = ∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) x₀ • e p := (by simp only [F']; rw [integral_finsetSum _ fun p _ => (hI p).smul_const _]; refine Finset.sum_congr rfl fun p _ => ?_; rw [integral_smul_const]; rfl); have hdiff (w : W) (t : P → 𝕜) : HasFDerivAt (fun s : P → 𝕜 => Z w * NormedSpace.exp (∑ p, s p * X p w)) (F' t w) t := by have hA := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ => ((e p).hasFDerivAt (x := t)).mul_const (X p w); rw [show F' t w = Z w • NormedSpace.exp (∑ p, t p * X p w) • ∑ p, X p w • e p by simp only [F',Finset.smul_sum,smul_smul]; exact Finset.sum_congr rfl fun p _ => by congr 1; ring]; exact (_root_.hasDerivAt_exp.comp_hasFDerivAt t hA).const_mul (Z w)
  have hbound (w) (t) (ht : t ∈ Metric.ball x₀ 1) : ‖F' t w‖ ≤ ∑ p, D * C p * Real.exp (∑ j, (‖x₀‖ + 1) * C j) * ‖e p‖ := norm_sum_le_of_le _ fun p _ => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (norm_mul_le_of_le (hZXb p w) (norm_exp_pairing_le hC (norm_lt_of_mem_ball ht).le w)) (norm_nonneg _)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (𝕜 := 𝕜) (F := fun (t : P → 𝕜) w => Z w * NormedSpace.exp (∑ p, t p * X p w)) (F' := F') (x₀ := x₀) (s := Metric.ball x₀ 1) (bound := fun _ => ∑ p, D * C p * Real.exp (∑ j, (‖x₀‖ + 1) * C j) * ‖e p‖) (Metric.ball_mem_nhds _ one_pos) (Filter.Eventually.of_forall fun t => (hZm.mul (measurable_exp_pairing hXm t)).aestronglyMeasurable) (integrable_finiteWeightedLaplace hXm hC hZm hZ x₀) (by dsimp only [F']; exact Finset.aestronglyMeasurable_fun_sum _ fun p _ => (hI p).aestronglyMeasurable.smul_const _) (ae_of_all _ hbound) (integrable_const _) (ae_of_all _ fun w t _ => hdiff w t); rwa [hint] at key
theorem contDiff_finiteWeightedLaplace {C : P → ℝ} (hXm : ∀ p, Measurable (X p)) (hC : ∀ p w, ‖X p w‖ ≤ C p) (k : ℕ) : ∀ (Z : W → 𝕜), Measurable Z → (∃ D, ∀ w, ‖Z w‖ ≤ D) → ContDiff 𝕜 k (finiteWeightedLaplace ν X Z) := by
  induction k with
  | zero => rintro Z hZm ⟨D, hZ⟩; simpa using show ContDiff 𝕜 0 (finiteWeightedLaplace ν X Z) from contDiff_zero.2 (show Continuous (finiteWeightedLaplace ν X Z) from continuous_iff_continuousAt.2 fun t => (hasFDerivAt_finiteWeightedLaplace hXm hC hZm hZ t).continuousAt)
  | succ k ih => rintro Z hZm ⟨D, hZ⟩; push_cast; refine contDiff_succ_iff_hasFDerivAt.mpr ⟨fun t => ∑ p, finiteWeightedLaplace ν X (fun w => Z w * X p w) t • (ContinuousLinearMap.proj p : (P → 𝕜) →L[𝕜] 𝕜), ?_, hasFDerivAt_finiteWeightedLaplace hXm hC hZm hZ⟩; exact ContDiff.sum fun p _ => ContDiff.fun_smul (ih _ (hZm.mul (hXm p)) ⟨D * C p, fun w => (norm_mul_le_of_le (hZ w) (hC p w))⟩) contDiff_const
end YangMills.Construction.Cumulants.LaplaceTransform  end  namespace YangMills.Construction.SetPartition.BlockFamilies  variable {α : Type*} [DecidableEq α]
noncomputable def partsFamily (S : Finset α) : Finset (Finset (Finset α)) := (Finset.univ : Finset (Finpartition S)).image Finpartition.parts
theorem sum_finpartition_eq {K : Type*} [AddCommMonoid K] (S : Finset α) (F : Finset (Finset α) → K) : ∑ π : Finpartition S, F π.parts = ∑ P ∈ partsFamily S, F P := by rw [partsFamily, Finset.sum_image]; exact @fun π _ π' _ h => Finpartition.ext h
theorem partsFamily_empty : partsFamily (∅ : Finset α) = {∅} := by ext P; rw [Finset.mem_singleton]; exact ⟨fun h => (by obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 h; exact Finpartition.parts_eq_empty_iff.mpr rfl), (by rintro rfl; exact Finset.mem_image.2 ⟨Finpartition.empty (Finset α), Finset.mem_univ _, rfl⟩)⟩
theorem sum_partitionProducts_empty (C : Finset α → ℝ) : (∑ π : Finpartition (∅ : Finset α), ∏ B ∈ π.parts, C B) = 1 := by rw [sum_finpartition_eq ∅ (fun P => ∏ B ∈ P, C B), partsFamily_empty, Finset.sum_singleton, Finset.prod_empty]
/-- A choice of blocks splits a partition into two partitions of complementary sets. Supremum independence gives both the disjointness and the converse gluing. -/ theorem sum_partition_split {K : Type*} [AddCommMonoid K] (Y : Finset α) (F : Finset (Finset α) → Finset (Finset α) → K) : ∑ P ∈ partsFamily Y, ∑ A ∈ P.powerset, F A (P \ A) = ∑ W ∈ Y.powerset, ∑ A ∈ partsFamily W, ∑ R ∈ partsFamily (Y \ W), F A R := by
  have e2 := Finset.sum_sigma' Y.powerset (fun W => partsFamily W ×ˢ partsFamily (Y \ W)) (fun _ x => F x.1 x.2)
  rw [(Finset.sum_sigma' (partsFamily Y) (fun P => P.powerset) (fun P A => F A (P \ A)))]
  rw [(show ∑ W ∈ Y.powerset, ∑ A ∈ partsFamily W, ∑ R ∈ partsFamily (Y \ W), F A R = ∑ W ∈ Y.powerset, ∑ x ∈ partsFamily W ×ˢ partsFamily (Y \ W), F x.1 x.2 from Finset.sum_congr rfl fun W _ => (Finset.sum_product (partsFamily W) (partsFamily (Y \ W)) (fun x => F x.1 x.2)).symm), e2]
  refine Finset.sum_nbij' (fun x => ⟨x.2.sup id, (x.2, x.1 \ x.2)⟩) (fun y => ⟨y.2.1 ∪ y.2.2, y.2.1⟩) ?_ ?_ ?_ ?_ (by rintro ⟨P, A⟩ _; rfl)
  · rintro ⟨P, A⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h ⊢
    obtain ⟨hP, hA⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hP
    have hR : π.parts \ A ⊆ π.parts := Finset.sdiff_subset
    have hd := π.supIndep.disjoint_sup_sup hA hR Finset.disjoint_sdiff
    have hc : (π.parts \ A).sup id = Y \ A.sup id := hd.sup_sdiff_cancel_left.symm.trans (congrArg (· \ A.sup id) (show A.sup id ⊔ (π.parts \ A).sup id = Y by
      rw [← Finset.sup_union, Finset.union_sdiff_of_subset hA, π.sup_parts]))
    exact ⟨(Finset.sup_mono (f := id) hA).trans_eq π.sup_parts, Finset.mem_image.2 ⟨π.ofSubset hA rfl, Finset.mem_univ _, rfl⟩, Finset.mem_image.2 ⟨π.ofSubset hR hc, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨W, A, R⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h ⊢
    obtain ⟨hW, hA, hR⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hR
    have hd : Disjoint (π.parts.sup id) (ρ.parts.sup id) := by rw [π.sup_parts, ρ.sup_parts]; exact Finset.disjoint_sdiff
    have hs : (π.parts ∪ ρ.parts).sup id = Y := by rw [Finset.sup_union, π.sup_parts, ρ.sup_parts]; exact Finset.union_sdiff_of_subset hW
    let P : Finpartition Y := ⟨π.parts ∪ ρ.parts, π.supIndep.union ρ.supIndep hd, hs, fun h => (Finset.mem_union.1 h).elim π.bot_notMem ρ.bot_notMem⟩
    exact ⟨Finset.mem_image.2 ⟨P, Finset.mem_univ _, rfl⟩, Finset.subset_union_left⟩
  · rintro ⟨P, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h; simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨W, A, R⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h
    obtain ⟨-, hA, hR⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hR
    simp [Finset.union_sdiff_cancel_left (show Disjoint π.parts ρ.parts from Finset.disjoint_left.mpr fun B hB hB' => π.ne_bot hB (disjoint_self.mp (Finset.disjoint_sdiff.mono (π.le hB) (ρ.le hB')))), π.sup_parts]
end YangMills.Construction.SetPartition.BlockFamilies  namespace YangMills.Construction.TestFunctions
abbrev EuclideanFourSpace : Type := EuclideanSpace ℝ (Fin 4)
theorem norm_le_two_mul_of_abs_le (x : EuclideanFourSpace) (R : ℝ) (h : ∀ a, |x a| ≤ R) : ‖x‖ ≤ 2 * R := by have hR : 0 ≤ R := (abs_nonneg _).trans (h 0); rw [EuclideanSpace.norm_eq]; apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩; rw [Fin.sum_univ_four]; simp only [Real.norm_eq_abs]; have h1 : ∀ a, |x a| ^ 2 ≤ R ^ 2 := fun a => pow_le_pow_left₀ (abs_nonneg _) (h a) 2; nlinarith [h1 0, h1 1, h1 2, h1 3]
structure IsSeparatedLipschitzFamily {k : ℕ} (R d : ℝ) (f : Fin k → EuclideanFourSpace → ℝ) : Prop where
  lipschitzWith_one : ∀ i, LipschitzWith 1 (f i)
  abs_le_one : ∀ i x, |f i x| ≤ 1
  tsupport_subset_closedBall : ∀ i, tsupport (f i) ⊆ Metric.closedBall 0 R
  le_dist_of_ne : ∀ i j, i ≠ j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), d ≤ dist x y
end YangMills.Construction.TestFunctions  namespace YangMills.Construction.SymmetricOperator
def SymmetricEqOfDiagonalEq : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A A' : E →ₗ[ℝ] E), A.IsSymmetric → A'.IsSymmetric → (∀ v : E, inner ℝ v (A v) = inner ℝ v (A' v)) → A = A'
theorem symmetric_eq_of_diagonal_eq : SymmetricEqOfDiagonalEq := by intro X _ _ T T' hT hT' hd; apply sub_eq_zero.mp; exact (hT.sub hT').inner_map_self_eq_zero.mp fun v => by rw [real_inner_comm, LinearMap.sub_apply, inner_sub_right, hd v, sub_self]
theorem exists_isSymmetric_inner_eq_quadratic (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] (q : QuadraticForm ℝ X) : ∃ T : X →ₗ[ℝ] X, T.IsSymmetric ∧ ∀ v : X, inner ℝ v (T v) = q v := by letI : CompleteSpace X := FiniteDimensional.complete ℝ X; let b := QuadraticMap.associatedHom ℝ q; let T : X →L[ℝ] X := InnerProductSpace.continuousLinearMapOfBilin b.toContinuousBilinearMap; have hT (v w : X) : inner ℝ (T v) w = b v w := InnerProductSpace.continuousLinearMapOfBilin_apply _ v w; exact ⟨T.toLinearMap, @fun v w => (by change inner ℝ (T v) w = inner ℝ v (T w); rw [hT, real_inner_comm (T w) v, hT]; exact QuadraticMap.associated_isSymm ℝ q v w), fun v => (by change inner ℝ v (T v) = q v; rw [real_inner_comm, hT]; exact QuadraticMap.associated_eq_self_apply ℝ q v)⟩
end YangMills.Construction.SymmetricOperator  namespace YangMills.Construction.DenseLinearExtension  variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
/-- Extend a prescribed action along a dense family of vectors. -/ noncomputable def extend (e f : V →ₗ[ℂ] E) : E →L[ℂ] E := f.extendOfNorm e
theorem contraction (e f : V →ₗ[ℂ] E) (hd : DenseRange e) (hb : ∀ v, ‖f v‖ ≤ ‖e v‖) : (∀ v, extend e f (e v) = f v) ∧ ‖extend e f‖ ≤ 1 := by have h (v) : ‖f v‖ ≤ 1 * ‖e v‖ := (by rw [one_mul]; exact hb v); exact ⟨LinearMap.extendOfNorm_eq hd ⟨1, h⟩, LinearMap.opNorm_extendOfNorm_le hd zero_le_one h⟩
end YangMills.Construction.DenseLinearExtension  noncomputable section  namespace YangMills.Construction.LatticeConventions
abbrev Spacing : Type := {a : ℝ // 0 < a}
abbrev Point : Type := Fin 4 → ℝ
abbrev Direction : Type := Fin 4
def basisVector (μ : Direction) : Point := Pi.single μ 1
def euclidDot (x y : Point) : ℝ := ∑ μ, x μ * y μ
def euclidNorm (x : Point) : ℝ := (euclidDot x x) ^ (1 / 2 : ℝ)
def supNorm (x : Point) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
theorem supNorm_eq_norm (x : Point) : supNorm x = ‖x‖ := le_antisymm (Finset.sup'_le _ _ fun μ _ => norm_le_pi_norm x μ) (by
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun μ => ?_
    · exact (abs_nonneg _).trans (Finset.le_sup' (fun μ => |x μ|) (Finset.mem_univ 0))
    · exact Finset.le_sup' (fun μ => |x μ|) (Finset.mem_univ μ))
variable {X : Type*}
def conjFun (F : X → ℂ) : X → ℂ := fun x => (starRingEnd ℂ) (F x)
end YangMills.Construction.LatticeConventions  end  section  open Set Filter  namespace YangMills.Construction.OneLoopNotation  section Operators  variable (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
abbrev BddOp : Type := H →L[ℂ] H
end Operators
def IsTwoSidedInverse {M : Type} [Monoid M] (x y : M) : Prop := x * y = 1 ∧ y * x = 1
end YangMills.Construction.OneLoopNotation  end  section  open scoped ContDiff  noncomputable section  namespace YangMills.Construction.LimitSpaces.FinePartitionOfUnity
def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t
theorem bump_smooth : ContDiff ℝ ∞ bump := by have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff; exact (hst.comp (contDiff_id.add contDiff_const)).sub hst
theorem bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by unfold bump; rcases le_abs.1 ht with hpos | hneg; · { rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1), Real.smoothTransition.one_of_one_le hpos, sub_self] }; · { rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0), Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0), sub_self] }
theorem abs_lt_one_of_bump_ne_zero {t : ℝ} (ht : bump t ≠ 0) : |t| < 1 := Decidable.byContradiction fun hcon => ht (bump_eq_zero (not_lt.1 hcon))
theorem sum_bump_floor_pair (t : ℝ) : ∑ j ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), bump (t - j) = 1 := by
  rw [Finset.sum_pair (by omega)]; unfold bump; push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith [Int.floor_le t] : 1 ≤ t - ⌊t⌋ + 1), Real.smoothTransition.zero_of_nonpos (by linarith [Int.lt_floor_add_one t] : t - (⌊t⌋ + 1) ≤ 0),
    show t - ((⌊t⌋ : ℝ) + 1) + 1 = t - ⌊t⌋ by ring]
  ring
theorem bump_sub_eq_zero_of_not_mem {t : ℝ} {j : ℤ} (hj : j ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) : bump (t - j) = 0 := by obtain ⟨hlow, hup⟩ := (Int.floor_le t : (⌊t⌋ : ℝ) ≤ t), (Int.lt_floor_add_one t : t < (⌊t⌋ : ℝ) + 1); simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; apply bump_eq_zero; rcases lt_or_gt_of_ne hj.1 with hlt | hgt; · { exact le_abs.2 (Or.inl (by linarith [(show (j : ℝ) + 1 ≤ (⌊t⌋ : ℝ) by exact_mod_cast hlt)])) }; · { have htwo : ⌊t⌋ + 2 ≤ j := (by omega); exact le_abs.2 (Or.inr (by linarith [(show (⌊t⌋ : ℝ) + 2 ≤ (j : ℝ) by exact_mod_cast htwo)])) }
end YangMills.Construction.LimitSpaces.FinePartitionOfUnity  namespace YangMills.Construction.Bumps  open Set LimitSpaces.FinePartitionOfUnity
abbrev mollifiedIndicator := bump
def lineCutoff : ContDiffBump (0 : ℝ) := ⟨3/4, 1, by norm_num, by norm_num⟩
def cubeBump (y : Fin 4 → ℝ) : ℝ := ∏ c, lineCutoff (y c)
/-- A single bound suffices for the four orders occurring on any one axis. -/ def derivativeBound : ℝ := max 1 (⨆ k : Fin 4, ⨆ t : ℝ, ‖iteratedFDeriv ℝ (k : ℕ) mollifiedIndicator t‖)
theorem cubeBump_smooth : ContDiff ℝ ∞ cubeBump := contDiff_prod fun c _ => lineCutoff.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) c)
theorem cubeBump_one (y : Fin 4 → ℝ) (hy : ∀ c, y c ∈ Icc (-(3/4) : ℝ) (3/4)) : cubeBump y = 1 := by exact Finset.prod_eq_one fun c _ => lineCutoff.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, lineCutoff, Real.norm_eq_abs] using abs_le.mpr (hy c))
theorem cubeBump_support : tsupport cubeBump ⊆ Set.pi univ (fun _ : Fin 4 => Icc (-1 : ℝ) 1) := by exact closure_minimal (fun y hy c _ => (abs_le.mp (le_of_not_ge fun hle => ((Finset.prod_ne_zero_iff.mp hy) c (Finset.mem_univ c)) (lineCutoff.zero_of_le_dist (by simpa [lineCutoff, Real.norm_eq_abs] using hle))))) (isCompact_univ_pi fun _ => isCompact_Icc).isClosed
theorem mollifiedIndicator_support : tsupport mollifiedIndicator ⊆ Icc (-1 : ℝ) 1 := closure_minimal (fun _ ht => abs_le.mp (abs_lt_one_of_bump_ne_zero ht).le) isClosed_Icc
theorem hasSum_mollifiedIndicator (t : ℝ) : HasSum (fun l : ℤ => mollifiedIndicator (t - l)) 1 := (sum_bump_floor_pair t) ▸ hasSum_sum_of_ne_finset_zero (fun _ hj => bump_sub_eq_zero_of_not_mem hj)
theorem mollifiedIndicator_bound (k : ℕ) (hk : k ≤ 3) (t : ℝ) : |iteratedDeriv k mollifiedIndicator t| ≤ derivativeBound := by have hc : HasCompactSupport mollifiedIndicator := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) mollifiedIndicator_support; have hd := bump_smooth.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top); have hb := hd.norm.bddAbove_range_of_hasCompactSupport (hc.iteratedFDeriv k).norm; rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact (le_ciSup hb t).trans ((le_ciSup (f := fun j : Fin 4 => ⨆ u : ℝ, ‖iteratedFDeriv ℝ (j : ℕ) mollifiedIndicator u‖) (finite_range _).bddAbove ⟨k, by omega⟩).trans (le_max_right _ _))
end YangMills.Construction.Bumps  end  end  section  open MeasureTheory Filter  namespace YangMills.Construction.ClusterExpansionOfAStep
-- Bounded
variable {α : Type} [MeasurableSpace α] {μ : Measure α}
def AEBounded (μ : Measure α) (h : α → ℝ) : Prop := AEStronglyMeasurable h μ ∧ ∃ K : ℝ, ∀ᵐ a ∂μ, |h a| ≤ K
theorem AEBounded.add {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) : AEBounded μ fun a => h a + k a := by obtain ⟨⟨m1, K1, b1⟩, ⟨m2, K2, b2⟩⟩ := h1, h2; refine ⟨m1.add m2, K1 + K2, ?_⟩; filter_upwards [b1, b2] with a x y using (abs_add_le _ _).trans (add_le_add x y)
theorem AEBounded.neg {h : α → ℝ} (h1 : AEBounded μ h) : AEBounded μ fun a => - h a := by obtain ⟨m1, K1, b1⟩ := h1; refine ⟨m1.neg, K1, ?_⟩; filter_upwards [b1] with a x; simpa using x
theorem AEBounded.sub {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) : AEBounded μ fun a => h a - k a := by simpa [sub_eq_add_neg] using h1.add h2.neg
theorem AEBounded.const (c : ℝ) : AEBounded μ fun _ => c := ⟨aestronglyMeasurable_const, |c|, by simp⟩
theorem AEBounded.sum {ι : Type} (s : Finset ι) {h : ι → α → ℝ} (h1 : ∀ i ∈ s, AEBounded μ (h i)) : AEBounded μ fun a => ∑ i ∈ s, h i a := by simpa only [Finset.sum_fn] using Finset.sum_induction h (AEBounded μ) (fun _ _ ha hb => ha.add hb) (AEBounded.const 0) h1
theorem AEBounded.congr {h k : α → ℝ} (h1 : AEBounded μ h) (e : h =ᵐ[μ] k) : AEBounded μ k := by obtain ⟨m1, K1, b1⟩ := h1; refine ⟨m1.congr e, K1, ?_⟩; filter_upwards [b1, e] with a x y; rwa [← y]
theorem AEBounded.exists_common_bound {h k : α → ℝ} (h1 : AEBounded μ h) (h2 : AEBounded μ k) : ∃ M : ℝ, (∀ᵐ a ∂μ, |h a| ≤ M) ∧ ∀ᵐ a ∂μ, |k a| ≤ M := by
  obtain ⟨_, K1, b1⟩ := h1
  exact match h2 with | ⟨_, K2, b2⟩ => ⟨max K1 K2, b1.mono fun a x => x.trans (le_max_left _ _), b2.mono fun a x => x.trans (le_max_right _ _)⟩
end YangMills.Construction.ClusterExpansionOfAStep  end  section  section  open MeasureTheory  noncomputable section  namespace YangMills.Construction.ColdStepAtMirrorFrames  variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ}
def gibbsMean (μ : Measure Ω) (A H : Ω → ℝ) : ℝ := (∫ ω, H ω * Real.exp (- A ω) ∂μ) / ∫ ω, Real.exp (- A ω) ∂μ
structure IsDominatedSmoothFamily (μ : Measure Ω) (n : ℕ) (B : Set (Fin k → ℝ)) (K : ℝ) (G : (Fin k → ℝ) → Ω → ℝ) : Prop where
  aestronglyMeasurable : ∀ τ ∈ B, AEStronglyMeasurable (G τ) μ
  contDiffOn : ∀ᵐ ω ∂μ, ContDiffOn ℝ n (fun τ => G τ ω) B
  norm_iteratedFDeriv_le : ∀ᵐ ω ∂μ, ∀ j, j ≤ n → ∀ τ ∈ B, ‖iteratedFDeriv ℝ j (fun τ => G τ ω) τ‖ ≤ K
def paramIteratedDeriv {j : ℕ} (G : (Fin k → ℝ) → Ω → ℝ) (v : Fin j → Fin k → ℝ) : (Fin k → ℝ) → Ω → ℝ := fun τ ω => iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v
end YangMills.Construction.ColdStepAtMirrorFrames  namespace YangMills.Construction.TiltedMeans  variable {Ω : Type} [MeasurableSpace Ω]
def tiltedMean (ν μ : Measure Ω) (A f : Ω → ℝ) : ℝ := (∫ ω, f ω * Real.exp (- A ω) ∂ν) / ∫ ω, Real.exp (- A ω) ∂μ
end YangMills.Construction.TiltedMeans  end  end  open MeasureTheory Filter Topology Set  namespace YangMills.Construction.ColdStepAtMirrorFrames.GibbsMeanDerivatives  variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ}  section  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem aestronglyMeasurable_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) {B : Set E} (hB : IsOpen B) (G : E → Ω → F) (hm : ∀ τ ∈ B, AEStronglyMeasurable (G τ) μ) {τ : E} (hτ : τ ∈ B) (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ (fun τ' => G τ' ω) τ) : AEStronglyMeasurable (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ) μ := by
  have dir (e : E) : AEStronglyMeasurable (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ e) μ := by
    classical
    have ht : Tendsto (fun t : ℝ => τ + t • e) (𝓝[≠] 0) (𝓝 τ) := (by simpa using ((show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).smul_const e).const_add τ); refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ)) (f := fun t ω => if τ + t • e ∈ B then t⁻¹ • (G (τ + t • e) ω - G τ ω) else 0) ?_ ?_
    · intro t; by_cases h : τ + t • e ∈ B
      · { simp only [if_pos h]; exact ((hm _ h).sub (hm τ hτ)).const_smul _ }; · { simp only [if_neg h]; exact aestronglyMeasurable_const }
    · filter_upwards [hd] with ω hω; refine (hω.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero.congr' ?_; filter_upwards [ht.eventually (hB.mem_nhds hτ)] with t h using (if_pos h).symm
  let b := Module.finBasis ℝ E; let c := fun i => LinearMap.toContinuousLinearMap (b.coord i); have rep (L : E →L[ℝ] F) : L = ∑ i, (c i).smulRight (L (b i)) := by ext x; rw [_root_.sum_apply]; simpa only [map_sum, map_smul] using! (congrArg L (b.sum_repr x)).symm
  rw [show (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ) = fun ω => ∑ i, (c i).smulRight (fderiv ℝ (fun τ' => G τ' ω) τ (b i)) from funext fun _ => rep _]; exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (c i)).continuous.comp_aestronglyMeasurable (dir (b i))
theorem contDiffOn_integral_of_integrable_bound (μ : Measure Ω) {B : Set E} (hB : IsOpen B) (K : Ω → ℝ) (hK : Integrable K μ) (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : E → Ω → F), (∀ τ ∈ B, AEStronglyMeasurable (G τ) μ) → (∀ᵐ ω ∂μ, ContDiffOn ℝ n (fun τ => G τ ω) B) → (∀ᵐ ω ∂μ, ∀ j, j ≤ n → ∀ τ ∈ B, ‖iteratedFDeriv ℝ j (fun τ => G τ ω) τ‖ ≤ K ω) → ContDiffOn ℝ n (fun τ => ∫ ω, G τ ω ∂μ) B ∧ ∀ τ ∈ B, ∀ j, j ≤ n → ∀ v : Fin j → E, Integrable (fun ω => iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v) μ ∧ iteratedFDeriv ℝ j (fun τ => ∫ ω, G τ ω ∂μ) τ v = ∫ ω, iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v ∂μ := by
  intro F _ _ _ G hm hs hb; let p := fun τ ω => ftaylorSeries ℝ (fun τ' => G τ' ω) τ
  have ht : ∀ᵐ ω ∂μ, HasFTaylorSeriesUpToOn n (G · ω) (p · ω) B := by filter_upwards [hs] with ω hω; exact (hω.ftaylorSeriesWithin hB.uniqueDiffOn).congr_series fun j _ τ hτ => iteratedFDerivWithin_of_isOpen j hB hτ
  -- Only measurability needs induction. Mathlib integrates all Taylor
  -- coefficients at once, with the same bound at every order.
  have hmeas (j : ℕ) (hj : j ≤ n) (τ) (hτ : τ ∈ B) : AEStronglyMeasurable (p τ · j) μ := by
    induction j generalizing τ with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable (hm τ hτ)
    | succ j ih => have hd := aestronglyMeasurable_fderiv μ hB (fun x ω => p x ω j) (ih (by omega)) hτ (by filter_upwards [ht] with ω hω using ((hω.fderivWithin j (by exact_mod_cast Nat.lt_of_succ_le hj) τ hτ).hasFDerivAt (hB.mem_nhds hτ)).differentiableAt); exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.continuous.comp_aestronglyMeasurable hd
  have hi := hasFTaylorSeriesUpToOn_integral_of_le_bound (p := p) (F := G) (bound := fun _ => K) hB (fun τ hτ j hj => hmeas j (by exact_mod_cast hj) τ hτ) (hb.mono fun ω hω τ hτ j hj => hω j (by exact_mod_cast hj) τ hτ) (fun _ _ => hK) ht; refine ⟨by simpa using (hi.of_le (show ((n : ℕ∞) : WithTop ℕ∞) ≤ n by simp)).contDiffOn, @fun τ hτ j hj v => ?_⟩
  have hint : Integrable (p τ · j) μ := hK.mono' (hmeas j hj τ hτ) (hb.mono fun ω hω => hω j hj τ hτ)
  refine ⟨(ContinuousMultilinearMap.apply ℝ _ F v).integrable_comp hint, ?_⟩; have he := hi.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by exact_mod_cast hj) hB.uniqueDiffOn hτ; rw [iteratedFDerivWithin_of_isOpen j hB hτ] at he; rw [← he]; exact ContinuousMultilinearMap.integral_apply hint v
end  variable {μ : Measure Ω} {B : Set (Fin k → ℝ)}
-- Dominated
theorem dominated_mul (hB : IsOpen B) {G₁ G₂ : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K₁ K₂ : ℝ} (hK₁ : IsDominatedSmoothFamily μ n B K₁ G₁) (hK₂ : IsDominatedSmoothFamily μ n B K₂ G₂) : ∃ K, IsDominatedSmoothFamily μ n B K (fun τ ω => G₁ τ ω * G₂ τ ω) := by
  refine ⟨(2 : ℝ) ^ n * (|K₁| * |K₂|), fun τ hτ => (hK₁.aestronglyMeasurable τ hτ).mul (hK₂.aestronglyMeasurable τ hτ), (by filter_upwards [hK₁.contDiffOn, hK₂.contDiffOn] with ω a b using a.mul b), ?_⟩
  · filter_upwards [hK₁.contDiffOn, hK₂.contDiffOn, hK₁.norm_iteratedFDeriv_le, hK₂.norm_iteratedFDeriv_le] with ω a b c d j hj τ hτ
    have h := FiniteProductEstimates.iteratedFDerivWithin_mul_le_pow_add a b hB.uniqueDiffOn hτ (n := j) (by exact_mod_cast hj) (p := 1) (q := 1) (F := |K₁|) (G := |K₂|)
      (fun i hi => by simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen i hB hτ] using (c i (hi.trans hj) τ hτ).trans (le_abs_self K₁))
      (fun i hi => by simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen i hB hτ] using (d i (hi.trans hj) τ hτ).trans (le_abs_self K₂))
    rw [iteratedFDerivWithin_of_isOpen j hB hτ, one_add_one_eq_two] at h; exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
theorem dominated_exp_neg (hB : IsOpen B) {A : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K : ℝ} (hK : IsDominatedSmoothFamily μ n B K A) : ∃ M, IsDominatedSmoothFamily μ n B M (fun τ ω => Real.exp (- A τ ω)) := by
  set D : ℝ := max 1 K with hD; refine ⟨(n.factorial : ℝ) * Real.exp K * D ^ n + ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ) * Real.exp K * D ^ j, ?_, ?_, ?_⟩
  · { exact @fun τ hτ => Real.continuous_exp.comp_aestronglyMeasurable (hK.aestronglyMeasurable τ hτ).neg }; · { exact Filter.Eventually.mono hK.contDiffOn fun ω a => a.neg.exp }; · { filter_upwards [hK.contDiffOn, hK.norm_iteratedFDeriv_le] with ω a b j hj τ hτ; have h0 : |A τ ω| ≤ K := (by simpa [norm_iteratedFDeriv_zero] using b 0 (by omega) τ hτ); have hDeriv (i) (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i (fun t => - A t ω) τ‖ ≤ D ^ i := (by have he : iteratedFDeriv ℝ i (fun t => - A t ω) τ = - iteratedFDeriv ℝ i (fun t => A t ω) τ := iteratedFDeriv_neg_apply (𝕜 := ℝ) (f := fun t => A t ω); rw [he, norm_neg]; exact ((b i (hij.trans hj) τ hτ).trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left 1 K) (by omega))); have hle := ExponentialCompositionBounds.norm_iteratedFDeriv_exp_comp_le hB a.neg (by exact_mod_cast hj) hτ (Real.exp_le_exp.2 ((neg_le_abs _).trans h0)) hDeriv; have hnn (i) : 0 ≤ (i.factorial : ℝ) * Real.exp K * D ^ i := (by positivity); refine hle.trans (le_trans ?_ (le_add_of_nonneg_left (hnn n))); exact Finset.single_le_sum (f := fun j => (j.factorial : ℝ) * Real.exp K * D ^ j) (a := j) (fun i _ => hnn i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) }
-- Means
theorem memLp_top_paramIteratedDeriv [IsFiniteMeasure μ] (hB : IsOpen B) {G : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K : ℝ} (hG : IsDominatedSmoothFamily μ n B K G) {τ : Fin k → ℝ} (hτ : τ ∈ B) {j : ℕ} (hj : j ≤ n) (v : Fin j → Fin k → ℝ) : MemLp (paramIteratedDeriv G v τ) ⊤ μ := by
  obtain ⟨_, f⟩ := contDiffOn_integral_of_integrable_bound μ hB (fun _ => K) (integrable_const K) n ℝ G
    hG.aestronglyMeasurable hG.contDiffOn hG.norm_iteratedFDeriv_le
  refine memLp_top_of_bound (f τ hτ j hj v).1.aestronglyMeasurable (K * ∏ l, ‖v l‖) ?_; filter_upwards [hG.norm_iteratedFDeriv_le] with ω a; exact ((iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a j hj τ hτ) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
end YangMills.Construction.ColdStepAtMirrorFrames.GibbsMeanDerivatives  end  namespace YangMills.Construction.RightLimits
/-- A lower bound on an open real half-line persists at its endpoint by right continuity. -/ theorem le_at_endpoint {α : Type*} [TopologicalSpace α] [Preorder α] [OrderClosedTopology α] {p : ℝ} {b : α} {f : ℝ → α} (h : ∀ t, p < t → b ≤ f t) (hf : ContinuousWithinAt f (Set.Ioi p) p) : b ≤ f p := ContinuousWithinAt.closure_le (f := fun _ => b) (by simp [closure_Ioi]) continuousWithinAt_const hf h
end YangMills.Construction.RightLimits  section  open Filter Metric Set  open scoped Topology  namespace YangMills.Construction.CauchyEstimates  variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
private theorem le_div_pow_of_forall_lt {a b R : ℝ} (n : ℕ) (hR : 0 < R) (h : ∀ r, 0 < r → r < R → a ≤ b / r ^ n) : a ≤ b / R ^ n := by have ht : ContinuousAt (fun r : ℝ => b / r ^ n) R := continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hR.ne'); have hlim : Tendsto (fun r : ℝ => b / r ^ n) (𝓝[<] R) (𝓝 (b / R ^ n)) := ht.tendsto.mono_left nhdsWithin_le_nhds; apply ge_of_tendsto hlim; filter_upwards [Ioo_mem_nhdsLT hR] with r hr using h r hr.1 hr.2
theorem norm_deriv_le_ball {f : ℂ → F} {c : ℂ} {M R : ℝ} (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) : ‖deriv f c‖ ≤ M / R := by simpa using (show ‖deriv f c‖ ≤ M / R ^ 1 from by apply le_div_pow_of_forall_lt 1 hR; intro r hr h; simpa only [pow_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hd.diffContOnCl_ball (closedBall_subset_ball h)) (fun z hz => hM z (closedBall_subset_ball h (sphere_subset_closedBall hz))))
theorem hasDerivAt_affineLine {g : E → F} {x v : E} {z : ℂ} (hg : DifferentiableAt ℂ g (x + z • v)) : HasDerivAt (fun t : ℂ => g (x + t • v)) (fderiv ℂ g (x + z • v) v) z := hg.hasFDerivAt.comp_hasDerivAt z (by simpa using ((hasDerivAt_id z).smul_const v).const_add x)
theorem norm_fderiv_apply_le_of_affineLine {g : E → F} {x v : E} {M r : ℝ} (hr : 0 < r) (hg : ∀ z : ℂ, ‖z‖ < r → DifferentiableAt ℂ g (x + z • v)) (hM : ∀ z : ℂ, ‖z‖ < r → ‖g (x + z • v)‖ ≤ M) : ‖fderiv ℂ g x v‖ ≤ M / r := by simpa only [(hasDerivAt_affineLine (hg 0 (by simpa using hr))).deriv, zero_smul, add_zero] using (norm_deriv_le_ball (f := fun z : ℂ => g (x + z • v)) (c := 0) hr (fun z hz => (hasDerivAt_affineLine (hg z (mem_ball_zero_iff.mp hz))).differentiableAt.differentiableWithinAt) (fun z hz => hM z (mem_ball_zero_iff.mp hz)))
/-- Restriction to the complex line in direction v gives the sharp directional estimate. -/ theorem norm_fderiv_apply_le_ball {g : E → F} {x : E} {M r : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball x r)) (hM : ∀ y ∈ ball x r, ‖g y‖ ≤ M) (v : E) : ‖fderiv ℂ g x v‖ ≤ M / r * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv; have hin (z : ℂ) (hz : ‖z‖ < r / ‖v‖) : x + z • v ∈ ball x r := (by simpa [mem_ball, dist_eq_norm, norm_smul] using (lt_div_iff₀ hv').mp hz); simpa [div_div_eq_mul_div, div_mul_eq_mul_div] using (norm_fderiv_apply_le_of_affineLine (x := x) (v := v) (div_pos hr hv') (fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds (hin z hz))) (fun z hz => hM _ (hin z hz)))
end YangMills.Construction.CauchyEstimates  end  section  open YangMills.Construction.CauchyEstimates  noncomputable section  open Metric  namespace YangMills.Construction.Analytic
def cauchyHalvingConstant : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 ^ (k + 1) * cauchyHalvingConstant k
theorem cauchyHalvingConstant_pos (k : ℕ) : 0 < cauchyHalvingConstant k := by
  induction k with
  | zero => simp [cauchyHalvingConstant]
  | succ k ih => simp only [cauchyHalvingConstant]; positivity
section Complex  variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E]
private theorem norm_iteratedFDeriv_le_of_norm_le_on_ball [CompleteSpace E] (k : ℕ) {z : X} {g : X → E} {ρ M : ℝ} (hρ : 0 < ρ) (hg : AnalyticOnNhd ℂ g (ball z ρ)) (hM : ∀ x ∈ ball z ρ, ‖g x‖ ≤ M) : ‖iteratedFDeriv ℂ k g z‖ ≤ cauchyHalvingConstant k * M / ρ ^ k := by
  induction k generalizing E ρ M with
  | zero => simpa [cauchyHalvingConstant] using hM z (mem_ball_self hρ)
  | succ k ih =>
    have hm := (norm_nonneg _).trans (hM z (mem_ball_self hρ)); have h₁ : ∀ y ∈ ball z (ρ / 2), ‖fderiv ℂ g y‖ ≤ M / (ρ / 2) := fun y hy => by have hin : ball y (ρ / 2) ⊆ ball z ρ := ball_subset_ball' (by linarith [mem_ball.mp hy]); exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_fderiv_apply_le_ball (half_pos hρ) (hg.differentiableOn.mono hin) fun x hx => hM x (hin hx))
    rw [← norm_iteratedFDeriv_fderiv]; exact (ih (half_pos hρ) (hg.fderiv.mono (ball_subset_ball (by linarith))) h₁).trans (le_of_eq (by rw [cauchyHalvingConstant, div_pow]; field_simp; ring))
end Complex
theorem iteratedFDeriv_comp_linear_zero {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] {m : ℕ} {f : Y → Z} (L : X →L[𝕜] Y) (hf : ContDiffAt 𝕜 m f 0) (v : Fin m → X) : iteratedFDeriv 𝕜 m (f ∘ L) 0 v = iteratedFDeriv 𝕜 m f 0 (L ∘ v) := by obtain ⟨u, hu, hx, h⟩ := hf.contDiffOn' le_rfl (by simp); simp at h; have hu' := hu.preimage L.continuous; have h0 : (0 : X) ∈ L ⁻¹' u := (by simpa using hx); rw [← iteratedFDerivWithin_of_isOpen m hu' h0, L.iteratedFDerivWithin_comp_right h hu.uniqueDiffOn hu'.uniqueDiffOn h0 le_rfl, map_zero, iteratedFDerivWithin_of_isOpen m hu hx]; rfl
-- Real
variable {ι : Type} [Fintype ι] {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
def complexifyCLM : (ι → ℝ) →L[ℝ] (ι → ℂ) := ContinuousLinearMap.pi fun l => Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
theorem complexifyCLM_apply (t : ι → ℝ) (l : ι) : complexifyCLM t l = (t l : ℂ) := rfl
theorem norm_complexifyCLM (t : ι → ℝ) : ‖complexifyCLM t‖ = ‖t‖ := by exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => (by simpa only [complexifyCLM_apply, Complex.norm_real] using norm_le_pi_norm t l)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => (by have := norm_le_pi_norm (complexifyCLM t) l; rwa [complexifyCLM_apply, Complex.norm_real] at this))
structure IsBoundedHolomorphicExtension (J : E' →L[ℝ] E) (f : (ι → ℝ) → E') (g : (ι → ℂ) → E) (ρ M : ℝ) : Prop where
  radius_pos : 0 < ρ
  analyticOnNhd : AnalyticOnNhd ℂ g (ball 0 ρ)
  norm_le : ∀ x ∈ ball (0 : ι → ℂ) ρ, ‖g x‖ ≤ M
  agrees_real : ∀ t : ι → ℝ, ‖t‖ < ρ → J (f t) = g (complexifyCLM t)
variable {J : E' →L[ℝ] E} {f : (ι → ℝ) → E'} {g : (ι → ℂ) → E} {ρ M : ℝ}
theorem IsBoundedHolomorphicExtension.eventuallyEq_comp (h : IsBoundedHolomorphicExtension J f g ρ M) : (J ∘ f) =ᶠ[nhds 0] g ∘ complexifyCLM := by exact Filter.Eventually.mono (ball_mem_nhds _ h.radius_pos : ball (0 : ι → ℝ) ρ ∈ nhds (0 : ι → ℝ)) fun t ht => h.agrees_real t (by simpa using ht)
theorem IsBoundedHolomorphicExtension.analyticAt_comp_complexify (h : IsBoundedHolomorphicExtension J f g ρ M) : AnalyticAt ℝ (g ∘ complexifyCLM) 0 := by have h0 : complexifyCLM (0 : ι → ℝ) ∈ ball (0 : ι → ℂ) ρ := (by simpa [map_zero] using h.radius_pos); exact (show AnalyticAt ℝ g (complexifyCLM (0 : ι → ℝ)) from (h.analyticOnNhd _ h0).restrictScalars).comp ((complexifyCLM (ι := ι)).analyticAt 0)
theorem IsBoundedHolomorphicExtension.analyticAt_of_leftInverse (h : IsBoundedHolomorphicExtension J f g ρ M) (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) : AnalyticAt ℝ f 0 := ((P.analyticAt _).comp h.analyticAt_comp_complexify).congr (by filter_upwards [h.eventuallyEq_comp] with t ht using (congrArg P ht).symm.trans (hP _))
theorem IsBoundedHolomorphicExtension.iteratedFDeriv_basis {m : ℕ} {f : (Fin m → ℝ) → E'} {g : (Fin m → ℂ) → E} (h : IsBoundedHolomorphicExtension J f g ρ M) (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) : J (iteratedFDeriv ℝ m f 0 (fun l => Pi.single l 1)) = iteratedFDeriv ℂ m g 0 (fun l => Pi.single l 1) := by have hf : ContDiffAt ℝ m f 0 := (h.analyticAt_of_leftInverse P hP).contDiffAt; have hgC : ContDiffAt ℂ m g 0 := (h.analyticOnNhd 0 (show (0 : Fin m → ℂ) ∈ ball (0 : Fin m → ℂ) ρ by simpa using h.radius_pos)).contDiffAt; have e2 := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) h.eventuallyEq_comp m).self_of_nhds; refine (congrArg (fun A => A (fun l => Pi.single l 1)) (J.iteratedFDeriv_comp_left hf (i := m) le_rfl)).symm.trans ?_; rw [e2, iteratedFDeriv_comp_linear_zero complexifyCLM (hgC.restrict_scalars ℝ), ← hgC.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]; refine congrArg (iteratedFDeriv ℂ m g 0) ?_; funext l i; open Classical in exact if he : i = l then (by simp [complexifyCLM_apply, he]) else (by simp [complexifyCLM_apply, Pi.single_eq_of_ne he])
theorem IsBoundedHolomorphicExtension.norm_iteratedFDeriv_basis_le {m : ℕ} {f : (Fin m → ℝ) → E'} {g : (Fin m → ℂ) → E} (h : IsBoundedHolomorphicExtension J f g ρ M) (P : E →L[ℝ] E') (hP : ∀ a, P (J a) = a) (hJ : ∀ a, ‖J a‖ = ‖a‖) : ‖iteratedFDeriv ℝ m f 0 (fun l => Pi.single l 1)‖ ≤ cauchyHalvingConstant m * M / ρ ^ m := by rw [← hJ, h.iteratedFDeriv_basis P hP]; simpa [Pi.norm_single] using ContinuousMultilinearMap.le_of_opNorm_le (norm_iteratedFDeriv_le_of_norm_le_on_ball m h.radius_pos h.analyticOnNhd h.norm_le) (fun l => Pi.single l 1)
end YangMills.Construction.Analytic  end  end  section  open scoped Classical  namespace YangMills.Construction.Calculus  open Filter Topology Asymptotics  variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem taylor_two_of_deriv {k k' : ℝ → E} {c : E} (hk : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt k (k' t) t)
    (hc : HasDerivAt k' c 0) : (fun t : ℝ => k t - t • k' 0 - (t ^ 2 / 2) • c - k 0) =o[𝓝 0] fun t : ℝ => t ^ 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hk; have hmem : (0 : ℝ) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ; have hn := Metric.isOpen_ball.nhdsWithin_eq hmem; have hder (t) (ht : t ∈ Metric.ball (0 : ℝ) δ) : HasDerivAt (fun t : ℝ => k t - t • k' 0 - (t ^ 2 / 2) • c) (k' t - k' 0 - t • c) t := (by have h1 : HasDerivAt (fun s : ℝ => s • k' 0) (k' 0) t := (by simpa using (hasDerivAt_id t).smul_const (k' 0)); exact ((hball t ht).sub h1).sub ((show HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t by simpa using (hasDerivAt_pow 2 t).div_const 2).smul_const c)); have hsmall : (fun t : ℝ => k' t - k' 0 - t • c) =o[𝓝[Metric.ball (0 : ℝ) δ] 0] fun t => (t - 0) ^ 1 := (by simpa [hn] using hasDerivAt_iff_isLittleO.1 hc); simpa [hn] using (convex_ball (0 : ℝ) δ).isLittleO_pow_succ_real hmem (fun t ht => (hder t ht).hasDerivWithinAt) hsmall
theorem tendsto_div_sq_of_deriv_zero {g g' : ℝ → ℝ} {c : ℝ} (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t) (hc : HasDerivAt g' c 0) (h0 : g 0 = 0) (h1 : g' 0 = 0) :
    Tendsto (fun t => g t / t ^ 2) (𝓝[≠] 0) (𝓝 (c / 2)) := by
  have h := (taylor_two_of_deriv hg hc).tendsto_div_nhds_zero; have hl := (h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).add (tendsto_const_nhds (x := c / 2)); rw [zero_add] at hl; refine hl.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t ht; have ht0 : t ≠ 0 := ht
  dsimp; simp only [h0, h1, smul_zero, sub_zero, smul_eq_mul]
  field_simp [ht0] <;> ring
theorem hasDerivAt_fderiv_apply_smul_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : E → F} (hr : ContDiffAt ℝ 2 r 0) (e f : E) : HasDerivAt (fun s : ℝ => fderiv ℝ r (s • e) f) (fderiv ℝ (fderiv ℝ r) 0 e f) 0 := by simpa using (LineCalculus.hasDerivAt_fderiv_apply_along_line (d := e) (e := f) hr)
theorem tendsto_smul_line_zero (v : E) : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by simpa using (show Continuous fun t : ℝ => t • v by fun_prop).tendsto 0
theorem hasDerivAt_iterated_directional {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiffAt ℝ 2 φ 0) (a b : E) : HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => φ (s • a + t • b)) 0) (fderiv ℝ (fderiv ℝ φ) 0 a b) 0 := by refine (hasDerivAt_fderiv_apply_smul_line hφ a b).congr_of_eventuallyEq ?_; filter_upwards [(tendsto_smul_line_zero a).eventually (LineCalculus.eventually_differentiable hφ)] with s hs using (LineCalculus.hasDerivAt_comp_add_smul_zero (d := b) hs).deriv
theorem tendsto_one_sub_cos_mul_div_sq (w : ℝ) : Tendsto (fun t : ℝ => (1 - Real.cos (t * w)) / t ^ 2) (𝓝[≠] 0) (𝓝 (w ^ 2 / 2)) := tendsto_div_sq_of_deriv_zero (g := fun t => 1 - Real.cos (t * w)) (g' := fun t => Real.sin (t * w) * w) (Eventually.of_forall fun t => (by simpa using (((hasDerivAt_id' t).mul_const w).cos.const_sub 1))) (by simpa [sq] using (((hasDerivAt_id' (0 : ℝ)).mul_const w).sin.mul_const w)) (by simp) (by simp)
theorem second_deriv_nonneg_of_local_min {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hm : IsLocalMin f 0) : 0 ≤ deriv (deriv f) 0 := by
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f t - f 0) (deriv f t) t := (LineCalculus.eventually_differentiable hf).mono fun t ht => ht.hasDerivAt.sub_const (f 0)
  have hl := tendsto_div_sq_of_deriv_zero hd ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt (sub_self (f 0)) hm.deriv_eq_zero
  linarith [(show 0 ≤ deriv (deriv f) 0 / 2 from ge_of_tendsto hl (((show ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t from hm).filter_mono nhdsWithin_le_nhds).mono fun t ht => div_nonneg (sub_nonneg.mpr ht) (sq_nonneg t)))]
end YangMills.Construction.Calculus  namespace YangMills.Construction.Analytic  open Filter Topology Metric  variable {k : ℕ}
theorem sum_norm_add_smul_single_le (ζ : Fin k → ℂ) (i : Fin k) (τ : ℂ) : ∑ l, ‖(ζ + τ • (Pi.single i 1 : Fin k → ℂ)) l‖ ≤ ∑ l, ‖ζ l‖ + ‖τ‖ := by rw [← Pi.single_smul', smul_eq_mul, mul_one]; exact (Finset.sum_le_sum (s := Finset.univ) (fun l _ => norm_add_le (ζ l) ((Pi.single i τ : Fin k → ℂ) l))).trans_eq (by simp [Finset.sum_add_distrib, Pi.single_apply, apply_ite (fun x : ℂ => ‖x‖)])
private theorem mixedDerivative_bound {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} (w : Fin m → Fin k) {g : (Fin k → ℂ) → ℂ} {r M : ℝ} (hr : m * ρ < r) (ha : ∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → AnalyticAt ℂ g z) (hb : ∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → ‖g z‖ ≤ M) : ‖iteratedFDeriv ℂ m g 0 (fun l => Pi.single (w l) 1)‖ ≤ M / ρ ^ m := by
  induction m generalizing g r M with
  | zero => simpa using hb 0 (by simpa using hr)
  | succ m ih => push_cast at hr; let i := w (Fin.last m); let e : Fin k → ℂ := Pi.single i 1; let L := ContinuousLinearMap.apply ℂ ℂ e; have ha' (z : Fin k → ℂ) (hz : ∑ l, ‖z l‖ < r - ρ) : AnalyticAt ℂ (L ∘ fderiv ℂ g) z := (L.analyticAt _).comp (ha z (by linarith)).fderiv; have hb' (z : Fin k → ℂ) (hz : ∑ l, ‖z l‖ < r - ρ) : ‖(L ∘ fderiv ℂ g) z‖ ≤ M / ρ := (by have hin (t : ℂ) (ht : ‖t‖ < ρ) : ∑ l, ‖(z + t • e) l‖ < r := (sum_norm_add_smul_single_le z i t).trans_lt (by linarith); exact CauchyEstimates.norm_fderiv_apply_le_of_affineLine (v := e) (x := z) hρ (fun t ht => (ha _ (hin t ht)).differentiableAt) (fun t ht => hb _ (hin t ht))); have h := ih (Fin.init w) (by nlinarith) ha' hb'; have h₀ : ContDiffAt ℂ m (fderiv ℂ g) 0 := (ha 0 (by simp; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hρ.le])).fderiv.contDiffAt; rw [L.iteratedFDeriv_comp_left h₀ le_rfl] at h; rw [iteratedFDeriv_succ_apply_right]; exact h.trans (le_of_eq (by rw [pow_succ]; field_simp))
theorem sum_norm_update_zero_le (ζ : Fin k → ℂ) (i : Fin k) : ∑ l, ‖Function.update ζ i 0 l‖ ≤ ∑ l, ‖ζ l‖ := Finset.sum_le_sum fun l _ => by by_cases hl : l = i <;> simp [hl]
def CauchyMixedDerivativeDifferenceProperty : Prop := ∀ (k m : ℕ) (w : Fin m → Fin k) (i₀ : Fin m) (g : (Fin k → ℂ) → ℂ) (h : (Fin k → ℝ) → ℝ) (r M : ℝ), 0 < r → (∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → AnalyticAt ℂ g z) → (∀ᶠ x in nhds (0 : Fin k → ℝ), g (fun l => (x l : ℂ)) = (h x : ℂ)) → (∀ z : Fin k → ℂ, ∑ l, ‖z l‖ < r → ‖g z - g (Function.update z (w i₀) 0)‖ ≤ M) → |iteratedFDeriv ℝ m h 0 (fun l => Pi.single (w l) 1)| ≤ M * (((m : ℝ) + 1) / r) ^ m
theorem cauchyMixedDerivativeDifferenceProperty_holds : CauchyMixedDerivativeDifferenceProperty := fun k m w i₀ g h r M hr han hre hb => by
  let i := w i₀; let π : (Fin k → ℂ) →L[ℂ] (Fin k → ℂ) := ContinuousLinearMap.pi fun l => if l = i then 0 else ContinuousLinearMap.proj l
  have hπ (z) : π z = Function.update z i 0 := funext fun l => by by_cases hl : l = i <;> simp [π, hl]
  let v : Fin m → Fin k → ℂ := fun l => Pi.single (w l) 1; have hg : ContDiffAt ℂ m g 0 := (han 0 (by simpa using hr)).contDiffAt
  have hz : (π ∘ v) i₀ = 0 := funext fun l => by by_cases hl : l = i <;> simp [Function.comp_apply, hπ, v, hl, ← show i = w i₀ from rfl]
  let G := g - g ∘ π; have hG : iteratedFDeriv ℂ m G 0 v = iteratedFDeriv ℂ m g 0 v := (by rw [show G = g - g ∘ π from rfl, iteratedFDeriv_sub_apply hg ((show ContDiffAt ℂ m g (π 0) by simpa using hg).comp 0 π.contDiff.contDiffAt), ContinuousMultilinearMap.sub_apply, iteratedFDeriv_comp_linear_zero π hg, ContinuousMultilinearMap.map_coord_zero _ i₀ hz, sub_zero]); have hreal : h =ᶠ[𝓝 0] Complex.reCLM ∘ (g ∘ complexifyCLM) := (by filter_upwards [hre] with x hx; change h x = (g (fun l => (x l : ℂ))).re; rw [hx, Complex.ofReal_re]); have hcd : ContDiffAt ℝ m (g ∘ complexifyCLM) (0 : Fin k → ℝ) := (by exact ContDiffAt.comp _ (by simpa only [map_zero] using hg.restrict_scalars ℝ) ((complexifyCLM (ι := Fin k)).contDiff.contDiffAt)); have heq : iteratedFDeriv ℝ m h 0 (fun l => Pi.single (w l) 1) = (iteratedFDeriv ℂ m g 0 v).re := by rw [(hreal.iteratedFDeriv ℝ m).self_of_nhds, Complex.reCLM.iteratedFDeriv_comp_left hcd le_rfl]; change (iteratedFDeriv ℝ m (g ∘ complexifyCLM) 0 (fun l => Pi.single (w l) 1)).re = _; rw [iteratedFDeriv_comp_linear_zero complexifyCLM (hg.restrict_scalars ℝ), ← hg.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]; refine congrArg (fun u => (iteratedFDeriv ℂ m g 0 u).re) ?_; funext l j; by_cases hj : j = w l <;> simp [complexifyCLM_apply, v, hj]
  let ρ := r / ((m : ℝ) + 1); have hρ : 0 < ρ := (by positivity); rw [heq, ← hG]; refine (Complex.abs_re_le_norm _).trans ?_
  have hbound := mixedDerivative_bound hρ w (g := G) (M := M) (r := r) (by unfold ρ; field_simp; linarith)
    (fun z hz => (han z hz).sub ((han (π z) (by rw [hπ]; exact (sum_norm_update_zero_le z i).trans_lt hz)).comp
      (π.analyticAt z))) (fun z hz => by simpa [G, hπ, i] using hb z hz)
  unfold ρ at hbound; rwa [div_eq_mul_inv, ← inv_pow, inv_div] at hbound
end YangMills.Construction.Analytic  end  namespace YangMills.Construction
theorem MomentMethod.sum_basis_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι] (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (u w : ι → ℝ) : ∑ i, ∑ j, u i * B (Pi.single i 1) (Pi.single j 1) * w j = B u w := by
  have hexp (u : ι → ℝ) : u = ∑ i, u i • (Pi.single i (1 : ℝ) : ι → ℝ) := funext fun x => by simp [Finset.sum_apply, Pi.single_apply]
  exact Eq.trans (b := B (∑ i, u i • (Pi.single i (1 : ℝ) : ι → ℝ)) (∑ i, w i • (Pi.single i (1 : ℝ) : ι → ℝ))) (by simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_comm, mul_left_comm]) (by rw [← hexp u, ← hexp w])
namespace SecondOrder  variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
noncomputable def hessianAtZero (f : E → ℝ) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) 0
theorem hessianAtZero_comm {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p q : E) : hessianAtZero f p q = hessianAtZero f q p := (hf.isSymmSndFDerivAt (by simp)).eq p q
theorem hessianAtZero_comp_clm {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (ι : E' →L[ℝ] E) (u v : E') : hessianAtZero (fun x => f (ι x)) u v = hessianAtZero f (ι u) (ι v) := by simpa [hessianAtZero, Function.comp_def] using (LineCalculus.second_fderiv_comp_clm (g := f) ι (x := 0) (by simpa using hf) u v)
theorem contDiffAt_along_line {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : E) : ContDiffAt ℝ 2 (fun τ : ℝ => f (τ • p)) 0 := by exact (show ContDiffAt ℝ 2 f ((0 : ℝ) • p) by simpa using hf).comp (0 : ℝ) (by fun_prop)
theorem deriv_deriv_along_line {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p : E) : deriv (deriv fun τ : ℝ => f (τ • p)) 0 = hessianAtZero f p p := by simpa [hessianAtZero] using (LineCalculus.second_deriv_along_line (d := p) hf)
theorem deriv_deriv_along_curve {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hz : fderiv ℝ f 0 = 0) {γ : ℝ → E} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) : deriv (deriv fun τ => f (γ τ)) 0 = hessianAtZero f (deriv γ 0) (deriv γ 0) := by simpa [hessianAtZero, hz, Function.comp_def] using LineCalculus.second_deriv_comp_curve hf hγ h0
theorem mixed_deriv_eq_hessianAtZero {f : E → ℝ} (hf : ContDiffAt ℝ 2 f 0) (p q : E) : deriv (fun s : ℝ => deriv (fun s' : ℝ => f (s • p + s' • q)) 0) 0 = hessianAtZero f p q := (Calculus.hasDerivAt_iterated_directional hf p q).deriv
structure SecondJet (g : ℝ → ℝ) (v0 v1 v2 : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 g 0
  value : g 0 = v0
  firstDeriv : deriv g 0 = v1
  secondDeriv : deriv (deriv g) 0 = v2
theorem SecondJet.of_contDiffAt {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g 0) : SecondJet g (g 0) (deriv g 0) (deriv (deriv g) 0) := ⟨hg, rfl, rfl, rfl⟩
theorem SecondJet.add {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2) (H : SecondJet h b0 b1 b2) : SecondJet (fun τ => g τ + h τ) (a0 + b0) (a1 + b1) (a2 + b2) := by refine ⟨G.contDiffAt.add H.contDiffAt, by simp [G.value, H.value], ?_, ?_⟩; · { rw [deriv_fun_add (G.contDiffAt.differentiableAt (by norm_num)) (H.contDiffAt.differentiableAt (by norm_num)), G.firstDeriv, H.firstDeriv] }; · { simpa only [iteratedDeriv_succ, iteratedDeriv_zero, G.secondDeriv, H.secondDeriv] using iteratedDeriv_fun_add (n := 2) G.contDiffAt H.contDiffAt }
theorem SecondJet.mul {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2) (H : SecondJet h b0 b1 b2) : SecondJet (fun τ => g τ * h τ) (a0 * b0) (a1 * b0 + a0 * b1) (a2 * b0 + 2 * a1 * b1 + a0 * b2) := by refine ⟨G.contDiffAt.mul H.contDiffAt, by simp [G.value, H.value], ?_, ?_⟩; · { rw [deriv_fun_mul (G.contDiffAt.differentiableAt (by norm_num)) (H.contDiffAt.differentiableAt (by norm_num)), G.firstDeriv, H.firstDeriv, G.value, H.value] }; · { have h2 := iteratedDeriv_fun_mul (n := 2) G.contDiffAt H.contDiffAt; norm_num [Finset.sum_range_succ, iteratedDeriv_succ, G.value, H.value, G.firstDeriv, H.firstDeriv, G.secondDeriv, H.secondDeriv] at h2; rw [h2]; ring }
theorem SecondJet.const (c : ℝ) : SecondJet (fun _ => c) c 0 0 := ⟨contDiffAt_const, rfl, by simp, by simp [deriv_const']⟩
theorem SecondJet.const_mul {g : ℝ → ℝ} {a0 a1 a2 : ℝ} (c : ℝ) (G : SecondJet g a0 a1 a2) : SecondJet (fun τ => c * g τ) (c * a0) (c * a1) (c * a2) := by simpa using (SecondJet.const c).mul G
theorem SecondJet.sub {g h : ℝ → ℝ} {a0 a1 a2 b0 b1 b2 : ℝ} (G : SecondJet g a0 a1 a2) (H : SecondJet h b0 b1 b2) : SecondJet (fun τ => g τ - h τ) (a0 - b0) (a1 - b1) (a2 - b2) := by simpa only [neg_one_mul, sub_eq_add_neg] using G.add (H.const_mul (-1))
theorem SecondJet.sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {a0 a1 a2 : ι → ℝ} (G : ∀ i ∈ s, SecondJet (g i) (a0 i) (a1 i) (a2 i)) : SecondJet (fun τ => ∑ i ∈ s, g i τ) (∑ i ∈ s, a0 i) (∑ i ∈ s, a1 i) (∑ i ∈ s, a2 i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SecondJet.const 0
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (G i (Finset.mem_insert_self i s)).add (ih fun j hj => G j (Finset.mem_insert_of_mem hj))
theorem SecondJet.cos_mul (p : ℝ) : SecondJet (fun τ => Real.cos (τ * p)) 1 0 (-p ^ 2) := by
  have d : deriv (fun τ => Real.cos (τ * p)) = fun τ => -Real.sin (τ * p) * p := funext fun τ => by simp
  refine ⟨by fun_prop, by simp, by simp, ?_⟩; rw [d]; simp [sq]
theorem SecondJet.sin_mul (p : ℝ) : SecondJet (fun τ => Real.sin (τ * p)) 0 p 0 := by
  have d : deriv (fun τ => Real.sin (τ * p)) = fun τ => Real.cos (τ * p) * p := funext fun τ => by simp
  refine ⟨by fun_prop, by simp, by simp, ?_⟩; rw [d]; simp
theorem SecondJet.sqrt {N : ℝ → ℝ} {n2 : ℝ} (G : SecondJet N 1 0 n2) (hN : ∀ τ, 0 ≤ N τ) : SecondJet (fun τ => Real.sqrt (N τ)) 1 0 (n2 / 2) := by obtain ⟨hr, h0⟩ := G.contDiffAt.sqrt (by simp [G.value]), (show Real.sqrt (N 0) = 1 by rw [G.value, Real.sqrt_one]); have J := SecondJet.of_contDiffAt hr; have M := J.mul J; have e : (fun τ => Real.sqrt (N τ) * Real.sqrt (N τ)) = N := funext fun τ => Real.mul_self_sqrt (hN τ); rw [e] at M; have h1 := M.firstDeriv; rw [G.firstDeriv, h0] at h1; have d : deriv (fun τ => Real.sqrt (N τ)) 0 = 0 := (by linarith); refine ⟨hr, h0, d, ?_⟩; have h2 := M.secondDeriv; rw [G.secondDeriv, h0, d] at h2; linarith
theorem SecondJet.rotationFit {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (b : ℝ) (hw : ∑ k ∈ s, w k = 1) : SecondJet (fun τ => Real.sqrt ((∑ k ∈ s, w k * Real.cos (τ * p k)) ^ 2 + (∑ k ∈ s, w k * Real.sin (τ * p k)) ^ 2) - ((∑ k ∈ s, w k * Real.cos (τ * p k)) * Real.cos (τ * b) + (∑ k ∈ s, w k * Real.sin (τ * p k)) * Real.sin (τ * b))) 0 0 ((∑ k ∈ s, w k * p k - b) ^ 2) := by
  have C := SecondJet.sum s (g := fun k τ => w k * Real.cos (τ * p k)) (a0 := fun k => w k * 1) (a1 := fun k => w k * 0) (a2 := fun k => w k * (-p k ^ 2)) fun k _ => (SecondJet.cos_mul (p k)).const_mul (w k); have S := SecondJet.sum s (g := fun k τ => w k * Real.sin (τ * p k)) (a0 := fun k => w k * 0) (a1 := fun k => w k * p k) (a2 := fun k => w k * 0) fun k _ => (SecondJet.sin_mul (p k)).const_mul (w k); simp only [mul_one, mul_zero, Finset.sum_const_zero, hw] at C S; have N := (C.mul C).add (S.mul S); simp only [one_mul, zero_mul, mul_zero, mul_one, zero_add, add_zero] at N; have R := N.sqrt fun _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _); have P := (C.mul (SecondJet.cos_mul b)).add (S.mul (SecondJet.sin_mul b)); simp only [sq]
  convert R.sub P using 1 <;> ring
end SecondOrder  end YangMills.Construction  namespace YangMills.Construction.PieceScales
noncomputable def dyadicScale (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℤ))
end YangMills.Construction.PieceScales  section  open MeasureTheory  namespace YangMills.Construction.DensityMeans
noncomputable def weightedMean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (w Ψ H : Ω → ℝ) : ℝ := (∫ ω, H ω * (w ω * Real.exp (- Ψ ω)) ∂μ) / ∫ ω, w ω * Real.exp (- Ψ ω) ∂μ
noncomputable def segmentPoint {Ω : Type} (f₀ f₁ : Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ := v * f₁ ω + (1 - v) * f₀ ω
open Filter Topology  namespace Segment  variable {Ω : Type} [MeasurableSpace Ω] {S : Set Ω} {Ψ₀ Ψ₁ : Ω → ℝ} {M : ℝ}  section AffineExponential  variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {w f g : α → ℝ}
private lemma exp_tilt_le_of_abs_le (hf : ∀ᵐ a ∂μ, |f a| ≤ M) (hg : ∀ᵐ a ∂μ, |g a| ≤ M) (T : ℝ) (hT : 0 ≤ T) : ∀ᵐ a ∂μ, ∀ τ : ℝ, |τ| ≤ T → Real.exp (f a + τ * g a) ≤ Real.exp (M + T * M) := by filter_upwards [hf, hg] with a ha hb τ hτ; apply Real.exp_le_exp.mpr; exact add_le_add (le_trans (le_abs_self _) ha) ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hτ hb (abs_nonneg _) hT))
theorem integrable_mul_exp_affine (hw : Integrable w μ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hfM : ∀ᵐ a ∂μ, |f a| ≤ M) (hgM : ∀ᵐ a ∂μ, |g a| ≤ M) (v : ℝ) : Integrable (fun a => w a * Real.exp (f a + v * g a)) μ := by refine hw.mul_bdd (c := Real.exp (M + |v| * M)) (Real.continuous_exp.comp_aestronglyMeasurable (hf.add (hg.const_mul v))) ?_; filter_upwards [exp_tilt_le_of_abs_le hfM hgM |v| (abs_nonneg v)] with a ha; simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using ha v le_rfl
theorem hasDerivAt_integral_mul_exp_affine (hw : Integrable w μ) (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hfM : ∀ᵐ a ∂μ, |f a| ≤ M) (hgM : ∀ᵐ a ∂μ, |g a| ≤ M) (τ₀ : ℝ) : HasDerivAt (fun τ : ℝ => ∫ a, w a * Real.exp (f a + τ * g a) ∂μ) (∫ a, g a * (w a * Real.exp (f a + τ₀ * g a)) ∂μ) τ₀ := by
  have hb := exp_tilt_le_of_abs_le hfM hgM (|τ₀| + 1) (by positivity); have hmeas (τ : ℝ) := (integrable_mul_exp_affine hw hf hg hfM hgM τ).aestronglyMeasurable; have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun (τ : ℝ) a => w a * Real.exp (f a + τ * g a)) (F' := fun (τ : ℝ) a => g a * (w a * Real.exp (f a + τ * g a))) (x₀ := τ₀) (s := Metric.ball τ₀ 1) (bound := fun a => M * (|w a| * Real.exp (M + (|τ₀| + 1) * M))) (Metric.ball_mem_nhds τ₀ one_pos) (Eventually.of_forall hmeas) ?_ (hg.mul (hmeas τ₀)) ?_ ((hw.abs.mul_const _).const_mul _) ?_
  · { exact key.2 }; · { exact integrable_mul_exp_affine hw hf hg hfM hgM τ₀ }
  · filter_upwards [hb, hgM] with a ha hk τ hτ
    have h3 := ha τ (by
      have h := Metric.mem_ball.mp hτ; rw [Real.dist_eq] at h
      linarith only [h, abs_sub_abs_le_abs_sub τ τ₀])
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_mul hk (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (by positivity) ((abs_nonneg _).trans hk)
  · refine Eventually.of_forall fun a τ _ => ?_; exact (((show HasDerivAt (fun τ : ℝ => f a + τ * g a) (g a) τ by simpa using ((hasDerivAt_id τ).mul_const (g a)).const_add (f a)).exp).const_mul (w a)).congr_deriv (by ring)
end AffineExponential
noncomputable def segmentExpWeight (Ψ₀ Ψ₁ : Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ := Real.exp (-(segmentPoint Ψ₀ Ψ₁ v ω))
private theorem exp_affine_eq_segment (a b v : ℝ) : -a + v * (a - b) = -(v * b + (1 - v) * a) := by ring
end Segment
open Segment in
/-- Tilt the initial density by the potential difference. Only that difference needs to be bounded on the support of the weight. -/ theorem weightedMean_diff_le_of_deriv_bound : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (S : Set Ω) (w Ψ₀ Ψ₁ A : Ω → ℝ) (M B : ℝ), (∀ ω, ω ∉ S → w ω = 0) → Integrable (fun ω => w ω * Real.exp (-Ψ₀ ω)) μ → AEStronglyMeasurable (Ψ₀ - Ψ₁) (μ.restrict S) → (∀ᵐ ω ∂(μ.restrict S), |(Ψ₀ - Ψ₁) ω| ≤ M) → Integrable (fun ω => A ω * (w ω * Real.exp (-Ψ₀ ω))) μ → (∀ v : ℝ, 0 < ∫ ω, w ω * Real.exp (-(segmentPoint Ψ₀ Ψ₁ v ω)) ∂μ) → (∀ v : ℝ, 0 ≤ v → v ≤ 1 → |weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) (fun ω => A ω * (Ψ₁ ω - Ψ₀ ω)) - weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) A * weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) (fun ω => Ψ₁ ω - Ψ₀ ω)| ≤ B) → |weightedMean μ w Ψ₁ A - weightedMean μ w Ψ₀ A| ≤ B := by
  intro Ω _ μ S w Ψ₀ Ψ₁ A M B hwS hwi hmeas hM hA hZ hB; let W := fun ω => w ω * Real.exp (-Ψ₀ ω); let Δ := fun ω => Ψ₁ ω - Ψ₀ ω; let Z := fun v => ∫ ω, w ω * segmentExpWeight Ψ₀ Ψ₁ v ω ∂μ; let I := fun (g : Ω → ℝ) (v : ℝ) => ∫ ω, g ω * (w ω * segmentExpWeight Ψ₀ Ψ₁ v ω) ∂μ; have heq (g : Ω → ℝ) (v : ℝ) : I g v = ∫ ω, (g ω * W ω) * Real.exp (0 + v * (Ψ₀ - Ψ₁) ω) ∂(μ.restrict S) := (by simp only [I, W, segmentExpWeight, segmentPoint, Pi.sub_apply, zero_add, mul_assoc, ← Real.exp_add, exp_affine_eq_segment]; refine (setIntegral_eq_integral_of_forall_compl_eq_zero (@fun ω hω => ?_)).symm; simp [hwS ω hω]); have dI (g : Ω → ℝ) (hg : Integrable (fun ω => g ω * W ω) μ) (v : ℝ) : HasDerivAt (I g) (-(I (fun ω => g ω * Δ ω) v)) v := (by refine ((hasDerivAt_integral_mul_exp_affine (M := M) (f := fun _ => 0) (μ := μ.restrict S) hg.restrict aestronglyMeasurable_const hmeas (hM.mono fun _ h => by rw [abs_zero]; exact (abs_nonneg _).trans h) hM v).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall (heq g)); rw [heq, ← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Δ, Pi.sub_apply]; ring)); have dZ (v : ℝ) : HasDerivAt Z (-(I Δ v)) v := by simpa only [I, Z, one_mul] using dI (fun _ => 1) (by simpa only [one_mul] using hwi) v
  have dm (v : ℝ) : HasDerivAt (fun t => weightedMean μ w (segmentPoint Ψ₀ Ψ₁ t) A)
      (-(I (fun ω => A ω * Δ ω) v / Z v - I A v / Z v * (I Δ v / Z v))) v := by
    have hn : Z v ≠ 0 := (hZ v).ne'; exact ((dI A hA v).div (dZ v) hn).congr_deriv (by field_simp [hn] <;> ring)
  have s1 : segmentPoint Ψ₀ Ψ₁ 1 = Ψ₁ := (by funext ω; simp [segmentPoint]); have s0 : segmentPoint Ψ₀ Ψ₁ 0 = Ψ₀ := (by funext ω; simp [segmentPoint]); simpa [s1, s0, Real.norm_eq_abs] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun v => weightedMean μ w (segmentPoint Ψ₀ Ψ₁ v) A) (s := Set.Icc (0 : ℝ) 1) (C := B) (x := 0) (y := 1) (fun v _ => (dm v).hasDerivWithinAt) (fun v hv => by rw [Real.norm_eq_abs, abs_neg]; exact hB v hv.1 hv.2) (convex_Icc 0 1) (by simp) (by simp))
end YangMills.Construction.DensityMeans  end  section  open Filter  namespace YangMills.Construction.ResponseInTheExpansion.LocalChainFloorsAux
theorem eventually_mul_log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∀ᶠ x : ℝ in atTop, K * Real.log x ^ k ≤ x ^ ε := by filter_upwards [((isLittleO_log_rpow_rpow_atTop k hε).const_mul_left K).eventuallyLE, eventually_ge_atTop (0 : ℝ)] with x hx hx0; rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at hx; exact (le_abs_self _).trans hx
theorem eventually_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (K : ℝ) : ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hab)).eventually (eventually_ge_atTop K)), eventually_gt_atTop (0 : ℝ)] with x hx hx0; simpa only [← Real.rpow_add hx0, sub_add_cancel] using mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le a)
theorem eventually_mul_rpow_le_mul_rpow {a b : ℝ} (hab : a < b) (A : ℝ) {C : ℝ} (hC : 0 < C) : ∀ᶠ x : ℝ in atTop, A * x ^ a ≤ C * x ^ b := by filter_upwards [eventually_mul_rpow_le_rpow hab (A / C)] with x hx; rwa [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm _ C] at hx
theorem eventually_log_polynomial_le_rpow (n : ℕ) {r s a : ℝ} (hr : r < a) (hs : s < a) (ha : 0 < a) (Q A B C : ℝ) : ∀ᶠ x : ℝ in atTop, Q + A * x ^ r + B * Real.log x ^ n + C * x ^ s ≤ x ^ a := by filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop (4 * Q), eventually_mul_rpow_le_rpow hr (4 * A), eventually_mul_log_pow_le_rpow n ha (4 * B), eventually_mul_rpow_le_rpow hs (4 * C)] with x hQ hA hB hC; linarith
theorem eventually_mul_exp_neg_le_rpow_of_radius {a c M : ℝ} (ha : 0 < a) (hc : 0 < c) (hM : 0 < M) (K p : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ R : ℝ, x ^ a ≤ M * (R + 1) → K * Real.exp (-(c * R)) ≤ x ^ (-p) := by
  have h := eventually_log_polynomial_le_rpow 1 ha ha ha ((|K| + c) * (M / c)) 0 ((M / c) * p) 0; filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hl hx R hR; have hlin : M / c * (|K| + c + p * Real.log x) ≤ x ^ a := (by simp only [zero_mul, add_zero, pow_one] at hl; linarith); have habs : |K| + c + p * Real.log x ≤ c * (R + 1) := (by have hbound := hlin.trans hR; rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc, mul_le_mul_iff_right₀ hM, mul_comm _ c] at hbound); have hK : K ≤ Real.exp |K| := by linarith [le_abs_self K, Real.add_one_le_exp |K|]
  exact (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le).trans (by rw [← Real.exp_add, Real.rpow_def_of_pos hx, Real.exp_le_exp]; linarith)
end YangMills.Construction.ResponseInTheExpansion.LocalChainFloorsAux  end  section  open scoped Classical  namespace YangMills.Construction.PlaquetteIncidence
theorem sum_comp_le_card_mul_sum {α β ι : Type} [Fintype ι] (P : Finset α) (B : Finset β) (f : α → β) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) (hm : ∀ p ∈ P, f p ∈ B) (r : α → ι) (hr : ∀ p ∈ P, ∀ q ∈ P, f p = f q → r p = r q → p = q) : ∑ p ∈ P, g (f p) ≤ Fintype.card ι * ∑ b ∈ B, g b := by
  let pair (p : α) := (f p, r p); have hi : Set.InjOn pair P := fun p hp q hq e => hr p hp q hq (congrArg Prod.fst e) (congrArg Prod.snd e); have hm' : P.image pair ⊆ B ×ˢ Finset.univ := by rintro _ hz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz; exact Finset.mem_product.2 ⟨hm p hp, Finset.mem_univ _⟩
  calc
    _ = ∑ z ∈ P.image pair, g z.1 := (Finset.sum_image (f := fun z : β × ι => g z.1) hi).symm
    _ ≤ ∑ z ∈ B ×ˢ (Finset.univ : Finset ι), g z.1 := Finset.sum_le_sum_of_subset_of_nonneg hm' fun z _ _ => hg z.1
    _ = _ := by simp [Finset.sum_product, Finset.mul_sum]
variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] (step : ι → X) (Q : Finset (X × ι × ι)) (B : Finset (X × ι))
def edgeSum (g : X × ι → ℝ) (p : X × ι × ι) : ℝ := g (p.1, p.2.1) + g (p.1 + step p.2.1, p.2.2) + g (p.1 + step p.2.2, p.2.1) + g (p.1, p.2.2)
def edgesIn (p : X × ι × ι) : Prop := (p.1, p.2.1) ∈ B ∧ (p.1 + step p.2.1, p.2.2) ∈ B ∧ (p.1 + step p.2.2, p.2.1) ∈ B ∧ (p.1, p.2.2) ∈ B
/-- At either end of the plaquette, each bond occurs at most once per transverse direction. -/ theorem sum_ordered_side_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b) (hord : ∀ p ∈ Q, p.2.1 < p.2.2) (hmem : ∀ p ∈ Q, edgesIn step B p) (far : Bool) : ∑ p ∈ Q, (g (if far then p.1 + step p.2.2 else p.1, p.2.1) + g (if far then p.1 + step p.2.1 else p.1, p.2.2)) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
  let P := (Q) ×ˢ (Finset.univ : Finset Bool); let T := ((B) ×ˢ (Finset.univ : Finset (ι))).filter fun z => z.1.2 ≠ z.2
  let inc (far : Bool) (s : (X × ι × ι) × Bool) : (X × ι) × ι :=
    let d := if s.2 then s.1.2.1 else s.1.2.2; let t := if s.2 then s.1.2.2 else s.1.2.1
    ((if far then s.1.1 + step t else s.1.1, d), t)
  have hcount : ∑ z ∈ T, g z.1 = ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := (by rw [Finset.mul_sum]; simp only [T, Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_filter]; simp [(show Finset.univ.filter (fun t : ι => b.2 ≠ t) = Finset.univ.erase b.2 by ext t; simp [ne_comm])]); have hside (far : Bool) : ∑ s ∈ P, g (inc far s).1 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
    let decode (z : (X × ι) × ι) : (X × ι × ι) × Bool := ((if far then z.1.1 - step z.2 else z.1.1, min z.1.2 z.2, max z.1.2 z.2), decide (z.1.2 < z.2)); have hleft : ∀ s ∈ P, decode (inc far s) = s := by
      rintro ⟨⟨x, μ, ν⟩, k⟩ hs; have h : μ < ν := hord _ (Finset.mem_product.1 hs).1
      cases far <;> cases k <;> simp [inc, decode, h, h.not_gt, min_eq_left h.le, min_eq_right h.le,
        max_eq_left h.le, max_eq_right h.le]
    have hi : Set.InjOn (inc far) P := fun s hs t ht he => (hleft s hs).symm.trans ((congrArg decode he).trans (hleft t ht)); rw [← hcount, ← Finset.sum_image (f := fun z : (X × ι) × ι => g z.1) hi]; refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hg z.1; rintro z hz; obtain ⟨⟨⟨x, μ, ν⟩, k⟩, hs, rfl⟩ := Finset.mem_image.1 hz; have hq := (Finset.mem_product.1 hs).1; have h : μ < ν := hord _ hq; obtain ⟨e₁,e₂,e₃,e₄⟩ := hmem _ hq
    cases far <;> cases k <;> simp [T, inc, h.ne, h.ne', e₁,e₂,e₃,e₄]
  simpa only [P, Finset.sum_product, Fintype.sum_bool, inc, Bool.false_eq_true, if_false, if_true] using hside far
/-- With one orientation per coordinate plane, a bond has two incident plaquettes per transverse direction. -/ theorem sum_ordered_edges_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b) (hord : ∀ p ∈ Q, p.2.1 < p.2.2) (hmem : ∀ p ∈ Q, edgesIn step B p) : ∑ p ∈ Q, edgeSum step g p ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by have hside := sum_ordered_side_le step Q B g hg hord hmem; have h := add_le_add (hside false) (hside true); simp only [Bool.false_eq_true, if_false, if_true] at h; simp only [edgeSum, Finset.sum_add_distrib] at h ⊢; linarith
/-- Including both orientations counts each geometric plaquette twice. -/ theorem sum_oriented_edges_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b) (hdist : ∀ p ∈ Q, p.2.1 ≠ p.2.2) (hmem : ∀ p ∈ Q, edgesIn step B p) : ∑ p ∈ Q, edgeSum step g p ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by let asc (p : X × ι × ι) := p.2.1 < p.2.2; have hf := sum_ordered_edges_le step (Q.filter asc) B g hg (fun _ h => (Finset.mem_filter.1 h).2) (fun p h => hmem p (Finset.mem_filter.1 h).1); have hdesc (p : X × ι × ι) (hp : p ∈ Q.filter (fun p => ¬asc p)) : p.2.2 < p.2.1 := lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.1 hp).2) (hdist p (Finset.mem_filter.1 hp).1).symm; have hr := sum_ordered_edges_le (ι := OrderDual ι) step (Q.filter (fun p => ¬asc p)) B g hg hdesc (fun p h => hmem p (Finset.mem_filter.1 h).1); change (∑ p ∈ Q.filter (fun p => ¬asc p), edgeSum step g p) ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b at hr; rw [← Finset.sum_filter_add_sum_filter_not Q asc]; linarith
end YangMills.Construction.PlaquetteIncidence  end  namespace YangMills.Construction.FiniteDifferences  section Group  variable {A W : Type} [AddCommGroup A] [NormedAddCommGroup W]
noncomputable def FiniteDiffBound (len : A → ℝ) : ℕ → Set A → ℝ → (A → W) → Prop
  | 0, D, B, f => ∀ x ∈ D, ‖f x‖ ≤ B
  | k + 1, D, B, f => (∀ x ∈ D, ‖f x‖ ≤ B) ∧
      ∀ a, FiniteDiffBound len k {x | x ∈ D ∧ x + a ∈ D} (B * len a) (fun x => f (x + a) - f x)
variable {len : A → ℝ} {k : ℕ} {S S' : Set A} {C C' : ℝ} {u v : A → W}
theorem FiniteDiffBound.norm_le (hu : FiniteDiffBound len k S C u) : ∀ x ∈ S, ‖u x‖ ≤ C := by cases k; · { exact hu }; · { exact hu.1 }
theorem FiniteDiffBound.diff (hu : FiniteDiffBound len (k + 1) S C u) (a : A) : FiniteDiffBound len k {x | x ∈ S ∧ x + a ∈ S} (C * len a) (fun x => u (x + a) - u x) := hu.2 a
theorem FiniteDiffBound.of_succ (hu : FiniteDiffBound len (k + 1) S C u) : FiniteDiffBound len k S C u := by
  induction k generalizing S C u with
  | zero => exact hu.1
  | succ k ih => exact ⟨hu.1, fun a => ih (hu.2 a)⟩
private theorem FiniteDiffBound.restrict (hS : S' ⊆ S) (he : ∀ x ∈ S', u x = v x) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S' C v := by
  induction k generalizing S S' C u v with
  | zero => exact fun x hx => (he x hx) ▸ hu x (hS hx)
  | succ k ih =>
    exact ⟨fun x hx => (he x hx) ▸ hu.1 x (hS hx), fun a => ih (S := {x | x ∈ S ∧ x + a ∈ S}) (u := fun x => u (x + a) - u x)
      (fun x hx => ⟨hS hx.1, hS hx.2⟩) (fun x hx => congrArg₂ (· - ·) (he (x + a) hx.2) (he x hx.1)) (hu.2 a)⟩
theorem FiniteDiffBound.mono (hS : S' ⊆ S) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S' C u := hu.restrict hS (fun _ _ => rfl)
theorem FiniteDiffBound.bound_mono (hl : ∀ a, 0 ≤ len a) (hC : C ≤ C') (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C' u := by
  induction k generalizing S C C' u with
  | zero => exact fun x hx => (hu x hx).trans hC
  | succ k ih => exact ⟨fun x hx => (hu.1 x hx).trans hC, fun a => ih (mul_le_mul_of_nonneg_right hC (hl a)) (hu.2 a)⟩
theorem FiniteDiffBound.changeBound (hu : FiniteDiffBound len k S C u) (h : C = C') : FiniteDiffBound len k S C' u := h ▸ hu
theorem FiniteDiffBound.congr (huv : ∀ x, u x = v x) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C v := (funext huv : u = v) ▸ hu
theorem FiniteDiffBound.const (hl : ∀ a, 0 ≤ len a) (c : W) (hc : ‖c‖ ≤ C) : FiniteDiffBound len k S C (fun _ => c) := by
  induction k generalizing S C c with
  | zero => exact fun _ _ => hc
  | succ k ih =>
    refine ⟨fun _ _ => hc, fun a => ?_⟩; simpa using ih (S := {x | x ∈ S ∧ x + a ∈ S}) 0 (C := C * len a) (by simpa using (mul_nonneg ((norm_nonneg c).trans hc) (hl a)))
theorem FiniteDiffBound.zero (hl : ∀ a, 0 ≤ len a) (hC : 0 ≤ C) : FiniteDiffBound len k S C (fun _ => (0 : W)) := FiniteDiffBound.const hl 0 (by simpa using hC)
theorem FiniteDiffBound.add (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) : FiniteDiffBound len k S (C + C') (fun x => u x + v x) := by
  induction k generalizing S C C' u v with
  | zero => exact fun x hx => (norm_add_le _ _).trans (add_le_add (hu x hx) (hv x hx))
  | succ k ih => refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hu.1 x hx) (hv.1 x hx)), fun a => ?_⟩; have := ih (hu.2 a) (hv.2 a); rw [← add_mul] at this; exact this.congr fun x => sub_add_sub_comm _ _ _ _
theorem FiniteDiffBound.map {W' : Type} [NormedAddCommGroup W'] (T : W →+ W') (hT : ∀ w, ‖T w‖ ≤ ‖w‖) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C (fun x => T (u x)) := by
  induction k generalizing S C u with
  | zero => exact fun x hx => (hT _).trans (hu x hx)
  | succ k ih => exact ⟨fun x hx => (hT _).trans (hu.1 x hx), fun a => ((ih (hu.2 a)).congr fun x => by simp)⟩
theorem FiniteDiffBound.neg (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C (fun x => -u x) := hu.map (-AddMonoidHom.id W) fun w => by simp
theorem FiniteDiffBound.sub (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) : FiniteDiffBound len k S (C + C') (fun x => u x - v x) := (hu.add hv.neg).congr fun x => (sub_eq_add_neg _ _).symm
theorem FiniteDiffBound.sum {ι : Type} {s : Finset ι} {K : ℝ} {u : ι → A → W} (hl : ∀ a, 0 ≤ len a) (hK : (s.card : ℝ) ≤ K) (hC : 0 ≤ C) (hu : ∀ i ∈ s, FiniteDiffBound len k S C (u i)) : FiniteDiffBound len k S (K * C) (fun x => ∑ i ∈ s, u i x) := by
  classical
  refine FiniteDiffBound.bound_mono hl (mul_le_mul_of_nonneg_right hK hC) ?_; clear hK
  induction s using Finset.induction_on with
  | empty => simpa using FiniteDiffBound.zero (W := W) (k := k) (S := S) hl le_rfl
  | insert i s hi ih => rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm, add_mul, one_mul]; simp only [Finset.sum_insert hi]; exact (hu i (Finset.mem_insert_self i s)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))
/-- An affine change of variables acts on increments through its linear part. -/ theorem FiniteDiffBound.pullback {A' : Type} [AddCommGroup A'] {len' : A' → ℝ} (hl : ∀ a, 0 ≤ len a) (φ π : A' → A) (he : ∀ x a, φ (x + a) = φ x + π a) (hπ : ∀ a, len (π a) ≤ len' a) {T : Set A'} (hC : 0 ≤ C) (hu : FiniteDiffBound len k S C u) (ht : ∀ x ∈ T, φ x ∈ S) : FiniteDiffBound len' k T C (fun x => u (φ x)) := by
  induction k generalizing S T C u with
  | zero => exact fun x hx => hu _ (ht x hx)
  | succ k ih =>
    refine ⟨fun x hx => hu.1 _ (ht x hx), fun a => ((ih (T := {x | x ∈ T ∧ x + a ∈ T}) (mul_nonneg hC (hl (π a))) (hu.2 (π a))
      (fun x hx => ⟨ht _ hx.1, by rw [← he]; exact ht _ hx.2⟩)).bound_mono (fun b => (hl _).trans (hπ b)) (mul_le_mul_of_nonneg_left (hπ a) hC)).congr ?_⟩
    intro x; simp only [he]
theorem FiniteDiffBound.shift (hl : ∀ a, 0 ≤ len a) (hC : 0 ≤ C) (hu : FiniteDiffBound len k S C u) (a : A) : FiniteDiffBound len k {x | x ∈ S ∧ x + a ∈ S} C (fun x => u (x + a)) := hu.pullback hl (· + a) id (fun x b => add_right_comm x b a) (fun _ => le_rfl) hC (fun _ hx => hx.2)
theorem FiniteDiffBound.of_tendsto {us : ℕ → A → W} (hu : ∀ n, FiniteDiffBound len k S C (us n)) (ht : ∀ x ∈ S, Filter.Tendsto (fun n => us n x) Filter.atTop (nhds (u x))) : FiniteDiffBound len k S C u := by
  induction k generalizing S C u us with
  | zero => exact fun x hx => le_of_tendsto (ht x hx).norm (Filter.Eventually.of_forall fun n => hu n x hx)
  | succ k ih => exact ⟨fun x hx => le_of_tendsto (ht x hx).norm (Filter.Eventually.of_forall fun n => (hu n).1 x hx), fun a => ih (us := fun n x => us n (x + a) - us n x) (fun n => (hu n).2 a) fun x hx => (ht _ hx.2).sub (ht _ hx.1)⟩
theorem FiniteDiffBound.norm_sub_le (hu : FiniteDiffBound len (k + 1) S C u) {x a : A} (h0 : x ∈ S) (h1 : x + a ∈ S) : ‖u (x + a) - u x‖ ≤ C * len a := (hu.diff a).norm_le x ⟨h0, h1⟩
theorem FiniteDiffBound.norm_sub_of_mem (hu : FiniteDiffBound len (k + 1) S C u) {x y : A} (hx : x ∈ S) (hy : y ∈ S) : ‖u y - u x‖ ≤ C * len (y - x) := by simpa only [add_sub_cancel] using hu.norm_sub_le (a := y - x) hx (by rwa [add_sub_cancel])
theorem FiniteDiffBound.norm_second_diff_le (hu : FiniteDiffBound len (k + 2) S C u) {x a b : A} (h0 : x ∈ S) (h1 : x + a ∈ S) (h2 : x + b ∈ S) (h3 : x + b + a ∈ S) : ‖(u (x + b + a) - u (x + b)) - (u (x + a) - u x)‖ ≤ C * len a * len b := (hu.diff a).norm_sub_le ⟨h0, h1⟩ ⟨h2, h3⟩
end Group
variable {A R : Type} [AddCommGroup A] [NormedRing R] {len : A → ℝ} in
theorem FiniteDiffBound.mul (hl : ∀ a, 0 ≤ len a) {k : ℕ} {S : Set A} {C C' : ℝ} {u v : A → R} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) : FiniteDiffBound len k S (2 ^ k * C * C') (fun x => u x * v x) := by
  induction k generalizing S C C' u v with
  | zero => intro x hx; have := norm_mul_le (u x) (v x); simpa using this.trans (mul_le_mul (hu x hx) (hv x hx) (norm_nonneg _) hC)
  | succ k ih => have enlarge : C * C' ≤ 2 ^ (k + 1) * C * C' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hC'; refine ⟨fun x hx => (norm_mul_le _ _).trans ((mul_le_mul (hu.1 x hx) (hv.1 x hx) (norm_nonneg _) hC).trans enlarge), fun a => ?_⟩; have t1 := ih (mul_nonneg hC (hl a)) hC' (hu.2 a) (hv.of_succ.shift hl hC' a); refine FiniteDiffBound.changeBound ((t1.add (ih hC (mul_nonneg hC' (hl a)) (hu.of_succ.mono (fun x hx => hx.1)) (hv.2 a))).congr fun x => ?_) (by ring); simp only [sub_mul, mul_sub, sub_add_sub_cancel]
-- Line
noncomputable def DerivBound : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, M, g => ∀ t, |g t| ≤ M
  | k + 1, M, g => (∀ t, |g t| ≤ M) ∧ Differentiable ℝ g ∧ DerivBound k M (deriv g)
theorem DerivBound.abs_le {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound k M g) : ∀ t, |g t| ≤ M := by
  cases k with
  | zero => exact hg
  | succ k => exact hg.1
theorem DerivBound.lipschitz {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound (k + 1) M g) (x y : ℝ) : |g x - g y| ≤ M * |x - y| := by
  simpa using Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.univ) (C := M) (fun t _ => hg.2.1 t) (fun t _ => by simpa using hg.2.2.abs_le t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
theorem DerivBound.sub_shift {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound (k + 1) M g) (t : ℝ) : DerivBound k (M * |t|) (fun u => g (u + t) - g u) := by
  have step {n : ℕ} {f : ℝ → ℝ} (hf : DerivBound (n + 1) M f) (u) : |f (u + t) - f u| ≤ M * |t| := by simpa only [add_sub_cancel_left] using hf.lipschitz (u + t) u
  induction k generalizing g with
  | zero => exact step hg
  | succ k ih =>
    exact ⟨step hg, ((hg.2.1.comp (differentiable_id.add_const t)).sub hg.2.1), (show deriv (fun u => g (u + t) - g u) = fun u => deriv g (u + t) - deriv g u from funext fun u => (((hg.2.1 (u + t)).hasDerivAt.comp_add_const u t).sub (hg.2.1 u).hasDerivAt).deriv).symm ▸ ih hg.2.2⟩
theorem DerivBound.finiteDiffBound {A : Type} [AddCommGroup A] {len : A → ℝ} (hl : ∀ a, 0 ≤ len a) (l : A →+ ℝ) (hlen : ∀ a, |l a| ≤ len a) (c : ℝ) {k : ℕ} {M : ℝ} {g : ℝ → ℝ} {S : Set A} (hg : DerivBound k M g) : FiniteDiffBound len k S M (fun x => g (l x + c)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.abs_le 0)
  induction k generalizing S M g with
  | zero => exact fun x _ => by simpa using hg (l x + c)
  | succ k ih =>
    refine ⟨fun x _ => by simpa using hg.1 (l x + c), fun a => ?_⟩; have h2 := ih (S := {x | x ∈ S ∧ x + a ∈ S}) (hg.sub_shift (l a)) (mul_nonneg hM (abs_nonneg _)); exact (h2.bound_mono hl (mul_le_mul_of_nonneg_left (hlen a) hM)).congr fun x => by simp only [map_add]; ring_nf
