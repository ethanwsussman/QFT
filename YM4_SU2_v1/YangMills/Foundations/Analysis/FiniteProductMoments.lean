import Mathlib

open MeasureTheory
namespace YangMills.Construction.FiniteProductMoments

theorem prod_le_mean_pow_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, a i ≤ ∑ i ∈ s, (s.card : ℝ)⁻¹ * a i ^ s.card := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹)
    (fun i => a i ^ s.card) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn]) (fun i hi => pow_nonneg (ha i hi) _)
  exact (Finset.prod_congr rfl fun i hi => (Real.pow_rpow_inv_natCast (ha i hi) hs.card_pos.ne').symm).le.trans h

/-- Hölder with a common moment order and the constant function absorbing the remaining exponent. -/
theorem lintegral_prod_le_powers {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) {m : ℕ} (hm : 0 < m)
    (hs : s.card ≤ m) (f : ι → Ω → ENNReal) (hf : ∀ i ∈ s, AEMeasurable (fun x => f i x ^ (m : ℝ)) μ) : ∫⁻ x,
    ∏ i ∈ s, f i x ∂μ ≤ μ Set.univ ^ (1 - (s.card : ℝ) / m) * ∏ i ∈ s, (∫⁻ x, f i x ^ (m : ℝ) ∂μ) ^ (m : ℝ)⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsum : ∑ _i ∈ s, (m : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]; exact (div_le_one hm').2 (by exact_mod_cast hs)
  have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := μ) s (g := fun _ => 1)
    (f := fun i x => f i x ^ (m : ℝ)) aemeasurable_const hf
    (1 - ∑ _i ∈ s, (m : ℝ)⁻¹) (p := fun _ => (m : ℝ)⁻¹) (by ring)
    (sub_nonneg.2 hsum) (fun _ _ => by positivity)
  have hpow (y : ENNReal) : (y ^ (m : ℝ)) ^ (m : ℝ)⁻¹ = y := by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hm'.ne', ENNReal.rpow_one]
  simp only [hpow] at h; simpa [div_eq_mul_inv] using h

theorem lintegral_prod_le_mass_mul_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (hs : s.card ≤ m) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    ∫⁻ x, ∏ i ∈ s, ‖f i x‖ₑ ∂μ ≤ μ Set.univ ^ (1 - (s.card : ℝ) / m) * ∏ i ∈ s, eLpNorm (f i) (m : ENNReal) μ := by
  have hnorm (i : ι) (hi : i ∈ s) : eLpNorm (f i) (m : ENNReal) μ = (∫⁻ x, ‖f i x‖ₑ ^ (m : ℝ) ∂μ) ^ (m : ℝ)⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _) (hf i hi)]
    simp
  rw [Finset.prod_congr rfl hnorm]
  exact lintegral_prod_le_powers μ s hm hs (fun i x => ‖f i x‖ₑ) (fun i hi => (hf i hi).eNorm.pow_const _)

theorem lintegral_prod_le_eLpNorm {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) {m : ℕ} (hs : s.card ≤ m) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    ∫⁻ x, ∏ i ∈ s, ‖f i x‖ₑ ∂μ ≤ ∏ i ∈ s, eLpNorm (f i) (m : ENNReal) μ := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  simpa using lintegral_prod_le_mass_mul_eLpNorm μ s (h.card_pos.trans_le hs) hs f hf

theorem memLp_nat_iff_integrable_abs_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : AEStronglyMeasurable f μ) :
    MemLp f k μ ↔ Integrable (fun x => |f x| ^ k) μ := by
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
    (integrable_norm_rpow_iff hf (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)).symm

theorem integral_abs_pow_eq_eLpNorm_toReal_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k μ) : ∫ x, |f x| ^ k ∂μ = (eLpNorm f k μ).toReal ^ k := by
  have hn : 0 ≤ ∫ x, |f x| ^ k ∂μ := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by exact_mod_cast hk) (ENNReal.natCast_ne_top k), ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast, Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn _), Real.rpow_inv_natCast_pow hn hk]

theorem eLpNorm_le_ofReal_iff_abs_pow_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f k μ) {b : ℝ} (hb : 0 ≤ b) :
    eLpNorm f k μ ≤ ENNReal.ofReal b ↔ ∫ x, |f x| ^ k ∂μ ≤ b ^ k := by
  rw [← ENNReal.toReal_le_toReal hf.eLpNorm_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb,
    integral_abs_pow_eq_eLpNorm_toReal_pow hk hf, pow_le_pow_iff_left₀ ENNReal.toReal_nonneg hb hk]

section Bounds
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {k : ℕ}
/-- A nonnegative real bound on an integer-order moment norm, including measurability. -/
def HasLpBound (μ : Measure Ω) (k : ℕ) (F : Ω → ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ MemLp F k μ ∧ eLpNorm F k μ ≤ ENNReal.ofReal B
theorem HasLpBound.congr_le {F G : Ω → ℝ} {B B' : ℝ} (h : HasLpBound μ k F B) (e : ∀ ω, F ω = G ω)
    (hB : B ≤ B') : HasLpBound μ k G B' := by
  obtain rfl : F = G := funext e
  exact ⟨h.1.trans hB, h.2.1, h.2.2.trans (ENNReal.ofReal_le_ofReal hB)⟩
theorem HasLpBound.add (hk : 1 ≤ k) {F G : Ω → ℝ} {B B' : ℝ} (h : HasLpBound μ k F B)
    (h' : HasLpBound μ k G B') : HasLpBound μ k (fun ω => F ω + G ω) (B + B') := by
  refine ⟨add_nonneg h.1 h'.1, h.2.1.add h'.2.1, ?_⟩
  have h1 : (1 : ENNReal) ≤ (k : ENNReal) := by exact_mod_cast hk
  refine (eLpNorm_add_le (f := F) (g := G) h1).trans ?_
  simpa only [ENNReal.ofReal_add h.1 h'.1] using! add_le_add h.2.2 h'.2.2
theorem HasLpBound.zero : HasLpBound μ k (fun _ => 0) 0 := ⟨le_rfl, MemLp.zero', by simp⟩
theorem HasLpBound.sum (hk : 1 ≤ k) {ι : Type*} (s : Finset ι) {F : ι → Ω → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, HasLpBound μ k (F i) (B i)) : HasLpBound μ k (fun ω => ∑ i ∈ s, F i ω) (∑ i ∈ s, B i) := by
  have hB i hi := (h i hi).1; refine ⟨Finset.sum_nonneg hB, memLp_finsetSum s fun i hi => (h i hi).2.1, ?_⟩
  simp only [← Finset.sum_apply, ENNReal.ofReal_sum_of_nonneg hB]
  exact (eLpNorm_sum_le (f := F) (s := s) (by exact_mod_cast hk : 1 ≤ (k : ENNReal))).trans
    (Finset.sum_le_sum fun i hi => (h i hi).2.2)
theorem HasLpBound.const_mul {F : Ω → ℝ} {B : ℝ} (h : HasLpBound μ k F B) (c : ℝ) :
    HasLpBound μ k (fun ω => c * F ω) (|c| * B) := ⟨mul_nonneg (abs_nonneg c) h.1, h.2.1.const_mul c, by
  have h1 : eLpNorm (c • F) k μ ≤ ‖c‖ₑ * eLpNorm F k μ := eLpNorm_const_smul_le; refine le_trans h1 ?_
  rw [ENNReal.ofReal_mul (abs_nonneg c), Real.enorm_eq_ofReal_abs]; gcongr
  exact h.2.2⟩
theorem HasLpBound.const [IsProbabilityMeasure μ] (hk : k ≠ 0) (c : ℝ) :
    HasLpBound μ k (fun _ => c) |c| := ⟨abs_nonneg c, memLp_const c, by
  rw [eLpNorm_const c (by exact_mod_cast hk) (IsProbabilityMeasure.ne_zero μ)]
  simp [Real.enorm_eq_ofReal_abs]⟩
theorem HasLpBound.map_iff {f : Ω → Ω'} {g : Ω' → ℝ} {B : ℝ} (hg : AEStronglyMeasurable g (μ.map f))
    (hf : AEMeasurable f μ) : HasLpBound (μ.map f) k g B ↔ HasLpBound μ k (g ∘ f) B := by
  unfold HasLpBound; rw [memLp_map_measure_iff hg hf, eLpNorm_map_measure hg hf]
theorem HasLpBound.moment (hk : k ≠ 0) {F : Ω → ℝ} {B : ℝ} (h : HasLpBound μ k F B) :
    Integrable (fun ω => |F ω| ^ k) μ ∧ ∫ ω, |F ω| ^ k ∂μ ≤ B ^ k := by
  exact ⟨(memLp_nat_iff_integrable_abs_pow hk h.2.1.aestronglyMeasurable).1 h.2.1,
    (eLpNorm_le_ofReal_iff_abs_pow_integral hk h.2.1 h.1).1 h.2.2⟩

theorem HasLpBound.of_moment (hk : k ≠ 0) {F : Ω → ℝ} {B : ℝ} (hF : AEStronglyMeasurable F μ)
    (hB : 0 ≤ B) (hi : Integrable (fun ω => |F ω| ^ k) μ) (hb : ∫ ω, |F ω| ^ k ∂μ ≤ B ^ k) :
    HasLpBound μ k F B := by
  have h := (memLp_nat_iff_integrable_abs_pow hk hF).2 hi
  exact ⟨hB, h, (eLpNorm_le_ofReal_iff_abs_pow_integral hk h hB).2 hb⟩

theorem HasLpBound.mono_exponent [IsProbabilityMeasure μ] {p : ℕ} {F : Ω → ℝ} {B : ℝ}
    (h : HasLpBound μ k F B) (hp : p ≤ k) : HasLpBound μ p F B :=
  ⟨h.1, h.2.1.mono_exponent (by exact_mod_cast hp),
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hp : (p : ENNReal) ≤ k)).trans h.2.2⟩

theorem HasLpBound.pow {p : ℕ} {F : Ω → ℝ} {B : ℝ} (hp : 0 < p)
    (h : HasLpBound μ (p * k) F B) : HasLpBound μ k (fun ω => F ω ^ p) (B ^ p) := by
  have hm := h.2.1.aestronglyMeasurable
  have hpow := eLpNorm_norm_rpow (p := (k : ENNReal)) F hm (by exact_mod_cast hp : (0 : ℝ) < p)
  rw [ENNReal.ofReal_natCast, mul_comm, ← Nat.cast_mul, ENNReal.rpow_natCast] at hpow
  have hb : eLpNorm (fun ω => F ω ^ p) k μ ≤ ENNReal.ofReal (B ^ p) := by
    rw [← eLpNorm_norm (fun ω => F ω ^ p) (hm.pow p), ENNReal.ofReal_pow h.1]
    simp only [Real.rpow_natCast] at hpow
    simp only [norm_pow, hpow]; exact pow_le_pow_left' h.2.2 _
  refine ⟨pow_nonneg h.1 _, ?_, hb⟩; by_cases hk : k = 0
  · subst k; have hzero : MemLp F 0 μ := by simpa using h.2.1
    rw [Nat.cast_zero, memLp_zero_iff]
    refine ⟨hm.pow p, (measure_mono (fun x => ?_)).trans_lt (memLp_zero_iff.mp hzero).2⟩
    simp [Function.mem_support, hp.ne']
  exact (memLp_iff_eLpNorm_of_ne_zero (by exact_mod_cast hk)).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
end Bounds

/-- A uniform order controls the product by the product of its individual moment bounds. -/
theorem lintegral_enorm_prod_le_of_moments {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Finset ι) {m : ℕ} (hm : s.card ≤ m) (u : ι → Ω → ℝ)
    (A : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (hi : ∀ i ∈ s, Integrable (fun ω => |u i ω| ^ m) μ)
    (hb : ∀ i ∈ s, ∫ ω, |u i ω| ^ m ∂μ ≤ A i ^ m) : ∫⁻ ω, ‖∏ i ∈ s, u i ω‖ₑ ∂μ ≤ ENNReal.ofReal (∏ i ∈ s, A i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hm0 : m ≠ 0 := (hs.card_pos.trans_le hm).ne'
  have hu (i) (h : i ∈ s) : HasLpBound μ m (fun ω => |u i ω|) (A i) := by
    refine HasLpBound.of_moment hm0 ?_ (hA i h) ?_ ?_
    · exact ((hi i h).aemeasurable.pow_const (m : ℝ)⁻¹).aestronglyMeasurable.congr
        (ae_of_all _ fun ω => Real.pow_rpow_inv_natCast (abs_nonneg (u i ω)) hm0)
    · simpa only [abs_abs] using hi i h
    · simpa only [abs_abs] using hb i h
  have h := lintegral_prod_le_eLpNorm μ s hm (fun i ω => |u i ω|) fun i h => (hu i h).2.1.aestronglyMeasurable
  simpa only [Real.enorm_eq_ofReal_abs, Finset.abs_prod, abs_abs,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _), ENNReal.ofReal_prod_of_nonneg hA] using
    h.trans (Finset.prod_le_prod fun i hi => (hu i hi).2.2)

/-- Minkowski's inequality for finite sums in terms of absolute moments. -/
theorem integrable_abs_pow_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {q : ℕ} (hq : 1 ≤ q) (f : ι → Ω → ℝ) (C : ι → ℝ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ)
    (hm : ∀ i ∈ s, Integrable (fun x => |f i x| ^ q) μ ∧ ∫ x, |f i x| ^ q ∂μ ≤ C i ^ q) :
    Integrable (fun x => |∑ i ∈ s, f i x| ^ q) μ ∧ ∫ x, |∑ i ∈ s, f i x| ^ q ∂μ ≤ (∑ i ∈ s, C i) ^ q := by
  have hq0 : q ≠ 0 := by omega
  exact (HasLpBound.sum hq s fun i hi =>
    HasLpBound.of_moment hq0 (hf i hi) (hC i hi) (hm i hi).1 (hm i hi).2).moment hq0


end YangMills.Construction.FiniteProductMoments
