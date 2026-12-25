import Solution.Continuum.Phases.Dilation  import Solution.Fluctuations.Moments.GaussianSubset
namespace YangMills.Wilson.MomentLimits.Dilation  open Construction Construction.SeparatedTuples Construction.TestSpaces Construction.TestFunctions Construction.TorusMetric  open Construction.ReflectionPositivity.ApproximatingSequences.BoundedOfLimits (norm_le_uniformNorm two_mul_c1NormR4_mem_lipSet)  open MeasureTheory  variable {a B : ℝ} {n : ℕ}
private theorem norm_sub (ha : 0 < a) (x y : InfiniteLattice.AmbientSpace) : euclidNormVec (a • x - a • y) = a * euclidNormVec (x-y) := by rw [← smul_sub,InfiniteLattice.Dilation.euclidNormVec_smul,abs_of_pos ha]
private theorem sharp (ha : 0 < a) (hab : a ≤ B) {f : RealValued} (hf : IsC1c f) {M : ℝ} (hM : 1 ≤ M) : sharpNormR4 M (test a f) ≤ sharpNormR4 (B*M) f := by
  apply max_le_max
  · exact ciSup_le fun x => norm_le_uniformNorm (show ContDiff ℝ 1 f from hf.1).continuous hf.2 _
  have h₀ : 0 ≤ lipConstR4 f := Seminorm.bestLip_nonneg _; have hlip : IsLipschitzFor euclidDistR4 f := ⟨_,two_mul_c1NormR4_mem_lipSet hf⟩
  exact (mul_le_mul_of_nonneg_left (show lipConstR4 (test a f) ≤ B * lipConstR4 f by
    refine Seminorm.bestLip_le (mul_nonneg (ha.le.trans hab) h₀) fun x y => ?_; have h := hlip.bound (a • x) (a • y); rw [euclidDistR4,norm_sub ha,mul_left_comm] at h; refine h.trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab h₀) (Real.sqrt_nonneg _)) (by linarith only [hM] : 0 ≤ 40*M)).trans_eq (by ring)
private theorem separated (ha : 0 < a) (ha₁ : 1 ≤ a) (hab : a ≤ B) {X : SepTupleOfCard n} {d : ℝ} (hx : SeparatedBound.SupportedSeparated 1 d X) : SeparatedBound.SupportedSeparated 1 (d/B) (entries ha X) := by
  have hm (i) (x) (h : x ∈ tsupport ((entries ha X).1 i)) : a • x ∈ tsupport (X.1 i) := (by change x ∈ tsupport (test a (X.1 i)) at h; rwa [support _ ha] at h); constructor
  · intro i; obtain ⟨y,hy⟩ := hx.1 i; refine ⟨a⁻¹ • y,fun x h => ?_⟩; have hb := hy (hm i x h); change euclidNormVec (a • x-y) ≤ 1 at hb; change euclidNormVec (x-a⁻¹ • y) ≤ 1; rw [← mul_le_mul_iff_right₀ ha,← norm_sub ha,smul_inv_smul₀ ha.ne',mul_one]; exact hb.trans ha₁
  · unfold SmoothSepR4.sepDist; refine le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_; unfold setDistR4; refine le_iInf fun x => le_iInf fun hxi => le_iInf fun y => le_iInf fun hyj => ?_; have he := hx.2; unfold SmoothSepR4.sepDist setDistR4 at he; have hd := le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp ((le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp he i) j) hij)) _) (hm i x hxi)) _) (hm j y hyj); have h₀ : 0 ≤ euclidNormVec (x-y) := Real.sqrt_nonneg _; rw [norm_sub ha, ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le h₀)] at hd; exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' (ha.trans_le hab)).mpr (hd.trans (mul_le_mul_of_nonneg_right hab h₀)))
/-- One set of constants for all dilations in a bounded range. -/
noncomputable def power (p : Power) {B : ℝ} (hB : 1 ≤ B) : Power := { p with
    M := B*p.M
    C := p.C*B^p.a
    hM := one_le_mul_of_one_le_of_one_le hB p.hM
    hC := mul_pos p.hC (pow_pos (zero_lt_one.trans_le hB) _) }
theorem phase_bounds {p : Power} {σ : TupleFunctional} (hs : PhaseBounds p σ) (ha : 0 < a) (ha₁ : 1 ≤ a) (hab : a ≤ B) : PhaseBounds (power p (ha₁.trans hab)) (phase ha σ) := by
  refine ⟨symmetries ha hs.sym,linear ha hs.linear,?_,?_,cluster ha hs.cluster, fun hv => rotate ha (hs.rotate (vanishing ha ha₁ hs.linear hv))⟩
  · intro n hn d hd X hX; have hB := ha.trans_le hab; rw [eval]; refine (hs.growth n hn _ (div_pos hd hB) _ (separated ha ha₁ hab hX)).trans ?_
    have hm : max 1 ((d/B)^(-(p.a:ℤ))) ≤ B^p.a * max 1 (d^(-(p.a:ℤ))) := max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (ha₁.trans hab)) (le_max_left ..)) (by
      rw [zpow_neg,zpow_natCast,div_pow,inv_div,div_eq_mul_inv,zpow_neg,zpow_natCast]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (pow_nonneg hB.le _))
    obtain ⟨h₀, h₁⟩ := p.hC, one_pos.trans_le (le_max_left (1:ℝ) ((d/B)^(-(p.a:ℤ)))); have h₂ (i) : 0 ≤ sharpNormR4 p.M ((entries ha X).1 i) := (Seminorm.uniformNorm_nonneg _).trans (le_max_left ..); unfold SeparatedBound.sharpNormProd; refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun i _ => h₂ i) (fun i _ => sharp ha hab (f := X.1 i) ⟨(X.2.1 i).1,(X.2.1 i).2.1⟩ p.hM)) (Finset.prod_nonneg fun i _ => h₂ i) (by dsimp [power]; positivity); exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hm p.hC.le).trans_eq (mul_assoc _ _ _).symm) _) (by positivity)
  · obtain ⟨c,hc,h⟩ := hs.scalar; refine ⟨c*(a^4)⁻¹,?_,fun X => ?_⟩
    · rw [abs_mul,abs_of_pos (by positivity : 0 < (a^4)⁻¹)]; exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ ha₁))).trans hc
    rw [eval,h,mul_assoc,← integral_test ha]; rfl
