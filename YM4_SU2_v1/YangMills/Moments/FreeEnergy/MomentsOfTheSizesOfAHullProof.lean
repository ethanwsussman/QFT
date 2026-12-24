import YangMills.Response.Observables.WhatTheChainReadsIsBorel
import YangMills.Moments.FreeEnergy.ReachOfAUnit
import YangMills.Moments.FreeEnergy.MeansOfTheLocalHull
open MeasureTheory
namespace YangMills.Construction.HullTrees
open TorusFields TorusLumps StepSettings RenormalizationStepParameters StepReturn WeightedResponses ResponseInTheExpansion
section Shell
variable {Ω : Type} [MeasurableSpace Ω]
-- Mix the two exponential bounds with weights 1/p and 1−1/p. The shifts
-- are chosen so each term integrates to at most its weight times exp(a−t/2).
private theorem shell_moment_le (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → ℝ} (hm : Measurable φ) (h0 : ∀ w,
    0 ≤ φ w) {B : ℝ} (hB : ∀ w, φ w ≤ B) {A : Set Ω} (hA : MeasurableSet A) {k : ℕ} (hk : 1 ≤ k) {p a t : ℝ}
    (hp : 2 ≤ p) (ht : 0 ≤ t) (hmom : ∫ w, Real.exp (φ w / 16) ∂μ ≤ Real.exp (a * p)) (hP : μ.real A ≤ Real.exp
    (-t)) : ∫ w, A.indicator (fun w => φ w ^ k) w ∂μ ≤ (16 * (k : ℝ) * p) ^ k * Real.exp a * Real.exp (-(t / 2)) := by
  have hp0 : 0 < p := by linarith
  let r := p⁻¹; let x := a - t / 2
  let C := 16 * (k : ℝ) * p
  let c := r * Real.exp (x - a * p); let d := (1 - r) * Real.exp (x + t)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr2 : r ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp
  have hr1 : 0 ≤ 1 - r := by linarith
  have hC : 0 < C := by unfold C; positivity
  have hi : Integrable (fun w => Real.exp (φ w / 16)) μ :=
    Integrable.of_bound (hm.div_const 16).exp.aestronglyMeasurable (Real.exp (B / 16))
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact hB w)
  have hj := (integrable_const (μ := μ) d).indicator hA
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => Set.indicator_nonneg (fun v _ => pow_nonneg (h0 v) k) w)
    (((hi.const_mul c).add hj).const_mul (C ^ k)) (ae_of_all _ fun w => ?_)).trans ?_
  · by_cases hw : w ∈ A
    case neg => simp [hw, c]; positivity
    simp only [Pi.add_apply, Set.indicator_of_mem hw]
    have he : φ w ≤ C * Real.exp (φ w / C) := by
      rw [mul_comm, ← div_le_iff₀ hC]; linarith [Real.add_one_le_exp (φ w / C)]
    refine (pow_le_pow_left₀ (h0 w) he k).trans ?_
    rw [mul_pow, ← Real.exp_natCast_mul]; apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold c d; rw [mul_assoc, ← Real.exp_add]
    refine (Real.exp_le_exp.mpr ?_).trans (convexOn_exp.2
      (Set.mem_univ (x - a * p + φ w / 16)) (Set.mem_univ (x + t)) hr hr1 (by ring))
    have hk' : (k : ℝ) * (φ w / C) = r * (φ w / 16) := by unfold C r; field_simp
    dsimp only [x, smul_eq_mul]
    linarith only [hk', mul_le_mul_of_nonneg_right hr2 ht, congrArg (a * ·) (show r * p = 1 from inv_mul_cancel₀ hp0.ne')]
  · rw [integral_const_mul, integral_add' (hi.const_mul c) hj, integral_const_mul, integral_indicator_const d hA,
      smul_eq_mul, mul_assoc (C ^ k), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (add_le_add (mul_le_mul_of_nonneg_left hmom (by unfold c; positivity))
      (mul_le_mul_of_nonneg_right hP (by unfold d; positivity))).trans_eq ?_
    unfold c d
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel, mul_comm (Real.exp (-t)), mul_assoc (1 - r),
      ← Real.exp_add, add_neg_cancel_right]
    unfold x; rw [sub_eq_add_neg]; ring
end Shell
open Classical in
theorem uniformSiteSizeMomentStatement_holds (h₁ : hullClassRadiusTailStatement) (h₂ : localHullSubsetStatement)
    (h₃ : localHullMomentBound) (h₅ : StageStatesMeasurableStatement) (h₆ : chainMeasurabilityStatement) :
    uniformSiteSizeMomentStatement := by
  obtain ⟨CE, h₃⟩ := h₃
  have H := EventuallyInParameters.inter h₁ (EventuallyInParameters.inter h₂ h₃)
  refine HullTrees.EventuallyInParameters.mono_above H fun Tb hD => ?_
  have hc := hullDecayRate_pos_of_admissible hD
  obtain ⟨x₀, hx₀, hlog⟩ := ExponentialPowerBounds.exists_mul_log_le_half (4 * |CE Tb| / hullDecayRate Tb)
  refine ⟨x₀, ?_⟩; rintro y hy Kr hfit hF _ ⟨p₁, p₂, p₃⟩
  have hL1 : (1 : ℝ) ≤ ((Tb.stepParameters y).side : ℝ) := Nat.one_le_cast.mpr hfit.L_odd.pos
  have hs := (hF.s₁_pos hfit.a_ge).le
  obtain ⟨C, hC1, hCs⟩ := radius_sum_le (hullDecayRate Tb) ((Tb.stepParameters y).side : ℝ) hc hL1
  refine ⟨C, hC1, fun β K m T u n _ hlev z k hk => ?_⟩
  have hrun := hlev.chain; have hxy : y ≤ stageCoupling T u := (hrun.reads_flow.onFamily u hlev.le).le_coupling
  have hx : 1 ≤ stageCoupling T u := hx₀.trans (hy.trans hxy)
  have hlogx := hlog _ (hy.trans hxy); rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hlogx
  have hrx : (stageRange T u : ℝ) ≤ 2 * stageCoupling T u := (clusterRange_le_two_mul_rpow_hundredth hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hx (by norm_num)) (by norm_num))
  have hq : ∀ (s m : ℕ) [NeZero m], Measurable (stageState T s m) := fun s m _ => h₅ _ hfit T s m
  have : IsProbabilityMeasure (markedSampleLaw T β u n) :=
    (h₆.2.2 _ hfit hD.L_gt T hrun.cutoff_bottom hrun.marks β u n).1
  let E₀ := CE Tb; let ℓ := Tb.stepParameters y
  let Lr : ℝ := ℓ.side; let c := hullDecayRate Tb
  have hL : 1 ≤ Lr := hL1
  have hlog : |E₀| * Real.log (stageCoupling T u) ≤ c * stageCoupling T u / 8 := by
    dsimp only [E₀, c]; linarith only [hlogx]
  have hloc (w) := (p₂ 1 β K m T u n hlev w).2 z; have hcl := p₁ 1 β K m T u n hlev z
  have hmom := p₃ 1 β K m T u n hlev z; have hc' : 0 < c := hc
  let μ := markedSampleLaw T β u n
  set x : ℝ := stageCoupling T u; set r : ℝ := (stageRange T u : ℝ)
  have hr0 : 0 < r := Nat.cast_pos.mpr (clusterRange_pos_of_pos (zero_lt_one.trans_le hx))
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have hY (b : Finset (TorusSite n)) : MeasurableSet {w : MarkedSample ℓ u n | hullSet T u n w = b} :=
    hq u n (measurable_snd (MeasurableFibres.measurableSet_sigma_fst (fun Y => Y = b)) : MeasurableSet {q : StageState T u n | q.2.1 = b})
  obtain ⟨B, hB⟩ := HullMeans.localWeight_bounded T Kr.s₁ hs u n
  let Φ := fun i : ℕ => localWeight T Kr.s₁ u n z ((i : ℝ) + 1)
  let S := fun i : ℕ => {w | z ∈ hullSet T u n w ∧ hullRadius (stageRange T u) (hullSet T u n w) z = i}
  let term := fun i : ℕ => (S i).indicator (fun w => Φ i w ^ k)
  have hSm (i) : MeasurableSet (S i) :=
    MeasurableFibres.measurableSet_predicate (hullSet T u n) hY fun Y => z ∈ Y ∧ hullRadius (stageRange T u) Y z = i
  have hΦm (i) : Measurable (Φ i) := HullMeans.measurable_localWeight T Kr.s₁ u n h₆.1 (hq 0) z _
  have hpiece (i) : Integrable (term i) μ := by
    refine Integrable.indicator ?_ (hSm i)
    refine Integrable.of_bound ((hΦm i).pow_const k).aestronglyMeasurable (B ^ k) (ae_of_all _ fun w => ?_)
    obtain ⟨h0, hle⟩ := hB z ((i : ℝ) + 1) w
    rw [Real.norm_of_nonneg (pow_nonneg h0 k)]; exact pow_le_pow_left₀ h0 hle k
  have decomposition : (fun w => siteSize T Kr.s₁ u n w z ^ k) = fun w => ∑ i ∈ Finset.range (n / 2 + 1), term i w := by
    funext w; by_cases h : z ∈ hullSet T u n w
    · let i := hullRadius (stageRange T u) (hullSet T u n w) z
      have hiD : i ∈ Finset.range (n / 2 + 1) := by
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact Finset.sup_le fun b _ => (TorusFields.supDist_le_iff z b _).mpr fun _ => ZMod.natAbs_valMinAbs_le _
      rw [Finset.sum_eq_single_of_mem i hiD]
      · simp only [term, Set.indicator_of_mem (show w ∈ S i from ⟨h, rfl⟩)]
        exact congrArg (· ^ k) (hloc w h).symm
      · exact fun j _ hj => Set.indicator_of_notMem (show w ∉ S j from fun hw => hj hw.2.symm) _
    · have he : siteSize T Kr.s₁ u n w z = 0 := dif_neg h; simp [he, zero_pow (by omega : k ≠ 0), term, S, h]
  rw [decomposition]; refine ⟨integrable_finsetSum _ fun i _ => hpiece i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hpiece i]
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (hCs x _ k _ hx hlog)
  let p := 4 * (Lr * (96 * (x + i))) ^ 4
  have hΛ : (Lr * (16 * ((i : ℝ) + 1) + 40 * r)) ^ 4 ≤ p := by
    have hi : 16 * ((i : ℝ) + 1) + 40 * r ≤ 96 * (x + i) := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h4 : (1 : ℝ) ≤ 4 := by norm_num
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi (by positivity)) 4).trans
      (le_mul_of_one_le_left (by positivity) h4)
  have hp : 2 ≤ p := by
    have h1 : 1 ≤ Lr * (96 * (x + i)) := one_le_mul_of_one_le_of_one_le hL (by linarith [Nat.cast_nonneg (α := ℝ) i])
    unfold p; linarith [show 1 ≤ (Lr * (96 * (x + i))) ^ 4 from one_le_pow₀ h1]
  have hSP : μ.real (S i) ≤ Real.exp (-(c * x * (1 + (i : ℝ) / r))) := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hcl i); exact fun w hw => ⟨hw.1, hw.2.ge⟩
  have hix : (i : ℝ) ≤ 2 * x * (i / r) := by
    rw [← mul_div_assoc, le_div_iff₀ hr0]; linarith [mul_le_mul_of_nonneg_right hrx (Nat.cast_nonneg (α := ℝ) i)]
  have ht2 : -(c * x * (1 + (i : ℝ) / r) / 2) ≤ -(c * x / 2) - c / 4 * i := by
    linarith [mul_le_mul_of_nonneg_left hix hc'.le]
  refine le_trans (shell_moment_le μ (hΦm i) (fun w => (hB z _ w).1) (fun w => (hB z _ w).2)
    (hSm i) hk hp (by positivity) (a := |E₀| * Real.log x) ?_ hSP) ?_
  · refine (hmom ((i : ℝ) + 1) (by positivity)).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self (CE Tb)) hlx) hΛ (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht2) (by positivity)
end YangMills.Construction.HullTrees
