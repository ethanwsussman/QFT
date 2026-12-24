import YangMills.Polymers.Contours.ColdRenormalizationStep
import YangMills.Polymers.Contours.TheExpansionReturns
import YangMills.Polymers.Frames.ThroughTheMovedChart
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
import YangMills.Polymers.Observables.FloorsOfTheLocalChainProof
import YangMills.Polymers.Contours.CountFloorCanBeMet
import YangMills.Polymers.Defects.BoxesByTheirCorners
import YangMills.Polymers.Contours.MatchingClasses
namespace YangMills.Construction.StepFloors
open RenormalizationStepParameters
set_option linter.unusedSectionVars false
open Filter Topology TorusLumps ResponseInTheExpansion.LocalChainFloorsAux
theorem tendsto_rpow_mul_exp_neg_rpow (A b α : ℝ) (hb : 0 < b) (hα : 0 < α) :
    Tendsto (fun x : ℝ => x ^ A * Real.exp (-(b * x ^ α))) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A / α) b hb).comp (tendsto_rpow_atTop hα)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, ← Real.rpow_mul hx.le, mul_div_cancel₀ _ hα.ne', neg_mul]
theorem eventually_mul_rpow_mul_exp_le (K A b α ε : ℝ) (hb : 0 < b) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K * (x ^ A * Real.exp (-(b * x ^ α))) ≤ ε := by
  exact ((tendsto_rpow_mul_exp_neg_rpow A b α hb hα).const_mul K).eventually (ge_mem_nhds (by simpa using hε))
theorem rpow_le_clusterRange {x : ℝ} : x ^ (1 / 100 : ℝ) ≤ clusterRange x := by
  simpa [clusterRange] using Nat.le_ceil (x ^ ((1 : ℝ) / 100))
theorem boxRadius_le_clusterRange (x : ℝ) : (boxRadius x : ℝ) ≤ clusterRange x := Nat.cast_le.mpr (Nat.div_le_self _ _)
theorem rpow_le_boxRadius (x : ℝ) : x ^ (1 / 100 : ℝ) / 2 ^ 11 - 1 ≤ boxRadius x := by
  have h1 := rpow_le_clusterRange (x := x)
  have h2 : (clusterRange x : ℝ) ≤ 2 ^ 11 * boxRadius x + 2 ^ 11 := by
    suffices h : clusterRange x ≤ 2 ^ 11 * boxRadius x + 2 ^ 11 by exact_mod_cast h
    · rw [boxRadius]; omega
  linarith [(h1.trans h2 : x ^ (1 / 100 : ℝ) ≤ 2 ^ 11 * boxRadius x + 2 ^ 11)]
theorem eventually_exp_boxRadius_le (K A b ε : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K * x ^ A * Real.exp (-(b * boxRadius x)) ≤ ε := by
  have h := eventually_mul_rpow_mul_exp_le (K * Real.exp b) A (b / 2 ^ 11) (1 / 100) ε (by positivity) (by norm_num) hε
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  refine le_trans ?_ hx; rw [mul_mul_mul_comm K (Real.exp b)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left (rpow_le_boxRadius x) hb.le]
theorem eventually_exp_clusterRange_le (K A b ε : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, K * x ^ A * Real.exp (-(b * clusterRange x)) ≤ ε := by
  filter_upwards [eventually_exp_boxRadius_le K A b ε hK hb hε, eventually_gt_atTop 0] with x h hx
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (boxRadius_le_clusterRange x) hb.le))) (by positivity)).trans h
theorem eventually_le_rpow (K α : ℝ) (hα : 0 < α) : ∀ᶠ x : ℝ in atTop, K ≤ x ^ α :=
  (tendsto_rpow_atTop hα).eventually_ge_atTop K
theorem eventually_le_clusterRange (K : ℝ) : ∀ᶠ x : ℝ in atTop, K ≤ clusterRange x := by
  filter_upwards [eventually_le_rpow K (1 / 100) (by norm_num)] with x hx using hx.trans rpow_le_clusterRange
theorem eventually_le_boxRadius (K : ℝ) : ∀ᶠ x : ℝ in atTop, K ≤ boxRadius x := by
  filter_upwards [eventually_le_rpow (2 ^ 11 * (K + 1)) (1 / 100) (by norm_num)] with x hx
  linarith [rpow_le_boxRadius x]
theorem eventually_clusterRange_pow_mul_log_le (C : ℝ) (hC : 0 < C) (k : ℕ) (e : ℝ)
    (he : ((k : ℝ) + 1) / 100 < e) : ∀ᶠ x : ℝ in atTop, C * (clusterRange x : ℝ) ^ k * Real.log x ≤ x ^ e := by
  have hβ : 0 < e - (k : ℝ) / 100 := by linarith
  filter_upwards [eventually_mul_log_pow_le_rpow 1 hβ (C * 2 ^ k), eventually_ge_atTop 1]
    with x hl hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx; rw [pow_one] at hl
  calc C * (clusterRange x : ℝ) ^ k * Real.log x
      ≤ C * (2 ^ k * x ^ ((k : ℝ) / 100)) * Real.log x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (TorusLumps.clusterRange_pow_le hx k) hC.le) (Real.log_nonneg hx)
    _ = C * 2 ^ k * Real.log x * x ^ ((k : ℝ) / 100) := by ring
    _ ≤ x ^ e := by
      simpa only [← Real.rpow_add hx0, sub_add_cancel] using
        mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx0.le ((k : ℝ) / 100))
theorem eventually_rpow_le_mul (α b : ℝ) (hα : α < 1) (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, x ^ α ≤ b * x := by
  simpa only [one_mul, Real.rpow_one] using eventually_mul_rpow_le_mul_rpow hα 1 hb
theorem eventually_clusterRange_close (D : ℝ) (hD : 0 ≤ D) : ∀ᶠ x : ℝ in atTop, ∀ x' : ℝ, |x' - x| ≤ D →
      clusterRange x ≤ clusterRange x' + 1 ∧ clusterRange x' ≤ clusterRange x + 1 := by
  have hhalf : ∀ᶠ x : ℝ in atTop, D ≤ (x / 2) ^ (99 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (y := 99 / 100) (by norm_num)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).eventually_ge_atTop D
  filter_upwards [hhalf, eventually_ge_atTop (2 * D + 2)] with x hh hx x' hx'
  have hab := abs_le.1 hx'
  have hbound (y : ℝ) (hy : x / 2 ≤ y) : D ≤ 100 * y ^ ((99 : ℝ) / 100) :=
    hh.trans ((Real.rpow_le_rpow (by linarith) hy (by norm_num)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (by norm_num)))
  exact ⟨clusterRange_le_add_one_of_le_add (by linarith) (by linarith) (by linarith) (hbound x' (by linarith)),
    clusterRange_le_add_one_of_le_add (by linarith) (by linarith) (by linarith) (hbound x (by linarith))⟩
theorem exists_pow_mul_exp_le (d : ℕ) (n₁ b : ℝ) (hn : 0 < n₁) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, (1 + (m : ℝ) / n₁) ^ d * Real.exp (-(b * m)) ≤ K := by
  have ht := (ExponentialPowerBounds.tendsto_shifted_pow_mul_exp_neg d (1 / n₁ ^ d) n₁ hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K, hK⟩ := ht.bddAbove_range; refine ⟨max 1 K, lt_max_of_lt_left one_pos, fun m => ?_⟩
  refine le_trans (le_of_eq ?_) ((hK (Set.mem_range_self m)).trans (le_max_right _ _))
  simp only [Function.comp_apply]
  rw [show 1 + (m : ℝ) / n₁ = (m + n₁) / n₁ by field_simp <;> ring, div_pow]
  ring
variable {T : ParameterAssignment}
theorem lam_pos (h : T.Admissible) : 0 < T.lam := h.chain.2.2.1
theorem N_pos (h : T.Admissible) (k : ℕ) : 0 < T.N k := h.chain.2.2.2.2.2.2.2.1 k
theorem E_pos (h : T.Admissible) : 0 < T.E := (h.fits _ le_rfl).E_pos
theorem gasRate_pos (h : T.Admissible) : 0 < T.gasRate := h.gasRate_pos
theorem n₁_pos (h : T.Admissible) : 0 < T.n₁ := (h.fits _ le_rfl).n₁_pos
section Conditions
variable (h : T.Admissible) {C c : ℝ} (hC : 0 < C)
include h hC
theorem eventually_exp_boxRadius_le_threshold : ∀ᶠ x : ℝ in atTop,
    C * Real.exp (-(T.δc / 4 * boxRadius x)) ≤ 2⁻¹ ^ 10 * T.threshold := by
  have h1 := h.δc_pos; have h2 := h.σ_pos
  filter_upwards [eventually_exp_boxRadius_le C 0 (T.δc / 4) (2⁻¹ ^ 10 * T.threshold) hC.le
    (by positivity) (by positivity)] with x hx
  simpa using hx
theorem eventually_log_bounds : ∀ᶠ x : ℝ in atTop, C * (clusterRange x : ℝ) ^ 8 * Real.log x ≤ x ^ (1 / 10 : ℝ) ∧
    C * (clusterRange x : ℝ) ^ 12 * Real.log x ≤ x ^ (1 / 6 : ℝ) ∧ x ^ (1 / 6 : ℝ) ≤ T.gasRate * x := by
  filter_upwards [eventually_clusterRange_pow_mul_log_le C hC 8 (1 / 10) (by norm_num),
    eventually_clusterRange_pow_mul_log_le C hC 12 (1 / 6) (by norm_num),
    eventually_rpow_le_mul (1 / 6) T.gasRate (by norm_num) (gasRate_pos h)] with x h1 h2 h3
  exact ⟨h1, h2, h3⟩
theorem eventually_shift_bounds : ∀ᶠ x : ℝ in atTop, 200 * T.B ≤ x ∧ ∀ x' : ℝ, |x' - x| ≤ 2 * T.B →
    x ≤ 1.01 * x' ∧ x' ≤ 1.01 * x ∧ clusterRange x ≤ clusterRange x' + 1 ∧ clusterRange x' ≤ clusterRange x + 1 := by
  have hB := h.B_ge
  filter_upwards [eventually_clusterRange_close (2 * T.B) (by linarith),
    eventually_ge_atTop (400 * T.B)] with x h1 h2
  refine ⟨by linarith, fun x' hx' => ?_⟩; have hab := abs_le.1 hx'
  have := h1 x' hx'; exact ⟨by linarith [hab.1], by linarith [hab.2], this.1, this.2⟩
theorem eventually_error_sum_le (hc : 0 < c) : ∀ᶠ x : ℝ in atTop, C * x ^ (-(1 / 2 : ℝ)) +
      (C * x * Real.exp (-(T.δc / 8 * boxRadius x)) + Real.exp (-(T.gasRate * x / 2))) * C +
      x ^ C * Real.exp (-(c * clusterRange x)) ≤ min 1 (T.E / 64) := by
  have hE := E_pos h; have hδ := h.δc_pos
  have hch := gasRate_pos h
  set ε : ℝ := min 1 (T.E / 64) / 4 with hε
  have hε0 : 0 < ε := by positivity [(lt_min one_pos (by positivity) : 0 < min 1 (T.E / 64))]
  filter_upwards [((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul C).eventually
    (ge_mem_nhds (show C * 0 < ε by simpa using hε0)),
    eventually_exp_boxRadius_le (C * C) 1 (T.δc / 8) ε (by positivity) (by positivity) hε0,
    eventually_mul_rpow_mul_exp_le C 0 (T.gasRate / 2) 1 ε (by positivity) one_pos hε0,
    eventually_exp_clusterRange_le 1 C c ε zero_le_one hc hε0] with x h1 h2 h3 h4
  simp only [Real.rpow_zero, one_mul, Real.rpow_one] at h2 h3 h4
  rw [div_mul_eq_mul_div] at h3; linarith only [h1, h2, h3, h4, hε]
theorem eventually_decay_bounds : ∀ᶠ x : ℝ in atTop,
    16 * T.rt * boxRadius x + 16 * T.rt ≤ x ^ (1 / 90 : ℝ) ∧ x ^ (1 / 90 : ℝ) ≤ T.gasRate * x ∧
    ∀ n : ℕ, x ^ C * (1 + (n : ℝ) / T.n₁) ^ 16000 * Real.exp (-(1 / 4 * (T.gasRate * x + T.rt * n / 2 ^ 8))) ≤ 1 := by
  have hrt := h.rt_pos; have hch := gasRate_pos h
  obtain ⟨K, hK, hbound⟩ := exists_pow_mul_exp_le 16000 T.n₁ (T.rt / 2 ^ 10) (n₁_pos h) (by positivity)
  have hcmp := eventually_log_polynomial_le_rpow 1
    (by norm_num : (1 : ℝ) / 100 < 1 / 90) (by norm_num : (0 : ℝ) < 1 / 90)
    (by norm_num) (32 * T.rt) (16 * T.rt) 0 0
  filter_upwards [hcmp, eventually_rpow_le_mul (1 / 90) T.gasRate (by norm_num) hch,
    eventually_mul_rpow_mul_exp_le K C (T.gasRate / 4) 1 1 (by positivity) one_pos one_pos,
    eventually_gt_atTop 0] with x h1 h3 h4 hx0
  refine ⟨?_, h3, fun n => ?_⟩
  · have hr := (boxRadius_le_clusterRange x).trans (TorusLumps.clusterRange_le_rpow_hundredth_add_one hx0.le)
    simp only [zero_mul, add_zero] at h1; linarith [mul_le_mul_of_nonneg_left hr hrt.le]
  · have hxC : 0 < x ^ C := Real.rpow_pos_of_pos hx0 _; simp only [Real.rpow_one] at h4
    rw [show -(1 / 4 * (T.gasRate * x + T.rt * n / 2 ^ 8)) =
      -(T.gasRate / 4 * x) + -(T.rt / 2 ^ 10 * n) by ring, Real.exp_add, mul_mul_mul_comm]
    rw [mul_comm K] at h4; exact (mul_le_mul_of_nonneg_left (hbound n) (by positivity)).trans h4
theorem eventually_tail_sum_le : ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, (clusterRange x : ℝ) - 1 ≤ 64 * m →
    4 * Real.exp (-(15 / 16 * T.rt * m / 2 ^ 5)) + 3 * Real.exp (-(T.gasRate * x) - T.rt * m / 2 ^ 8) +
        2 * x * T.N 0 * Real.exp (-(T.δ₁ * m / 2)) ≤ Real.exp (-(T.rt / 2 ^ 12 * m)) := by
  have hrt := h.rt_pos; have hch := gasRate_pos h
  have hδ := h.chain.1; have hN := N_pos h 0
  have hrtδ : T.rt ≤ T.δ₁ / 2 ^ 20 := by linarith [h.rt_le, h.δc_le]
  -- All three tails have the same spare exponential factor once the range is large.
  filter_upwards [eventually_le_clusterRange 2, eventually_ge_atTop 1,
    eventually_exp_clusterRange_le (7 + 2 * T.N 0) 1 (T.rt / 2 ^ 20) 1
      (by positivity) (by positivity) one_pos] with x hr hx hsmall m hm
  rw [Real.rpow_one] at hsmall
  have hx0 : 0 ≤ x := zero_le_one.trans hx; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hR : T.rt * clusterRange x ≤ 128 * (T.rt * m) := by
    have hle : (clusterRange x : ℝ) ≤ 128 * m := by linarith
    linarith [mul_le_mul_of_nonneg_left hle hrt.le]
  let z := Real.exp (-(T.rt / 2 ^ 20 * clusterRange x)); let e := Real.exp (-(T.rt / 2 ^ 12 * m))
  have bound {u : ℝ} (hu : u ≤ -(T.rt * (m : ℝ) / 2 ^ 8)) : Real.exp u ≤ z * e := by
    unfold z e; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hu, hR, mul_nonneg hrt.le hm0])
  have htail : -(T.δ₁ * (m : ℝ) / 2) ≤ -(T.rt * m / 2 ^ 8) := by
    linarith only [mul_le_mul_of_nonneg_right hrtδ hm0, mul_nonneg hδ.le hm0]
  have he : 0 ≤ e := (Real.exp_pos _).le
  calc _ ≤ 4 * (z * e) + 3 * (z * e) + 2 * x * T.N 0 * (z * e) := by
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left (bound (by linarith [mul_nonneg hrt.le hm0])) (by norm_num))
            (mul_le_mul_of_nonneg_left (bound (by linarith [mul_nonneg hch.le hx0])) (by norm_num)))
            (mul_le_mul_of_nonneg_left (bound htail) (by positivity))
    _ = (7 + 2 * x * T.N 0) * z * e := by ring
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (show 7 + 2 * x * T.N 0 ≤ (7 + 2 * T.N 0) * x by linarith)
        (Real.exp_pos _).le).trans hsmall) he
    _ = _ := one_mul _
end Conditions
theorem eventuallyAbove :
  ∀ T : ParameterAssignment, T.Admissible → ∀ C c : ℝ, 0 < C → 0 < c → ∃ y : ℝ, ∀ x : ℝ, y ≤ x →
    T.FloorConditions C c x := fun T h C c hC hc => by
  suffices key : ∀ᶠ x : ℝ in atTop, T.FloorConditions C c x from eventually_atTop.1 key
  filter_upwards [eventually_le_boxRadius 16, eventually_le_boxRadius C, eventually_exp_boxRadius_le_threshold h hC,
    eventually_le_clusterRange C,
    eventually_exp_clusterRange_le C C c 1 hC.le hc one_pos, eventually_log_bounds h hC,
    eventually_shift_bounds h hC, eventually_error_sum_le h hC hc, eventually_decay_bounds h hC,
    eventually_tail_sum_le h hC] with x h16 hCbox hCold hRange hTail hLog hStable hError hGas hChain
  exact ⟨⟨by exact_mod_cast h16, hCbox⟩, hCold, hRange, hTail, hLog, hStable, hError, hGas, hChain⟩
theorem floor_lower_bounds {T : ParameterAssignment} {C c x : ℝ} (hT : T.Admissible)
    (h : T.FloorConditions C c x) : 3 ≤ x ∧ 1 ≤ Real.log x := by
  have hx : 3 ≤ x := by linarith [h.stable_nearby.1, hT.B_ge]
  exact ⟨hx, (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])⟩
theorem floor_tail_le_one {T : ParameterAssignment} {C c x A a b : ℝ} (h : T.FloorConditions C c x) (hx : 1 ≤ x)
    (hC : 0 ≤ C) (hA : A ≤ C) (ha : a ≤ C) (hb : c ≤ b) : A * x ^ a * Real.exp (-(b * clusterRange x)) ≤ 1 := by
  have hx0 := zero_le_one.trans hx; refine le_trans ?_ h.polynomial_tail
  exact mul_le_mul (mul_le_mul hA (Real.rpow_le_rpow_of_exponent_le hx ha) (by positivity) hC)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))))
    (Real.exp_pos _).le (by positivity)
theorem cold_tail_le {T : ParameterAssignment} {C c x : ℝ} (h : T.Admissible) (f : T.FloorConditions C c x)
    (hC : T.N 0 * T.threshold ≤ C) : T.N 0 * T.threshold * Real.exp (-(T.δ₁ * boxRadius x)) ≤ T.threshold / 512 := by
  have hσ := h.σ_pos; have hN := N_pos h 0
  have hδ : T.δc / 4 ≤ T.δ₁ := by linarith [h.δc_le, h.δc_pos]
  refine le_trans ?_ (f.cold_tail.trans (by linarith))
  exact mul_le_mul hC (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))))
    (Real.exp_pos _).le ((mul_nonneg hN.le hσ.le).trans hC)
end YangMills.Construction.StepFloors

namespace YangMills.Construction.StepReturn
open RenormalizationStepParameters
def ExpansionHoldsAtAdmissibleParameters : Prop :=
  ∃ (sideMin : ℝ → ℕ) (rtMax : ChainParameters → ℝ) (thresholdMax : ChainParameters → ℝ → ℝ)
    (sizeMin : ChainParameters → ℝ → ℝ → ℕ) (csMin : ChainParameters → ℝ → ℝ → ℝ),
    (∀ P, 0 < rtMax P) ∧ (∀ P r, 0 < thresholdMax P r) ∧
      ∀ T : ParameterAssignment, T.Admissible → sideMin T.coupling ≤ T.side → T.rt ≤ rtMax T.toChainParameters →
        T.threshold ≤ thresholdMax T.toChainParameters T.rt → sizeMin T.toChainParameters T.rt T.threshold ≤ T.n₀ →
        csMin T.toChainParameters T.rt T.threshold ≤ T.Cs → T.ColdStepHolds →
        ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ExpansionReturnsAt (T.stepParameters y)
end YangMills.Construction.StepReturn

namespace YangMills.Construction.ClusterExpansionOfAStep
open RenormalizationStepParameters
def ParameterChoiceMeetsClassSum : Prop :=
  ∀ (T : ParameterAssignment), T.Admissible → ∀ CE c y : ℝ, 0 ≤ CE → T.floorMin ≤ y →
    (∀ x, y ≤ x → T.FloorConditions (2 ^ 18 * CE + 2 ^ 17) c x) → ClassSumHypotheses (T.stepParameters y) T.cE CE

def ParametersCanBeChosen : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (cK κ δ₁ : ℝ) (J₀ : ℕ), ∀ P : ColdStepAtMirrorFrames.StepParameters → Prop,
    ColdStepAtMirrorFrames.EventuallyInParameters P → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
      ∀ (C₀ : ℝ) (ceilRate : RenormalizationStepParameters.ChainParameters → ℝ) (ceilThreshold : RenormalizationStepParameters.ChainParameters → ℝ → ℝ)
        (floorN : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℕ) (floorCs : RenormalizationStepParameters.ChainParameters → ℝ → ℝ → ℝ)
        (floorK : ℕ → ℝ),
        (∀ D, 0 < ceilRate D) → (∀ D r, 0 < ceilThreshold D r) →
        ∃ T : RenormalizationStepParameters.ParameterAssignment, T.coupling = a ∧ T.coercivity = cK ∧ T.κ = κ ∧ T.δ₁ = δ₁ ∧
          T.baseDepth = J₀ ∧ T.side = L ∧ C₀ ≤ T.derivBound ∧ T.rt ≤ ceilRate T.toChainParameters ∧
          T.threshold ≤ ceilThreshold T.toChainParameters T.rt ∧ floorN T.toChainParameters T.rt T.threshold ≤ T.n₀ ∧
          floorCs T.toChainParameters T.rt T.threshold ≤ T.Cs ∧ (∀ k, floorK k ≤ T.N k) ∧ T.Admissible ∧ T.HoldsFrom P

open TorusLumps RenormalizationStepParameters
theorem parameterFamilyMeetsClassSum_holds : ParameterChoiceMeetsClassSum := fun T hT CE c y hCE hy hfl => by
  have hy1 : (1 : ℝ) ≤ y := by
    have h1 : T.floorMin ≤ y := hy; have h2 : (2 : ℝ) ^ 1600 ≤ T.floorMin := le_max_right _ _
    exact (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ 1600).trans (h2.trans h1)
  have hthr : 0 < T.threshold ^ 2 := by have := hT.σ_pos; positivity
  have hrate : classSumRate (T.stepParameters y) T.cE = T.gasRate := by
    simp only [classSumRate, ParameterAssignment.gasRate, ParameterAssignment.stepParameters]; ring
  refine
    { cE_pos := hT.cE_pos
      CE_nonneg := hCE
      κ₁_le := min_le_left _ _
      κ₁_le_cE := ?_
      range_ge := ?_
      log_bound := ?_
      root_le_rate := ?_
      coupling_shift := ?_ }
  · show T.κ₁ * T.threshold ^ 2 ≤ T.cE / 4
    have h : T.κ₁ ≤ T.cE / (4 * T.threshold ^ 2) := min_le_right _ _
    calc T.κ₁ * T.threshold ^ 2 ≤ T.cE / (4 * T.threshold ^ 2) * T.threshold ^ 2 :=
          mul_le_mul_of_nonneg_right h hthr.le
      _ = T.cE / 4 := by
          have hthr0 : T.threshold ≠ 0 := hT.σ_pos.ne'; field_simp
  · have h6 := (hfl y le_rfl).range_ge
    have h7 : (2 : ℝ) ^ 17 ≤ (clusterRange y : ℝ) := by linarith [(show (0 : ℝ) ≤ 2 ^ 18 * CE by positivity)]
    have h8 : (2 ^ 17 : ℕ) ≤ clusterRange y := by exact_mod_cast h7
    show 2 ^ 16 + 1 ≤ clusterRange y; omega
  · intro x hx; have h8 := (hfl x (hx : y ≤ x)).log_powers.2.1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (hy1.trans hx)
    have hb : 0 ≤ (clusterRange x : ℝ) ^ 12 * Real.log x := by positivity
    suffices 2 ^ 18 * CE * ((clusterRange x : ℝ) ^ 12 * Real.log x) ≤
        (2 ^ 18 * CE + 2 ^ 17) * ((clusterRange x : ℝ) ^ 12 * Real.log x) by nlinarith
    · exact mul_le_mul_of_nonneg_right (by norm_num) hb
  · exact fun x hx => hrate.symm ▸ (hfl x hx).log_powers.2.2
  · exact fun x x' hx hxx => and_left_comm.mp ((hfl x hx).stable_nearby.2 x' hxx)

open BlockAverages LumpContours HoleBounds ColdChain ColdStepAtMirrorFrames
theorem ParameterChoice.one_le_expansionConstant {Cs Na rt n₁ : ℝ} (hCs : 0 ≤ Cs) (hNa : 0 ≤ Na) :
    1 ≤ expansionConstant Cs Na rt n₁ := (one_le_baseConstant hCs).trans (baseConstant_le_expansionConstant hCs hNa)
theorem parametersCanBeChosen_holds (hK : ChainCoercivity)
    (hB : holeSavingStatement) (hA : ColdChainAtSmallCoordinates) (hG : AdmissibleParametersExist) :
    ParametersCanBeChosen := fun a ha => by
  obtain ⟨cK, hcK0, hcK1, LK, hK⟩ := hK
  obtain ⟨κ, hκ0, hκ8, hB⟩ := hB a ha
  obtain ⟨δ₁, hδ₁, LA, hA⟩ := hA a (by linarith)
  obtain ⟨Jf1, hJ1⟩ := hB 1 le_rfl
  obtain ⟨Jf2, hJ2⟩ := hB (9 / 8) (by norm_num)
  let J₀ := max Jf1 Jf2
  obtain ⟨LB1, hB1⟩ := hJ1 J₀ (le_max_left _ _)
  obtain ⟨LB2, hB2⟩ := hJ2 J₀ (le_max_right _ _)
  refine ⟨cK, κ, δ₁, J₀, fun Q hQ => ?_⟩; obtain ⟨LC, hC⟩ := hQ a ha
  refine ⟨max (max (max LK LA) (max LB1 LB2)) (max LC (max (2 ^ 40) (11 * 2 ^ 12 * J₀ + 1))),
    fun L hodd hL C₀ ceilRt ceilσ floorN floorCs floorK hr hs => ?_⟩
  simp only [max_le_iff] at hL; obtain ⟨⟨⟨hLK, hLA⟩, hLB1, hLB2⟩, hLC, hL40, hLJ⟩ := hL
  have hL16 : 2 ^ 16 ≤ L := le_trans (by norm_num) hL40
  have hLpos := hodd.pos; have hnz : NeZero L := ⟨hLpos.ne'⟩
  obtain ⟨lam, ρA, σA, cg, N, hNfloor, hchain₂⟩ := hA L hodd hLA floorK
  obtain ⟨c, hc1, -, hc3, hc4, hc5, hc6, hc7, hcH⟩ := hG a δ₁ L lam ρA σA cg N ha hodd hchain₂
  have hchain : ColdChainConstants a δ₁ L c.lam c.ρA c.σA c.cg c.N := by rwa [hc3, hc4, hc5, hc6, hc7]
  have hN0 : 0 < c.N 0 := hchain.2.2.2.2.2.2.2.1 0
  have hρA : 0 < c.ρA := hchain.2.2.2.1; have hσA : 0 < c.σA := hchain.2.2.2.2.2.1
  have hδc0 : 0 < c.δ₂ := hcH.classical.1.2.2.2.1
  have hδc1 : c.δ₂ ≤ δ₁ / 2 ^ 6 := by
    have := hcH.inequalities.2.1; rw [hc1] at this; linarith
  obtain ⟨Ct₀, hC⟩ := hC L hodd hLC c hcH; let Ct := max Ct₀ 1
  obtain ⟨κ₀, hκ₀0, hC⟩ := hC Ct (le_max_left _ _); obtain ⟨g⟩ := lumpGridExists L hL16
  let D : ChainParameters :=
    { coupling := a, coercivity := cK, κ := κ, δ₁ := δ₁, baseDepth := J₀, side := L, side_ne := hnz,
      grid := g, lam := c.lam, ρA := c.ρA, σA := c.σA, cg := c.cg, N := c.N, δc := c.δ₂ }
  obtain ⟨rt, hrtdef⟩ : ∃ rt : ℝ, rt = min (min κ₀ (c.δ₂ / 2 ^ 14)) (ceilRt D) := ⟨_, rfl⟩
  have hrt0 : 0 < rt := hrtdef.symm ▸ lt_min (lt_min hκ₀0 (by positivity)) (hr D)
  obtain ⟨⟨hrt1, hrt3⟩, hrt2⟩ := (le_min_iff.mp hrtdef.le).imp le_min_iff.mp id
  obtain ⟨η₀, hη₀, hC⟩ := hC rt hrt0 hrt1; let η₃ := min 1 η₀
  have hη0 : 0 < η₃ := lt_min one_pos hη₀; have hη1 : η₃ ≤ 1 := min_le_left _ _
  obtain ⟨nss, hC⟩ := hC η₃ hη0 hη1 (min_le_right _ _)
  obtain ⟨σ₀, hσ₀, hC⟩ := hC nss le_rfl; obtain ⟨s1, hs1, hB1⟩ := hB1 L hodd hLB1 g
  obtain ⟨s2, hs2, hB2⟩ := hB2 L hodd hLB2 g
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = min (min (min σ₀ s1) (min s2 (min (ceilσ D rt) (min 1 (1 / (2 ^ 10 * (L : ℝ) * (c.N 0 + 1)))))))
      (min (c.σA / 2) (min (c.ρA / (2 * c.N 0 + 1)) (c.σA / (8 * c.N 0 + 2)))) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by
    rw [hσdef]
    exact lt_min (lt_min (lt_min hσ₀ hs1) (lt_min hs2 (lt_min (hs D rt) (lt_min one_pos (by positivity)))))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have bounds := hσdef.le; simp only [le_min_iff] at bounds
  obtain ⟨⟨⟨hσa, hσb⟩, hσc, hσd, hσ1, hσL⟩, hσe, hσf, hσg⟩ := bounds
  obtain ⟨cE1, hcE1, hB1⟩ := hB1 σ hσ0 hσb; obtain ⟨cE2, hcE2, hB2⟩ := hB2 σ hσ0 hσc
  obtain ⟨p, hp⟩ := ColdStepAtMirrorFrames.existsCutoff_holds (σ / 64) (by positivity)
  obtain ⟨Cs₀, hC⟩ := hC σ hσ0 hσa p hp
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = max (max Cs₀ 1) (floorCs D rt σ) := ⟨_, rfl⟩
  have hCsa : Cs₀ ≤ Cs := hCsdef.symm ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCsb : floorCs D rt σ ≤ Cs := hCsdef.symm ▸ le_max_right _ _
  have hCs : 0 < Cs := hCsdef.symm ▸ lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_left _ _))
  have hBv : 1 ≤ expansionConstant Cs (maxOfFirstFour c.N) rt ((L : ℝ) ^ (1 / 640 : ℝ)) :=
    ParameterChoice.one_le_expansionConstant hCs.le (hN0.le.trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨m₀, hC⟩ := hC Cs hCsa (4 * expansionConstant Cs (maxOfFirstFour c.N) rt ((L : ℝ) ^ (1 / 640 : ℝ)))
    (by linarith)
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀ : ℕ, n₀ = max (max m₀ 4096) (floorN D rt σ) := ⟨_, rfl⟩
  obtain ⟨⟨hn₀a, hn₀b⟩, hn₀c⟩ := (max_le_iff.mp hn₀def.ge).imp max_le_iff.mp id
  obtain ⟨C₁, hC⟩ := hC n₀ hn₀a; let CE := max C₁ 1
  obtain ⟨y₀, hC⟩ := hC CE (le_max_left _ _)
  let yC := max y₀ 1; have hyC : 1 ≤ yC := le_max_right _ _
  let T : ParameterAssignment :=
    { toChainParameters := D, rt := rt, η₃ := η₃, Ct := Ct, threshold := σ, cutoff := p, Cs := Cs,
      cE := min cE1 cE2, n₀ := n₀, CE := CE, yC := yC, derivBound := max (2 ^ 6 * (a + 1)) C₀ }
  have hcE : 0 < min cE1 cE2 := lt_min hcE1 hcE2
  have hCder : 2 ^ 6 * (a + 1) ≤ T.derivBound := le_max_left _ _
  have hTB : 1 ≤ T.B := hBv; have hE1 : 1 ≤ T.E := show 1 ≤ 4 * T.B by linarith only [hTB]
  have hE := zero_lt_one.trans_le hE1
  have fits (y : ℝ) (hy : T.floorMin ≤ y) : (T.stepParameters y).Admissible := by
    unfold ParameterAssignment.floorMin at hy; obtain ⟨h1, h2⟩ := max_le_iff.mp hy
    exact
      { a_ge := ha
        L_odd := hodd
        L_ge := hL16
        σ_pos := hσ0
        κ_pos := hκ0
        κ_le := hκ8
        κ₁_pos := lt_min (div_pos hκ0 (by norm_num)) (div_pos hcE (mul_pos (by norm_num) (pow_pos hσ0 _)))
        rt_pos := hrt0
        n₁_pos := Real.rpow_pos_of_pos (by exact_mod_cast hLpos : (0 : ℝ) < L) _
        E_pos := hE
        E_ge := hE1
        depth_lt := hLJ
        E₃_pos := div_pos hE hη0
        B_pos := zero_lt_one.trans_le hTB
        Cder_ge := (show 1 ≤ 2 ^ 6 * (a + 1) by linarith only [ha]).trans hCder
        n₀_ge := hn₀b
        y₁_ge := hyC.trans h1
        range_ge := TorusLumps.le_clusterRange_of_nat_pow_le (m := 2 ^ 16) (x := y) (by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
          exact h2) }
  refine ⟨T, rfl, rfl, rfl, rfl, rfl, rfl, le_max_right _ _, hrt2, hσd, hn₀c, hCsb, ?_, ?_, ?_⟩
  · exact fun k => show floorK k ≤ c.N k from hc7.symm ▸ hNfloor k
  · exact
    { a_ge := ha
      cK_pos := hcK0
      cK_le := hcK1
      coercive := hK a L ha hodd hLK
      κ_pos := hκ0
      δ₁_pos := hδ₁
      L_odd := hodd
      L_ge := hL40
      L_gt := hLJ
      chain := hchain
      δc_pos := hδc0
      δc_le := hδc1
      rt_pos := hrt0
      rt_le := hrt3
      η₃_pos := hη0
      η₃_le := hη1
      Ct_pos := zero_lt_one.trans_le (le_max_right Ct₀ 1)
      σ_pos := hσ0
      σ_one := hσ1
      σ_L := (le_div_iff₀' (by positivity)).mp hσL
      σ_le := (le_div_iff₀' (by norm_num)).mp hσe
      ρ_le := show 2 * c.N 0 * σ + 2 * (σ / 64) ≤ c.ρA by
        linarith [((le_div_iff₀ (by positivity)).1 hσf : σ * (2 * c.N 0 + 1) ≤ c.ρA)]
      cold_le := show 9 / 8 * σ + 4 * (2 * c.N 0 * σ + 2 * (σ / 64)) ≤ c.σA by
        linarith [((le_div_iff₀ (by positivity)).1 hσg : σ * (8 * c.N 0 + 2) ≤ c.σA)]
      hole_one := hB1 _ (min_le_left cE1 cE2)
      hole_more := hB2 _ (min_le_right cE1 cE2)
      cE_pos := hcE
      cut := hp
      Cs_pos := hCs
      B_ge := hTB
      n₀_ge := hn₀b
      CE_pos := zero_lt_one.trans_le (le_max_right C₁ 1)
      yC_ge := hyC
      Cder_ge := hCder
      fits := fits }
  · exact ⟨c, nss, ⟨hc1, rfl, rfl, rfl, rfl, rfl, rfl, hcH⟩, fun y hy => hC y ((le_max_left y₀ 1).trans hy)⟩
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.CouplingUniqueness
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
open YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters
def SameColdForm (ℓ : StepParameters) (t : ℕ) (x' x'' : ℝ) (f' f'' : LocalDensity) : Prop := ∀ n [NeZero n], ℓ.n₀ ≤
    n → ∀ W : TorusField n, IsCold ℓ.threshold W → -x' * actionAtLevel ℓ.coupling ℓ.side t Finset.univ W +
    ∑ y, centered f' n y W = -x'' * actionAtLevel ℓ.coupling ℓ.side t Finset.univ W + ∑ y, centered f'' n y W
def HasNoLimitFormTerm (f : LocalDensity) : Prop := ∀ A A' : Fin 4 → Fin 4 →
    imaginaryQuaternions, (∀ μ ν, A μ ν = - A ν μ) → (∀ μ ν, A' μ ν = - A' ν μ) → HasSum (limitFormTerm f A A') 0
def CouplingIsUnique : Prop := ∀ T : ParameterAssignment, T.Admissible → ∀ y : ℝ, T.floorMin ≤ y →
    ∀ (t : ℕ) (x' x'' C C' : ℝ) (f' f'' : LocalDensity), IsCurvatureFamily (T.stepParameters y) C f' →
    IsCurvatureFamily (T.stepParameters y) C' f'' → HasNoLimitFormTerm f' → HasNoLimitFormTerm f'' →
    SameColdForm (T.stepParameters y) (t + 1) x' x'' f' f'' → x' = x''
end YangMills.Construction.CouplingUniqueness

namespace YangMills.Construction
def CouplingUniqueness.ColdExpansionCouplingUnique : Prop := ∀ T : RenormalizationStepParameters.ParameterAssignment,
    T.Admissible → ∀ y : ℝ, T.floorMin ≤ y → ∀ (t : ℕ) (x' x'' : ℝ) (D : TorusLumps.TorusFunctional)
    (g' g'' : TorusLumps.LocalDensity), TorusLumps.ColdExpansion (T.stepParameters y) (t + 1) x' D g' →
    TorusLumps.ColdExpansion (T.stepParameters y) (t + 1) x'' D g'' → x' = x''
end YangMills.Construction

noncomputable section
namespace YangMills.Construction.PlaneFields
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
open YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters
def planeForm (μ ν : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  fun i j => if i = μ ∧ j = ν then 1 else if i = ν ∧ j = μ then -1 else 0
def LeastActionAtPlaneField : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (t n l : ℕ) [NeZero n] (X : imaginaryQuaternions) (μ ν : Fin 4), 64 ≤ n → ‖X‖ = 1 → μ < ν →
    2 * Real.pi * l / (n : ℝ) ^ 2 ≤ γ₀ → ∃ V : TorusField n, IsAbelianWithCurvature X (planeForm μ ν)
    (2 * Real.pi * l / (n : ℝ) ^ 2) V ∧ actionAtLevel T.coupling T.side (t + 1) Finset.univ V =
    ((n : ℝ) * (T.side : ℝ) ^ (t + 1)) ^ 4 * (1 - Real.cos (2 * Real.pi * l / ((n : ℝ) * (T.side : ℝ) ^ (t + 1)) ^ 2))
end YangMills.Construction.PlaneFields
end

namespace YangMills.Construction.TorusLumps
def TopOfConstantCurvatureChainIsAbelian : Prop := ∀ L : ℕ, Odd L → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ (F : BlockAverages.BlockFrame) (X : BlockAverages.imaginaryQuaternions) (μ ν : Fin 4) (n l : ℕ),
      F.blockSide = L → (∀ i, F.extent i = n) → 64 ≤ n → ‖X‖ = 1 → μ < ν → 2 * Real.pi * l / (n : ℝ) ^ 2 ≤ γ₀ →
      IsAbelianWithCurvature X (PlaneFields.planeForm μ ν) (2 * Real.pi * l / (n : ℝ) ^ 2)
        (ColdStepAtMirrorFrames.restrictToTorus n (ColdStepAtMirrorFrames.constantCurvatureChain F X μ ν l F.top))

open BlockAverages LumpContours
open scoped Classical in
variable {ℓ : StepParameters} {n : ℕ} [NeZero n] in
theorem exists_base_avoiding_boxes (hfit : ℓ.Admissible) (hLam : 11 * 2 ^ 12 * ℓ.baseDepth < ℓ.side)
    (W : (stepBlockFrame ℓ.side n).GaugeField 0) (y : (stepBlockFrame ℓ.side n).Cell) :
    ∃ c ∈ sitesBelow 0 y, ∀ B ∈ excludedBoxes ℓ.baseDepth
    (hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W) y, ∀ x ∈ B, ∀ i, x i ≠ c i := by
  set h := hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W with hh
  have hlump : ∀ l ∈ h, IsLump ℓ.grid l := fun l hl => by
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp; exact ⟨x, rfl⟩
  let T := excludedBoxes ℓ.baseDepth h y
  have hwidth : ∑ Z ∈ T, CornerBoxes.largestSide Z < ℓ.side := by
    refine (CornerBoxes.width_excluded (F := stepBlockFrame ℓ.side n) ℓ.grid ℓ.baseDepth h y
      hfit.L_odd hlump).trans_lt ?_
    change (2 ^ 15 + 2 * exclusionRadius ℓ.side ℓ.baseDepth) * ℓ.baseDepth < ℓ.side
    unfold exclusionRadius; split
    · assumption
    · omega
  obtain ⟨k, hk⟩ := hfit.L_odd
  let I := Finset.Icc (-(k : ℤ)) k
  let f (i : Fin 4) (z : ℤ) : ZMod ((stepBlockFrame ℓ.side n).period 0 i) := ((ℓ.side : ℤ) * siteCoords y i + z : ℤ)
  have hchoice (i) : ∃ z ∈ I, f i z ∉ (T.biUnion id).image fun x => x i := by
    have hper : ℓ.side ≤ (stepBlockFrame ℓ.side n).period 0 i := by
      change ℓ.side ≤ n * ℓ.side ^ 1
      rw [pow_one]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne n))
    have inv (z) (hz : z ∈ I) : (f i z - f i 0).valMinAbs = z := by
      unfold f; rw [add_zero, Int.cast_add, add_sub_cancel_left]
      have hzk : |z| ≤ (k : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz)
      exact BlockAverages.valMinAbs_intCast_of_small (p := (stepBlockFrame ℓ.side n).period 0 i) (A := z)
        (Or.inr (by omega))
    have hinj : Set.InjOn (f i) I := fun ⦃z⦄ hz ⦃w⦄ hw he => by rw [← inv z hz, he, inv w hw]
    have hcard : (I.image (f i)).card = ℓ.side := by
      rw [Finset.card_image_of_injOn hinj, hk]; simp only [I, Int.card_Icc]; omega
    have hlt : ((T.biUnion id).image fun x => x i).card < (I.image (f i)).card := by
      rw [hcard, Finset.biUnion_image]
      refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)).trans_lt hwidth
      exact fun Z _ => Finset.le_sup (f := fun i : Fin 4 => (Z.image fun x => x i).card) (Finset.mem_univ i)
    obtain ⟨e, he, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he; exact ⟨c, hc, hn⟩
  choose c hc avoid using hchoice
  refine ⟨siteOfCoords 0 fun i => (ℓ.side : ℤ) * siteCoords y i + c i, ?_, fun B hB x hx i he => ?_⟩
  · have htop : (stepBlockFrame ℓ.side n).top - 0 = 1 := rfl; simp only [sitesBelow, htop, pow_one]
    refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩; change c ∈ centredCube ℓ.side
    simpa only [centredCube, Fintype.mem_piFinset, BlockAverages.centredCube_halfWidth k hk] using hc
  · exact avoid i (Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hB, hx⟩, he⟩)
theorem baseChoices_nonempty : BaseChoicesNonempty := by
  classical
  intro ℓ hfit hLam n _ W
  set h := hotLumps ℓ.grid ℓ.threshold (levelSites (stepBlockFrame ℓ.side n) 0) W with hh
  choose b hb using exists_base_avoiding_boxes hfit hLam W
  let base (y : (stepBlockFrame ℓ.side n).Cell) :=
    if nearbyLumps h y = ∅ ∨ IsCrowded ℓ.baseDepth h y then cellCentre 0 y else b y
  refine ⟨base, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ⟨fun hy => if_pos hy, fun hy => ?_⟩⟩⟩
  · have e : base y = b y := if_neg hy; erw [e]; exact hb y

open Filter Topology
theorem polynomialBelowExponential : PolynomialBelowExponential := fun a κ B p q hκ hB => by
  -- Use half the rate for the k-polynomial, and the other half for x.
  obtain ⟨K, hK, hb⟩ := StepFloors.exists_pow_mul_exp_le q 1 (κ / 2) one_pos (by positivity)
  have hs := StepFloors.eventually_exp_clusterRange_le (max a 0 * K) p (κ / 2 / B) 1
    (mul_nonneg (le_max_right _ _) hK.le) (by positivity) one_pos
  obtain ⟨y, hy⟩ := eventually_atTop.mp hs; refine ⟨max 1 y, le_max_left _ _, fun x hx k hk => ?_⟩
  have hx0 : 0 ≤ x := zero_le_one.trans ((le_max_left _ _).trans hx)
  have ho := hy x ((le_max_right _ _).trans hx); rw [Real.rpow_natCast] at ho
  have hp := hb k; rw [div_one, add_comm] at hp
  have hrate : Real.exp (-(κ / 2 * k)) ≤ Real.exp (-(κ / 2 / B * clusterRange x)) := by
    rw [show κ / 2 / B * (clusterRange x : ℝ) = κ / 2 * ((clusterRange x : ℝ) / B) by ring]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hk (by positivity)))
  calc _ ≤ max a 0 * x ^ p * ((k : ℝ) + 1) ^ q * Real.exp (-(κ * k)) := by
          gcongr
          exact le_max_left _ _
    _ = max a 0 * (((k : ℝ) + 1) ^ q * Real.exp (-(κ / 2 * k))) * x ^ p * Real.exp (-(κ / 2 * k)) := by
          rw [show -(κ * (k : ℝ)) = -(κ / 2 * k) + -(κ / 2 * k) by ring, Real.exp_add]; ring
    _ ≤ max a 0 * K * x ^ p * Real.exp (-(κ / 2 / B * clusterRange x)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (le_max_right _ _))
            (pow_nonneg hx0 _)) hrate (Real.exp_pos _).le (mul_nonneg
              (mul_nonneg (le_max_right _ _) hK.le) (pow_nonneg hx0 _))
    _ ≤ 1 := ho

open StepFloors
theorem couplingFloorExists_holds : CouplingFloorExists := fun c L rt hc => by
  let K := |2 ^ 16 + 2 ^ 7 * rt| + 1
  have hK : 0 < K := by unfold K; positivity
  apply eventually_atTop.1
  filter_upwards [eventually_ge_atTop 1, eventually_le_clusterRange L,
    eventually_rpow_le_mul (1 / 25) (c / (16 * K)) (by norm_num) (by positivity)] with x hx hL hr
  refine ⟨by exact_mod_cast hL, ?_⟩
  have hcoeff : 2 ^ 16 + 2 ^ 7 * rt ≤ K := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ K * (16 * x ^ ((1 : ℝ) / 25)) := mul_le_mul hcoeff (clusterRange_fourth_power_le hx) (by positivity) hK.le
    _ ≤ K * (16 * (c / (16 * K) * x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (by norm_num)) hK.le
    _ = c * x := by field_simp
end YangMills.Construction.TorusLumps
