import YangMills.Response.Coupling.TrajectoryParameters
namespace YangMills.Construction.TrajectoryData
open RenormalizationStepParameters

theorem room_of_floorStar {T : ParameterAssignment} {y : ℝ} {D : TrajectoryParameters T y}
    (hD : D.Admissible) {g : ℝ} (hstar : D.floorStar ≤ g ^ (-2 : ℤ)) : y + 2 * T.B ≤ D.threshold g :=
  add_le_add (hD.errorMargin.floor_le.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hstar)) le_rfl
end YangMills.Construction.TrajectoryData

namespace YangMills.Construction.TrajectoryData
open CouplingFlow Finset

/-- Only the last |Z| steps can have error greater than ε. -/
private theorem abs_sub_linear_le {b x : ℕ → ℝ} {s c X y Z ε : ℝ} {K k : ℕ}
    (hk : k ≤ K) (hε : 0 < ε) (hy : y ≤ X) (hs : HasAverageSlope b s c)
    (hf : FollowsFlowAbove b X y 1 x) (hZ : FollowsFlowAbove b X Z ε x)
    (hst : StaysAbove X x K) (hl : ∀ l ≤ K, ((K-l : ℕ) : ℝ) ≤ x l) :
    |x k - x K - s * ((K : ℝ) - k)| ≤ 2 * c + |Z| + ε * x k := by
  let f (l : ℕ) := -min ((K-l : ℕ) : ℝ) |Z|
  have hsum : |∑ l ∈ Ico k K, (x (l+1) - x l + b l)| ≤ ∑ l ∈ Ico k K, (ε + (f (l+1) - f l)) := by
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l h => ?_)
    have hlt := (mem_Ico.mp h).2; have hst' : StaysAbove X x l := fun j hj => hst j (hj.trans hlt.le)
    have hu : ((K-(l+1) : ℕ) : ℝ) + 1 = ((K-l : ℕ) : ℝ) := by exact_mod_cast (show K-(l+1)+1 = K-l by omega)
    rw [show x (l+1) - x l + b l = x (l+1) - (x l - b l) by ring]; dsimp [f]
    by_cases hzl : Z ≤ x l
    · have hmono := min_le_min_right |Z| (show ((K-(l+1) : ℕ) : ℝ) ≤ ((K-l : ℕ) : ℝ) by linarith)
      linarith [hZ l hst' hzl]
    · have hbound := (hl l hlt.le).trans ((not_le.mp hzl).le.trans (le_abs_self Z))
      rw [min_eq_left hbound, min_eq_left (by linarith : ((K-(l+1) : ℕ) : ℝ) ≤ |Z|)]
      linarith [hf l hst' (hy.trans (hst l hlt.le))]
  rw [sum_add_distrib, sum_Ico_sub _ hk, sum_add_distrib, sum_const, nsmul_eq_mul,
    Nat.card_Ico, sum_Ico_sub _ hk] at hsum
  simp only [f, Nat.sub_self, Nat.cast_zero, min_eq_left (abs_nonneg Z), neg_zero, zero_sub, neg_neg] at hsum
  rw [abs_le] at hsum ⊢
  have hb := abs_le.mp (hs k K hk); have hm := mul_le_mul_of_nonneg_left (hl k hk) hε.le
  constructor <;> linarith [min_le_right ((K-k : ℕ) : ℝ) |Z|]

private theorem couplingAlongLine {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
    {D : TrajectoryParameters T y} (hD : D.Admissible) (g ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (K : ℕ) (β : ℝ), β ∈ D.boundedRuns K g → ∀ k ≤ K,
      |D.coupling β k - D.c₀ * ((K : ℝ) - k)| ≤ A + ε * D.coupling β k := by
  have H := hD.errorMargin; have F := H.refinement
  obtain ⟨Z, hZ⟩ := F.refined ε hε; refine ⟨2 * D.cH + |Z| + D.threshold g, fun K β hβ k hk => ?_⟩
  have hstay : StaysAbove D.X₀ (D.coupling β) K := fun l hl => H.floor_eq.le.trans (hβ.1 l hl)
  have hx : 8 ≤ D.coupling β K := H.floor_ge.trans (hstay K le_rfl)
  have hterm : 16 * D.cH ≤ D.coupling β K := H.margin_le.trans (hβ.1 K le_rfl)
  have hlow (l) (hl : l ≤ K) : ((K-l : ℕ) : ℝ) ≤ D.coupling β l := by
    rw [Nat.cast_sub hl]; have h := H.drop β l K hl fun j hj => hstay j hj.le
    change 3 / 4 * D.c₀ * ((K : ℝ) - l) - 2 * D.cH ≤ D.coupling β l - D.coupling β K at h
    have hdiff : 0 ≤ (K : ℝ) - l := sub_nonneg.mpr (by exact_mod_cast hl)
    have hs : 1 ≤ 3 / 4 * D.c₀ := by linarith only [show 10 < D.c₀ from H.slope_gt]
    exact (le_mul_of_one_le_left hdiff hs).trans (by linarith only [h, hterm, hx])
  have h := abs_sub_linear_le hk hε H.floor_le H.slope (followsFlowAbove_couplingAt F H.floor_le F.small β)
    (followsFlowAbove_couplingAt F H.floor_le hZ β) hstay hlow
  change |D.coupling β k - D.coupling β K - D.c₀ * ((K : ℝ) - k)| ≤ 2 * D.cH + |Z| + ε * D.coupling β k at h
  have htop : D.coupling β K ≤ D.threshold g := hβ.2
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2, hx, htop]
end YangMills.Construction.TrajectoryData

namespace YangMills.Construction.TrajectoryData
open Filter Topology
theorem tendsto_mul_log_inv {a : ℝ} (ha : 0 < a) : Tendsto (fun d : ℝ => a * Real.log (1 / d)) (𝓝[>] 0) atTop := by
  simp only [one_div]; exact (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).const_mul_atTop ha
/-- Convert a family of affine error bounds into a uniform relative error tending to zero. -/
theorem relative_bound (A : ℝ → ℝ) : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ x t : ℝ, 0 < t →
      (∀ δ : ℝ, 0 < δ → |x - t| ≤ A δ + δ * x) → |x / t - 1| ≤ e t := by
  let S (t : ℝ) := {v : ℝ | ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ v = 2 * |A δ| / t + 2 * δ}
  have hb {t : ℝ} (ht : 0 < t) : ∀ v ∈ S t, 0 ≤ v := by rintro _ ⟨δ, hδ, _, rfl⟩; positivity
  refine ⟨fun t => sInf (S t), Metric.tendsto_nhds.mpr (@fun ε hε => ?_), @fun x t ht h => ?_⟩
  · let δ := min (ε / 4) (1 / 2); have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ' : δ ≤ 1 / 2 := min_le_right ..; have hh : δ ≤ ε / 4 := min_le_left ..
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (4 * |A δ| / ε)] with t ht ht'
    have hv : 2 * |A δ| / t + 2 * δ ∈ S t := ⟨δ, hδ, hδ', rfl⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csInf ⟨_, hv⟩ (hb ht))]
    refine lt_of_le_of_lt (csInf_le ⟨0, hb ht⟩ hv) ?_
    have hm : 2 * |A δ| / t < ε / 2 := (div_lt_iff₀ ht).mpr (by linarith [(div_lt_iff₀ hε).mp ht']); linarith
  · apply le_csInf
    · exact ⟨_, 1 / 2, by norm_num, le_rfl, rfl⟩
    rintro _ ⟨δ, hδ, hd, rfl⟩
    rw [show x / t - 1 = (x - t) / t by rw [sub_div, div_self ht.ne'], abs_div, abs_of_pos ht,
      div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
    have h1 := h δ hδ; have h2 := mul_le_mul_of_nonneg_left (le_abs_self (x-t)) hδ.le
    linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (x-t)), le_abs_self (A δ)]

variable {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ} {D : TrajectoryParameters T y}

private theorem side_gt_one (hD : D.Admissible) : (1 : ℝ) < T.side := by
  exact_mod_cast (lt_of_lt_of_le (by decide : (1 : ℕ) < 2 ^ 16) hD.errorMargin.admissible.L_ge)

/-- All three scales (cutoff, reference pair, dyadic test) lie within one
blocking step of their nominal scale. Thus the rounding changes the affine
error by at most one step of the slope. -/
theorem couplingAtScale (hD : D.Admissible) (g : ℝ) : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ (K : ℕ) (β : ℝ), β ∈ D.boundedRuns K g → ∀ u ≤ K, ∀ r : ℝ, 1 < r →
        r ≤ (T.side : ℝ) ^ u → (T.side : ℝ) ^ u ≤ T.side * r →
        |D.coupling β (K-u) / (logSlope * Real.log r) - 1| ≤ e r := by
  choose! A hA using couplingAlongLine hD g
  obtain ⟨e, he, hbound⟩ := relative_bound (fun δ => A δ + D.c₀)
  refine ⟨_, he.comp (Real.tendsto_log_atTop.const_mul_atTop logSlope_pos), ?_⟩
  intro K β hβ u hu r hr hl hh
  apply hbound _ _ (mul_pos logSlope_pos (Real.log_pos hr)); intro δ hδ
  have h := hA δ hδ K β hβ (K-u) (Nat.sub_le ..); rw [Nat.cast_sub hu, sub_sub_cancel] at h
  have hL := zero_lt_one.trans (side_gt_one hD)
  have hr₀ := zero_lt_one.trans hr; have h₁ := Real.log_le_log hr₀ hl
  have h₂ := Real.log_le_log (pow_pos hL u) hh; rw [Real.log_pow] at h₁ h₂
  rw [Real.log_mul hL.ne' hr₀.ne'] at h₂
  have hc : D.c₀ = logSlope * Real.log T.side := rfl; rw [hc] at h ⊢; rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2, mul_le_mul_of_nonneg_left h₁ logSlope_pos.le,
    mul_le_mul_of_nonneg_left h₂ logSlope_pos.le, mul_pos logSlope_pos (Real.log_pos (side_gt_one hD))]

theorem betaLogCutoffRatio (hD : D.Admissible) (g : ℝ) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ (K : ℕ) (β : ℝ), 1 ≤ K → β ∈ D.boundedRuns K g →
      |β / Real.log (1 / (T.side : ℝ) ^ (-(K : ℤ))) - logSlope| ≤ e K := by
  obtain ⟨e, he, h⟩ := couplingAtScale hD g
  have hL := side_gt_one hD
  refine ⟨_, (show Tendsto (fun K : ℕ => logSlope * e ((T.side : ℝ)^K)) atTop (𝓝 0) by
    simpa only [mul_zero, Function.comp] using
      (he.comp (tendsto_pow_atTop_atTop_of_one_lt hL)).const_mul logSlope), fun K β hK hβ => ?_⟩
  have ht := one_lt_pow₀ hL (show K ≠ 0 by omega)
  have h' := h K β hβ K le_rfl _ ht le_rfl (le_mul_of_one_le_left (zero_lt_one.trans ht).le hL.le)
  rw [Nat.sub_self, show D.coupling β 0 = β from rfl] at h'
  have hs := logSlope_pos
  rw [zpow_neg, one_div, inv_inv, zpow_natCast, show β / Real.log ((T.side : ℝ)^K) - logSlope =
    logSlope * (β / (logSlope * Real.log ((T.side : ℝ)^K)) - 1) by field_simp,
    abs_mul, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left h' hs.le
end YangMills.Construction.TrajectoryData
