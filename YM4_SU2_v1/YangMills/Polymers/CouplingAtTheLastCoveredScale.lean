import YangMills.Polymers.Contours.FlowOfTheExpansion
import YangMills.Lattice.Coordinates.SettingOfTheTorusBound
namespace YangMills.Construction.TorusLumps.RadiusBound
def Covers (p : StepParameters) (β : ℝ) (K : ℕ) (c ρ : ℝ) (t : ℕ) : Prop :=
  c * (clusterRange (couplingFlow p β t).1 : ℝ) * (p.side : ℝ) ^ ((t : ℤ) - K) ≤ ρ
private theorem nat_mul_log_two_le {L A ϱ : ℝ} (hL : 4 ≤ L) (hA : 0 < A) (hϱ : 0 < ϱ) {m : ℕ}
    (h : ϱ * L ^ m < A * (1 + m)) : (m : ℝ) * Real.log 2 ≤ Real.log A + TorusBound.logPos (1 / ϱ) := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hlt : ϱ * 2 ^ m < A := by
    refine lt_of_mul_lt_mul_right ?_ h2.le; rw [mul_assoc, ← mul_pow]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) * 2 ≤ L) m)
      hϱ.le) (h.trans_le (mul_le_mul_of_nonneg_left ?_ hA.le))
    simpa [one_add_one_eq_two] using one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) m
  have hlog := Real.log_le_log (by positivity) hlt.le; rw [Real.log_mul hϱ.ne' h2.ne', Real.log_pow] at hlog
  refine le_trans ?_ (add_le_add le_rfl (le_max_left _ _))
  rw [one_div, Real.log_inv]; linarith
private noncomputable def uncoveredConstant (p : StepParameters) (Ξ c : ℝ) : ℝ :=
  max Ξ 1 + 2 * p.B / Real.log 2 * (Real.log (2 * c * (max Ξ 1 + 2 * p.B)) + 1)
private theorem log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem one_le_logArgument {p : StepParameters} {Ξ c : ℝ} (hp : p.Admissible) (hc : 1 ≤ c) :
    1 ≤ 2 * c * (max Ξ 1 + 2 * p.B) := by nlinarith [(le_max_right _ _ : (1 : ℝ) ≤ max Ξ 1), hp.B_pos]
private theorem max_le_uncoveredConstant {p : StepParameters} {Ξ c : ℝ} (hp : p.Admissible)
    (hc : 1 ≤ c) : max Ξ 1 ≤ uncoveredConstant p Ξ c := by
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (by linarith [hp.B_pos]) log_two_pos'.le)
    (add_nonneg (Real.log_nonneg (one_le_logArgument (Ξ := Ξ) hp hc)) zero_le_one))
private theorem couplingFlow_le_of_not_covers {p : StepParameters} {Ξ c : ℝ} (hp : p.Admissible) (hc : 1 ≤ c)
    {β : ℝ} {K : ℕ} (hfloor : ∀ t ≤ K, p.y₁ ≤ (couplingFlow p β t).1) (hend : (couplingFlow p β K).1 ≤ Ξ)
    (hmove : ∀ t : ℕ, t < K → |(couplingFlow p β (t + 1)).1 - (couplingFlow p β t).1| ≤ 2 * p.B)
    {ϱ : ℝ} (hϱ : 0 < ϱ) {t : ℕ} (ht : t ≤ K) (hn : ¬ Covers p β K c ϱ t) :
    (couplingFlow p β t).1 ≤ uncoveredConstant p Ξ c * (1 + TorusBound.logPos (1 / ϱ)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, t + m = K := ⟨K - t, by omega⟩
  have hA1 := one_le_logArgument (Ξ := Ξ) hp hc
  have hB := hp.B_pos
  have hM1 : (1 : ℝ) ≤ max Ξ 1 := le_max_right _ _
  have hΞM : Ξ ≤ max Ξ 1 := le_max_left _ _; unfold uncoveredConstant
  generalize max Ξ 1 = M at *
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx1 : 1 ≤ (couplingFlow p β t).1 := hp.y₁_ge.trans (hfloor t ht)
  have hxm : (couplingFlow p β t).1 ≤ M + 2 * p.B * m := by
    have hs := Finset.sum_le_sum (s := Finset.Ico t K) fun i hi => (abs_le.mp (hmove i (Finset.mem_Ico.mp hi).2)).1
    rw [Finset.sum_Ico_sub (fun i => (couplingFlow p β i).1) ht, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Ico, show K - t = m by omega] at hs
    linarith only [hs, hend, hΞM]
  have hxm' : (couplingFlow p β t).1 ≤ (M + 2 * p.B) * (1 + m) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ M) hm0]
  have hr : c * (clusterRange (couplingFlow p β t).1 : ℝ) ≤ 2 * c * (M + 2 * p.B) * (1 + m) := by
    rw [mul_comm 2 c, mul_assoc c, mul_assoc c, mul_assoc 2]
    exact mul_le_mul_of_nonneg_left ((clusterRange_le_two_mul_rpow_hundredth hx1).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_self_of_one_le hx1 (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans hxm') (by norm_num)))
      (zero_le_one.trans hc)
  have hL : (4 : ℝ) ≤ (p.side : ℝ) := by exact_mod_cast (le_trans (by norm_num) hp.L_ge : 4 ≤ p.side)
  have hside : 0 < (p.side : ℝ) := by linarith
  have hlt : ϱ * (p.side : ℝ) ^ m < 2 * c * (M + 2 * p.B) * (1 + m) := by
    unfold Covers at hn
    rw [show (t : ℤ) - (K : ℤ) = -(m : ℤ) by omega, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      div_le_iff₀ (pow_pos hside m)] at hn
    exact (not_le.1 hn).trans_le hr
  have hst := nat_mul_log_two_le hL (by linarith) hϱ hlt
  have hlp : 0 ≤ TorusBound.logPos (1 / ϱ) := le_max_right _ _; have hlA := Real.log_nonneg hA1
  generalize TorusBound.logPos (1 / ϱ) = lp at *
  generalize Real.log (2 * c * (M + 2 * p.B)) = lA at *
  have hk : 0 ≤ 2 * p.B / Real.log 2 := div_nonneg (by linarith) log_two_pos'.le
  have hkm : 2 * p.B * m ≤ 2 * p.B / Real.log 2 * (lA + lp) := by
    have he : 2 * p.B * m = 2 * p.B / Real.log 2 * (m * Real.log 2) := by field_simp [log_two_pos'.ne']
    exact he.symm ▸ mul_le_mul_of_nonneg_left hst hk
  generalize 2 * p.B / Real.log 2 = k at *
  suffices hprod : 0 ≤ (M + k * lA) * lp by nlinarith
  · exact mul_nonneg (add_nonneg (by linarith) (mul_nonneg hk hlA)) hlp
theorem coupling_bound (p : StepParameters) (Ξ c : ℝ) (hp : p.Admissible) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (K : ℕ), (∀ t ≤ K, p.y₁ ≤ (couplingFlow p β t).1) → (couplingFlow p β K).1 ≤ Ξ →
      (∀ t < K, |(couplingFlow p β (t + 1)).1 - (couplingFlow p β t).1| ≤ 2 * p.B) →
      ∀ ϱ : ℝ, 0 < ϱ → (∀ s ≤ K, (s < K → ¬ Covers p β K c ϱ (s + 1)) →
          (couplingFlow p β s).1 ≤ C * (1 + TorusBound.logPos (1 / ϱ))) ∧
        (∀ t ≤ K, ¬ Covers p β K c ϱ t → (couplingFlow p β t).1 ≤ C * (1 + TorusBound.logPos (1 / ϱ))) := by
  have hb : 1 ≤ uncoveredConstant p Ξ c := (le_max_right _ _).trans (max_le_uncoveredConstant hp hc)
  have hB := hp.B_pos
  refine ⟨uncoveredConstant p Ξ c + 2 * p.B, by linarith, fun β K hfloor hend hmove ϱ hϱ => ⟨fun s hsK hs => ?_, fun t ht hn => ?_⟩⟩
  · have hlp : 0 ≤ TorusBound.logPos (1 / ϱ) := le_max_right _ _
    rcases hsK.eq_or_lt with hsK | hsK
    · have h1 : (couplingFlow p β s).1 ≤ Ξ := by simpa only [hsK] using hend
      nlinarith [((le_max_left _ _).trans (max_le_uncoveredConstant hp hc) : Ξ ≤ uncoveredConstant p Ξ c)]
    · have h1 := couplingFlow_le_of_not_covers hp hc hfloor hend hmove hϱ (t := s + 1) hsK (hs hsK)
      nlinarith [(abs_le.1 (hmove s hsK)).1, mul_nonneg hB.le hlp]
  · have hlp : 0 ≤ TorusBound.logPos (1 / ϱ) := le_max_right _ _
    exact (couplingFlow_le_of_not_covers hp hc hfloor hend hmove hϱ ht hn).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
end YangMills.Construction.TorusLumps.RadiusBound
