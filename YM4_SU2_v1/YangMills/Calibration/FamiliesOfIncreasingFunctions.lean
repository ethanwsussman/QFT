import Mathlib

open Set Filter Topology MeasureTheory

namespace YangMills.ContinuumLimit
def cutoffDomain (F : ℝ) (x : ℕ → ℝ → ℝ) (k : ℕ) : Set ℝ :=
  {b | F < b ∧ ∀ j < k, F < x j b}

/-- At fixed depth `K`, vary the bare input. The cold tail starts at an
input with endpoint `P`. Descent keeps all earlier stages inside their
continuity domains at the boundary. -/
theorem exists_trial_with_cold_tail {F c P : ℝ} {x : ℕ → ℝ → ℝ} {K : ℕ}
    (hzero : x 0 = id) (hF : F < P - c) (hc : ∀ j ≤ K, ContinuousOn (x j) (cutoffDomain F x j))
    (hdesc : ∀ b ∈ cutoffDomain F x K, ∀ j ≤ K, x K b ≤ x j b + c) (htail : ∃ b : ℝ, ∀ a ≥ b,
    a ∈ cutoffDomain F x K ∧ P ≤ x K a) : ∃ b : ℝ, x K b = P ∧ ∀ a ≥ b, a ∈ cutoffDomain F x K ∧ P ≤ x K a := by
  -- Take the supremum over bare inputs that fail the test at this fixed depth.
  let bad := {a : ℝ | ¬ (a ∈ cutoffDomain F x K ∧ P ≤ x K a)}
  let b := sSup bad
  obtain ⟨t, ht⟩ := htail
  have hB : BddAbove bad := ⟨t, fun a ha => le_of_not_ge fun h => ha (ht a h)⟩
  have hright (a : ℝ) (ha : b < a) : a ∈ cutoffDomain F x K ∧ P ≤ x K a := by
    by_contra h; exact ha.not_ge (le_csSup hB (show a ∈ bad from h))
  have hlower (j : ℕ) (hj : j ≤ K) (hcont : ContinuousAt (x j) b) : F < x j b := by
    apply hF.trans_le; apply ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b)))
    filter_upwards [self_mem_nhdsWithin] with a ha
    obtain ⟨hD, hP⟩ := hright a ha; exact sub_le_iff_le_add.mpr (hP.trans (hdesc a hD j hj))
  have hbF : F < b := by
    have h0 : ContinuousAt (x 0) b := by simpa only [hzero] using (continuousAt_id (x := b))
    simpa [hzero] using hlower 0 (Nat.zero_le K) h0
  have hbD (j : ℕ) (hj : j ≤ K) : ∀ᶠ a in 𝓝 b, a ∈ cutoffDomain F x j := by
    induction j with
    | zero =>
      filter_upwards [Ioi_mem_nhds hbF] with a ha
      exact ⟨ha, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ j ih =>
      have hj' := (Nat.le_succ j).trans hj; have hD := ih hj'
      have hcont := (hc j hj').continuousAt hD
      filter_upwards [hD, hcont.tendsto.eventually_const_lt (hlower j hj' hcont)] with a ha hx
      simpa only [cutoffDomain, mem_ofPred_eq, Nat.forall_lt_succ_right, and_assoc] using And.intro ha hx
  have hD := hbD K le_rfl
  have hbcont := (hc K le_rfl).continuousAt hD
  have hP : P ≤ x K b := by
    apply ge_of_tendsto (hbcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b)))
    filter_upwards [self_mem_nhdsWithin] with a ha using (hright a ha).2
  refine ⟨b, le_antisymm ?_ hP, fun a ha => ?_⟩
  · by_contra! h; have hbad : bad.Nonempty := ⟨F, fun h => (lt_irrefl F) h.1.1⟩
    have hnear : ∃ᶠ a in 𝓝 b, a ∈ bad := mem_closure_iff_frequently.mp (csSup_mem_closure hbad hB)
    refine hnear ?_; filter_upwards [hD, hbcont.tendsto.eventually_const_lt h] with a ha hPa
    exact fun hfail => hfail ⟨ha, hPa.le⟩
  · rcases eq_or_lt_of_le ha with rfl | h
    · exact ⟨hD.self_of_nhds, hP⟩
    · exact hright a h

/-- A bound on one step puts the whole finite run above any fixed threshold
when the initial coupling is large enough. -/
theorem large_bare_cutoff_tail {f F B P : ℝ} {x : ℕ → ℝ → ℝ} (K : ℕ) (hzero : x 0 = id)
    (hstep : ∀ j b, (∀ i ≤ j, f ≤ x i b) → |x (j + 1) b - x j b| ≤ B) :
    ∃ b : ℝ, ∀ a ≥ b, a ∈ cutoffDomain F x K ∧ P ≤ x K a := by
  have large (j : ℕ) (R : ℝ) : ∀ᶠ b in atTop, ∀ i ≤ j, R < x i b := by
    induction j generalizing R with
    | zero =>
      filter_upwards [eventually_gt_atTop R] with b hb i hi
      simpa [Nat.eq_zero_of_le_zero hi, hzero] using hb
    | succ j ih =>
      filter_upwards [ih f, ih R, ih (R + B)] with b hf hr hs i hi
      rcases lt_or_eq_of_le hi with hi | rfl
      · exact hr i (Nat.le_of_lt_succ hi)
      linarith only [hs j le_rfl, (abs_le.mp (hstep j b fun i hi => (hf i hi).le)).1]
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop F, large K F, large K P] with b hb hx hp
  exact ⟨⟨hb, fun i hi => hx i hi.le⟩, (hp K le_rfl).le⟩

end YangMills.ContinuumLimit
