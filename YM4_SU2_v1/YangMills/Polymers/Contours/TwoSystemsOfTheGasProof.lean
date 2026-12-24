import Mathlib.Probability.ProductMeasure
import YangMills.Polymers.Contours.MassOfASetting
namespace YangMills.Construction.ClusterExpansionOfAStep
open scoped Classical
open MeasureTheory ProbabilityTheory
open Dobrushin StepGas TorusLumps TorusFields StepSettings
variable {S : StepSetup} {n : ℕ} [NeZero n]
variable {R : StepSetup} in
theorem ColdGasIdentity.partitionFunction_ne_zero_ne_top (G : GasGround R n) (A : Finset (TorusSite n))
    (hp : IsProbabilityMeasure (G.gibbsLaw A)) : G.partitionFunction A ≠ 0 ∧ G.partitionFunction A ≠ ⊤ := by
  have h1 : G.gibbsLaw A Set.univ = (G.partitionFunction A)⁻¹ * G.partitionFunction A := by
    unfold GasGround.gibbsLaw GasGround.gibbsLawOff PairConstraint.gibbsLaw GasGround.partitionFunction
      GasGround.referenceMeasure
    rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, smul_eq_mul, Measure.restrict_univ]
  rw [measure_univ] at h1
  constructor <;> intro h <;> simp [h] at h1
variable (G : GasGround S n)
theorem gasSupport_touches_insert (s : GasSupport S n) (y : TorusSite n) (A : Finset (TorusSite n)) :
    s.Touches (insert y A) ↔ s.Touches A ∨ s.Meets y := by
  simp only [GasSupport.Touches, GasSupport.Meets, Finset.mem_insert, and_or_left, exists_or]
  rw [or_or_or_comm, or_comm]
theorem map_inl_dirac_unit {α : Type} [MeasurableSpace α] : Measure.map (Sum.inl : Unit → WithNone α)
    (Measure.dirac ()) = Measure.dirac (Sum.inl ()) := Measure.map_dirac' measurable_inl ()
theorem measurableSet_vacant {α : Type} [MeasurableSpace α] : MeasurableSet ({Sum.inl ()} : Set (WithNone α)) := by
  have hrange : Set.range (Sum.inl : Unit → WithNone α) = {Sum.inl ()} := Set.range_eq_singleton (fun _ => rfl)
  rw [← hrange]; exact measurableSet_range_inl
theorem dirac_vacant_restrict {α : Type} [MeasurableSpace α] :
    (Measure.dirac (Sum.inl () : WithNone α)).restrict {Sum.inl ()} = Measure.dirac (Sum.inl ()) := by
  rw [restrict_dirac' measurableSet_vacant]; simp
theorem withNoneMeasure_restrict_vacant {α : Type} [MeasurableSpace α] (ν : Measure α) :
    (withNoneMeasure ν).restrict {Sum.inl ()} = Measure.dirac (Sum.inl ()) := by
  rw [withNoneMeasure, Measure.restrict_add, map_inl_dirac_unit, dirac_vacant_restrict]
  suffices hzero : (Measure.map Sum.inr ν : Measure (WithNone α)).restrict {Sum.inl ()} = 0 by rw [hzero, add_zero]
  · rw [Measure.restrict_eq_zero, Measure.map_apply measurable_inr measurableSet_vacant]
    suffices hpre : (Sum.inr : α → WithNone α) ⁻¹' {Sum.inl ()} = ∅ by rw [hpre, measure_empty]
    · ext a; simp
theorem noSpinMeets_eq_pi (y : TorusSite n) : G.NoSpinMeets y =
    Set.univ.pi fun i : G.GasSpin => open Classical in if i.1.Meets y then {Sum.inl ()} else Set.univ := by
  ext ω; simp only [GasGround.NoSpinMeets, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  by_cases hi : i.1.Meets y <;> simp [hi]
theorem measurableSet_noSpinMeets (y : TorusSite n) : MeasurableSet (G.NoSpinMeets y) := by
  refine (noSpinMeets_eq_pi G y).symm ▸ MeasurableSet.univ_pi fun i => ?_
  split_ifs
  · exact measurableSet_vacant
  · exact MeasurableSet.univ
theorem pi_referenceMeasure_insert (A : Finset (TorusSite n)) (y : TorusSite n) :
    Measure.pi (G.referenceMeasure (insert y A)) = (Measure.pi (G.referenceMeasure A)).restrict (G.NoSpinMeets y) := by
  rw [noSpinMeets_eq_pi, Measure.restrict_pi_pi]; congr 1; funext i
  unfold GasGround.referenceMeasure GasGround.referenceMeasureOff
  by_cases hm : i.1.Meets y
  · rw [if_pos hm, if_pos ((gasSupport_touches_insert i.1 y A).mpr (Or.inr hm))]; split_ifs
    · rw [map_inl_dirac_unit, dirac_vacant_restrict]
    · rw [map_inl_dirac_unit, withNoneMeasure_restrict_vacant]
  · simp only [if_neg hm, Measure.restrict_univ, gasSupport_touches_insert, hm, or_false, if_false]
theorem GroundDensityMeasurability.pi_referenceMeasure_univ :
    Measure.pi (G.referenceMeasure Finset.univ) = Measure.dirac G.allVacant := by
  have ht (i : G.GasSpin) : i.1.Touches Finset.univ := by
    obtain ⟨z, hz⟩ := i.2.isCluster.1; rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨b, hb, -⟩ := Finset.mem_image.mp hz; exact Or.inl ⟨b, hb, Finset.mem_univ _⟩
    · exact Or.inr ⟨z, hz, Finset.mem_univ _⟩
  have hr : G.referenceMeasure Finset.univ = fun i => Measure.dirac (G.allVacant i) := funext fun i => by
    unfold GasGround.referenceMeasure GasGround.referenceMeasureOff
    rw [if_pos (ht i), map_inl_dirac_unit]; rfl
  rw [hr]; simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_dirac G.allVacant

theorem partitionFunction_univ_of_measurable (hd : Measurable (G.pairConstraint.weightDensity G.weight)) :
    G.partitionFunction Finset.univ = ENNReal.ofReal G.coldWeight := by
  rw [GasGround.partitionFunction, GroundDensityMeasurability.pi_referenceMeasure_univ, lintegral_dirac' _ hd]
  exact if_pos (fun _ _ _ => Or.inl rfl)
section SmallColumns
variable {c : ℝ} (hall : ∀ off : G.GasSpin → Prop,
    ∃ h : G.pairConstraint.IsActivityBounded (G.referenceMeasureOff off) G.weight (G.spinActivity c),
      G.HasSmallColumns off c h)
include hall
theorem coldWeight_pos : 0 < G.coldWeight := by
  obtain ⟨h, -⟩ := hall (fun _ => False); exact h.pos_of_admissible _ fun i j _ => Or.inl rfl
theorem xi_pos (A : Finset (TorusSite n)) : 0 < G.xi A := by
  obtain ⟨_, hs⟩ := hall (fun j => j.1.Touches A)
  have hp := ColdGasIdentity.partitionFunction_ne_zero_ne_top G A hs.isProbabilityMeasure
  exact div_pos (ENNReal.toReal_pos hp.1 hp.2) (coldWeight_pos G hall)
theorem gibbsLaw_real_noSpinMeets (A : Finset (TorusSite n)) (y : TorusSite n) :
    (G.gibbsLaw A).real (G.NoSpinMeets y) = G.xi (insert y A) / G.xi A := by
  unfold GasGround.xi; rw [div_div_div_cancel_right₀ (coldWeight_pos G hall).ne', measureReal_def]
  unfold GasGround.gibbsLaw GasGround.gibbsLawOff PairConstraint.gibbsLaw
  rw [Measure.smul_apply, withDensity_apply _ (measurableSet_noSpinMeets G y), smul_eq_mul]
  change ((G.partitionFunction A)⁻¹ * ∫⁻ ω in G.NoSpinMeets y,
    G.pairConstraint.weightDensity G.weight ω ∂Measure.pi (G.referenceMeasure A)).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  unfold GasGround.partitionFunction; rw [pi_referenceMeasure_insert]
theorem xi_univ : G.xi Finset.univ = 1 := by
  obtain ⟨h, -⟩ := hall (fun _ => False)
  have hc := coldWeight_pos G hall; unfold GasGround.xi
  rw [partitionFunction_univ_of_measurable G h.measurable_weightDensity, ENNReal.toReal_ofReal hc.le]
  exact div_self hc.ne'
theorem xi_insert_ratio_bounds (A : Finset (TorusSite n)) (y : TorusSite n) :
    1 - Real.exp (-(7 * c * S.coupling)) ≤ G.xi (insert y A) / G.xi A ∧ G.xi (insert y A) / G.xi A ≤ 1 := by
  obtain ⟨h, hs⟩ := hall (fun j => j.1.Touches A)
  haveI : IsProbabilityMeasure (G.gibbsLaw A) := hs.isProbabilityMeasure
  rw [← gibbsLaw_real_noSpinMeets G hall]
  have hm : (G.gibbsLaw A).real (G.NoSpinMeets y)ᶜ ≤ Real.exp (-(7 * c * S.coupling)) := hs.meets_le y
  rw [measureReal_compl (measurableSet_noSpinMeets G y), probReal_univ] at hm
  exact ⟨by linarith, measureReal_le_one⟩
end SmallColumns
theorem partitionRatioBounds : PartitionRatioBounds := by
  intro S n _ G c hall
  exact ⟨measurableSet_noSpinMeets G, xi_pos G hall, xi_univ G hall, gibbsLaw_real_noSpinMeets G hall,
    xi_insert_ratio_bounds G hall⟩
end YangMills.Construction.ClusterExpansionOfAStep
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Construction.GasComparison
open MeasureTheory Dobrushin StepGas StepSettings RenormalizationStepParameters TorusLumps TorusFields CoreColumns
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
instance instFintypeInnerGasSpin (G : GasGround R n) (Y : TorusSite n) (m : ℕ) (A : Finset (TorusSite n)) :
    Fintype (G.InnerSpin Y m A) := Fintype.ofFinite _
theorem coreWeightFrom_pos (G : GasGround R n) (Y : TorusSite n) (i : G.GasSpin) : 0 < G.coreWeightFrom Y i := by
  unfold GasGround.coreWeightFrom coreWeight
  positivity [(show 0 < (i.1.core.card : ℝ) by exact_mod_cast Finset.card_pos.mpr (core_nonempty_of_gasSpin G i))]
theorem one_le_coreWeightFrom_of_mem (G : GasGround R n) {Y : TorusSite n} (i : G.GasSpin) (hY : Y ∈ i.1.core) :
    1 ≤ G.coreWeightFrom Y i := by
  unfold GasGround.coreWeightFrom coreWeight
  have h0 : setGap {Y} i.1.core = 0 := by
    refine Nat.le_zero.mp (Nat.sInf_le ⟨Y, by simp, Y, hY, supDist_self Y⟩)
  simp only [h0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
  exact_mod_cast Finset.card_pos.mpr ⟨Y, hY⟩
-- Numbers
theorem mul_le_exp_mul_of_abs_log_sub_le {a b a' b' ε : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (h : |(Real.log b - Real.log a) - (Real.log b' - Real.log a')| ≤ ε) :
    b * a' ≤ Real.exp ε * (a * b') ∧ b' * a ≤ Real.exp ε * (a' * b) := by
  rw [abs_le] at h; constructor
  · rw [← Real.log_le_log_iff (mul_pos hb ha') (mul_pos (Real.exp_pos ε) (mul_pos ha hb')),
      Real.log_mul hb.ne' ha'.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos ha hb').ne',
      Real.log_mul ha.ne' hb'.ne', Real.log_exp]
    linarith only [h.2]
  · rw [← Real.log_le_log_iff (mul_pos hb' ha) (mul_pos (Real.exp_pos ε) (mul_pos ha' hb)),
      Real.log_mul hb'.ne' ha.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos ha' hb).ne',
      Real.log_mul ha'.ne' hb.ne', Real.log_exp]
    linarith only [h.1]
theorem exists_polyExp_sum_le_one {ρ K : ℝ} (hρ : 0 < ρ) : ∃ Lc : ℕ, ∀ l : ℕ, Lc ≤ l →
    32 * ((l : ℝ) + 1) ^ 4 * Real.exp (-(2 * ρ * l)) + K * Real.exp (-(ρ * l)) ≤ 1 := by
  obtain ⟨p, hp⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt
    4 32 1 (b := 2 * ρ) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨q, hq⟩ := ExponentialPowerBounds.eventually_shifted_pow_mul_exp_neg_lt
    0 K 0 hρ (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max p q, fun l hl => ?_⟩
  have h := add_le_add (hp l ((le_max_left _ _).trans hl)).le (hq l ((le_max_right _ _).trans hl)).le
  simpa only [pow_zero, mul_one, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] using h
theorem exp_sub_one_le_two_mul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) : Real.exp ε - 1 ≤ 2 * ε := by
  rw [sub_le_iff_le_add, add_comm]; exact Dobrushin.exp_le_one_add_two_mul h0 (h1.trans (by norm_num))
variable {G : GasGround R n}
theorem le_setGap_add_coreDiam (Y : TorusSite n) (i : G.GasSpin) {D : ℕ}
    (h : ∃ y ∈ i.1.core, D ≤ supDist y Y) : D ≤ setGap {Y} i.1.core + i.1.coreDiam := by
  obtain ⟨y, hy, hD⟩ := h
  obtain ⟨y₁, hy₁, e⟩ := exists_mem_supDist_eq_setGap Y (core_nonempty_of_gasSpin G i)
  have h1 := supDist_triangle y y₁ Y
  have h2 := supDist_le_siteDiameter hy hy₁; rw [supDist_comm y₁ Y, e] at h1
  unfold GasSupport.coreDiam; omega
theorem spinActivity_nonneg (i : G.GasSpin) (c : ℝ) : 0 ≤ G.spinActivity c i := by
  unfold GasGround.spinActivity clusterWeight; positivity
private theorem coreWeightFrom_mul_activity_le (Y : TorusSite n) (i : G.GasSpin) {c : ℝ} {D : ℕ}
    (hrt : 0 < R.params.rt) (h : ∃ y ∈ i.1.core, D ≤ supDist y Y) {w a b : ℝ} (hw : w ≤ i.1.core.card)
    (hab : a ≤ b + 3 * (R.params.rt / 2 ^ 8) * D) : G.coreWeightFrom Y i * (w * Real.exp a * G.spinActivity c i) ≤
    Real.exp b * (G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 * Real.exp (2 * R.params.rt * (i.1.coreDiam : ℝ))) *
    Real.exp (-(R.params.rt / 2 ^ 8 * (setGap {Y} i.1.core : ℝ))) := by
  have hg : (D : ℝ) ≤ (setGap {Y} i.1.core : ℝ) + i.1.coreDiam := by exact_mod_cast le_setGap_add_coreDiam Y i h
  have hd : (0 : ℝ) ≤ i.1.coreDiam := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ setGap {Y} i.1.core := Nat.cast_nonneg _
  unfold GasGround.coreWeightFrom coreWeight
  have ha : (1 : ℝ) ≤ (i.1.core.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (core_nonempty_of_gasSpin G i)
  have ha4 : (i.1.core.card : ℝ) * w ≤ (i.1.core.card : ℝ) ^ 4 := by
    refine (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_
    nlinarith [(pow_le_pow_right₀ ha (by norm_num) : (i.1.core.card : ℝ) ^ 2 ≤ (i.1.core.card : ℝ) ^ 4)]
  have he : Real.exp (-(R.params.rt / 2 ^ 6 * (setGap {Y} i.1.core : ℝ))) * Real.exp a ≤ Real.exp b * Real.exp
    (2 * R.params.rt * (i.1.coreDiam : ℝ)) * Real.exp (-(R.params.rt / 2 ^ 8 * (setGap {Y} i.1.core : ℝ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hrt.le hd, mul_nonneg hrt.le hg0])
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul ha4 he (by positivity) (by positivity)) (spinActivity_nonneg (G := G) i c)
  exact le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
theorem coreWeightFrom_mul_activity_le_far (Y : TorusSite n) (i : G.GasSpin) {c : ℝ} {D : ℕ}
    (hrt : 0 < R.params.rt) (h : ∃ y ∈ i.1.core, D ≤ supDist y Y) : G.coreWeightFrom Y i * G.spinActivity c i ≤
    Real.exp (-(3 * (R.params.rt / 2 ^ 8) * D)) * (G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 * Real.exp
    (2 * R.params.rt * (i.1.coreDiam : ℝ))) * Real.exp (-(R.params.rt / 2 ^ 8 * (setGap {Y} i.1.core : ℝ))) := by
  have hw : (1 : ℝ) ≤ i.1.core.card := by exact_mod_cast Finset.card_pos.mpr (core_nonempty_of_gasSpin G i)
  simpa only [Real.exp_zero, one_mul] using
    coreWeightFrom_mul_activity_le (c := c) Y i hrt h hw (a := 0) (b := -(3 * (R.params.rt / 2 ^ 8) * D)) (by linarith)
theorem coreWeightFrom_mul_activity_le_near (Y : TorusSite n) (i : G.GasSpin) {c : ℝ} {D l N₂ : ℕ}
    (hrt : 0 < R.params.rt) (h : ∃ y ∈ i.1.core, D ≤ supDist y Y) (hN : N₂ ≤ l + D) : G.coreWeightFrom Y i *
    (2 * ((i.1.core.card : ℝ) * Real.exp (-(2 * (R.params.rt / 2 ^ 8) * l))) * G.spinActivity c i) ≤ 2 *
    Real.exp (-(2 * (R.params.rt / 2 ^ 8) * N₂)) * (G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 * Real.exp
    (2 * R.params.rt * (i.1.coreDiam : ℝ))) * Real.exp (-(R.params.rt / 2 ^ 8 * (setGap {Y} i.1.core : ℝ))) := by
  have hN' : (N₂ : ℝ) ≤ l + D := by exact_mod_cast hN
  have h1 := coreWeightFrom_mul_activity_le (c := c) Y i hrt h le_rfl
    (a := -(2 * (R.params.rt / 2 ^ 8) * l)) (b := -(2 * (R.params.rt / 2 ^ 8) * N₂))
    (by nlinarith [mul_le_mul_of_nonneg_left hN' hrt.le, mul_nonneg hrt.le (Nat.cast_nonneg D : (0 : ℝ) ≤ D)])
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
  exact le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
theorem range_ceil_le {r L Lc m₀ : ℕ} (hL : 2 ^ 40 ≤ L) (hdiv : r < 2 ^ 11 * (m₀ + 1)) (hm1 : 1 ≤ m₀)
    (hm0 : Lc + 9 ≤ m₀) : Lc + 2 * ⌈(r : ℝ) / (4 * (L : ℝ))⌉₊ + 6 ≤ 5 * m₀ := by
  have hLbig : (2 : ℝ) ^ 40 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < 4 * (L : ℝ) := by positivity
  have hq : ⌈(r : ℝ) / (4 * (L : ℝ))⌉₊ ≤ m₀ + 1 := by
    rw [Nat.ceil_le, div_le_iff₀ hLpos]
    have hr : (r : ℝ) < 2 ^ 11 * ((m₀ : ℝ) + 1) := by exact_mod_cast hdiv
    push_cast; nlinarith
  omega
theorem eight_mul_sub_one_le {e z E : ℝ} (hz : 0 ≤ z) (he : 0 ≤ e) (hE : E - 1 ≤ 2 * e) :
    8 * (E - 1) * z ≤ 32 * e * z := by nlinarith [mul_le_mul_of_nonneg_right hE hz, (mul_nonneg he hz : 0 ≤ e * z)]
theorem exp_neg_three_le_exp_neg_two {ρ D N : ℝ} (hρ : 0 ≤ ρ) (h : 2 * N ≤ 3 * D) :
    Real.exp (-(3 * ρ * D)) ≤ Real.exp (-(2 * ρ * N)) :=
  Real.exp_le_exp.mpr (by nlinarith)
end YangMills.Construction.GasComparison
end
