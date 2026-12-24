import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import YangMills.Moments.Correlations.MeanOfTheScoresOfTheCopies
import YangMills.Moments.CurvatureByReflection
import YangMills.Expansion.Observables.ComparisonFromBoundsOfAMoveProof
import YangMills.Moments.Correlations.NumbersOfTheLaw
import YangMills.Moments.FreeEnergy.ExponentialMomentOfTheSizesProof
noncomputable section

namespace YangMills.Construction.MomentLaw
theorem range_pow_times_power_le {x r : ℝ} (hx : 1 ≤ x) (hr : 0 ≤ r) (hrx : r ≤ 2 * x ^ ((1 : ℝ) / 100))
    (n : ℕ) (a b : ℝ) (hab : (n : ℝ) / 100 + a ≤ b) : r ^ n * x ^ a ≤ 2 ^ n * x ^ b := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrx n) (Real.rpow_nonneg hx₀.le a)).trans ?_
  rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀, one_div, inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hab) (by positivity)

def partitionConstant (k : ℕ) (M : ℝ) : ℝ := (∑ π : Finpartition (Finset.univ : Finset (Fin k)),
    ((π.parts.card - 1).factorial : ℝ) * π.parts.card * M ^ π.parts.card) * 2 ^ (4 * k)

/-- The powers of the range add to exactly four times the order for every partition.
Only here is the range converted into a power of the coupling. -/
theorem finiteBlock_productError_rate {k : ℕ} (hk : k ≤ 8) {x M r : ℝ} (hx : 1 ≤ x) (hM : 0 ≤ M)
    (hr : 0 ≤ r) (hrx : r ≤ 2 * x ^ ((1 : ℝ) / 100)) : (∑ π : Finpartition (Finset.univ : Finset (Fin k)),
    ((π.parts.card - 1).factorial : ℝ) * ((π.parts.card : ℝ) * x ^ (-(34 / 100 : ℝ)) * ∏ B ∈ π.parts,
    (M * r ^ (4 * B.card)))) ≤ partitionConstant k M * x ^ (-(1 / 100 : ℝ)) := by
  have hs := range_pow_times_power_le hx hr hrx (4 * k) (-(34 / 100)) (-(1 / 100)) (by
    have : (k : ℝ) ≤ 8 := by exact_mod_cast hk
    push_cast
    linarith)
  rw [partitionConstant, mul_assoc _ ((2 : ℝ) ^ (4 * k)), Finset.sum_mul]; refine Finset.sum_le_sum fun π _ => ?_
  have hsum : ∑ J ∈ π.parts, J.card = k := by simpa using π.sum_card_parts
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hs (by positivity))

def finiteWindowConstant (C C₀ CO CM CM1 : ℝ) : ℝ :=
  let K := (2 * (3 * C₀ + 1)) ^ 8
  2 * C * K * 2 ^ 3 + C + 6000 * (|CO| * C * 2 ^ 4 + |CM| * 121 ^ 16 * C) +
    (|CM| * 120 ^ 16 * C + |CM| * C + |CM1|)

/-- Each block pays the same relative error after extracting its range factor. -/
theorem finiteWindow_numeric {x r N D C C₀ CO CM CM1 : ℝ} {b : ℕ}
    (hb : b ≤ 8) (hx : 1 ≤ x) (hr : 1 ≤ r) (hrx : r ≤ 2 * x ^ ((1 : ℝ) / 100))
    (hNx : N ≤ 6000 * x ^ ((1 : ℝ) / 1000)) (hD : 0 ≤ D) (hDx : D ≤ x⁻¹) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) :
    r ^ 3 * (x ^ ((1 : ℝ) / 2))⁻¹ * (2 * (3 * C₀ + 1) * r ^ 4) ^ b * ((C * x ^ ((1 : ℝ) / 9)) + C) +
      x ^ b * (C * x ^ (-(12 : ℝ))) + N * (|CO * r ^ (4 * b + 4) * x ^ (-(1 / 2) : ℝ)| * (C * x ^ ((1 : ℝ) / 9)) +
        (|CM * r ^ (4 * b)| * (121 ^ 16 * x ^ 4)) * (C * x ^ (-(8 : ℝ)))) +
      (|CM * r ^ (4 * b) * D| * 120 ^ 16 * (C * x ^ ((1 : ℝ) / 9)) + |CM * r ^ (4 * b)| * (C * x ^ (-(8 : ℝ))) +
        |CM1| * r ^ (4 * b) * D) ≤
      finiteWindowConstant C C₀ CO CM CM1 * (r ^ (4 * b) * x ^ (-(34 / 100 : ℝ))) := by
  let K := (2 * (3 * C₀ + 1)) ^ 8
  have hr₀ := zero_le_one.trans hr
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hK : (2 * (3 * C₀ + 1)) ^ b ≤ K := pow_le_pow_right₀ (by linarith) hb
  have charge (A : ℝ) (hA : 0 ≤ A) (n : ℕ) (a : ℝ) (ha : (n : ℝ) / 100 + a ≤ -(34 / 100)) :
      A * r ^ (4 * b) * (r ^ n * x ^ a) ≤ A * 2 ^ n * (r ^ (4 * b) * x ^ (-(34 / 100 : ℝ))) :=
    (mul_le_mul_of_nonneg_left (range_pow_times_power_le hx hr₀ hrx n a _ ha)
      (mul_nonneg hA (pow_nonneg hr₀ _))).trans_eq (by ring)
  have shrink (A : ℝ) (hA : 0 ≤ A) (a : ℝ) (ha : a ≤ -(34 / 100)) :
      A * r ^ (4 * b) * x ^ a ≤ A * (r ^ (4 * b) * x ^ (-(34 / 100 : ℝ))) :=
    by simpa only [pow_zero, one_mul, mul_one] using charge A hA 0 a (by simpa using ha)
  have hC' : C ≤ C * x ^ ((1 : ℝ) / 9) := le_mul_of_one_le_right hC (Real.one_le_rpow hx (by norm_num))
  have hD' : D ≤ x ^ (-(1 : ℝ)) := by rwa [Real.rpow_neg_one]
  dsimp only [finiteWindowConstant]
  simp only [abs_mul, abs_of_nonneg (pow_nonneg hr₀ _), abs_of_nonneg hD, abs_of_nonneg (Real.rpow_nonneg hx₀.le _)]
  rw [add_mul, add_mul, add_mul, add_mul, add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) (add_le_add (add_le_add ?_ ?_) ?_)
  · refine le_trans ?_ (charge (2 * C * K) (by positivity) 3 (-(1 / 2) + 1 / 9) (by norm_num))
    rw [mul_pow, ← pow_mul, Real.rpow_add hx₀, Real.rpow_neg hx₀.le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK (pow_nonneg hr₀ _)) (by positivity))
      (add_le_add le_rfl hC') (by positivity) (by positivity)).trans_eq ?_
    ring
  · rw [← Real.rpow_natCast x b, mul_left_comm, ← Real.rpow_add hx₀]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))) hC
    have : (b : ℝ) ≤ 8 := by exact_mod_cast hb
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · refine (mul_le_mul_of_nonneg_right hNx (by positivity)).trans ?_
    rw [mul_add, mul_add 6000, add_mul]; refine add_le_add ?_ ?_
    · refine le_trans ?_ ((charge (6000 * (|CO| * C)) (by positivity) 4
        (1 / 1000 + (-(1 / 2) + 1 / 9)) (by norm_num)).trans_eq ?_)
      · rw [Real.rpow_add hx₀, Real.rpow_add hx₀, pow_add]; exact le_of_eq (by ring)
      · ring
    · refine le_trans ?_ (shrink (6000 * (|CM| * 121 ^ 16 * C)) (by positivity) (1 / 1000 + (4 + -8)) (by norm_num))
      rw [Real.rpow_add hx₀, Real.rpow_add hx₀, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_of_eq (by ring)
  · refine le_trans ?_ (shrink (|CM| * 120 ^ 16 * C) (by positivity) (-1 + 1 / 9) (by norm_num))
    rw [Real.rpow_add hx₀]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD' (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
    ring
  · exact le_trans (le_of_eq (by ring)) (shrink (|CM| * C) (by positivity) (-8) (by norm_num))
  · exact (mul_le_mul_of_nonneg_left hD' (by positivity)).trans (shrink |CM1| (abs_nonneg _) (-1) (by norm_num))

/-- The 144th moment costs 144 · 2/10000 + 2/25 < 1/9. This leaves room for
the four powers of the range in the one-step error. -/
theorem finiteGoodPower_rate {x F good : ℝ} (hx : 1 ≤ x) (hF : 0 ≤ F) (hgood : good ≤ (2 : ℝ) ^ 144 *
    (1 + (x ^ ((1 : ℝ) / 2)) ^ 144 * (F * x ^ ((144 : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000) + 2 / 25)))) :
    good ≤ 2 ^ 144 * (1 + F) * x ^ ((1 : ℝ) / 9) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [← mul_left_comm F, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀] at hgood
  refine hgood.trans ?_; rw [mul_assoc, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (Real.one_le_rpow hx (by norm_num))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hF)) (by positivity)

theorem finiteBadPower_rate {x F : ℝ} (hx : 1 ≤ x) (hF : 0 ≤ F) : (F * x ^
    ((144 : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000) + 2 / 25)) / (x ^ (-(1 / 4 : ℝ))) ^ (144 : ℕ) ≤ F * x ^ (-(32 : ℝ)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [← Real.rpow_mul_natCast hx₀.le, mul_div_assoc, ← Real.rpow_sub hx₀]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hF


end YangMills.Construction.MomentLaw
end

open MeasureTheory
namespace YangMills.Construction.MomentLaw
open WeightedResponses TorusFields RenormalizationStepParameters ResponseInTheExpansion TorusLumps CellWindows in
open scoped Classical in
/-- The finite top law of the marked sample has the same single-stage hull bound. -/
theorem MomentPoint.integral_hullHit_le_of_siteMass {Λ : MomentParameters} (S : MomentPoint Λ)
    (u : ℕ) (hS : Measurable (S.atStage u)) (c : ℝ) (hRare : ∀ v : TorusSite (S.levelSide u),
      (S.law u (S.levelSide u)).real {w | v ∈ (stageState S.tower u (S.levelSide u) w).2.1} ≤ c)
    (B : Finset (TorusSite (S.levelSide u))) :
    let P := S.stageLaw u
    let H w : ℝ := if Disjoint (S.atStage u w).2.1 B then 0 else 1
    ∀ [IsProbabilityMeasure P], Integrable H P ∧ (∫ w, H w ∂P) ≤ (B.card : ℝ) * c := by
  intro P H hP
  let E (v : TorusSite (S.levelSide u)) :
      Set (MarkedSample Λ.stepParams u (S.levelSide u)) := {w | v ∈ (stageState S.tower u (S.levelSide u) w).2.1}
  have hm (d : Finset (TorusSite (S.levelSide u)) → Prop) :
      MeasurableSet {w | d (stageState S.tower u (S.levelSide u) w).2.1} :=
    (measurable_snd.comp hS) (MeasurableFibres.measurableSet_sigma_fst d)
  have hEm (v) : MeasurableSet (E v) := hm (fun Y => v ∈ Y)
  let U := ⋃ v ∈ B, E v; have hu : MeasurableSet U := MeasurableSet.biUnion B.countable_toSet fun v _ => hEm v
  have he : H = U.indicator 1 := funext fun w => by
    suffices hU : w ∈ U ↔ ¬ Disjoint (S.atStage u w).2.1 B by simp [Set.indicator, hU, H]
    simp only [U, Set.mem_iUnion, Finset.not_disjoint_iff]
    exact exists_congr fun v => ⟨fun ⟨hb, he⟩ => ⟨he, hb⟩, fun ⟨he, hb⟩ => ⟨hb, he⟩⟩
  rw [he]; refine ⟨(integrable_const (1 : ℝ)).indicator hu, ?_⟩
  rw [integral_indicator_one hu]; refine (measureReal_biUnion_finset_le B (fun v => E v)).trans ?_
  calc _ ≤ ∑ _ ∈ B, c := Finset.sum_le_sum fun v _ => hRare v
    _ = _ := by simp [nsmul_eq_mul]


open ProbabilityTheory Filter MomentMethod TorusFields WeightedResponses
open scoped Classical
private theorem clusterRange_pow_eight_le {x : ℝ} (hx : (8 : ℝ) ^ 100 ≤ x) :
    (TorusLumps.clusterRange x : ℝ) ^ 8 ≤ 256 * x ^ ((2 : ℝ) / 25) := by
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ 8 ^ 100 by norm_num).trans hx
  convert TorusLumps.clusterRange_pow_le hx1 8 using 1 <;> norm_num
theorem MomentPoint.supportProduct_sq_le_scoreProduct {k : ℕ} (B : Finset (Fin k)) {Fv Nv A : Fin k → ℝ} {c₀ CS r x : ℝ} (hA0 : ∀ i, 0 ≤ A i)
    (hA : ∀ i, A i ≤ CS * r ^ 4) (hr8 : r ^ 8 ≤ 256 * x) (hx : 1 ≤ x) (hae : ∀ i, |Fv i| ≤ c₀ * A i * Nv i) :
    (∏ i ∈ B, |Fv i|) ^ 2 ≤ ((1 + |c₀| * |CS|) ^ (2 * k) * 256 ^ k * x ^ k) * (∏ i ∈ B, Nv i) ^ 2 := by
  have hb : B.card ≤ k := by simpa using Finset.card_le_univ B
  set Dn : ℝ := 1 + |c₀| * |CS| with hDn
  have hDn1 : 1 ≤ Dn := le_add_of_nonneg_right (by positivity)
  let C := Dn ^ 2 * (256 * x)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hDn1) (by linarith)
  have h1 (i) (_ : i ∈ B) : |Fv i| ^ 2 ≤ C * Nv i ^ 2 := by
    have hprod : |c₀ * A i| ≤ Dn * r ^ 4 := by
      rw [abs_mul, abs_of_nonneg (hA0 i), hDn, add_mul, mul_assoc |c₀|]
      have hA' := (hA i).trans (mul_le_mul_of_nonneg_right (le_abs_self CS) (by positivity))
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left hA' (abs_nonneg _))
    refine (pow_le_pow_left₀ (abs_nonneg _) (hae i) 2).trans ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) hprod _).trans ?_
    rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left hr8 (sq_nonneg _)
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun i _ => sq_nonneg |Fv i|) h1).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hC hb).trans_eq ?_) (Finset.prod_nonneg fun i _ => sq_nonneg _)
  rw [show C = Dn ^ 2 * (256 * x) from rfl, mul_pow, mul_pow, ← pow_mul, mul_assoc]
section Boxes
variable {m : ℕ} [NeZero m]
private noncomputable def boxPlaquettes (o : TorusSite m) (R : ℝ) : Finset (TorusPlaquette m) :=
  ResponseInTheExpansion.supBall o R ×ˢ (Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2)

private theorem boxPlaquettes_card (o : TorusSite m) (R : ℝ) (hR : 0 ≤ R) :
    ((boxPlaquettes o R).card : ℝ) ≤ 16 * (2 * R + 1) ^ 4 := by
  have h1 : (Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2).card ≤ 16 :=
    (Finset.card_filter_le _ _).trans (by simp)
  unfold boxPlaquettes; rw [Finset.card_product, Nat.cast_mul, mul_comm]
  refine mul_le_mul (by exact_mod_cast h1) ?_ (Nat.cast_nonneg _) (by norm_num)
  exact ResponseInTheExpansion.card_subset_supBall_le_real o hR
    (S := ResponseInTheExpansion.supBall o R) (fun _ h => h)
end Boxes
section Point
variable {Λ : MomentParameters}
private structure SampleFacts (S : MomentPoint Λ) (CS Cs : ℝ) : Prop where
  measurable_state : ∀ u, Measurable (S.atStage u)
  scale_ge : (8 : ℝ) ^ 100 ≤ S.scaleCoupling
  window : S.lastSeparated + 2 * S.logIndex + 3 ≤ S.data.windowLevel
  held : ∀ᵐ w ∂(S.law S.lastSeparated (S.levelSide S.lastSeparated)), ∀ i : Fin Λ.k,
    |S.supportTotal S.lastSeparated (S.levelSide S.lastSeparated) i (S.state S.lastSeparated (S.levelSide S.lastSeparated) w)| ≤
      Λ.response.C₀ * ((S.data.supportSites Λ.stepParams.side S.lastSeparated i).card : ℝ) *
        S.meanScore S.lastSeparated (S.levelSide S.lastSeparated) i (S.state S.lastSeparated (S.levelSide S.lastSeparated) w)
  card_le : ∀ i : Fin Λ.k, ((S.data.supportSites Λ.stepParams.side S.lastSeparated i).card : ℝ) ≤ CS * (S.range : ℝ) ^ 4
  scores : ∀ B : Finset (Fin Λ.k), Integrable (scoreSquare B S) (S.stageLaw S.lastSeparated) ∧
    (∫ w, scoreSquare B S w ∂(S.stageLaw S.lastSeparated)) ≤ Cs
namespace MomentPoint
variable (S : MomentPoint Λ) {CS Cs : ℝ}
private theorem measurable_fieldAtLevel (h : SampleFacts S CS Cs) (u : ℕ) :
    Measurable fun w => (S.atStage u w).1 := measurable_fst.comp (h.measurable_state u)
theorem localCurvature_nonneg (u n : ℕ) [NeZero n] (W : TorusField n) : 0 ≤ S.localCurvature u n W :=
  Real.iSup_nonneg fun _ => norm_nonneg _
theorem measurable_localCurvature_map (u n : ℕ) [NeZero n] : Measurable (S.localCurvature u n) :=
  Measurable.iSup fun p => (continuous_curvature p.1.1 p.1.2.1 p.1.2.2).measurable
theorem measurableSet_goodConfig_of_disjoint {Ω : Type} [MeasurableSpace Ω]
    (u n : ℕ) [NeZero n] (W : Ω → TorusField n) (Y : Ω → Finset (TorusSite n)) (hW : Measurable W)
    (hY : MeasurableSet {w | Disjoint (Y w) (ResponseInTheExpansion.supBall (S.originSite u n) (8 * S.rangeSq))}) :
    MeasurableSet {w | S.IsGoodConfig u n (W w) (Y w)} := by
  have e : {w | S.IsGoodConfig u n (W w) (Y w)} =
      {w | Disjoint (Y w) (ResponseInTheExpansion.supBall (S.originSite u n) (8 * S.rangeSq))} ∩
        {w | S.localCurvature u n (W w) ≤ S.scaleCoupling ^ (-(1 / 4) : ℝ)} := by
    ext w; exact ⟨fun h => ⟨h.disjoint_lumps, h.curvature_le⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]; exact hY.inter (measurableSet_le ((S.measurable_localCurvature_map u n).comp hW) measurable_const)
private theorem measurable_localCurvature (h : SampleFacts S CS Cs) (u : ℕ) : Measurable fun w => S.localCurvature u
    (S.levelSide u) (S.atStage u w).1 := (S.measurable_localCurvature_map u _).comp (S.measurable_fieldAtLevel h u)
private theorem measurableSet_isGoodConfig (h : SampleFacts S CS Cs) (u : ℕ) :
    MeasurableSet {w | S.IsGoodConfig u (S.levelSide u) (S.atStage u w).1 (S.atStage u w).2.1} :=
  S.measurableSet_goodConfig_of_disjoint u (S.levelSide u) (fun w => (S.atStage u w).1)
    (fun w => (S.atStage u w).2.1) (S.measurable_fieldAtLevel h u)
    ((measurable_snd.comp (h.measurable_state u))
      (MeasurableFibres.measurableSet_sigma_fst (fun a => Disjoint a (ResponseInTheExpansion.supBall (S.originSite u (S.levelSide u)) (8 * S.rangeSq)))))
/-- A maximum over the local window is bounded by the sum of its raw plaquette powers. -/
private theorem localCurvature_pow_le_sum {u : ℕ} (w : S.Draw u) (q : ℕ) (hq : 0 < q) :
    S.localCurvature u (S.levelSide u) (S.atStage u w).1 ^ q ≤ ∑ p ∈ boxPlaquettes
    (S.originSite u (S.levelSide u)) (2 * S.rangeSq), curvature (S.atStage u w).1 p.1 p.2.1 p.2.2 ^ q := by
  let o := S.originSite u (S.levelSide u)
  let R : ℝ := 2 * S.rangeSq
  let W := (S.atStage u w).1; change boxCurvature o R W ^ q ≤ _
  unfold boxCurvature
  by_cases hE : IsEmpty {p : TorusPlaquette (S.levelSide u) // PlaquetteInBox o R p}
  · rw [Real.iSup_of_isEmpty _, zero_pow hq.ne']; exact Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
  · rw [not_isEmpty_iff] at hE
    obtain ⟨p, hp⟩ := exists_eq_ciSup_of_finite
      (f := fun p : {p : TorusPlaquette (S.levelSide u) // PlaquetteInBox o R p} => curvature W p.1.1 p.1.2.1 p.1.2.2)
    have hmem : p.1 ∈ boxPlaquettes o R := Finset.mem_product.mpr ⟨p.2.2 p.1.1 (by simp [plaquetteVertices]),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1⟩⟩
    rw [← hp]
    exact Finset.single_le_sum (f := fun e : TorusPlaquette (S.levelSide u) =>
      curvature W e.1 e.2.1 e.2.2 ^ q) (fun _ _ => pow_nonneg (norm_nonneg _) _) hmem

/-- Transport a common finite plaquette moment to the whole box maximum. -/
private theorem integral_localCurvature_pow_le_box (h : SampleFacts S CS Cs) {u : ℕ}
    [IsProbabilityMeasure (S.stageLaw u)] (q : ℕ) (hq : 0 < q) {A : ℝ} (hA : ∀ p : OrientedPlaquette (S.levelSide u),
      (∫ w, curvature (S.atStage u w).1 p.1.1 p.1.2.1 p.1.2.2 ^ q
        ∂(S.stageLaw u)) ≤ A) :
    let P := S.stageLaw u
    let V := fun w => S.localCurvature u (S.levelSide u) (S.atStage u w).1 ^ q
    Integrable V P ∧ (∫ w, V w ∂P) ≤ ((boxPlaquettes (S.originSite u (S.levelSide u)) (2 * S.rangeSq)).card : ℝ) * A := by
  intro P V; let E := boxPlaquettes (S.originSite u (S.levelSide u)) (2 * S.rangeSq)
  let f (e : TorusPlaquette (S.levelSide u)) w := curvature (S.atStage u w).1 e.1 e.2.1 e.2.2 ^ q
  have hf (e) : Integrable (f e) P :=
    ResponseInTheExpansion.integrable_curvature_pow P (S.measurable_fieldAtLevel h u) e.1 e.2.1 e.2.2 q
  have hsum : Integrable (fun w => ∑ e ∈ E, f e w) P := integrable_finsetSum _ fun e _ => hf e
  have hle (w) : V w ≤ ∑ e ∈ E, f e w := S.localCurvature_pow_le_sum w q hq
  have hV : Integrable V P := hsum.mono'
    ((S.measurable_localCurvature h u).pow_const q).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ V w from pow_nonneg (S.localCurvature_nonneg _ _ _) _)]
      exact hle w)
  refine ⟨hV, ?_⟩
  calc
    _ ≤ ∫ w, ∑ e ∈ E, f e w ∂P := integral_mono hV hsum hle
    _ = ∑ e ∈ E, ∫ w, f e w ∂P := integral_finsetSum _ fun e _ => hf e
    _ ≤ ∑ _ ∈ E, A := by
      refine Finset.sum_le_sum fun e he => ?_
      exact hA ⟨e, (Finset.mem_filter.mp (Finset.mem_product.mp he).2).2⟩
    _ = _ := by simp [E, nsmul_eq_mul]

theorem resp_admissible {u : ℕ} (hu : u ≤ S.data.windowLevel) : (S.resp u).HasControl :=
  (S.storedStageOnFlow hu).onFamily.admissible
theorem one_le_meanScore (u n : ℕ) [NeZero n]
    (hs : ∀ w, 0 ≤ (S.resp u).score w) (i : Fin Λ.k) (q : StageState S.tower u n) : 1 ≤ S.meanScore u n i q := by
  exact ResponseInTheExpansion.one_le_meanSiteScore_of_nonneg hs (S.supportAt u n i) q.2.1 q.2.2
/-- A single raw moment suffices for every order from two through eight. -/
private theorem finite_stage_envelopes (h : SampleFacts S CS Cs) {u : ℕ} (F₂ F₃ : ℝ) (hF₂ : 0 ≤ F₂) :
    let P := S.stageLaw u; let x := S.scaleCoupling
    let V w := S.localCurvature u (S.levelSide u) (S.atStage u w).1
    let K w : ℝ := if Disjoint (S.atStage u w).2.1 (ResponseInTheExpansion.supBall
      (S.originSite u (S.levelSide u)) (8 * S.rangeSq)) then 0 else 1
    ∀ [IsProbabilityMeasure P],
      (Integrable (fun w => V w ^ 144) P ∧ (∫ w, V w ^ 144 ∂P) ≤
        F₂ * x ^ ((144 : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000) + 2 / 25)) →
      (Integrable K P ∧ (∫ w, K w ∂P) ≤ F₃ * x ^ (-(32 : ℝ))) → (∀ q ≤ 48, Integrable (goodCurvaturePower u q S) P ∧
        (∫ w, goodCurvaturePower u q S w ∂P) ≤ (2 ^ 144 * (1 + F₂)) * x ^ ((1 : ℝ) / 9)) ∧
      Integrable (notGoodIndicator u S) P ∧ (∫ w, notGoodIndicator u S w ∂P) ≤ (F₂ + F₃) * x ^ (-(32 : ℝ)) := by
  intro P x V K hP h₂ h₃; have hx : 1 ≤ x := (show (1 : ℝ) ≤ 8 ^ 100 by norm_num).trans h.scale_ge
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hv (w) : 0 ≤ V w := S.localCurvature_nonneg _ _ _
  let t := x ^ ((1 : ℝ) / 2); have ht : 0 ≤ t := Real.rpow_nonneg hx₀.le _
  let δ := x ^ (-(1 / 4 : ℝ)); have hδ : 0 < δ := Real.rpow_pos_of_pos hx₀ _
  refine ⟨fun q hq => ?_, ?_⟩
  · let M w := (2 : ℝ) ^ 144 * (1 + t ^ 144 * V w ^ 144)
    have hM : Integrable M P := ((integrable_const (1 : ℝ)).add (h₂.1.const_mul (t ^ 144))).const_mul _
    have hbound (w) : ‖goodCurvaturePower u q S w‖ ≤ M w := by
      rw [Real.norm_eq_abs, goodCurvaturePower]; have htv := mul_nonneg ht (hv w)
      split_ifs
      · change |(1 + t * V w) ^ q| ≤ _; rw [abs_of_nonneg (by positivity)]
        refine (pow_le_pow_right₀ (le_add_of_nonneg_right htv) (by omega : q ≤ 144)).trans ?_
        simpa only [M, one_pow, mul_pow] using
          FinitePowerEstimates.add_pow_le_two_pow_mul 1 (t * V w) zero_le_one htv 144
      · rw [abs_zero]; dsimp [M]; positivity [hv w]
    have hI : Integrable (goodCurvaturePower u q S) P :=
      hM.mono' ((Measurable.ite (S.measurableSet_isGoodConfig h u)
        ((measurable_const.add ((S.measurable_localCurvature h u).const_mul t)).pow_const q)
        measurable_const)).aestronglyMeasurable (ae_of_all _ hbound)
    refine ⟨hI, finiteGoodPower_rate hx hF₂ ((integral_mono hI hM
      (fun w => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound w))).trans ?_)⟩
    unfold M
    rw [integral_const_mul, integral_add (integrable_const _) (h₂.1.const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h₂.2 (pow_nonneg ht _))) (by positivity)
  · have hI : Integrable (notGoodIndicator u S) P :=
      Integrable.piecewise (S.measurableSet_isGoodConfig h u).nullMeasurableSet
        (integrable_const (0 : ℝ)).integrableOn (integrable_const (1 : ℝ)).integrableOn
    have hbound (w) : notGoodIndicator u S w ≤ K w + V w ^ 144 / δ ^ 144 := by
      have hp : 0 ≤ V w ^ 144 / δ ^ 144 := by positivity [hv w]
      unfold notGoodIndicator K; split_ifs with hg
      · simpa only [zero_add] using hp
      · linarith
      · have hvd : δ ≤ V w := (lt_of_not_ge (fun hle : V w ≤ δ => hg ⟨by assumption, hle⟩)).le
        rw [zero_add]; exact (one_le_div (pow_pos hδ _)).2 (pow_le_pow_left₀ hδ.le hvd _)
      · exact le_add_of_nonneg_right hp
    have hB : (∫ w, notGoodIndicator u S w ∂P) ≤ ∫ w, K w + V w ^ 144 / δ ^ 144 ∂P :=
      integral_mono hI (h₃.1.add (h₂.1.div_const (δ ^ 144))) hbound
    rw [integral_add h₃.1 (h₂.1.div_const _), integral_div] at hB
    refine ⟨hI, hB.trans ?_⟩; rw [add_comm F₂, add_mul]
    exact add_le_add h₃.2 ((div_le_div_of_nonneg_right h₂.2 (by positivity)).trans
      (finiteBadPower_rate hx hF₂))

/-- An inactive barycentre has empty support and hence unit score. Duplicating
the padded family bounds every square with the same moment of order 2k. -/
private theorem scoreSquare_of_scoreMeanBound (hscore : SmallTorusCopies.scoreMeanBoundAt Λ.table Λ.response Λ.floor
    (Λ.k + Λ.k) Cs) (B : Finset (Fin Λ.k)) : Integrable (scoreSquare B S) (S.stageLaw S.lastSeparated) ∧
    (∫ w, scoreSquare B S w ∂(S.stageLaw S.lastSeparated)) ≤ Cs := by
  let t := S.lastSeparated; let n := S.levelSide t
  let f (i : Fin Λ.k) := if i ∈ B then barycentreFunction S i else 0
  have hn : n = 2 * Λ.table.side ^ (S.data.sideExponent + (S.data.windowLevel - t)) := by
    rw [pow_add, ← mul_assoc] <;> rfl
  have hprod (w : S.Draw t) : scoreSquare B S w =
      ∏ i, FreeEnergies.scoreMeanOver (scoredTower S) (Fin.append f f i) t n (S.atStage t w) := by
    simp only [scoreSquare, sq, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    apply congrArg (fun z : ℝ => z * z)
    refine Eq.trans ?_ (Finset.prod_subset (Finset.subset_univ B) (fun i _ hi => ?_))
    · refine Finset.prod_congr rfl fun i hi => ?_; simp only [f, if_pos hi]; rfl
    · simp [f, hi, FreeEnergies.scoreMeanOver, FreeEnergies.functionSites,
        FreeEnergies.fineWeight, ResponseInTheExpansion.weightSupportSites, ResponseInTheExpansion.meanSiteScore]
  have H := hscore S.tower (scoredTower S) S.β t _ n (Fin.append f f) rfl
    (S.controlled.restrictStages S.lastSeparated_le) (S.image.mono S.lastSeparated_le)
    hn (S.side_le.trans (S.period_le_levelSide t))
  rw [funext hprod]; exact H

/-- Bound the bad response by a finite score moment and a single bad-state probability. -/
private theorem finite_badResponse_envelope (h : SampleFacts S CS Cs) (hk : Λ.k ≤ 8)
    (B : Finset (Fin Λ.k)) (CB : ℝ) (hCB : 0 ≤ CB) :
    let P := S.stageLaw S.lastSeparated
    let x := S.scaleCoupling; let Q := Cs
    let G₀ := (1 + |Λ.response.C₀| * |CS|) ^ (2 * Λ.k) * 256 ^ Λ.k
    ∀ [IsProbabilityMeasure P], (Integrable (notGoodIndicator S.lastSeparated S) P ∧
        (∫ w, notGoodIndicator S.lastSeparated S w ∂P) ≤ CB * x ^ (-(32 : ℝ))) →
      (Integrable (scoreSquare B S) P ∧ (∫ w, scoreSquare B S w ∂P) ≤ Q) ∧
      ∃ M : S.Draw S.lastSeparated → ℝ, Integrable M P ∧ (∫ w, M w ∂P) ≤ (Q + (G₀ * Q + CB) / 2) * x ^ (-(12 : ℝ)) ∧
        ∀ᵐ w ∂P, x ^ (-(12 : ℝ)) * scoreSquare B S w + badResponseProduct B S w ≤ M w := by
  rintro P x Q G₀ hP ⟨hI, hbad⟩; have hx : 1 ≤ x := (show (1 : ℝ) ≤ 8 ^ 100 by norm_num).trans h.scale_ge
  have hx₀ : 0 < x := zero_lt_one.trans_le hx; obtain ⟨hS, hQ⟩ := h.scores B
  have hQ₀ : 0 ≤ Q := le_trans (b := ∫ w, scoreSquare B S w ∂P) (integral_nonneg fun _ => sq_nonneg _) hQ
  have hsize : (S.range : ℝ) ^ 8 ≤ 256 * x := by
    exact (clusterRange_pow_eight_le h.scale_ge).trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (2 : ℝ) / 25 ≤ 1)).trans_eq (Real.rpow_one x)) (by norm_num))
  have hsq : ∀ᵐ w ∂P, |responseProduct B S w| ^ 2 ≤ G₀ * x ^ Λ.k * scoreSquare B S w := by
    filter_upwards [h.held] with w hw
    have hsq' := MomentPoint.supportProduct_sq_le_scoreProduct B
      (A := fun i => ((S.data.supportSites Λ.stepParams.side S.lastSeparated i).card : ℝ))
      (fun _ => Nat.cast_nonneg _) h.card_le hsize hx hw
    simpa only [responseProduct, Finset.abs_prod] using! hsq'
  have hRbad (w) : badResponseProduct B S w = notGoodIndicator S.lastSeparated S w * |responseProduct B S w| := by
    rw [notGoodIndicator, responseProduct, Finset.abs_prod]; unfold badResponseProduct
    split_ifs <;> simp
  let ε := (x ^ 20)⁻¹; have hε : 0 < ε := inv_pos.mpr (pow_pos hx₀ _)
  have hed : ∀ᵐ w ∂P, badResponseProduct B S w ≤ ε / 2 * (G₀ * x ^ Λ.k) * scoreSquare B S w +
        1 / (2 * ε) * notGoodIndicator S.lastSeparated S w := by
    filter_upwards [hsq] with w hw
    rw [hRbad, notGoodIndicator]; split_ifs
    · rw [zero_mul, mul_zero, add_zero]; exact mul_nonneg (by positivity) (sq_nonneg _)
    · rw [one_mul, mul_one, mul_assoc (ε / 2)]
      exact (ConditionalMomentBounds.le_scaled_square_add_inv _ hε).trans
        (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl)
  let A := x ^ (-(12 : ℝ)) + ε / 2 * (G₀ * x ^ Λ.k)
  let M w := A * scoreSquare B S w + 1 / (2 * ε) * notGoodIndicator S.lastSeparated S w
  refine ⟨⟨hS, hQ⟩, M, (hS.const_mul A).add (hI.const_mul _), ?_, ?_⟩
  · unfold M; rw [integral_add (hS.const_mul _) (hI.const_mul _), integral_const_mul, integral_const_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left hQ (show 0 ≤ A by unfold A; positivity))
      (mul_le_mul_of_nonneg_left hbad (by positivity))).trans ?_
    unfold A; rw [add_mul, add_assoc, add_mul Q, mul_comm Q]; refine add_le_add le_rfl ?_
    calc
      _ ≤ ε / 2 * (G₀ * x ^ 8) * Q + 1 / (2 * ε) * (CB * x ^ (-(32 : ℝ))) := by gcongr
      _ = ((G₀ * Q + CB) / 2) * x ^ (-(12 : ℝ)) := by
        rw [show ε = (x ^ 20)⁻¹ by rfl, Real.rpow_neg hx₀.le, Real.rpow_neg hx₀.le,
          show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.rpow_natCast]
        field_simp
  · filter_upwards [hed] with w hw
    unfold M A; rw [add_mul, add_assoc]; exact add_le_add le_rfl hw

end MomentPoint
end Point
open ResponseInTheExpansion TorusLumps

/-- The ordinary moment envelopes needed for the finite response window through order eight. -/
def FiniteGoodEnvelopesAt {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) : Prop :=
    let P := S.stageLaw S.lastSeparated
    let x := S.scaleCoupling; let t := S.lastSeparated
    0 ≤ C ∧ (∀ u, t ≤ u → u ≤ t + S.logIndex → (∀ q ≤ 48, Integrable (goodCurvaturePower u q S) (S.stageLaw u) ∧
        (∫ w, goodCurvaturePower u q S w ∂(S.stageLaw u)) ≤ C * x ^ ((1 : ℝ) / 9)) ∧
      Integrable (notGoodIndicator u S) (S.stageLaw u) ∧ (∫ w, notGoodIndicator u S w ∂(S.stageLaw u)) ≤ C * x ^ (-(8 : ℝ))) ∧
    ∀ B : Finset (Fin Λ.k), (Integrable (scoreSquare B S) P ∧ (∫ w, scoreSquare B S w ∂P) ≤ C) ∧
      ∃ M : S.Draw t → ℝ, (Integrable M P ∧ (∫ w, M w ∂P) ≤ C * x ^ (-(12 : ℝ))) ∧
        ∀ᵐ w ∂P, x ^ (-(12 : ℝ)) * scoreSquare B S w + badResponseProduct B S w ≤ M w

def finiteGoodEnvelopesStatement : Prop :=
  ForAllHullPoints fun Λ C _ X S => Λ.k ≤ 8 → X ≤ S.scaleCoupling → FiniteGoodEnvelopesAt S (C 0)

private theorem finite_all_stage_envelopes {Λ : MomentParameters} (hfit : Λ.stepParams.Admissible)
    (hPlaquette : finitePlaquetteAt Λ.table Λ.floor)
    (hP : ∀ (S : MomentPoint Λ) (k N : ℕ) [NeZero N], IsProbabilityMeasure (S.law k N))
    (hRare : HullTrees.largeTorusHullRarityAt Λ.table Λ.floor) (CS Cs : ℝ) :
    ∃ CG CB X : ℝ, 0 ≤ CG ∧ 0 ≤ CB ∧ ∀ (S : MomentPoint Λ), X ≤ S.scaleCoupling → SampleFacts S CS Cs →
      (∀ u, S.lastSeparated ≤ u → u ≤ S.lastSeparated + S.logIndex →
        |S.coupling u - S.scaleCoupling| ≤ S.scaleCoupling / 2) →
      ∀ u, S.lastSeparated ≤ u → u ≤ S.lastSeparated + S.logIndex →
        let P := S.stageLaw u
        (∀ q ≤ 48, Integrable (goodCurvaturePower u q S) P ∧
        (∫ w, goodCurvaturePower u q S w ∂P) ≤ CG * S.scaleCoupling ^ ((1 : ℝ) / 9)) ∧
        Integrable (notGoodIndicator u S) P ∧ (∫ w, notGoodIndicator u S w ∂P) ≤ CB * S.scaleCoupling ^ (-(32 : ℝ)) := by
  obtain ⟨X₂, H₂⟩ := hPlaquette 144
  obtain ⟨c, hc, hRareAt⟩ := hRare
  obtain ⟨XH, hH⟩ := Filter.eventually_atTop.mp
    (LocalChainFloorsAux.eventually_mul_exp_neg_le_rpow_of_radius
      one_pos hc (by norm_num : (0 : ℝ) < 2) 1 (32 + 2 / 25))
  let FB : ℝ := 17 ^ 4 * 256
  let F : ℝ := 16 * FB * ((|1| * 2) ^ 144 + 2 ^ 144)
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨2 ^ 144 * (1 + F), F + FB, max X₂ XH, by positivity, by positivity, ?_⟩
  intro S hx hSamp hmove u ht hu P; let x := S.scaleCoupling; let y := S.coupling u
  obtain ⟨hx₂, hxH⟩ := max_le_iff.mp hx
  have hx1 : 1 ≤ x := (show (1 : ℝ) ≤ 8 ^ 100 by norm_num).trans hSamp.scale_ge
  have hx0 : 0 < x := zero_lt_one.trans_le hx1; have hw := hSamp.window
  have hu₀ : u ≤ S.data.windowLevel := by omega
  have hclose := hmove u ht hu; have hylo : x / 2 ≤ y := by linarith only [(abs_le.mp hclose).1]
  have hyhi : y ≤ 2 * x := by linarith only [(abs_le.mp hclose).2, hx1]
  let M := S.data.sideExponent + (S.data.windowLevel - u)
  have hpow : 2 ≤ M := by dsimp [M]; omega
  have hN : S.levelSide u = 2 * Λ.stepParams.side ^ M := by
    show S.data.period Λ.stepParams.side * Λ.stepParams.side ^ (S.data.windowLevel - u) = _
    simp only [LevelTestFunctions.LevelData.period, M, pow_add, mul_assoc]
  letI : IsProbabilityMeasure P := hP S _ _
  have hStage : (S.tower.stage u).coupling = y := (S.storedStageOnFlow hu₀).coupling_eq
  have hvol {R : ℝ} (hr : R ≤ 8 * S.rangeSq) (hr₀ : 0 ≤ R) : (2 * R + 1) ^ 4 ≤ FB * x ^ ((2 : ℝ) / 25) := by
    have hr8 : (8 : ℝ) ≤ S.range :=
      (TorusLumps.le_rpow_hundredth_of_pow_le (by norm_num) hSamp.scale_ge).trans (Nat.le_ceil _)
    have hr2 : (1 : ℝ) ≤ (S.range : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    rw [show (S.rangeSq : ℝ) = (S.range : ℝ) ^ 2 by simp [MomentPoint.rangeSq]] at hr
    calc
      _ ≤ (17 * (S.range : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 17 ^ 4 * (S.range : ℝ) ^ 8 := by ring
      _ ≤ 17 ^ 4 * (256 * x ^ ((2 : ℝ) / 25)) := mul_le_mul_of_nonneg_left
        (clusterRange_pow_eight_le hSamp.scale_ge) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  have hβ : 0 < S.β := zero_lt_one.trans_le (hfit.y₁_ge.trans (S.flowBounds.1 0 (Nat.zero_le _)))
  have hblock : IsBlockTorusSide Λ.stepParams (S.levelSide u) :=
    S.blockSide_mul_pow (le_trans (by norm_num) hfit.n₀_ge) _
  refine S.finite_stage_envelopes hSamp (u := u) F FB hF ?_ ?_
  · obtain ⟨hI, hV⟩ := S.integral_localCurvature_pow_le_box hSamp (u := u) 144 (by norm_num)
      (A := ((|1| * 2) ^ 144 + 2 ^ 144) * x ^ ((144 : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000)))
      fun p => by
        have hf := H₂ S.tower S.β x u (S.levelSide u) _ (S.towerAtCutoffOfPoint hu₀)
          S.marksMeasurable S.isCutoff hβ hblock hpow hN (hP S 0 _) (hP S u _) hx₂ hylo hyhi
          p.1.1 p.1.2.1 p.1.2.2 p.2
        simpa only [MomentPoint.atStage, MomentPoint.state, MarkedSample.stageState_fst, Nat.cast_ofNat] using! hf
    have hn : ((boxPlaquettes (S.originSite u (S.levelSide u)) (2 * S.rangeSq)).card : ℝ) ≤
        16 * (FB * x ^ ((2 : ℝ) / 25)) :=
      (boxPlaquettes_card _ _ (by positivity)).trans
        (mul_le_mul_of_nonneg_left (hvol (by linarith [(Nat.cast_nonneg S.rangeSq : (0 : ℝ) ≤ S.rangeSq)])
          (by positivity)) (by norm_num))
    refine ⟨hI, hV.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_)⟩
    change 16 * (FB * x ^ ((2 : ℝ) / 25)) * _ = F * x ^ ((144 : ℝ) * (-(1 / 2 : ℝ) + 2 / 10000) + 2 / 25)
    rw [Real.rpow_add hx0]; unfold F; ring
  let ball := ResponseInTheExpansion.supBall (S.originSite u (S.levelSide u)) (8 * S.rangeSq)
  have hAt : HullTrees.HullChainAtLevel Λ.table Λ.floor 1 S.β S.data.windowLevel S.data.sideExponent S.tower u
    (S.levelSide u) := ⟨⟨S.side_le, S.isCutoff, S.marksMeasurable, S.image⟩, hu₀, (fineSide_eq _ _ _).symm⟩
  have hRawHull := S.integral_hullHit_le_of_siteMass u (hSamp.measurable_state u)
    (Real.exp (-(c * (S.tower.stage u).coupling))) (hRareAt S.tower S.β _ _ u _ hAt) ball
  have hcard : (ball.card : ℝ) ≤ FB * x ^ ((2 : ℝ) / 25) :=
    (ResponseInTheExpansion.card_subset_supBall_le_real (S.originSite u (S.levelSide u))
      (show 0 ≤ 8 * (S.rangeSq : ℝ) by positivity) (S := ball) (fun _ h => h)).trans
      (hvol le_rfl (by positivity))
  have hex := hH x hxH (S.tower.stage u).coupling (by rw [Real.rpow_one, hStage]; linarith only [hylo])
  rw [one_mul] at hex
  refine ⟨hRawHull.1, hRawHull.2.trans ((mul_le_mul hcard hex (by positivity) (by positivity)).trans_eq ?_)⟩
  rw [mul_assoc, ← Real.rpow_add hx0]
  norm_num <;> rfl

open ResponseInTheExpansion RenormalizationStepParameters TorusLumps in
/-- Build the actual finite response envelopes from local chains and the present stage law. -/
theorem finiteGoodEnvelopes_holds
    (hPlaquette : HoldsOnParameterFamilies finitePlaquetteAt) (hRare : HoldsOnParameterFamilies HullTrees.largeTorusHullRarityAt)
    (hLive : liveStatesStatement) (hWeights : weightsSitesBelowScaleStatement) (hSites : farLevelSupportSitesStatement)
    (hW : scaleWindowStatement) (hScores : SmallTorusCopies.scoreMeanBoundStatement)
    (hLaw : chainMeasurabilityStatement) : finiteGoodEnvelopesStatement := by
  unfold finiteGoodEnvelopesStatement ForAllHullPoints
  refine forAllHullParameters_iff.mpr ?_
  filter_upwards [eventually_hullMomentConditions, eventually_hullFamily hPlaquette, eventually_hullFamily hRare,
    ForAllPoints.onHull hLive, ForAllPoints.onHull hWeights, ForAllPoints.onHull hSites,
    ForAllPoints.onHull hW, (forAllParameters_iff.mp
      (ForAllParameters.of_response hScores)).filter_mono hullMomentFilter_le]
    with Λ hD hS hH ⟨_, _, _, _, _, hlive⟩ ⟨_, _, _, _, _, hweight⟩ ⟨CS, _, _, _, _, hC⟩
      ⟨CW, c, XW, hc, hXW, HWin⟩ HQ
  have hfit := hD.table.fits Λ.floor hD.floor
  have hP (S : MomentPoint Λ) (u n : ℕ) [NeZero n] : IsProbabilityMeasure (S.law u n) :=
    (hLaw.2.2 Λ.stepParams hfit hD.table.L_gt S.tower S.isCutoff S.marksMeasurable S.β u n).1
  obtain ⟨Q, hQ, hbound⟩ := HQ (Λ.k + Λ.k) (by have := hD.min_order; omega)
  obtain ⟨CG, CB, XE, hCG, hCB, HE⟩ := finite_all_stage_envelopes hfit hS hP hH (CS 0) Q
  let X := max XW (max XE ((8 : ℝ) ^ 100))
  let G₀ := (1 + |Λ.response.C₀| * |CS 0|) ^ (2 * Λ.k) * 256 ^ Λ.k
  let C := max (max CG CB) (max Q (Q + (G₀ * Q + CB) / 2))
  refine ⟨fun _ => C, c, X, hc, hXW.trans (le_max_left _ _), @fun S hk hx => ?_⟩
  let P := S.stageLaw S.lastSeparated
  let x := S.scaleCoupling; let t := S.lastSeparated
  have hx' : max XW (max XE ((8 : ℝ) ^ 100)) ≤ x := hx; simp only [max_le_iff] at hx'
  obtain ⟨hxW, hxE, hx8⟩ := hx'; have hx₁ : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 8 ^ 100).trans hx8
  obtain ⟨_, _, hlog, hwindow, hcoupling⟩ := HWin S hxW
  letI : IsProbabilityMeasure P := hP S _ _
  have hF : SampleFacts S (CS 0) Q :=
    { measurable_state := fun u => stageStates_measurable Λ.stepParams hfit S.tower u _
      scale_ge := hx8
      window := hwindow
      held := by
        have ht := S.lastSeparated_le; have row := S.storedStageOnFlow ht
        have hresp := row.onFamily.admissible
        have hblock : IsBlockTorusSide Λ.stepParams (S.levelSide t) :=
          S.blockSide_mul_pow ((show 3 ≤ 4096 by decide).trans hfit.n₀_ge) _
        have hC1 : 1 ≤ (S.resp t).responseParams.C₀ := hresp.params_admissible.one_le_C₀ hD.table.a_ge
        filter_upwards [hlive S t ht _ hblock] with w hw i
        have hsites := congrArg (fun d => weightSupportSites Λ.stepParams.side d
          (S.levelSide t) (S.weight i _)) row.depth_eq
        have hsize := congrArg (fun d => weightNorm Λ.stepParams.side d
          (S.weight i (fineSide Λ.stepParams.side d (S.levelSide t)))) row.depth_eq
        have bound := SharedProofs.abs_supportResponseTotal_le (A := S.resp t) hresp hC1 hblock
          (S.weight i _) (hsize.le.trans (hweight S t S.lastSeparated_le_scaleLevel i).1) _ _ _ hw
        rwa [hsites, row.params_eq] at bound
      card_le := (hC S).1
      scores := S.scoreSquare_of_scoreMeanBound hbound }
  have hpoint := HE S hxE hF fun u ht hu => (hcoupling u ht (by omega)).1.trans hlog
  have hCG' : CG ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCB' : CB ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hQ' : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hE' : Q + (G₀ * Q + CB) / 2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hCG.trans hCG', fun u hlo hhi => ?_, fun B => ?_⟩
  · obtain ⟨hGood, hIb, hBad⟩ := hpoint u hlo hhi
    refine ⟨fun q hq => ⟨(hGood q hq).1, (hGood q hq).2.trans (mul_le_mul_of_nonneg_right hCG' (by positivity))⟩,
      hIb, hBad.trans ?_⟩
    exact mul_le_mul hCB' (Real.rpow_le_rpow_of_exponent_le hx₁ (by norm_num)) (by positivity) (hCB.trans hCB')
  · obtain ⟨⟨hI, hQ⟩, M, hM, hMB, hdom⟩ := S.finite_badResponse_envelope hF hk B CB hCB
      (hpoint t le_rfl (Nat.le_add_right ..)).2
    exact ⟨⟨hI, hQ.trans hQ'⟩, M, ⟨hM, hMB.trans (mul_le_mul_of_nonneg_right hE' (by positivity))⟩, hdom⟩

end YangMills.Construction.MomentLaw
