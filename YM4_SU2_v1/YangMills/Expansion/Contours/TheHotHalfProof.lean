import Mathlib.Probability.Independence.InfinitePi
import YangMills.Expansion.Observables.CalculusOfTwoMoves
noncomputable section
open MeasureTheory
namespace YangMills.Construction.BlockOrder
instance uniformUnitInterval_isProbability : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
open TorusFields MarkedIntegrals
private theorem randomOrderLaw_tie {n : ℕ} [NeZero n] (i j : TorusSite n) (hij : i ≠ j) : randomOrderLaw n {u | u i = u j} = 0 := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : TorusSite n => μ) hij
  rw [Measure.infinitePi_eq_pi] at hmap
  change (Measure.pi (fun _ : TorusSite n => μ)) ((fun u => (u i, u j)) ⁻¹' Set.diagonal ℝ) = 0
  rw [← Measure.map_apply (by fun_prop) measurableSet_diagonal, hmap, Measure.prod_apply measurableSet_diagonal]
  simp [Set.diagonal]
instance isProbabilityMeasure_randomOrderLaw (n : ℕ) [NeZero n] : IsProbabilityMeasure (randomOrderLaw n) := by
  unfold randomOrderLaw; infer_instance
open ClusterExpansionOfAStep.GroundDensityMeasurability
variable {n : ℕ} [NeZero n]
theorem precedingBlocks_eq_sum (F : Finset (TorusSite n) → ℝ) (Y : TorusSite n) (u : TorusSite n → ℝ) :
    F (precedingBlocks u Y) = ∑ A, Set.indicator {v | precedingBlocks v Y = A} (fun _ => F A) u := by
  rw [Fintype.sum_eq_single (precedingBlocks u Y)]
  · simp [Set.indicator]
  · intro A hA; simp [Set.indicator, Ne.symm hA]
theorem integrable_precedingBlocks (p : Finset (TorusSite n) → ℝ) (Y : TorusSite n) :
    Integrable (fun u => p (precedingBlocks u Y)) (randomOrderLaw n) := by
  simp_rw [precedingBlocks_eq_sum p Y]
  exact integrable_finsetSum _ fun A _ => (integrable_const (p A)).indicator (measurableSet_precedingBlocks_eq Y A)
theorem sum_increments_eq_sub {I J : Type} [DecidableEq I] [LinearOrder J] (f : I → J)
    (hf : Function.Injective f) (F : Finset I → ℝ) (s : Finset I) :
    ∑ Y ∈ s, (F (s.filter fun i => f i < f Y) - F (insert Y (s.filter fun i => f i < f Y))) = F ∅ - F s := by
  induction s using Finset.induction_on_max_value f with
  | empty => simp
  | insert a s ha hmax ih =>
    have hlt : ∀ z ∈ s, f z < f a := fun z hz => lt_of_le_of_ne (hmax z hz) fun h => ha (hf h ▸ hz)
    rw [Finset.sum_insert ha]
    have h1 : (insert a s).filter (fun i => f i < f a) = s := by
      rwa [Finset.filter_insert, ite_eq_right (lt_irrefl _), Finset.filter_eq_self]
    have h2 (Y) (hY : Y ∈ s) : (insert a s).filter (fun i => f i < f Y) = s.filter fun i => f i < f Y := by
      rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hmax Y hY))]
    rw [h1, Finset.sum_congr rfl fun Y hY => by rw [h2 Y hY], ih]
    ring
theorem randomOrderLaw_ae_injective (n : ℕ) [NeZero n] : ∀ᵐ u ∂randomOrderLaw n, Function.Injective u := by
  have hall : ∀ᵐ u ∂randomOrderLaw n, ∀ i j : TorusSite n, i ≠ j → u i ≠ u j := by
    simp only [ae_all_iff]; exact fun i j hij => measure_eq_zero_iff_ae_notMem.mp (randomOrderLaw_tie i j hij)
  filter_upwards [hall] with u hu i j hij using Decidable.byContradiction fun hne => hu i j hne hij
theorem sum_integral_precedingBlocks (F : Finset (TorusSite n) → ℝ) :
    ∑ Y, (∫ u, F (MarkedIntegrals.precedingBlocks u Y) -
      F (insert Y (MarkedIntegrals.precedingBlocks u Y)) ∂randomOrderLaw n) = F ∅ - F Finset.univ := by
  rw [← integral_finsetSum _ fun Y _ => integrable_precedingBlocks (fun A => F A - F (insert Y A)) Y]
  trans ∫ _u, (F ∅ - F Finset.univ) ∂randomOrderLaw n
  · exact integral_congr_ae ((randomOrderLaw_ae_injective n).mono fun u hu =>
      sum_increments_eq_sub u hu F Finset.univ)
  simp
private theorem ratio_ge_half {ch x r : ℝ} (hx : 1 ≤ ch * x) (hr : 1 - Real.exp (-(7 * ch * x)) ≤ r) : 1 / 2 ≤ r := by
  have he : Real.exp (-(7 * ch * x)) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), inv_div, div_one]
    linarith [Real.add_one_le_exp (7 * ch * x)]
  linarith
theorem integral_log_increment_bounds (F : Finset (TorusSite n) → ℝ) (Y : TorusSite n) {ch x : ℝ} (hx : 1 ≤ ch * x)
    (hF : ∀ A, 0 < F A ∧ (1 - Real.exp (-(7 * ch * x))) * F A ≤ F (insert Y A) ∧ F (insert Y A) ≤ F A) :
    let f := fun u => Real.log (F (MarkedIntegrals.precedingBlocks u Y)) -
      Real.log (F (insert Y (MarkedIntegrals.precedingBlocks u Y)))
    0 ≤ ∫ u, f u ∂randomOrderLaw n ∧ (∫ u, f u ∂randomOrderLaw n) ≤ Real.exp (-(6 * ch * x)) := by
  set e := Real.exp (-(7 * ch * x)) with he_def
  have hterm (A : Finset (TorusSite n)) : 0 ≤ Real.log (F A) - Real.log (F (insert Y A)) ∧
      Real.log (F A) - Real.log (F (insert Y A)) ≤ 2 * e := by
    obtain ⟨h0, h1, h2⟩ := hF A
    have hpos := (hF (insert Y A)).1
    have hlo := (le_div_iff₀ h0).mpr h1
    have hhi := (div_le_one h0).mpr h2; refine ⟨sub_nonneg.mpr (Real.log_le_log hpos h2), ?_⟩
    have h := SecondOrderMoves.abs_log_sub_log_le (a := 1) (by norm_num) (ratio_ge_half hx hlo)
    rw [Real.log_one, zero_sub, abs_of_nonneg (sub_nonneg.mpr hhi), Real.log_div hpos.ne' h0.ne', neg_sub] at h
    exact (le_abs_self _).trans (h.trans (by linarith only [hlo, he_def]))
  refine ⟨integral_nonneg fun u => (hterm _).1, ?_⟩
  refine (integral_mono (integrable_precedingBlocks (fun A => Real.log (F A) - Real.log (F (insert Y A))) Y)
    (integrable_const (2 * e)) fun _ => (hterm _).2).trans ?_
  rw [integral_const, probReal_univ, one_smul]; rw [he_def, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  exact le_trans (by linarith only [hx]) (Real.add_one_le_exp _)
end YangMills.Construction.BlockOrder
open ProbabilityTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
theorem logPartitionEqSumDensities_of_bounds (hC : GasColumnsSmall) (hX : PartitionRatioBounds) :
    StepGas.LogPartitionEqSumDensities := by
  obtain ⟨r₀, hr₀, h⟩ := hC; refine ⟨r₀, hr₀, fun T hT hle => ?_⟩
  obtain ⟨y₀, hy⟩ := h T hT hle; refine ⟨max y₀ (1 / T.gasRate), fun y hyy R hRT hx' n _ G hG => ?_⟩
  obtain ⟨-, xpos, xuniv, -, xrat⟩ := hX R n G T.gasRate (hy y (le_trans (le_max_left _ _) hyy) R hRT hx' n G hG)
  have hx1 : 1 ≤ T.gasRate * R.coupling :=
    (div_le_iff₀' hT.gasRate_pos).mp (((le_max_right _ _).trans hyy).trans hRT.le_coupling)
  refine ⟨⟨xpos ∅, ?_⟩, fun Y => ?_⟩
  · simpa only [StepGas.GasGround.blockDensity, xuniv, Real.log_one, sub_zero] using
      (BlockOrder.sum_integral_precedingBlocks (fun A => Real.log (G.xi A))).symm
  · refine BlockOrder.integral_log_increment_bounds G.xi Y hx1 fun A => ?_
    obtain ⟨h₁, h₂⟩ := xrat A Y; exact ⟨xpos A, (le_div_iff₀ (xpos A)).mp h₁, (div_le_one (xpos A)).mp h₂⟩
open Dobrushin StepGas StepSettings RenormalizationStepParameters StepFloors TorusFields MarkedIntegrals BlockOrder
variable {R : StepSetup}
open TorusLumps (offsetFrom add_siteOfInt_offsetFrom offsetFrom_add_siteOfInt)
theorem gasDensityForgets (hTwo : ExpectationsCloseOfGroundsAgreeNear)
    (hC : GasColumnsSmall) (hX : PartitionRatioBounds) : GasDensityForgets := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hTwo hC) ?_; rintro T hT ⟨⟨y₁, hy₁⟩, y₃, hy₃⟩
  refine ⟨max y₁ (max y₃ (2 / T.gasRate)), fun y hy R hRT hx' n n' _ _ G G' Y Y' N hG hG' hNm hA => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hyy₁, hyy₃, hyy₅⟩ := hy
  have hx2 : 2 ≤ T.gasRate * R.coupling := (div_le_iff₀' hT.gasRate_pos).mp (hyy₅.trans hRT.le_coupling)
  set δ := Real.exp (-(2 * T.gasRate * R.coupling) - T.rt * N / 2 ^ 8) with hδ
  have hlog : ∀ (m : ℕ) [NeZero m] (H : GasGround R m) (Z : TorusSite m) (A : Finset (TorusSite m)),
      H.IsCanonicalGround → 1 / 2 ≤ H.xi (insert Z A) / H.xi A ∧
      Real.log (H.xi A) - Real.log (H.xi (insert Z A)) = -Real.log (H.xi (insert Z A) / H.xi A) ∧
      MeasurableSet (H.NoSpinMeets Z) ∧ (H.gibbsLaw A).real (H.NoSpinMeets Z) = H.xi (insert Z A) / H.xi A := by
    intro m _ H Z A hH; obtain ⟨xm, xpos, -, xlaw, xrat⟩ := hX R m H T.gasRate (hy₃ y hyy₃ R hRT hx' m H hH)
    refine ⟨ratio_ge_half (by linarith : 1 ≤ T.gasRate * R.coupling) (xrat A Z).1, ?_, xm Z, xlaw A Z⟩
    rw [Real.log_div (xpos _).ne' (xpos _).ne', neg_sub]
  have pt (A : Finset (TorusSite n)) (A' : Finset (TorusSite n')) (hAA : BlockSetsAgreeNear A A' Y Y' N) :
      |(Real.log (G.xi A) - Real.log (G.xi (insert Y A))) -
        (Real.log (G'.xi A') - Real.log (G'.xi (insert Y' A')))| ≤ 2 * δ := by
    obtain ⟨hρ, hl, xm, hm⟩ := hlog n G Y A hG
    obtain ⟨hρ', hl', xm', hm'⟩ := hlog n' G' Y' A' hG'
    have h2 := hy₁ y hyy₁ R hRT hx' n n' G G' Y Y' N A A' hG hG' hNm hA hAA xm xm'; rw [hm, hm'] at h2
    rw [hl, hl', neg_sub_neg, abs_sub_comm]
    exact (SecondOrderMoves.abs_log_sub_log_le hρ hρ').trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  classical
  -- Index ranks by integer offsets from the block under test. Each torus reads
  -- distinct ranks, and the two rank assignments coincide throughout the box.
  let I := Fin 4 → ℤ; let π := Measure.infinitePi fun _ : I => volume.restrict (Set.Icc (0 : ℝ) 1)
  let F {m : ℕ} [NeZero m] (H : GasGround R m) (Z : TorusSite m) (u : TorusSite m → ℝ) := Real.log
    (H.xi (MarkedIntegrals.precedingBlocks u Z)) - Real.log (H.xi (insert Z (MarkedIntegrals.precedingBlocks u Z)))
  have pull {m : ℕ} [NeZero m] (H : GasGround R m) (Z : TorusSite m) :
      Integrable (fun u => F H Z (u ∘ offsetFrom Z)) π ∧ H.blockDensity Z = ∫ u, F H Z (u ∘ offsetFrom Z) ∂π := by
    have hm : Measurable fun u : I → ℝ => u ∘ offsetFrom Z := measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have hi : Function.Injective (offsetFrom Z) :=
      Function.LeftInverse.injective (g := fun h => Z + siteOfInt h) (add_siteOfInt_offsetFrom Z)
    have hp : Measure.map (fun u : I → ℝ => u ∘ offsetFrom Z) π = randomOrderLaw m := by
      simpa only [π, randomOrderLaw, Measure.infinitePi_eq_pi, Function.comp_def] using
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : I => volume.restrict (Set.Icc (0 : ℝ) 1)) hi
    have hint : Integrable (F H Z) (randomOrderLaw m) :=
      integrable_precedingBlocks (fun A => Real.log (H.xi A) - Real.log (H.xi (insert Z A))) Z
    rw [← hp] at hint; refine ⟨hint.comp_aemeasurable hm.aemeasurable, ?_⟩
    change (∫ u, F H Z u ∂randomOrderLaw m) = _
    rw [← hp, integral_map hm.aemeasurable hint.aestronglyMeasurable]
  obtain ⟨i₁, e₁⟩ := pull G Y; obtain ⟨i₂, e₂⟩ := pull G' Y'
  rw [e₁, e₂, ← integral_sub i₁ i₂]
  refine abs_integral_le_integral_abs.trans ((integral_mono (i₁.sub i₂).abs
    (integrable_const (2 * δ)) (fun u => ?_)).trans ?_)
  · refine pt _ _ (fun h hh => ?_)
    have key {m : ℕ} [NeZero m] (Z : TorusSite m) (hm : 2 * N + 2 < m) : offsetFrom Z (Z + siteOfInt h) = h :=
      offsetFrom_add_siteOfInt Z h fun i => by have := hh i; omega
    have zero {m : ℕ} (Z : TorusSite m) : offsetFrom Z Z = 0 := funext fun i => by simp [offsetFrom]
    simp only [MarkedIntegrals.precedingBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      key Y hA.lt_extent, key Y' hA.lt_extent', zero]
  · rw [integral_const, probReal_univ, one_smul]; rw [hδ, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    exact le_trans (by linarith only [hx2]) (Real.add_one_le_exp _)
end YangMills.Construction.ClusterExpansionOfAStep
open scoped Quaternion
namespace YangMills.Construction.ClusterExpansionOfAStep.BlockDensities
open BlockAverages TorusFields TorusLumps StepSettings RenormalizationStepParameters MarkedIntegrals BlockOrder ColdStepAtMirrorFrames
section
variable {n : ℕ} [NeZero n]
def precedingWeight (Y : TorusSite n) (A : Finset (TorusSite n)) : ℝ :=
  (randomOrderLaw n).real {u | MarkedIntegrals.precedingBlocks u Y = A}
theorem precedingWeight_nonneg (Y : TorusSite n) (A : Finset (TorusSite n)) : 0 ≤ precedingWeight Y A :=
  measureReal_nonneg
theorem integral_precedingBlocks (Y : TorusSite n) (F : Finset (TorusSite n) → ℝ) :
    ∫ u, F (MarkedIntegrals.precedingBlocks u Y) ∂(randomOrderLaw n) = ∑ A, precedingWeight Y A * F A := by
  simp_rw [precedingBlocks_eq_sum F Y]; rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_indicator (GroundDensityMeasurability.measurableSet_precedingBlocks_eq Y A)]
    simp [precedingWeight, mul_comm, Measure.real]
  · exact fun A _ => (integrable_const (F A)).indicator (GroundDensityMeasurability.measurableSet_precedingBlocks_eq Y A)
theorem sum_precedingWeight (Y : TorusSite n) : ∑ A, precedingWeight Y A = 1 := by
  simpa using (integral_precedingBlocks (n := n) Y (fun _ => 1)).symm
theorem blockDensityAt_eq_sum (R : StepSetup) (Y : TorusSite n) (V : TorusField n) : R.blockDensityAt Y V =
    ∑ A, precedingWeight Y A * (Real.log (R.markedIntegral A V) - Real.log (R.markedIntegral (insert Y A) V)) :=
  integral_precedingBlocks Y fun A => Real.log (R.markedIntegral A V) - Real.log (R.markedIntegral (insert Y A) V)
end
section
variable {n : ℕ}
section
theorem isCold_perturb {k : ℕ} (hk : k ≤ 3) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (τ : Fin k → ℝ) (V : TorusField n) (s : ℝ) (hs : 0 < s) (hV : IsCold s V)
    (hτ : ‖τ‖ ≤ s / 2 ^ 10) : IsCold (9 / 8 * s) (perturb c X τ V) := fun x μ ν h => by
  have hb (y : TorusSite n) (i : Fin 4) : ‖(perturb c X τ V y i : ℍ[ℝ]) - V y i‖ ≤ k * ‖τ‖ := by
    rw [BondMoves.perturb_eq_expUnit_mul]
    exact (NearFlatExpansion.unitDist_expUnit_mul_le _ _).trans ((BondMoves.bondMoveLinear c X (y, i)).le_of_opNorm_le
        ((BondMoves.norm_bondMoveLinear_le c X (y, i)).trans (by simp [show ∀ l, ‖X l‖ = 1 from hX])) τ)
  have h1 := FieldMoves.curvature_le_add_of_close hb x μ ν
  have h2 := hV x μ ν h
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  suffices h3 : (k : ℝ) * ‖τ‖ ≤ 3 * (s / 2 ^ 10) by linarith
  · exact mul_le_mul hk' hτ (norm_nonneg _) (by norm_num)
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem weight_le_of_le (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters) (hn1 : 0 < ℓ.n₁) (hrt : 0 < ℓ.rt) (m N : ℕ) (hN : N ≤ 2 * m + 4)
    (p : ℕ) (hw : ℓ.weight N = max 1 (((N : ℝ) / ℓ.n₁) ^ p) * Real.exp (ℓ.weightRate * N)) :
    ℓ.weight N ≤ (2 + 4 / ℓ.n₁) ^ p * (1 + m / ℓ.n₁) ^ p * (Real.exp (ℓ.rt / 2 ^ 8) * Real.exp (ℓ.rt * m / 2 ^ 9)) := by
  have hQ : max 1 (((N : ℝ) / ℓ.n₁) ^ p) ≤ (2 + 4 / ℓ.n₁) ^ p * (1 + m / ℓ.n₁) ^ p := by
    rw [← mul_pow]; have hm0 : (0 : ℝ) ≤ m / ℓ.n₁ := by positivity
    have h4 : (0 : ℝ) ≤ 4 / ℓ.n₁ := by positivity
    have hbig : 1 ≤ (2 + 4 / ℓ.n₁) * (1 + m / ℓ.n₁) :=
      one_le_mul_of_one_le_of_one_le (by linarith only [h4]) (by linarith only [hm0])
    refine max_le (one_le_pow₀ hbig) (pow_le_pow_left₀ (by positivity) ?_ _)
    have hNr : (N : ℝ) ≤ 2 * m + 4 := by exact_mod_cast hN
    have : (N : ℝ) / ℓ.n₁ ≤ (2 * m + 4) / ℓ.n₁ := div_le_div_of_nonneg_right hNr hn1.le
    have h5 : (2 * (m : ℝ) + 4) / ℓ.n₁ = 2 * (m / ℓ.n₁) + 4 / ℓ.n₁ := by ring
    linarith only [this, h5, mul_nonneg h4 hm0]
  have hR : Real.exp (ℓ.weightRate * N) ≤ Real.exp (ℓ.rt / 2 ^ 8) * Real.exp (ℓ.rt * m / 2 ^ 9) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hNr : (N : ℝ) ≤ 2 * m + 4 := by exact_mod_cast hN
    unfold StepParameters.weightRate
    suffices ℓ.rt / 2 ^ 10 * N ≤ ℓ.rt / 2 ^ 10 * (2 * m + 4) by linarith
    · exact mul_le_mul_of_nonneg_left hNr (by positivity)
  exact hw.symm ▸ mul_le_mul hQ hR (Real.exp_pos _).le (by positivity)
attribute [local irreducible] YangMills.Construction.TorusLumps.StepParameters.weight in
theorem interpolation_le_of_decay_fraction (ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters) (hrt : 0 < ℓ.rt) (ch x C Ck τ₀ P Q : ℝ) (hch : 0 < ch)
    (hx1 : 1 ≤ x) (hC : 0 ≤ C) (hCk : 0 < Ck) (hτ0 : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (hK : Ck * (2 / τ₀ ^ 3 + 8) * Q * Real.exp (ℓ.rt / 2 ^ 8) ≤ x) (m N k : ℕ)
    (hy : x ^ (C + 1) * P * Real.exp (-(1 / 4) * (ch * x + ℓ.rt * m / 2 ^ 8)) ≤ 1)
    (hWle : ℓ.weight N ≤ Q * P * (Real.exp (ℓ.rt / 2 ^ 8) * Real.exp (ℓ.rt * m / 2 ^ 9))) (hk : k ≤ 3) (θ : ℝ) (hθ : θ ≤ 27 / 40) :
    Ck * ((2 * Real.exp (-(ch * x) - ℓ.rt * m / 2 ^ 8)) / τ₀ ^ k +
        (2 * Real.exp (-(ch * x) - ℓ.rt * m / 2 ^ 8)) ^ (1 - (k : ℝ) / (40 : ℕ)) * (4 * x ^ C) ^ ((k : ℝ) / (40 : ℕ))) ≤
      Real.exp (-(θ * (ch * x))) / ℓ.weight N := by
  have hx0 : 0 < x := by linarith
  set u : ℝ := ch * x + ℓ.rt * m / 2 ^ 8 with hu_def
  have hu : 0 ≤ u := by positivity
  have he : -(ch * x) - ℓ.rt * m / 2 ^ 8 = -u := by rw [hu_def]; ring
  rw [he]; set E : ℝ := Real.exp (-(37 / 40) * u) with hE_def
  have hxC : 1 ≤ x ^ C := Real.one_le_rpow hx1 hC
  have hkr : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have t1 : 2 * Real.exp (-u) / τ₀ ^ k ≤ 2 * E / τ₀ ^ 3 := by
    have h1 : Real.exp (-u) ≤ E := Real.exp_le_exp.mpr (by linarith only [hu])
    have h2 : τ₀ ^ 3 ≤ τ₀ ^ k := pow_le_pow_of_le_one hτ0.le hτ1 hk
    have h3 : 0 < τ₀ ^ 3 := by positivity
    exact div_le_div₀ (by positivity) (by linarith) h3 h2
  have t2 : (2 * Real.exp (-u)) ^ (1 - (k : ℝ) / (40 : ℕ)) ≤ 2 * E := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (sub_le_self _ (by positivity)))
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hkr hu]))
      (Real.exp_pos _).le (by norm_num)
  have t3 : (4 * x ^ C) ^ ((k : ℝ) / (40 : ℕ)) ≤ 4 * x ^ C :=
    Real.rpow_le_self_of_one_le (by linarith) (by push_cast; linarith)
  have step1 : Ck * ((2 * Real.exp (-u)) / τ₀ ^ k + (2 * Real.exp (-u)) ^ (1 - (k : ℝ) / (40 : ℕ)) *
      (4 * x ^ C) ^ ((k : ℝ) / (40 : ℕ))) ≤ Ck * (2 / τ₀ ^ 3 + 8) * x ^ C * E := by
    rw [show Ck * (2 / τ₀ ^ 3 + 8) * x ^ C * E = Ck * (2 * E / τ₀ ^ 3 * x ^ C + 2 * E * (4 * x ^ C)) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add (t1.trans (le_mul_of_one_le_right (by positivity) hxC))
      (mul_le_mul t2 t3 (Real.rpow_nonneg (by positivity) _) (by positivity))) hCk.le
  have hW0 : 0 < ℓ.weight N := WilsonExpansion.weight_pos ℓ N
  refine step1.trans ?_; rw [le_div_iff₀ hW0]; rw [Real.rpow_add_one hx0.ne' C] at hy
  set S := Real.exp (ℓ.rt / 2 ^ 8) with hS; set T := Real.exp (ℓ.rt * m / 2 ^ 9) with hT
  have hET : E * T ≤ Real.exp (-(1 / 4) * u) * Real.exp (-(θ * (ch * x))) := by
    rw [hE_def, hT, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      rw [hu_def]
      linarith only [mul_nonneg hrt.le (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_right hθ (mul_nonneg hch.le hx0.le)])
  calc Ck * (2 / τ₀ ^ 3 + 8) * x ^ C * E * ℓ.weight N
      ≤ Ck * (2 / τ₀ ^ 3 + 8) * x ^ C * E * (Q * P * (S * T)) := mul_le_mul_of_nonneg_left hWle (by positivity)
    _ = (Ck * (2 / τ₀ ^ 3 + 8) * Q * S) * (x ^ C * P * E * T) := by ring
    _ ≤ x * (x ^ C * P * E * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ x * (x ^ C * P * (Real.exp (-(1 / 4) * u) * Real.exp (-(θ * (ch * x))))) := by
        rw [mul_assoc (x ^ C * P)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hET (by positivity)) hx0.le
    _ = (x ^ C * x * P * Real.exp (-(1 / 4) * u)) * Real.exp (-(θ * (ch * x))) := by ring
    _ ≤ Real.exp (-(θ * (ch * x))) := mul_le_of_le_one_left (Real.exp_pos _).le hy
theorem blockDensity_eq (R : StepSetup) [NeZero n] (y : TorusSite n) (V : TorusField n) :
    R.blockDensity n y V = R.blockDensityAt y V := by
  rw [StepSettings.StepSetup.blockDensity, dite_eq_right (NeZero.ne n)]
def SmallOrderInterpolation (Cm : ℝ) : Prop :=
  ∀ k ≤ 3, ∀ (u : (Fin k → ℝ) → ℝ) (τ₀ M₀ Mp : ℝ), 0 < τ₀ → 0 < M₀ → 0 ≤ Mp → (∀ τ, ‖τ‖ ≤ τ₀ → ContDiffAt ℝ 40 u τ) →
    (∀ τ, ‖τ‖ ≤ τ₀ → |u τ| ≤ M₀) → (∀ τ, ‖τ‖ ≤ τ₀ → ‖iteratedFDeriv ℝ 40 u τ‖ ≤ Mp) →
    |iteratedFDeriv ℝ k u 0 (fun l => Pi.single l 1)| ≤
        Cm * (M₀ / τ₀ ^ k + M₀ ^ (1 - (k : ℝ) / (40 : ℕ)) * Mp ^ ((k : ℝ) / (40 : ℕ)))
theorem exists_smallOrderInterpolation (hI : LandauKolmogorovMultivariateAtZero) :
    ∃ Cm : ℝ, 0 < Cm ∧ SmallOrderInterpolation Cm := by
  choose C hC hmain using fun k : Fin 4 => hI k.val 40 (by omega)
  refine ⟨∑ k, C k, Finset.sum_pos (fun k _ => hC k) Finset.univ_nonempty, ?_⟩
  intro k hk u τ₀ M₀ Mp hτ hM hMp hu h1 h2; let i : Fin 4 := ⟨k, by omega⟩
  have h := hmain i u τ₀ M₀ Mp hτ hM hMp hu h1 h2 fun σ m =>
    IteratedDerivative.iteratedFDeriv_perm ((hu 0 (by simpa using hτ.le)).of_le (by norm_cast; omega)) m σ
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)) (by positivity))
variable {R : StepSetup} {ch C : ℝ}
theorem blockDensity_perturb_eq [NeZero n] (y : TorusSite n) (V : TorusField n) {k : ℕ}
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) :
    (fun τ => R.blockDensity n y (perturb c X τ V)) = fun τ => ∑ A, precedingWeight y A •
      (Real.log (R.markedIntegral A (perturb c X τ V)) -
        Real.log (R.markedIntegral (insert y A) (perturb c X τ V))) := funext fun τ => by
  rw [blockDensity_eq, blockDensityAt_eq_sum]; simp
theorem contDiffAt_blockDensity_perturb (hS : R.LogMarkedIntegralSmooth C) [NeZero n] (hn : R.params.n₀ ≤ n)
    (y : TorusSite n) (V : TorusField n) {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (τ : Fin k → ℝ) (hc : IsCold (9 / 8 * R.params.threshold) (perturb c X τ V)) :
    ContDiffAt ℝ 40 (fun τ' => R.blockDensity n y (perturb c X τ' V)) τ := by
  rw [blockDensity_perturb_eq]; refine ContDiffAt.sum fun A _ => ContDiffAt.const_smul _ ?_
  exact (hS n hn A V k c X τ hc).1.sub (hS n hn (insert y A) V k c X τ hc).1
theorem norm_iteratedFDeriv_blockDensity_le (hS : R.LogMarkedIntegralSmooth C) [NeZero n]
    (hn : R.params.n₀ ≤ n) (y : TorusSite n) (V : TorusField n) {k : ℕ} (hk : k ≤ 3)
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (τ : Fin k → ℝ)
    (hc : IsCold (9 / 8 * R.params.threshold) (perturb c X τ V)) :
    ‖iteratedFDeriv ℝ 40 (fun τ' => R.blockDensity n y (perturb c X τ' V)) τ‖ ≤ 2 * R.coupling ^ C := by
  rw [blockDensity_perturb_eq]
  have hterm (A : Finset (TorusSite n)) : ContDiffAt ℝ 40 (fun τ' =>
      Real.log (R.markedIntegral A (perturb c X τ' V)) -
        Real.log (R.markedIntegral (insert y A) (perturb c X τ' V))) τ :=
    (hS n hn A V k c X τ hc).1.sub (hS n hn (insert y A) V k c X τ hc).1
  rw [iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := 40)
    (f := fun A τ' => precedingWeight y A • (Real.log (R.markedIntegral A (perturb c X τ' V)) -
        Real.log (R.markedIntegral (insert y A) (perturb c X τ' V))))
    (fun A _ => (hterm A).const_smul _)]
  refine (norm_sum_le _ _).trans ?_; rw [← one_mul (2 * R.coupling ^ C), ← sum_precedingWeight y, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hterm A), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (precedingWeight_nonneg y A)]
  refine mul_le_mul_of_nonneg_left ?_ (precedingWeight_nonneg y A)
  rw [fun_iteratedFDeriv_sub_apply (hS n hn A V k c X τ hc).1 (hS n hn (insert y A) V k c X τ hc).1]
  refine (norm_sub_le _ _).trans ?_
  linarith [(hS n hn A V k c X τ hc).2 hk hX, (hS n hn (insert y A) V k c X τ hc).2 hk hX]
theorem blockDensity_bounds (hA : R.MarkedIntegralStable ch) [NeZero n] (hn : R.params.n₀ ≤ n)
    (y : TorusSite n) (V : TorusField n) (hV : IsCold (9 / 8 * R.params.threshold) V) (hx : 1 ≤ ch * R.coupling) :
    0 ≤ R.blockDensity n y V ∧ R.blockDensity n y V ≤ Real.exp (-(6 * ch * R.coupling)) := by
  rw [blockDensity_eq]
  exact integral_log_increment_bounds (fun A => R.markedIntegral A V) y hx (fun A => hA n hn V hV A y)
end
structure CouplingBounds (R : StepSetup) (ch C Cm : ℝ) : Prop where
  threshold_pos : 0 < R.params.threshold
  threshold_le_one : R.params.threshold ≤ 1
  rt_pos : 0 < R.params.rt
  n₁_pos : 0 < R.params.n₁
  gasRate_pos : 0 < ch
  one_le_coupling : 1 ≤ R.coupling
  C_nonneg : 0 ≤ C
  Cm_pos : 0 < Cm
  large_coupling : Cm * (2 / (R.params.threshold / 2 ^ 11) ^ 3 + 8) * (2 + 4 / R.params.n₁) ^ 16000 *
    Real.exp (R.params.rt / 2 ^ 8) ≤ R.coupling
  decay_floor : ∀ m : ℕ, R.coupling ^ (C + 1) * (1 + m / R.params.n₁) ^ 16000 *
    Real.exp (-(1 / 4) * (ch * R.coupling + R.params.rt * m / 2 ^ 8)) ≤ 1
  one_le_gasRate_mul : 1 ≤ ch * R.coupling
  frame_le : 16 * R.params.rt * R.frameReach + 16 * R.params.rt ≤ ch * R.coupling
variable {R : StepSetup} {ch C Cm : ℝ}
/-- The zeroth and fortieth derivatives have a common scale D S. Homogeneity
lets the fixed multiplicity D enter the coupling threshold. The variable test
norm S then passes unchanged through the estimate. -/
theorem CouplingBounds.scaled_interpolation_bound {D : ℝ} (N : CouplingBounds R ch C (Cm * D))
    (hI : SmallOrderInterpolation Cm) (hD : 0 < D) {k : ℕ} (hk : k ≤ 3) (u : (Fin k → ℝ) → ℝ)
    (hu : ∀ τ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 → ContDiffAt ℝ 40 u τ) (m M : ℕ) (hM : M ≤ 2 * m + 4)
    (S θ : ℝ) (hS : 0 ≤ S) (hθ : θ ≤ 27 / 40) (hs : ∀ τ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 →
      |u τ| ≤ D * (2 * Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8)) * S)
    (hd : ∀ τ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 → ‖iteratedFDeriv ℝ 40 u τ‖ ≤ 4 * (D * R.coupling ^ C * S)) :
    |iteratedFDeriv ℝ k u 0 (fun l => Pi.single l 1)| ≤
      Real.exp (-(θ * (ch * R.coupling))) * S / R.params.weight M := by
  have hτ : 0 < R.params.threshold / 2 ^ 11 := by have := N.threshold_pos; positivity
  have hτ1 : R.params.threshold / 2 ^ 11 ≤ 1 := by linarith [N.threshold_le_one, N.threshold_pos]
  have hxC : 0 < R.coupling ^ C := Real.rpow_pos_of_pos (by linarith [N.one_le_coupling]) _
  rcases hS.eq_or_lt with rfl | hpos
  · have hz : Filter.EventuallyEq (nhds 0) u 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin k → ℝ) hτ] with τ ht
      simpa using hs τ (le_of_lt (by simpa using ht : ‖τ‖ < R.params.threshold / 2 ^ 11))
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hz k).self_of_nhds]; simp
  let Q := D * S; have hQ : 0 < Q := mul_pos hD hpos
  set A := 2 * Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8) with hA
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < 4 * R.coupling ^ C := by positivity
  have hi := hI k hk u _ (Q * A) (Q * (4 * R.coupling ^ C)) hτ (by positivity) (by positivity)
    hu (fun τ ht => (hs τ ht).trans_eq (by unfold Q; ring))
    (fun τ ht => (hd τ ht).trans_eq (by unfold Q; ring))
  have hscale : (Q * A) ^ (1 - (k : ℝ) / (40 : ℕ)) * (Q * (4 * R.coupling ^ C)) ^ ((k : ℝ) / (40 : ℕ)) =
      Q * (A ^ (1 - (k : ℝ) / (40 : ℕ)) * (4 * R.coupling ^ C) ^ ((k : ℝ) / (40 : ℕ))) := by
    rw [Real.mul_rpow hQ.le hA0.le, Real.mul_rpow hQ.le hB0.le]
    rw [mul_mul_mul_comm, ← Real.rpow_add hQ, sub_add_cancel, Real.rpow_one]
  rw [hscale] at hi
  have hn₁ := N.n₁_pos
  have hb := interpolation_le_of_decay_fraction R.params N.rt_pos ch R.coupling C (Cm * D)
    (R.params.threshold / 2 ^ 11) ((1 + m / R.params.n₁) ^ 16000) ((2 + 4 / R.params.n₁) ^ 16000)
    N.gasRate_pos N.one_le_coupling N.C_nonneg N.Cm_pos hτ hτ1 (by positivity) (by positivity)
    N.large_coupling m M k (N.decay_floor m) (weight_le_of_le _ hn₁ N.rt_pos m M hM 16000 rfl) hk θ hθ
  rw [← hA] at hb
  refine hi.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hb hpos.le).trans_eq (by ring)))
  unfold Q; ring
theorem CouplingBounds.size_le (N : CouplingBounds R ch C Cm) (m : ℕ) (hm : m ≤ 16 * R.frameReach) :
    Real.exp (-(6 * ch * R.coupling)) ≤ Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8) := by
  have h : (m : ℝ) ≤ 16 * R.frameReach := by exact_mod_cast hm
  exact Real.exp_le_exp.mpr (by
    linarith [N.frame_le, N.rt_pos, N.one_le_gasRate_mul, mul_le_mul_of_nonneg_left h N.rt_pos.le])
theorem CouplingBounds.isCold_perturb_ball (N : CouplingBounds R ch C Cm) {k : ℕ} (V : TorusField n)
    (hV : IsCold R.params.threshold V) (hk : k ≤ 3)
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (τ : Fin k → ℝ)
    (ht : ‖τ‖ ≤ R.params.threshold / 2 ^ 11) : IsCold (9 / 8 * R.params.threshold) (perturb c X τ V) :=
  isCold_perturb hk c X hX τ V R.params.threshold N.threshold_pos hV (by linarith [N.threshold_pos])
theorem smooth_blockDensity (N : CouplingBounds R ch C Cm) (hS : R.LogMarkedIntegralSmooth C) [NeZero n]
    (hn : R.params.n₀ ≤ n) (y : TorusSite n) (V : TorusField n) (hV : IsCold R.params.threshold V) {k : ℕ}
    (hk : k ≤ 3) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) :
    let G (τ : Fin k → ℝ) := R.blockDensity n y (perturb c X τ V)
    (∀ τ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 → ContDiffAt ℝ 40 G τ) ∧
    (∀ τ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 → ‖iteratedFDeriv ℝ 40 G τ‖ ≤ 2 * R.coupling ^ C) ∧
    ∀ τ : Fin k → ℝ, ‖τ‖ ≤ R.params.threshold / 2 ^ 11 → IsCold (9 / 8 * R.params.threshold) (perturb c X τ V) := by
  have hcold := N.isCold_perturb_ball V hV hk c X hX
  exact ⟨fun τ ht => contDiffAt_blockDensity_perturb hS hn y V c X τ (hcold τ ht),
    fun τ ht => norm_iteratedFDeriv_blockDensity_le hS hn y V hk c X hX τ (hcold τ ht), hcold⟩
def MixedBoundFromSupNorm (k : ℕ) (r A H D : ℝ) : Prop := ∀ u : (Fin k → ℝ) → ℝ, (∀ τ, ‖τ‖ ≤ r → ContDiffAt ℝ 40 u τ) →
    (∀ τ, ‖τ‖ ≤ r → |u τ| ≤ A) → (∀ τ, ‖τ‖ ≤ r → ‖iteratedFDeriv ℝ 40 u τ‖ ≤ H) →
    |iteratedFDeriv ℝ k u 0 (fun l => Pi.single l 1)| ≤ D
theorem mixed_sub_le_of_supNorm {k : ℕ} {r A B B' H D : ℝ} (I : MixedBoundFromSupNorm k r A H D)
    (hk : k ≤ 40) (hr : 0 ≤ r) {G G' : (Fin k → ℝ) → ℝ} (hG : ∀ τ, ‖τ‖ ≤ r → ContDiffAt ℝ 40 G τ)
    (hG' : ∀ τ, ‖τ‖ ≤ r → ContDiffAt ℝ 40 G' τ) (hd : ∀ τ, ‖τ‖ ≤ r → ‖iteratedFDeriv ℝ 40 G τ‖ ≤ B)
    (hd' : ∀ τ, ‖τ‖ ≤ r → ‖iteratedFDeriv ℝ 40 G' τ‖ ≤ B') (hB : B + B' ≤ H) (hs : ∀ τ, ‖τ‖ ≤ r → |G τ - G' τ| ≤ A) :
    |iteratedFDeriv ℝ k G 0 (fun l => Pi.single l 1) - iteratedFDeriv ℝ k G' 0 (fun l => Pi.single l 1)| ≤ D := by
  have h := I (fun τ => G τ - G' τ) (fun τ ht => (hG τ ht).sub (hG' τ ht)) hs (fun τ ht => by
    rw [fun_iteratedFDeriv_sub_apply (hG τ ht) (hG' τ ht)]
    exact (norm_sub_le _ _).trans ((add_le_add (hd τ ht) (hd' τ ht)).trans hB))
  have h0 : ‖(0 : Fin k → ℝ)‖ ≤ r := by simpa using hr
  rwa [fun_iteratedFDeriv_sub_apply ((hG 0 h0).of_le (by exact_mod_cast hk))
    ((hG' 0 h0).of_le (by exact_mod_cast hk)), _root_.sub_apply] at h
/-- Reversing the furthest unit direction negates the mixed derivative.
Thus a comparison of two local perturbations also gives decay in the support diameter. -/
theorem mixedDeriv_le_of_locality [NeZero n] {k : ℕ} {B : ℝ} (F : TorusField n → ℝ)
    (V : TorusField n) (y : TorusSite n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (h1 : 1 ≤ k) (hX : AreUnitVectors X) (hcmp : ∀ m X', supportDiam y c ≤ 2 * m + 4 → AreUnitVectors X' →
      (1 ≤ m → 2 * m + 2 < n ∧ ∀ τ, FieldsAgreeNear (perturb c X τ V) (perturb c X' τ V) y y m) →
      |mixedDeriv F V c X - mixedDeriv F V c X'| ≤ B) :
    |mixedDeriv F V c X| ≤ B := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun l : Fin k => supDist y (c l).1
  set D := Finset.univ.sup fun l : Fin k => supDist y (c l).1
  have hle (l) : supDist y (c l).1 ≤ D := Finset.le_sup (f := fun l : Fin k => supDist y (c l).1) (Finset.mem_univ l)
  have hdiam := TorusFields.supportDiam_le_two_mul y c hle
  let s (l : Fin k) : ℝ := if l = i then -1 else 1
  have hu : AreUnitVectors (fun l => s l • X l) := fun l => by
    simp only [norm_smul, hX l, mul_one]
    by_cases hl : l = i <;> simp [s, hl]
  have hag (hm : 1 ≤ D - 2) : 2 * (D - 2) + 2 < n ∧ ∀ τ, FieldsAgreeNear
      (perturb c X τ V) (perturb c (fun l => s l • X l) τ V) y y (D - 2) := by
    have hmax : D = supDist y (c i).1 := hi
    have hside := TorusFields.two_mul_supDist_le y (c i).1; refine ⟨by omega, fun τ b hb => ?_⟩
    have hfar : c i ≠ bondFrom y b := fun he => by
      have hd := supDist_add_le_of_offsetInBox y hb.1
      have hx : (c i).1 = y + siteOfInt b.1 := congrArg Prod.fst he; rw [hx] at hmax; omega
    unfold perturb; congr 2
    refine Finset.sum_congr rfl fun l _ => ?_; by_cases hl : l = i
    · subst l; simp [(hfar : c i ≠ ((bondFrom y b).1, (bondFrom y b).2))]
    · simp [s, hl]
  have h := hcmp (D - 2) _ (by omega) hu hag
  have hs : ∏ l, s l = -1 := by simp [s, Finset.prod_ite_eq']
  rw [TorusFields.mixedDeriv_scale_directions, hs, neg_one_smul, sub_neg_eq_add, ← two_mul, abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1 : ℝ) ≤ |2|)).trans h
theorem blockDensity_local (N : CouplingBounds R ch C Cm) (hI : SmallOrderInterpolation Cm)
    (hA : R.MarkedIntegralStable ch) (hB : R.DensitiesLocal ch) (hS : R.LogMarkedIntegralSmooth C) {n' : ℕ}
    [NeZero n] [NeZero n'] (hn : R.params.n₀ ≤ n) (hn' : R.params.n₀ ≤ n') (y : TorusSite n)
    (y' : TorusSite n') (V : TorusField n) (V' : TorusField n')
    (hV : IsCold R.params.threshold V) (hV' : IsCold R.params.threshold V') {k : ℕ}
    (c : Fin k → TorusBond n) (c' : Fin k → TorusBond n') (X X' : Fin k → imaginaryQuaternions)
    (hk : k ≤ 3) (hX : AreUnitVectors X) (hX' : AreUnitVectors X') (m M : ℕ) (hM : M ≤ 2 * m + 4)
    (hag : 1 ≤ m → 2 * m + 2 < n ∧ 2 * m + 2 < n' ∧
      ∀ τ, FieldsAgreeNear (perturb c X τ V) (perturb c' X' τ V') y y' m) :
    |mixedDeriv (R.blockDensity n y) V c X - mixedDeriv (R.blockDensity n' y') V' c' X'| ≤
      Real.exp (-(ch * R.coupling) / 2) / R.params.weight M := by
  have hσ := N.threshold_pos
  obtain ⟨hGb, hder, hcold⟩ := smooth_blockDensity N hS hn y V hV hk c X hX
  obtain ⟨hGb', hder', hcold'⟩ := smooth_blockDensity N hS hn' y' V' hV' hk c' X' hX'
  unfold mixedDeriv
  have bound : MixedBoundFromSupNorm k (R.params.threshold / 2 ^ 11)
      (2 * Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8)) (4 * R.coupling ^ C)
      (Real.exp (-(ch * R.coupling) / 2) / R.params.weight M) := by
    intro u hu; have he : -((1 / 2) * (ch * R.coupling)) = -(ch * R.coupling) / 2 := by ring
    have hD : CouplingBounds R ch C (Cm * 1) := by simpa using N
    simpa only [he, one_mul, mul_one] using
      hD.scaled_interpolation_bound hI one_pos hk u hu m M hM 1 (1 / 2) zero_le_one (by norm_num)
  refine mixed_sub_le_of_supNorm bound (by omega) (by positivity) hGb hGb' hder hder' (by linarith) (@fun τ ht => ?_)
  by_cases hm : 16 * R.frameReach < m
  · obtain ⟨hs, hs', h⟩ := hag (by omega)
    have hf := hB n n' hn hn' _ _ y y' m hm.le hs hs' (hcold τ ht) (hcold' τ ht) (h τ)
    linarith [Real.exp_pos (-(ch * R.coupling) - R.params.rt * (m : ℝ) / 2 ^ 8)]
  · obtain ⟨hl, hu⟩ := blockDensity_bounds hA hn y _ (hcold τ ht) N.one_le_gasRate_mul
    obtain ⟨hl', hu'⟩ := blockDensity_bounds hA hn' y' _ (hcold' τ ht) N.one_le_gasRate_mul
    exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ hl').trans hu, (sub_le_self _ hl).trans hu'⟩).trans
      ((N.size_le m (by omega)).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)))
theorem isCold_nine_eighths (hσ : 0 < R.params.threshold) (V : TorusField n) (hV : IsCold R.params.threshold V) :
    IsCold (9 / 8 * R.params.threshold) V := fun x μ ν h => by
  linarith [hV x μ ν h]
theorem blockDensity_translate (hσ : 0 < R.params.threshold) (hG : R.MarkedIntegralInvariant) [NeZero n]
    (hn : R.params.n₀ ≤ n) (y u : TorusSite n) (V : TorusField n) (hV : IsCold R.params.threshold V) :
    R.blockDensity n y (TorusFields.translate u V) = R.blockDensity n (y + u) V := by
  rw [blockDensity_eq, blockDensity_eq]; unfold StepSettings.StepSetup.blockDensityAt
  let e : TorusSite n ≃ TorusSite n := Equiv.addRight u
  let Φ : (TorusSite n → ℝ) ≃ᵐ (TorusSite n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hmp : MeasurePreserving Φ (randomOrderLaw n) (randomOrderLaw n) :=
    measurePreserving_piCongrLeft (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)) e
  have hΦ (w : TorusSite n → ℝ) (i : TorusSite n) : Φ w (i + u) = w i :=
    Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e w i
  have hE (w : TorusSite n → ℝ) : MarkedIntegrals.precedingBlocks (Φ w) (y + u) =
      (MarkedIntegrals.precedingBlocks w y).image (· + u) := by
    ext j; obtain ⟨i, rfl⟩ := (Equiv.addRight u).surjective j
    simp [MarkedIntegrals.precedingBlocks, hΦ]
  have hc := isCold_nine_eighths hσ V hV
  rw [← hmp.integral_comp Φ.measurableEmbedding (fun w' =>
    Real.log (R.markedIntegral (MarkedIntegrals.precedingBlocks w' (y + u)) V) -
      Real.log (R.markedIntegral (insert (y + u) (MarkedIntegrals.precedingBlocks w' (y + u))) V))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [hE, (hG n hn V (MarkedIntegrals.precedingBlocks w y) hc).2 u,
    (hG n hn V (insert y (MarkedIntegrals.precedingBlocks w y)) hc).2 u, Finset.image_insert]
theorem markedIntegral_empty (hArr : R.IsSymmetricWeight) (hrow : R.HasExpansions) (hL : 0 < R.params.side)
    [NeZero n] (hn : R.params.n₀ ≤ n) (V : TorusField n) :
    R.markedIntegral ∅ V = kernelImage R.params R.coupling R.functional n V := by
  have hle : n ≤ n * R.params.side := Nat.le_mul_of_pos_right n hL
  have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hlow (W) : R.avoidingPart ∅ W = R.functional (n * R.params.side) W := by
    unfold StepSettings.StepSetup.avoidingPart
    have hD := (hArr (n * R.params.side) (hn.trans hle)).2.1 W
    rw [← ENNReal.toReal_ofReal hD, ← (hrow.2.sum (n * R.params.side) hbs W)]
    have he : sitesInBlocks (m := n) R.params.side ∅ = ∅ := by ext x; simp [sitesInBlocks]
    rw [he]
    classical
    apply congrArg ENNReal.toReal; refine Finset.sum_congr (Finset.filter_congr ?_) (fun _ _ => rfl)
    exact fun Y _ => ⟨And.left, fun h => ⟨h, Finset.disjoint_empty_right Y⟩⟩
  unfold StepSettings.StepSetup.markedIntegral kernelImage
  rw [dite_eq_right (NeZero.ne n)]; simp [MarkedIntegrals.chartBondsInBlocks, hlow]
end
section
variable {R : StepSetup} {ch C Cm : ℝ}
theorem blockDensity_small_and_factorization (N : CouplingBounds R ch C Cm) (hI : SmallOrderInterpolation Cm)
    (hA : R.MarkedIntegralStable ch) (hB : R.DensitiesLocal ch) (hS : R.LogMarkedIntegralSmooth C)
    (hG : R.MarkedIntegralInvariant) (hArr : R.IsSymmetricWeight) (hrow : R.HasExpansions) (hL : 0 < R.params.side) :
    IsSmallDensity R.params (Real.exp (-(ch * R.coupling / 2))) R.blockDensity ∧
      ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V : TorusField n, IsCold R.params.threshold V →
        0 < R.markedIntegral Finset.univ V ∧ 0 < kernelImage R.params R.coupling R.functional n V ∧
        Real.log (kernelImage R.params R.coupling R.functional n V) =
          Real.log (R.markedIntegral Finset.univ V) + ∑ Y, R.blockDensity n Y V := by
  have hσ := N.threshold_pos
  have e : -(ch * R.coupling / 2) = -(ch * R.coupling) / 2 := by ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, @fun n _ hn V hV => ?_⟩
  · intro n _ hn y V hV k c X
    have h0 : IsCold (9 / 8 * R.params.threshold) (perturb c X (0 : Fin k → ℝ) V) := by
      simpa only [perturb_zero] using! isCold_nine_eighths hσ V hV
    exact (contDiffAt_blockDensity_perturb hS hn y V c X 0 h0).of_le (by norm_num)
  · intro n _ hn y γ V hV; rw [blockDensity_eq, blockDensity_eq, blockDensityAt_eq_sum, blockDensityAt_eq_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hi := fun B => (hG n hn V B (isCold_nine_eighths hσ V hV)).1 γ; rw [hi A, hi]
  · exact @fun n _ hn y u V hV => blockDensity_translate hσ hG hn y u V hV
  · intro n _ hn y V hV k c X h1 hk hX
    refine mixedDeriv_le_of_locality (R.blockDensity n y) V y c X h1 hX fun m X' hM hX' hag => ?_
    exact e.symm ▸ blockDensity_local N hI hA hB hS hn hn y y V V hV hV c c X X' hk hX hX' m _ hM
      fun hm => ⟨(hag hm).1, hag hm⟩
  · intro n n' _ _ hn hn' y y' V V' m hs hs' hV hV' hag k h X hk hh hX
    exact e.symm ▸ blockDensity_local N hI hA hB hS hn hn' y y' V V' hV hV'
      (fun l => bondFrom y (h l)) (fun l => bondFrom y' (h l)) X X (by omega) hX hX m m (by omega)
      fun _ => ⟨hs, hs', fun τ => fieldsAgreeNear_perturb h X τ V V' y y' m hs hs' hh hag⟩
  · have hc := isCold_nine_eighths hσ V hV; have y0 : TorusSite n := 0
    have h1 := (hA n hn V hc Finset.univ y0).1
    have h2 := (hA n hn V hc ∅ y0).1; rw [markedIntegral_empty hArr hrow hL hn V] at h2
    refine ⟨h1, h2, ?_⟩; simp_rw [blockDensity_eq]
    rw [← markedIntegral_empty hArr hrow hL hn V, add_comm, ← sub_eq_iff_eq_add]
    exact (sum_integral_precedingBlocks (fun A => Real.log (R.markedIntegral A V))).symm
theorem couplingBounds_of_admissible (T : ParameterAssignment) (hT : T.Admissible) (R : StepSetup) (y : ℝ)
    (hℓ : R.params = T.stepParameters y) (C Cm : ℝ) (hC : 0 ≤ C) (hCm : 0 < Cm) (hx1 : 1 ≤ R.coupling)
    (hbig : Cm * (2 / (T.threshold / 2 ^ 11) ^ 3 + 8) * (2 + 4 / T.n₁) ^ 16000 * Real.exp (T.rt / 2 ^ 8) ≤ R.coupling)
    (hF : T.FloorConditions (C + 1) 1 R.coupling) : CouplingBounds R T.gasRate C Cm := by
  have eσ : R.params.threshold = T.threshold := by rw [hℓ]; rfl
  have ert : R.params.rt = T.rt := by rw [hℓ]; rfl
  have en : R.params.n₁ = T.n₁ := by rw [hℓ]; rfl
  have hch := hT.gasRate_pos
  obtain ⟨y1, y2, y3⟩ := hF.gas_powers
  have hrt0 := hT.rt_pos
  have hp : 1 ≤ R.coupling ^ (1 / 90 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, hch, hx1, hC, hCm, ?_, ?_, ?_, ?_⟩
  · rw [eσ]; exact hT.σ_pos
  · rw [eσ]; exact hT.σ_one
  · rw [ert]; exact hrt0
  · rw [en]; exact StepFloors.n₁_pos hT
  · rw [eσ, ert, en]; exact hbig
  · intro m; rw [ert, en]
    have := y3 m
    have e : -(1 / 4) * (T.gasRate * R.coupling + T.rt * m / 2 ^ 8) =
        -(1 / 4 * (T.gasRate * R.coupling + T.rt * m / 2 ^ 8)) := by ring
    rwa [e]
  · clear hbig; linarith
  · exact ert.symm ▸ y1.trans y2
end
theorem _root_.YangMills.Construction.ClusterExpansionOfAStep.hotFactorization_of (hGas : StepGas.ColdGasBounds)
    (hDer : ClusterExpansionOfAStep.LogMarkedIntegralDerivativesBounded)
    (hCar : StepInvariance.MarkedIntegralInvariance)
    (hI : LandauKolmogorovMultivariateAtZero) : ClusterExpansionOfAStep.HotFactorization := by
  obtain ⟨Cm, hCm, hInt⟩ := exists_smallOrderInterpolation hI
  refine AtSmallStepRate.mono (AtSmallStepRate.and hGas (AtSmallStepRate.and hDer hCar)) ?_
  rintro T hT ⟨⟨ya, ha⟩, ⟨C, yb, hC, hb⟩, yc, hc⟩
  obtain ⟨yf, hf⟩ := StepFloors.eventuallyAbove T hT (C + 1) 1 (by linarith) one_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Cm * (2 / (T.threshold / 2 ^ 11) ^ 3 + 8) * (2 + 4 / T.n₁) ^ 16000 *
      Real.exp (T.rt / 2 ^ 8) := ⟨_, rfl⟩
  refine ⟨max (max (max ya yb) yc) (max yf (max K 1)), fun y hy R hOn hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨hya, hyb⟩, hyc⟩, hyf, hyK, hy1'⟩ := hy
  have hx := hOn.le_coupling
  have N : CouplingBounds R T.gasRate C Cm := couplingBounds_of_admissible T hT R y hOn.params_eq C Cm hC hCm
    (hy1'.trans hx) (hK ▸ hyK.trans hx) (hf R.coupling (hyf.trans hx))
  obtain ⟨hA, hB, hd⟩ := ha y hya R hOn hArr
  have hS := hb y hyb R hOn hArr; have hG := hc y hyc R hOn hArr
  have hL : 0 < R.params.side := Nat.pos_of_ne_zero (NeZero.ne R.params.side)
  obtain ⟨s1, s2⟩ := blockDensity_small_and_factorization N hInt hA hB hS hG hArr hOn.isStep.1 hL
  refine ⟨s1, fun n _ hn V hV => ?_⟩
  have hV' : IsCold R.params.threshold V := by rw [hOn.threshold_eq]; exact hV
  obtain ⟨t1, t2, t3⟩ := s2 n (by rw [hOn.n₀_eq]; exact hn) V hV'
  have tie := hd n hn V (by
    have := isCold_nine_eighths N.threshold_pos V hV'; rw [hOn.threshold_eq] at this
    exact this)
  rw [← tie]; exact ⟨t1, t2, t3⟩
end YangMills.Construction.ClusterExpansionOfAStep.BlockDensities
end
