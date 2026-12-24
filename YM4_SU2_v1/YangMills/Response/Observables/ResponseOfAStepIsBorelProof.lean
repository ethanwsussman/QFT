import YangMills.Response.Observables.PairsAtALevel
import YangMills.Polymers.Contours.FramesAlongUnitsProof
import YangMills.Polymers.Contours.JetsOfAMarkedFamilyProof
import YangMills.Response.Observables.ColdImageIsLinearProof
section
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusLumps TorusFields BlockAverages LumpContours StepCosts
/-- A continuous numerical majorant in the coupling, uniform in both fields. -/
theorem stepTransitionDensity_bounds (p : StepParameters) (x : ℝ)
    {n : ℕ} [NeZero n] (W : TorusField (n * p.side)) (b : BaseChoice p.side n) (V : TorusField n) :
    0 ≤ stepTransitionDensity p x W b V ∧ stepTransitionDensity p x W b V ≤
        ∏ _c : (stepBlockFrame p.side n).Cell × Fin 4, Real.exp (2 * |p.coupling * x|) := by
  unfold stepTransitionDensity; split
  · rename_i hb
    have hk (c) : 0 ≤ bondKernel p x (fineLevelField p n W) (coarseLevelField p n V) b c :=
      (bondKernel_pos_log p x n _ _ b c).1.le
    have hP := Finset.prod_nonneg (s := Finset.univ) fun c _ => hk c
    have hc : (1 : ℝ) ≤ ((baseChoices p (fineLevelField p n W)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨b, hb⟩
    refine ⟨mul_nonneg (by positivity) hP, (mul_le_of_le_one_left hP ?_).trans ?_⟩
    · exact (div_le_one (zero_lt_one.trans_le hc)).mpr hc
    · exact Finset.prod_le_prod₀ (fun c _ => hk c) fun c _ => bondKernel_le_exp p x _ _ b c
  · exact ⟨le_rfl, Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le⟩

theorem stepTransitionDensityBounds_of_bondKernel (hB : BondKernelBorel) : StepTransitionDensityBounds := by
  classical
  refine @fun p x n _ => ⟨fun b => ?_, _, fun W b V => stepTransitionDensity_bounds p x W b V⟩
  refine MeasurableFibres.measurable_of_countable_fibres
    (fun q : TorusField (n * p.side) × TorusField n => baseChoices p (fineLevelField p n q.1))
    (fun A => (hB.bases p n A).preimage measurable_fst)
    (fun A q => if b ∈ A then 1 / (A.card : ℝ) *
      ∏ c : (stepBlockFrame p.side n).Cell × Fin 4,
        bondKernel p x (fineLevelField p n q.1) (coarseLevelField p n q.2) b c else 0) ?_
  intro A; by_cases h : b ∈ A
  · simp only [if_pos h]; exact measurable_const.mul (Finset.measurable_prod _ fun c _ => hB.bond p x n b c)
  · simp only [if_neg h]; exact measurable_const
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields StepSettings RenormalizationStepParameters ColdStepAtMirrorFrames WeightedResponses
def MarkLawMeasurable : Prop := ∀ (T : ParameterAssignment), T.Admissible → ∀ (y : ℝ) (R : StepSetup),
    R.params = T.stepParameters y → R.params.Admissible → R.anchorRadius = T.ρA →
    IsCutoff R.ballRadius R.barrierFn → 16 ≤ R.frameReach → R.frameReach + 2 ≤ R.nextRange →
    ∀ (n : ℕ) [NeZero n], R.params.side ∣ n → 64 ≤ n → R.HasMeasurableMarkLaw n
open TorusFields TorusLumps StepSettings StepCosts StepFrames StateMeasurability RenormalizationStepParameters ColdChain
  BlockAverages ColdStepAtMirrorFrames WeightedResponses
theorem markLawMeasurable (hchart : ChartCoordMeasurable)
    (hframe : continuousOn_frameCoord_of_cold) : MarkLawMeasurable := by
  classical
  intro T hT y S hparams hadm hball hcut hreach₁₆ hreach₂ n _ hdvd hn bad
  have hchain : ColdChainConstants S.params.coupling T.δ₁ S.params.side T.lam S.anchorRadius T.σA T.cg T.N := by
    rw [hparams, hball]; exact hT.chain
  have hσA : S.params.threshold ≤ T.σA := by
    rw [hparams]; exact (show T.threshold ≤ T.σA by linarith [hT.σ_le, hT.σ_pos])
  have hcont := CoarseMeasurability.continuousOn_frameCoord_on_core hframe hadm hdvd hchain hσA
    hreach₁₆ hn (by omega) (fun _ => by omega)
  have hsize : S.params.side ∣ n ∧ 64 ≤ n := ⟨hdvd, hn⟩; simp only [markLaw, if_pos hsize]
  refine CoarseMeasurability.measurable_by_hotCore measurable_snd hadm hdvd hcont
    (fun C p => if bad ⊆ markedBonds S C then markProduct S C p.2 p.1 bad else 0) fun C hU hquat => ?_
  by_cases hsub : bad ⊆ markedBonds S C
  · simp only [if_pos hsub]
    exact CoarseMeasurability.measurable_markProduct hcut hchart C hU (measurable_fst.comp measurable_subtype_coe) bad hquat
  · simp only [if_neg hsub]; exact measurable_const
end YangMills.Construction.ResponseInTheExpansion
end
namespace YangMills.Construction.WeightedResponses.CaseMeanMeasurability
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion
open MeasureTheory
open TorusFields TorusLumps StepSettings StepCosts StepGas StateMeasurability BlockAverages ColdStepAtMirrorFrames ColdChain RenormalizationStepParameters StepFrames
open CoarseMeasurability
variable {R : StepSetup} {n : ℕ} [NeZero n]
variable {α : Type} [MeasurableSpace α] {Y : Finset (TorusSite n)}
open Classical in
theorem measurable_caseMean (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hS : R.IsWellPosed) (hblock : IsBlockTorusSide R.params (n * R.params.side))
    [StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side)]
    (H : TorusField n → CaseFunction R n) (C : Finset (TorusSite n))
    (hH : ∀ bad (Yt : Finset (TorusSite (n * R.params.side))) b, Measurable fun p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      if IsLiveState R.params R.coupling R.labelWeight p.2.1 Yt p.2.2 then H p.1 p.2.1 Yt p.2.2 bad b else 0)
    {v : α → TorusField n} (hv : Measurable v) {ω : α → Y → CoarseLabel R.labels.Ω R.params.side} (hω : Measurable ω)
    (hf : ∀ b ∈ markedBonds R C, MeasurableQuaternion fun a =>
      ((frameCoord R.params R.anchorRadius R.depth R.frameReach (v a) b : imaginaryQuaternions) : ℍ[ℝ])) :
    Measurable fun a => caseMean R C (v a) ⟨Y, ω a⟩ (H (v a)) := by
  have hmass : Measurable fun a => coarseStateMass R C (v a) ⟨Y, ω a⟩ := by
    unfold coarseStateMass
    refine Finset.measurable_fun_sum _ fun bad _ => Finset.measurable_fun_sum _ fun Yt _ =>
      Finset.measurable_fun_sum _ fun b _ => ?_
    exact measurable_massTerm hK hch hS.hasExpansions hS.admissible hS.isCutoff hblock C bad Yt b hv hω hf
  unfold caseMean
  refine (show Measurable (fun a => caseIntegral R C (v a) ⟨Y, ω a⟩ (H (v a))) from ?_).div
    (ENNReal.measurable_toReal.comp hmass)
  unfold caseIntegral
  refine Finset.measurable_fun_sum _ fun bad _ => Finset.measurable_fun_sum _ fun Yt _ =>
    Finset.measurable_fun_sum _ fun b _ => ?_
  let F (p : α × TorusField (n * R.params.side)) (l : Yt → R.labels.Ω) : ℝ :=
    let q : CoarseState R n := ⟨Y, ω p.1⟩
    let W := q.fieldWithStoredLinks p.2
    if IsHullState R.params R.range W Yt ∧ coarseStateOf R C W Yt l bad b = q then
      H (v p.1) W Yt l bad b * stepWeight R C (v p.1) W Yt l bad b else 0
  have hi := CoarseMeasurability.measurable_fillLabels_of_fixed_sets (β := ℝ) Yt
    (ω := fun p : α × TorusField (n * R.params.side) => ω p.1) (hω.comp measurable_fst)
    (fun S g => ∫ ν, g ν ∂(Measure.pi fun _ : S => R.labels.μ))
    (fun S g hg => (hg.stronglyMeasurable.integral_prod_right').measurable)
    (fun S hempty g => by
      simp [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : S => R.labels.μ)]) F
    (fun S d => by
      have hA : Measurable fun p : (α × TorusField (n * R.params.side)) × (S → R.labels.Ω) => p.1.1 :=
        measurable_fst.comp measurable_fst
      have hW := (measurable_fieldWithStoredLinks (R := R) Y).comp
        ((hω.comp hA).prodMk (measurable_snd.comp measurable_fst))
      have hl := measurable_labelsWithDefault hω Yt S d hA measurable_snd
      have hm := measurable_realMassIntegrand hK hch hS.hasExpansions hS.isCutoff hblock C bad Yt b
        (hv.comp hA) (hω.comp hA) hW hl
        (fun b hb => by
          exact ((hf b hb).comp hA))
      convert ((hH bad Yt b).comp ((hv.comp hA).prodMk (hW.prodMk hl))).mul hm using 1
      funext x; simp only [F, Function.comp_apply, Pi.mul_apply]
      split
      · rename_i he
        split
        · rfl
        · rename_i hdead
          have hz := le_antisymm (not_lt.mp fun hp => hdead ⟨he.1, hp⟩) (hS.hasExpansions.2.nonneg _ hblock _ _ _ he.1)
          simp [stepWeight, hz]
      · rw [mul_zero])
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := fieldHaar (n * R.params.side))).measurable
end YangMills.Construction.WeightedResponses.CaseMeanMeasurability

namespace YangMills.Construction.ResponseInTheExpansion
open scoped Topology
open MeasureTheory
open BlockAverages WeightedResponses StepSettings StepGas StepCosts RenormalizationStepParameters TorusFields TorusLumps ParametricIntegral
namespace GasJets
open PolymerCumulant (quotientConstant quotientConstant_nonneg norm_iteratedFDeriv_div_le)
open scoped Classical
section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_iteratedFDeriv_sum_le {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (x : E) (j : ℕ)
    (h : ∀ i ∈ s, ContDiffAt ℝ j (f i) x) :
    ‖iteratedFDeriv ℝ j (fun y => ∑ i ∈ s, f i y) x‖ ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ j (f i) x‖ := by
  rw [iteratedFDeriv_fun_sum_apply h]; exact norm_sum_le _ _
theorem norm_iteratedFDeriv_const_le {P : ℝ} (hP : 1 ≤ P) (c : ℝ) (τ : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun _ : E => c) τ‖ ≤ P ^ i * |c| := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; positivity
end Calculus
section Configurations
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Bound the observable and the kernel at the same rate. Their product
-- then costs 2P, for both numerator and denominator of the expectation.
variable (hD : ContDiffOnIntegralStatement) {k : ℕ} {Vt : (Fin k → ℝ) → TorusField n}
    {U : Set (Fin k → ℝ)} (hU : IsOpen U) {τ₀ : Fin k → ℝ} (hτ₀ : τ₀ ∈ U) {P κ Q : ℝ}
    (hP : 1 ≤ P) (hK : ∀ W b, KernelProductBounds R.params R.coupling W b Vt P κ Q)
    (hd : ∀ (Yt : Finset (TorusSite (n * R.params.side))) b p, 0 ≤ hullBaseDensity R Yt b p)
    {f : (Fin k → ℝ) → ConfigFunction R n} {Bf : ConfigFunction R n}
    (hf : ∀ Yt b p, ContDiff ℝ 40 (fun τ => f τ Yt b p))
    (hfj : ∀ Yt b p τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (fun τ' => f τ' Yt b p) τ‖ ≤ P ^ i * Bf Yt b p)
    (hint : ∀ τ ∈ U, ∀ Yt b, Integrable (coldIntegrand R (Vt τ) (f τ) Yt b) (fieldLabelMeasure R n Yt))
    (hBint : ∀ Yt b, Integrable (coldIntegrand R (Vt τ₀) Bf Yt b) (fieldLabelMeasure R n Yt))
include hD hU hτ₀ hP hK hd hf hfj hint hBint

theorem coldWeightedIntegral_jets : ContDiffOn ℝ 40 (fun τ => coldWeightedIntegral R (Vt τ) (f τ)) U ∧
      ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (fun τ => coldWeightedIntegral R (Vt τ) (f τ)) τ₀‖ ≤
        (2 * P) ^ i * coldWeightedIntegral R (Vt τ₀) Bf := by
  have hD1 : 1 ≤ 2 * P := by linarith
  have hB0 (Yt b p) : 0 ≤ Bf Yt b p := by
    simpa only [pow_zero, one_mul] using (norm_nonneg _).trans (hfj Yt b p τ₀ 0 (Nat.zero_le _))
  have hpiece (Yt) (b) : ContDiffOn ℝ 40
      (fun τ => ∫ p, coldIntegrand R (Vt τ) (f τ) Yt b p ∂fieldLabelMeasure R n Yt) U ∧ ∀ i ≤ 40, ‖iteratedFDeriv ℝ i
        (fun τ => ∫ p, coldIntegrand R (Vt τ) (f τ) Yt b p ∂fieldLabelMeasure R n Yt) τ₀‖ ≤
        (2 * P) ^ i * ∫ p, coldIntegrand R (Vt τ₀) Bf Yt b p ∂fieldLabelMeasure R n Yt := by
    have hsm (p) : ContDiff ℝ 40 (fun τ => coldIntegrand R (Vt τ) (f τ) Yt b p) :=
      (hf Yt b p).mul (contDiff_const.mul ((hK p.1 b).contDiff))
    have hjet (p) (τ) (j) (hj : j ≤ 40) : ‖iteratedFDeriv ℝ j (fun τ' => coldIntegrand R (Vt τ') (f τ') Yt b p) τ‖ ≤
        (2 * P) ^ j * coldIntegrand R (Vt τ) Bf Yt b p := by
      have hk := (hK p.1 b).contDiff
      unfold coldIntegrand; rw [two_mul P]
      refine FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add (hf Yt b p)
        (contDiff_const.mul hk) τ (n := j) (by exact_mod_cast hj) (p := P) (q := P)
        (fun i hi => hfj Yt b p τ i (hi.trans hj)) (@fun i hi => ?_)
      have hi' : (i : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hi.trans hj
      rw [PolymerCumulant.norm_iteratedFDeriv_const_mul (hd Yt b p) (hk.of_le hi').contDiffAt, mul_left_comm (P ^ i)]
      exact mul_le_mul_of_nonneg_left ((hK p.1 b).jets_le τ i (hi.trans hj)) (hd Yt b p)
    obtain ⟨c1, c2⟩ := hD (fieldLabelMeasure R n Yt) k 40 U (fun p τ => coldIntegrand R (Vt τ) (f τ) Yt b p)
      (fun p => (2 * P) ^ 40 * (κ * coldIntegrand R (Vt τ₀) Bf Yt b p)) hU
      (((hBint Yt b).const_mul κ).const_mul _) (fun p => (hsm p).contDiffOn)
      (fun τ hτ => (hint τ hτ Yt b).aestronglyMeasurable) (fun p j hj τ _ => by
        refine (hjet p τ j hj).trans ?_
        have h1 : coldIntegrand R (Vt τ) Bf Yt b p ≤ κ * coldIntegrand R (Vt τ₀) Bf Yt b p := by
          unfold coldIntegrand; rw [mul_left_comm κ, mul_left_comm κ]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((hK p.1 b).ratio_le τ τ₀) (hd Yt b p)) (hB0 Yt b p)
        have h3 : 0 ≤ coldIntegrand R (Vt τ) Bf Yt b p := mul_nonneg (hB0 Yt b p)
          (mul_nonneg (hd Yt b p) ((hK p.1 b).pos τ).le)
        exact mul_le_mul (pow_le_pow_right₀ hD1 hj) h1 h3 (by positivity))
    refine ⟨c1, fun i hi => ?_⟩
    have h := c2 i hi τ₀ hτ₀ (fun p => (2 * P) ^ i * coldIntegrand R (Vt τ₀) Bf Yt b p)
      ((hBint Yt b).const_mul _) fun p => hjet p τ₀ i hi
    rwa [integral_const_mul] at h
  have hin (Yt) (b) : ContDiffOn ℝ 40
      (fun τ => ∫ p, coldIntegrand R (Vt τ) (f τ) Yt b p ∂fieldLabelMeasure R n Yt) U := (hpiece Yt b).1
  refine ⟨ContDiffOn.sum fun Yt _ => ContDiffOn.sum fun b _ => hin Yt b, fun i hi => ?_⟩
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hi
  have hat (Yt b) : ContDiffAt ℝ i (fun τ => ∫ p, coldIntegrand R (Vt τ) (f τ) Yt b p ∂fieldLabelMeasure R n Yt) τ₀ :=
    ((hin Yt b).of_le hi').contDiffAt (hU.mem_nhds hτ₀)
  unfold coldWeightedIntegral
  refine (norm_iteratedFDeriv_sum_le _ _ τ₀ i fun Yt _ => ContDiffAt.sum fun b _ => hat Yt b).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun Yt _ => ?_
  refine (norm_iteratedFDeriv_sum_le _ _ τ₀ i fun b _ => hat Yt b).trans ?_
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ => (hpiece Yt b).2 i hi
theorem coldExpectation_jets {Eb : ℝ} (hone : ∀ τ ∈ U, ∀ Yt b, Integrable
    (coldIntegrand R (Vt τ) (fun _ _ _ => 1) Yt b) (fieldLabelMeasure R n Yt)) (hpos : ∀ τ ∈ U,
    0 < coldWeightedIntegral R (Vt τ) (fun _ _ _ => 1)) (hE : coldWeightedIntegral R (Vt τ₀) Bf ≤ Eb *
    coldWeightedIntegral R (Vt τ₀) (fun _ _ _ => 1)) : ContDiffAt ℝ 40 (fun τ => coldExpectation R (Vt τ) (f τ)) τ₀ ∧
    ‖iteratedFDeriv ℝ 40 (fun τ => coldExpectation R (Vt τ) (f τ)) τ₀‖ ≤ quotientConstant * Eb * (2 * P) ^ 40 := by
  obtain ⟨s1, j1⟩ := coldWeightedIntegral_jets hD hU hτ₀ hP hK hd hf hfj hint hBint
  obtain ⟨s2, j2⟩ := coldWeightedIntegral_jets hD hU hτ₀ hP hK hd (f := fun _ _ _ _ => 1)
    (Bf := fun _ _ _ => 1) (fun _ _ _ => contDiff_const)
    (fun _ _ _ τ i _ => by simpa using norm_iteratedFDeriv_const_le hP (1 : ℝ) τ i)
    hone (hone τ₀ hτ₀)
  obtain ⟨hs, hj⟩ := norm_iteratedFDeriv_div_le hU hτ₀ s1 s2 hpos (B := Eb) (D := 2 * P)
    (fun i hi => (j1 i hi).trans (mul_le_mul_of_nonneg_left hE (by positivity))) j2
  exact ⟨hs, (hj 40 le_rfl).trans_eq (by ring)⟩
end Configurations
-- Responses
variable {R : StepSetup} {n : ℕ} [NeZero n] {A : ResponseSetup R}
theorem hullBaseDensity_nonneg (hrow : R.HasExpansions) (hbs : IsBlockTorusSide R.params (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : 0 ≤ hullBaseDensity R Yt b p := by
  unfold hullBaseDensity; split_ifs with hh
  · refine mul_nonneg (hrow.2.nonneg _ hbs p.1 Yt p.2 hh) ?_; unfold baseLaw; split_ifs
    · positivity
    · exact le_rfl
  · exact le_rfl
theorem coupling_power_bound {x m B C : ℝ} (hx : 2 ≤ x) (hm : m ≤ x) (hB : B ≤ x) (hC : 0 ≤ C) :
    m * x ^ 40 + x ^ C * B ≤ x ^ (C + 42) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h41 : x ≤ x ^ 41 := le_self_pow₀ hx1 (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right (Real.one_le_rpow hx1 hC) (show 0 ≤ x ^ 41 by positivity)
  rw [Real.rpow_add hx0, show x ^ (42 : ℝ) = x ^ (42 : ℕ) by exact_mod_cast Real.rpow_natCast x 42]
  calc
    _ ≤ x * x ^ 40 + x ^ C * x ^ 41 :=
      add_le_add (mul_le_mul_of_nonneg_right hm (by positivity)) (mul_le_mul_of_nonneg_left (hB.trans h41) (by positivity))
    _ ≤ 2 * (x ^ C * x ^ 41) := by linarith
    _ ≤ x * (x ^ C * x ^ 41) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by ring
private theorem shift_cost_le {A P M B x y w C : ℝ} (hx : 2 ≤ x) (hxy : y ≤ x)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hM : 0 ≤ M) (hP₀ : 1 ≤ P) (hP : P ≤ A * x)
    (hm : quotientConstant * M * (2 * A) ^ 40 ≤ y) (hB : B ≤ y) :
    quotientConstant * (M * w) * (2 * P) ^ 40 + x ^ C * (B * w) ≤ x ^ (C + 42) * w := by
  have hq0 := quotientConstant_nonneg
  calc
    _ ≤ quotientConstant * (M * w) * (2 * (A * x)) ^ 40 + x ^ C * (B * w) := by gcongr
    _ = (quotientConstant * M * (2 * A) ^ 40 * x ^ 40 + x ^ C * B) * w := by
      rw [← mul_assoc 2, mul_pow (2 * A)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coupling_power_bound hx (hm.trans hxy) (hB.trans hxy) hC) hw
private theorem jet_parameter_le {k : ℕ} {X : Fin k → imaginaryQuaternions} {C a x : ℝ}
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hx : 1 ≤ x) (hk : k ≤ 3) (hu : AreUnitVectors X) :
    C * (a * x) * ((k : ℝ) + 1) ^ 2 * max 1 (∑ l, ‖X l‖) ≤ 48 * C * a * x := by
  have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
  have hs : ∑ l, ‖X l‖ = k := by simp [hu _]
  have hS3 : max 1 (∑ l, ‖X l‖) ≤ 3 := by rw [hs]; exact max_le (by norm_num) hk3
  have h16 : ((k : ℝ) + 1) ^ 2 ≤ 16 :=
    (pow_le_pow_left₀ (by positivity) (show (k : ℝ) + 1 ≤ 4 by linarith) 2).trans (by norm_num)
  calc
    _ ≤ C * (a * x) * 16 * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h16 (by positivity)) hS3 (by positivity) (by positivity)
    _ = _ := by ring
private theorem measurable_bondScore_left (hSc : BondScoreProperties) {R : StepSetup}
    (hfit : R.params.Admissible) {n : ℕ} [NeZero n] (bd : TorusBond n) (V : TorusField n) :
    Measurable fun W => bondScore R.params R.coupling W V (centreBases R.params.side n) bd := by
  have hms := (hSc R.params hfit R.coupling n (centreBases R.params.side n) bd).2.2.2
  have hp : Measurable fun W : TorusField (n * R.params.side) => (W, V) := measurable_prodMk_right
  have hm := hms.comp hp
  exact hm
end GasJets
open PolymerCumulant (quotientConstant) in
open GasJets in
theorem gasTermsOfResponseSmooth_of (hP : GasShiftsAreColdExpectations) (hW : FullyMarkedExpectationAlongPerturbation)
    (hK : KernelProductAlongPerturbation) (hD : ContDiffOnIntegralStatement) (hC : ColdNearStatement)
    (hSc : BondScoreProperties) : GasTermsOfResponseSmooth := by
  obtain ⟨⟨r₁, p₁, g₁⟩, ⟨r₂, p₂, g₂⟩, ⟨Cp, hCp, hKer⟩⟩ := hP, hW, hK
  refine ⟨fun c => min (r₁ c) (r₂ c), fun c => lt_min (p₁ c) (p₂ c), fun T hT hrt K => ?_⟩
  obtain ⟨y₁, G₁⟩ := g₁ T hT (hrt.trans (min_le_left _ _)) K
  obtain ⟨C₂, y₂, hC₂, G₂⟩ := g₂ T hT (hrt.trans (min_le_right _ _))
  have hCp0 : 0 ≤ Cp := by linarith
  have ha1 : 1 ≤ T.coupling := hT.a_ge
  let jetCost (M : ℝ) := quotientConstant * M * (2 * (48 * Cp * T.coupling)) ^ 40
  refine ⟨C₂ + 42, max y₁ (max y₂ (max T.floorMin (max 2 (max K.C₀
    (max (jetCost (K.C₀ + 1)) (max (jetCost 2) (Cp ^ 40 * 2))))))), by linarith,
    fun y hy R A hKA hAt hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy1, hy2, hy0, hb, hxC₀, hxm₁, hxm₂, hxBs⟩ := hy
  have hOn := hAt.onFamily; have hxy := hOn.le_coupling
  have hx2 := hb.trans hxy; have hx1 : 1 ≤ R.coupling := by linarith
  have hfit := hOn.params_admissible hT hy0; have ha : 1 ≤ R.params.coupling := hfit.a_ge
  have hrow : R.HasExpansions := hOn.isStep.1; have hAr := hAt.admissible
  have hC₀ : 0 ≤ K.C₀ := hKA ▸ zero_le_one.trans (hAr.params_admissible.one_le_C₀ ha)
  intro n _ hn V k c X τ hcold
  have hbs : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hd := hullBaseDensity_nonneg (n := n) hrow hbs
  let S : ℝ := max 1 (∑ l, ‖X l‖); have hS1 : 1 ≤ S := le_max_left _ _
  have ker := fun (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) =>
    hKer R.params R.coupling hfit ha hx1 n W V b k c X S hS1 (le_max_right _ _)
  set Pk : ℝ := Cp * (R.params.coupling * R.coupling) * ((k : ℝ) + 1) ^ 2 * S with hPk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hPS : Cp * S ≤ Pk := by
    rw [hPk]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (le_mul_of_one_le_right hCp0 (one_le_mul_of_one_le_of_one_le ha hx1)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk1))
  have hP1 := (one_le_mul_of_one_le_of_one_le hCp hS1).trans hPS
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hC n V k c X τ _ hcold)
  have hU : IsOpen (Metric.ball τ ε) := Metric.isOpen_ball
  have hτU : τ ∈ Metric.ball τ ε := Metric.mem_ball_self hε
  have hparts := fun (τ' : Fin k → ℝ) (h' : τ' ∈ Metric.ball τ ε) =>
    G₁ y hy1 R A hKA hAt hArr n hn (perturb c X τ' V) (hball τ' h')
  have hone := fun (τ' : Fin k → ℝ) (h' : τ' ∈ Metric.ball τ ε) => (hparts τ' h').1
  have hpos := fun (τ' : Fin k → ℝ) (h' : τ' ∈ Metric.ball τ ε) => (hparts τ' h').2.1
  have hnh : Metric.ball τ ε ∈ 𝓝 τ := Metric.ball_mem_nhds τ hε
  have hPle : k ≤ 3 → AreUnitVectors X → Pk ≤ 48 * Cp * T.coupling * R.coupling := fun hk hu => by
    rw [hPk, hOn.coupling_eq]; exact jet_parameter_le hCp0 ha1 hx1 hk hu
  have shift {g f m : (Fin k → ℝ) → ℝ} (he : g =ᶠ[𝓝 τ] f - m)
      {w M B : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M) (hm : jetCost M ≤ y) (hB : B ≤ y)
      (hf : ContDiffAt ℝ 40 f τ ∧ ‖iteratedFDeriv ℝ 40 f τ‖ ≤ quotientConstant * (M * w) * (2 * Pk) ^ 40)
      (hg : ContDiffAt ℝ 40 m τ ∧ (k ≤ 3 → AreUnitVectors X → ‖iteratedFDeriv ℝ 40 m τ‖ ≤ R.coupling ^ C₂ * (B * w))) :
      ContDiffAt ℝ 40 g τ ∧ (k ≤ 3 → AreUnitVectors X → ‖iteratedFDeriv ℝ 40 g τ‖ ≤ R.coupling ^ (C₂ + 42) * w) := by
    refine ⟨(hf.1.sub hg.1).congr_of_eventuallyEq he, fun hk hu => ?_⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) he 40).eq_of_nhds, iteratedFDeriv_sub_apply hf.1 hg.1]
    refine (norm_sub_le _ _).trans ((add_le_add hf.2 (hg.2 hk hu)).trans ?_)
    exact shift_cost_le hx2 hxy hC₂ hw hM hP1 (hPle hk hu) hm hB
  refine ⟨fun y' h => ?_, fun bd => ?_⟩
  · set sz : ℝ := weightNorm R.params.side R.depth h with hsz; have hsz0 : 0 ≤ sz := weightNorm_nonneg _ _ _
    have hcm := coldExpectation_jets (Eb := (K.C₀ + 1) * sz) hD hU hτU hP1 ker hd
      (f := fun _ Yt _ p => liveCenteredResponse A y' h Yt p) (Bf := fun Yt _ p => |liveCenteredResponse A y' h Yt p|)
      (fun _ _ _ => contDiff_const) (fun Yt b p τ' i _ => norm_iteratedFDeriv_const_le hP1 _ τ' i)
      (fun τ' h' Yt b => ((hparts τ' h').2.2.1 y' h).1 Yt b)
      (fun Yt b => by
        refine (((hparts τ hτU).2.2.1 y' h).1 Yt b).abs.congr (Filter.Eventually.of_forall fun p => ?_)
        show |coldIntegrand _ _ _ _ _ _| = coldIntegrand _ _ _ _ _ _; unfold coldIntegrand
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hd Yt b p) ((ker p.1 b).pos τ).le)])
      hone hpos
      (by
        have := ((hparts τ hτU).2.2.1 y' h).2.1
        rwa [hKA] at this)
    have hlive := measurableSet_isLiveState ∅ (hrow.2.borel _ hbs ∅).1
    have hresp := centeredHullResponse_borel (P := A.cold) y' ∅ h hlive (hAr.bounds.hull_borel _ hbs y' ∅ h)
    have hbound (W : TorusField (n * R.params.side)) :
        |liveCenteredResponse A y' h ∅ (W, emptyLabeling R)| ≤ K.C₀ * sz := by
      unfold liveCenteredResponse; split_ifs with hl
      · simpa [hKA, siteScore, hsz] using hAr.bounds.size_hull _ hbs y' W ∅ (emptyLabeling R) hl h
      · exact (abs_zero.trans_le (mul_nonneg hC₀ hsz0))
    have hmk := G₂ y hy2 R hOn hArr n hn (fun _ W => liveCenteredResponse A y' h ∅ (W, emptyLabeling R)) (K.C₀ * sz)
      (by positivity) (fun _ => hresp.comp (measurable_id.prodMk measurable_const))
      (fun k' c' X' _ V' W => ⟨contDiff_const, fun τ' i _ => by
        exact (norm_iteratedFDeriv_const_le (le_add_of_nonneg_left (Nat.cast_nonneg k'))
          (liveCenteredResponse A y' h ∅ (W, emptyLabeling R)) τ' i).trans
          (mul_le_mul_of_nonneg_left (hbound W) (by positivity))⟩) V k c X τ hcold
    refine shift ?_ hsz0 (M := K.C₀ + 1) (by positivity) hxm₁ hxC₀ hcm hmk
    exact Filter.eventually_of_mem hnh fun τ' h' => ((hparts τ' h').2.2.1 y' h).2.2
  · have hev : (fun τ' => gasBondScoreShift (coldCaseGround R (perturb c X τ' V)) bd) =ᶠ[𝓝 τ]
      (fun τ' => coldExpectation R (perturb c X τ' V)
      (fun _ b p => bondScore R.params R.coupling p.1 (perturb c X τ' V) b bd)) - fun τ' =>
      fullyMarkedExpectation R (perturb c X τ' V) (fun W => bondScore R.params R.coupling W (perturb c X τ' V)
      (centreBases R.params.side n) bd) := Filter.eventually_of_mem hnh fun τ' h' => ((hparts τ' h').2.2.2 bd).2
    have hcm := coldExpectation_jets (Eb := 2) hD hU hτU hP1 ker hd
      (f := fun τ' _ b p => bondScore R.params R.coupling p.1 (perturb c X τ' V) b bd) (Bf := fun _ _ _ => 2)
      (fun _ b p => ((ker p.1 b).score bd).1)
      (fun _ b p τ' i hi => (((ker p.1 b).score bd).2 τ' i hi).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hPS i) zero_le_two))
      (fun τ' h' Yt b => ((hparts τ' h').2.2.2 bd).1 Yt b)
      (fun Yt b => by
        simpa only [coldIntegrand, one_mul] using! (hone τ hτU Yt b).const_mul 2)
      hone hpos
      (by simp only [coldWeightedIntegral, coldIntegrand, one_mul, integral_const_mul, ← Finset.mul_sum, le_refl])
    have hmk := G₂ y hy2 R hOn hArr n hn
      (fun V' W => bondScore R.params R.coupling W V' (centreBases R.params.side n) bd) (Cp ^ 40 * 2)
      (by positivity) (measurable_bondScore_left (R := R) hSc hfit bd)
      (fun k' c' X' hu V' W => by
        have hk'1 : (1 : ℝ) ≤ (k' : ℝ) + 1 := by linarith [(Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]
        have kk := hKer R.params R.coupling hfit ha hx1 n W V' (centreBases R.params.side n) k' c' X'
          ((k' : ℝ) + 1) hk'1 (by simp [hu _])
        refine ⟨(kk.score bd).1, fun τ' i hi => ((kk.score bd).2 τ' i hi).trans ?_⟩
        rw [mul_pow, mul_comm (Cp ^ i), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCp hi) zero_le_two)
          (by positivity)) V k c X τ hcold
    simpa only [mul_one] using shift hev zero_le_one (M := 2) (by norm_num) hxm₂ hxBs
      (by simpa only [mul_one] using hcm) (by simpa only [mul_one] using hmk)
end YangMills.Construction.ResponseInTheExpansion

set_option linter.unusedSectionVars false
set_option linter.deprecated false
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.StepSettings YangMills.Construction.StepGas YangMills.Construction.StepCosts YangMills.Construction.StepFrames YangMills.Construction.StateMeasurability YangMills.Construction.RenormalizationStepParameters YangMills.Construction.ColdChain YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
theorem StepResponse.measurable_caseResponse {R : StepSetup} {n : ℕ} [NeZero n]
    (hsc : BondScoreProperties) {A : ResponseSetup R} (hA : A.HasControl)
    (hrow : R.HasExpansions) (hfit : R.params.Admissible) (hblock : IsBlockTorusSide R.params (n * R.params.side))
    (y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) :
    Measurable fun p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      if IsLiveState R.params R.coupling R.labelWeight p.2.1 Yt p.2.2 then
        caseResponse A p.1 y h p.2.1 Yt p.2.2 bad b else 0 := by
  let S := {q : TorusField (n * R.params.side) × (Yt → R.labels.Ω) |
    IsLiveState R.params R.coupling R.labelWeight q.1 Yt q.2}
  let c := R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n y h
  have hscore := hsc.measurable_incidentBondScores hfit R.coupling b y
  have ht : Measurable fun p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      if p.2 ∈ S then c * blockBondScores (R := R) p.2.1 p.1 b y else 0 :=
    Measurable.ite (measurable_snd (measurableSet_isLiveState Yt (hrow.2.borel _ hblock Yt).1))
      ((hscore.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).const_mul c) measurable_const
  have hz : Measurable fun p : TorusField n × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
      ∑ z ∈ sitesInBlocks R.params.side {y}, if p.2 ∈ S then A.hull _ z p.2.1 Yt p.2.2 h else 0 :=
    Finset.measurable_sum _ fun z _ => (hA.bounds.hull_borel _ hblock z Yt h).comp measurable_snd
  convert hz.add ht using 1
  funext p
  change (if p.2 ∈ S then caseResponse A p.1 y h p.2.1 Yt p.2.2 bad b else 0) = _
  by_cases hp : p.2 ∈ S <;> simp [hp, caseResponse, c]
open StepResponse in
theorem stepResponseMeasurable_of_bondKernelBorel (hK : BondKernelBorel) (hch : ChartCoordMeasurable)
    (hfr : continuousOn_frameCoord_of_cold) (hlb : CoarseLabelMeasureByShapes)
    (hsc : BondScoreProperties) : StepResponseMeasurable := by
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ K => ⟨0, fun y _ R A _ hAt hS hL => ?_⟩⟩
  have hOn := hAt.onFamily; have hfit := hS.admissible
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := hL.standardBorel
  intro n _ hn y' Y h
  have hWeight := CoarseMeasurability.measurable_coarseWeight_on_hull hK hch hfr hlb hT hOn hS hn Y
  have hcont := CoarseMeasurability.continuousOn_frameCoord_of_hotCoreSites hfr hT hOn hS hn
  have hCase : Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      A.hullStep n y' p.1 Y p.2 h := by
    refine CoarseMeasurability.measurable_by_hotCore measurable_fst hfit hn.1 hcont
      (fun C p => caseMean R C p.1 ⟨Y, p.2⟩ (caseResponse A p.1 y' h)) fun C hv hfq => ?_
    exact CaseMeanMeasurability.measurable_caseMean hK hch hS hn.mul_side (fun V => caseResponse A V y' h) C
      (measurable_caseResponse hsc hAt.admissible hS.hasExpansions hfit hn.mul_side y' h)
      hv (measurable_snd.comp measurable_subtype_coe) hfq
  show Measurable fun p : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
    if IsLiveState R.params R.nextCoupling (coarseWeightExpansion R) p.1 Y p.2 then A.hullStep n y' p.1 Y p.2 h else 0
  convert hCase.indicator (measurableSet_lt (measurable_const (a := (0 : ℝ))) hWeight) using 1
  funext p
  by_cases hh : IsHullState R.params (clusterRange R.nextCoupling) p.1 Y <;>
    by_cases hp : 0 < coarseWeightExpansion R n p.1 Y p.2 <;>
    simp [IsLiveState, StepSetup.nextRange, hh, hp, ResponseSetup.hullStep, Set.indicator]
end YangMills.Construction.WeightedResponses
