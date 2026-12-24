import YangMills.Expansion.Observables.SeparatedGasProductsProof
namespace YangMills.Construction.ResponseInTheExpansion
section
section
set_option linter.unusedSectionVars false
open MeasureTheory Dobrushin
open ClusterExpansionOfAStep StepGas StepSettings RenormalizationStepParameters TorusLumps TorusFields CoreColumns
open GasComparison (coreWeightFrom_pos spinActivity_nonneg)
open scoped Classical
namespace GasObservables
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem allVacant_admissible (G : GasGround R n) : G.pairConstraint.IsAdmissible G.allVacant :=
  fun i j _ => G.pairConstraint.vacant_compatible i j _
section SingleGround
variable {G : GasGround R n} {Y : TorusSite n} {c C u s₀ : ℝ} {p s : G.Config → ℝ}
theorem expectation_truncate_sub [IsProbabilityMeasure (G.gibbsLaw ∅)]
    (ob : IsGasObservable G Y c C u s₀ p s) {L : ℝ} (hL : 0 ≤ L) (b : ℝ) :
    G.expectation ∅ (fun σ => truncate G p s L σ - b) = ∫ σ, truncate G p s L σ ∂G.gibbsLaw ∅ - b := by
  have hi : Integrable (truncate G p s L) (G.gibbsLaw ∅) := (integrable_const ((C + L) * u)).mono'
    (measurable_truncate ob L).aestronglyMeasurable (ae_of_all _ fun σ => abs_truncate_le ob hL σ)
  unfold GasGround.expectation
  rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
theorem truncate_allVacant (ob : IsGasObservable G Y c C u s₀ p s) {L : ℝ} (hL : s₀ ≤ L) :
    s G.allVacant ≤ s₀ ∧ truncate G p s L G.allVacant = p G.allVacant := by
  have ha := allVacant_admissible G
  obtain ⟨H, e, he⟩ := ob.controlled
  have hs : s G.allVacant ≤ s₀ := by
    rcases he.score_le _ ha with h | ⟨i, -, h, -⟩
    · exact h
    · exact absurd rfl h
  refine ⟨hs, ?_⟩; simp only [truncate, restrictAdmissible, if_pos ha, if_pos (hs.trans hL)]
theorem truncate_oscillationControlled (ob : IsGasObservable G Y c C u s₀ p s) {L c₀ : ℝ} (hL : 0 ≤ L)
    (hrt : 0 < R.params.rt) : G.pairConstraint.OscillationControlled (G.coreWeightFrom Y)
      (2 * (C + 1 + L) * u * nearBlockCost R) (fun σ => truncate G p s L σ - c₀) := by
  have hC := ob.one_le; have hu := ob.amplitude_nonneg
  have hb := abs_truncate_le ob hL
  have ho := truncate_oscillationBound ob hL hrt le_rfl
  refine ⟨mul_nonneg (by positivity) (Real.exp_pos _).le, (measurable_truncate ob L).sub measurable_const,
    ⟨(C + L) * u + |c₀|, fun σ => (abs_sub _ _).trans (add_le_add (hb σ) le_rfl)⟩,
    ho.1, fun i σ σ' hσ hσ' hd => ?_⟩
  simpa only [sub_sub_sub_cancel_right] using! ho.2 i σ σ' hσ hσ' hd
variable (w : G.pairConstraint.IsActivityBounded (G.referenceMeasureOff fun i => i.1.Touches ∅) G.weight
    (G.spinActivity c))
theorem expectation_eq (B : G.HasSmallColumns (fun i => i.1.Touches ∅) c w) (F : G.Config → ℝ) :
    G.expectation ∅ F = ∫ σ, restrictAdmissible G F σ ∂G.gibbsLaw ∅ := integral_congr_ae (by
  filter_upwards [B.isSpecification.ae_admissible] with σ hσ
  rw [restrictAdmissible, if_pos hσ])
theorem label_tail_le {C s d : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ d) (hs : 2 * d ≤ s) :
    C + s ≤ (C + 2) * Real.exp (-d) * Real.exp s := by
  rw [mul_assoc, ← Real.exp_add]
  have h1 : 1 ≤ Real.exp (-d + s) := Real.one_le_exp (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h1 hc, Real.add_one_le_exp (-d + s), hs]

include w in
theorem abs_integral_sub_truncate_le (ob : IsGasObservable G Y c C u s₀ p s) {S Z : ℝ} (hS : 0 ≤ S)
    (hZ : ∀ H : Finset G.GasSpin, (∀ i ∈ H, Y ∈ i.1.core) → ∑ i ∈ H, G.spinActivity c i ≤ Z) :
    Integrable (restrictAdmissible G p) (G.gibbsLaw ∅) ∧
      |∫ σ, restrictAdmissible G p σ ∂G.gibbsLaw ∅ - ∫ σ, truncate G p s (s₀ + S) σ ∂G.gibbsLaw ∅| ≤
        (C + 2) * u * Real.exp (-(S / 2)) * Z := by
  obtain ⟨J, e, he⟩ := ob.controlled
  let μ := G.gibbsLaw ∅
  have : IsProbabilityMeasure μ := Dobrushin.isProbabilityMeasure_gibbsLaw w
  let f (i : G.GasSpin) (v : G.SpinValue i) := if v = G.pairConstraint.vacant i then 0 else Real.exp (e i v)
  let U (i : G.GasSpin) (σ : G.Config) := f i (σ i)
  have h0 (i v) : 0 ≤ f i v := by unfold f; split <;> positivity
  have hU (i) (hi : i ∈ J) : Integrable (U i) μ ∧ (∫ σ, U i σ ∂μ) ≤ G.spinActivity c i := by
    have hm : Measurable (f i) := Measurable.ite (w.measurableSet_vacant i) measurable_const
      (Real.measurable_exp.comp (he.measurable i))
    have hnn : ∀ᵐ σ ∂μ, 0 ≤ U i σ := ae_of_all _ fun _ => h0 i _
    have hb := gibbs_single_spin_bound w i _ hm.ennreal_ofReal (by simp [f])
      (ENNReal.ofReal (G.spinActivity c i)) (fun σ hσ => by
        refine le_trans (lintegral_mono fun v => ?_) (he.activity_bound i hi σ hσ)
        have hle : f i v ≤ Real.exp (e i v) := by unfold f; split <;> first | exact le_rfl | positivity
        gcongr)
    have hm' : AEStronglyMeasurable (U i) μ := (hm.comp (measurable_pi_apply i)).aestronglyMeasurable
    refine ⟨⟨hm', (hasFiniteIntegral_iff_ofReal hnn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm']
    exact ENNReal.toReal_le_of_le_ofReal (w.activity_nonneg i) hb
  let F := restrictAdmissible G p; let H := truncate G p s (s₀ + S)
  let L := (C + 2) * u * Real.exp (-(S / 2))
  have hC := ob.one_le; have hu := ob.amplitude_nonneg
  have hbase := ob.baseScore_nonneg
  have hL : 0 ≤ L := by unfold L; positivity
  have hb (σ) : ‖F σ - H σ‖ ≤ L * ∑ i ∈ J, U i σ := by
    have hsum := mul_nonneg hL (Finset.sum_nonneg (s := J) fun i _ => h0 i (σ i))
    rw [Real.norm_eq_abs]; unfold H F truncate
    by_cases hσ : G.pairConstraint.IsAdmissible σ
    · simp only [restrictAdmissible, if_pos hσ]; split
      · rw [sub_self, abs_zero]; exact hsum
      rw [sub_zero]; rcases he.score_le σ hσ with h | ⟨i, hi, hv, h⟩
      · exfalso; linarith
      have ht := label_tail_le (C := C) (d := S / 2) (s := e i (σ i)) (by linarith) (by positivity) (by linarith)
      refine (ob.abs_le σ hσ).trans ((mul_le_mul_of_nonneg_right ((add_le_add le_rfl h).trans ht) hu).trans ?_)
      have hi' := Finset.single_le_sum (f := fun j => U j σ) (fun j _ => h0 j _) hi
      have hv' : σ i ≠ G.pairConstraint.vacant i := hv
      rw [show U i σ = Real.exp (e i (σ i)) from if_neg hv'] at hi'
      exact le_trans (le_of_eq (by unfold L; ring)) (mul_le_mul_of_nonneg_left hi' hL)
    · simpa only [restrictAdmissible, if_neg hσ, ite_self, sub_self, abs_zero] using hsum
  have hH := measurable_truncate ob (s₀ + S)
  have hiH : Integrable H μ := integrable_of_abs_le μ hH (abs_truncate_le ob (by positivity))
  have hi := (integrable_finsetSum J fun i hi => (hU i hi).1).const_mul L
  have hd : Integrable (fun σ => F σ - H σ) μ :=
    hi.mono' (ob.measurable_value.sub hH).aestronglyMeasurable (ae_of_all _ hb)
  have hiF : Integrable F μ := by
    simpa only [show (fun σ => F σ - H σ) + H = F from funext fun σ => sub_add_cancel _ _] using hd.add hiH
  refine ⟨hiF, ?_⟩; rw [← integral_sub hiF hiH, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul, integral_finsetSum J fun i hi => (hU i hi).1]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i hi => (hU i hi).2).trans (hZ J he.core_mem)) hL
end SingleGround
-- Estimates
theorem two_grounds_arith {C u s₀ W ch x rt br v N N₂ : ℝ} (hC : 1 ≤ C) (hu : 0 ≤ u) (hs : 0 ≤ s₀) (hW : 0 ≤ W)
    (hv : v = rt / 2 ^ 8 * N) (hv0 : 0 ≤ v) (hrt : 0 < rt) (hN₂ : 15 / 16 * N ≤ N₂)
    (hQ : 2 ^ 8 * (C + 2) * W + 1 ≤ ch * x) (hbr : br ≤ Real.exp (ch * x)) (hbr0 : 0 ≤ br) :
    (16 * (2 * (C + 1 + (s₀ + 2 * v)) * u * br) * Real.exp (-(2 * (rt / 2 ^ 8) * N₂)) +
          (2 * (1 + (s₀ + 2 * v)) * Real.exp (-(15 / 16 * rt * N / 2 ^ 5)) * u) * Real.exp (rt / 2 ^ 8 * N)) *
        (Real.exp (-(8 * ch * x)) * W) +
      2 * ((C + 2) * u * Real.exp (-(2 * v / 2)) * (Real.exp (-(8 * ch * x)) * W)) ≤
      (1 + s₀) * Real.exp (-(6 * ch * x) - rt * N / 2 ^ 8) * u := by
  have hC0 : 0 ≤ C := by linarith
  have hx : 0 ≤ ch * x := le_trans (by positivity) hQ
  let X := (1 + s₀) * (C + 2) * u * Real.exp (ch * x - v)
  have hx0 : 0 ≤ X := by unfold X; positivity
  have hP : C + 1 + (s₀ + 2 * v) ≤ (1 + s₀) * (C + 2) * (4 * Real.exp (v / 2)) := by
    calc _ ≤ (1 + s₀) * (C + 2) * (1 + 2 * v) := by
              nlinarith [mul_nonneg hs hC0, mul_nonneg hC0 hv0, mul_nonneg hs hv0, mul_nonneg (mul_nonneg hs hC0) hv0]
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (v / 2)]) (by positivity)
  have part (P f : ℝ) (hp : P ≤ C + 1 + (s₀ + 2 * v)) (hf : 0 ≤ f)
      (he : f ≤ Real.exp (ch * x - 3 / 2 * v)) : P * u * f ≤ 4 * X := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hp.trans hP) hu) he hf (by positivity)).trans ?_; unfold X
    rw [show ch * x - v = v / 2 + (ch * x - 3 / 2 * v) by ring, Real.exp_add]; exact le_of_eq (by ring)
  have far := part (C + 1 + (s₀ + 2 * v)) (br * Real.exp (-(2 * (rt / 2 ^ 8) * N₂))) le_rfl
    (by positivity) (by
      refine (mul_le_mul_of_nonneg_right hbr (Real.exp_pos _).le).trans ?_; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN₂ hrt.le]))
  have near := part (1 + (s₀ + 2 * v)) (Real.exp (-(15 / 16 * rt * N / 2 ^ 5)) * Real.exp (rt / 2 ^ 8 * N))
    (by linarith) (by positivity) (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith))
  have tail : (C + 2) * u * Real.exp (-(2 * v / 2)) ≤ X := by
    unfold X
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by linarith)) hu) (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
  have hscale : 0 ≤ Real.exp (-(8 * ch * x)) * W := by positivity
  refine le_trans (b := 2 ^ 8 * X * (Real.exp (-(8 * ch * x)) * W)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right far hscale, mul_le_mul_of_nonneg_right near hscale,
      mul_le_mul_of_nonneg_right tail hscale, mul_nonneg hx0 hscale]
  have hw : 2 ^ 8 * (C + 2) * W ≤ Real.exp (ch * x) := by linarith [Real.add_one_le_exp (ch * x)]
  have key := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ (1 + s₀) * u * Real.exp (ch * x - v) * Real.exp (-(8 * ch * x)) by positivity)
  rw [show -(6 * ch * x) - rt * N / 2 ^ 8 = ch * x + ((ch * x - v) + -(8 * ch * x)) by linarith,
    Real.exp_add, Real.exp_add]
  unfold X; linarith only [key]
theorem single_ground_arith {C u s₀ W ch x br : ℝ} (hC : 1 ≤ C) (hu : 0 ≤ u) (hs : 0 ≤ s₀) (hW : 0 ≤ W)
    (hQ : 2 ^ 8 * (C + 2) * W + 1 ≤ ch * x) (hbr : br ≤ Real.exp (ch * x)) (hbr0 : 0 ≤ br) :
    (C + 2) * u * Real.exp (-(0 / 2)) * (Real.exp (-(8 * ch * x)) * W) + 2 * (C + 1 + (s₀ + 0)) *
    u * br * (4 * (Real.exp (-(8 * ch * x)) * W)) ≤ (1 + s₀) * Real.exp (-(6 * ch * x)) * u := by
  have pair := two_grounds_arith (rt := 1) (v := 0) (N := 0) (N₂ := 0) hC hu hs hW
    (by norm_num) le_rfl one_pos (by norm_num) hQ hbr hbr0
  simp only [mul_zero, zero_div, neg_zero, add_zero, Real.exp_zero, mul_one, sub_zero] at pair ⊢
  have hE := show 0 ≤ u * (Real.exp (-(8 * ch * x)) * W) by positivity
  linarith only [pair, mul_nonneg (show 0 ≤ C + 2 by positivity) hE,
    mul_nonneg (show 0 ≤ 1 + s₀ by positivity) hE,
    mul_nonneg (show 0 ≤ (C + 1 + s₀) * br by positivity) hE]
end GasObservables
open GasObservables in
theorem gasObservableBoundsStatement_holds (hTG : twoGroundsOscillationComparison) (hCol : GasColumnsSmall) (hGS : GasSumNearBlockBound)
    (hCF : CouplingFloorExists) : gasObservableBoundsStatement := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hCol hTG) ?_; rintro T hT ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ C
  have hrt := hT.rt_pos; have hch : 0 < T.gasRate := hT.gasRate_pos
  obtain ⟨y₈, hy₈⟩ := hCF T.gasRate T.side T.rt hch
  set W : ℝ := blockSumConstant (T.rt / 2 ^ 8) with hWdef; have hW0 : 0 ≤ W := Even.pow_nonneg (by decide) _
  set Q : ℝ := 2 ^ 8 * (|C| + 2) * W + 1 with hQ
  refine ⟨max y₁ (max y₂ (max y₈ (max T.floorMin (Q / T.gasRate)))), fun y hy R hR hx' => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨a₁, a₂, a₈, a₉, a₁₀⟩ := hy
  have hfit : R.params.Admissible := hR.params_admissible hT a₉
  have hcoup : R.params.y₁ ≤ R.coupling := by simpa only [hR.params_eq] using! hR.le_coupling
  have hcf : R.params.RangeFloor T.gasRate := by
    rw [hR.params_eq]; exact fun x hxx => hy₈ x (a₈.trans hxx)
  have hrtR0 := hfit.rt_pos; have hκ : 0 < R.params.rt / 2 ^ 8 := by positivity
  have hQC : 2 ^ 8 * (C + 2) * W + 1 ≤ T.gasRate * R.coupling := by
    refine le_trans ?_ ((div_le_iff₀' hch).mp (a₁₀.trans hR.le_coupling)); unfold Q; gcongr
    exact le_abs_self _
  have hSum : ∀ (p : ℕ) [NeZero p] (G : GasGround R p) (Y : TorusSite p),
      ∑ i, G.coreWeightFrom Y i * G.spinActivity T.gasRate i ≤ Real.exp (-(8 * T.gasRate * R.coupling)) * W := by
    intro p _ G Y
    have key := hGS R p G T.gasRate (R.params.rt / 2 ^ 8) 1 Y Finset.univ
      (fun i => G.coreWeightFrom Y i * G.spinActivity T.gasRate i) hfit hch hcf
      hcoup hκ zero_le_one (fun i _ => by
        obtain ⟨y, hy⟩ := core_nonempty_of_gasSpin G i
        simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] using
          GasComparison.coreWeightFrom_mul_activity_le_far (G := G) Y i (c := T.gasRate) (D := 0)
            hrtR0 ⟨y, hy, Nat.zero_le _⟩)
    rwa [hR.rt_eq, one_mul] at key
  have hZ : ∀ (p : ℕ) [NeZero p] (G : GasGround R p) (Y : TorusSite p) (H : Finset G.GasSpin), (∀ i ∈ H, Y ∈ i.1.core) →
      ∑ i ∈ H, G.spinActivity T.gasRate i ≤ Real.exp (-(8 * T.gasRate * R.coupling)) * W := by
    refine @fun p _ G Y H hH => le_trans (Finset.sum_le_sum fun i hi => ?_) (le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H) fun i _ _ =>
        mul_nonneg (coreWeightFrom_pos G Y i).le (spinActivity_nonneg i T.gasRate)) (hSum p G Y))
    refine le_mul_of_one_le_left (spinActivity_nonneg i T.gasRate) ?_
    exact GasComparison.one_le_coreWeightFrom_of_mem G i (hH i hi)
  obtain ⟨hrange, hfl⟩ := hcf R.coupling hcoup
  have hbr : nearBlockCost R ≤ Real.exp (T.gasRate * R.coupling) := by
    have hL : (1 : ℝ) ≤ R.params.side := by exact_mod_cast (NeZero.pos R.params.side)
    have hr : (1 : ℝ) ≤ R.range := hL.trans (Nat.cast_le.mpr hrange)
    have hq := div_le_self (show 0 ≤ 10 * (R.range : ℝ) by positivity) hL
    have hb : 10 * (R.range : ℝ) / R.params.side + 8 ≤ 18 * (R.range : ℝ) ^ 4 := by
      linarith [le_self_pow₀ hr (by norm_num : (4 : ℕ) ≠ 0)]
    refine Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ R.params.rt / 2 ^ 6)).trans ?_)
    change (2 ^ 16 + 2 ^ 7 * R.params.rt) * (R.range : ℝ) ^ 4 ≤ T.gasRate * R.coupling at hfl
    linarith only [hfl, show 0 ≤ R.params.rt * (R.range : ℝ) ^ 4 by positivity, show 0 ≤ (R.range : ℝ) ^ 4 by positivity]
  refine ⟨hrange, ?_, ?_⟩
  · intro n _ G Y u s₀ p s hG ob; obtain ⟨w₁, s₁⟩ := hy₁ y a₁ R hR hx' n G hG (fun i => i.1.Touches ∅)
    have hC := ob.one_le; have hu := ob.amplitude_nonneg
    have hs₀ := ob.baseScore_nonneg
    obtain ⟨-, hcut⟩ := abs_integral_sub_truncate_le w₁ ob (S := 0) le_rfl (hZ n G Y)
    have hosc := truncate_oscillationControlled (c₀ := 0) ob (L := s₀ + 0) (by linarith) hrtR0
    have key := abs_integral_sub_vacant_le w₁ (s₁.columns Y) hosc; simp only [sub_zero] at key
    have hcab : truncate G p s (s₀ + 0) G.pairConstraint.vacant = p G.allVacant :=
      (truncate_allVacant ob (by linarith)).2
    rw [hcab] at key
    rw [expectation_eq w₁ s₁ p]; constructor
    · refine le_trans ?_ (single_ground_arith hC hu hs₀ hW0 hQC hbr (Real.exp_pos _).le)
      refine (abs_sub_le _ _ _).trans (add_le_add hcut (key.trans ?_))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hSum n G Y) (by norm_num))
        (mul_nonneg (by positivity) (Real.exp_pos _).le)
    · have : IsProbabilityMeasure (G.gibbsLaw ∅) := s₁.isProbabilityMeasure
      have ht : |∫ σ, truncate G p s (s₀ + 0) σ ∂G.gibbsLaw ∅| ≤ (C + s₀) * u := by
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one, add_zero] using
          norm_integral_le_of_norm_le_const (μ := G.gibbsLaw ∅) (f := truncate G p s (s₀ + 0))
            (C := (C + (s₀ + 0)) * u) (ae_of_all _ fun σ => abs_truncate_le ob (by linarith) σ)
      have htail := single_ground_arith (s₀ := 0) (br := 0) hC hu le_rfl hW0 hQC (Real.exp_pos _).le le_rfl
      simp only [zero_mul, mul_zero, add_zero, one_mul] at htail; rw [add_mul, add_comm]
      exact (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans (add_le_add (hcut.trans htail) ht)
  · intro n n' _ _ G G' Y Y' N hG hG' hN hAg
    obtain ⟨g, hadm, hcmp⟩ := hy₂ y a₂ R hR hx' n n' G G' Y Y' N ∅ ∅ hG hG' hN hAg (fun h _ => by simp)
    refine ⟨g, fun u s₀ p s p' s' ob ob' hnear => ?_⟩
    obtain ⟨w₁, s₁⟩ := hy₁ y a₁ R hR hx' n G hG (fun i => i.1.Touches ∅)
    obtain ⟨w₂, s₂⟩ := hy₁ y a₁ R hR hx' n' G' hG' (fun i => i.1.Touches ∅)
    have : IsProbabilityMeasure (G.gibbsLaw ∅) := s₁.isProbabilityMeasure
    have : IsProbabilityMeasure (G'.gibbsLaw ∅) := s₂.isProbabilityMeasure
    have hC := ob.one_le; have hu := ob.amplitude_nonneg
    have hs₀ := ob.baseScore_nonneg
    set v : ℝ := T.rt / 2 ^ 8 * N with hv; have hv0 : 0 ≤ v := by positivity
    set L : ℝ := s₀ + 2 * v with hL; have hL0 : 0 ≤ L := by positivity
    set E : ℝ := Real.exp (-(15 / 16 * T.rt * N / 2 ^ 5)) with hE; have hE0 : 0 ≤ E := (Real.exp_pos _).le
    set p₀ := p G.allVacant with hp₀; set p₀' := p' G'.allVacant with hp₀'
    obtain ⟨hi, hcut⟩ := abs_integral_sub_truncate_le w₁ ob (S := 2 * v) (by positivity) (hZ n G Y)
    obtain ⟨hi', hcut'⟩ := abs_integral_sub_truncate_le w₂ ob' (S := 2 * v) (by positivity) (hZ n' G' Y')
    have hosc := truncate_oscillationControlled (c₀ := p₀) ob (L := L) hL0 hrtR0
    have hosc' := truncate_oscillationControlled (c₀ := p₀') ob' (L := L) hL0 hrtR0
    obtain ⟨hsVac, hab₁⟩ := truncate_allVacant ob (L := L) (by linarith)
    obtain ⟨-, hab₂⟩ := truncate_allVacant ob' (L := L) (by linarith)
    have hfirst := ClusterExpansionOfAStep.SharedGasSettings.extendFirst_eq_allVacant g (τ := fun _ => Sum.inl ()) (fun _ => rfl)
    have hsecond := ClusterExpansionOfAStep.SharedGasSettings.extendSecond_eq_allVacant g (τ := fun _ => Sum.inl ()) (fun _ => rfl)
    have hb := (hnear (fun _ => Sum.inl ()) (by rw [hfirst]; exact allVacant_admissible G)
      (by rw [hsecond]; exact allVacant_admissible G')).2
    rw [hfirst, hsecond] at hb
    have base : |p₀ - p₀'| ≤ (1 + s₀) * E * u :=
      hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsVac) hE0) hu)
    suffices shift : |(G.expectation ∅ p - p₀) - (G'.expectation ∅ p' - p₀')| ≤
        (1 + s₀) * Real.exp (-(2 * T.gasRate * R.coupling) - T.rt * N / 2 ^ 8) * u by
      refine ⟨shift, ?_⟩
      rw [show G.expectation ∅ p - G'.expectation ∅ p' =
        (G.expectation ∅ p - p₀) - (G'.expectation ∅ p' - p₀') + (p₀ - p₀') by ring]
      exact (abs_add_le _ _).trans ((add_le_add shift base).trans_eq (by rw [hE]; ring))
    have hnearF (τ : g.Config) (hτ : G.pairConstraint.IsAdmissible (g.extendFirst τ)) :
        |(truncate G p s L (g.extendFirst τ) - p₀) - (truncate G' p' s' L (g.extendSecond τ) - p₀')| ≤
          2 * (1 + L) * E * u := by
      have hτ' := hadm τ hτ
      obtain ⟨e1, e2⟩ := hnear τ hτ hτ'; rw [sub_sub_sub_comm, two_mul, add_mul, add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ (base.trans ?_))
      · simp only [truncate, restrictAdmissible, if_pos hτ, if_pos hτ', ← e1]; split_ifs with hs
        · exact e2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hs) hE0) hu)
        · rw [sub_zero, abs_zero]; positivity
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl (by linarith : s₀ ≤ L)) hE0) hu
    have hcomp := hcmp _ _ _ (2 * (1 + L) * E * u) (by positivity) hosc hosc' hnearF (by
      rw [hab₁, hab₂, sub_self, sub_self])
    rw [expectation_truncate_sub ob hL0, expectation_truncate_sub ob' hL0] at hcomp
    rw [expectation_eq w₁ s₁ p, expectation_eq w₂ s₂ p']
    have tri (a b u v : ℝ) : |(a - p₀) - (b - p₀')| ≤ |(u - p₀) - (v - p₀')| + |a - u| + |b - v| := by
      rw [show (a - p₀) - (b - p₀') = ((u - p₀) - (v - p₀')) + (a - u) - (b - v) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hm₀ : 15 / 16 * (N : ℝ) ≤ ((N - R.frameReach : ℕ) : ℝ) := by
      have h1 : R.frameReach ≤ N := by omega
      rw [Nat.cast_sub h1]; linarith [(show (16 : ℝ) * R.frameReach ≤ N by exact_mod_cast hN)]
    have hfin := two_grounds_arith hC hu hs₀ hW0 hv hv0 hrt hm₀ hQC hbr (Real.exp_pos _).le
    have hx0 : 0 ≤ T.gasRate * R.coupling := le_trans (by positivity) hQC
    refine le_trans ?_ (hfin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)) hu))
    refine ((tri _ _ _ _).trans (add_le_add (add_le_add hcomp hcut) hcut')).trans_eq ?_
    rw [hL, hE]; ring
end
open MeasureTheory
open Dobrushin StepGas StepSettings WeightedResponses TorusFields RenormalizationStepParameters FreeEnergies
theorem exp_neg_le_one_div {x d : ℝ} (hd : 0 < d) (h : d ≤ x + 1) : Real.exp (-x) ≤ 1 / d := by
  rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le hd (h.trans (Real.add_one_le_exp _))
theorem siteScoreBounds_holds (hP : meanSiteScoresStepBound) (hM : caseMeanEqGasMeanStatement) : siteScoreBounds := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hP hM) ?_
  rintro T hD ⟨g₁, y₂, G₂⟩ K; obtain ⟨y₁, G₁⟩ := g₁ K
  refine ⟨max y₁ (max y₂ (max (200 * T.B) (1 / T.gasRate))), fun y hy R A hK hAt n _ G hG => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy1, hy2, hyB, hyc⟩ := hy
  have hR := hAt.onFamily; have hm := G₂ y hy2 R hR (hAt.nextCoupling_le (hyB.trans hR.le_coupling)) n G hG
  have hs := G₁ y hy1 R A hK hAt n G hG Unit
  have hone : CaseIntegrable R G.cut G.coarse G.state (fun _ _ _ _ _ => 1) := by
    simpa using (hs ∅ (fun _ => ∅) (by simp) (by simp)).1
  refine ⟨hm, hone, hm.mean_one hone, fun x => ?_⟩
  obtain ⟨hi, he⟩ := hs {()} (fun _ => {x}) (fun _ _ => Finset.singleton_nonempty _)
    (fun i _ j _ h => (h (Subsingleton.elim i j)).elim)
  refine ⟨by simpa [meanSiteScore] using hi, fun h0 => ?_⟩
  have hz (Y) : siteScore (coarseLabelScore A.responseParams.s₁ A.score) G.state.1 G.state.2 Y = 0 := by
    exact dif_neg (show Y ∉ G.state.1 by rw [h0]; simp)
  have he' : caseMean R G.cut G.coarse G.state (fun _ Y ω _ _ => 1 + siteScore A.score Y ω x) ≤
      Real.exp (Real.exp (-(7 * T.gasRate * R.coupling))) := by
    simpa [meanSiteScore, hz] using he
  have hx1 := (div_le_iff₀ hD.gasRate_pos).mp (hyc.trans hR.le_coupling)
  have small : Real.exp (-(7 * T.gasRate * R.coupling)) ≤ 1 / 2 := exp_neg_le_one_div (by norm_num) (by linarith)
  have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  exact he'.trans ((Real.exp_le_exp.mpr small).trans (by linarith))

open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n] {A : ResponseSetup R} {G : GasGround R n}
theorem caseMean_prod_meanSiteScore_eq_gas {ι : Type} {T : ParameterAssignment} {y : ℝ} (hA : ControlledStep T y A)
    (hG : GroundCaseMeanIdentities G) (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side)))
    (hI : CaseIntegrable R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt)) :
    caseMean R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt) =
    G.expectation ∅ (fun σ => ∏ i ∈ I, gasMeanSiteScore A G (B i) σ) := by
  have hF : IsMeasurableCaseFunction (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt) :=
    fun Yt _ _ => (measurable_prod_meanSiteScore hA.admissible.price.borel I B Yt).comp measurable_snd
  have hkeep : IsGaugeInvariantCase (fun _ Yt ωt _ _ => ∏ i ∈ I, meanSiteScore A.score (B i) Yt ωt) := by
    intro W Yt ωt bad b u _ _ _; exact prod_meanSiteScore_gauge hA I B Yt ωt u
  rw [(hG.expectation _ hF hkeep hI).2]; apply integral_congr_ae
  filter_upwards [hG.ae] with σ hσ
  change weightedMean (chartDensity (configSetting G σ)) (fun _ => ∏ i ∈ I, gasMeanSiteScore A G (B i) σ) = _
  rw [weightedMean, integral_const_mul, mul_div_assoc, div_self (ne_of_gt hσ.2), mul_one]
end
open TorusFields StepSettings StepGas TorusMirror TorusLumps BlockAverages BlockOffsets WeightedResponses
open RenormalizationStepParameters StepFloors
open scoped Classical
private theorem mirrorGroundAgrees : ∀ (R : StepSetup) (n : ℕ) [NeZero n] [NeZero (4 * (R.nextRange / 4 - 2))]
    (V : TorusField n) (q : CoarseState R n) (y : TorusSite n), R.IsWellPosed → (hotCaseGround R V q).IsCanonicalHot →
    y ∉ q.1 → q.1.Nonempty → IsCold R.params.threshold (mirrorField (R.nextRange / 4 - 2) y V) ∧ GroundsAgreeNear
    (hotCaseGround R V q) (coldCaseGround R (mirrorField (R.nextRange / 4 - 2) y V)) y 0 (R.nextRange / 4 - 2) := by
  intro R n _ _ V q y hF hot hy hne; have hfit := hF.admissible; have hr1 := hF.range_le
  have hr2 := hF.nextRange_ge; let G := hotCaseGround R V q
  let Z := storedBlocks R.params.side R.range G.recordedBad G.groundSetting.support (hotCoreSites R V)
  have hq1' : q.1 = thickening (R.nextRange / 2) Z := congrArg Sigma.fst hot.realized.1.symm
  have hfar (z) (hz : z ∈ Z) : R.nextRange / 2 < supDist y z := by
    rw [hq1'] at hy; exact lt_of_not_ge fun h => hy ((mem_thickening _ _ _).mpr ⟨z, hz, h⟩)
  have hCZ : hotCoreSites R V ⊆ Z := Finset.subset_union_left
  set m := R.nextRange / 4 - 2 with hm; have hm3 : 2 ≤ m := by omega
  have hoff (v) (hv : OffsetInBox m v) : y + siteOfInt v ∉ Z := fun hz => by
    have := hfar _ hz
    have := TorusFields.supDist_add_le_of_offsetInBox y hv; omega
  have hcold : IsCold R.params.threshold (mirrorField m y V) := by
    refine isCold_mirrorField (by omega) y V hfit.σ_pos fun a μ ν hlt hcorn => ?_; by_contra hcon
    have h1 := mem_torusHotSites_of_mem_plaquetteVertices hfit hot.isBlockSide.1 hlt (not_lt.mp hcon)
      (base_mem_plaquetteVertices (y + siteOfInt a) μ ν)
    have hbase : OffsetInBox m a := by simpa using hcorn 0 (by simp [plaquetteOffsets])
    exact hoff a hbase (hCZ (subset_thickening_self _ _ h1))
  obtain ⟨u, hu⟩ := hne; rw [hq1'] at hu; obtain ⟨z₀, hz₀, -⟩ := (mem_thickening _ _ _).mp hu
  have hside : 2 * m + 2 < n := by
    have := hfar z₀ hz₀
    have := ClusterExpansionOfAStep.supDist_le_half_card y z₀; omega
  refine ⟨hcold, hside, by omega, fun b' hb' => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · simpa only [bondFrom, zero_add] using! (mirrorField_siteOfInt hm3 y V b' hb').symm
  · constructor <;> intro h
    · exact absurd (hCZ h) (hoff v hv)
    · exact absurd h (Finset.notMem_empty _)
  · show q.markAt _ = (emptyCoarseState R).markAt _
    have hmark : q.markAt (y + siteOfInt v) = none := by
      have eq := congrArg (fun p : CoarseState R n => p.markAt (y + siteOfInt v)) hot.realized.1
      refine eq.symm.trans ?_
      rw [ClusterExpansionOfAStep.markAt_coarseStateOf]; exact if_neg (hoff v hv)
    rw [hmark]; unfold CoarseState.markAt
    rw [dif_neg]; exact Finset.notMem_empty _
section
theorem coldCaseGround_trivialField_isAdmissible (R : StepSetup) (n : ℕ) [NeZero n] (hn : R.params.n₀ ≤ n)
    (hadm : R.params.Admissible) : (coldCaseGround R (trivialField n)).IsCanonicalGround :=
  ColdStepLinear.coldCaseGround_admissible hadm hn (isCold_trivialField_of_pos hadm.σ_pos n)
theorem recordedSiteScore_nonneg {R : StepSetup} {n : ℕ} [NeZero n] (A : ResponseSetup R) (hs : ∀ w, 0 ≤ A.score w)
    (G : GasGround R n) (z : TorusSite (n * R.params.side)) : 0 ≤ recordedSiteScore A G z :=
  siteScore_nonneg_of_nonneg hs G.recordedSites G.recordedLabel z
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem sum_recordedSiteScore_coldCaseGround (A : ResponseSetup R) (V : TorusField n) (Y : TorusSite n) :
    ∑ o ∈ centredCube R.params.side, recordedSiteScore A (coldCaseGround R V) (fineSite R.params.side Y 0 o) = 0 :=
  Finset.sum_eq_zero fun o _ => recordedSiteScore_cold A V _
theorem sum_recordedSiteScore_le (A : ResponseSetup R) (hs₁ : 0 ≤ A.responseParams.s₁)
    (hodd : Odd R.params.side) (V : TorusField n) (q : CoarseState R n) (Y : TorusSite n) :
    ∑ o ∈ centredCube R.params.side, recordedSiteScore A (hotCaseGround R V q) (fineSite R.params.side Y 0 o) ≤
      siteScore (coarseLabelScore A.responseParams.s₁ A.score) q.1 q.2 Y ∧
    (Y ∈ q.1 → A.responseParams.s₁ + ∑ o ∈ centredCube R.params.side,
        recordedSiteScore A (hotCaseGround R V q) (fineSite R.params.side Y 0 o) ≤
      siteScore (coarseLabelScore A.responseParams.s₁ A.score) q.1 q.2 Y) := by
  rw [← sum_sitesInBlocks hodd Y (fun z => recordedSiteScore A (hotCaseGround R V q) z)]
  have h := coarseScore_eq_block A (hotCaseGround R V q) Y
  change siteScore _ q.1 q.2 Y = (if Y ∈ q.1 then A.responseParams.s₁ else 0) + _ at h
  rw [h]; by_cases hy : Y ∈ q.1
  · rw [if_pos hy]; exact ⟨le_add_of_nonneg_left hs₁, fun _ => le_rfl⟩
  · rw [if_neg hy, zero_add]; exact ⟨le_rfl, fun h => (hy h).elim⟩
end

private theorem mul_sum_exp_le_exp_decay {rt f m Cn E₁ E₂ : ℝ} (hf : f = rt / 2 ^ 12)
    (hE₁ : E₁ ≤ Real.exp (-(rt * m / 2 ^ 8))) (hE₂ : E₂ ≤ Real.exp (-(rt * m / 2 ^ 8)))
    (hbig : 2 * Cn ≤ 15 * rt * m / 2 ^ 12) (hC : 0 ≤ Cn) : Cn * (E₁ + E₂) ≤ Real.exp (-f * m) := by
  refine (mul_le_mul_of_nonneg_left (add_le_add hE₁ hE₂) hC).trans ?_
  rw [← two_mul, ← mul_assoc, mul_comm Cn, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub, hf]
  exact le_trans (by linarith only [hbig]) (Real.add_one_le_exp _)
section
variable {R : StepSetup} {A : ResponseSetup R} {ch : ℝ}
private theorem gasBlockMeanBound (gas : GasResponseAt A ch) (hadm : R.params.Admissible) (hA : A.HasControl)
    (hNear : WeightsCloseToBlockMeans) : ∀ (n : ℕ) [NeZero n] (G : GasGround R n) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)), G.IsCanonicalGround → |gasBlockMean A G Y h| ≤
      ((R.params.side : ℝ) ^ 4 * (A.responseParams.C₀ + Real.exp (-(6 * ch * R.coupling))) +
          ∑ o ∈ centredCube R.params.side, recordedSiteScore A G (fineSite R.params.side Y 0 o) +
        8 * R.params.coupling * (2 + Real.exp (-(6 * ch * R.coupling)))) * weightNorm R.params.side R.depth h := by
  have hodd := hadm.L_odd
  intro n _ G Y h hG; obtain ⟨c₁, c₂⟩ := gas.1 n G hG
  set e := Real.exp (-(6 * ch * R.coupling)) with he
  unfold gasBlockMean; rw [sum_sitesInBlocks hodd Y, ← Real.norm_eq_abs]
  refine (gasBlock_sum_le (A := A) (E := ℝ) hNear hodd (by linarith [hadm.a_ge])
    hA.abs_coeff_le Y h (fun o => recordedSiteScore A G (fineSite R.params.side Y 0 o))
    (A.responseParams.C₀ + e) (2 + e) 1 ?_ ?_).trans_eq (by rw [mul_one])
  · intro o _
    rw [Real.norm_eq_abs, mul_one, add_right_comm A.responseParams.C₀]; exact (c₁ _ h).2
  · intro i; rw [Real.norm_eq_abs, mul_one, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (c₂ _).2 (c₂ _).2)
private theorem centredGasBlockAgreement
    (gas : GasResponseAt A ch) (hFo : R.IsWellPosed) (hA : A.HasControl) (hNear : WeightsCloseToBlockMeans)
    (hchx : 0 ≤ ch * R.coupling)
    (hrbig : 2 ^ 22 * (2 * (R.params.side : ℝ) ^ 4 + 16 * R.params.coupling + 1) / R.params.rt ≤ R.range) :
    ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n)
      (Y' : TorusSite n') (m : ℕ) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
      (h' : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n')) (s₂ : ℝ),
      G.IsCanonicalGround → G'.IsCanonicalGround → GroundsAgreeNear G G' Y Y' m →
      (clusterRange R.nextCoupling : ℝ) / 64 ≤ m → WeightsAgreeAt R.params.side (R.depth + 1) Y Y' h h' →
      ∑ o ∈ centredCube R.params.side, recordedSiteScore A G (fineSite R.params.side Y 0 o) ≤ s₂ →
      |(gasBlockMean A G Y h - gasBlockMean A (coldCaseGround R (trivialField n)) Y h) -
          (gasBlockMean A G' Y' h' - gasBlockMean A (coldCaseGround R (trivialField n')) Y' h')| ≤
        (1 + s₂) * Real.exp (-R.params.decayRate * m) * weightNorm R.params.side (R.depth + 1) h := by
  have hfit := hFo.admissible; have hodd := hfit.L_odd
  have hrtpos := hfit.rt_pos; have ha := hfit.a_ge
  set Cn : ℝ := 2 * (R.params.side : ℝ) ^ 4 + 16 * R.params.coupling + 1 with hCn
  have hCn0 : 0 < Cn := by positivity [ha]
  intro n n' _ _ G G' Y Y' m h h' s₂ hG hG' hag hm hw hs₂
  have hr1 := hFo.range_le; have hr2 := hFo.nextRange_ge
  have hr64 : R.nextRange ≤ 64 * m := by
    suffices h1 : (R.nextRange : ℝ) ≤ 64 * m by exact_mod_cast h1
    · change (R.nextRange : ℝ) / 64 ≤ (m : ℝ) at hm; linarith only [hm]
  have hm₀ : 16 * R.frameReach ≤ m := by unfold StepSetup.frameReach; omega
  have hG1 := coldCaseGround_trivialField_isAdmissible R n (GasGround.canonical_side_le hG) hfit
  have hG1' := coldCaseGround_trivialField_isAdmissible R n' (GasGround.canonical_side_le hG') hfit
  have hag1 := coldCaseGround_agree (R := R) (trivialField n) (trivialField n') Y Y' m
    hag.lt_extent hag.lt_extent' (fun _ _ => rfl)
  let ε := Real.exp (-(15 / 16 * R.params.rt * m / 2 ^ 5)) + Real.exp (-(2 * ch * R.coupling) - R.params.rt * m / 2 ^ 8)
  let score (H : GasGround R n) := ∑ o ∈ centredCube R.params.side,
    recordedSiteScore A H (fineSite R.params.side Y 0 o)
  have hmean := AgreeingWeightsProof.blockMean_eq_of_weightsAgreeAt hodd (R.depth + 1) Y Y' h h' hw
  -- Compare both pairs at the same two sites with the same block weights.
  have compare (H : GasGround R n) (H' : GasGround R n') (hH : H.IsCanonicalGround)
      (hH' : H'.IsCanonicalGround) (ha : GroundsAgreeNear H H' Y Y' m) :
      |gasBlockMean A H Y h - gasBlockMean A H' Y' h'| ≤
        ((R.params.side : ℝ) ^ 4 + score H + 8 * R.params.coupling) * ε * weightNorm R.params.side R.depth h := by
    obtain ⟨c₁, c₂⟩ := gas.2 n n' H H' Y Y' m hH hH' ha hm₀; unfold gasBlockMean
    rw [sum_sitesInBlocks hodd Y, sum_sitesInBlocks hodd Y', ← hmean, add_sub_add_comm,
      ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    refine (gasBlock_sum_le (A := A) (E := ℝ) hNear hodd (by linarith [hfit.a_ge])
      hA.abs_coeff_le Y h (fun o => recordedSiteScore A H (fineSite R.params.side Y 0 o))
      1 1 ε ?_ ?_).trans_eq (by simp only [score, mul_one])
    · intro o ho; rw [Real.norm_eq_abs]
      exact (c₁ o ho h h' (AgreeingWeightsProof.weightsAgreeAt_fineSite hodd R.depth Y Y' h h' hw ho)).2
    intro i; have b1 := (c₂ (0, i) (Or.inl rfl)).2
    have b2 := (c₂ (-Pi.single i 1, i) (Or.inr rfl)).2
    rw [bondFrom_origin, bondFrom_origin] at b1
    rw [bondFrom_predecessor, bondFrom_predecessor] at b2
    rw [Real.norm_eq_abs, add_sub_add_comm, one_mul, two_mul]; exact (abs_add_le _ _).trans (add_le_add b1 b2)
  have h1 := compare G G' hG hG' hag; have h2 := compare _ _ hG1 hG1' hag1
  rw [show score (coldCaseGround R (trivialField n)) = 0 from sum_recordedSiteScore_coldCaseGround A _ _] at h2
  have hS0 := weightNorm_nonneg R.params.side R.depth h
  have hσ0 : 0 ≤ score G := Finset.sum_nonneg fun o _ => recordedSiteScore_nonneg A hA.price.nonneg G _
  have hE : Cn * ε ≤ Real.exp (-R.params.decayRate * m) := by
    refine mul_sum_exp_le_exp_decay rfl ?_ ?_ ?_ hCn0.le
    · apply Real.exp_le_exp.mpr; linarith [(show 0 ≤ R.params.rt * m by positivity)]
    · apply Real.exp_le_exp.mpr; linarith
    · have h3 : 2 ^ 22 * Cn ≤ R.range * R.params.rt := by rwa [div_le_iff₀ hrtpos] at hrbig
      have h4 : (R.range : ℝ) ≤ 128 * m := by exact_mod_cast (show R.range ≤ 128 * m by omega)
      nlinarith [(mul_le_mul_of_nonneg_right h4 hrtpos.le : (R.range : ℝ) * R.params.rt ≤ 128 * m * R.params.rt)]
  have hS2 : weightNorm R.params.side R.depth h ≤ weightNorm R.params.side (R.depth + 1) h :=
    max_le_max le_rfl (weightLipschitz_le_succ hodd.pos R.depth h)
  rw [sub_sub_sub_comm]; refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul, ← add_mul]
  refine mul_le_mul ?_ hS2 hS0 (mul_nonneg (by linarith only [hσ0, show score G ≤ s₂ from hs₂]) (Real.exp_pos _).le)
  have hsum : score G ≤ s₂ := hs₂; have hs : 0 ≤ s₂ := hσ0.trans hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1 + s₂)); rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold ε; positivity)
  have hCn1 : 1 ≤ Cn := by rw [hCn]; linarith [show (0 : ℝ) ≤ (R.params.side : ℝ) ^ 4 by positivity]
  rw [add_mul, one_mul]; linarith only [hCn, hsum, le_mul_of_one_le_right hs hCn1]
end

private theorem abs_sub_le_of_hull_bounds {L4 C₀ e a s₁ σ s' S S₁ A B : ℝ} (hL : 0 ≤ L4) (ha : 0 ≤ a)
    (he : e ≤ 1 / 2) (hC : 0 ≤ C₀) (hs₁ : s₁ = 2 * L4 * (C₀ + 2) + 40 * a) (hS : 0 ≤ S) (hSS : S ≤ S₁) (hσ : 0 ≤ σ)
    (hs : s₁ + σ ≤ s') (hA : |A| ≤ (L4 * (C₀ + e) + σ + 8 * a * (2 + e)) * S)
    (hB : |B| ≤ (L4 * (C₀ + e) + 0 + 8 * a * (2 + e)) * S) : |A - B| ≤ (C₀ + s') * S₁ := by
  rw [hs₁] at hs; have hs0 : 0 ≤ s' := le_trans (by positivity) hs
  refine (abs_sub A B).trans ((add_le_add hA hB).trans ?_)
  rw [← add_mul]; refine mul_le_mul ?_ hSS hS (add_nonneg hC hs0)
  linarith only [hC, hs, mul_le_mul_of_nonneg_left he ha, mul_le_mul_of_nonneg_left (by linarith : e ≤ 2) hL]
theorem stepDecayAndSize_of (hGas : GasResponseBounds) (hNear : WeightsCloseToBlockMeans)
    (hI : coldStepIntegralEqGasMean) (hHu : HullStateIsHotCase)
    (hZ : ClusterExpansionOfAStep.CoarseWeightZeroOfFactorZero) : StepDecayAndSize := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hGas hI) ?_
  rintro T hD ⟨g₁, g₃⟩ K; obtain ⟨y₁, H₁⟩ := g₁ K
  let Cn := 2 * (T.side : ℝ) ^ 4 + 16 * T.coupling + 1; have hrt := hD.rt_pos
  have hCn : 0 < Cn := by unfold Cn; positivity [hD.a_ge]
  obtain ⟨y₂, hF⟩ := StepFloors.eventuallyAbove T hD (2 ^ 22 * Cn / T.rt) 1 (by positivity) one_pos
  obtain ⟨y₃, I₁⟩ := g₃ K; obtain ⟨y₄, U₁⟩ := hHu T hD
  have hgas := hD.gasRate_pos
  refine ⟨max y₁ (max y₂ (max y₃ (max y₄ (1 / (6 * T.gasRate))))), fun y hy R A hK hAt hFo hL hshape => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
  have hR := hAt.onFamily; have hfit : R.params.Admissible := hFo.admissible
  have hodd := hfit.L_odd; have gas := H₁ y hy1 R A hK hAt
  have core := centredGasBlockAgreement gas hFo hAt.admissible hNear
    (mul_nonneg hgas.le hFo.coupling_pos.le) (by
      rw [hR.params_eq]
      exact (hF R.coupling (hy2.trans hR.le_coupling)).range_ge)
  have bound := gasBlockMeanBound gas hfit hAt.admissible hNear
  have hIm := I₁ y hy3 R A hK hAt; have hKf := hAt.admissible.params_admissible
  have hsnn := hAt.admissible.price.nonneg
  have ha1 := hfit.a_ge; have hC1 := hKf.one_le_C₀ ha1
  have hs₁ := (hKf.s₁_pos ha1).le
  set e := Real.exp (-(6 * T.gasRate * R.coupling)) with he
  have he2 : e ≤ 1 / 2 := by
    have h1 : 1 ≤ 6 * T.gasRate * R.coupling := (div_le_iff₀' (by positivity)).mp (hy5.trans hR.le_coupling)
    exact exp_neg_le_one_div (by norm_num) (by linarith)
  have live := U₁ y hy4 R hR hFo
  have centered (n : ℕ) [NeZero n] {G : GasGround R n} (hG : G.IsCanonicalGround)
      (y' : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
      caseMean R G.cut G.coarse G.state (caseResponse A G.coarse y' h) - A.coldStep n y' (trivialField n) h =
        gasBlockMean A G y' h - gasBlockMean A (coldCaseGround R (trivialField n)) y' h := by
    have he : A.coldStep n y' (trivialField n) h = _ :=
      (hIm n _ (coldCaseGround_trivialField_isAdmissible R n (GasGround.canonical_side_le hG) hfit) y' h).2
    rw [(hIm n _ hG y' h).2, he, add_sub_add_right_eq_sub]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro n n' _ _ bs bs' W W' Y Y' ω ω' y₀ y₀' m h h' hl hl' hm hst hw
    have hG : (hotCaseGround R W ⟨Y, ω⟩).IsCanonicalGround := Or.inr (hotCaseGround_of_live hZ hFo live bs hl)
    have hG' : (hotCaseGround R W' ⟨Y', ω'⟩).IsCanonicalGround := Or.inr (hotCaseGround_of_live hZ hFo live bs' hl')
    refine (congrArg abs (congrArg₂ (· - ·) (centered n hG y₀ h) (centered n' hG' y₀' h'))).le.trans ?_
    exact core n n' _ _ y₀ y₀' m h h' _ hG hG' (hG.agreeNear hG' hst) hm hw
      (sum_recordedSiteScore_le A hs₁ hodd W ⟨Y, ω⟩ y₀).1
  · intro n n' _ _ bs hn' W W' Y ω ω' y₀ y₀' m h h' hl hc' hm hst hw
    have hG : (hotCaseGround R W ⟨Y, ω⟩).IsCanonicalGround := Or.inr (hotCaseGround_of_live hZ hFo live bs hl)
    have hG' := ColdStepLinear.coldCaseGround_admissible hfit hn' hc'
    rw [show ω' = (emptyCoarseState R : CoarseState R n').2 from
      funext fun z => absurd z.2 (Finset.notMem_empty _)] at hst
    refine (congrArg abs (congrArg₂ (· - ·) (centered n hG y₀ h) (centered n' hG' y₀' h'))).le.trans ?_
    exact core n n' _ _ y₀ y₀' m h h' _ hG hG' (hG.agreeNear hG' hst) hm hw
      (sum_recordedSiteScore_le A hs₁ hodd W ⟨Y, ω⟩ y₀).1
  · intro n n' _ _ hn hn' W W' y₀ y₀' m h h' hc hc' hm hs hs' hfa hw
    have hG := ColdStepLinear.coldCaseGround_admissible hfit hn hc
    have hG' := ColdStepLinear.coldCaseGround_admissible hfit hn' hc'
    have hag := coldCaseGround_agree (R := R) W W' y₀ y₀' m hs hs' hfa
    refine (congrArg abs (congrArg₂ (· - ·) (centered n hG y₀ h) (centered n' hG' y₀' h'))).le.trans ?_
    have := core n n' _ _ y₀ y₀' m h h' 0 hG hG' hag hm hw (le_of_eq (sum_recordedSiteScore_coldCaseGround A W y₀))
    simpa using this
  refine fun hcs => ⟨?_, ?_⟩
  · intro n _ hn y₀ W hc h; nlinarith [hcs n hn y₀ W hc h, weightNorm_nonneg R.params.side (R.depth + 1) h]
  · intro n _ bs y₀ W Y ω hl h; have hn := bs.coarse_floor
    have hσ0 : 0 ≤ ∑ o ∈ centredCube R.params.side, recordedSiteScore A (hotCaseGround R W ⟨Y, ω⟩)
      (fineSite R.params.side y₀ 0 o) := Finset.sum_nonneg fun o _ => recordedSiteScore_nonneg A hsnn _ _
    have score := sum_recordedSiteScore_le A hs₁ hodd W ⟨Y, ω⟩ y₀; have hsc0 := hσ0.trans score.1
    have hS2 : weightNorm R.params.side R.depth h ≤ weightNorm R.params.side (R.depth + 1) h :=
      max_le_max le_rfl (weightLipschitz_le_succ hodd.pos R.depth h)
    have hS0 := weightNorm_nonneg R.params.side R.depth h
    have hS10 : 0 ≤ weightNorm R.params.side (R.depth + 1) h := hS0.trans hS2
    have hot := hotCaseGround_of_live hZ hFo live bs hl
    have hG : (hotCaseGround R W ⟨Y, ω⟩).IsCanonicalGround := Or.inr hot
    by_cases hyY : y₀ ∈ Y
    · refine (congrArg abs (centered n hG y₀ h)).le.trans ?_
      have hB := bound n (coldCaseGround R (trivialField n)) y₀ h (coldCaseGround_trivialField_isAdmissible R n hn hfit)
      rw [sum_recordedSiteScore_coldCaseGround A] at hB
      have hst := score.2 hyY
      exact abs_sub_le_of_hull_bounds (by positivity) (by linarith) he2 (by linarith) hKf.s₁_eq
        hS0 hS2 hσ0 hst (bound n (hotCaseGround R W ⟨Y, ω⟩) y₀ h hG) hB
    · classical
      rcases Decidable.em (Y = ∅) with rfl | hemp
      · have hWc := isCold_of_isHullState_empty hfit bs.1 hl.1
        unfold centeredHullResponse; rw [hshape.empty n bs y₀ W ω hl h]
        exact (hcs n hn y₀ W hWc h).trans (mul_le_mul_of_nonneg_right
          ((sub_le_self _ zero_le_one).trans (le_add_of_nonneg_right hsc0)) hS10)
      · have hr1 := hFo.range_le; have hr3 := hFo.range_ge_base
        set m := R.nextRange / 4 - 2 with hm; have hm3 : 2 ≤ m := by omega
        have hn₀m : R.params.n₀ ≤ 4 * m := by omega
        haveI hN4 : NeZero (4 * m) := ⟨by omega⟩
        obtain ⟨hmc, hag⟩ := mirrorGroundAgrees R n W ⟨Y, ω⟩ y₀ hFo hot hyY (Finset.ne_empty_iff_nonempty.mp hemp)
        have hG' := ColdStepLinear.coldCaseGround_admissible hfit hn₀m hmc
        have hn4 : 8 ≤ n := by
          have := hfit.n₀_ge; omega
        obtain ⟨h', hw, hsz⟩ := exists_weight_extension R.params.side hodd (R.depth + 1) n (4 * m) hn4 (by omega) y₀ 0 h
        have hmfl : (clusterRange R.nextCoupling : ℝ) / 64 ≤ m := by
          change (R.nextRange : ℝ) / 64 ≤ m; rw [div_le_iff₀ (by norm_num)]
          exact_mod_cast (show R.nextRange ≤ m * 64 by omega)
        have hzero := score.1
        rw [show siteScore (coarseLabelScore A.responseParams.s₁ A.score) Y ω y₀ = 0 from dif_neg hyY] at hzero
        have hd := core n (4 * m) _ _ y₀ 0 m h h' 0 hG hG' hag hmfl hw hzero
        rw [← centered (4 * m) hG' 0 h', ← centered n hG y₀ h] at hd
        have hcm := hcs (4 * m) hn₀m 0 (TorusMirror.mirrorField m y₀ W) hmc h'
        have hexp : Real.exp (-R.params.decayRate * m) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (div_nonneg hfit.rt_pos.le (by norm_num))) (Nat.cast_nonneg _))
        rw [add_zero, one_mul] at hd; have hdiff := hd.trans (mul_le_of_le_one_left hS10 hexp)
        have hnear := hcm.trans (mul_le_mul_of_nonneg_left hsz (sub_nonneg.mpr hC1))
        refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)).trans ((add_le_add hdiff hnear).trans ?_)
        rw [sub_mul, one_mul, add_comm, sub_add_cancel]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsc0) hS10
end YangMills.Construction.ResponseInTheExpansion
