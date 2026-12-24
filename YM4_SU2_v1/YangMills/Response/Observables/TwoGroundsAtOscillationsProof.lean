import YangMills.Polymers.Contours.SettingsOfASharedGasProof
namespace YangMills.Construction.Dobrushin
open MeasureTheory ProbabilityTheory
open scoped Classical
structure PairConstraint.OscillationControlled {I : Type} [Fintype I] [DecidableEq I] {S : I → Type}
    [∀ i, MeasurableSpace (S i)] (A : PairConstraint S) (w : I → ℝ) (Kc : ℝ) (F : (∀ i, S i) → ℝ) : Prop where
  nonneg : 0 ≤ Kc
  measurable : Measurable F
  bounded : ∃ C, ∀ σ, |F σ| ≤ C
  oscillation : A.OscillationBound F fun i => Kc * w i
def RatioBound {α : Type} (P Q : α → ℝ) (x y : α) (E : ℝ) : Prop :=
  P x * Q y ≤ E * (P y * Q x) ∧ Q x * P y ≤ E * (Q y * P x)

theorem scaled_oscillation {I : Type} [Fintype I] {a w : I → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (h : ∑ i, w i * a i ≤ M) : ∑ i, a i * (K * w i) ≤ K * M := by
  simpa only [Finset.mul_sum, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left h hK

private theorem abs_integral_sub_gibbsLaw_vacantOffRange_le {I : Type} [Fintype I] [DecidableEq I]
    {S : I → Type} [∀ i, MeasurableSpace (S i)] (A : PairConstraint S)
    {J : Type} [Fintype J] {m m' : ∀ i, Measure (S i)} [∀ i, SigmaFinite (m i)] [∀ i, SigmaFinite (m' i)]
    {G : (∀ i, S i) → ℝ} {z : I → ℝ} (h : A.IsActivityBounded m G z) {e : J → I} (hH : A.IsVacantOffRange m m' e)
    {c : I → I → ℝ} {w : I → ℝ} (hc : A.HasDobrushinColumns m h.measurable_weightDensity c w) {Hs : Finset I}
    (hs : ∀ i ∈ Hs, m i = Measure.dirac (A.vacant i))
    {Kc : ℝ} {F : (∀ i, S i) → ℝ} (hF : A.OscillationControlled w Kc F) :
    |∫ σ, F σ ∂A.gibbsLaw m G - ∫ σ, F σ ∂A.gibbsLaw m' G| ≤
      Kc * (4 * ∑ i ∈ Finset.univ.filter (fun i => (∀ j, e j ≠ i) ∧ i ∉ Hs), w i * z i) := by
  have h' := VacantSpin.isActivityBounded_of_vacantOffRange A h hH
  obtain ⟨p, g, hz, -⟩ := activityConditionalLawsStatement_proof I S A m G z h
  obtain ⟨p', g', -, -⟩ := activityConditionalLawsStatement_proof I S A m' G z h'
  let b : I → ℝ := fun i => if (∀ j, e j ≠ i) ∧ i ∉ Hs then 2 * z i else 0
  have hb0 (i) : 0 ≤ b i := by
    have := h.activity_nonneg i; unfold b
    split <;> positivity
  have hbm (i) (σ) (hσ : A.IsAdmissible σ) (B) (hB : MeasurableSet B) :
      (A.singleSiteKernel m h.measurable_weightDensity i σ).real B ≤
        (A.singleSiteKernel m' h'.measurable_weightDensity i σ).real B + b i / 2 := by
    have := g.isMarkovKernel i
    change (A.singleSiteLaw m G i σ).real B ≤ (A.singleSiteLaw m' G i σ).real B + b i / 2
    unfold b; split_ifs with hi
    · rw [VacantSpin.singleSiteLaw_eq_dirac A h'.measurable_weightDensity
        (hH.eq_dirac_off_range i hi.1) σ, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (VacantSpin.measureReal_le_dirac_add_compl (A.singleSiteKernel m h.measurable_weightDensity i σ)
        (h.measurableSet_vacant i) B).trans (add_le_add le_rfl (hz i σ hσ))
    · have hm : m' i = m i := by
        by_cases hj : ∀ j, e j ≠ i
        · exact (hH.eq_dirac_off_range i hj).trans (hs i (by by_contra hne; exact hi ⟨hj, hne⟩)).symm
        · push Not at hj; obtain ⟨j, rfl⟩ := hj; exact hH.eq_on_range j
      rw [VacantSpin.singleSiteLaw_congr_measure A hm G σ, zero_div, add_zero]
  obtain ⟨a, -, hsum, hall⟩ := comparisonStatement_holds I S A _ _ _ _ c b w h.measurableSet_admissible g g' hc.coeff_nonneg
    hb0 hc.weight_pos hc.kernel_le hbm hc.column_sum_le
  refine ((hall F _ hF.measurable hF.bounded hF.oscillation).trans (scaled_oscillation hF.nonneg hsum)).trans (le_of_eq ?_)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc (2 : ℝ), Finset.sum_filter, Finset.mul_sum]
  simp [b, Finset.mul_sum, mul_ite, mul_left_comm]

theorem abs_integral_sub_vacant_le {I : Type} [Fintype I] [DecidableEq I] {S : I → Type}
    [∀ i, MeasurableSpace (S i)] {A : PairConstraint S}
    {m : ∀ i, Measure (S i)} [∀ i, SigmaFinite (m i)] {G : (∀ i, S i) → ℝ} {z : I → ℝ}
    {c : I → I → ℝ} {w : I → ℝ} {Kc : ℝ} {F : (∀ i, S i) → ℝ} (h : A.IsActivityBounded m G z)
    (hc : A.HasDobrushinColumns m h.measurable_weightDensity c w) (hF : A.OscillationControlled w Kc F) :
    |∫ σ, F σ ∂A.gibbsLaw m G - F A.vacant| ≤ Kc * (4 * ∑ i, w i * z i) := by
  let m' (i) := Measure.dirac (A.vacant i)
  have hv : A.IsVacantOffRange m m' (Empty.elim : Empty → I) := ⟨fun j => j.elim, fun i _ => rfl⟩
  have hp := isProbabilityMeasure_gibbsLaw (VacantSpin.isActivityBounded_of_vacantOffRange A h hv)
  have hac : A.gibbsLaw m' G ≪ Measure.pi m' := (withDensity_absolutelyContinuous _ _).smul_left _
  have hd : Measure.pi m' = Measure.dirac A.vacant := by
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_dirac A.vacant
  rw [hd] at hac
  have he : ∀ᵐ σ ∂A.gibbsLaw m' G, F σ = F A.vacant :=
    hac.ae_le ((ae_dirac_iff (hF.measurable (measurableSet_singleton _))).mpr rfl)
  have hu := abs_integral_sub_gibbsLaw_vacantOffRange_le A h hv hc (Hs := ∅) (by simp) hF
  simpa [integral_congr_ae he] using hu

theorem abs_integral_sub_shared_le :
  ∀ (I₁ I₂ J : Type) [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] [Fintype J] [DecidableEq J]
    (S₁ : I₁ → Type) (S₂ : I₂ → Type) (T : J → Type) [∀ i, MeasurableSpace (S₁ i)] [∀ i, MeasurableSpace (S₂ i)]
    [∀ j, MeasurableSpace (T j)] (A₁ : PairConstraint S₁) (A₂ : PairConstraint S₂) (A : PairConstraint T)
    (m₁ m₁' : ∀ i, Measure (S₁ i)) (m₂ m₂' : ∀ i, Measure (S₂ i)) (μ : ∀ j, Measure (T j))
    [∀ i, SigmaFinite (m₁ i)] [∀ i, SigmaFinite (m₁' i)] [∀ i, SigmaFinite (m₂ i)] [∀ i, SigmaFinite (m₂' i)]
    [∀ j, SigmaFinite (μ j)] (G₁ : (∀ i, S₁ i) → ℝ) (G₂ : (∀ i, S₂ i) → ℝ) (z₁ : I₁ → ℝ) (z₂ : I₂ → ℝ)
    (e₁ : J → I₁) (e₂ : J → I₂) (v₁ : ∀ j, T j ≃ᵐ S₁ (e₁ j)) (v₂ : ∀ j, T j ≃ᵐ S₂ (e₂ j))
    (c₁ : I₁ → I₁ → ℝ) (c₂ : I₂ → I₂ → ℝ) (w₁ : I₁ → ℝ) (w₂ : I₂ → ℝ) (b E D : J → ℝ) (Kc : ℝ)
    (H₁ : Finset I₁) (H₂ : Finset I₂) (F₁ : (∀ i, S₁ i) → ℝ) (F₂ : (∀ i, S₂ i) → ℝ)
    (hG₁ : A₁.IsActivityBounded m₁ G₁ z₁) (hG₂ : A₂.IsActivityBounded m₂ G₂ z₂),
    Function.Injective e₁ → Function.Injective e₂ → A₁.IsVacantOffRange m₁ m₁' e₁ → A₂.IsVacantOffRange m₂ m₂' e₂ →
    (∀ i ∈ H₁, m₁ i = Measure.dirac (A₁.vacant i)) → (∀ i ∈ H₂, m₂ i = Measure.dirac (A₂.vacant i)) →
    (∀ j, v₁ j (A.vacant j) = A₁.vacant (e₁ j)) → (∀ j, v₂ j (A.vacant j) = A₂.vacant (e₂ j)) →
    (∀ j j' s t, j ≠ j' → (A.compatible j j' s t ↔ A₁.compatible (e₁ j) (e₁ j') (v₁ j s) (v₁ j' t))) →
    (∀ j j' s t, j ≠ j' → (A.compatible j j' s t ↔ A₂.compatible (e₂ j) (e₂ j') (v₂ j s) (v₂ j' t))) →
    (∀ j, MeasurePreserving (v₁ j) (μ j) (m₁ (e₁ j))) → (∀ j, MeasurePreserving (v₂ j) (μ j) (m₂ (e₂ j))) →
    A₁.HasDobrushinColumns m₁ hG₁.measurable_weightDensity c₁ w₁ →
    A₂.HasDobrushinColumns m₂ hG₂.measurable_weightDensity c₂ w₂ →
    A₁.OscillationControlled w₁ Kc F₁ → A₂.OscillationControlled w₂ Kc F₂ → (∀ j, 0 ≤ D j) →
    (∀ τ, A.IsAdmissible τ → |F₁ (A₁.embedConfig e₁ (fun j => v₁ j) τ) - F₂ (A₂.embedConfig e₂ (fun j => v₂ j) τ)| ≤
      ∑ j, if τ j = A.vacant j then 0 else D j) →
    (∀ j, 0 ≤ b j) → (∀ j, 2 * (z₁ (e₁ j) + z₂ (e₂ j)) ≤ b j ∨
      (1 ≤ E j ∧ 8 * (E j - 1) * max (z₁ (e₁ j)) (z₂ (e₂ j)) ≤ b j ∧ ∀ τ s, A.IsAdmissible (Function.update τ j s) →
          RatioBound (fun σ => G₁ (A₁.embedConfig e₁ (fun j => v₁ j) σ))
            (fun σ => G₂ (A₂.embedConfig e₂ (fun j => v₂ j) σ))
            (Function.update τ j s) (Function.update τ j (A.vacant j)) (E j))) →
    |∫ σ, F₁ σ ∂A₁.gibbsLaw m₁ G₁ - ∫ σ, F₂ σ ∂A₂.gibbsLaw m₂ G₂| ≤
      Kc * (4 * ∑ i ∈ Finset.univ.filter (fun i => (∀ j, e₁ j ≠ i) ∧ i ∉ H₁), w₁ i * z₁ i +
        4 * ∑ i ∈ Finset.univ.filter (fun i => (∀ j, e₂ j ≠ i) ∧ i ∉ H₂), w₂ i * z₂ i +
        2 * ∑ j, w₁ (e₁ j) * b j) + ∑ j, D j * z₂ (e₂ j) := by
  intro I₁ I₂ J _ _ _ _ _ _ S₁ S₂ T _ _ _ A₁ A₂ A m₁ m₁' m₂ m₂' μ _ _ _ _ _ G₁ G₂ z₁ z₂ e₁ e₂ v₁ v₂ c₁ c₂ w₁ w₂
    b E D Kc H₁
    H₂ F₁ F₂ h₁ h₂ he₁ he₂ hH₁ hH₂ hs₁ hs₂ hv₁ hv₂ hok₁ hok₂ hmp₁ hmp₂ hcol₁ hcol₂ hF₁ hF₂ hD0 hDiff hb0 hb
  have d1 := abs_integral_sub_gibbsLaw_vacantOffRange_le A₁ h₁ hH₁ hcol₁ hs₁ hF₁
  have d2 := abs_integral_sub_gibbsLaw_vacantOffRange_le A₂ h₂ hH₂ hcol₂ hs₂ hF₂
  obtain ⟨p₁, ⟨hm₁, hl₁⟩, hk₁⟩ := VacantSpin.pullback A₁ A v₁ he₁ hH₁ hmp₁ hok₁ hv₁ h₁
  obtain ⟨p₂, ⟨hm₂, hl₂⟩, -⟩ := VacantSpin.pullback A₂ A v₂ he₂ hH₂ hmp₂ hok₂ hv₂ h₂
  set x₁ := A₁.embedConfig e₁ fun j => v₁ j with hx₁
  set x₂ := A₂.embedConfig e₂ fun j => v₂ j with hx₂
  rw [← hl₁, integral_map hm₁.aemeasurable hF₁.measurable.aestronglyMeasurable] at d1
  rw [← hl₂, integral_map hm₂.aemeasurable hF₂.measurable.aestronglyMeasurable, abs_sub_comm] at d2
  obtain ⟨q₁, g₁, pz₁, -⟩ := activityConditionalLawsStatement_proof J T A μ _ _ p₁
  obtain ⟨q₂, g₂, pz₂, pl₂⟩ := activityConditionalLawsStatement_proof J T A μ _ _ p₂
  have hadm₁ := PairConstraint.isAdmissible_embedConfig_iff A₁ A (fun j => v₁ j) he₁ hok₁
  have hdiff (τ τ' : ∀ j, T j) (j' : J) (hτ : ∀ k, k ≠ j' → τ k = τ' k) (k) (hk : k ≠ e₁ j') : x₁ τ k = x₁ τ' k := by
    have hu : Function.update τ' j' (τ j') = τ := Function.update_eq_iff.mpr ⟨rfl, fun j hj => (hτ j hj).symm⟩
    rw [← hu, hx₁, PairConstraint.embedConfig_update A₁ _ he₁, Function.update_of_ne hk]
  have hbm (j) (τ) (hτ : A.IsAdmissible τ) (B) (hB : MeasurableSet B) :
      (A.singleSiteKernel μ p₁.measurable_weightDensity j τ).real B ≤
        (A.singleSiteKernel μ p₂.measurable_weightDensity j τ).real B + b j / 2 := by
    have := g₁.isMarkovKernel j
    have := g₂.isMarkovKernel j
    rcases hb j with hplain | ⟨hE, hbE, hr⟩
    · refine VacantSpin.measureReal_le_add_of_vacancy _ _ (p₁.measurableSet_vacant j)
        ((pz₁ j τ hτ).trans ?_) ((pz₂ j τ hτ).trans ?_) B
      · linarith only [hplain, h₂.activity_nonneg (e₂ j)]
      · linarith only [hplain, h₁.activity_nonneg (e₁ j)]
    · refine (VacantSpin.singleSiteKernel_measureReal_le_of_ratio A p₁ p₂ j hτ hτ hE
        (le_max_left _ _) (le_max_right _ _) (fun _ => Iff.rfl) (fun s hs => hr τ s hs) hB).trans (add_le_add le_rfl ?_)
      linarith only [hbE, hb0 j]
  have hcol (j') : ∑ j, w₁ (e₁ j) * c₁ (e₁ j) (e₁ j') ≤ w₁ (e₁ j') / 2 := by
    rw [← Finset.sum_image (f := fun i => w₁ i * c₁ i (e₁ j')) he₁.injOn]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => ?_)
      (hcol₁.column_sum_le (e₁ j'))
    exact mul_nonneg (hcol₁.weight_pos i).le (hcol₁.coeff_nonneg _ _)
  obtain ⟨C₁, hC₁⟩ := hF₁.bounded; obtain ⟨C₂, hC₂⟩ := hF₂.bounded
  have hread : A.OscillationControlled (fun j => w₁ (e₁ j)) Kc fun τ => F₁ (x₁ τ) := by
    refine ⟨hF₁.nonneg, hF₁.measurable.comp hm₁, ⟨C₁, fun τ => hC₁ _⟩, ⟨fun j => hF₁.oscillation.1 _, ?_⟩⟩
    · intro j τ τ' hτ hτ' hd
      exact hF₁.oscillation.2 (e₁ j) (x₁ τ) (x₁ τ') ((hadm₁ τ).mpr hτ) ((hadm₁ τ').mpr hτ') (hdiff τ τ' j hd)
  obtain ⟨a, -, hsum, hall⟩ := comparisonStatement_holds J T A _ _ _ _ (fun j j' => c₁ (e₁ j) (e₁ j')) b (fun j => w₁ (e₁ j))
    p₁.measurableSet_admissible g₁ g₂ (fun _ _ => hcol₁.coeff_nonneg _ _) hb0 (fun _ => hcol₁.weight_pos _)
    (fun j j' hj τ τ' hτ hτ' hd B hB => by
      change (A.singleSiteLaw μ _ j τ).real B ≤ (A.singleSiteLaw μ _ j τ').real B + _
      rw [hk₁ j τ, hk₁ j τ', map_measureReal_apply (v₁ j).symm.measurable hB,
        map_measureReal_apply (v₁ j).symm.measurable hB]
      exact hcol₁.kernel_le (e₁ j) (e₁ j') (he₁.ne hj) _ _ ((hadm₁ τ).mpr hτ) ((hadm₁ τ').mpr hτ')
        (hdiff τ τ' j' hd) _ ((v₁ j).symm.measurable hB)) hbm hcol
  have d3 := (hall _ _ hread.measurable hread.bounded hread.oscillation).trans (scaled_oscillation hread.nonneg hsum)
  let ν := A.gibbsLaw μ fun τ => G₂ (x₂ τ)
  have int₁ := integrable_of_abs_le ν hread.measurable (fun τ => hC₁ (x₁ τ))
  have int₂ : Integrable (fun τ => F₂ (x₂ τ)) ν :=
    integrable_of_abs_le ν (hF₂.measurable.comp hm₂) (fun τ => hC₂ (x₂ τ))
  have hset (j) : MeasurableSet {τ : ∀ j, T j | τ j ≠ A.vacant j} :=
    ((p₂.measurableSet_vacant j).preimage (measurable_pi_apply j)).compl
  let R (j) (τ : ∀ j, T j) := Set.indicator {τ : ∀ j, T j | τ j ≠ A.vacant j} (fun _ => D j) τ
  have intR (j) : Integrable (R j) ν := (integrable_const _).indicator (hset j)
  have d4 : |∫ τ, F₁ (x₁ τ) ∂ν - ∫ τ, F₂ (x₂ τ) ∂ν| ≤ ∑ j, D j * z₂ (e₂ j) := by
    rw [← integral_sub int₁ int₂]; refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae (int₁.sub int₂).abs (integrable_finsetSum Finset.univ fun j _ => intR j) ?_).trans ?_
    · filter_upwards [g₂.ae_admissible] with τ hτ
      simpa [R, Set.indicator, ite_not] using hDiff τ hτ
    rw [integral_finsetSum Finset.univ fun j _ => intR j]; refine Finset.sum_le_sum fun j _ => ?_
    unfold R; rw [integral_indicator (hset j), setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (pl₂ j) (hD0 j)
  have chain {a b c x y : ℝ} (h : |a - b| ≤ x) (k : |b - c| ≤ y) : |a - c| ≤ x + y :=
    (abs_sub_le a b c).trans (add_le_add h k)
  exact (chain (chain (chain d1 d3) d4) d2).trans (le_of_eq (by ring))
end YangMills.Construction.Dobrushin
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open Dobrushin CoreColumns StepGas StepSettings RenormalizationStepParameters TorusFields
variable {R : StepSetup} {n : ℕ} [NeZero n]
open Classical in
noncomputable def restrictAdmissible (G : GasGround R n) (F : G.Config → ℝ) (σ : G.Config) : ℝ :=
  if G.pairConstraint.IsAdmissible σ then F σ else 0
structure ClassesControlScore (G : GasGround R n) (Y : TorusSite n) (κ s₀ : ℝ) (s : G.Config → ℝ)
    (H : Finset G.GasSpin) (e : ∀ i : G.GasSpin, G.SpinValue i → ℝ) : Prop where
  core_mem : ∀ i ∈ H, Y ∈ i.1.core
  measurable : ∀ i, Measurable (e i)
  score_le : ∀ σ, G.pairConstraint.IsAdmissible σ → s σ ≤ s₀ ∨ ∃ i ∈ H, σ i ≠ Sum.inl () ∧ s σ ≤ e i (σ i)
  activity_bound : ∀ i ∈ H, ∀ σ, G.pairConstraint.IsAdmissible σ →
    ∫⁻ v in {G.pairConstraint.vacant i}ᶜ, ENNReal.ofReal (Real.exp (e i v)) *
        G.pairConstraint.weightDensity G.weight (Function.update σ i v) ∂(G.referenceMeasure ∅ i) ≤
      ENNReal.ofReal (G.spinActivity κ i) *
        G.pairConstraint.weightDensity G.weight (Function.update σ i (G.pairConstraint.vacant i))
structure IsGasObservable (G : GasGround R n) (Y : TorusSite n) (κ C u s₀ : ℝ)
    (p s : G.Config → ℝ) : Prop where
  one_le : 1 ≤ C
  amplitude_nonneg : 0 ≤ u
  baseScore_nonneg : 0 ≤ s₀
  measurable_value : Measurable (restrictAdmissible G p)
  measurable_score : Measurable (restrictAdmissible G s)
  abs_le : ∀ σ, G.pairConstraint.IsAdmissible σ → |p σ| ≤ (C + s σ) * u
  controlled : ∃ H e, ClassesControlScore G Y κ s₀ s H e
  local_far : ∀ (i : G.GasSpin) (σ σ' : G.Config), G.pairConstraint.IsAdmissible σ → G.pairConstraint.IsAdmissible σ' →
    (∀ j, j ≠ i → σ j = σ' j) → ∀ m : ℕ, (R.range : ℝ) / (4 * R.params.side) ≤ m → m + 2 ≤ setGap {Y} i.1.core →
    s σ = s σ' ∧ |p σ - p σ'| ≤ (1 + s σ) * Real.exp (-(R.params.rt * m / 2 ^ 5)) * u
def gasObservableBoundsStatement : Prop := AtSmallStepRate fun T => ∀ C : ℝ,
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.nextCoupling ≤ 1.01 * R.coupling →
      R.params.side ≤ R.range ∧ (∀ (n : ℕ) [NeZero n] (G : GasGround R n) (Y : TorusSite n) (u s₀ : ℝ)
        (p s : G.Config → ℝ), G.IsCanonicalGround → IsGasObservable G Y T.gasRate C u s₀ p s →
        |G.expectation ∅ p - p G.allVacant| ≤ (1 + s₀) * Real.exp (-(6 * T.gasRate * R.coupling)) * u ∧
        |G.expectation ∅ p| ≤ (C + s₀ + Real.exp (-(6 * T.gasRate * R.coupling))) * u) ∧
      ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (G : GasGround R n) (G' : GasGround R n')
        (Y : TorusSite n) (Y' : TorusSite n') (N : ℕ),
        G.IsCanonicalGround → G'.IsCanonicalGround → 16 * R.frameReach ≤ N → GroundsAgreeNear G G' Y Y' N →
        ∃ g : SharedInnerGas G G' Y Y' N (N - 6 * R.frameReach) ∅ ∅,
          ∀ (u s₀ : ℝ) (p s : G.Config → ℝ) (p' s' : G'.Config → ℝ), IsGasObservable G Y T.gasRate C u s₀ p s →
            IsGasObservable G' Y' T.gasRate C u s₀ p' s' →
            (∀ τ : g.Config, G.pairConstraint.IsAdmissible (g.extendFirst τ) →
              G'.pairConstraint.IsAdmissible (g.extendSecond τ) → s (g.extendFirst τ) = s' (g.extendSecond τ) ∧
                |p (g.extendFirst τ) - p' (g.extendSecond τ)| ≤
                  (1 + s (g.extendFirst τ)) * Real.exp (-(15 / 16 * T.rt * N / 2 ^ 5)) * u) →
            |(G.expectation ∅ p - p G.allVacant) - (G'.expectation ∅ p' - p' G'.allVacant)| ≤
              (1 + s₀) * Real.exp (-(2 * T.gasRate * R.coupling) - T.rt * N / 2 ^ 8) * u ∧
            |G.expectation ∅ p - G'.expectation ∅ p'| ≤ (1 + s₀) * (Real.exp (-(15 / 16 * T.rt * N / 2 ^ 5)) +
                Real.exp (-(2 * T.gasRate * R.coupling) - T.rt * N / 2 ^ 8)) * u

noncomputable def blockSumConstant (ρ : ℝ) : ℝ := (2 / (1 - Real.exp (-(ρ / 4)))) ^ 4
def twoGroundsOscillationComparison : Prop :=
  AtSmallStepRate fun T =>
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.nextCoupling ≤ 1.01 * R.coupling →
      ∀ (n n' : ℕ) [NeZero n] [NeZero n']
      (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n') (N : ℕ)
      (A : Finset (TorusSite n)) (A' : Finset (TorusSite n')),
      G.IsCanonicalGround → G'.IsCanonicalGround → 16 * R.frameReach ≤ N →
      GroundsAgreeNear G G' Y Y' N → BlockSetsAgreeNear A A' Y Y' N →
      ∃ g : SharedInnerGas G G' Y Y' N (N - 6 * R.frameReach) A A',
        (∀ τ : g.Config, G.pairConstraint.IsAdmissible (g.extendFirst τ) →
          G'.pairConstraint.IsAdmissible (g.extendSecond τ)) ∧
        ∀ (F : G.Config → ℝ) (F' : G'.Config → ℝ) (K a : ℝ), 0 ≤ a →
          G.pairConstraint.OscillationControlled (G.coreWeightFrom Y) K F →
          G'.pairConstraint.OscillationControlled (G'.coreWeightFrom Y') K F' →
          (∀ τ : g.Config, G.pairConstraint.IsAdmissible (g.extendFirst τ) →
            |F (g.extendFirst τ) - F' (g.extendSecond τ)| ≤ a) →
          F G.allVacant = F' G'.allVacant → |G.expectation A F - G'.expectation A' F'| ≤
            (16 * K * Real.exp (-(2 * (T.rt / 2 ^ 8) * ((N - R.frameReach : ℕ) : ℝ))) +
              a * Real.exp (T.rt / 2 ^ 8 * (N : ℝ))) *
              (Real.exp (-(8 * T.gasRate * R.coupling)) * blockSumConstant (T.rt / 2 ^ 8))
end YangMills.Construction.ResponseInTheExpansion
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion
open Dobrushin StepGas StepSettings RenormalizationStepParameters StepFloors TorusLumps TorusFields CoreColumns ClusterExpansionOfAStep
open SharedGasSettings (innerConstraint admissible_extendFirst admissible_extendSecond
  isCompatible_of_admissible valueEquiv_eq_inl_iff)
open GasComparison (coreWeightFrom_pos spinActivity_nonneg)
namespace OscillationComparison
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
open Classical in
def touchingSpins (G : GasGround R n) (A : Finset (TorusSite n)) : Finset G.GasSpin :=
  Finset.univ.filter fun i => i.1.Touches A
theorem two_mul_add_le {e z : ℝ} (hz : 0 ≤ z) (h : 1 / 2 < e) : 2 * (z + z) ≤ 32 * e * z := by nlinarith
def farthestCoreDist (G : GasGround R n) (Y : TorusSite n) (i : G.GasSpin) : ℕ :=
  i.1.core.sup fun y => _root_.YangMills.Construction.TorusFields.supDist y Y
def logRatioBound (T : ParameterAssignment) (k d : ℕ) (p : ℝ) : ℝ := p * (2 * (d : ℝ) + 1) ^ 4 *
    (2 * Real.exp (-(T.rt / 2 ^ 5 * k))) + 2 * p * (Real.exp (2 * (T.rt / 2 ^ 5)) *
    Real.exp (-(3 / 4 * (T.rt / 2 ^ 5) * d)) * (2 / (1 - Real.exp (-(T.rt / 2 ^ 5 / 16)))) ^ 4)
theorem logRatioBound_le (T : ParameterAssignment) (hrt : 0 < T.rt) {l k d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hd : d = l / 2) (hk : k = l - d) (hl : 32 * ((l : ℝ) + 1) ^ 4 * Real.exp (-(2 * (T.rt / 2 ^ 8) * l)) +
    32 * Real.exp (19 * (T.rt / 2 ^ 8)) * (2 / (1 - Real.exp (-(T.rt / 2 ^ 5 / 16)))) ^ 4 *
    Real.exp (-(T.rt / 2 ^ 8 * l)) ≤ 1) : 16 * logRatioBound T k d p ≤ p * Real.exp (-(2 * (T.rt / 2 ^ 8) * l)) := by
  set ρ := T.rt / 2 ^ 8 with hρ
  have hc : T.rt / 2 ^ 5 = 8 * ρ := hρ.symm ▸ (by ring)
  unfold logRatioBound; rw [hc] at hl ⊢
  set W := (2 / (1 - Real.exp (-(8 * ρ / 16)))) ^ 4 with hW; have hW0 : 0 ≤ W := by positivity
  have hdr : 2 * (d : ℝ) ≤ l := by exact_mod_cast (show 2 * d ≤ l by omega)
  have hdr2 : (l : ℝ) ≤ 2 * d + 1 := by exact_mod_cast (show l ≤ 2 * d + 1 by omega)
  have hkr : (d : ℝ) + k = l := by exact_mod_cast (show d + k = l by omega)
  have e1 : Real.exp (-(8 * ρ * k)) ≤ Real.exp (-(2 * ρ * l)) * Real.exp (-(2 * ρ * l)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (2 * (8 * ρ)) * Real.exp (-(3 / 4 * (8 * ρ) * d)) ≤
      Real.exp (19 * ρ) * (Real.exp (-(2 * ρ * l)) * Real.exp (-(ρ * l))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have e3 : (2 * (d : ℝ) + 1) ^ 4 ≤ ((l : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  set A := Real.exp (-(2 * ρ * l)) with hA
  set B := Real.exp (-(ρ * l)) with hB; set Q := Real.exp (19 * ρ) with hQ
  calc
    _ ≤ 16 * (p * ((l : ℝ) + 1) ^ 4 * (2 * (A * A)) + 2 * p * (Q * (A * B) * W)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left e3 hp)
          (mul_le_mul_of_nonneg_left e1 (by norm_num)) (by positivity) (by positivity))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 hW0) (by positivity))) (by norm_num)
    _ = p * A * (32 * ((l : ℝ) + 1) ^ 4 * A + 32 * Q * W * B) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hl
end OscillationComparison
open scoped Classical
open OscillationComparison in
theorem twoGroundsOscillationComparison_of_parts (hCol : GasColumnsSmall) (hConf : GasConfigIsAdmissibleSetting) (hShare : GroundsShareInnerGas)
    (hFr : FrameLocality.FrameCoordLocal) (hRat : LogMassRatiosClose)
    (hMass : SettingMassEqIntegral) (hGS : GasSumNearBlockBound)
    (hCF : CouplingFloorExists) : twoGroundsOscillationComparison := by
  refine AtSmallStepRate.mono (hCol.and (hShare.and (hRat.and hMass))) ?_
  rintro T hT ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩, ⟨y₄, hy₄⟩, y₅, hy₅⟩; obtain ⟨y₆, hy₆⟩ := hConf T hT
  have hrt := hT.rt_pos; have hch : 0 < T.gasRate := hT.gasRate_pos
  have hρ : 0 < T.rt / 2 ^ 8 := by positivity
  obtain ⟨Lc, hLc⟩ := GasComparison.exists_polyExp_sum_le_one (ρ := T.rt / 2 ^ 8)
    (K := 32 * Real.exp (19 * (T.rt / 2 ^ 8)) * (2 / (1 - Real.exp (-(T.rt / 2 ^ 5 / 16)))) ^ 4) hρ
  let y₇ := ((max (2 ^ 11 * (Lc + 9)) T.side : ℕ) : ℝ) ^ 100
  obtain ⟨y₈, hy₈⟩ := hCF T.gasRate T.side T.rt hch
  refine ⟨max y₁ (max y₂ (max y₄ (max y₅ (max y₆ (max y₇ (max y₈ T.floorMin)))))),
    fun y hy R hR hx' n n' _ _ G G' Y Y' N A A' hG hG' hN hAg hBl => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨a₁, a₂, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hy
  have hfit : R.params.Admissible := hR.params_admissible hT a₉
  have hx : y ≤ R.coupling := hR.le_coupling
  have hcoup : R.params.y₁ ≤ R.coupling := by rwa [hR.params_eq]
  have hcf : R.params.RangeFloor T.gasRate := by
    rw [hR.params_eq]; exact fun x hxx => hy₈ x (a₈.trans hxx)
  have hrtR0 := hfit.rt_pos
  have hside (p : ℕ) [NeZero p] (H : GasGround R p) (h : H.IsCanonicalGround) : T.n₀ ≤ p :=
    hR.n₀_eq ▸ GasGround.canonical_side_le h
  have hn := hside n G hG; have hn' := hside n' G' hG'
  have hrr : max (2 ^ 11 * (Lc + 9)) T.side ≤ R.range := le_clusterRange_of_nat_pow_le (a₇.trans hx)
  obtain ⟨hrr, hsize⟩ := max_le_iff.mp hrr
  have hr2 : R.params.side ≤ 2 * R.range := hR.side_eq.trans_le (hsize.trans (by omega))
  have hm0 : Lc + 9 ≤ R.frameReach := by
    unfold StepSetup.frameReach; rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith
  obtain ⟨g⟩ := hy₂ y a₂ R hR hx' n n' G G' Y Y' N A A' hG hG' hN hAg hBl
  have hall := hy₁ y a₁ R hR hx' n G hG; obtain ⟨w₁, s₁⟩ := hall (fun i => i.1.Touches A)
  obtain ⟨w₂, s₂⟩ := (hy₁ y a₁ R hR hx' n' G' hG') (fun i => i.1.Touches A')
  have hmass : ∀ (p : ℕ) [NeZero p] (H : GasGround R p) (σ : H.Config), H.IsCanonicalGround →
    H.pairConstraint.IsAdmissible σ → (H.settingOf (H.familyOf σ)).IsAdmissible ∧
    0 < (H.settingOf (H.familyOf σ)).mass ∧ H.weight σ = (H.settingOf (H.familyOf σ)).mass := by
    intro p _ H σ hH hσ; have hs := hy₆ y a₆ R hR hx' p H hH σ hσ
    obtain ⟨-, e1, e2⟩ := hy₅ y a₅ R hR p (hside p H hH) _ hs; refine ⟨hs, e1, ?_⟩
    unfold GasGround.weight; rw [if_pos hσ, e2, ENNReal.toReal_ofReal e1.le]
  have hm1 : 1 ≤ R.frameReach := by omega
  have hNs := hAg.lt_extent
  set q : ℕ := ⌈(R.range : ℝ) / (4 * R.params.side)⌉₊ with hq; set L₀ : ℕ := Lc + 2 * q + 6 with hL₀
  have hq1 : (R.range : ℝ) / (4 * R.params.side) ≤ q := Nat.le_ceil _
  have hL₀5 : L₀ ≤ 5 * R.frameReach := by
    have hdiv : R.range < 2 ^ 11 * (R.frameReach + 1) := by
      unfold StepSetup.frameReach; exact Nat.lt_mul_div_succ _ (by norm_num)
    exact GasComparison.range_ceil_le (hR.side_eq ▸ hT.L_ge) hdiv hm1 hm0
  have hfar (j : G.InnerSpin Y (N - 6 * R.frameReach) A) :
      farthestCoreDist G Y j.1 ≤ N - 6 * R.frameReach := Finset.sup_le fun y hy => by
    obtain ⟨h, hh, rfl⟩ := j.2.core_near y hy
    rw [_root_.YangMills.Construction.TorusFields.supDist_comm]
    exact TorusFields.supDist_add_le_of_offsetInBox _ hh
  have hplaces (j : G.InnerSpin Y (N - 6 * R.frameReach) A) (h)
      (hh : h ∈ G.coreOffsets Y (N - 6 * R.frameReach) j.1) : OffsetInBox (farthestCoreDist G Y j.1) h := by
    obtain ⟨hb, hc⟩ := Finset.mem_filter.mp hh
    have hbox : OffsetInBox (N - 6 * R.frameReach) h := fun i =>
      abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i))
    have h1 : _root_.YangMills.Construction.TorusFields.supDist (Y + siteOfInt h) Y ≤ farthestCoreDist G Y j.1 :=
      Finset.le_sup (f := fun y => _root_.YangMills.Construction.TorusFields.supDist y Y) hc
    obtain ⟨g', hg', e⟩ := exists_offset_of_supDist_le _ _ _ h1
    rwa [CongruentBoxes.eq_of_add_siteOfInt_eq (m := N - 6 * R.frameReach) (n := n) (by omega) hbox
      (InBoxTransfer.offsetInBox_mono (hfar j) hg') e]
  have hcard (j : G.InnerSpin Y (N - 6 * R.frameReach) A) :
      ((G.coreOffsets Y (N - 6 * R.frameReach) j.1).card : ℝ) ≤ (j.1.1.core.card : ℝ) := by
    rw [Nat.cast_le]
    refine Finset.card_le_card_of_injOn (fun h => Y + siteOfInt h)
      (fun _ hh => (Finset.mem_filter.mp hh).2) fun h hh h' hh' e => ?_
    exact CongruentBoxes.eq_of_add_siteOfInt_eq (m := farthestCoreDist G Y j.1) (n := n)
      (by have := hfar j; omega)
      (hplaces j h hh) (hplaces j h' hh') e
  have hnon (j : G.InnerSpin Y (N - 6 * R.frameReach) A) : (G.coreOffsets Y (N - 6 * R.frameReach) j.1).Nonempty := by
    obtain ⟨y', hy'⟩ := core_nonempty_of_gasSpin G j.1; obtain ⟨h, hh, rfl⟩ := j.2.core_near y' hy'
    refine ⟨h, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hy'⟩⟩
    rw [Finset.mem_Icc]; exact abs_le.mp (hh i)
  have hpr (j : G.InnerSpin Y (N - 6 * R.frameReach) A) :
      G'.spinActivity T.gasRate (g.spinEquiv j).1 = G.spinActivity T.gasRate j.1 := by
    unfold GasGround.spinActivity clusterWeight; rw [g.unitCount_eq j]
  have hp0 (i : G.GasSpin) : 0 ≤ G.spinActivity T.gasRate i := spinActivity_nonneg i _
  let lOf (j : G.InnerSpin Y (N - 6 * R.frameReach) A) := N - R.frameReach - farthestCoreDist G Y j.1
  let dOf (j) := lOf j / 2; let kOf (j) := lOf j - dOf j
  let pOf (j : G.InnerSpin Y (N - 6 * R.frameReach) A) := ((G.coreOffsets Y (N - 6 * R.frameReach) j.1).card : ℝ)
  let eOf (j) := logRatioBound T (kOf j) (dOf j) (pOf j)
  -- The common gas stops six frame radii before the boundary. Every retained
  -- spin has enough space for the same log-ratio comparison.
  have hinterior (j) : L₀ ≤ lOf j := by
    unfold lOf
    have := hfar j; omega
  let b (i : G.GasSpin) := 4 * ((i.1.core.card : ℝ) *
    Real.exp (-(2 * (R.params.rt / 2 ^ 8) * ((N - R.frameReach - farthestCoreDist G Y i : ℕ) : ℝ)))) *
    G.spinActivity T.gasRate i
  have hp0' (j) : 0 ≤ pOf j := Nat.cast_nonneg _
  have he0 (j) : 0 ≤ eOf j := by unfold eOf logRatioBound pOf; positivity
  have hlogs (j : G.InnerSpin Y (N - 6 * R.frameReach) A) (hbig : L₀ ≤ lOf j) (τ : g.Config) (s : G.SpinValue j.1)
      (hadm : (innerConstraint G Y (N - 6 * R.frameReach) A).IsAdmissible (Function.update τ j s)) :
      RatioBound (fun σ => G.weight (g.extendFirst σ)) (fun σ => G'.weight (g.extendSecond σ))
        (Function.update τ j s) (Function.update τ j (Sum.inl ())) (Real.exp (eOf j)) := by
    have hadm0 : (innerConstraint G Y (N - 6 * R.frameReach) A).IsAdmissible
        (Function.update τ j (Sum.inl ())) := isAdmissible_update_vacant_of_isAdmissible_update hadm
    obtain ⟨Sa, Pa, Wa⟩ := hmass n G _ hG (admissible_extendFirst g hadm0)
    obtain ⟨Sb, Pb, Wb⟩ := hmass n G _ hG (admissible_extendFirst g hadm)
    obtain ⟨Sa', Pa', Wa'⟩ := hmass n' G' _ hG' (admissible_extendSecond g hadm0)
    obtain ⟨Sb', Pb', Wb'⟩ := hmass n' G' _ hG' (admissible_extendSecond g hadm)
    have e₁ : lOf j = N - R.frameReach - farthestCoreDist G Y j.1 := rfl
    have e₂ : dOf j = lOf j / 2 := rfl
    have e₃ : kOf j = lOf j - dOf j := rfl
    have hl : lOf j = kOf j + dOf j := by omega
    have hd2 : q + 3 ≤ dOf j := by omega
    have hkd : dOf j ≤ kOf j := by omega
    have hfj := hfar j
    have hl2 : (N - R.frameReach) - lOf j = farthestCoreDist G Y j.1 := by omega
    have hkd2 : kOf j + dOf j ≤ N - R.frameReach := by omega
    have hNs' := hAg.lt_extent'
    have tp := SharedGasSettings.pairedSettings_update (m := N - 6 * R.frameReach)
      hFr hAg (by omega) (by omega) hfit hm1 hr2 (by omega) (by omega) g τ j s (dOf j) (kOf j)
      (admissible_extendFirst g hadm)
      (fun h hh => by
        rw [show (N - R.frameReach) - (kOf j + dOf j) = farthestCoreDist G Y j.1 by rw [← hl, hl2]]
        exact (hplaces j h hh))
      hkd2
    have hdr : (R.range : ℝ) / (4 * R.params.side) ≤ (dOf j : ℝ) - 2 := by
      linarith [(show (q : ℝ) + 3 ≤ dOf j by exact_mod_cast hd2)]
    have hkr : (R.range : ℝ) / (4 * R.params.side) ≤ (kOf j : ℝ) := hq1.trans (Nat.cast_le.mpr (by omega))
    have rr := hy₄ y a₄ R hR n n' hn hn' _ _ _ _ (G.coreOffsets Y (N - 6 * R.frameReach) j.1) Y Y'
      (dOf j) (kOf j) Sa Sb Sa' Sb' (hnon j) (by omega) hdr hkr tp
    dsimp only [RatioBound]
    rw [Wa, Wb, Wa', Wb']; exact GasComparison.mul_le_exp_mul_of_abs_log_sub_le Pa Pb Pa' Pb' rr
  refine ⟨g, fun τ hτ => admissible_extendSecond g (isCompatible_of_admissible g hτ),
    fun F F' Kc a ha hF hF' hnear hab => ?_⟩
  have hH {p : ℕ} [NeZero p] (H : GasGround R p) (U : TorusSite p) (S : Finset (TorusSite p))
      (e : G.InnerSpin Y (N - 6 * R.frameReach) A ≃ H.InnerSpin U (N - 6 * R.frameReach) S) :
      H.pairConstraint.IsVacantOffRange (H.referenceMeasureOff fun i => i.1.Touches S)
        (H.referenceMeasureOff fun i => ¬ H.IsInnerSpin U (N - 6 * R.frameReach) S i) (fun j => (e j).1) := by
    refine ⟨fun j => ?_, @fun i hi => ?_⟩
    · unfold GasGround.referenceMeasureOff; rw [if_neg (not_not.mpr (e j).2), if_neg (e j).2.not_touches]
    · unfold GasGround.referenceMeasureOff
      rw [if_pos (fun h => hi (e.symm ⟨i, h⟩) (congrArg Subtype.val (e.apply_symm_apply ⟨i, h⟩)))]
      exact Measure.map_dirac' measurable_inl ()
  have hd {p : ℕ} [NeZero p] (H : GasGround R p) (S : Finset (TorusSite p)) (i) (hi : i ∈ touchingSpins H S) :
    H.referenceMeasureOff (fun i => i.1.Touches S) i = Measure.dirac (H.pairConstraint.vacant i) := by
    rw [GasGround.referenceMeasureOff, if_pos (Finset.mem_filter.mp hi).2]
    exact Measure.map_dirac' measurable_inl ()
  have hdiff (τ : g.Config) (hτ : (innerConstraint G Y (N - 6 * R.frameReach) A).IsAdmissible τ) :
      |F (g.extendFirst τ) - F' (g.extendSecond τ)| ≤
        ∑ j, @ite ℝ (τ j = Sum.inl ()) (Classical.propDecidable _) 0 a := by
    have hnn (j) (_ : j ∈ Finset.univ) : 0 ≤ @ite ℝ (τ j = Sum.inl ()) (Classical.propDecidable _) 0 a :=
      by split_ifs <;> simp [ha]
    by_cases hall : ∀ j, τ j = Sum.inl ()
    · rw [SharedGasSettings.extendFirst_eq_allVacant g hall, SharedGasSettings.extendSecond_eq_allVacant g hall,
        hab, sub_self, abs_zero]
      exact Finset.sum_nonneg hnn
    · obtain ⟨j, hj⟩ := not_forall.mp hall; have h := Finset.single_le_sum hnn (Finset.mem_univ j)
      rw [if_neg hj] at h; exact (hnear τ (admissible_extendFirst g hτ)).trans h
  have main := abs_integral_sub_shared_le G.GasSpin G'.GasSpin (G.InnerSpin Y (N - 6 * R.frameReach) A) G.SpinValue G'.SpinValue
    (fun j => G.SpinValue j.1)
    G.pairConstraint G'.pairConstraint (innerConstraint G Y (N - 6 * R.frameReach) A)
    (G.referenceMeasureOff fun i => i.1.Touches A) (G.referenceMeasureOff fun i => ¬ G.IsInnerSpin Y (N - 6 * R.frameReach) A i)
    (G'.referenceMeasureOff fun i => i.1.Touches A')
    (G'.referenceMeasureOff fun i => ¬ G'.IsInnerSpin Y' (N - 6 * R.frameReach) A' i)
    (fun j => G.referenceMeasureOff (fun i => i.1.Touches A) j.1)
    G.weight G'.weight (G.spinActivity T.gasRate) (G'.spinActivity T.gasRate) Subtype.val (fun j => (g.spinEquiv j).1)
    (fun _ => MeasurableEquiv.refl _) g.valueEquiv (G.influenceMatrix T.gasRate) (G'.influenceMatrix T.gasRate)
    (G.coreWeightFrom Y) (G'.coreWeightFrom Y')
    (fun j => b j.1) (fun j => Real.exp (eOf j)) (fun _ => a) Kc (touchingSpins G A) (touchingSpins G' A')
    F F' w₁ w₂ Subtype.val_injective
    (ClusterExpansionOfAStep.SharedGasSettings.extendSecond_index_injective g) (hH G Y A (Equiv.refl _))
    (hH G' Y' A' g.spinEquiv) (hd G A) (hd G' A')
    (fun _ => rfl) g.map_vacant (fun _ _ _ _ _ => Iff.rfl) (fun j j' _ _ h => or_congr
      (valueEquiv_eq_inl_iff g j).symm (or_congr (valueEquiv_eq_inl_iff g j').symm (g.farApart_iff j j' h)))
    (fun _ => MeasurePreserving.id _) (fun j => by
      unfold GasGround.referenceMeasureOff; rw [if_neg j.2.not_touches, if_neg (g.spinEquiv j).2.not_touches]
      exact g.measurePreserving j)
    (s₁.columns Y) (s₂.columns Y') hF hF' (fun _ => ha) hdiff
    (fun j => by unfold b; positivity [hp0 j.1]) (fun j => by
      rw [hpr j, max_self]; have hz := hp0 j.1
      have hsm := logRatioBound_le T hrt (l := lOf j) (k := kOf j) (d := dOf j) (p := pOf j) (hp0' j)
        rfl rfl (hLc (lOf j) (by have := hinterior j; omega))
      change 16 * eOf j ≤ pOf j * Real.exp (-(2 * (T.rt / 2 ^ 8) * (lOf j : ℝ))) at hsm; rw [← hR.rt_eq] at hsm
      have hb : 32 * eOf j * G.spinActivity T.gasRate j.1 ≤ b j.1 := by
        refine mul_le_mul_of_nonneg_right ?_ hz
        have hc := hsm.trans (mul_le_mul_of_nonneg_right (hcard j) (Real.exp_pos _).le)
        exact le_trans (by linarith only [he0 j] : 32 * eOf j ≤ 4 * (16 * eOf j))
          (mul_le_mul_of_nonneg_left hc (by norm_num))
      by_cases hsmall : eOf j ≤ 1 / 2
      · exact Or.inr ⟨Real.one_le_exp (he0 j),
          (GasComparison.eight_mul_sub_one_le hz (he0 j)
            (GasComparison.exp_sub_one_le_two_mul (he0 j) hsmall)).trans hb,
          hlogs j (hinterior j)⟩
      · exact Or.inl ((two_mul_add_le hz (not_le.mp hsmall)).trans hb))
  have hκ : 0 < R.params.rt / 2 ^ 8 := by positivity
  have hOff {p : ℕ} [NeZero p] (H : GasGround R p) (U : TorusSite p) (S : Finset (TorusSite p))
      (e : G.InnerSpin Y (N - 6 * R.frameReach) A ≃ H.InnerSpin U (N - 6 * R.frameReach) S) :=
    hGS R p H T.gasRate (R.params.rt / 2 ^ 8)
      (Real.exp (-(3 * (R.params.rt / 2 ^ 8) * ((N - 6 * R.frameReach : ℕ) : ℝ)))) U
      (Finset.univ.filter fun i => (∀ j, (e j).1 ≠ i) ∧ i ∉ touchingSpins H S)
      (fun i => H.coreWeightFrom U i * H.spinActivity T.gasRate i) hfit hch hcf hcoup hκ
      (Real.exp_pos _).le (fun i hi => GasComparison.coreWeightFrom_mul_activity_le_far U i hrtR0 (by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
        by_contra hcon; simp only [not_exists, not_and, not_le] at hcon
        have hin : H.IsInnerSpin U (N - 6 * R.frameReach) S i := by
          refine ⟨fun ht => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩), fun y hy => ?_⟩
          exact exists_offset_of_supDist_le y U _ (by have := hcon y hy; omega)
        exact h1 (e.symm ⟨i, hin⟩) (congrArg Subtype.val (e.apply_symm_apply ⟨i, hin⟩))))
  have S₁ := hOff G Y A (Equiv.refl _); have S₂ := hOff G' Y' A' g.spinEquiv
  set B₃ : ℝ := 4 * Real.exp (-(2 * (R.params.rt / 2 ^ 8) * ((N - R.frameReach : ℕ) : ℝ))) with hB₃
  have S₃ : ∑ j : G.InnerSpin Y (N - 6 * R.frameReach) A, G.coreWeightFrom Y j.1 * b j.1 ≤
      B₃ * Real.exp (-(8 * T.gasRate * R.coupling)) * (2 / (1 - Real.exp (-(R.params.rt / 2 ^ 8 / 4)))) ^ 4 := by
    rw [← Finset.sum_image (f := fun i => G.coreWeightFrom Y i * b i) (fun _ _ _ _ h => Subtype.ext h)]
    refine hGS R n G T.gasRate (R.params.rt / 2 ^ 8) B₃ Y _ _ hfit hch hcf hcoup hκ (by positivity) fun i _ => ?_
    obtain ⟨z, hz, he⟩ := Finset.exists_mem_eq_sup i.1.core (core_nonempty_of_gasSpin G i)
      (fun z => _root_.YangMills.Construction.TorusFields.supDist z Y)
    have h := GasComparison.coreWeightFrom_mul_activity_le_near (G := G) Y i (c := T.gasRate)
      (D := farthestCoreDist G Y i) (l := N - R.frameReach - farthestCoreDist G Y i)
      (N₂ := N - R.frameReach) hrtR0 ⟨z, hz, he.le⟩ (by omega)
    rw [hB₃]; unfold b; linarith only [h]
  rw [hR.rt_eq] at S₁ S₂
  rw [hB₃, hR.rt_eq] at S₃
  have hP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (GasComparison.exp_neg_three_le_exp_neg_two (ρ := T.rt / 2 ^ 8)
      (D := ((N - 6 * R.frameReach : ℕ) : ℝ)) (N := ((N - R.frameReach : ℕ) : ℝ)) hρ.le
      (by exact_mod_cast (show 2 * (N - R.frameReach) ≤ 3 * (N - 6 * R.frameReach) by omega)))
    (Real.exp_pos (-(8 * T.gasRate * R.coupling))).le)
    (show 0 ≤ (2 / (1 - Real.exp (-(T.rt / 2 ^ 8 / 4)))) ^ 4 by positivity)
  have hS₁ := S₁.trans hP; have hS₂ := S₂.trans hP
  have S₄ := hGS R n G T.gasRate (R.params.rt / 2 ^ 8) (Real.exp (T.rt / 2 ^ 8 * (N : ℝ))) Y
    ((Finset.univ : Finset (G.InnerSpin Y (N - 6 * R.frameReach) A)).image Subtype.val) (G.spinActivity T.gasRate)
    hfit hch hcf hcoup hκ (Real.exp_pos _).le (fun i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi; rw [hR.rt_eq]
      have hgap : (setGap {Y} j.1.1.core : ℝ) ≤ N := by
        obtain ⟨y, hy⟩ := core_nonempty_of_gasSpin G j.1; obtain ⟨u, hu, rfl⟩ := j.2.core_near y hy
        exact Nat.cast_le.mpr ((CoreColumns.setGap_le (Finset.mem_singleton_self Y) hy).trans
          ((TorusFields.supDist_add_le_of_offsetInBox Y hu).trans (Nat.sub_le _ _)))
      have he : 1 ≤ Real.exp (T.rt / 2 ^ 8 * (N : ℝ)) * Real.exp (-(T.rt / 2 ^ 8 * (setGap {Y} j.1.1.core : ℝ))) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
        exact Real.one_le_exp (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hgap hρ.le))
      have hw := spinActivity_le_weight G T.gasRate hfit j.1; rw [hR.rt_eq] at hw
      exact hw.trans ((le_mul_of_one_le_right ((hp0 j.1).trans hw) he).trans_eq (by ring)))
  rw [Finset.sum_image (f := G.spinActivity T.gasRate) (fun _ _ _ _ h => Subtype.ext h), hR.rt_eq] at S₄
  simp only [hpr] at main; rw [← Finset.mul_sum (a := a)] at main
  refine main.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hS₁ (by norm_num)) (mul_le_mul_of_nonneg_left hS₂ (by norm_num)))
    (mul_le_mul_of_nonneg_left S₃ (by norm_num))) hF.nonneg) (mul_le_mul_of_nonneg_left S₄ ha)) ?_)
  refine le_of_eq ?_; unfold blockSumConstant; ring
end YangMills.Construction.ResponseInTheExpansion
end

namespace YangMills.Construction.GroundComparisonRestriction
open MeasureTheory ClusterExpansionOfAStep.SharedGasSettings Dobrushin StepGas StepSettings RenormalizationStepParameters TorusFields
open scoped Classical
theorem scalar_bound {ρ c x W : ℝ} {N m : ℕ} (hρ : 0 ≤ ρ) (hcx : 0 ≤ c * x)
    (hWx : 32 * W ≤ c * x) (hNm : 2 * m ≤ N) : (16 * 2 * Real.exp (-(2 * ρ * ((N - m : ℕ) : ℝ))) +
      0 * Real.exp (ρ * (N : ℝ))) * (Real.exp (-(8 * c * x)) * W) ≤ Real.exp (-(2 * c * x) - ρ * (N : ℝ)) := by
  have hN : (N : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 2 * (N - m) by omega)
  have h32 := hWx.trans ((show c * x ≤ 6 * c * x + 1 by nlinarith).trans (Real.add_one_le_exp (6 * c * x)))
  simp only [zero_mul, add_zero]
  calc
    _ = 32 * W * Real.exp (-(8 * c * x) - 2 * ρ * ((N - m : ℕ) : ℝ)) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (6 * c * x) * Real.exp (-(8 * c * x) - 2 * ρ * ((N - m : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right h32 (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left hN hρ]
theorem noSpinMeets_oscillation {R : StepSetup} {n : ℕ} [NeZero n]
    (G : GasGround R n) (Y : TorusSite n) (hE : MeasurableSet (G.NoSpinMeets Y)) :
    G.pairConstraint.OscillationControlled (G.coreWeightFrom Y) 2 ((G.NoSpinMeets Y).indicator 1) := by
  have hb (σ : G.Config) : |(G.NoSpinMeets Y).indicator (1 : G.Config → ℝ) σ| ≤ 1 := by
    simp only [Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hn (i) := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (GasComparison.coreWeightFrom_pos G Y i).le
  refine ⟨by norm_num, measurable_one.indicator hE, ⟨1, hb⟩, hn, fun i σ σ' _ _ hd => ?_⟩
  by_cases hi : i.1.Meets Y
  · exact (abs_sub _ _).trans ((add_le_add (hb σ) (hb σ')).trans
      (by linarith [GasComparison.one_le_coreWeightFrom_of_mem G i hi.mem_core]))
  · have he : σ ∈ G.NoSpinMeets Y ↔ σ' ∈ G.NoSpinMeets Y := by
      simp only [GasGround.NoSpinMeets, Set.mem_setOf_eq]
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hd j (fun e => hi (e ▸ hj))]
    simpa only [Set.indicator_apply, he, Pi.one_apply, sub_self, abs_zero] using! hn i
theorem expectationsClose_of_oscillation (h : ResponseInTheExpansion.twoGroundsOscillationComparison) :
    StepGas.ExpectationsCloseOfGroundsAgreeNear := by
  obtain ⟨rt₀, hrt₀, H⟩ := h; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨y₀, H⟩ := H T hT hrt; let W := ResponseInTheExpansion.blockSumConstant (T.rt / 2 ^ 8)
  have hW : 0 ≤ W := Even.pow_nonneg (by decide) _
  refine ⟨max y₀ ((32 * W + 1) / T.gasRate),
    fun y hy R hR hx' n n' _ _ G G' Y Y' N A A' hG hG' hN hAg hBl hE hE' => ?_⟩
  obtain ⟨hy₀, hyW⟩ := max_le_iff.mp hy
  have hxW : 32 * W + 1 ≤ T.gasRate * R.coupling := (div_le_iff₀' hT.gasRate_pos).mp (hyW.trans hR.le_coupling)
  have hcx : 0 ≤ T.gasRate * R.coupling := by linarith
  obtain ⟨g, -, Hg⟩ := H y hy₀ R hR hx' n n' G G' Y Y' N A A' hG hG' hN hAg hBl
  have he (τ : g.Config) : g.extendFirst τ ∈ G.NoSpinMeets Y ↔ g.extendSecond τ ∈ G'.NoSpinMeets Y' := by
    refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · by_cases h1 : ∃ j, (g.spinEquiv j).1 = i
      · obtain ⟨j, rfl⟩ := h1
        rw [extendSecond_apply, ← extendFirst_apply g τ j, h j.1 ((g.meets_iff j).mpr hi)]; exact g.map_vacant j
      · exact extendSecond_of_forall_ne g τ fun j hj => h1 ⟨j, hj⟩
    · by_cases hin : G.IsInnerSpin Y (N - 6 * R.frameReach) A i
      · let j := (⟨i, hin⟩ : G.InnerSpin Y (N - 6 * R.frameReach) A)
        have hv := h _ ((g.meets_iff j).mp hi); rw [extendSecond_apply] at hv
        exact (extendFirst_apply g τ j).trans ((valueEquiv_eq_inl_iff g j).mp hv)
      · exact extendFirst_of_not_inner g τ hin
  have main := Hg _ _ 2 0 le_rfl (noSpinMeets_oscillation G Y hE) (noSpinMeets_oscillation G' Y' hE')
    (fun τ _ => by simp only [Set.indicator_apply, he τ, Pi.one_apply, sub_self, abs_zero, le_refl])
    (by rw [Set.indicator_of_mem (show G.allVacant ∈ G.NoSpinMeets Y from fun _ _ => rfl),
            Set.indicator_of_mem (show G'.allVacant ∈ G'.NoSpinMeets Y' from fun _ _ => rfl)]
        rfl)
  unfold GasGround.expectation at main; rw [integral_indicator_one hE, integral_indicator_one hE'] at main
  have hbound := scalar_bound (ρ := T.rt / 2 ^ 8) (c := T.gasRate)
    (x := R.coupling) (W := W) (N := N) (m := R.frameReach)
    (by have := hT.rt_pos; positivity) hcx (by linarith) (by omega)
  exact main.trans (hbound.trans_eq (by congr 1 <;> ring))
end YangMills.Construction.GroundComparisonRestriction
