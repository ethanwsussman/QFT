import YangMills.Polymers.Contours.SpinLawAndDobrushinComparison
import YangMills.Foundations.Analysis.ReweightingByADensity
import YangMills.Polymers.Contours.FiniteProductMeasures
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace YangMills.Construction.Dobrushin
section Conditional
def ActivityConditionalLawsStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type) [∀ i, MeasurableSpace (S i)] (A : PairConstraint S)
    (m : ∀ i, Measure (S i)) [∀ i, SigmaFinite (m i)] (G : (∀ i, S i) → ℝ) (z : I → ℝ) (hG : A.IsActivityBounded m G z),
    IsProbabilityMeasure (A.gibbsLaw m G) ∧
    A.IsSpecification (A.gibbsLaw m G) (A.singleSiteKernel m hG.measurable_weightDensity) ∧
    (∀ i σ, A.IsAdmissible σ → (A.singleSiteKernel m hG.measurable_weightDensity i σ).real {A.vacant i}ᶜ ≤ z i) ∧
    ∀ i, (A.gibbsLaw m G).real {σ | σ i ≠ A.vacant i} ≤ z i

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
def PairConstraint.AllCompatible (A : PairConstraint S) (i j : I) : Prop := ∀ s t, A.compatible i j s t
def PairConstraint.DoubleRatioBound (A : PairConstraint S) (G : (∀ i, S i) → ℝ) (i j : I) (f : ℝ) : Prop :=
  ∀ (σ σ' : ∀ i, S i) (s : S i), A.IsAdmissible (Function.update σ i s) → A.IsAdmissible (Function.update σ' i s) →
    (∀ k, k ≠ j → σ k = σ' k) → G (Function.update σ i s) * G (Function.update σ' i (A.vacant i)) ≤
    Real.exp f * (G (Function.update σ' i s) * G (Function.update σ i (A.vacant i)))
open Classical in
noncomputable def PairConstraint.embedConfig (A : PairConstraint S) {J : Type} {T : J → Type} (e : J → I)
    (v : ∀ j, T j → S (e j)) (τ : ∀ j, T j) : ∀ i, S i := fun i =>
  if h : ∃ j, e j = i then h.choose_spec ▸ v h.choose (τ h.choose) else A.vacant i
structure PairConstraint.IsVacantOffRange (A : PairConstraint S) {J : Type} (m m' : ∀ i, Measure (S i))
    (e : J → I) : Prop where
  eq_on_range : ∀ j, m' (e j) = m (e j)
  eq_dirac_off_range : ∀ i, (∀ j, e j ≠ i) → m' i = Measure.dirac (A.vacant i)
structure PairConstraint.HasDobrushinColumns (A : PairConstraint S) (m : ∀ i, Measure (S i))
    [∀ i, SFinite (m i)] {G : (∀ i, S i) → ℝ} (hd : Measurable (A.weightDensity G)) (c : I → I → ℝ)
    (w : I → ℝ) : Prop where
  coeff_nonneg : ∀ i j, 0 ≤ c i j
  weight_pos : ∀ i, 0 < w i
  kernel_le : ∀ i j, i ≠ j → ∀ σ σ', A.IsAdmissible σ → A.IsAdmissible σ' → (∀ k, k ≠ j → σ k = σ' k) →
    ∀ B, MeasurableSet B → (A.singleSiteKernel m hd i σ).real B ≤ (A.singleSiteKernel m hd i σ').real B + c i j / 2
  column_sum_le : ∀ j, ∑ i, w i * c i j ≤ w j / 2
namespace PairConstraint
variable {J : Type} {T : J → Type} (A : PairConstraint S) {e : J → I}
theorem embedConfig_apply (v : ∀ j, T j → S (e j)) (he : Function.Injective e) (τ : ∀ j, T j) (j : J) :
    A.embedConfig e v τ (e j) = v j (τ j) := by
  have key (j' : J) (hj : e j' = e j) : (hj ▸ v j' (τ j') : S (e j)) = v j (τ j) := by
    obtain rfl := he hj; rfl
  unfold PairConstraint.embedConfig; rw [dif_pos ⟨j, rfl⟩]; exact key _ _
theorem embedConfig_of_not_mem_range (v : ∀ j, T j → S (e j)) (τ : ∀ j, T j) {i : I} (h : ∀ j, e j ≠ i) :
    A.embedConfig e v τ i = A.vacant i := by
  unfold PairConstraint.embedConfig; rw [dif_neg]; exact fun ⟨j, hj⟩ => h j hj
theorem embedConfig_update [DecidableEq J] (v : ∀ j, T j → S (e j)) (he : Function.Injective e) (τ : ∀ j, T j) (j : J)
    (s : T j) :
    A.embedConfig e v (Function.update τ j s) = Function.update (A.embedConfig e v τ) (e j) (v j s) := funext fun i => by
  by_cases h : ∃ j', e j' = i
  · obtain ⟨j', rfl⟩ := h; rw [embedConfig_apply A v he]
    rcases (open Classical in Decidable.em (j' = j)) with rfl | hj
    · simp
    · rw [Function.update_of_ne hj, Function.update_of_ne (he.ne hj), embedConfig_apply A v he]
  · have h' : ∀ j', e j' ≠ i := fun j' hj => h ⟨j', hj⟩
    rw [embedConfig_of_not_mem_range A v _ h', Function.update_of_ne (fun hh => h' j hh.symm),
      embedConfig_of_not_mem_range A v _ h']
theorem isAdmissible_embedConfig_iff (A' : PairConstraint T) (v : ∀ j, T j → S (e j)) (he : Function.Injective e)
    (hok : ∀ j j' s t, j ≠ j' → (A'.compatible j j' s t ↔ A.compatible (e j) (e j') (v j s) (v j' t)))
    (τ : ∀ j, T j) : A.IsAdmissible (A.embedConfig e v τ) ↔ A'.IsAdmissible τ := by
  constructor <;> intro h i i' hi
  · have := h (e i) (e i') (he.ne hi)
    rw [embedConfig_apply A v he, embedConfig_apply A v he] at this; exact (hok i i' _ _ hi).mpr this
  · by_cases h1 : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h1
      by_cases h2 : ∃ j', e j' = i'
      · obtain ⟨j', rfl⟩ := h2; have hj : j ≠ j' := fun hh => hi (by rw [hh])
        rw [embedConfig_apply A v he, embedConfig_apply A v he]; exact (hok j j' _ _ hj).mp (h j j' hj)
      · rw [embedConfig_of_not_mem_range A v τ (fun j' hj => h2 ⟨j', hj⟩)]
        exact A.compatible_symm _ _ _ _ (A.vacant_compatible _ _ _)
    · rw [embedConfig_of_not_mem_range A v τ (fun j hj => h1 ⟨j, hj⟩)]; exact A.vacant_compatible _ _ _
theorem embedConfig_eq_vacant (v : ∀ j, T j → S (e j)) (he : Function.Injective e)
    (τ : ∀ j, T j) (h : ∀ j, v j (τ j) = A.vacant (e j)) :
    A.embedConfig e v τ = A.vacant := funext fun i => by
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi; exact (embedConfig_apply A v he τ j).trans (h j)
  · exact embedConfig_of_not_mem_range A v τ (fun j hj => hi ⟨j, hj⟩)
theorem embedConfig_update_of_ne [DecidableEq J] (v : ∀ j, T j → S (e j)) (he : Function.Injective e)
    (τ : ∀ j, T j) (j : J) (s t : T j) (l : I) (hl : l ≠ e j) :
    A.embedConfig e v (Function.update τ j s) l = A.embedConfig e v (Function.update τ j t) l := by
  rw [embedConfig_update A v he, embedConfig_update A v he, Function.update_of_ne hl, Function.update_of_ne hl]
end PairConstraint
open scoped Classical
set_option linter.unusedSectionVars false
variable {A : PairConstraint S} {m : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ} {z : I → ℝ}
private theorem isAdmissible_change_spin {σ : ∀ i, S i} {i : I} {s t : S i}
    (hσ : A.IsAdmissible (Function.update σ i s)) (ht : ∀ l, i ≠ l → A.compatible i l t (σ l)) :
    A.IsAdmissible (Function.update σ i t) := fun k l hkl => by
  by_cases hk : k = i
  · subst k; simpa only [Function.update_self, Function.update_of_ne hkl.symm] using ht l hkl
  by_cases hl : l = i
  · subst l
    simpa only [Function.update_self, Function.update_of_ne hk] using A.compatible_symm _ _ _ _ (ht k (Ne.symm hk))
  simpa only [Function.update_of_ne hk, Function.update_of_ne hl] using hσ k l hkl
theorem isAdmissible_update_vacant_of_isAdmissible_update {σ : ∀ i, S i} {i : I} {s : S i}
    (hσ : A.IsAdmissible (Function.update σ i s)) : A.IsAdmissible (Function.update σ i (A.vacant i)) :=
  isAdmissible_change_spin (t := A.vacant i) hσ fun _ _ => A.vacant_compatible _ _ _
theorem weightDensity_pos (h : A.IsActivityBounded m G z) {σ : ∀ i, S i} (hσ : A.IsAdmissible σ) :
    0 < A.weightDensity G σ := by
  simp only [PairConstraint.weightDensity, if_pos hσ]; exact ENNReal.ofReal_pos.mpr (h.pos_of_admissible σ hσ)
theorem weightDensity_ne_top (σ : ∀ i, S i) : A.weightDensity G σ ≠ ⊤ := by
  unfold PairConstraint.weightDensity
  split_ifs <;> simp
theorem weightDensity_eq_zero {σ : ∀ i, S i} (hσ : ¬ A.IsAdmissible σ) : A.weightDensity G σ = 0 := by
  simp only [PairConstraint.weightDensity, if_neg hσ]
theorem conditionalMass_update (i : I) (σ : ∀ i, S i) (s : S i) :
    A.conditionalMass m G i (Function.update σ i s) = A.conditionalMass m G i σ := by
  simp only [PairConstraint.conditionalMass, Function.update_idem]
theorem measurable_weightDensity_update (h : A.IsActivityBounded m G z) (i : I) (σ : ∀ i, S i) : Measurable fun s =>
    A.weightDensity G (Function.update σ i s) := h.measurable_weightDensity.comp (measurable_update σ)
theorem conditionalMass_eq_add (h : A.IsActivityBounded m G z) (i : I) (σ : ∀ i, S i) :
    A.conditionalMass m G i σ = A.weightDensity G (Function.update σ i (A.vacant i)) +
      ∫⁻ s in {A.vacant i}ᶜ, A.weightDensity G (Function.update σ i s) ∂m i := by
  rw [PairConstraint.conditionalMass, ← lintegral_add_compl _ (h.measurableSet_vacant i),
    lintegral_singleton' (measurable_weightDensity_update h i σ), h.measure_vacant i, mul_one]
theorem conditionalMass_le (h : A.IsActivityBounded m G z) (i : I) (σ : ∀ i, S i) : A.conditionalMass m G i σ ≤
      (1 + ENNReal.ofReal (z i)) * A.weightDensity G (Function.update σ i (A.vacant i)) := by
  by_cases hσ : A.IsAdmissible (Function.update σ i (A.vacant i))
  · rw [← conditionalMass_update (m := m) (G := G) i σ (A.vacant i), conditionalMass_eq_add h,
      Function.update_idem, add_mul, one_mul]
    gcongr
    simpa only [Function.update_idem] using h.lintegral_compl_vacant_le i _ hσ
  · refine le_trans (le_of_eq ?_) (bot_le : (0 : ℝ≥0∞) ≤ _)
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun s =>
      weightDensity_eq_zero fun hs => hσ (isAdmissible_update_vacant_of_isAdmissible_update hs))
theorem conditionalMass_ne_top (h : A.IsActivityBounded m G z) (i : I) (σ : ∀ i, S i) : A.conditionalMass m G i σ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (weightDensity_ne_top _)) (conditionalMass_le h i σ)
theorem conditionalMass_pos (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i}
    (hσ : A.IsAdmissible σ) : 0 < A.conditionalMass m G i σ := by
  rw [conditionalMass_eq_add h]
  exact lt_of_lt_of_le
    (weightDensity_pos h (isAdmissible_update_vacant_of_isAdmissible_update (s := σ i) (by simpa using hσ)))
    le_self_add
theorem singleSiteLaw_of_pos (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i}
    (hp : 0 < A.conditionalMass m G i σ) : A.singleSiteLaw m G i σ =
      (A.conditionalMass m G i σ)⁻¹ • (m i).withDensity fun s => A.weightDensity G (Function.update σ i s) := by
  unfold PairConstraint.singleSiteLaw; rw [if_pos ⟨hp, conditionalMass_ne_top h i σ⟩]
theorem isProbabilityMeasure_singleSiteLaw (h : A.IsActivityBounded m G z) (i : I) (σ : ∀ i, S i) :
    IsProbabilityMeasure (A.singleSiteLaw m G i σ) := by
  by_cases hp : 0 < A.conditionalMass m G i σ
  · refine ⟨?_⟩; rw [singleSiteLaw_of_pos h i hp]
    simp only [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hp.ne' (conditionalMass_ne_top h i σ)
  · unfold PairConstraint.singleSiteLaw
    rw [if_neg fun c => hp c.1]; infer_instance
theorem lintegral_singleSiteLaw (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i}
    (hp : 0 < A.conditionalMass m G i σ) {f : S i → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s, f s ∂A.singleSiteLaw m G i σ =
      (A.conditionalMass m G i σ)⁻¹ * ∫⁻ s, A.weightDensity G (Function.update σ i s) * f s ∂m i := by
  rw [singleSiteLaw_of_pos h i hp, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_weightDensity_update h i σ) hf]
  rfl
theorem singleSiteLaw_update (i : I) (σ : ∀ i, S i) (s : S i) :
    A.singleSiteLaw m G i (Function.update σ i s) = A.singleSiteLaw m G i σ := by
  simp only [PairConstraint.singleSiteLaw, conditionalMass_update, Function.update_idem]
private theorem vacate_insert (x : ∀ i, S i) (i : I) (J : Finset I) :
    (fun k => if k ∈ insert i J then A.vacant k else x k) =
      Function.update (fun k => if k ∈ J then A.vacant k else x k) i (A.vacant i) :=
  Function.eq_update_iff.mpr ⟨by simp, fun k hk => by simp [hk]⟩
section Gibbs
variable [∀ i, SigmaFinite (m i)]
theorem lmarginal_weightDensity_le (h : A.IsActivityBounded m G z) (J : Finset I) (x : ∀ i, S i) :
    (∫⋯∫⁻_J, A.weightDensity G ∂m) x ≤ (∏ i ∈ J, (1 + ENNReal.ofReal (z i))) *
        A.weightDensity G (fun i => if i ∈ J then A.vacant i else x i) := by
  induction J using Finset.induction_on generalizing x with
  | empty => simp [lmarginal_empty]
  | insert i J hi ih =>
    rw [lmarginal_insert _ h.measurable_weightDensity hi, Finset.prod_insert hi,
      vacate_insert (A := A) x i J, mul_comm (1 + ENNReal.ofReal (z i)), mul_assoc]
    set y : ∀ i, S i := fun k => if k ∈ J then A.vacant k else x k with hy
    have hup (s) : (fun k => if k ∈ J then A.vacant k else Function.update x i s k) = Function.update y i s :=
      Function.eq_update_iff.mpr ⟨by simp [hi], fun k hk => by simp [hy, hk]⟩
    refine le_trans ?_ (mul_le_mul_right (conditionalMass_le h i y) _)
    rw [PairConstraint.conditionalMass, ← lintegral_const_mul _ (measurable_weightDensity_update h i y)]
    refine lintegral_mono fun s => ?_; simpa only [hup] using ih (Function.update x i s)
theorem lintegral_weightDensity_ne_top (h : A.IsActivityBounded m G z) :
    ∫⁻ σ, A.weightDensity G σ ∂Measure.pi m ≠ ⊤ := by
  rw [lintegral_eq_lmarginal_univ A.vacant]
  refine ne_top_of_le_ne_top ?_ (lmarginal_weightDensity_le h Finset.univ A.vacant)
  refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => by simp) (weightDensity_ne_top _)
theorem isAdmissible_vacant : A.IsAdmissible A.vacant := fun i j _ => A.vacant_compatible i j _
theorem lintegral_weightDensity_pos (h : A.IsActivityBounded m G z) : 0 < ∫⁻ σ, A.weightDensity G σ ∂Measure.pi m := by
  refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral {A.vacant} _)
  rw [lintegral_singleton' h.measurable_weightDensity, Measure.pi_singleton]
  simpa only [h.measure_vacant, Finset.prod_const_one, mul_one] using weightDensity_pos h isAdmissible_vacant
theorem isProbabilityMeasure_gibbsLaw (h : A.IsActivityBounded m G z) : IsProbabilityMeasure (A.gibbsLaw m G) := by
  refine ⟨?_⟩
  simp only [PairConstraint.gibbsLaw, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (lintegral_weightDensity_pos h).ne' (lintegral_weightDensity_ne_top h)
theorem lintegral_gibbsLaw (h : A.IsActivityBounded m G z) {f : (∀ i, S i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ σ, f σ ∂A.gibbsLaw m G =
      (∫⁻ σ, A.weightDensity G σ ∂Measure.pi m)⁻¹ * ∫⁻ σ, A.weightDensity G σ * f σ ∂Measure.pi m := by
  rw [PairConstraint.gibbsLaw, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ h.measurable_weightDensity hf]
  rfl
instance isMarkovKernel_singleSiteKernel (h : A.IsActivityBounded m G z) (i : I) :
    IsMarkovKernel (A.singleSiteKernel m h.measurable_weightDensity i) :=
  ⟨fun σ => isProbabilityMeasure_singleSiteLaw h i σ⟩
theorem lintegral_gibbsLaw_eq_lintegral_singleSiteKernel (h : A.IsActivityBounded m G z) (i : I)
    {f : (∀ j, S j) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ σ, f σ ∂A.gibbsLaw m G =
    ∫⁻ σ, (∫⁻ s, f (Function.update σ i s) ∂A.singleSiteKernel m h.measurable_weightDensity i σ) ∂A.gibbsLaw m G := by
  have hmk := isMarkovKernel_singleSiteKernel h i
  set K := A.singleSiteKernel m h.measurable_weightDensity i with hK
  set Kf : (∀ j, S j) → ℝ≥0∞ := fun σ => ∫⁻ s, f (Function.update σ i s) ∂K σ with hKf
  have hKfm : Measurable Kf := Measurable.lintegral_kernel_prod_right' (κ := K)
      (f := fun p : (∀ j, S j) × S i => f (Function.update p.1 i p.2)) (hf.comp measurable_update')
  rw [lintegral_gibbsLaw h hf, lintegral_gibbsLaw h hKfm]; congr 1
  have hd := h.measurable_weightDensity
  rw [lintegral_eq_lmarginal_univ A.vacant, lintegral_eq_lmarginal_univ A.vacant]
  have hu := (Finset.erase_union_eq i Finset.univ (Finset.mem_univ i)).symm
  have hdis : Disjoint (Finset.univ.erase i) ({i} : Finset I) := by simp
  erw [hu, lmarginal_union m _ (hd.mul hf) hdis, lmarginal_union m _ (hd.mul hKfm) hdis]
  congr 1; funext σ; simp only [lmarginal_singleton, Pi.mul_apply]
  have hKfu (s) : Kf (Function.update σ i s) = Kf σ := by
    have hk : K (Function.update σ i s) = K σ := singleSiteLaw_update i σ s
    simp only [Kf, hk, Function.update_idem]
  simp only [hKfu]; rw [lintegral_mul_const _ (measurable_weightDensity_update h i σ)]
  change _ = A.conditionalMass m G i σ * Kf σ; by_cases hp : 0 < A.conditionalMass m G i σ
  · have : Kf σ = (A.conditionalMass m G i σ)⁻¹ *
        ∫⁻ s, A.weightDensity G (Function.update σ i s) * f (Function.update σ i s) ∂m i := by
      exact lintegral_singleSiteLaw h i hp (f := fun s => f (Function.update σ i s)) (hf.comp (measurable_update σ))
    rw [this, ← mul_assoc, ENNReal.mul_inv_cancel hp.ne' (conditionalMass_ne_top h i σ), one_mul]
  · have h0 : A.conditionalMass m G i σ = 0 := le_antisymm (not_lt.mp hp) bot_le; rw [h0, zero_mul]
    have h1 := (lintegral_eq_zero_iff (measurable_weightDensity_update h i σ)).mp h0
    rw [← lintegral_zero (μ := m i)]; exact lintegral_congr_ae (h1.mono fun s hs => by simp [hs])
/-- Drawing a spin from the conditional kernel and updating that site preserves the Gibbs law. -/
theorem measurePreserving_singleSite_update (h : A.IsActivityBounded m G z) (i : I) :
    MeasurePreserving (fun p : (∀ j, S j) × S i => Function.update p.1 i p.2)
      ((A.gibbsLaw m G).compProd (A.singleSiteKernel m h.measurable_weightDensity i)) (A.gibbsLaw m G) := by
  have := isMarkovKernel_singleSiteKernel h i
  have := isProbabilityMeasure_gibbsLaw h
  refine ⟨measurable_update', Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf measurable_update', Measure.lintegral_compProd (f := fun p : (∀ j, S j) × S i => f (Function.update p.1 i p.2)) (hf.comp measurable_update')]
  exact (lintegral_gibbsLaw_eq_lintegral_singleSiteKernel h i hf).symm

theorem integral_singleSite_update_of_integrable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : A.IsActivityBounded m G z) (i : I) {F : (∀ j, S j) → E}
    (hF : Integrable F (A.gibbsLaw m G)) : ∫ σ, F σ ∂A.gibbsLaw m G = ∫ σ,
    (∫ s, F (Function.update σ i s) ∂A.singleSiteKernel m h.measurable_weightDensity i σ) ∂A.gibbsLaw m G := by
  have := isMarkovKernel_singleSiteKernel h i
  have := isProbabilityMeasure_gibbsLaw h
  have hp := measurePreserving_singleSite_update h i
  have he := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [hp.map_eq] at he; exact he.trans (Measure.integral_compProd (hp.integrable_comp_of_integrable hF))

theorem singleSiteLaw_compl_vacant_le (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i}
    (hσ : A.IsAdmissible σ) : A.singleSiteLaw m G i σ {A.vacant i}ᶜ ≤ ENNReal.ofReal (z i) := by
  have hp := conditionalMass_pos h i hσ
  rw [singleSiteLaw_of_pos h i hp, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ (h.measurableSet_vacant i).compl,
    ENNReal.inv_mul_le_iff hp.ne' (conditionalMass_ne_top h i σ), mul_comm _ (ENNReal.ofReal (z i))]
  apply (h.lintegral_compl_vacant_le i σ hσ).trans
  apply mul_le_mul_right; exact le_of_le_of_eq le_self_add (conditionalMass_eq_add h _ _).symm
theorem ae_isAdmissible_gibbsLaw (h : A.IsActivityBounded m G z) : ∀ᵐ σ ∂A.gibbsLaw m G, A.IsAdmissible σ := by
  apply Measure.ae_smul_measure; rw [ae_withDensity_iff h.measurable_weightDensity]
  exact Filter.Eventually.of_forall fun σ hn => Classical.byContradiction fun hs => hn (weightDensity_eq_zero hs)
theorem activityConditionalLawsStatement_proof : ActivityConditionalLawsStatement := by
  intro I _ _ S _ A m _ G z h; have hpr := isProbabilityMeasure_gibbsLaw h
  refine ⟨hpr, ⟨fun i => isMarkovKernel_singleSiteKernel h i, fun i σ s => ?_,
    fun i F hF hb => ?_, ?_, ae_isAdmissible_gibbsLaw h⟩, fun i σ hσ => ?_, fun i => ?_⟩
  · exact singleSiteLaw_update i σ s
  · obtain ⟨C, hC⟩ := hb
    exact integral_singleSite_update_of_integrable h i (Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC))
  · intro i σ hσ; change ∀ᵐ s ∂A.singleSiteLaw m G i σ, A.IsAdmissible (Function.update σ i s)
    rw [singleSiteLaw_of_pos h i (conditionalMass_pos h i hσ)]; apply Measure.ae_smul_measure
    rw [ae_withDensity_iff (measurable_weightDensity_update h i σ)]
    exact Filter.Eventually.of_forall fun s hn => Classical.byContradiction fun hs => hn (weightDensity_eq_zero hs)
  · have hpm := isProbabilityMeasure_singleSiteLaw h i σ
    have := singleSiteLaw_compl_vacant_le h i hσ
    change (A.singleSiteLaw m G i σ).real _ ≤ z i
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal (h.activity_nonneg i) this
  · have hE : MeasurableSet {σ : ∀ j, S j | σ i ≠ A.vacant i} :=
      (measurable_pi_apply i (h.measurableSet_vacant i)).compl
    apply ENNReal.toReal_le_of_le_ofReal (h.activity_nonneg i)
    erw [← lintegral_indicator_one hE,
      lintegral_gibbsLaw_eq_lintegral_singleSiteKernel h i ((measurable_indicator_const_iff 1).mpr hE)]
    refine lintegral_le_const ((ae_isAdmissible_gibbsLaw h).mono fun σ hσ => ?_)
    have ev : (fun s => Set.indicator {x : ∀ j, S j | x i ≠ A.vacant i} (1 : (∀ j, S j) → ℝ≥0∞)
        (Function.update σ i s)) = ({A.vacant i}ᶜ : Set (S i)).indicator 1 := by
      ext s; simp [Set.indicator]
    erw [ev, lintegral_indicator_one (h.measurableSet_vacant i).compl]
    exact singleSiteLaw_compl_vacant_le h i hσ
end Gibbs
variable {W : (∀ i, S i) → ℝ}
/-- A cost vanishing at the vacant spin is controlled by its integral on occupied values. -/
theorem single_site_occupied_bound (h : A.IsActivityBounded m W z) (i : I) {x : ∀ j, S j}
    (hx : A.IsAdmissible x) (g : S i → ℝ≥0∞) (hg : Measurable g) (h0 : g (A.vacant i) = 0) (c : ℝ≥0∞)
    (hb : ∫⁻ v in {A.vacant i}ᶜ, g v * A.weightDensity W (Function.update x i v) ∂m i ≤
    c * A.weightDensity W (Function.update x i (A.vacant i))) : ∫⁻ v, g v ∂A.singleSiteLaw m W i x ≤ c := by
  have hp := conditionalMass_pos h i hx
  rw [lintegral_singleSiteLaw h i hp hg, ENNReal.inv_mul_le_iff hp.ne' (conditionalMass_ne_top h i x),
    mul_comm _ c, ← lintegral_add_compl _ (h.measurableSet_vacant i),
    lintegral_singleton' ((measurable_weightDensity_update h i x).fun_mul hg), h0, mul_zero, zero_mul, zero_add]
  refine le_trans ?_ (hb.trans (mul_le_mul_right ?_ c))
  · exact le_of_eq (lintegral_congr fun v => mul_comm _ _)
  · rw [conditionalMass_eq_add h]; exact le_self_add

/-- A conditional bound for one spin may be multiplied by any nonnegative function of the other spins. -/
theorem gibbs_mul_single_spin_bound [∀ i, SigmaFinite (m i)] (h : A.IsActivityBounded m W z) (i : I) {g : S i → ℝ≥0∞}
    (hg : Measurable g) {c : ℝ≥0∞} (hb : ∀ x, A.IsAdmissible x → ∫⁻ v, g v ∂A.singleSiteLaw m W i x ≤ c)
    {F : (∀ j, S j) → ℝ≥0∞} (hF : Measurable F) (hskip : ∀ x v, F (Function.update x i v) = F x) :
    ∫⁻ x, g (x i) * F x ∂A.gibbsLaw m W ≤ c * ∫⁻ x, F x ∂A.gibbsLaw m W := by
  rw [lintegral_gibbsLaw_eq_lintegral_singleSiteKernel h i (f := fun x => g (x i) * F x)
    ((hg.comp (measurable_pi_apply i)).mul hF), ← lintegral_const_mul c hF]
  apply lintegral_mono_ae; filter_upwards [ae_isAdmissible_gibbsLaw h] with x hx
  simp only [Function.update_self, hskip]; rw [lintegral_mul_const _ hg]
  exact mul_le_mul_left (hb x hx) _

/-- Uniform single-site conditional moment bounds multiply over distinct spin coordinates. -/
theorem gibbs_product_spin_bound [∀ i, SigmaFinite (m i)] (h : A.IsActivityBounded m W z) (g : ∀ i, S i → ℝ≥0∞)
    (hg : ∀ i, Measurable (g i)) (c : I → ℝ≥0∞) (hb : ∀ i x, A.IsAdmissible x → ∫⁻ v, g i v ∂A.singleSiteLaw m W i x ≤
    c i) (J : Finset I) : ∫⁻ x, ∏ i ∈ J, g i (x i) ∂A.gibbsLaw m W ≤ ∏ i ∈ J, c i := by
  have := isProbabilityMeasure_gibbsLaw h
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    simp only [Finset.prod_insert hi]
    have hm : Measurable fun x : (∀ j, S j) => ∏ j ∈ J, g j (x j) :=
      Finset.measurable_fun_prod _ fun j _ => (hg j).comp (measurable_pi_apply j)
    refine (gibbs_mul_single_spin_bound h i (hg i) (hb i) hm (@fun x v => ?_)).trans (mul_le_mul_right ih _)
    exact Finset.prod_congr rfl fun j hj => congrArg (g j) (Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..)

theorem gibbs_single_spin_bound [∀ i, SigmaFinite (m i)] (h : A.IsActivityBounded m W z) (i : I)
    (g : S i → ℝ≥0∞) (hg : Measurable g) (h0 : g (A.vacant i) = 0) (c : ℝ≥0∞)
    (hb : ∀ x, A.IsAdmissible x → ∫⁻ v in {A.vacant i}ᶜ, g v * A.weightDensity W (Function.update x i v) ∂m i ≤
    c * A.weightDensity W (Function.update x i (A.vacant i))) : ∫⁻ x, g (x i) ∂A.gibbsLaw m W ≤ c := by
  have := isProbabilityMeasure_gibbsLaw h
  have hlocal := fun x hx => single_site_occupied_bound h i hx g hg h0 c (hb x hx)
  simpa using gibbs_mul_single_spin_bound h i hg hlocal (F := fun _ => 1) measurable_const (fun _ _ => rfl)
end Conditional
set_option linter.unusedSectionVars false
namespace VacantSpin
open scoped Classical
section Embedding
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {S : I → Type}
  [∀ i, MeasurableSpace (S i)] {T : J → Type} [∀ j, MeasurableSpace (T j)] (A : PairConstraint S) {e : J → I}
export PairConstraint (embedConfig_apply embedConfig_of_not_mem_range embedConfig_update
  isAdmissible_embedConfig_iff)
theorem measurable_embedConfig (v : ∀ j, T j → S (e j)) (he : Function.Injective e)
    (hv : ∀ j, Measurable (v j)) : Measurable (A.embedConfig e v) := measurable_pi_iff.mpr fun i => by
  by_cases h : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := h
    simp_rw [embedConfig_apply A v he]; exact (hv j).comp (measurable_pi_apply j)
  · have h' : ∀ j, e j ≠ i := fun j hj => h ⟨j, hj⟩
    simp_rw [embedConfig_of_not_mem_range A v _ h']; exact measurable_const
/-- Extending a configuration by vacancies transports its activity bounds,
joint law and all one-site conditional laws by the same density identity. -/
theorem pullback (A' : PairConstraint T) {m m' : ∀ i, Measure (S i)}
    [∀ i, SigmaFinite (m' i)] {μ : ∀ j, Measure (T j)} [∀ j, SigmaFinite (μ j)]
    (v : ∀ j, T j ≃ᵐ S (e j)) (he : Function.Injective e) (hH : A.IsVacantOffRange m m' e)
    (hmp : ∀ j, MeasurePreserving (v j) (μ j) (m (e j)))
    (hok : ∀ j j' s t, j ≠ j' → (A'.compatible j j' s t ↔ A.compatible (e j) (e j') (v j s) (v j' t)))
    (hv : ∀ j, v j (A'.vacant j) = A.vacant (e j)) {G : (∀ i, S i) → ℝ} {z : I → ℝ} (h : A.IsActivityBounded m G z) :
    let x := A.embedConfig e fun j => v j
    A'.IsActivityBounded μ (fun τ => G (x τ)) (fun j => z (e j)) ∧
    MeasurePreserving x (A'.gibbsLaw μ fun τ => G (x τ)) (A.gibbsLaw m' G) ∧
    ∀ j τ, A'.singleSiteLaw μ (fun τ => G (x τ)) j τ = Measure.map (v j).symm (A.singleSiteLaw m G (e j) (x τ)) := by
  intro x; have hm : Measurable x := measurable_embedConfig A _ he fun j => (v j).measurable
  have hadm := isAdmissible_embedConfig_iff A A' (fun j => v j) he hok
  have hden (τ) : A'.weightDensity (fun τ => G (x τ)) τ = A.weightDensity G (x τ) := by
    simp only [PairConstraint.weightDensity, x, hadm]
  have hs (j) (τ) (s) : A'.weightDensity (fun τ => G (x τ)) (Function.update τ j s) =
      A.weightDensity G (Function.update (x τ) (e j) (v j s)) := by
    rw [hden]; exact congrArg (A.weightDensity G) (embedConfig_update A (fun j => v j) he τ j s)
  have hf (j) (τ) : Measurable fun t => A.weightDensity G (Function.update (x τ) (e j) t) :=
    h.measurable_weightDensity.comp (measurable_update _)
  refine ⟨?_, ⟨hm, ?_⟩, @fun j τ => ?_⟩
  · have hset (j) : ({A'.vacant j} : Set (T j)) = (v j) ⁻¹' {A.vacant (e j)} := by
      ext s; simp only [Set.mem_singleton_iff, Set.mem_preimage, ← hv j, (v j).injective.eq_iff]
    refine ⟨?_, h.measurable.comp hm, fun τ hτ => h.pos_of_admissible _ ((hadm τ).mpr hτ), ?_, ?_,
      fun j => h.activity_nonneg _, ?_⟩
    · have heq : {τ | A'.IsAdmissible τ} = x ⁻¹' {σ | A.IsAdmissible σ} := Set.ext fun τ => (hadm τ).symm
      exact heq.symm ▸ hm h.measurableSet_admissible
    · intro j; rw [hset j]; exact (v j).measurable (h.measurableSet_vacant _)
    · intro j; rw [hset j, (hmp j).measure_preimage (h.measurableSet_vacant _).nullMeasurableSet]
      exact h.measure_vacant _
    · intro j τ hτ; simp_rw [hs j τ]
      rw [hset j, ← Set.preimage_compl, (hmp j).setLIntegral_comp_preimage
        (h.measurableSet_vacant _).compl (hf j τ), hv j]
      exact h.lintegral_compl_vacant_le _ _ ((hadm τ).mpr hτ)
  · have hmap : Measure.map x (Measure.pi μ) = Measure.pi m' :=
      FiniteProductMeasures.map_pi_append_dirac e he A.vacant (fun j => v j) (fun j => (v j).measurable) x
      (fun a j => embedConfig_apply A _ he a j) (fun a _ hi => embedConfig_of_not_mem_range A _ a fun j hj =>
      hi ⟨j, hj⟩) μ m' (fun j => (hmp j).map_eq.trans (hH.eq_on_range j).symm)
      (fun i hi => hH.eq_dirac_off_range i fun j hj => hi ⟨j, hj⟩)
    unfold PairConstraint.gibbsLaw
    rw [← hmap, lintegral_map h.measurable_weightDensity hm, Measure.map_smul _ hm.aemeasurable]
    rw [show A'.weightDensity (fun τ => G (x τ)) = (fun τ => A.weightDensity G (x τ)) from funext hden]
    congr 1; ext B hB
    rw [Measure.map_apply hm hB, withDensity_apply _ (hm hB), withDensity_apply _ hB,
      setLIntegral_map hB h.measurable_weightDensity hm]
  · have hmass : A'.conditionalMass μ (fun τ => G (x τ)) j τ = A.conditionalMass m G (e j) (x τ) := by
      unfold PairConstraint.conditionalMass
      simp_rw [hs j τ]; exact (hmp j).lintegral_comp (hf j τ)
    unfold PairConstraint.singleSiteLaw; rw [hmass]; split_ifs
    · ext B hB; have hB' := (v j).symm.measurable hB
      rw [Measure.map_apply (v j).symm.measurable hB, Measure.smul_apply, Measure.smul_apply,
        withDensity_apply _ hB, withDensity_apply _ hB']
      congr 1; simp_rw [hs j τ]
      rw [← (hmp j).map_eq, setLIntegral_map hB' (hf j τ) (v j).measurable]
      suffices (v j) ⁻¹' ((v j).symm ⁻¹' B) = B by rw [this]
      ext s; simp
    · rw [Measure.map_dirac' (v j).symm.measurable, ← hv j]; simp
end Embedding
theorem singleSiteLaw_congr_measure {I : Type} [Fintype I] [DecidableEq I] {S : I → Type}
    [∀ i, MeasurableSpace (S i)] (A : PairConstraint S) {m m' : ∀ i, Measure (S i)} {i : I}
    (hi : m' i = m i) (G : (∀ i, S i) → ℝ) (σ : ∀ i, S i) : A.singleSiteLaw m' G i σ = A.singleSiteLaw m G i σ := by
  unfold PairConstraint.singleSiteLaw PairConstraint.conditionalMass; rw [hi]
section SingleSite
variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)] (A : PairConstraint S)
theorem singleSiteLaw_eq_dirac {m' : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ}
    (hd : Measurable (A.weightDensity G)) {i : I} (hi : m' i = Measure.dirac (A.vacant i)) (σ : ∀ i, S i) :
    A.singleSiteLaw m' G i σ = Measure.dirac (A.vacant i) := by
  have hf : Measurable fun s => A.weightDensity G (Function.update σ i s) := hd.comp (measurable_update _)
  unfold PairConstraint.singleSiteLaw PairConstraint.conditionalMass
  rw [hi, lintegral_dirac' _ hf, withDensity_congr_ae (ae_eq_dirac' hf), ← Function.const_def, withDensity_const]
  split_ifs with h
  · rw [smul_smul, ENNReal.inv_mul_cancel h.1.ne' h.2, one_smul]
  · rfl
theorem isActivityBounded_of_vacantOffRange {J : Type} {m m' : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ} {z : I → ℝ}
    (h : A.IsActivityBounded m G z) {e : J → I} (hH : A.IsVacantOffRange m m' e) :
    A.IsActivityBounded m' G z where
  measurableSet_admissible := h.measurableSet_admissible
  measurable := h.measurable
  pos_of_admissible := h.pos_of_admissible
  measurableSet_vacant := h.measurableSet_vacant
  measure_vacant i := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi; rw [hH.eq_on_range j]; exact h.measure_vacant _
    · rw [hH.eq_dirac_off_range i (fun j hj => hi ⟨j, hj⟩), Measure.dirac_apply' _ (h.measurableSet_vacant i)]
      simp
  activity_nonneg := h.activity_nonneg
  lintegral_compl_vacant_le i σ hσ := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi; rw [hH.eq_on_range j]; exact h.lintegral_compl_vacant_le _ σ hσ
    · classical
      simp [hH.eq_dirac_off_range i (fun j hj => hi ⟨j, hj⟩), restrict_dirac' (h.measurableSet_vacant i).compl]
theorem measureReal_le_add_of_vacancy {X : Type} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {a : X} (ha : MeasurableSet ({a} : Set X))
    {z : ℝ} (hP : P.real {a}ᶜ ≤ z) (hQ : Q.real {a}ᶜ ≤ z) (B : Set X) : P.real B ≤ Q.real B + z := by
  by_cases h : a ∈ B
  · have hQB : Q.real {a} ≤ Q.real B := measureReal_mono (Set.singleton_subset_iff.mpr h)
    linarith [probReal_compl_eq_one_sub (μ := Q) ha, (measureReal_le_one : P.real B ≤ 1)]
  · have hPB : P.real B ≤ P.real {a}ᶜ := measureReal_mono (fun x hx hxa => h ((Set.mem_singleton_iff.mp hxa) ▸ hx))
    linarith [(measureReal_nonneg : 0 ≤ Q.real B)]
theorem measureReal_le_dirac_add_compl {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {a : X} (ha : MeasurableSet ({a} : Set X)) (B : Set X) :
    ν.real B ≤ (Measure.dirac a).real B + ν.real {a}ᶜ :=
  measureReal_le_add_of_vacancy ν _ ha le_rfl
    (by rw [probReal_compl_eq_one_sub ha, measureReal_def, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
        simpa using (measureReal_nonneg : 0 ≤ ν.real {a}ᶜ)) B
theorem isAdmissible_update_vacant {σ : ∀ i, S i} (hσ : A.IsAdmissible σ) (i : I) :
    A.IsAdmissible (Function.update σ i (A.vacant i)) :=
  isAdmissible_update_vacant_of_isAdmissible_update (s := σ i) (by rwa [Function.update_eq_self])
noncomputable def occupiedRatio (m : ∀ i, Measure (S i)) (G : (∀ i, S i) → ℝ) (i : I) (σ : ∀ i, S i) (X : Set (S i)) :
    ℝ := (∫⁻ s in X, A.weightDensity G (Function.update σ i s) ∂m i).toReal / G (Function.update σ i (A.vacant i))
/-- Normalize all events by the vacant weight. Splitting off the atom in the
same formula for the event and the whole space gives the conditional law. -/
theorem singleSiteKernel_measureReal {m : ∀ i, Measure (S i)} [∀ i, SFinite (m i)] {G : (∀ i, S i) → ℝ} {z : I → ℝ}
    (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i} (hσ : A.IsAdmissible σ) {B : Set (S i)}
    (hB : MeasurableSet B) : (A.singleSiteKernel m h.measurable_weightDensity i σ).real B =
      ((open Classical in if A.vacant i ∈ B then 1 else 0) + occupiedRatio A m G i σ (B ∩ {A.vacant i}ᶜ)) /
        (1 + occupiedRatio A m G i σ {A.vacant i}ᶜ) := by
  have ha := isAdmissible_update_vacant A hσ i
  have hg := h.pos_of_admissible _ ha
  have atom (U : Set (S i)) : occupiedRatio A m G i σ U =
      (if A.vacant i ∈ U then 1 else 0) + occupiedRatio A m G i σ (U ∩ {A.vacant i}ᶜ) := by
    unfold occupiedRatio
    rw [← lintegral_inter_add_sdiff _ U (h.measurableSet_vacant i), Set.sdiff_eq,
      ENNReal.toReal_add (ne_top_of_le_ne_top (conditionalMass_ne_top h i σ) (setLIntegral_le_lintegral _ _))
        (ne_top_of_le_ne_top (conditionalMass_ne_top h i σ) (setLIntegral_le_lintegral _ _)), add_div]
    congr 1
    split_ifs with hu
    · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hu),
        lintegral_singleton' (measurable_weightDensity_update h i σ), h.measure_vacant i, mul_one,
        PairConstraint.weightDensity, if_pos ha, ENNReal.toReal_ofReal hg.le, div_self hg.ne']
    · simp [Set.inter_singleton_eq_empty.mpr hu]
  have norm := atom Set.univ; simp only [Set.mem_univ, if_true, Set.univ_inter] at norm
  change (A.singleSiteLaw m G i σ).real B = _
  rw [← atom, ← norm, occupiedRatio, occupiedRatio, div_div_div_cancel_right₀ hg.ne', singleSiteLaw_of_pos h i
    (conditionalMass_pos h i hσ), measureReal_def, Measure.smul_apply, withDensity_apply _ hB,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul, Measure.restrict_univ]
  rfl
theorem occupiedRatio_le {m : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ} {z : I → ℝ}
    (h : A.IsActivityBounded m G z) (i : I) {σ : ∀ i, S i} (hσ : A.IsAdmissible σ)
    {X : Set (S i)} (hX : X ⊆ {A.vacant i}ᶜ) : occupiedRatio A m G i σ X ≤ z i := by
  have ha := isAdmissible_update_vacant A hσ i
  have hg := h.pos_of_admissible _ ha
  have hm := (lintegral_mono_set hX).trans (h.lintegral_compl_vacant_le i σ hσ)
  conv_rhs at hm => rw [PairConstraint.weightDensity, if_pos ha, ← ENNReal.ofReal_mul (h.activity_nonneg i)]
  exact (div_le_iff₀ hg).mpr ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans
    (ENNReal.toReal_ofReal (mul_nonneg (h.activity_nonneg i) hg.le)).le)
theorem setLIntegral_ratio_le {m : ∀ i, Measure (S i)} {G₁ G₂ : (∀ i, S i) → ℝ} {z₁ z₂ : I → ℝ}
    (h₁ : A.IsActivityBounded m G₁ z₁) (h₂ : A.IsActivityBounded m G₂ z₂) (i : I) {σ σ' : ∀ i, S i}
    (hσ : A.IsAdmissible σ) (hσ' : A.IsAdmissible σ') {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : ∀ s, A.IsAdmissible (Function.update σ i s) ↔ A.IsAdmissible (Function.update σ' i s))
    (hr : ∀ s, A.IsAdmissible (Function.update σ i s) →
      u * G₁ (Function.update σ i s) * G₂ (Function.update σ' i (A.vacant i)) ≤
        v * (G₁ (Function.update σ i (A.vacant i)) * G₂ (Function.update σ' i s)))
    (X : Set (S i)) : u * occupiedRatio A m G₁ i σ X ≤ v * occupiedRatio A m G₂ i σ' X := by
  have hg₁ := h₁.pos_of_admissible _ (isAdmissible_update_vacant A hσ i)
  have hg₂ := h₂.pos_of_admissible _ (isAdmissible_update_vacant A hσ' i)
  unfold occupiedRatio
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hg₁ hg₂, mul_right_comm u, mul_right_comm v,
    ← ENNReal.toReal_ofReal (mul_nonneg hu hg₂.le), ← ENNReal.toReal_ofReal (mul_nonneg hv hg₁.le),
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (conditionalMass_ne_top h₂ i σ') (setLIntegral_le_lintegral X _))) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_; unfold PairConstraint.weightDensity
  by_cases hs : A.IsAdmissible (Function.update σ i s)
  · rw [if_pos hs, if_pos ((hc s).mp hs), ← ENNReal.ofReal_mul (mul_nonneg hu hg₂.le),
      ← ENNReal.ofReal_mul (mul_nonneg hv hg₁.le)]
    apply ENNReal.ofReal_le_ofReal; linarith only [hr s hs]
  · rw [if_neg hs, mul_zero]; exact bot_le
theorem singleSiteKernel_measureReal_le_of_add {m : ∀ i, Measure (S i)} [∀ i, SFinite (m i)]
    {G₁ G₂ : (∀ i, S i) → ℝ} {z₁ z₂ : I → ℝ}
    (h₁ : A.IsActivityBounded m G₁ z₁) (h₂ : A.IsActivityBounded m G₂ z₂) (i : I) {σ σ' : ∀ i, S i}
    (hσ : A.IsAdmissible σ) (hσ' : A.IsAdmissible σ') {d : ℝ} (hd : 0 ≤ d) {B : Set (S i)} (hB : MeasurableSet B)
    (hp : occupiedRatio A m G₁ i σ (B ∩ {A.vacant i}ᶜ) ≤ occupiedRatio A m G₂ i σ' (B ∩ {A.vacant i}ᶜ) + d)
    (hq : occupiedRatio A m G₂ i σ' {A.vacant i}ᶜ ≤ occupiedRatio A m G₁ i σ {A.vacant i}ᶜ + d) :
    (A.singleSiteKernel m h₁.measurable_weightDensity i σ).real B ≤
      (A.singleSiteKernel m h₂.measurable_weightDensity i σ').real B + 2 * d := by
  let x := (A.singleSiteKernel m h₁.measurable_weightDensity i σ).real B
  have h0 : 0 ≤ x := measureReal_nonneg
  have hx := singleSiteKernel_measureReal A h₁ i hσ hB
  have hp₁ := isProbabilityMeasure_singleSiteLaw h₁ i σ
  have h1 : x ≤ 1 := measureReal_le_one (μ := A.singleSiteLaw m G₁ i σ)
  have hq₁ : 0 ≤ occupiedRatio A m G₁ i σ {A.vacant i}ᶜ :=
    div_nonneg ENNReal.toReal_nonneg (h₁.pos_of_admissible _ (isAdmissible_update_vacant A hσ i)).le
  have hq₂ : 0 ≤ occupiedRatio A m G₂ i σ' {A.vacant i}ᶜ :=
    div_nonneg ENNReal.toReal_nonneg (h₂.pos_of_admissible _ (isAdmissible_update_vacant A hσ' i)).le
  change x = _ at hx; rw [eq_div_iff (by positivity)] at hx; change x ≤ _
  rw [singleSiteKernel_measureReal A h₂ i hσ' hB, div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  linarith only [hx, hp, mul_le_mul_of_nonneg_left hq h0, mul_le_mul_of_nonneg_right h1 hd, hd, mul_nonneg hd hq₂]
theorem singleSiteKernel_measureReal_le_of_ratio {m : ∀ i, Measure (S i)} [∀ i, SFinite (m i)]
    {G₁ G₂ : (∀ i, S i) → ℝ} {z₁ z₂ : I → ℝ}
    (h₁ : A.IsActivityBounded m G₁ z₁) (h₂ : A.IsActivityBounded m G₂ z₂) (i : I) {σ σ' : ∀ i, S i}
    (hσ : A.IsAdmissible σ) (hσ' : A.IsAdmissible σ') {E Z : ℝ} (hE : 1 ≤ E) (hz₁ : z₁ i ≤ Z) (hz₂ : z₂ i ≤ Z)
    (hc : ∀ s, A.IsAdmissible (Function.update σ i s) ↔ A.IsAdmissible (Function.update σ' i s))
    (hr : ∀ s, A.IsAdmissible (Function.update σ i s) →
      G₁ (Function.update σ i s) * G₂ (Function.update σ' i (A.vacant i)) ≤
        E * (G₁ (Function.update σ i (A.vacant i)) * G₂ (Function.update σ' i s)) ∧
      G₂ (Function.update σ' i s) * G₁ (Function.update σ i (A.vacant i)) ≤
        E * (G₂ (Function.update σ' i (A.vacant i)) * G₁ (Function.update σ i s)))
    {B : Set (S i)} (hB : MeasurableSet B) : (A.singleSiteKernel m h₁.measurable_weightDensity i σ).real B ≤
      (A.singleSiteKernel m h₂.measurable_weightDensity i σ').real B + 2 * (E - 1) * Z := by
  have hd := mul_nonneg (sub_nonneg.mpr hE) ((h₁.activity_nonneg i).trans hz₁)
  rw [mul_assoc]; refine singleSiteKernel_measureReal_le_of_add A h₁ h₂ i hσ hσ' hd hB ?_ ?_
  · have ha := setLIntegral_ratio_le A h₁ h₂ i hσ hσ' zero_le_one (zero_le_one.trans hE) hc
      (fun s hs => by rw [one_mul]; exact (hr s hs).1) (B ∩ {A.vacant i}ᶜ)
    linarith only [ha, mul_le_mul_of_nonneg_left ((occupiedRatio_le A h₂ i hσ'
      (Set.inter_subset_right (s := B))).trans hz₂) (sub_nonneg.mpr hE)]
  · have ha := setLIntegral_ratio_le A h₂ h₁ i hσ' hσ zero_le_one (zero_le_one.trans hE) (fun s => (hc s).symm)
      (fun s hs => by rw [one_mul]; exact (hr s ((hc s).mpr hs)).2) {A.vacant i}ᶜ
    linarith only [ha, mul_le_mul_of_nonneg_left ((occupiedRatio_le A h₁ i hσ subset_rfl).trans hz₁)
      (sub_nonneg.mpr hE)]
end SingleSite
end VacantSpin
section TotalVariation
variable {X : Type} [MeasurableSpace X]
theorem integrable_of_abs_le (m : Measure X) [IsFiniteMeasure m] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ s, |f s| ≤ C) : Integrable f m :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
theorem abs_integral_sub_integral_le (ν ν' : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν'] {f f' : X → ℝ}
    (hf : Measurable f) (hf' : Measurable f') {C : ℝ} (hC : ∀ s, |f s| ≤ C) (hC' : ∀ s, |f' s| ≤ C)
    {u t e : ℝ} (ht : 0 ≤ t) (s₀ : X) {E E' : Set X} (hνE : ∀ᵐ s ∂ν, s ∈ E)
    (hνE' : ∀ᵐ s ∂ν', s ∈ E') (h1 : ∀ s ∈ E, |f s - f s₀| ≤ t) (h2 : ∀ s ∈ E', |f' s - f' s₀| ≤ t)
    (h3 : |f s₀ - f' s₀| ≤ u) (h4 : ∀ s ∈ E, s ∈ E' → |f s - f' s| ≤ u)
    (hTV : ∀ B, MeasurableSet B → ν.real B ≤ ν'.real B + e) : |∫ s, f s ∂ν - ∫ s, f' s ∂ν'| ≤ u + 2 * e * t := by
  -- Split off the common mass before bounding the deviations from the reference value.
  obtain ⟨P, hP⟩ := exists_isHahnDecomposition ν' ν
  let m := ν'.restrict P + ν.restrict Pᶜ
  have lm : m ≤ ν := (add_le_add hP.le_on le_rfl).trans_eq (Measure.restrict_add_restrict_compl hP.measurableSet)
  have lm' : m ≤ ν' :=
    (add_le_add le_rfl hP.ge_on_compl).trans_eq (Measure.restrict_add_restrict_compl hP.measurableSet)
  have mass {μ : Measure X} [IsProbabilityMeasure μ] (hμ : m ≤ μ) : (μ - m).real Set.univ = 1 - m.real Set.univ := by
    rw [eq_sub_iff_add_eq, ← measureReal_add_apply, Measure.sub_add_cancel_of_le hμ, probReal_univ]
  have he : 1 - m.real Set.univ ≤ e := by
    unfold m
    rw [measureReal_add_apply, measureReal_restrict_apply_univ,
      measureReal_restrict_apply_univ, probReal_compl_eq_one_sub hP.measurableSet]
    linarith only [hTV P hP.measurableSet]
  have residual {μ : Measure X} [IsProbabilityMeasure μ] (hμ : m ≤ μ) {g : X → ℝ}
      (hg : Measurable g) (hb : ∀ s, |g s| ≤ C) (h : ∀ᵐ s ∂μ, |g s - g s₀| ≤ t) :
      |(∫ s, g s ∂μ) - (∫ s, g s ∂m) - (1 - m.real Set.univ) * g s₀| ≤ t * e := by
    have hi := integrable_of_abs_le (μ - m) hg hb
    have bound : ‖∫ s, (g s - g s₀) ∂(μ - m)‖ ≤ t * (μ - m).real Set.univ :=
      norm_integral_le_of_norm_le_const (h.filter_mono (ae_mono Measure.sub_le))
    rw [← Measure.sub_add_cancel_of_le hμ, integral_add_measure hi (integrable_of_abs_le m hg hb), add_sub_cancel_right]
    rw [integral_sub hi (integrable_const _), integral_const, smul_eq_mul, mass hμ, Real.norm_eq_abs] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left he ht)
  have bm : |(∫ s, f s ∂m) - (∫ s, f' s ∂m)| ≤ u * m.real Set.univ := by
    rw [← integral_sub (integrable_of_abs_le m hf hC) (integrable_of_abs_le m hf' hC'), ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const
      (((hνE.filter_mono (ae_mono lm)).and (hνE'.filter_mono (ae_mono lm'))).mono fun s hs => h4 s hs.1 hs.2)
  have bl := residual lm hf hC (hνE.mono h1)
  have br := residual lm' hf' hC' (hνE'.mono h2)
  have h0 : 0 ≤ 1 - m.real Set.univ := by rw [← mass lm]; exact measureReal_nonneg
  rw [abs_le] at bm bl br h3 ⊢
  constructor <;> linarith only [bm.1, bm.2, bl.1, bl.2, br.1, br.2,
    mul_le_mul_of_nonneg_left h3.1 h0, mul_le_mul_of_nonneg_left h3.2 h0]
end TotalVariation
variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)] {A : PairConstraint S}
def Controls (A : PairConstraint S) (ψ : ((∀ i, S i) → ℝ) → ℝ) (a : I → ℝ) : Prop :=
  ∀ (F : (∀ i, S i) → ℝ) (o : I → ℝ), Measurable F → (∃ C, ∀ σ, |F σ| ≤ C) →
    A.OscillationBound F o → |ψ F| ≤ ∑ i, a i * o i
theorem abs_sub_vacant_le_sum {F : (∀ i, S i) → ℝ} {o : I → ℝ} (ho : A.OscillationBound F o)
    {σ : ∀ i, S i} (hσ : A.IsAdmissible σ) : |F σ - F A.vacant| ≤ ∑ i, o i := by
  have key (T : Finset I) : A.IsAdmissible (fun i => if i ∈ T then A.vacant i else σ i) ∧
      |F σ - F (fun i => if i ∈ T then A.vacant i else σ i)| ≤ ∑ i ∈ T, o i := by
    induction T using Finset.induction_on with
    | empty => simpa using hσ
    | insert i T hi ih =>
      have h1 := VacantSpin.isAdmissible_update_vacant A ih.1 i
      refine (vacate_insert (A := A) σ i T).symm ▸ ⟨h1, ?_⟩; rw [Finset.sum_insert hi]
      have h2 := ho.2 i _ _ ih.1 h1 fun j hj => by rw [Function.update_of_ne hj]
      rw [add_comm]; exact (abs_sub_le _ _ _).trans (add_le_add ih.2 h2)
  simpa using (key Finset.univ).2
theorem controlsDifference_two {μ μ' : Measure (∀ i, S i)} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (ha : ∀ᵐ σ ∂μ, A.IsAdmissible σ) (ha' : ∀ᵐ σ ∂μ', A.IsAdmissible σ) :
    Controls A (fun F => ∫ σ, F σ ∂μ - ∫ σ, F σ ∂μ') fun _ => 2 := by
  intro F o hF ⟨C, hC⟩ ho; rw [← Finset.mul_sum]
  have h := abs_integral_sub_integral_le μ μ' hF hF hC hC (u := 0) (e := 1)
    (Finset.sum_nonneg fun i _ => ho.1 i) A.vacant (E := {σ | A.IsAdmissible σ})
    (E' := {σ | A.IsAdmissible σ}) ha ha'
    (fun _ h => abs_sub_vacant_le_sum ho h) (fun _ h => abs_sub_vacant_le_sum ho h) (by simp) (fun _ _ _ => by simp)
    (fun B _ => measureReal_le_one.trans (le_add_of_nonneg_left measureReal_nonneg))
  simpa only [zero_add, mul_one] using h
noncomputable def condMean (K : ∀ i, Kernel (∀ j, S j) (S i)) (i : I) (F : (∀ j, S j) → ℝ) (σ : ∀ j, S j) : ℝ :=
  ∫ s, F (Function.update σ i s) ∂(K i σ)
theorem measurable_condMean {K : ∀ i, Kernel (∀ j, S j) (S i)} (hK : ∀ i, IsMarkovKernel (K i))
    (i : I) {F : (∀ j, S j) → ℝ} (hF : Measurable F) : Measurable (condMean K i F) := by
  have := hK i
  exact (show Measurable fun p : (∀ j, S j) × S i => F (Function.update p.1 i p.2) from
    hF.comp measurable_update').stronglyMeasurable.integral_kernel_prod_right'.measurable
theorem abs_condMean_le {K : ∀ i, Kernel (∀ j, S j) (S i)} (hK : ∀ i, IsMarkovKernel (K i))
    (i : I) {F : (∀ j, S j) → ℝ} {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) (σ : ∀ j, S j) : |condMean K i F σ| ≤ C := by
  have := hK i
  have h := norm_integral_le_of_norm_le_const (μ := K i σ) (f := fun s => F (Function.update σ i s))
    (C := C) (Filter.Eventually.of_forall fun s => hC _)
  unfold condMean; simpa using h
theorem abs_condMean_sub_le {K K' : ∀ i, Kernel (∀ j, S j) (S i)} {μ μ' : Measure (∀ i, S i)}
    (hG : A.IsSpecification μ K) (hG' : A.IsSpecification μ' K') (i : I)
    {F : (∀ j, S j) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ σ, |F σ| ≤ C)
    {o : I → ℝ} (ho : A.OscillationBound F o) {σ σ' : ∀ j, S j}
    (hσ : A.IsAdmissible σ) (hσ' : A.IsAdmissible σ') {u e : ℝ}
    (hd : ∀ s, A.IsAdmissible (Function.update σ i s) → A.IsAdmissible (Function.update σ' i s) →
      |F (Function.update σ i s) - F (Function.update σ' i s)| ≤ u)
    (hTV : ∀ B, MeasurableSet B → (K i σ).real B ≤ (K' i σ').real B + e / 2) :
    |condMean K i F σ - condMean K' i F σ'| ≤ u + e * o i := by
  have := hG.isMarkovKernel i
  have := hG'.isMarkovKernel i
  have hf (τ : ∀ j, S j) : Measurable fun s => F (Function.update τ i s) := hF.comp (measurable_update τ)
  have hv (τ : ∀ j, S j) (hτ : A.IsAdmissible τ) (s : S i) (hs : A.IsAdmissible (Function.update τ i s)) :=
    ho.2 i _ _ hs (VacantSpin.isAdmissible_update_vacant A hτ i) fun k hk => by simp [Function.update_of_ne hk]
  have h := abs_integral_sub_integral_le (K i σ) (K' i σ') (hf σ) (hf σ')
    (fun s => hC _) (fun s => hC _) (ho.1 i) (A.vacant i)
    (E := {s | A.IsAdmissible (Function.update σ i s)}) (E' := {s | A.IsAdmissible (Function.update σ' i s)})
    (hG.ae_admissible_update i σ hσ) (hG'.ae_admissible_update i σ' hσ') (hv σ hσ) (hv σ' hσ')
    (hd _ (VacantSpin.isAdmissible_update_vacant A hσ i) (VacantSpin.isAdmissible_update_vacant A hσ' i)) hd hTV
  rwa [show 2 * (e / 2) = e by ring] at h
/-- Minimize the coefficient vector controlling a functional by coordinate oscillations.
One heat-bath update costs at most `b i` times the oscillation at that spin. -/
theorem control_of_updates {μ : Measure (∀ i, S i)} {K : ∀ i, Kernel (∀ j, S j) (S i)}
    (hG : A.IsSpecification μ K) {c : I → I → ℝ} {b w : I → ℝ}
    (hc0 : ∀ i j, 0 ≤ c i j) (hb0 : ∀ i, 0 ≤ b i) (hw0 : ∀ i, 0 < w i)
    (hc : ∀ i j, i ≠ j → ∀ σ σ', A.IsAdmissible σ → A.IsAdmissible σ' → (∀ k, k ≠ j → σ k = σ' k) →
      ∀ B, MeasurableSet B → (K i σ).real B ≤ (K i σ').real B + c i j / 2)
    (hcol : ∀ j, ∑ i, w i * c i j ≤ w j / 2)
    {ψ : ((∀ i, S i) → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hinit : Controls A ψ fun _ => M)
    (hstep : ∀ i F, Measurable F → ∀ {C : ℝ}, (∀ σ, |F σ| ≤ C) →
      ∀ {o}, A.OscillationBound F o → |ψ F - ψ (condMean K i F)| ≤ b i * o i) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, w i * a i ≤ 2 * ∑ i, w i * b i ∧ Controls A ψ a := by
  have hclosed : IsClosed {a : I → ℝ | Controls A ψ a} := by
    simp only [Controls, Set.setOf_forall]
    refine isClosed_iInter fun F => isClosed_iInter fun o => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by fun_prop)
  let 𝒮 : Set (I → ℝ) := Set.Icc 0 (fun _ => M) ∩ {a | Controls A ψ a}
  have hK : IsCompact 𝒮 := isCompact_Icc.inter_right hclosed
  have hne : 𝒮.Nonempty := ⟨fun _ => M, ⟨fun _ => hM, le_rfl⟩, hinit⟩
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne (f := fun a : I → ℝ => ∑ i, w i * a i) (by fun_prop)
  have ha0 (i) : 0 ≤ a i := ha.1.1 i
  -- Updating one coordinate using its conditional mean preserves the comparison.
  have update (i : I) : Controls A ψ
      (Function.update a i (∑ j ∈ Finset.univ.erase i, c i j * a j + b i)) := by
    intro F o hF ⟨C, hC⟩ ho
    have hosc : A.OscillationBound (condMean K i F) (fun j => if j = i then 0 else o j + c i j * o i) := by
      refine ⟨fun j => ?_, fun j σ σ' hσ hσ' hd => ?_⟩
      · exact ite_nonneg le_rfl (add_nonneg (ho.1 j) (mul_nonneg (hc0 _ _) (ho.1 i)))
      · beta_reduce
        rcases (open Classical in Decidable.em (j = i)) with rfl | hj
        · rw [if_pos rfl]
          have e : Function.update σ j (σ' j) = σ' := Function.update_eq_iff.mpr ⟨rfl, hd⟩
          have hu (s) : Function.update σ j s = Function.update σ' j s := by rw [← e, Function.update_idem]
          simp only [condMean, hu, ((hG.update_eq j σ (σ' j)).symm.trans (congrArg (K j) e)), sub_self, abs_zero, le_refl]
        · rw [if_neg hj]
          refine abs_condMean_sub_le hG hG i hF hC ho hσ hσ' ?_ (hc i j (Ne.symm hj) σ σ' hσ hσ' hd)
          refine @fun s hs hs' => ho.2 j _ _ hs hs' fun k hk => ?_
          by_cases hki : k = i
          · subst k; simp
          · simp [Function.update_of_ne hki, hd k hk]
    have hmeas := measurable_condMean hG.isMarkovKernel i hF
    have hfirst := ha.2 (condMean K i F) _ hmeas ⟨C, abs_condMean_le hG.isMarkovKernel i hC⟩ hosc
    have hsecond := hstep i F hF hC ho
    have hterm : ∑ j ∈ Finset.univ.erase i, a j * (if j = i then 0 else o j + c i j * o i) =
        ∑ j ∈ Finset.univ.erase i, Function.update a i (∑ k ∈ Finset.univ.erase i, c i k * a k + b i) j * o j +
          (∑ j ∈ Finset.univ.erase i, c i j * a j) * o i := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [if_neg (Finset.ne_of_mem_erase hj), Function.update_of_ne (Finset.ne_of_mem_erase hj)]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl, mul_zero, zero_add, hterm] at hfirst
    have hinc := sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hsecond)
    exact (hinc.trans (add_le_add le_rfl hfirst)).trans_eq (by ring)
  have hle (i) : a i ≤ ∑ j ∈ Finset.univ.erase i, c i j * a j + b i := by
    by_contra hcon; push_neg at hcon
    set v := ∑ j ∈ Finset.univ.erase i, c i j * a j + b i
    have hv0 : 0 ≤ v := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hc0 _ _) (ha0 j)) (hb0 i)
    have hdec : Function.update a i v ≤ a := update_le_self_iff.mpr hcon.le
    have hmem : Function.update a i v ∈ 𝒮 := ⟨⟨le_update_iff.mpr ⟨hv0, fun k _ => ha0 k⟩, hdec.trans ha.1.2⟩, update i⟩
    apply not_lt_of_ge (show ∑ k, w k * a k ≤ ∑ k, w k * Function.update a i v k from hmin hmem)
    exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hdec k) (hw0 k).le)
      ⟨i, Finset.mem_univ i, by rw [Function.update_self]; exact mul_lt_mul_of_pos_left hcon (hw0 i)⟩
  refine ⟨a, ha0, ?_, fun F o hF hbd ho => ha.2 F o hF hbd ho⟩
  have h1 : ∑ i, w i * a i ≤ ∑ i, w i * (∑ j, c i j * a j) + ∑ i, w i * b i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
    have h2 : ∑ j ∈ Finset.univ.erase i, c i j * a j ≤ ∑ j, c i j * a j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => mul_nonneg (hc0 _ _) (ha0 j)
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hle i).trans (add_le_add_left h2 _)) (hw0 i).le
  suffices h2 : ∑ i, w i * (∑ j, c i j * a j) ≤ (∑ j, w j * a j) / 2 by linarith
  · calc ∑ i, w i * (∑ j, c i j * a j) = ∑ j, (∑ i, w i * c i j) * a j := by
          simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j, w j / 2 * a j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (ha0 j)
      _ = (∑ j, w j * a j) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring

theorem comparisonStatement_holds : ComparisonStatement := by
  intro I _ _ S _ A μ μ' _ _ K K' c b w _ hG hG' hc0 hb0 hw0 hc hb hcol
  refine control_of_updates hG hc0 hb0 hw0 hc hcol (by norm_num : (0 : ℝ) ≤ 2)
    (controlsDifference_two hG.ae_admissible hG'.ae_admissible) (@fun i F hF C hC o ho => ?_)
  have hmeas := measurable_condMean hG.isMarkovKernel i hF
  have hmeas' := measurable_condMean hG'.isMarkovKernel i hF
  have hbd := abs_condMean_le hG.isMarkovKernel i hC
  have hbd' := abs_condMean_le hG'.isMarkovKernel i hC
  have h1 : ∫ σ, F σ ∂μ = ∫ σ, condMean K i F σ ∂μ := hG.integral_eq i F hF ⟨C, hC⟩
  have h2 : ∫ σ, F σ ∂μ' = ∫ σ, condMean K' i F σ ∂μ' := hG'.integral_eq i F hF ⟨C, hC⟩
  rw [h1, h2, sub_sub_sub_cancel_left]
  rw [← integral_sub (integrable_of_abs_le μ' hmeas hbd) (integrable_of_abs_le μ' hmeas' hbd'), ← Real.norm_eq_abs]
  have h3 := norm_integral_le_of_norm_le_const (μ := μ') (f := fun σ => condMean K i F σ - condMean K' i F σ)
    (C := b i * o i) (hG'.ae_admissible.mono fun σ hσ => ?_)
  · simpa using h3
  · rw [Real.norm_eq_abs]
    simpa only [zero_add] using abs_condMean_sub_le hG hG' i hF hC ho hσ hσ
      (u := 0) (fun _ _ _ => by simp) (hb i σ hσ)
variable {m : ∀ i, Measure (S i)} {G : (∀ i, S i) → ℝ} {z : I → ℝ}
theorem exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp t ≤ 1 + 2 * t := by
  have := Real.abs_exp_sub_one_sub_id_le (x := t) (by rw [abs_of_nonneg ht0]; exact ht1)
  nlinarith [(abs_le.mp this).2]
namespace ActivityInfluence
theorem isAdmissible_update_of_allCompatible {i j : I} (hij : i ≠ j) (hfar : A.AllCompatible i j)
    {σ σ' : ∀ i, S i} {s : S i} (hσ' : A.IsAdmissible σ') (hd : ∀ k, k ≠ j → σ k = σ' k)
    (hs : A.IsAdmissible (Function.update σ i s)) : A.IsAdmissible (Function.update σ' i s) := by
  refine isAdmissible_change_spin (s := σ' i) (t := s) (by rwa [Function.update_eq_self]) fun l hil => ?_
  by_cases hl : l = j
  · subst l; exact hfar _ _
  simpa only [Function.update_self, Function.update_of_ne hil.symm, hd l hl] using hs i l hil
end ActivityInfluence
open ActivityInfluence in
theorem kernel_change_le [∀ i, SigmaFinite (m i)] (hcl : ActivityConditionalLawsStatement)
    (h : A.IsActivityBounded m G z) (i j : I) (hij : i ≠ j) (T : ℝ)
    (hfar : T < 1 → A.AllCompatible i j ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ A.DoubleRatioBound G i j t)
    (σ σ' : ∀ i, S i) (hσ : A.IsAdmissible σ) (hσ' : A.IsAdmissible σ') (hd : ∀ k, k ≠ j → σ k = σ' k)
    (B : Set (S i)) (hB : MeasurableSet B) : (A.singleSiteKernel m h.measurable_weightDensity i σ).real B ≤
      (A.singleSiteKernel m h.measurable_weightDensity i σ').real B + 8 * z i * T / 2 := by
  have hz := h.activity_nonneg i
  by_cases ht : 1 ≤ T
  · obtain ⟨-, hGb, hi, -⟩ := hcl I S A m G z h; have := hGb.isMarkovKernel i
    exact (VacantSpin.measureReal_le_add_of_vacancy _ _ (h.measurableSet_vacant i)
      (hi i σ hσ) (hi i σ' hσ') B).trans (add_le_add le_rfl (by nlinarith))
  obtain ⟨hcompat, t, ht0, htT, hr⟩ := hfar (not_le.mp ht); have ht1' := htT.trans (not_le.mp ht).le
  have hd' : ∀ k, k ≠ j → σ' k = σ k := fun k hk => (hd k hk).symm
  have hc (s) : A.IsAdmissible (Function.update σ i s) ↔ A.IsAdmissible (Function.update σ' i s) :=
    ⟨isAdmissible_update_of_allCompatible hij hcompat hσ' hd, isAdmissible_update_of_allCompatible hij hcompat hσ hd'⟩
  refine (VacantSpin.singleSiteKernel_measureReal_le_of_ratio A h h i hσ hσ'
    (Real.one_le_exp ht0) le_rfl le_rfl hc ?_ hB).trans (add_le_add le_rfl ?_)
  · intro s hs; have hs' := (hc s).mp hs
    constructor
    · rw [mul_comm (G (Function.update σ i (A.vacant i)))]; exact hr σ σ' s hs hs' hd
    · rw [mul_comm (G (Function.update σ' i (A.vacant i)))]; exact hr σ' σ s hs' hs hd'
  · linarith only [mul_le_mul_of_nonneg_right (exp_le_one_add_two_mul ht0 ht1') hz, mul_le_mul_of_nonneg_right htT hz]
end YangMills.Construction.Dobrushin
end
