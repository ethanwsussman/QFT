import YangMills.Expansion.Observables.ManyLevelsOfSeveralSupportsProof
import YangMills.Polymers.Contours.MarkedIntegralsAreTheGasProof
import YangMills.Response.Observables.TiltOfALawOfSpinsProof
noncomputable section
namespace YangMills.Construction.FreeEnergies
open MeasureTheory
open scoped Classical
section
open ResponseInTheExpansion StepSettings StepGas TorusLumps TorusFields WeightedResponses Dobrushin BlockPlaces
variable {R : StepSetup} {n : ℕ} [NeZero n] (A : ResponseSetup R) (G : GasGround R n)
variable {A G}
theorem spinLabelScore_nonneg {s : R.labels.Ω → ℝ} (hs : ∀ w, 0 ≤ s w) (i : G.GasSpin)
    (y : TorusSite (n * R.params.side)) (v : G.SpinValue i) : 0 ≤ spinLabelScore s G i y v := by
  rcases v with u | w
  · simp [spinLabelScore]
  · simp only [spinLabelScore, Sum.elim_inr]; split_ifs
    · exact hs _
    · exact le_rfl
theorem measurable_spinLabelScore {s : R.labels.Ω → ℝ} (hb : Measurable s) (i : G.GasSpin)
    (y : TorusSite (n * R.params.side)) : Measurable (spinLabelScore s G i y) := by
  unfold spinLabelScore; refine Measurable.sumElim measurable_const ?_
  by_cases h : y ∈ i.1.2
  · simp only [h, dite_true]
    have h1 : Measurable fun w : G.SpinState i => (w.1 : SupportState i.1).2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_subtype_coe)
    exact hb.comp ((measurable_pi_apply _).comp h1)
  · simp only [h, dite_false]; exact measurable_const
/-- Each site reads either the recorded label or one occupied spin. -/
theorem siteScore_cases (A : ResponseSetup R) (G : GasGround R n) (σ : G.Config) (y : TorusSite (n * R.params.side)) :
    let s := siteScore A.score (configSetting G σ).support (configSetting G σ).labelling y
    (y ∉ (G.familyOf σ).sites ∧ s = recordedSiteScore A G y) ∨
    ∃ i : G.GasSpin, y ∈ i.1.2 ∧ σ i ≠ G.pairConstraint.vacant i ∧ s = spinLabelScore A.score G i y (σ i) := by
  intro s; by_cases hg : y ∈ (G.familyOf σ).sites
  · obtain ⟨i, v, hi, hv, hlabel⟩ := G.exists_spinLabel_eq_labelAt hg
    refine Or.inr ⟨i, hi, by rw [hv]; exact Sum.inr_ne_inl, ?_⟩
    have hy : y ∈ (configSetting G σ).support := Finset.mem_union_right _ hg
    have hl : (configSetting G σ).labelling ⟨y, hy⟩ = (G.familyOf σ).labelAt hg := dif_pos hg
    unfold s siteScore; rw [dif_pos hy, hl, hv, hlabel]; simp [spinLabelScore, hi]
  refine Or.inl ⟨hg, ?_⟩; unfold s recordedSiteScore siteScore
  by_cases hm : y ∈ G.recordedSites
  · have hy : y ∈ (configSetting G σ).support := Finset.mem_union_left _ hm
    have hlabel : (configSetting G σ).labelling ⟨y, hy⟩ = G.recordedLabel ⟨y, hm⟩ := dif_neg hg
    rw [dif_pos hy, dif_pos hm, hlabel]
  · have hy : y ∉ (configSetting G σ).support := fun h => (Finset.mem_union.mp h).elim hm hg
    rw [dif_neg hy, dif_neg hm]
theorem sum_recordedSiteScore_le_parentBlocks (hs : ∀ w, 0 ≤ A.score w) (h₁ : 0 ≤ A.responseParams.s₁)
    (S : Finset (TorusSite (n * R.params.side))) :
    ∑ y ∈ S, recordedSiteScore A G y ≤ ∑ Y ∈ parentBlocks S, coarseSiteScore A G.state Y := by
  have hsub : S ⊆ sitesInBlocks R.params.side (parentBlocks S) :=
    fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hy⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (f := recordedSiteScore A G)
    (fun _ _ _ => siteScore_nonneg_of_nonneg hs _ _ _)).trans ?_
  rw [← sum_sitesInBlocks_fibres]; refine Finset.sum_le_sum fun Y _ => ?_
  rw [coarseSiteScore, coarseScore_eq_block]
  exact le_add_of_nonneg_left (by split <;> first | exact h₁ | exact le_rfl)
variable (hP : MeanOfProductStatement) {z : G.GasSpin → ℝ}
    (hW : G.pairConstraint.IsActivityBounded (G.referenceMeasure ∅) G.weight z) (g : ∀ i, G.SpinValue i → ℝ)
    (e : G.GasSpin → ℝ) (hm : ∀ i, Measurable (g i)) (h1 : ∀ i s, 1 ≤ g i s)
    (ha : ∀ i, g i (G.pairConstraint.vacant i) = 1) (he : ∀ i, 0 ≤ e i)
    (hx : G.pairConstraint.HasSmallExcess (G.referenceMeasure ∅) G.weight g e)
include hP z hW g e hm h1 ha he hx
theorem lintegral_le_mul_prod {H : G.Config → ℝ} {c : ℝ} (hc : 0 ≤ c) (hH : ∀ᵐ σ ∂(G.gibbsLaw ∅),
    H σ ≤ c * ∏ i, g i (σ i)) : ∫⁻ σ, ENNReal.ofReal (H σ) ∂(G.gibbsLaw ∅) ≤ ENNReal.ofReal (c * ∏ i, (1 + e i)) := by
  have key := hP G.GasSpin G.SpinValue G.pairConstraint (G.referenceMeasure ∅) G.weight z hW g e hm h1 ha he hx
  have e2 : ∫⁻ σ, ENNReal.ofReal (H σ) ∂(G.pairConstraint.gibbsLaw (G.referenceMeasure ∅) G.weight) ≤
      ∫⁻ σ, ENNReal.ofReal c * ∏ i, ENNReal.ofReal (g i (σ i))
        ∂(G.pairConstraint.gibbsLaw (G.referenceMeasure ∅) G.weight) := lintegral_mono_ae (hH.mono fun σ hσ => by
    have hg0 : ∀ i ∈ Finset.univ, 0 ≤ g i (σ i) := fun i _ => le_trans zero_le_one (h1 i _)
    rw [← ENNReal.ofReal_prod_of_nonneg hg0, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal hσ)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at e2
  have e3 : ENNReal.ofReal c * ∫⁻ σ, ∏ i, ENNReal.ofReal (g i (σ i))
        ∂(G.pairConstraint.gibbsLaw (G.referenceMeasure ∅) G.weight) ≤
      ENNReal.ofReal c * ENNReal.ofReal (∏ i, (1 + e i)) := by gcongr
  rw [← ENNReal.ofReal_mul hc] at e3; exact e2.trans e3
end

open Dobrushin
open StepGas StepSettings RenormalizationStepParameters TorusLumps TorusFields WeightedResponses ResponseInTheExpansion BlockAverages
  ClusterExpansionOfAStep
variable {R : StepSetup} {n : ℕ} [NeZero n] {A : ResponseSetup R} {G : GasGround R n}
private theorem mem_sites_familyOf_of_spin_eq_inr {σ : G.Config} {i : G.GasSpin} {w : G.SpinState i}
    (hv : σ i = Sum.inr w) {y : TorusSite (n * R.params.side)} (hy : y ∈ i.1.2) : y ∈ (G.familyOf σ).sites := by
  unfold GasFamily.sites; refine Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hy⟩
  unfold GasFamily.Occupies GasGround.familyOf
  rw [dif_pos i.2, show σ ⟨i.1, i.2⟩ = Sum.inr w from hv]; rfl
theorem sum_spinLabelScore_eq_single {σ : G.Config} (ha : G.pairConstraint.IsAdmissible σ)
    {i : G.GasSpin} {y : TorusSite (n * R.params.side)} (hy : y ∈ i.1.2) (hi : σ i ≠ G.pairConstraint.vacant i) :
    ∑ j, spinLabelScore A.score G j y (σ j) = spinLabelScore A.score G i y (σ i) := by
  refine Fintype.sum_eq_single i fun j hj => ?_
  rcases ha i j hj.symm with h | h | h
  · exact absurd h hi
  · rw [h] <;> rfl
  · have hyj : y ∉ j.1.2 := fun hj' => by
      have := h y (Finset.mem_union_right _ hy) y (Finset.mem_union_right _ hj'); simp [supDist_self] at this
    cases σ j <;> simp [spinLabelScore, hyj]
theorem siteScore_configSetting_eq {σ : G.Config} (ha : G.pairConstraint.IsAdmissible σ)
    (y : TorusSite (n * R.params.side)) : siteScore A.score (configSetting G σ).support
    (configSetting G σ).labelling y = recordedSiteScore A G y + ∑ i, spinLabelScore A.score G i y (σ i) := by
  rcases siteScore_cases A G σ y with ⟨hg, he⟩ | ⟨i, hyi, hi, he⟩
  · suffices hzero : ∑ i, spinLabelScore A.score G i y (σ i) = 0 by rw [he, hzero, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_; rcases hvj : σ j with u | wj
    · rfl
    · have hyj : y ∉ j.1.2 := fun hy => hg (mem_sites_familyOf_of_spin_eq_inr hvj hy); simp [spinLabelScore, hyj]
  · rw [he, recordedSiteScore, siteScore, dif_neg (FamilyZones.not_mem_recordedSites_of_mem_sites i hyi),
      sum_spinLabelScore_eq_single ha hyi hi, zero_add]
private theorem meanSiteScore_nonneg' {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) {m : ℕ} [NeZero m]
    (S Y : Finset (TorusSite m)) (ω : Y → Ω) : 0 ≤ meanSiteScore s S Y ω :=
  zero_le_one.trans (_root_.YangMills.Construction.ResponseInTheExpansion.one_le_meanSiteScore_of_nonneg hs S Y ω)
/-- Exponentiate the total of the label averages for a single spin. -/
def spinFactor (A : ResponseSetup R) (G : GasGround R n) {ι : Type} (I : Finset ι)
    (B : ι → Finset (TorusSite (n * R.params.side))) (i : G.GasSpin) (v : G.SpinValue i) : ℝ :=
  Real.exp (∑ j ∈ I, ((B j).card : ℝ)⁻¹ * ∑ y ∈ B j, spinLabelScore A.score G i y v)
def recordedMean (A : ResponseSetup R) (G : GasGround R n) (S : Finset (TorusSite (n * R.params.side))) : ℝ :=
  1 + (S.card : ℝ)⁻¹ * ∑ y ∈ S, recordedSiteScore A G y
theorem one_le_recordedMean (hs : ∀ w, 0 ≤ A.score w) (S : Finset (TorusSite (n * R.params.side))) :
    1 ≤ recordedMean A G S := one_le_meanSiteScore_of_nonneg hs S G.recordedSites G.recordedLabel
theorem spinMean_nonneg (hs : ∀ w, 0 ≤ A.score w) (i : G.GasSpin) (v : G.SpinValue i)
    (S : Finset (TorusSite (n * R.params.side))) : 0 ≤ (S.card : ℝ)⁻¹ * ∑ y ∈ S, spinLabelScore A.score G i y v :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ => spinLabelScore_nonneg hs i y v)
theorem prod_gasMeanSiteScore_le {ι : Type} (hs : ∀ w, 0 ≤ A.score w) (I : Finset ι)
    (B : ι → Finset (TorusSite (n * R.params.side))) {σ : G.Config} (ha : G.pairConstraint.IsAdmissible σ) :
    ∏ j ∈ I, gasMeanSiteScore A G (B j) σ ≤ (∏ j ∈ I, recordedMean A G (B j)) * ∏ i, spinFactor A G I B i (σ i) := by
  unfold spinFactor; rw [← Real.exp_sum, Finset.sum_comm, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ => meanSiteScore_nonneg' hs _ _ _) fun j _ => ?_
  let t := ∑ i, ((B j).card : ℝ)⁻¹ * ∑ y ∈ B j, spinLabelScore A.score G i y (σ i)
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => spinMean_nonneg hs i (σ i) (B j)
  have hr := one_le_recordedMean (G := G) hs (B j)
  have he : gasMeanSiteScore A G (B j) σ = recordedMean A G (B j) + t := by
    unfold gasMeanSiteScore meanSiteScore recordedMean t
    rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ), add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    simp only [siteScore_configSetting_eq ha]
  rw [he]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (zero_le_one.trans hr))
  rw [mul_add, mul_one, add_comm]; exact add_le_add (le_mul_of_one_le_left ht hr) le_rfl
theorem sum_spinLabelScore_le_spinScore (hs : ∀ w, 0 ≤ A.score w) (i : G.GasSpin) (v : G.SpinValue i)
    (S : Finset (TorusSite (n * R.params.side))) : ∑ y ∈ S, spinLabelScore A.score G i y v ≤ spinScore A i v := by
  rcases v with u | w
  · simp [spinLabelScore, WeightedResponses.spinScore]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun y _ _ => spinLabelScore_nonneg hs i y (Sum.inr w))) ?_
    rw [← Finset.sum_subset (Finset.subset_univ i.1.2) (fun y _ hy => by simp [spinLabelScore, hy])]
    rw [← Finset.sum_coe_sort]; show _ ≤ ∑ z : i.1.2, A.score (w.1.2.1 z)
    exact Finset.sum_le_sum fun z _ => by simp [spinLabelScore]
def meetWeight {ι : Type} (B : ι → Finset (TorusSite (n * R.params.side))) (i : G.GasSpin) (j : ι) : ℝ :=
  ((B j).card : ℝ)⁻¹ * ∑ y ∈ B j, if y ∈ i.1.2 then (1 : ℝ) else 0
theorem meetWeight_nonneg {ι : Type} (B : ι → Finset (TorusSite (n * R.params.side))) (i : G.GasSpin) (j : ι) :
    0 ≤ meetWeight B i j := by
  unfold meetWeight
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
private def meetNumber {ι : Type} (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side))) (i : G.GasSpin) : ℝ :=
  ∑ j ∈ I, meetWeight B i j
private theorem meetNumber_nonneg {ι : Type} (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side)))
    (i : G.GasSpin) : 0 ≤ meetNumber I B i := Finset.sum_nonneg fun j _ => meetWeight_nonneg B i j
private theorem spinFactor_sub_one_le {ι : Type} (hs : ∀ w, 0 ≤ A.score w) (I : Finset ι) (B : ι → Finset
    (TorusSite (n * R.params.side))) (hD : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (B j) (B k)) (i : G.GasSpin)
    (v : G.SpinValue i) : spinFactor A G I B i v - 1 ≤ meetNumber I B i * Real.exp (spinScore A i v) := by
  let S := fun j => ∑ y ∈ B j, spinLabelScore A.score G i y v
  have hS j : 0 ≤ S j := Finset.sum_nonneg fun y _ => spinLabelScore_nonneg hs i y v
  have hsum : ∑ j ∈ I, S j ≤ spinScore A i v := by
    unfold S; rw [← Finset.sum_biUnion (fun j hj k hk hjk => hD j hj k hk hjk)]
    exact sum_spinLabelScore_le_spinScore hs i v _
  -- Each nonzero average has coefficient at most the total covered fraction.
  let a := min 1 (meetNumber I B i)
  have ha : 0 ≤ a := le_min zero_le_one (meetNumber_nonneg I B i)
  have h1 : a ≤ 1 := min_le_left _ _
  have hs' : ∑ j ∈ I, ((B j).card : ℝ)⁻¹ * S j ≤ a * spinScore A i v := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum ha); rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_; by_cases h : (B j ∩ i.1.2).Nonempty
    · obtain ⟨z, hz⟩ := h; obtain ⟨hzB, hzi⟩ := Finset.mem_inter.mp hz
      refine mul_le_mul_of_nonneg_right (le_min ?_ ?_) (hS j)
      · exact inv_le_one_of_one_le₀ (by exact_mod_cast Finset.card_pos.mpr ⟨z, hzB⟩)
      · refine le_trans ?_ (Finset.single_le_sum (fun k _ => meetWeight_nonneg B i k) hj)
        unfold meetWeight; refine le_mul_of_one_le_right (by positivity) ?_
        simpa only [if_pos hzi] using Finset.single_le_sum
          (f := fun y => if y ∈ i.1.2 then (1 : ℝ) else 0) (fun _ _ => by split_ifs <;> norm_num) hzB
    · have hz : S j = 0 := Finset.sum_eq_zero fun y hy => by
        have hno : y ∉ i.1.2 := fun h' => h ⟨y, Finset.mem_inter.mpr ⟨hy, h'⟩⟩
        rcases v with _ | w <;> simp [spinLabelScore, hno]
      simp [hz]
  have hc := convexOn_exp.2 (Set.mem_univ (spinScore A i v)) (Set.mem_univ 0) ha (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  refine sub_le_iff_le_add.mpr ((Real.exp_le_exp.mpr hs').trans (hc.trans ?_))
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le) (sub_le_self _ ha)
theorem hasSmallExcess_of_score_majorant (F : ∀ i, G.SpinValue i → ℝ) (cost z : G.GasSpin → ℝ)
    (hc : ∀ i, 0 ≤ cost i) (hmajor : ∀ i v, F i v - 1 ≤ cost i * Real.exp (spinScore A i v))
    (hpaid : ResponseInTheExpansion.SpinScoreIntegralBound A G z) : G.pairConstraint.HasSmallExcess
    (G.referenceMeasure ∅) G.weight F fun i => cost i * z i := by
  intro i σ hσ; have hC := hc i
  calc _ ≤ ENNReal.ofReal (cost i) * (ENNReal.ofReal (z i) *
          G.pairConstraint.weightDensity G.weight (Function.update σ i (G.pairConstraint.vacant i))) := by
        apply ResponseInTheExpansion.SpinScoreIntegralBound.lintegral_le hpaid i hσ; intro s
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC]; gcongr
        exact hmajor i s
    _ = _ := by rw [ENNReal.ofReal_mul hC, mul_assoc]
theorem recordedMean_le_meanSiteScore (hs : ∀ w, 0 ≤ A.score w) (h₁ : 0 ≤ A.responseParams.s₁)
    (S : Finset (TorusSite (n * R.params.side))) (hS : S.Nonempty) : recordedMean A G S ≤
      meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score) (parentBlocks S) G.state.1 G.state.2 := by
  have h1 := sum_recordedSiteScore_le_parentBlocks (G := G) hs h₁ S
  have h2 : 0 ≤ ∑ y ∈ S, recordedSiteScore A G y := Finset.sum_nonneg fun y _ => siteScore_nonneg_of_nonneg hs _ _ _
  have hc : 0 < (parentBlocks (R := R) S).card := Finset.card_pos.mpr (hS.image _)
  have hle : ((parentBlocks (R := R) S).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
  have h3 : (S.card : ℝ)⁻¹ ≤ ((parentBlocks (R := R) S).card : ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hc) hle
  exact add_le_add le_rfl (mul_le_mul h3 h1 h2 (inv_nonneg.mpr (Nat.cast_nonneg _)))
theorem measurable_spinScore (hb : Measurable A.score)
    (S : Finset (TorusSite (n * R.params.side))) : Measurable (ResponseInTheExpansion.spinScore A G S) := by
  unfold ResponseInTheExpansion.spinScore
  refine measurable_const.add (Measurable.const_mul (Finset.measurable_fun_sum _ fun y _ => ?_) _)
  exact measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_spinLabelScore hb i y).comp (measurable_pi_apply i))
theorem gasMeanSiteScore_eq_spinScore {σ : G.Config} (ha : G.pairConstraint.IsAdmissible σ) (S : Finset
    (TorusSite (n * R.params.side))) : gasMeanSiteScore A G S σ = ResponseInTheExpansion.spinScore A G S σ := by
  simp only [gasMeanSiteScore, meanSiteScore, ResponseInTheExpansion.spinScore, siteScore_configSetting_eq ha]
theorem sum_meetWeight_spinActivity_le {ι : Type} {c : ℝ} (hC : TorusLumps.ClusterSumBound)
    (hfit : R.params.Admissible) (hc : 0 < c) (hfl : R.params.RangeFloor c) (hx : R.params.y₁ ≤ R.coupling)
    (B : ι → Finset (TorusSite (n * R.params.side))) (j : ι) (hBj : (B j).Nonempty) :
    ∑ i : G.GasSpin, meetWeight B i j * G.spinActivity c i ≤ Real.exp (-(8 * c * R.coupling)) := by
  let b := Real.exp (-(8 * c * R.coupling))
  have hhit (z : TorusSite (n * R.params.side)) :
      ∑ i : G.GasSpin, (if z ∈ i.1.2 then G.spinActivity c i else 0) ≤ b := by
    rw [← Finset.sum_filter]; let I := Finset.univ.filter fun i : G.GasSpin => z ∈ i.1.2
    have eq : I.filter (fun i => parentBlock R.params.side z ∈ i.1.core) = I :=
      Finset.filter_true_of_mem fun _ hi => GasSupport.parentBlock_mem_core_of_mem_sites (Finset.mem_filter.mp hi).2
    have h := gasSumAtBlock_le hC G I hfit hc hfl hx (parentBlock R.params.side z); rw [eq] at h
    exact le_trans (Finset.sum_le_sum fun i _ => spinActivity_le_weight G c hfit i) h
  have hpos : (0 : ℝ) < (B j).card := by exact_mod_cast Finset.card_pos.mpr hBj
  calc
    _ = ∑ i : G.GasSpin, ((B j).card : ℝ)⁻¹ * ∑ z ∈ B j, (if z ∈ i.1.2 then G.spinActivity c i else 0) := by
      simp only [meetWeight, mul_assoc, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ ((B j).card : ℝ)⁻¹ * ∑ _z ∈ B j, b := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hhit z) (by positivity)
    _ = b := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
theorem spinFactor_properties {ι : Type} (hs : ∀ w, 0 ≤ A.score w) (hb : Measurable A.score)
    (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side))) : (∀ i s, 1 ≤ spinFactor A G I B i s) ∧
    (∀ i, spinFactor A G I B i (G.pairConstraint.vacant i) = 1) ∧ ∀ i, Measurable (spinFactor A G I B i) := by
  refine ⟨fun i s => Real.one_le_exp (Finset.sum_nonneg fun j _ => spinMean_nonneg hs i s (B j)),
    fun i => ?_, fun i => ?_⟩
  · unfold spinFactor
    have hz (y) : spinLabelScore A.score G i y (G.pairConstraint.vacant i) = 0 := rfl; simp [hz]
  · unfold spinFactor; apply Measurable.exp
    exact Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun y _ => measurable_spinLabelScore hb i y).const_mul _
omit [NeZero n] in
theorem measurable_prod_meanSiteScore {ι : Type} (hb : Measurable A.score) (I : Finset ι)
    (B : ι → Finset (TorusSite (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side))) :
    Measurable fun ω : Yt → R.labels.Ω => ∏ j ∈ I, meanSiteScore A.score (B j) Yt ω :=
  Finset.measurable_prod _ fun j _ => measurable_meanSiteScore hb (B j) Yt
theorem prod_meanSiteScore_gauge {ι : Type} {T : ParameterAssignment} {y : ℝ}
    (hA : ControlledStep T y A) (I : Finset ι) (B : ι → Finset (TorusSite (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) (u : TorusSite (n * R.params.side) → UnitQuaternion) :
    ∏ j ∈ I, meanSiteScore A.score (B j) Yt (R.labels.act Yt u ωt) =
      ∏ j ∈ I, meanSiteScore A.score (B j) Yt ωt := Finset.prod_congr rfl fun j _ => by
  unfold meanSiteScore; congr 2
  refine Finset.sum_congr rfl fun z _ => ?_; unfold siteScore
  by_cases hz : z ∈ Yt
  · simpa only [hz, dite_true] using! hA.admissible.price.gauge (n * R.params.side) Yt u ωt ⟨z, hz⟩
  · simp only [hz, dite_false]

/-- The exponential spin envelope is independent of the observable. The same
bound pays for the raw mean scores and for the clipping errors in products. -/
theorem of_spinFactor_bound {ι : Type} {c : ℝ} (hC : TorusLumps.ClusterSumBound)
    (hP : MeanOfProductStatement) (hfit : R.params.Admissible) (hch : 0 < c)
    (hfl : R.params.RangeFloor c) (hyR : R.params.y₁ ≤ R.coupling) (hs : ∀ w, 0 ≤ A.score w) (hb : Measurable A.score)
    (hWt : G.pairConstraint.IsActivityBounded (G.referenceMeasure ∅) G.weight (G.spinActivity c))
    (paid : SpinScoreIntegralBound A G (G.spinActivity c)) (I : Finset ι)
    (B : ι → Finset (TorusSite (n * R.params.side))) (hB : ∀ i ∈ I, (B i).Nonempty)
    (hD : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) {a : ℝ} (ha : 0 ≤ a)
    {H : G.Config → ℝ} (hH : ∀ᵐ σ ∂(G.gibbsLaw ∅), H σ ≤ a * ∏ i, spinFactor A G I B i (σ i)) :
    ∫⁻ σ, ENNReal.ofReal (H σ) ∂(G.gibbsLaw ∅) ≤
      ENNReal.ofReal (a * Real.exp (I.card * Real.exp (-(8 * c * R.coupling)))) := by
  set b : ℝ := Real.exp (-(8 * c * R.coupling)) with hbd
  have hmeet : ∀ j ∈ I, ∑ i : G.GasSpin, meetWeight B i j * G.spinActivity c i ≤ b :=
    fun j hj => FreeEnergies.sum_meetWeight_spinActivity_le hC hfit hch hfl hyR B j (hB j hj)
  have hexc := hasSmallExcess_of_score_majorant (spinFactor A G I B) (meetNumber I B) (G.spinActivity c)
    (meetNumber_nonneg I B) (spinFactor_sub_one_le hs I B hD) paid
  let e : G.GasSpin → ℝ := fun i => meetNumber I B i * G.spinActivity c i
  have he0 (i) : 0 ≤ e i := mul_nonneg (meetNumber_nonneg I B i) (hWt.activity_nonneg i)
  have hsum : ∑ i, e i ≤ (I.card : ℝ) * b := by
    simp only [e, meetNumber, Finset.sum_mul]
    rw [Finset.sum_comm]; exact (Finset.sum_le_sum hmeet).trans_eq (by simp)
  obtain ⟨hg1, hga, hgm⟩ := FreeEnergies.spinFactor_properties (G := G) hs hb I B
  exact (lintegral_le_mul_prod hP hWt (spinFactor A G I B) e hgm hg1 hga he0 hexc ha hH).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((Real.prod_one_add_le_exp_sum Finset.univ he0).trans
      (Real.exp_le_exp.mpr hsum)) ha))

-- The same product envelope controls the normalized mean and each positive case integral.
theorem gasMeanScoreProductBound_of_clusterBounds (hS : clusterScoreIntegralBound)
    (hW : GasIsActivityBounded) (hC : TorusLumps.ClusterSumBound) (hcf : CouplingFloorExists)
    (hP : MeanOfProductStatement) (hG : CaseMassEqGasMass) (hCL : ActivityConditionalLawsStatement)
    (hCB : CaseIntegrandMeasurable) (hI : gasIntegrandMeasurableStatement) : gasMeanScoreProductBound := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hS hW) ?_; rintro T hT ⟨hS, ⟨yW, hW⟩⟩ K
  obtain ⟨yS, hS⟩ := hS K; obtain ⟨yC, hfloor⟩ := hcf T.gasRate T.side T.rt hT.gasRate_pos
  obtain ⟨yG, hG⟩ := hG T hT; obtain ⟨yI, hI⟩ := hI T hT
  refine ⟨max (max yS yW) (max (max yG yI) (max yC (max T.floorMin (200 * T.B)))),
    fun y hy R A hK hTab n _ G hG₀ ι I B hB hD => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨fS, fW⟩, ⟨fG, fI⟩, fC, fMin, fB⟩ := hy
  have f0 : 0 ≤ y := by linarith [hT.B_ge]
  have hOn := hTab.onFamily; have hl := hOn.params_eq
  have hxy : y ≤ R.coupling := hOn.le_coupling
  have hx : R.nextCoupling ≤ 1.01 * R.coupling := hTab.nextCoupling_le (by linarith [hTab.onFamily.le_coupling])
  have hprice := hTab.admissible.price
  have hs := hprice.nonneg; have hb := hprice.borel
  have hch := hT.gasRate_pos
  have hs₁ := (hTab.admissible.params_admissible.s₁_pos (by rw [hl]; exact hT.a_ge)).le
  have hWt : G.pairConstraint.IsActivityBounded (G.referenceMeasure ∅) G.weight (G.spinActivity T.gasRate) :=
    hW y fW R hOn hx n G hG₀ fun j => j.1.Touches ∅
  set b : ℝ := Real.exp (-(8 * T.gasRate * R.coupling)) with hbd
  have hfl : R.params.RangeFloor T.gasRate := by
    intro x hx; rw [hl] at hx ⊢; exact hfloor x (fC.trans hx)
  have hyR : R.params.y₁ ≤ R.coupling := by rw [hl]; exact hxy
  set c : ℝ := ∏ j ∈ I, recordedMean A G (B j)
  have hc1 : 0 ≤ c := Finset.prod_nonneg fun j _ => le_trans zero_le_one (one_le_recordedMean hs _)
  set H : G.Config → ℝ := fun σ => ∏ j ∈ I, gasMeanSiteScore A G (B j) σ
  have hH0 (σ) : 0 ≤ H σ := Finset.prod_nonneg fun j _ => meanSiteScore_nonneg' hs _ _ _
  have hadm := ae_isAdmissible_gibbsLaw hWt
  have hHm : AEStronglyMeasurable H (G.gibbsLaw ∅) :=
    (Finset.measurable_fun_prod I fun j _ => measurable_spinScore (G := G) hb (B j)).aestronglyMeasurable.congr
      (hadm.mono fun _ hσ => Finset.prod_congr rfl fun j _ => (gasMeanSiteScore_eq_spinScore hσ (B j)).symm)
  have hbound := of_spinFactor_bound (H := H) hC hP (hOn.params_admissible hT fMin) hch hfl hyR hs hb hWt
    (hS y fS R A hK hTab n G hG₀) I B hB hD hc1 (hadm.mono fun _ hσ => prod_gasMeanSiteScore_le hs I B hσ)
  have hpos : ∀ᵐ σ ∂(G.gibbsLaw ∅), 0 ≤ H σ := Filter.Eventually.of_forall hH0
  have hint : Integrable H (G.gibbsLaw ∅) :=
    ⟨hHm, (hasFiniteIntegral_iff_ofReal hpos).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, hint, ?_⟩
  · let score := fun (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) =>
      ∏ j ∈ I, meanSiteScore A.score (B j) Yt ωt
    let F : CaseFunctional R n := fun _ Yt ωt _ _ => ENNReal.ofReal (score Yt ωt)
    have hF : IsCaseFunctional F := by
      refine ⟨fun Yt _ _ => ENNReal.measurable_ofReal.comp
        ((measurable_prod_meanSiteScore hb I B Yt).comp measurable_snd), ?_⟩
      intro W Yt ωt bad b u _ _ _ _; exact congrArg ENNReal.ofReal (prod_meanSiteScore_gauge hTab I B Yt ωt u)
    obtain ⟨hp0, hpt⟩ := ColdGasIdentity.partitionFunction_ne_zero_ne_top G ∅ (hCL _ _ _ _ _ _ hWt).1
    have gas : G.gasMass ∅ F ≠ ⊤ := by
      have hb' := hbound
      change ∫⁻ σ, ENNReal.ofReal (H σ) ∂(G.pairConstraint.gibbsLaw (G.referenceMeasure ∅) G.weight) ≤ _ at hb'
      unfold PairConstraint.gibbsLaw at hb'
      rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul_non_measurable _
        hWt.measurable_weightDensity (Filter.Eventually.of_forall fun σ => by
          unfold PairConstraint.weightDensity
          split_ifs <;> simp [ENNReal.ofReal_lt_top])] at hb'
      unfold GasGround.gasMass
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hpt ENNReal.ofReal_ne_top)
        (le_trans (lintegral_mono (fun σ => ?_)) ((ENNReal.inv_mul_le_iff hp0 hpt).mp hb'))
      unfold F
      rw [G.gasIntegrand_labelFactor (G.settingMass_ne_top_of_weight_pos hWt.pos_of_admissible) score σ]
      exact le_of_eq (mul_comm _ _)
    have hmass := hG y fG R hOn hx n G hG₀ ∅ F hF (hI y fI R hOn hx n G hG₀ F hF)
    have fin : G.caseMass ∅ F ≠ ⊤ :=
      hmass.symm ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) gas
    have hfit := hOn.params_admissible hT fMin; have hcut := hOn.cutoff_at_ball hT
    have hside : IsBlockTorusSide R.params (n * R.params.side) :=
      IsBlockTorusSide.of_coarse_floor (GasGround.canonical_side_le hG₀)
    intro bad hbad Yt b; have hm := (hCB R hfit hOn.isStep.1 hcut n G hG₀).1 F hF bad Yt b
    have hi : ∫⁻ p, G.caseIntegrand F bad Yt b p.1 p.2
        ∂((fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : G.state.unlabelled Yt => R.labels.μ)) ≠ ⊤ := by
      rw [lintegral_prod _ hm.aemeasurable]; rw [GasGround.caseMass_empty_eq] at fin
      refine ne_top_of_le_ne_top fin (le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered hbad))
      refine le_trans ?_ (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ Yt))
      exact Finset.single_le_sum_of_canonicallyOrdered (f := G.caseIntegral F bad Yt) (Finset.mem_univ b)
    refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [caseTerm, GasGround.caseIntegrand]; split_ifs with ht
    · have hw := R.stepWeight_nonneg_of_labelWeight_nonneg hcut G.cut G.coarse bad b
        (hOn.isStep.1.2.nonneg _ hside _ Yt (G.state.fillLabels Yt p.2) ht.1)
      have hn : 0 ≤ score Yt (G.state.fillLabels Yt p.2) := Finset.prod_nonneg fun j _ => meanSiteScore_nonneg' hs _ _ _
      unfold F; rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, ENNReal.toReal_ofReal hw]
    · exact ENNReal.toReal_zero
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos] at hbound
  refine ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc1 (Real.exp_pos _).le)).mp hbound).trans ?_
  have h7 : b ≤ Real.exp (-(7 * T.gasRate * R.coupling)) := by
    rw [hbd]; exact Real.exp_le_exp.mpr (by linarith only [mul_nonneg hch.le (f0.trans hxy)])
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg I.card))
  rw [mul_comm c]; refine mul_le_mul hexp ?_ hc1 (Real.exp_pos _).le
  exact Finset.prod_le_prod₀ (fun j _ => le_trans zero_le_one (one_le_recordedMean hs _))
    fun j hj => recordedMean_le_meanSiteScore hs hs₁ (B j) (hB j hj)
end YangMills.Construction.FreeEnergies
end
