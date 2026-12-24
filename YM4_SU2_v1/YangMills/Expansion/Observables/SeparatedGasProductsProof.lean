import YangMills.Expansion.Observables.FarGasMeanPrimitives
import YangMills.Response.Contours.ColumnsOfTheGasProof
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion.GasObservables
open Dobrushin StepGas StepSettings TorusFields MeasureTheory
variable {R : StepSetup} {n : ℕ} [NeZero n]
def truncate (G : GasGround R n) (p s : G.Config → ℝ) (L : ℝ) (σ : G.Config) : ℝ :=
  open Classical in if restrictAdmissible G s σ ≤ L then restrictAdmissible G p σ else 0
open scoped Classical
variable {G : GasGround R n} {Y : TorusSite n} {c C u s₀ : ℝ} {p s : G.Config → ℝ}
theorem measurable_truncate (ob : IsGasObservable G Y c C u s₀ p s) (L : ℝ) : Measurable (truncate G p s L) := by
  exact Measurable.ite (measurableSet_le ob.measurable_score measurable_const) ob.measurable_value measurable_const
theorem abs_truncate_le (ob : IsGasObservable G Y c C u s₀ p s) {L : ℝ} (hL : 0 ≤ L) (σ : G.Config) :
    |truncate G p s L σ| ≤ (C + L) * u := by
  have hC := ob.one_le; have hu := ob.amplitude_nonneg
  unfold truncate; split_ifs with h
  · by_cases ha : G.pairConstraint.IsAdmissible σ
    · simp only [restrictAdmissible, ite_eq_left ha] at h ⊢
      exact (ob.abs_le σ ha).trans (mul_le_mul_of_nonneg_right (by linarith) ob.amplitude_nonneg)
    · rw [restrictAdmissible, ite_eq_right ha, abs_zero]; positivity
  · rw [abs_zero]; positivity
theorem truncate_oscillationBound (ob : IsGasObservable G Y c C u s₀ p s) {L B : ℝ} (hL : 0 ≤ L)
    (hrt : 0 < R.params.rt) (hB : 2 * (C + 1 + L) * u ≤ B) : G.pairConstraint.OscillationBound (truncate G p s L)
      (fun i => B * nearBlockCost R * decayFromSet G {Y} i) := by
  have hC := ob.one_le; have hu := ob.amplitude_nonneg
  exact SeparatedGas.oscillationBound_near (G := G) (Q := {Y}) hrt
    (B := B) (Mb := (C + L) * u) (Mf := (1 + L) * u)
    (le_trans (by positivity) hB) (le_trans (by nlinarith) hB) (le_trans (by nlinarith) hB) (abs_truncate_le ob hL) (by
      intro i σ σ' hσ hσ' hd m hm hg; obtain ⟨hs, hv⟩ := ob.local_far i σ σ' hσ hσ' hd m hm hg
      simp only [truncate, restrictAdmissible, ite_eq_left hσ, ite_eq_left hσ', ← hs]
      by_cases hl : s σ ≤ L
      · rw [ite_eq_left hl, ite_eq_left hl, mul_right_comm (1 + L)]
        exact hv.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) ob.amplitude_nonneg)
      · rw [ite_eq_right hl, ite_eq_right hl, sub_self, abs_zero]
        positivity)
end YangMills.Construction.ResponseInTheExpansion.GasObservables

namespace YangMills.Construction.ResponseInTheExpansion.Decorrelation
open MeasureTheory ProbabilityTheory
open Dobrushin StepGas StepSettings RenormalizationStepParameters TorusLumps TorusFields CoreColumns BlockAverages FreeEnergies WeightedResponses
set_option linter.unusedSectionVars false
open scoped Classical
/-! For a group of marks, let U be the product of the exponentials of one fifth
of their free label averages. Disjointness gives E[U⁵] ≤ exp(number of marks).
Keep the product only on U ≤ exp(d), with d = rt D / 512. The discarded part
costs exp(-4d). In the covariance of the two retained products, the two cutoffs
cost exp(2d) and the distance weights supply exp(-6d). -/
section Clipping
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [DecidableEq ι]
  {u g : ι → Ω → ℝ} {W : ι → ℝ} {L ε : ℝ}
def clippedProduct (u g : ι → Ω → ℝ) (L : ℝ) (J : Finset ι) (σ : Ω) : ℝ :=
  if ∏ j ∈ J, g j σ ≤ L then ∏ j ∈ J, u j σ else 0
structure Envelope (μ : Measure Ω) (u g : ι → Ω → ℝ) (W : ι → ℝ) (I : Finset ι) : Prop where
  measurable : ∀ j ∈ I, Measurable (u j)
  weight : ∀ j ∈ I, 0 < W j
  majorant : ∀ j ∈ I, Measurable (g j)
  one : ∀ j ∈ I, ∀ σ, 1 ≤ g j σ
  bound : ∀ j ∈ I, ∀ σ, |u j σ| ≤ W j * g j σ
  fifth : ∀ J ⊆ I, Integrable (fun σ => (∏ j ∈ J, g j σ) ^ 5) μ ∧ (∫ σ, (∏ j ∈ J, g j σ) ^ 5 ∂μ) ≤ Real.exp J.card

namespace Envelope
variable {I J : Finset ι} (h : Envelope μ u g W I)
include h
theorem abs_prod (hJ : J ⊆ I) (σ : Ω) : |∏ j ∈ J, u j σ| ≤ (∏ j ∈ J, W j) * ∏ j ∈ J, g j σ := by
  rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => h.bound j (hJ hj) σ

theorem clippedProduct_facts (hJ : J ⊆ I) (hL : 0 ≤ L) :
    Measurable (clippedProduct u g L J) ∧ ∀ σ, |clippedProduct u g L J σ| ≤ (∏ j ∈ J, W j) * L := by
  have hW := Finset.prod_nonneg fun j hj => (h.weight j (hJ hj)).le
  refine ⟨Measurable.ite (measurableSet_le (Finset.measurable_fun_prod J
    (fun j hj => h.majorant j (hJ hj))) measurable_const)
    (Finset.measurable_fun_prod J fun j hj => h.measurable j (hJ hj)) measurable_const, fun σ => ?_⟩
  unfold clippedProduct; split
  · exact (h.abs_prod hJ σ).trans (mul_le_mul_of_nonneg_left (by assumption) hW)
  · rw [abs_zero]; exact mul_nonneg hW hL

/-- A fifth moment pays for four inverse powers of the clipping threshold.
This applies also to a product clipped separately on two disjoint parts. -/
theorem integral_bounds (hJ : J ⊆ I) (hL : 0 < L) (hε : ε * L ^ 4 = 1) {Q : Ω → ℝ} (hm : Measurable Q)
    (hc : ∀ σ, Q σ = ∏ j ∈ J, u j σ ∨ (Q σ = 0 ∧ L < ∏ j ∈ J, g j σ)) : Integrable (fun σ => ∏ j ∈ J, u j σ) μ ∧
    |∫ σ, ∏ j ∈ J, u j σ ∂μ| ≤ Real.exp J.card * ∏ j ∈ J, W j ∧ |∫ σ, Q σ ∂μ| ≤ Real.exp J.card * ∏ j ∈ J, W j ∧
    |(∫ σ, ∏ j ∈ J, u j σ ∂μ) - ∫ σ, Q σ ∂μ| ≤ ε * (Real.exp J.card * ∏ j ∈ J, W j) := by
  set M := ∏ j ∈ J, W j
  have hM : 0 ≤ M := Finset.prod_nonneg fun j hj => (h.weight j (hJ hj)).le
  have hε' : 0 ≤ ε := nonneg_of_mul_nonneg_left (show 0 ≤ ε * L ^ 4 by rw [hε]; exact zero_le_one) (by positivity)
  obtain ⟨hi, he⟩ := h.fifth J hJ
  have est {F : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (hm : Measurable F)
      (ha : ∀ σ, |F σ| ≤ b * (∏ j ∈ J, g j σ) ^ 5) : Integrable F μ ∧ |∫ σ, F σ ∂μ| ≤ b * Real.exp J.card := by
    have h' := hi.const_mul b
    have h₁ : ∀ᵐ σ ∂μ, ‖F σ‖ ≤ b * (∏ j ∈ J, g j σ) ^ 5 := ae_of_all _ ha
    refine ⟨h'.mono' hm.aestronglyMeasurable h₁, (norm_integral_le_of_norm_le h' h₁).trans ?_⟩
    simpa only [integral_const_mul] using! mul_le_mul_of_nonneg_left he hb
  have h₁ (σ) : |∏ j ∈ J, u j σ| ≤ M * (∏ j ∈ J, g j σ) ^ 5 :=
    (h.abs_prod hJ σ).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (Finset.one_le_prod₀ fun j hj => h.one j (hJ hj) σ) (by decide)) hM)
  have hp := Finset.measurable_fun_prod J fun j hj => h.measurable j (hJ hj)
  obtain ⟨ip, ep⟩ := est hM hp h₁
  obtain ⟨iq, eq⟩ := est hM hm (fun σ => (show |Q σ| ≤ |∏ j ∈ J, u j σ| by
    rcases hc σ with e | ⟨e, -⟩ <;> simp [e]).trans (h₁ σ))
  rw [mul_comm (Real.exp _), ← integral_sub ip iq]
  refine ⟨ip, ep, eq, (est (F := fun σ => (∏ j ∈ J, u j σ) - Q σ) (mul_nonneg hM hε') (hp.sub hm) ?_).2.trans_eq (by ring)⟩
  intro σ; rcases hc σ with e | ⟨e, ht⟩
  · rw [e, sub_self, abs_zero]
    have := Finset.one_le_prod₀ fun j hj => h.one j (hJ hj) σ; positivity
  · rw [e, sub_zero]; have ht' := hL.trans ht
    have he' : 1 ≤ ε * (∏ j ∈ J, g j σ) ^ 4 := hε.ge.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL.le ht.le _) hε')
    exact (h.abs_prod hJ σ).trans ((le_mul_of_one_le_right (by positivity) he').trans_eq (by ring))
end Envelope
end Clipping
private theorem clip_transfer {a b c A B C x y t ε : ℝ} (ha : |a - A| ≤ ε * x)
    (hb : |b - B| ≤ ε * y) (hc : |c - C| ≤ ε * (x * y)) (hm : |A| ≤ x) (hn : |b| ≤ y)
    (ht : |C - A * B| ≤ t) : |c - a * b| ≤ t + 3 * ε * (x * y) := by
  have h₁ := mul_le_mul ha hn (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ := mul_le_mul hm hb (abs_nonneg _) ((abs_nonneg _).trans hm); rw [← abs_mul] at h₁ h₂
  rw [abs_le] at ha hb hc ht h₁ h₂ ⊢
  constructor <;> linarith only [hc, ht, h₁, h₂]

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [DecidableEq ι]
  {u g : ι → Ω → ℝ} {W : ι → ℝ} {I : Finset ι}
/-- Clip the two sides of each covariance separately, to preserve separation. -/
theorem Envelope.products (h : Envelope μ u g W I) (hI : I.Nonempty) {L ε S C : ℝ}
    (hL : 0 < L) (hε : ε * L ^ 4 = 1) (hS : 1 ≤ S) (hC : 0 ≤ C) (hcov : ∀ i ∈ I, ∀ J, J ⊆ I → i ∉ J → J.Nonempty →
      |(∫ σ, clippedProduct u g L {i} σ * clippedProduct u g L J σ ∂μ) -
        (∫ σ, clippedProduct u g L {i} σ ∂μ) * ∫ σ, clippedProduct u g L J σ ∂μ| ≤
      C * S * ε * J.card * ∏ j ∈ insert i J, W j) :
    Integrable (fun σ => ∏ j ∈ I, u j σ) μ ∧ |(∫ σ, ∏ j ∈ I, u j σ ∂μ) - ∏ j ∈ I, ∫ σ, u j σ ∂μ| ≤
      ((C + 3 * Real.exp 1) * S * ε) * (I.card : ℝ) ^ 2 * Real.exp I.card * ∏ j ∈ I, W j := by
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (show 0 ≤ ε * L ^ 4 by rw [hε]; exact zero_le_one) (by positivity)
  have hS0 := zero_le_one.trans hS
  have facts (J) (hJ : J ⊆ I) := h.integral_bounds hJ hL hε (h.clippedProduct_facts hJ hL.le).1
    (fun σ => by
      unfold clippedProduct; split
      · exact Or.inl rfl
      · exact Or.inr ⟨rfl, lt_of_not_ge (by assumption)⟩)
  refine ⟨(facts I subset_rfl).1, ?_⟩
  refine (abs_integral_prod_sub_prod_le μ u I W (a := (C + 3 * Real.exp 1) * S * ε)
    (ex := 1) (by positivity) zero_le_one (fun j hj => (h.weight j hj).le)
    (fun i hi => by simpa using (facts {i} (Finset.singleton_subset_iff.mpr hi)).2.1)
    ?_ I subset_rfl hI).trans_eq (by rw [mul_one])
  intro i hi J hJ hiJ hne; have h₁ := Finset.singleton_subset_iff.mpr hi
  have e := h.integral_bounds (Finset.insert_subset hi hJ) hL hε
    (Q := fun σ => clippedProduct u g L {i} σ * clippedProduct u g L J σ)
    ((h.clippedProduct_facts h₁ hL.le).1.mul (h.clippedProduct_facts hJ hL.le).1) (fun σ => by
      have hi1 := h.one i hi σ; have hj1 := Finset.one_le_prod₀ fun j hj => h.one j (hJ hj) σ
      unfold clippedProduct
      rw [Finset.prod_insert hiJ, Finset.prod_insert hiJ, Finset.prod_singleton, Finset.prod_singleton]
      by_cases hil : g i σ ≤ L
      · rw [ite_eq_left hil]; split
        · exact Or.inl rfl
        · exact Or.inr ⟨mul_zero _, by nlinarith⟩
      · rw [ite_eq_right hil, zero_mul]
        exact Or.inr ⟨rfl, by nlinarith⟩)
  obtain ⟨-, -, hm, he⟩ := facts {i} h₁; obtain ⟨-, hn, -, he'⟩ := facts J hJ
  have hc := e.2.2.2
  rw [Finset.card_insert_of_notMem hiJ, Nat.cast_add, Real.exp_add, Finset.prod_insert (f := W) hiJ] at hc
  simp only [Finset.prod_singleton, Finset.card_singleton, Nat.cast_one] at hm he
  have h₃ := hcov i hi J hJ hiJ hne
  refine (clip_transfer he he' (hc.trans_eq (by push_cast; ring)) hm hn h₃).trans ?_
  rw [mul_one, Finset.prod_insert hiJ]
  have hJ1 : 1 ≤ (J.card : ℝ) := by exact_mod_cast hne.card_pos
  have hi0 := h.weight i hi
  have hM : 0 ≤ ∏ j ∈ J, W j := Finset.prod_nonneg fun j hj => (h.weight j (hJ hj)).le
  have heJ := Real.one_le_exp (Nat.cast_nonneg J.card)
  have hpos : 0 ≤ 3 * ε * (Real.exp 1 * W i * (Real.exp J.card * ∏ j ∈ J, W j)) := by positivity
  exact (add_le_add (le_mul_of_one_le_right (by positivity) heJ)
    (le_mul_of_one_le_right hpos (one_le_mul_of_one_le_of_one_le hS hJ1))).trans_eq (by ring)
end
section Gas
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
  {ι : Type} [DecidableEq ι] {I J : Finset ι} {A : ResponseSetup R}
  {f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)}
def scoreFactor (G : GasGround R n) (A : ResponseSetup R) (S : Finset (TorusSite (n * R.params.side)))
    (σ : G.Config) : ℝ := Real.exp ((ResponseInTheExpansion.spinScore A G S σ - recordedMean A G S) / 5)

theorem scoreFactor_eq (G : GasGround R n) (A : ResponseSetup R) (S : Finset (TorusSite (n * R.params.side)))
    (σ : G.Config) : ResponseInTheExpansion.spinScore A G S σ - recordedMean A G S =
      ∑ i, (S.card : ℝ)⁻¹ * ∑ y ∈ S, spinLabelScore A.score G i y (σ i) := by
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
  unfold ResponseInTheExpansion.spinScore recordedMean
  rw [Finset.sum_add_distrib, mul_add]; ring

section Names
variable (A : ResponseSetup R) (G : GasGround R n) (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
def observable (j : ι) (σ : G.Config) : ℝ :=
  if G.pairConstraint.IsAdmissible σ then gasSupportMean A G (f j) σ else 0
def factor (j : ι) := scoreFactor G A (lowerSites (f j))
def scale (j : ι) : ℝ := 4 * lowerSizeConst A (f j) *
  (Real.exp 1 * meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score) (upperSites (f j)) G.state.1 G.state.2)
end Names

theorem bound_factor {j} (h0 : 0 < lowerSizeConst A (f j)) (hs : ∀ w, 0 ≤ A.score w)
    (h₁ : 0 ≤ A.responseParams.s₁) (hn : (upperSites (f j)).Nonempty) (σ : G.Config) : 4 * lowerSizeConst A
    (f j) * ResponseInTheExpansion.spinScore A G (lowerSites (f j)) σ ≤ scale A G f j * factor A G f j σ := by
  have hrec := recordedMean_le_meanSiteScore (G := G) hs h₁ _ (lowerSites_nonempty hn)
  rw [parentBlocks_lowerSites] at hrec
  have hrec1 := one_le_recordedMean (G := G) hs (lowerSites (f j))
  unfold scale factor scoreFactor; rw [mul_assoc (4 * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 : 5 ≤ Real.exp (9/5) := by
    rw [show (9:ℝ)/5 = 1 + (2/5 + 2/5) by norm_num, Real.exp_add, Real.exp_add]
    have h := Real.add_one_le_exp (2/5); have hq := mul_le_mul h h (by norm_num) (Real.exp_pos _).le
    exact le_trans (by norm_num) (mul_le_mul Real.exp_one_gt_d9.le hq (by norm_num) (Real.exp_pos _).le)
  let t := ResponseInTheExpansion.spinScore A G (lowerSites (f j)) σ - recordedMean A G (lowerSites (f j))
  have he : t + 1 ≤ Real.exp 1 * Real.exp (t/5) := by
    rw [← Real.exp_add, show 1 + t/5 = 9/5 + (t-4)/5 by ring, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le)
    linarith only [Real.add_one_le_exp ((t-4)/5)]
  rw [mul_right_comm (Real.exp 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (zero_le_one.trans (hrec1.trans hrec))); unfold t
  have hp : 0 ≤ ResponseInTheExpansion.spinScore A G (lowerSites (f j)) σ - recordedMean A G (lowerSites (f j)) := by
    rw [scoreFactor_eq]; exact Finset.sum_nonneg fun i _ => spinMean_nonneg hs i _ _
  nlinarith only [hrec, hrec1, mul_nonneg (sub_nonneg.mpr (hrec1.trans hrec)) hp]

theorem envelope_of_scores (hC : TorusLumps.ClusterSumBound) {c : ℝ} (hfit : R.params.Admissible)
    (hc : 0 < c) (hcf : R.params.RangeFloor c) (hy : R.params.y₁ ≤ R.coupling)
    (hw : G.pairConstraint.IsActivityBounded (G.referenceMeasure ∅) G.weight (G.spinActivity c))
    (paid : SpinScoreIntegralBound A G (G.spinActivity c))
    (hs : ∀ w, 0 ≤ A.score w) (hb : Measurable A.score) (h₁ : 0 ≤ A.responseParams.s₁)
    (h0 : ∀ j ∈ I, 0 < lowerSizeConst A (f j))
    (hfar : ∀ j ∈ I, GasSupportFarSpinBoundsAt A G (f j)) {D} (hsep : SeparatedWeights I f D) :
    Envelope (G.gibbsLaw ∅) (observable A G f) (factor A G f) (scale A G f) I := by
  have hn (j) : 1 ≤ meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score) (upperSites
    (f j)) G.state.1 G.state.2 := one_le_meanSiteScore_of_nonneg (CoarseScore.coarseLabelScore_nonneg h₁ hs) _ _ _
  have hpos (j) (hj : j ∈ I) : 0 < scale A G f j := by unfold scale; positivity [hn j, h0 j hj]
  have hmeas (j) : Measurable (factor A G f j) := (((measurable_spinScore hb _).sub_const _).div_const _).exp
  refine ⟨fun j hj => (hfar j hj).1, hpos, fun j _ => hmeas j, fun j _ σ => ?_, fun j hj σ => ?_, fun J hJ => ?_⟩
  · unfold factor scoreFactor; rw [Real.one_le_exp_iff, scoreFactor_eq]
    exact div_nonneg (Finset.sum_nonneg fun i _ => spinMean_nonneg hs i _ _) (by norm_num)
  · unfold observable; split
    · exact ((hfar j hj).2.1 σ (by assumption)).trans (bound_factor (h0 j hj) hs h₁ (hsep.nonempty j hj) σ)
    · rw [abs_zero]; exact mul_nonneg (hpos j hj).le (Real.exp_pos _).le
  let H := fun σ => (∏ j ∈ J, factor A G f j σ) ^ 5
  have hm : Measurable H := (Finset.measurable_fun_prod J fun j _ => hmeas j).pow_const _
  have hnn : ∀ᵐ σ ∂(G.gibbsLaw ∅), 0 ≤ H σ :=
    ae_of_all _ fun σ => pow_nonneg (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) _
  have hB := of_spinFactor_bound (H := H) hC meanOfProduct_holds hfit hc hcf hy hs hb hw paid J
    (fun j => lowerSites (f j)) (fun j hj => lowerSites_nonempty (hsep.nonempty j (hJ hj)))
    (fun j hj k hk => lowerSites_disjoint hsep j (hJ hj) k (hJ hk)) zero_le_one
    (ae_of_all _ fun σ => le_of_eq (by
      simp only [H, factor, scoreFactor, scoreFactor_eq, spinFactor, one_mul, ← Real.exp_sum]
      rw [← Real.exp_natCast_mul, Finset.sum_comm (s := Finset.univ), ← Finset.sum_div]
      congr 1; push_cast
      ring))
  have hi : Integrable H (G.gibbsLaw ∅) := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, one_mul] at hB
  refine ⟨hi, ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hB).trans (Real.exp_le_exp.mpr ?_)⟩
  have hx := zero_lt_one.trans_le (hfit.y₁_ge.trans hy)
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.mpr (by simpa using
    (show 0 ≤ 8 * c * R.coupling by positivity)))

def blocks (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (J : Finset ι) :=
  J.biUnion fun j => upperSites (f j)

theorem clippedProduct_oscillation {L : ℝ} (hL : 0 ≤ L) (hrt : 0 < R.params.rt)
    (h₁ : 0 ≤ A.responseParams.s₁) (hs : ∀ w, 0 ≤ A.score w) (h0 : ∀ j ∈ I, 0 < lowerSizeConst A (f j))
    (hfar : ∀ j ∈ I, GasSupportFarSpinBoundsAt A G (f j)) {D} (hsep : SeparatedWeights I f D)
    (h : Envelope (G.gibbsLaw ∅) (observable A G f) (factor A G f) (scale A G f) I) (hJ : J ⊆ I) (hne : J.Nonempty) :
    G.pairConstraint.OscillationBound (clippedProduct (observable A G f) (factor A G f) L J)
      (fun j => (2 * J.card * ((∏ i ∈ J, scale A G f i) * L)) * nearBlockCost R * decayFromSet G (blocks f J) j) := by
  set M := ∏ i ∈ J, scale A G f i
  have hM : 0 ≤ M := Finset.prod_nonneg fun i hi => (h.weight i (hJ hi)).le
  have hJ1 : 1 ≤ (J.card : ℝ) := by exact_mod_cast hne.card_pos
  refine SeparatedGas.oscillationBound_near hrt (Mf := J.card * (M * L))
    (by positivity) (mul_le_mul_of_nonneg_right (by linarith only [hJ1]) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith only [hJ1]) (by positivity)) (h.clippedProduct_facts hJ hL).2 ?_
  intro i σ τ hσ hτ hd m hm hg
  have hgap (j) (hj : j ∈ J) (Y) (hy : Y ∈ upperSites (f j)) : m + 2 ≤ setGap {Y} i.1.core :=
    hg.trans (SeparatedGas.setGap_le_setGap_singleton (Finset.mem_biUnion.mpr ⟨j, hj, hy⟩) i)
  have he (j) (hj : j ∈ J) : factor A G f j σ = factor A G f j τ := by
    suffices e : ResponseInTheExpansion.spinScore A G (lowerSites (f j)) σ =
        ResponseInTheExpansion.spinScore A G (lowerSites (f j)) τ by unfold factor scoreFactor; rw [e]
    unfold ResponseInTheExpansion.spinScore; congr 2
    refine Finset.sum_congr rfl fun y hy => congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
    by_cases hk : k = i
    · subst k
      have hyi : y ∉ i.1.2 := fun hyi => by
        have hl := hgap j hj _ (FarSpin.parentBlock_mem_weightSupportSites (f j) hy)
        have hle := CoreColumns.setGap_le (Finset.mem_singleton_self (parentBlock R.params.side y))
          (GasSupport.parentBlock_mem_core (Finset.mem_union_right _ hyi))
        rw [supDist_self] at hle; omega
      rw [FarSpin.spinLabelScore_eq_zero_of_not_mem hyi, FarSpin.spinLabelScore_eq_zero_of_not_mem hyi]
    · rw [hd k hk]
  unfold clippedProduct; rw [Finset.prod_congr rfl he]
  split
  · have hdiff := FiniteProductEstimates.norm_prod_sub_le_relative J
      (fun j => observable A G f j σ) (fun j => observable A G f j τ)
      (fun j => scale A G f j * factor A G f j τ) (Real.exp (-(R.params.rt * m / 2 ^ 5)))
      (fun j hj => (h.bound j (hJ hj) σ).trans_eq (by rw [he j hj]))
      (fun j hj => h.bound j (hJ hj) τ) (fun j hj => by
        simp only [Real.norm_eq_abs, observable, ite_eq_left hσ, ite_eq_left hτ]; rw [mul_comm (Real.exp _)]
        exact ((hfar j (hJ hj)).2.2 σ τ i m hσ hτ hd hm (hgap j hj)).trans
          (mul_le_mul_of_nonneg_right (bound_factor (h0 j (hJ hj)) hs h₁ (hsep.nonempty j (hJ hj)) τ)
            (Real.exp_pos _).le))
    rw [Real.norm_eq_abs, Finset.prod_mul_distrib] at hdiff; rw [mul_right_comm (J.card : ℝ)]
    exact hdiff.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by assumption) hM) (by positivity))
  · rw [sub_self, abs_zero]; positivity

private theorem absorb_cutoffs {a b C x S u d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hs : u ≤ S) : 2 * (2 * 1 * (a * Real.exp d)) * (2 * x * (b * Real.exp d)) * u *
        (Real.exp (-(3 * (2 * d))) * C) ≤ 8 * C * S * Real.exp (-(4 * d)) * x * (a * b) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)).trans_eq ?_
  have he : Real.exp d * Real.exp d * Real.exp (-(3 * (2 * d))) = Real.exp (-(4 * d)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← he]; ring
end Gas
theorem decorrelate (hcols : ClusterExpansionOfAStep.GasColumnsSmall) (hpaid : clusterScoreIntegralBound)
    (htwo : ChartResponseComparison) (hsc : BondScoreProperties) (hgas : GasSumNearBlockBound)
    (hcf : CouplingFloorExists) (hcfg : ClusterExpansionOfAStep.GasConfigIsAdmissibleSetting)
    (hmass : SettingMassEqIntegral) (hborel : settingMeanMeasurableStatement) (hwn : WeightsCloseToBlockMeans)
    (hsv : centeredSupportResponseBounds) (hC : TorusLumps.ClusterSumBound) : GasSupportMeansDecorrelate := by
  have setup := FarSpin.withFarSpinSetup htwo hsc hcfg hmass hborel
  refine AtSmallStepRate.mono (AtSmallStepRate.and hcols (AtSmallStepRate.and setup (AtSmallStepRate.and hsv hpaid))) ?_
  rintro T hT' ⟨⟨y₁, H₁⟩, H₂, H₃, H₄⟩ K; obtain ⟨y₂, H₂⟩ := H₂ K; obtain ⟨y₃, H₃⟩ := H₃ K
  obtain ⟨y₄, H₄⟩ := H₄ K
  have hch : 0 < T.gasRate := hT'.gasRate_pos; obtain ⟨y₉, H₉⟩ := hcf T.gasRate T.side T.rt hch
  let C₁ : ℝ := (2 / (1 - Real.exp (-(T.rt / 2 ^ 9 / 4)))) ^ 4
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  refine ⟨max T.floorMin (max y₁ (max y₂ (max y₃ (max y₄ (max y₉ (200 * T.B)))))),
    8 * C₁ + 3 * Real.exp 1, by positivity, fun y hy R n _ G hG ι I A f D hne hK hAT hSA => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hy0, hy1, hy2, hy3, hy4, hy9, hyB⟩ := hy
  have hOT := hAT.onFamily; have hx' := hAT.nextCoupling_le (hyB.trans hOT.le_coupling)
  have hrtR : 0 < R.params.rt := by rw [hOT.params_eq]; exact hT'.rt_pos
  have F := H₂ y hy2 R A hK hAT n G hG; have supportBounds := H₃ y hy3 R A hK hAT
  have hcfR : R.params.RangeFloor T.gasRate := by
    intro x hx; rw [hOT.params_eq] at hx ⊢; exact H₉ x (hy9.trans hx)
  have hyR : R.params.y₁ ≤ R.coupling := by rw [hOT.params_eq]; exact hOT.le_coupling
  have hfit := hOT.params_admissible hT' hy0; have hl := hAT.admissible.params_admissible
  obtain ⟨hw, cols⟩ := H₁ y hy1 R hOT hx' n G hG fun j => j.1.Touches ∅
  have paid := H₄ y hy4 R A hK hAT n G hG
  have hhat (i) (hi : i ∈ I) (Y) : |blockMean R.params.side (R.depth + 1) n Y (f i)| ≤ 1 :=
    ((hwn R.params.side F.fit.L_odd (R.depth + 1) n Y).1 (f i)).trans ((le_max_left _ _).trans (hSA.weightNorm_le i hi))
  have hs0 := hAT.admissible.price.nonneg
  have hadm : ∀ᵐ σ ∂(G.gibbsLaw ∅), G.pairConstraint.IsAdmissible σ := ae_isAdmissible_gibbsLaw hw
  have hC₀ := zero_lt_one.trans_le (hl.one_le_C₀ F.fit.a_ge)
  have hB (j) (hj : j ∈ I) := lowerSites_nonempty (hSA.nonempty j hj)
  have h₀ : ∀ j ∈ I, 0 < lowerSizeConst A (f j) :=
    fun j hj => mul_pos hC₀ (by exact_mod_cast Finset.card_pos.mpr (hB j hj))
  have hfar : ∀ j ∈ I, GasSupportFarSpinBoundsAt A G (f j) := fun i hi => by
    obtain ⟨hm, -, hs⟩ := supportBounds n F.n₀_le G.coarse (f i) (hSA.weightNorm_le i hi) (hSA.nonempty i hi)
    exact FarSpin.gasSupportFarSpinBoundsAt_holds F (hSA.weightNorm_le i hi) (hhat i hi) (hSA.nonempty i hi) hm hs
  have hs₁ := (hl.s₁_pos F.fit.a_ge).le
  have h := envelope_of_scores hC hfit hch hcfR hyR hw paid hs0 hAT.admissible.price.borel hs₁ h₀ hfar hSA
  have hsites (i) (hi : i ∈ I) : ((upperSites (f i)).card : ℝ) ≤ totalLowerSites I f :=
    (Nat.cast_le.mpr (card_upperSites_le (f i))).trans (Finset.single_le_sum
      (f := fun i => ((lowerSites (f i)).card : ℝ)) (fun j _ => Nat.cast_nonneg _) hi)
  have hS : 1 ≤ totalLowerSites I f := by
    obtain ⟨i, hi⟩ := hne; exact le_trans (by exact_mod_cast (hSA.nonempty i hi).card_pos) (hsites i hi)
  let d := R.params.rt * D / 2 ^ 9
  have hε : Real.exp (-(4 * d)) * Real.exp d ^ 4 = 1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
  have ho := fun J (hJ : J ⊆ I) hne => clippedProduct_oscillation (Real.exp_pos d).le hrtR hs₁ hs0 h₀ hfar hSA h hJ hne
  obtain ⟨hi, he⟩ := h.products hne (Real.exp_pos d) hε hS
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC₁) (by
      intro i hi J hJ hiJ hJne; have h₁ := Finset.singleton_subset_iff.mpr hi
      have hi' : blocks f {i} = upperSites (f i) := by simp [blocks]
      have hQ : (blocks f J).Nonempty := by
        obtain ⟨j, hj⟩ := hJne
        obtain ⟨Y, hY⟩ := hSA.nonempty j (hJ hj); exact ⟨Y, Finset.mem_biUnion.mpr ⟨j, hj, hY⟩⟩
      have hsep (Y) (hY : Y ∈ blocks f {i}) (Y') (hY' : Y' ∈ blocks f J) : D ≤ supDist Y Y' := by
        obtain ⟨j, hj, hYj⟩ := Finset.mem_biUnion.mp hY'
        exact hSA.separated i hi j (hJ hj) (fun e => hiJ (e ▸ hj)) Y
          (subset_thickening_self _ 2 (hi' ▸ hY)) Y' (subset_thickening_self _ 2 hYj)
      have fi := h.clippedProduct_facts h₁ (Real.exp_pos d).le
      have fj := h.clippedProduct_facts hJ (Real.exp_pos d).le; have ha := h.weight i hi
      have hb : 0 ≤ ∏ j ∈ J, scale A G f j := Finset.prod_nonneg fun j hj => (h.weight j (hJ hj)).le
      refine (SeparatedGas.covariance_on_sets hgas hfit hch hcfR hyR hw cols (hi'.symm ▸ hSA.nonempty i hi)
        hQ hSA.range_le hsep fi.1 fj.1 ⟨_, fi.2⟩ ⟨_, fj.2⟩ (by simp; positivity) (by positivity)
        (ho {i} h₁ (Finset.singleton_nonempty _)) (ho J hJ hJne)).trans ?_
      have ht : R.params.rt = T.rt := by rw [hOT.params_eq]; rfl
      have hd : R.params.rt * D / 2 ^ 8 = 2 * d := by unfold d; ring
      rw [hi', Finset.card_singleton, Nat.cast_one, Finset.prod_singleton, Finset.prod_insert hiJ, hd]
      unfold C₁; rw [← ht]
      exact absorb_cutoffs ha.le hb (by positivity) (Nat.cast_nonneg _) (hsites i hi))
  have heq (j) : observable A G f j =ᵐ[G.gibbsLaw ∅] gasSupportMean A G (f j) := hadm.mono fun σ hσ => ite_eq_left hσ
  have heq' : (fun σ => ∏ j ∈ I, observable A G f j σ) =ᵐ[G.gibbsLaw ∅] fun σ =>
    ∏ j ∈ I, gasSupportMean A G (f j) σ := hadm.mono fun σ hσ => Finset.prod_congr rfl fun j _ => ite_eq_left hσ
  refine ⟨hi.congr heq', ?_⟩; unfold GasGround.expectation
  rw [← integral_congr_ae heq', ← Finset.prod_congr rfl (fun j _ => integral_congr_ae (heq j))]
  refine he.trans_eq ?_
  have hr : Real.exp (2 * I.card) = Real.exp I.card * Real.exp 1 ^ I.card := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  have hd : R.params.rt * D / 2 ^ 7 = 4 * d := by unfold d; ring
  rw [← hK, hr, hd]
  simp only [scale, lowerSizeConst, Finset.prod_mul_distrib, Finset.prod_const]; ring
end YangMills.Construction.ResponseInTheExpansion.Decorrelation
end
