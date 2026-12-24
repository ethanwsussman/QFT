import YangMills.Polymers.Contours.ColdExpansionOfTheImage
import YangMills.Response.Contours.NumbersOfTheStepAreFiniteProof
import YangMills.Response.Contours.ThreeFactsOfAnExpansionProof
import YangMills.Response.Observables.SubtractingACurvatureFamily
namespace YangMills.Construction.TorusLumps.DensityExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
-- Weight
theorem weight_eq_expansionWeight (ℓ : StepParameters) (m : ℕ) : ℓ.weight m = expansionWeight ℓ.rt ℓ.n₁ m := by
  simp only [StepParameters.weight, StepParameters.weightRate, expansionWeight]
attribute [local irreducible] StepParameters.weight expansionWeight
theorem exp_le_weightGrowthSup_div (ℓ : StepParameters) (hrt : 0 < ℓ.rt) (hn : 0 < ℓ.n₁) (m : ℕ) (κ : ℝ)
    (hκ : 2 * (ℓ.rt / 2 ^ 10) ≤ κ) : Real.exp (-(κ * m)) ≤ weightGrowthSup ℓ.rt ℓ.n₁ / ℓ.weight m := by
  obtain ⟨_, _, _, bound, _⟩ := PotentialSums.potentialSumsFinite ℓ.rt ℓ.n₁ hrt hn
  have hpos := WilsonExpansion.weight_pos ℓ m; rw [le_div_iff₀ hpos, mul_comm, weight_eq_expansionWeight]
  rw [weight_eq_expansionWeight] at hpos; refine le_trans (mul_le_mul_of_nonneg_left ?_ hpos.le) (bound m)
  rw [Real.exp_le_exp, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg _)

open ResponseInTheExpansion (TermBounds)
open ResponseInTheExpansion.TermCalculus (termBounds_add termBounds_mono)

section Requirements
variable {ℓ : StepParameters}
theorem trivialField_isCold (hσ : 0 < ℓ.threshold) (n : ℕ) : IsCold ℓ.threshold (trivialField n) :=
  _root_.YangMills.Construction.TorusFields.isCold_trivialField_of_pos hσ _
theorem localComparison_centered {h : LocalDensity} {e : ℕ → ℝ} (hσ : 0 < ℓ.threshold)
    (hc : LocalComparison ℓ h e) (he : ∀ m, 0 ≤ e m) : LocalComparison ℓ (centeredFamily h) fun m => 2 * e m := by
  intro n n' _ _ hn hn' y y' W W' m h2 h2' cW cW' ag k bb X hk hbox hu
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have A := hc n n' hn hn' y y' W W' m h2 h2' cW cW' ag 0 bb X hk hbox hu
    have B := hc n n' hn hn' y y' (trivialField n) (trivialField n') m h2 h2' (trivialField_isCold hσ n)
      (trivialField_isCold hσ n') (fun _ _ => rfl) 0 bb X hk hbox hu
    rw [TorusLumps.mixedDeriv_of_fin_zero, TorusLumps.mixedDeriv_of_fin_zero] at A B
    rw [TorusLumps.mixedDeriv_of_fin_zero, TorusLumps.mixedDeriv_of_fin_zero]
    simp only [centeredFamily, centered]; rw [abs_le] at A B ⊢
    constructor <;> linarith [A.1, A.2, B.1, B.2]
  · have A := hc n n' hn hn' y y' W W' m h2 h2' cW cW' ag k bb X hk hbox hu
    unfold centeredFamily centered
    simp only [mixedDeriv_sub_const hk1]; linarith [he m]
theorem mul_exp_bound (hf : ℓ.Admissible) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 2 * (ℓ.rt / 2 ^ 10) ≤ κ) (m : ℕ) :
    B * Real.exp (-(κ * m)) ≤ weightGrowthSup ℓ.rt ℓ.n₁ * B / ℓ.weight m := by
  rw [mul_comm _ B, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_weightGrowthSup_div ℓ hf.rt_pos hf.n₁_pos m κ hκ) hB

/-- Bound a density from decay and an uncentered comparison at any two rates. -/
theorem termBounds_of_plain (hf : ℓ.Admissible) {B : ℝ} {f : LocalDensity} {d l : ℕ → ℝ}
    (hp : IsAdmissibleDensity ℓ f) (hd : DerivDecay ℓ f fun _ => d) (hl : LocalComparison ℓ f l) (hl₀ : ∀ m, 0 ≤ l m)
    (hD : ∀ m, d m ≤ B / ℓ.weight m) (hL : ∀ m, l m ≤ B / ℓ.weight m) : TermBounds ℓ B B (2 * B) f := by
  refine ⟨hp, ?_, ?_⟩
  · intro n _ hn y W hW k c X h1 h3 hX
    simp only [ite_self]; exact (hd n hn y W hW k c X h1 h3 hX).trans (hD _)
  · have hc := localComparison_centered hf.σ_pos hl hl₀
    intro n n' _ _ hn hn' y y' W W' m h2 h2' hW hW' ag k c X hk hb hu
    dsimp only; rw [mul_div_assoc]
    exact (hc n n' hn hn' y y' W W' m h2 h2' hW hW' ag k c X hk hb hu).trans
      (mul_le_mul_of_nonneg_left (hL m) (by norm_num))

end Requirements

section Sum
variable {ℓ : StepParameters} {n : ℕ}
theorem mixedDeriv_sumOfFour {u s τ g : LocalDensity} (y : TorusSite n) (W : TorusField n)
    {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3)
    (hu : ContDiffThreeAt (u n y) W) (hs : ContDiffThreeAt (s n y) W)
    (hτ : ContDiffThreeAt (τ n y) W) (hg : ContDiffThreeAt (g n y) W) : mixedDeriv (sumOfFour u s τ g n y) W c X =
      mixedDeriv (u n y) W c X + mixedDeriv (s n y) W c X + mixedDeriv (τ n y) W c X + mixedDeriv (g n y) W c X := by
  have hu' := hu k c X; have hs' := hs k c X
  have hτ' := hτ k c X; unfold sumOfFour
  rw [mixedDeriv_add (fun V => u n y V + s n y V + τ n y V) (g n y) W c X hk ((hu'.add hs').add hτ') (hg k c X),
    mixedDeriv_add (fun V => u n y V + s n y V) (τ n y) W c X hk (hu'.add hs') hτ',
    mixedDeriv_add (u n y) (s n y) W c X hk hu' hs']

/-- The same coefficient controls comparison and decay. Only the third derivative
needs the larger energy constant. -/
noncomputable def fourDensityBound (ℓ : StepParameters) (Cs CE ε e x E : ℝ) : ℝ :=
  2 * Cs * weightGrowthSup ℓ.rt ℓ.n₁ + E / 16 + CE * x ^ (-(1 / 2 : ℝ)) * weightGrowthSup ℓ.rt ℓ.n₁ + 2 * ε + e

theorem sumOfFour_bounds (hF : ℓ.Admissible) {Cs CE ε e x : ℝ}
    {u s τ g : LocalDensity} (hCs : 0 ≤ Cs) (hCE : 0 ≤ CE) (hε : 0 ≤ ε) (hx : 0 ≤ x)
    (H : ExpansionDensityBounds ℓ Cs CE ε e x u s τ g) : IsAdmissibleDensity ℓ (sumOfFour u s τ g) ∧
    (DerivDecay ℓ (sumOfFour u s τ g) fun k m =>
      fourDensityBound ℓ Cs CE ε e x (if k = 3 then ℓ.E₃ else ℓ.E) / ℓ.weight m) ∧
    LocalComparison ℓ (centeredFamily (sumOfFour u s τ g)) fun m =>
      fourDensityBound ℓ Cs CE ε e x ℓ.E / ℓ.weight m := by
  set G := weightGrowthSup ℓ.rt ℓ.n₁
  have hG : 0 ≤ G := le_trans zero_le_one (PotentialSums.potentialSumsFinite ℓ.rt ℓ.n₁ hF.rt_pos hF.n₁_pos).2.2.2.2.2.2
  let D := CE * x ^ (-(1 / 2 : ℝ))
  have hD : 0 ≤ D := mul_nonneg hCE (Real.rpow_nonneg hx _)
  have hu : TermBounds ℓ (G * Cs) (G * Cs) (2 * (G * Cs)) u := termBounds_of_plain hF H.admissible_u H.decay_u H.local_u
      (fun _ => mul_nonneg hCs (Real.exp_pos _).le)
      (mul_exp_bound hF hCs (κ := ℓ.rt / 2 ^ 6) (by linarith [hF.rt_pos]))
      (mul_exp_bound hF hCs (κ := ℓ.rt / 2 ^ 9) (by linarith))
  have hτ := termBounds_of_plain (B := ε) hF H.admissible_τ H.decay_τ H.local_τ
    (fun m => div_nonneg hε (WilsonExpansion.weight_pos ℓ m).le) (fun _ => le_rfl) (fun _ => le_rfl)
  have hg : TermBounds ℓ e e e g := ⟨H.admissible_g, by simpa only [ite_self] using H.decay_g, H.local_g⟩
  have hs : TermBounds ℓ (2⁻¹ ^ 6 * ℓ.E + G * D) (2⁻¹ ^ 6 * ℓ.E₃ + G * D) (2⁻¹ ^ 4 * ℓ.E) s := by
    refine ⟨H.admissible_s, ?_, H.local_s⟩; intro n _ hn y W hW k c X hk1 hk3 hX
    refine (H.decay_s n hn y W hW k c X hk1 hk3 hX).trans ?_
    have h := mul_exp_bound hF hD (κ := ℓ.rt / 2 ^ 6) (by linarith [hF.rt_pos]) (supportDiam y c)
    dsimp only
    split_ifs <;> rw [add_div] <;> exact add_le_add le_rfl h
  have h : TermBounds ℓ (fourDensityBound ℓ Cs CE ε e x ℓ.E) (fourDensityBound ℓ Cs CE ε e x ℓ.E₃)
      (fourDensityBound ℓ Cs CE ε e x ℓ.E) (sumOfFour u s τ g) := by
    unfold fourDensityBound
    have h₁ := mul_nonneg hG hCs; have h₂ := mul_nonneg hG hD
    refine termBounds_mono ?_ ?_ ?_ (termBounds_add (termBounds_add (termBounds_add hu hs) hτ) hg)
    all_goals
      dsimp only [G, D] at h₁ h₂ ⊢; norm_num; linarith [hF.E_pos, hF.E₃_pos]
  refine ⟨h.admissible, ?_, h.centered_compare⟩; intro n _ hn y W hW k c X h1 h3 hX
  have hd := h.derivDecay n hn y W hW k c X h1 h3 hX; dsimp only at hd ⊢
  split_ifs at hd ⊢ <;> exact hd
end Sum

-- Main
variable {ℓ : StepParameters} {t : ℕ} {x b Cs CE ε e Na : ℝ} {Dp : TorusFunctional} {u s τ g a : LocalDensity}

theorem weightGrowthSup_terms_le (H : ColdExpansionHypotheses ℓ t x b Cs CE ε e Na Dp u s τ g a) :
    2 * Cs * weightGrowthSup ℓ.rt ℓ.n₁ + baseConstant Cs ℓ.rt * (weightGrowthSup ℓ.rt ℓ.n₁ * Na) ≤ ℓ.E / 4 := by
  have hf0 : 0 ≤ baseConstant Cs ℓ.rt := le_trans (abs_nonneg _) H.abs_b_le
  have hE := H.E_eq; unfold expansionConstant at hE; nlinarith [hf0]
theorem coldExpansionOfDensities_holds : ColdExpansionOfDensities := fun ℓ t x b Cs CE ε e Na Dp u s τ g a H => by
  have hE := H.admissible.E_pos; have h₃ := H.admissible.E₃_pos
  let η := ℓ.E / ℓ.E₃; have hη : 0 < η := div_pos hE h₃
  have hη₁ : η ≤ 1 := (div_le_one h₃).mpr H.E_le
  have hratio : ℓ.E / η = ℓ.E₃ := by unfold η; field_simp
  set G := weightGrowthSup ℓ.rt ℓ.n₁
  have hG : 0 ≤ G := le_trans zero_le_one
    (PotentialSums.potentialSumsFinite ℓ.rt ℓ.n₁ H.admissible.rt_pos H.admissible.n₁_pos).2.2.2.2.2.2
  have hbudget := weightGrowthSup_terms_le H; have hNa := mul_nonneg hG H.Na_nonneg
  have hbase := le_trans (abs_nonneg _) H.abs_b_le
  have hb : |b| * (G * Na) ≤ ℓ.E / 2 := by
    refine (mul_le_mul_of_nonneg_right H.abs_b_le hNa).trans ?_; linarith [mul_nonneg H.Cs_nonneg hG]
  have hbound {E : ℝ} (h : ℓ.E ≤ E) : fourDensityBound ℓ Cs CE ε e x E ≤ 1 / 2 * E := by
    unfold fourDensityBound; linarith [mul_nonneg hbase hNa, H.small, H.e_nonneg]
  obtain ⟨hadm, hd, hl⟩ := sumOfFour_bounds H.admissible H.Cs_nonneg H.CE_nonneg
    H.ε_nonneg H.x_nonneg H.densityBounds
  have half : WeightedResponses.HalfDensityBounds ℓ ℓ.E η (sumOfFour u s τ g) := by
    refine ⟨hadm, ?_, ?_⟩
    · intro n _ hn y W hc k c X hk₁ hk₃ hu; rw [hratio]
      refine (hd n hn y W hc k c X hk₁ hk₃ hu).trans
        (div_le_div_of_nonneg_right (hbound ?_) (WilsonExpansion.weight_pos ℓ _).le)
      split
      · exact H.E_le
      · exact le_rfl
    · intro n n' _ _ hn hn' y y' W W' m h h' hc hc' hag k c X hk hbox hu
      exact (hl n n' hn hn' y y' W W' m h h' hc hc' hag k c X hk hbox hu).trans
        (div_le_div_of_nonneg_right (hbound le_rfl) (WilsonExpansion.weight_pos ℓ _).le)
  have bounds := WeightedResponses.coldDensityBounds_sub_of_half H.admissible hE.le hη hη₁
    half H.family hb H.form_sum H.form_family
  rw [hratio] at bounds
  have form := WeightedResponses.hasCurvatureForm_sub_const_mul (e := b) H.admissible
    hadm.smooth H.family.smooth H.form_sum H.form_family
  have zero (A A' : Fin 4 → Fin 4 → imaginaryQuaternions) (hA : ∀ μ ν, A μ ν = -A ν μ) (hA' : ∀ μ ν, A' μ ν = -A' ν μ) :=
    form.2 A A' hA hA'
  simp only [mul_one, sub_self, zero_mul] at zero
  refine ⟨H.positive, bounds.smooth, bounds.gauge, bounds.translation, @fun n _ hn V hV => ?_, bounds.decay,
    bounds.local_density, zero⟩
  have eq (y : TorusSite n) : centered (densitiesLessMultiple u s τ g a b) n y V =
      centered (sumOfFour u s τ g) n y V - b * centered a n y V := by
    simp only [centered, densitiesLessMultiple]; ring
  simp only [eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [H.log_eq n hn V hV, H.sum_eq_action n hn V hV]; ring
end YangMills.Construction.TorusLumps.DensityExpansion
