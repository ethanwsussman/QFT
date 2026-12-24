import YangMills.Response.Observables.PriceOfTheZeroScore
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Contours.CountFloorCanBeMet
open scoped Quaternion Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open MeasureTheory
namespace YangMills.Construction.HullsInEveryVolume
def functionalBoundByLumpPrice : Prop :=
  ∀ (ℓ : TorusLumps.StepParameters) (t : ℕ) (x : ℝ) (D : TorusLumps.TorusFunctional) (f : TorusLumps.LocalDensity)
    (Λ : TorusLumps.LabelSpace)
    (Dq : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) →
      Finset (TorusFields.TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusFields.TorusSite n → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) →
      (Y → Λ.Ω) → ℝ),
    ℓ.Admissible → 1 ≤ ℓ.E → 0 < x → 4 * ℓ.n₀ + 2 ^ 16 ≤ TorusLumps.clusterRange x →
    TorusLumps.ColdExpansion ℓ t x D f →
    TorusLumps.HullExpansion ℓ t x D f Λ Dq Φ φ → ∀ (n : ℕ) [NeZero n], TorusLumps.IsBlockTorusSide ℓ n →
    ∀ W : TorusFields.TorusField n,
      D n W ≤ (2 : ℝ) ^ Fintype.card (TorusFields.TorusSite n) * (D n (TorusFields.trivialField n) *
        Real.exp (2 * ℓ.E * Fintype.card (TorusFields.TorusSite n) -
        x * TorusFields.actionAtLevel ℓ.coupling ℓ.side t
          (Finset.univ \ TorusLumps.thickening LumpContours.lumpRange (TorusLumps.torusHotSites ℓ W)) W -
        x * ℓ.κ * ℓ.threshold ^ 2 * ((TorusLumps.torusHotLumps ℓ W).card : ℝ)))
open TorusLumps TorusFields BlockAverages LumpContours
-- Hull
variable {ℓ : StepParameters} {t : ℕ} {x : ℝ} {D : TorusFunctional} {f : LocalDensity} {n : ℕ} [NeZero n]
  {Λ : LabelSpace} {Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
  {Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ}
  {φ : (n : ℕ) → TorusSite n → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ}
theorem _root_.YangMills.Construction.TorusLumps.sum_over_finsets_le {α : Type*} [Fintype α]
    (S : Finset (Finset α)) {w : Finset α → ENNReal} {M : ENNReal} (hw : ∀ Y ∈ S, w Y ≤ M) :
    ∑ Y ∈ S, w Y ≤ ENNReal.ofReal ((2 : ℝ) ^ Fintype.card α) * M := by
  refine (Finset.sum_le_card_nsmul _ _ _ hw).trans ?_
  rw [nsmul_eq_mul]; apply mul_le_mul_left
  have hc : S.card ≤ 2 ^ Fintype.card α := (Finset.card_le_univ _).trans (by rw [Fintype.card_finset])
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; exact_mod_cast hc
theorem _root_.YangMills.Construction.TorusLumps.scoredHullLabelIntegral_le_of_density (hE : 0 ≤ ℓ.E)
    (hh : HullExpansion ℓ t x D f Λ Dq Φ φ) {s : Λ.Ω → ℝ}
    (hprice : WeightedResponses.PriceBoundsScore ℓ x Λ Φ φ s) (hs : IsBlockTorusSide ℓ n)
    (W : TorusField n) (Y : Finset (TorusSite n)) (hY : IsHullState ℓ (clusterRange x) W Y)
    (hD0 : 0 ≤ D n (trivialField n)) (paidAction q : ℝ)
    (hact : paidAction ≤ x * actionAtLevel ℓ.coupling ℓ.side t (Finset.univ \ TorusLumps.thickening lumpRange (torusHotSites ℓ W)) W)
    (hq : q ≤ x * ℓ.κ * ℓ.threshold ^ 2 * (((torusHotLumps ℓ W).filter (· ⊆ Y)).card : ℝ) +
      ℓ.κ₁ * x * ℓ.threshold ^ 2 * (excessLength ℓ (clusterRange x) Y W : ℝ))
    (hfar : ∀ (ω : Y → Λ.Ω) (y : TorusSite n), (∀ X ∈ chainComponents (clusterRange x) Y, Φ n W Y ω X ≠ 0) →
      (∀ z ∈ Y, (clusterRange x : ℝ) / 4 ≤ (TorusFields.supDist y z : ℝ)) → φ n y W Y ω ≤ 2 * ℓ.E) :
    ∫⁻ ω, ENNReal.ofReal (Dq n W Y ω * Real.exp (∑ y : Y, s (ω y))) ∂(Measure.pi fun _ : Y => Λ.μ) ≤
      ENNReal.ofReal (D n (trivialField n) * Real.exp (2 * ℓ.E * Fintype.card (TorusSite n) - paidAction - q)) := by
  set A : ℝ := actionAtLevel ℓ.coupling ℓ.side t (Finset.univ \ TorusLumps.thickening lumpRange (torusHotSites ℓ W)) W with hA
  set c : ℝ := D n (trivialField n) * Real.exp (2 * ℓ.E * Fintype.card (TorusSite n) - paidAction) with hcdef
  have hc0 : 0 ≤ c := by positivity
  by_cases hne : Nonempty (Y → Λ.Ω)
  · obtain ⟨ω₀⟩ := hne
    obtain ⟨P, hP, hU⟩ : ∃ P : Finset (Finset (TorusSite n)), chainComponents (clusterRange x) Y = P ∧ P.biUnion id = Y :=
      ⟨_, rfl, biUnion_chainComponents⟩
    subst Y; let Y := P.biUnion id
    have hp := hprice.price n hs W Y ω₀ (chainComponents (clusterRange x) Y) hY subset_rfl
      (fun X hX => absurd (Finset.mem_sdiff.mp hX).1 (Finset.mem_sdiff.mp hX).2)
    rw [hP] at hp hfar
    have hgl (ν : Y → Λ.Ω) : glueLabel (P.biUnion id) (P.biUnion id) ω₀ ν = ν :=
      funext fun z => by simp only [glueLabel]; rw [dif_pos z.2]
    simp only [Y, hgl] at hp; refine le_trans ?_ ((mul_le_mul_right hp (ENNReal.ofReal c)).trans ?_)
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun ω => ?_
      open Classical in rcases Decidable.em (∃ X ∈ P, Φ n W (P.biUnion id) ω X = 0) with ⟨X, hX, h0⟩ | hz
      · rw [hh.form n hs W Y ω hY, hP, Finset.prod_eq_zero hX h0, mul_zero, zero_mul]; simp
      · simp only [ite_eq_right hz]; push Not at hz
        rw [← ENNReal.ofReal_mul hc0]; apply ENNReal.ofReal_le_ofReal
        rw [hh.form n hs W Y ω hY, hP]
        set near := Finset.univ.filter (fun y : TorusSite n =>
                ∃ z ∈ P.biUnion id, (supDist y z : ℝ) < (clusterRange x : ℝ) / 4) with hnear
        let far := Finset.univ.filter (fun y : TorusSite n =>
          ¬ ∃ z ∈ P.biUnion id, (supDist y z : ℝ) < (clusterRange x : ℝ) / 4)
        have hsplit : ∑ y, φ n y W Y ω = ∑ y ∈ near, φ n y W Y ω + ∑ y ∈ far, φ n y W Y ω :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hfarsum : ∑ y ∈ far, φ n y W Y ω ≤ 2 * ℓ.E * Fintype.card (TorusSite n) := by
          refine (Finset.sum_le_card_nsmul _ _ (2 * ℓ.E) ?_).trans ?_
          · intro y hy; have hy2 := (Finset.mem_filter.mp hy).2
            push Not at hy2; exact hfar ω y hz hy2
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ far)) (by positivity)
        have hprod : 0 ≤ ∏ X ∈ P, Φ n W Y ω X := Finset.prod_nonneg fun X _ => hh.factor_nonneg n hs W Y ω X
        have hexp : Real.exp (-x * A + ∑ y, φ n y W Y ω) ≤
            Real.exp (2 * ℓ.E * Fintype.card (TorusSite n) - paidAction) * Real.exp (∑ y ∈ near, φ n y W Y ω) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          rw [hsplit]; linarith
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hD0) hprod) (Real.exp_pos _).le).trans_eq ?_
        rw [hcdef]; ring
    · rw [← ENNReal.ofReal_mul hc0, hcdef, mul_assoc, ← Real.exp_add]; apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hq])) hD0
  · have : IsEmpty (Y → Λ.Ω) := not_nonempty_iff.mp hne; simp
end YangMills.Construction.HullsInEveryVolume
