import YangMills.Expansion.Bounds.CutoffLawsOnSegmentsProof
import YangMills.Expansion.Bounds.TheBirthsBetweenProof
import YangMills.Expansion.Coupling.ValueOfTheDensityOfTheStepOnTwoToriAtParametersProof
import YangMills.Expansion.Bounds.ExpansionsOfAFamilyAboveTheStar
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison Estimates ConvexObservables
  CellCounting SummableBounds FamilyNorms
/-- One multiplicity bound controls every bond, cell and site sum, also at faster decay. -/
theorem frameDecaySums (hW : _root_.YangMills.Construction.CellCounting.ExpDecaySumBounded)
    (hBd : cellBondsCardStatement) (L : ℕ) (κ : ℝ) : ∃ W : ℝ, 0 ≤ W ∧ (0 < κ → Odd L → ∀ r ≥ κ,
      (∀ F : BlockFrame, F.blockSide = L → (∀ i, 2 ≤ F.extent i) → ∀ z : F.Cell,
        ∑ b, Real.exp (-(r * bondDistToCell z b)) ≤ W) ∧
      (∀ (F : BlockFrame) [Fintype F.Cell] (z : F.Cell), ∑ y : F.Cell, Real.exp (-(r * (cellSupDist y z : ℝ))) ≤ W) ∧
      (SitesPerCellLePow → ∀ F : BlockFrame, F.blockSide = L → (∀ i, 2 ≤ F.extent i) → ∀ z : F.Cell,
        ∑ y ∈ sitesOfCells (finiteCells F) F.depth, Real.exp (-(r * (cellSupDist (enclosingCell y) z : ℝ))) ≤ W)) := by
  choose! W _ hsum using hW
  refine ⟨max 0 (W (4 * L ^ 4 + 1) κ), le_max_left _ _, fun hκ hodd r hr => ?_⟩
  have bound (F : BlockFrame) {ι : Type} [Fintype ι] (y : ι → F.Cell)
      (hy : ∀ z, (Finset.univ.filter fun b => y b = z).card ≤ 4 * L ^ 4 + 1) (z : F.Cell) :
      ∑ b, Real.exp (-(r * (cellSupDist (y b) z : ℝ))) ≤ max 0 (W (4 * L ^ 4 + 1) κ) := by
    refine le_trans ?_ ((hsum _ κ hκ F ι y hy z).trans (le_max_right _ _))
    exact Finset.sum_le_sum fun b _ => BlockComparison.exp_neg_mul_le_of_le hr (Nat.cast_nonneg _)
  refine ⟨fun F hL h2 z => ?_, fun F _ z => ?_, fun hSi F hL h2 z => ?_⟩
  · refine bound F (fun b : FrameChordBond F => enclosingCell b.1.1) (fun c => ?_) z
    have h := hBd F (hL ▸ hodd) h2 c; rw [hL] at h; exact h.trans (Nat.le_succ _)
  · refine bound F id (fun c => le_trans (Finset.card_le_one.2 ?_) (Nat.le_add_left 1 _)) z
    exact fun a ha b hb => (Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm
  · rw [← Finset.sum_coe_sort]
    refine bound F (fun y : ↥(sitesOfCells (finiteCells F) F.depth) => enclosingCell y.1) (fun c => ?_) z
    have h := hSi F (finiteCells F) (hL ▸ hodd) h2 c; rw [hL] at h
    exact h.trans (show L ^ 4 ≤ 4 * L ^ 4 + 1 by omega)

namespace TorusComparison.BlockExpansionAdmissibility
open WeightedResponses.GradientMoves (AdmissibleBallLaw)
open Interpolation.CoordinateExtension (extendByZeroCLM extendByZeroCLM_apply)
variable {F : BlockFrame} {ι : Type} [Fintype ι] [DecidableEq ι] in
theorem contDiffOn_comp_extendByZero {ρ : ℝ} (hρ : 0 < ρ)
    {A : StepVariable (finiteCells F) → ℝ} (hA : ContDiffOn ℝ 1 A {ζ | ∀ b, ‖ζ b‖ < ρ})
    {j : ι → FrameChordBond F} (hj : Function.Injective j) (Λ : Finset ι) :
    ContDiffOn ℝ 1 (fun ζ => A (Interpolation.extendByZero j Λ ζ)) {ζ | ∀ b, ‖ζ b‖ < ρ} := by
  have he : (fun ζ => A (Interpolation.extendByZero j Λ ζ)) = A ∘ extendByZeroCLM j Λ :=
    funext fun ζ => by simp only [Function.comp_apply, extendByZeroCLM_apply]
  rw [he]; refine hA.comp (extendByZeroCLM j Λ).contDiff.contDiffOn fun ζ hζ => ?_
  change ∀ b, ‖extendByZeroCLM j Λ ζ b‖ < ρ
  simpa only [extendByZeroCLM_apply] using! CoordinateExtension.norm_extendByZero_lt j Λ hj hρ ζ hζ
-- One Torus
variable {F : BlockFrame} {T : StepParameters}
theorem _root_.YangMills.SharedProofs.sum_exp_comp_injective_le {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : F.Cell} {j : ι → ↥(chordBonds (finiteCells F))} (hj : Function.Injective j) : ∑ i, Real.exp
    (-(κ * bondDistToCell Y (j i))) ≤ ∑ b : ↥(chordBonds (finiteCells F)), Real.exp (-(κ * bondDistToCell Y b)) := by
  exact BlockComparison.sum_comp_le_sum_of_injective j hj
    (fun b => Real.exp (-(κ * bondDistToCell Y b))) (fun _ => (Real.exp_pos _).le)
theorem sum_exp_outside_le {κ W : ℝ} (hκ : 0 < κ) (Y : F.Cell) (q : ℕ)
    (hW : ∑ b : ↥(chordBonds (finiteCells F)), Real.exp (-(κ * bondDistToCell Y b)) ≤ W) :
    (∑ b : ↥(chordBonds (finiteCells F)), if b ∈ bondsNearCell Y q then (0 : ℝ) else
      Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b))) ≤ Real.exp (-(4 * κ * q)) * W := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (Real.exp_pos _).le); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_; split_ifs with hb
  · positivity
  · rw [← Real.exp_add, Real.exp_le_exp]
    have hd : q < 2 * cellSupDist (enclosingCell b.1.1) Y := lt_of_not_ge fun h => hb (by simp [bondsNearCell, h])
    have hd' : (q : ℝ) < 2 * bondDistToCell Y b := by unfold bondDistToCell; exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_left hd'.le hκ.le, mul_nonneg hκ.le (Nat.cast_nonneg (α := ℝ) q)]
end TorusComparison.BlockExpansionAdmissibility
namespace WeightedResponses.GradientMoves
section Moves
variable {F : BlockFrame}
theorem localSqNorm_mono (κ : ℝ) (Y : F.Cell) {η η' : StepVariable (finiteCells F)} (h : ∀ b, ‖η' b‖ ≤ ‖η b‖) :
    localSqNorm κ Y η' ≤ localSqNorm κ Y η :=
  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h b) 2) (Real.exp_pos _).le
theorem abs_sub_extendByZero_le {ρ x κ g₀ g₁ : ℝ} (hρ : 0 < ρ) {Y : F.Cell} {A : StepVariable (finiteCells F) → ℝ}
    (hA : IsMoveWithGradient ρ x κ g₀ g₁ Y A) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hx : 0 ≤ x)
    (Λ : Finset (FrameChordBond F)) {η : StepVariable (finiteCells F)} (hη : ∀ b, ‖η b‖ < ρ) :
    |A η - A (_root_.YangMills.Construction.Interpolation.extendByZero id Λ η)| ≤ ∑ b, if b ∈ Λ then 0 else
      (g₀ + g₁ * (x * Real.sqrt (localSqNorm κ Y η))) * Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b)) * ‖η b‖ := by
  let P := Interpolation.extendByZero id Λ η
  have hP (b) : P b = if b ∈ Λ then η b else 0 := by
    simp only [P, Interpolation.extendByZero, id]; rw [Finset.sum_ite_eq' Λ b]
  have hcomp (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (b) : ‖(P + v • (η - P)) b‖ ≤ ‖η b‖ := by
    by_cases hb : b ∈ Λ
    · simp [hP, hb]
    · simpa only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hP, if_neg hb, sub_zero, zero_add] using
        IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hv (η b)
  refine (LocalCalculus.abs_sub_le_sum_bondGradNorm hρ hA.smooth hη
    (CoordinateExtension.norm_extendByZero_lt id Λ Function.injective_id hρ η hη)
    (fun b => (g₀ + g₁ * (x * Real.sqrt (localSqNorm κ Y η))) *
      Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b))) ?_).trans_eq ?_
  · intro v hv b; have hsq := Real.sqrt_le_sqrt (localSqNorm_mono κ Y (hcomp v hv))
    refine (hA.gradient_le _ (fun i => (hcomp v hv i).trans_lt (hη i)) b).trans ?_
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hx) hg₁) _) (Real.exp_pos _).le
  · refine Finset.sum_congr rfl fun b _ => ?_; change _ * ‖η b - P b‖ = _
    by_cases hb : b ∈ Λ <;> simp [hP, hb]
end Moves
section Expectations
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x c : ℝ} {p : ℝ → ℝ} {Φ : BondField ι → ℝ}
  {μ : Measure (BondField ι)}
theorem rpow_neg_half_sq {x : ℝ} (hx : 0 < x) : (x ^ (-(1 / 2) : ℝ)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_neg_one]
theorem AdmissibleBallLaw.exists_majorant (h : AdmissibleBallLaw ρ p x c Φ μ) {S : BondField ι → ℝ} {s g₀ g₁ : ℝ}
    (hx : 0 < x) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hS : Integrable S μ) (hS0 : ∀ η, 0 ≤ S η)
    (hSi : ∫ η, S η ∂μ ≤ s / x) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ R : BondField ι → ℝ, Integrable R μ ∧ (∀ η, ∑ i, a i * ((g₀ + g₁ * (x * Real.sqrt (S η))) * ‖η i‖) ≤ R η) ∧
      ∫ η, R η ∂μ ≤ (∑ i, a i) * (g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + c) / 2) + g₁ * ((s + c) / 2)) := by
  have hprob := h.isProbability
  set t : ℝ := x ^ (-(1 / 2) : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx _
  have ht2 : t ^ 2 = x⁻¹ := rpow_neg_half_sq hx
  let r : ι → BondField ι → ℝ := fun i η => g₀ * t / 2 + (g₀ / (2 * t) + g₁ * x / 2) * ‖η i‖ ^ 2 + g₁ * x / 2 * S η
  have hr (i) : Integrable (r i) μ :=
    ((integrable_const _).add ((h.integrable_norm_sq i).const_mul _)).add (hS.const_mul _)
  have hri (i) : ∫ η, r i η ∂μ ≤ g₀ * t * ((1 + c) / 2) + g₁ * ((s + c) / 2) := by
    have i1 := (h.integrable_norm_sq i).const_mul (g₀ / (2 * t) + g₁ * x / 2)
    have i2 : Integrable (fun η : BondField ι =>
        g₀ * t / 2 + (g₀ / (2 * t) + g₁ * x / 2) * ‖η i‖ ^ 2) μ := (integrable_const _).add i1
    unfold r
    rw [integral_add i2 (hS.const_mul (g₁ * x / 2)), integral_add (integrable_const _) i1, integral_const,
      integral_const_mul, integral_const_mul, probReal_univ, one_smul]
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.moment_le i) (by positivity)))
      (mul_le_mul_of_nonneg_left hSi (by positivity))).trans_eq ?_
    have eq : g₀ / (2 * t) * (c / x) = g₀ * t * c / 2 := by rw [div_eq_mul_inv c, ← ht2]; field_simp
    rw [add_mul, eq]; field_simp; ring
  refine ⟨fun η => ∑ i, a i * r i η, integrable_finsetSum _ fun i _ => (hr i).const_mul _, fun η => ?_, ?_⟩
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
    have hq2 : Real.sqrt (S η) ^ 2 = S η := Real.sq_sqrt (hS0 η)
    have p1 : ‖η i‖ ≤ t / 2 + ‖η i‖ ^ 2 / (2 * t) := by field_simp; nlinarith [sq_nonneg (‖η i‖ - t)]
    have p2 : Real.sqrt (S η) * ‖η i‖ ≤ (S η + ‖η i‖ ^ 2) / 2 := by nlinarith [sq_nonneg (Real.sqrt (S η) - ‖η i‖)]
    simp only [r]; have q1 := mul_le_mul_of_nonneg_left p1 hg₀
    have q2 := mul_le_mul_of_nonneg_left p2 (mul_nonneg hg₁ hx.le)
    have e : g₀ / (2 * t) * ‖η i‖ ^ 2 = g₀ * (‖η i‖ ^ 2 / (2 * t)) := by ring
    nlinarith
  · rw [integral_finsetSum _ fun i _ => (hr i).const_mul _, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [integral_const_mul] using! mul_le_mul_of_nonneg_left (hri i) (ha i)
end Expectations
section Gradient
variable {F : BlockFrame} {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x c : ℝ} {p : ℝ → ℝ} {Φ : BondField ι → ℝ}
  {μ : Measure (BondField ι)}
/-- A single weighted second-moment estimate controls full and restricted fields. -/
private theorem weightedMoment (h : AdmissibleBallLaw ρ p x c Φ μ) (hc : 0 ≤ c) (hx : 0 < x)
    {w : ι → ℝ} {W : ℝ} (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≤ W) :
    Integrable (fun ζ => ∑ i, w i * ‖ζ i‖ ^ 2) μ ∧ ∫ ζ, (∑ i, w i * ‖ζ i‖ ^ 2) ∂μ ≤ W * c / x := by
  rw [mul_div_assoc]; exact weighted_integral_sum_le (div_nonneg hc hx.le) hw hW h.integrable_norm_sq h.moment_le
theorem hasGradientBound_comp (h : AdmissibleBallLaw ρ p x c Φ μ) (hρ : 0 < ρ) (hc : 0 ≤ c) (hx : 0 < x)
    {κ g₀ g₁ : ℝ} (hκ : 0 ≤ κ) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) {Y : F.Cell} {A : StepVariable (finiteCells F) → ℝ}
    (hA : IsMoveWithGradient ρ x κ g₀ g₁ Y A) {j : ι → (FrameChordBond F)}
    (hj : Function.Injective j) (Λ : Finset ι) {W : ℝ}
    (hW : ∑ b : FrameChordBond F, Real.exp (-(2 ^ 6 * κ * bondDistToCell Y b)) ≤ W)
    {dZ : ι → ℝ} (hd : ∀ i, dZ i = bondDistToCell Y (j i)) {hh : ℝ}
    (hbig : 2 * (g₀ ^ 2 + g₁ ^ 2 * x * (W * c)) ≤ x * hh ^ 2) :
    HasGradientBound ρ (cutoffFactor ρ p) Φ x κ hh dZ (fun ζ => A (_root_.YangMills.Construction.Interpolation.extendByZero j Λ ζ)) := by
  obtain ⟨M, hM⟩ := hA.bounded
  have hprob := h.isProbability
  let w (i : ι) := Real.exp (-(2 ^ 6 * κ * bondDistToCell Y (j i)))
  let S (ζ : BondField ι) := ∑ i, w i * ‖ζ i‖ ^ 2
  have hw : ∑ i, w i ≤ W := (SharedProofs.sum_exp_comp_injective_le hj).trans hW
  obtain ⟨hS1, hS2⟩ := weightedMoment (w := w) h hc hx (fun _ => (Real.exp_pos _).le) hw
  have iS : Integrable (fun ζ => g₁ ^ 2 * x ^ 2 * S ζ) μ := hS1.const_mul _
  let G (ζ : BondField ι) := 2 * (g₀ ^ 2 + g₁ ^ 2 * x ^ 2 * S ζ)
  have hG : Integrable G μ := ((integrable_const (g₀ ^ 2)).add iS).const_mul (2 : ℝ)
  have hi : ∫ ζ, G ζ ∂μ ≤ (Real.sqrt x * hh) ^ 2 := by
    unfold G
    rw [integral_const_mul, integral_add (integrable_const _) iS, integral_const,
      integral_const_mul, probReal_univ, one_smul, mul_pow, Real.sq_sqrt hx.le]
    refine le_trans ?_ hbig
    have e1 : g₁ ^ 2 * x ^ 2 * ∫ ζ, S ζ ∂μ ≤ g₁ ^ 2 * x * (W * c) := by
      refine (mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ g₁ ^ 2 * x ^ 2)).trans_eq ?_; field_simp
    exact mul_le_mul_of_nonneg_left (add_le_add_right e1 _) (by norm_num)
  let H := fun ζ => A (Interpolation.extendByZero j Λ ζ)
  have hcH := TorusComparison.BlockExpansionAdmissibility.contDiffOn_comp_extendByZero hρ hA.smooth hj Λ
  have hball := CoordinateExtension.norm_extendByZero_lt j Λ hj hρ
  refine ⟨(h.integrable_iff _).1 (h.integrable_of_bound (M := M ^ 2)
    ((continuous_abs.comp_continuousOn hcH.continuousOn).pow 2) ?_), fun i => ?_⟩
  · intro ζ hζ
    simp only [abs_pow, abs_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _ (hball ζ hζ)) 2
  let E := Real.exp (-(2 * κ * dZ i))
  refine MomentBound.of_ae_le (fun f => (h.expectation_eq f).symm) h.integrable_iff (h.aestronglyMeasurable
    (LocalCalculus.continuousOn_bondGradNorm hρ hcH i)) (hG.mul_const (E ^ 2)) (h.ae_mem_ball.mono fun ζ hζ => ?_) ?_
  · have hdA := (hA.smooth.contDiffAt ((isOpen_openPolyball ρ).mem_nhds (hball ζ hζ))).differentiableAt one_ne_zero
    have hb : bondGradNorm H i ζ ≤
        (g₀ + g₁ * (x * Real.sqrt (localSqNorm κ Y (Interpolation.extendByZero j Λ ζ)))) * E := by
      refine (Interpolation.ObservableSizes.bondGradNorm_comp_extendByZero_le j Λ hdA i).trans
        ((hA.gradient_le _ (hball ζ hζ) (j i)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      unfold E; rw [hd i, Real.exp_le_exp]
      linarith only [(mul_nonneg hκ (Nat.cast_nonneg _) : 0 ≤ κ * bondDistToCell Y (j i))]
    rw [sq_abs]; refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right (add_sq_le.trans ?_) (sq_nonneg _)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Interpolation.ObservableSizes.localSqNorm_nonneg κ Y _)]
    rw [← mul_assoc (g₁ ^ 2)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Interpolation.ObservableSizes.localSqNorm_extendByZero_le j Λ hj κ Y ζ) (by positivity))) (by norm_num)
  · rw [h.expectation_eq, integral_mul_const, mul_pow]; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
end Gradient
section Amplitude
variable {F F' : BlockFrame} {T : StepParameters}
/-- Sum the coefficients needed for the gradient, freezing and comparison estimates. -/
noncomputable def amplitudeConstant (W c : ℝ) : ℝ := 2 + 2 * (W * c) + W * (1 + c) + W * (W * c + c)
theorem abs_integral_sub_extendByZero_le {ρ x c κ g₀ g₁ W : ℝ} (hρ : 0 < ρ) {p : ℝ → ℝ}
    {Φ : BondField (FrameChordBond F) → ℝ} {μ : Measure (BondField (FrameChordBond F))}
    (h : AdmissibleBallLaw ρ p x c Φ μ) (hc : 0 ≤ c) (hx : 0 < x) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) {Y : F.Cell}
    {A : StepVariable (finiteCells F) → ℝ} (hA : IsMoveWithGradient ρ x κ g₀ g₁ Y A)
    (hW : ∑ b : FrameChordBond F, Real.exp (-(2 ^ 6 * κ * bondDistToCell Y b)) ≤ W)
    (Λ : Finset (FrameChordBond F)) (a : (FrameChordBond F) → ℝ)
    (ha : ∀ b, a b = if b ∈ Λ then 0 else Real.exp (-(2 ^ 5 * κ * bondDistToCell Y b))) :
    |∫ η, (A η - A (_root_.YangMills.Construction.Interpolation.extendByZero id Λ η)) ∂μ| ≤ (∑ b, a b) *
      (g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + c) / 2) + g₁ * ((W * c + c) / 2)) := by
  obtain ⟨hS1, hS2⟩ := weightedMoment h hc hx (fun _ => (Real.exp_pos _).le) hW
  have ha0 (b) : 0 ≤ a b := by rw [ha]; positivity
  obtain ⟨R, hR1, hR2, hR3⟩ := h.exists_majorant hx hg₀ hg₁ hS1 (Interpolation.ObservableSizes.localSqNorm_nonneg κ Y) hS2 a ha0
  refine le_trans ?_ hR3; rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hR1 (h.ae_mem_ball.mono fun η hη => ?_); rw [Real.norm_eq_abs]
  refine (abs_sub_extendByZero_le hρ hA hg₀ hg₁ hx.le Λ hη).trans (le_trans (le_of_eq ?_) (hR2 η))
  refine Finset.sum_congr rfl fun b _ => ?_; rw [ha]; split_ifs
  · simp
  · unfold localSqNorm bondDistToCell; ring
private theorem faster_decay {κ W : ℝ} {Y : F.Cell} (hκ : 0 < κ)
    (hW : ∑ b : FrameChordBond F, Real.exp (-(κ * bondDistToCell Y b)) ≤ W) (n : ℕ) :
    ∑ b : FrameChordBond F, Real.exp (-(2 ^ n * κ * bondDistToCell Y b)) ≤ W :=
  (Finset.sum_le_sum fun b _ => BlockComparison.exp_neg_mul_le_of_le
    (le_mul_of_one_le_left hκ.le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ n))
    (show 0 ≤ bondDistToCell Y b from Nat.cast_nonneg _)).trans hW
theorem comparisonBoundsOnTorus (hLaw : normalizedBallLawIsProbabilityStatement) (hρ : 0 < T.ballRadius)
    (hκ : 0 < T.κ) (hcut : IsCutoff T.ballRadius T.p) {Cq Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} {t : ℕ} {x : ℝ}
    (FB : InterpolatedFrameBoundsAt T Cq Cz Cr t x) (hx : 1 ≤ x) {V : F.GaugeField F.top}
    {Ψ : StepVariable (finiteCells F) → ℝ} (hst : Endpoint T t x V Ψ)
    {g₀ g₁ W α : ℝ} (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) {Y : F.Cell}
    {A : StepVariable (finiteCells F) → ℝ} (hA : IsMoveWithGradient T.ballRadius x T.κ g₀ g₁ Y A)
    (hW : ∑ b : FrameChordBond F, Real.exp (-(T.κ * bondDistToCell Y b)) ≤ W)
    (hgr : 2 * (g₀ ^ 2 + g₁ ^ 2 * x * (W * |Cq 1|)) ≤ x * α ^ 2)
    (hme : W * (g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + |Cq 1|) / 2) + g₁ * ((W * |Cq 1| + |Cq 1|) / 2)) ≤ α) (q : ℕ) :
    ComparisonHypothesesOnTorus T.ballRadius T.chainParams.lam x T.κ α T.p q Y Ψ A := by
  have hx0 : 0 < x := by linarith
  have hc : 0 ≤ |Cq 1| := abs_nonneg _
  have hW6 := faster_decay hκ hW 6
  have law (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : ∃ μ, AdmissibleBallLaw T.ballRadius T.p x |Cq 1|
      (freezingHomotopy T.chainParams.lam x (bondsNearCell Y q) Ψ v) μ :=
    segment_law hLaw hρ hcut FB hx0 hst hst (j := id) (j' := id)
      Function.injective_id Function.injective_id (fun _ _ => rfl) Finset.univ (bondsNearCell Y q)
      h0 h1 (fun η => by
        simp only [freezingHomotopy, frozenExponent, extendByZero_id_univ]
        simp)
  refine ⟨fun v h0 h1 => ?_, fun v h0 h1 => ?_, fun v h0 h1 => ?_⟩
  · obtain ⟨μ, hμ⟩ := law v h0 h1
    have := hasGradientBound_comp hμ hρ hc hx0 hκ.le hg₀ hg₁ hA (j := id) Function.injective_id Finset.univ hW6
      (dZ := bondDistToCell Y) (fun _ => rfl) hgr
    simpa only [InterpolatedBirths.extendByZero_id] using this
  · obtain ⟨μ, hμ⟩ := law v h0 h1
    exact hasGradientBound_comp hμ hρ hc hx0 hκ.le hg₀ hg₁ hA (j := id) Function.injective_id (bondsNearCell Y q)
      hW6 (dZ := bondDistToCell Y) (fun _ => rfl) hgr
  · obtain ⟨μ, hμ⟩ := law v h0 h1; rw [hμ.expectation_eq]
    have h1' := abs_integral_sub_extendByZero_le hρ hμ hc hx0 hg₀ hg₁ hA hW6 (bondsNearCell Y q) _ fun _ => rfl
    refine h1'.trans ?_
    have hm0 : 0 ≤ g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + |Cq 1|) / 2) + g₁ * ((W * |Cq 1| + |Cq 1|) / 2) := by
      positivity [(le_trans (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le) hW : 0 ≤ W),
        Real.rpow_pos_of_pos hx0 (-(1 / 2) : ℝ)]
    have hsum := TorusComparison.BlockExpansionAdmissibility.sum_exp_outside_le hκ Y q hW
    refine (mul_le_mul_of_nonneg_right hsum hm0).trans ?_
    rw [mul_assoc, mul_comm α]; exact mul_le_mul_of_nonneg_left hme (Real.exp_pos _).le
end Amplitude
-- Assembly
variable {T : StepParameters}
theorem amplitude_bounds {W c g₀ g₁ x : ℝ} (hW : 0 ≤ W) (hc : 0 ≤ c) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) (hx : 0 < x) :
    2 * (g₀ ^ 2 + g₁ ^ 2 * x * (W * c)) ≤ x * (amplitudeConstant W c * (g₀ * x ^ (-(1 / 2) : ℝ) + g₁)) ^ 2 ∧
    2 * (W * (g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + c) / 2) + g₁ * ((W * c + c) / 2))) + g₁ ≤
    amplitudeConstant W c * (g₀ * x ^ (-(1 / 2) : ℝ) + g₁) ∧ W * (g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + c) / 2)) +
    g₁ * (W * c + 1) ≤ amplitudeConstant W c * (g₀ * x ^ (-(1 / 2) : ℝ) + g₁) := by
  set t : ℝ := x ^ (-(1 / 2) : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx _
  have ht2 : t ^ 2 = x⁻¹ := rpow_neg_half_sq hx
  have hxt : x * t ^ 2 = 1 := by rw [ht2]; exact mul_inv_cancel₀ hx.ne'
  set B := amplitudeConstant W c with hB
  have hWc : 0 ≤ W * c := mul_nonneg hW hc
  have hW₀ : 0 ≤ W * (1 + c) := by positivity
  have hW₁ : 0 ≤ W * (W * c + c) := by positivity
  have hB₂ : 2 + 2 * (W * c) ≤ B := by rw [hB, amplitudeConstant]; linarith
  have hsq : B ≤ B ^ 2 := by linarith only [hB₂, hWc, sq_nonneg (B - 1)]
  have hlin : W * (1 + c) ≤ B := by rw [hB, amplitudeConstant]; linarith
  have hquad : W * (W * c + c) + 1 ≤ B := by rw [hB, amplitudeConstant]; linarith
  have hg := mul_le_mul_of_nonneg_left hlin (mul_nonneg hg₀ ht0.le); refine ⟨?_, ?_, ?_⟩
  · have e : x * (B * (g₀ * t + g₁)) ^ 2 =
        B ^ 2 * (g₀ ^ 2 * (x * t ^ 2) + 2 * g₀ * g₁ * t * x + g₁ ^ 2 * x) := by ring
    rw [e, hxt]
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ B ^ 2 by linarith) (sq_nonneg g₀),
      mul_le_mul_of_nonneg_right (show 2 * (W * c) ≤ B ^ 2 by linarith) (show 0 ≤ g₁ ^ 2 * x by positivity),
      show 0 ≤ B ^ 2 * (2 * g₀ * g₁ * t * x) by positivity]
  · linarith only [hg, mul_le_mul_of_nonneg_left hquad hg₁]
  · linarith only [hg, mul_nonneg (mul_nonneg hg₀ ht0.le) hW₀,
      mul_le_mul_of_nonneg_left (show W * c + 1 ≤ B by linarith) hg₁]

/-- The same comparison handles the expansion, the quadratic remainder and gradient moves. -/
theorem compare (hLaw : normalizedBallLawIsProbabilityStatement) (hOff : Estimates.cellOffsetStatement)
    (hρ : 0 < T.ballRadius) (hκ : 0 < T.κ) (hcut : IsCutoff T.ballRadius T.p)
    (hodd : Odd T.L) (hn : 1 ≤ T.n₀) {t : ℕ} {x : ℝ} (hx1 : 1 ≤ x)
    {Cq Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} (FB : InterpolatedFrameBoundsAt T Cq Cz Cr t x) {W : ℝ} (hW0 : 0 ≤ W)
    (hWs : ∀ F : BlockFrame, F.blockSide = T.L → (∀ i, 2 ≤ F.extent i) → ∀ Y : F.Cell,
      ∑ b : FrameChordBond F, Real.exp (-(T.κ * bondDistToCell Y b)) ≤ W)
    {F F' : BlockFrame} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {Ψ A : StepVariable (finiteCells F) → ℝ} {Ψ' A' : StepVariable (finiteCells F') → ℝ}
    {Y : F.Cell} {Y' : F'.Cell} {q : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} {g₀ g₁ α : ℝ}
    (hst : Endpoint T t x V Ψ) (hst' : Endpoint T t x V' Ψ')
    (hag : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q)
    (hnp : IsShortPairing Y Y' q j j') (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁)
    (hαge : amplitudeConstant W |Cq 1| * (g₀ * x ^ (-(1 / 2) : ℝ) + g₁) ≤ α)
    (hbase : |A 0 - A' 0| ≤ g₁) (hA : IsMoveWithGradient T.ballRadius x T.κ g₀ g₁ Y A)
    (hA' : IsMoveWithGradient T.ballRadius x T.κ g₀ g₁ Y' A')
    (hsh : T.blockIndex ≤ q → ∀ ζ : BondField ι, (∀ i, ‖ζ i‖ < T.ballRadius) →
      |A (toTorus j ζ) - A' (toTorus j' ζ)| ≤ Real.exp (-(4 * T.κ * q)) *
        (g₀ * ∑ i, Real.exp (-(T.κ * bondDistToCell Y (j i))) * ‖ζ i‖ +
          g₁ * (x * ∑ i, Real.exp (-(2 ^ 5 * T.κ * bondDistToCell Y (j i))) * ‖ζ i‖ ^ 2 + 1))) :
    ComparisonHypotheses T.ballRadius T.chainParams.lam x T.κ α T.p T.blockIndex q Y Y' j j' Ψ A Ψ' A' := by
  have hx : 0 < x := by linarith
  have hc : 0 ≤ |Cq 1| := abs_nonneg _
  have hFL : F.blockSide = T.L := hst.torus.1
  have hFL' : F'.blockSide = T.L := hst'.torus.1
  have sd (i) := (hag.1 i).resolve_left (hst.torus.extent_ne_zero hn i)
  have sd' (i) := (hag.2.1 i).resolve_left (hst'.torus.extent_ne_zero hn i)
  have hLo : Odd F.blockSide := by rw [hFL]; exact hodd
  obtain ⟨hd1, hd2⟩ := IsShortPairing.distances hOff hLo (hFL'.trans hFL.symm) sd sd' hnp
  have hj := hnp.isBoxPairing.injective_left
  have hj' := hnp.isBoxPairing.injective_right
  have hW1 := hWs F hFL (fun i => by have := sd i; omega) Y
  have hW2 := hWs F' hFL' (fun i => by have := sd' i; omega) Y'
  obtain ⟨a1, a2, a3⟩ := amplitude_bounds (x := x) hW0 hc hg₀ hg₁ hx
  have hB0 : 0 ≤ amplitudeConstant W |Cq 1| := by unfold amplitudeConstant; positivity
  have hα₀ : 0 ≤ amplitudeConstant W |Cq 1| * (g₀ * x ^ (-(1 / 2) : ℝ) + g₁) := mul_nonneg hB0 (by positivity)
  replace a1 : 2 * (g₀ ^ 2 + g₁ ^ 2 * x * (W * |Cq 1|)) ≤ x * α ^ 2 :=
    a1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα₀ hαge 2) hx.le)
  replace a2 := a2.trans hαge; replace a3 := a3.trans hαge
  set m := g₀ * x ^ (-(1 / 2) : ℝ) * ((1 + |Cq 1|) / 2) + g₁ * ((W * |Cq 1| + |Cq 1|) / 2) with hm
  change 2 * (W * m) + g₁ ≤ α at a2
  have hm0 : 0 ≤ m := by positivity
  have hme : W * m ≤ α := by linarith [(show 0 ≤ W * m by positivity)]
  have mean1 : ∀ {G : BlockFrame} {U : G.GaugeField G.top} {Z : G.Cell} {P B : StepVariable (finiteCells G) → ℝ},
      Endpoint T t x U P → IsMoveWithGradient T.ballRadius x T.κ g₀ g₁ Z B →
      (∑ b : ↥(chordBonds (finiteCells G)), Real.exp (-(T.κ * bondDistToCell Z b)) ≤ W) →
      |ballExpectation (cutoffFactor T.ballRadius T.p) P B - B 0| ≤ W * m := fun {G} {U} {Z} {P} {B} hs hB hWZ => by
    obtain ⟨hconv, hmom, -⟩ := FB.single hs.torus hs.small hs.law
    obtain ⟨μ, hμ'⟩ := exists_admissibleBallLaw hLaw hρ hcut hx hconv hmom
    have h1 := abs_integral_sub_extendByZero_le hρ hμ' hc hx hg₀ hg₁ hB (faster_decay hκ hWZ 6) ∅ _ fun _ => rfl
    have ez (η : StepVariable (finiteCells G)) : _root_.YangMills.Construction.Interpolation.extendByZero id ∅ η = 0 := by
      funext b; simp [_root_.YangMills.Construction.Interpolation.extendByZero]
    obtain ⟨M, hM⟩ := hB.bounded
    have hi := hμ'.integrable_of_bound hB.smooth.continuousOn hM
    have := hμ'.isProbability
    have hcst : (∫ _η : StepVariable (finiteCells G), B 0 ∂μ) = B 0 := by simp [integral_const]
    simp only [ez] at h1; rw [hμ'.expectation_eq, ← hcst, ← integral_sub hi (integrable_const _)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hm0)
    simpa only [Finset.notMem_empty, if_false] using! faster_decay hκ hWZ 5
  have law (th : ℝ) (h0 : 0 ≤ th) (h1 : th ≤ 1) : ∃ μ, AdmissibleBallLaw T.ballRadius T.p x |Cq 1|
      (pairingHomotopy j j' Ψ Ψ' th) μ :=
    segment_law hLaw hρ hcut FB hx hst hst' hj hj' hd1 Finset.univ Finset.univ h0 h1
      (fun η => by simp [pairingHomotopy, frozenExponent, toTorus])
  refine ⟨comparisonBoundsOnTorus hLaw hρ hκ hcut FB hx1 hst hg₀ hg₁ hA hW1 a1 hme q,
    comparisonBoundsOnTorus hLaw hρ hκ hcut FB hx1 hst' hg₀ hg₁ hA' hW2 a1 hme q, ?_,
    fun th h0 h1 => ?_, fun hq th h0 h1 => ?_⟩
  · have hb := mean1 hst' hA' hW2; rw [abs_sub_comm] at hb
    refine (abs_sub_le _ (A 0) _).trans ((add_le_add (mean1 hst hA hW1)
      ((abs_sub_le _ (A' 0) _).trans (add_le_add hbase hb))).trans ?_)
    linarith only [a2]
  · obtain ⟨μ, hμ⟩ := law th h0 h1
    exact ⟨hasGradientBound_comp hμ hρ hc hx hκ.le hg₀ hg₁ hA hj Finset.univ (faster_decay hκ hW1 6) (fun _ => rfl) a1,
      hasGradientBound_comp hμ hρ hc hx hκ.le hg₀ hg₁ hA' hj' Finset.univ (faster_decay hκ hW2 6) (fun i => hd2 i) a1⟩
  · obtain ⟨μ, hμ⟩ := law th h0 h1; have hprob := hμ.isProbability
    have ha0 (i) : 0 ≤ Real.exp (-(T.κ * bondDistToCell Y (j i))) := (Real.exp_pos _).le
    have hsumW := (SharedProofs.sum_exp_comp_injective_le hj).trans hW1
    set e₄ : ℝ := Real.exp (-(4 * T.κ * q)) with he₄; have he₄0 : 0 < e₄ := Real.exp_pos _
    let S₂ : BondField ι → ℝ := fun ζ => ∑ i, Real.exp (-(2 ^ 5 * T.κ * bondDistToCell Y (j i))) * ‖ζ i‖ ^ 2
    have hsum5 := (SharedProofs.sum_exp_comp_injective_le hj).trans (faster_decay hκ hW1 5)
    obtain ⟨hS1, hS2⟩ := weightedMoment hμ hc hx (fun _ => (Real.exp_pos _).le) hsum5
    have hS0 (ζ) : 0 ≤ S₂ ζ := Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    obtain ⟨R, hR1, hR2, hR3⟩ := hμ.exists_majorant hx hg₀ le_rfl hS1 hS0 hS2 _ ha0
    let G : BondField ι → ℝ := fun ζ => e₄ * (R ζ + g₁ * (x * S₂ ζ + 1))
    have hi0 : Integrable (fun ζ => g₁ * (x * S₂ ζ + 1)) μ := ((hS1.const_mul _).add (integrable_const _)).const_mul _
    have hG : Integrable G μ := (hR1.add hi0).const_mul _; rw [hμ.expectation_eq]
    have hle : ∫ ζ, G ζ ∂μ ≤ α * e₄ := by
      unfold G; rw [integral_const_mul, integral_add hR1 hi0, integral_const_mul, mul_comm α]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ a3) he₄0.le
      rw [integral_add (hS1.const_mul x) (integrable_const _), integral_const_mul, integral_const,
        probReal_univ, one_smul]
      have hSx : x * ∫ ζ, S₂ ζ ∂μ ≤ W * |Cq 1| := (mul_le_mul_of_nonneg_left hS2 hx.le).trans_eq (by field_simp)
      refine add_le_add (hR3.trans ?_) (mul_le_mul_of_nonneg_left (add_le_add hSx le_rfl) hg₁)
      simp only [zero_mul, add_zero]; exact mul_le_mul_of_nonneg_right hsumW (by positivity)
    refine le_trans ?_ hle; rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hG (hμ.ae_mem_ball.mono fun ζ hζ => ?_)
    rw [Real.norm_eq_abs]; refine (hsh hq ζ hζ).trans (mul_le_mul_of_nonneg_left ?_ he₄0.le)
    have e2 := hR2 ζ; simp only [zero_mul, add_zero] at e2
    suffices e3 : g₀ * ∑ i, Real.exp (-(T.κ * bondDistToCell Y (j i))) * ‖ζ i‖ ≤ R ζ by linarith
    · refine le_trans (le_of_eq ?_) e2; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
end WeightedResponses.GradientMoves

namespace TorusComparison
namespace BlockExpansionAdmissibility
theorem bondDeriv_const_mul {F : BlockFrame} {j k : ℕ} (c : ℝ) (G : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (b : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) :
    bondDeriv (fun W' => c * G W') W b X = c * bondDeriv G W b X :=
  iteratedFDeriv_const_mul_eval (fun t => G (leftTranslate (ColdStepAtMirrorFrames.bondSpread b X t) W)) c 0 (fun l => Pi.single l 1)
end BlockExpansionAdmissibility
end TorusComparison

namespace WeightedResponses
theorem centred_remainder {F : BlockFrame} {L t n₀ : ℕ} {σ δ ε ε₃ : ℝ} {h : LocalFamily}
    (hF : IsCubicTorusAbove L t n₀ F) (hh : IsNormBoundedLocalFamily L t n₀ σ δ ε ε₃ h) :
    IsTorusRemainder L σ δ ε ε₃ (subtractTrivial h F) := by
  refine ⟨⟨fun y W hW k c X => (hh.smooth F hF y W hW k c X).sub contDiffAt_const,
    fun y W γ hW => ?_, fun y W k c X hW hk h3 hX => ?_⟩, fun y W W' m k b X hW hW' ha hk hb hX => ?_⟩
  · simp only [subtractTrivial, hh.gauge_invariant F hF y W γ hW]
  · unfold subtractTrivial
    rw [bondDeriv_sub_const_of_ne_zero (Nat.ne_of_gt hk)]; exact hh.decay F hF y W _ c X hW hk h3 hX
  · have he : remainderHat (subtractTrivial h F) y = subtractTrivial h F y := funext fun U => by
      simp [remainderHat, subtractTrivial]; rfl
    exact he.symm ▸ hh.locality F F hF hF y y W W' m k b X hW hW' ha hk hb hX

end WeightedResponses
end YangMills.Construction

namespace YangMills.Construction
open MeasureTheory
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison ConvexObservables FamilyNorms
  CellCounting Estimates SummableBounds
namespace TorusFreezing
namespace RemainderProof
open LocalCalculus
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {p : ℝ → ℝ} in
theorem ballExpectation_congr_of_density {Φ₁ Φ₂ : BondField ι → ℝ}
    (h : ballDensity (cutoffFactor ρ p) Φ₁ = ballDensity (cutoffFactor ρ p) Φ₂) (f : BondField ι → ℝ) :
    ballExpectation (cutoffFactor ρ p) Φ₁ f = ballExpectation (cutoffFactor ρ p) Φ₂ f := by
  unfold ballExpectation; rw [h]
-- Single Torus
variable {F : BlockFrame}
theorem freezeOutside_eq_restrict (Λ : Finset (FrameChordBond F)) (η : StepVariable (finiteCells F)) :
    freezeOutside Λ η = restrictToBonds Λ η := funext fun b => by
  simp only [freezeOutside, _root_.YangMills.Construction.Interpolation.extendByZero, restrictToBonds, id]
  rw [Finset.sum_ite_eq' Λ b]
/-- Use the unfrozen gradient estimate directly. This one move then controls
both frozen laws and the comparison on common bonds. -/
private theorem remainder_move {U : StepParameters} {Co Cm : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ}
    {t : ℕ} {x s τ : ℝ} {V : F.GaugeField F.top}
    (FB : InterpolatedFrameBoundsAt U Cm Co Cr t x) (hρ : 0 < U.ballRadius) (hκ : 0 < U.κ)
    (hx : 0 < x) (hC : 0 ≤ U.Cs + U.chainParams.lam) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hF : IsCubicTopTorus U.L t U.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * U.σ) V) (Y : F.Cell) :
    let A := cellExponentRemainder s U.a U.chainParams.ρA U.chainParams.lam x (frameRadius x) Y V
    let C := U.Cs + U.chainParams.lam
    WeightedResponses.IsMoveWithGradient U.ballRadius x U.κ C (2 * C + |U.Ct|) Y A ∧ |A 0| ≤ C := by
  obtain ⟨-, -, sz⟩ := FB.single hF hV (.ofWeight s τ hs hs1 hτ hτ1)
  have h := sz.remainder_deriv s Y hs hs1
  have bound (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < U.ballRadius) :
      |cellExponentRemainder s U.a U.chainParams.ρA U.chainParams.lam x (frameRadius x) Y V η| ≤
        (U.Cs + U.chainParams.lam) * (x * localSqNorm U.κ Y η + 1) := by
    simpa only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] using! h.abs_le η hη
  refine ⟨⟨h.smooth, ?_, fun η hη b => ?_⟩, ?_⟩
  · obtain ⟨-, M, hM⟩ := boundedContinuous_weightedSq hρ
      (fun b : FrameChordBond F => Real.exp (-(2 ^ 6 * U.κ * cellSupDist (enclosingCell b.1.1) Y)))
    refine ⟨(U.Cs + U.chainParams.lam) * (x * M + 1), fun η hη => (bound η hη).trans ?_⟩
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM η hη)) hx.le) le_rfl) hC
  · refine (h.gradNorm_le η b hη).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
    · rw [mul_add, mul_one, add_comm]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg U.Ct]) (by positivity))
    · rw [Real.exp_le_exp, neg_le_neg_iff]
      have hb := (bondSpanWithCell_bounds Y (enclosingCell b.1.1) (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4)).2.1
      rw [BlockLines.cellSupDist_comm] at hb
      exact mul_le_mul (by nlinarith) (Nat.cast_le.mpr hb) (Nat.cast_nonneg _) (by positivity)
  · simpa [localSqNorm] using bound 0 (fun _ => by simpa using hρ)
end RemainderProof
open RemainderProof WeightedResponses.GradientMoves in
theorem remainderExpectationDecouples_holds
    (hFr : interpolatedFramesStatement) (hSl : interpolatedSlopesCompareStatement)
    (hGa : GapPartsCompare) (hHa : HaarDensitiesCompare) (hLaw : normalizedBallLawIsProbabilityStatement)
    (hW : _root_.YangMills.Construction.CellCounting.ExpDecaySumBounded) (hCnt : cellBondsCardStatement)
    (hDist : cellOffsetStatement) (hPair : bondsNearCellsPairStatement)
    (hDec : expectationDecouples) : remainderExpectationDecouples := by
  obtain ⟨Cm, Co, Cr, hFr⟩ := hFr
  choose! Wf hW0f hWf using frameDecaySums hW hCnt
  let K (T : StepParameters) (c : ℝ) :=
    let C := c + T.chainParams.lam
    amplitudeConstant (Wf T.L T.κ) |Cm T 1| * (C + (2 * C + |T.Ct|))
  refine SummableBounds.joinAtLoweredSmallnessConstant _ _ RemainderExpectationDecouples (fun S c => c * K S c) hFr
    (EventuallyInParameters.and hDec (EventuallyInParameters.and hSl (EventuallyInParameters.and hGa hHa))) ?_
  rintro T c hc hodd hn hy _ _ _ hκ hσ hch hcut hGle fr ⟨hFz, sl, ga, ha⟩
  intro t x s τ F F' V V' Y Y' q hx hs hs1 hτ hτ1 hTF hTF' hV hV' hAg
  obtain ⟨ι, _, _, j, j', hpair⟩ := exists_shortPairing_of_agreeOnBall hPair hodd hn hTF hTF' hAg
  let U := { T with Cs := c }
  let C := c + T.chainParams.lam; let W := Wf T.L T.κ
  have hρ : 0 < U.ballRadius := div_pos hσ (by norm_num)
  have hx1 := hy.trans hx; have hx0 : 0 < x := by linarith
  have hC : 0 ≤ C := add_nonneg (zero_le_one.trans hc) hch.positivity.2.2.1.le
  have h1 : 0 ≤ 2 * C + |T.Ct| := by positivity
  have FB := fr t x hx; obtain ⟨a, a₀⟩ := remainder_move FB hρ hκ hx0 hC hs hs1 hτ hτ1 hTF hV Y
  obtain ⟨a', a₀'⟩ := remainder_move FB hρ hκ hx0 hC hs hs1 hτ hτ1 hTF' hV' Y'
  have hW0 : 0 ≤ W := hW0f _ _; have sums := (hWf T.L T.κ hκ hodd T.κ le_rfl).1
  let α := amplitudeConstant W |Cm (momentParameters U) 1| * (C + (2 * C + |T.Ct|))
  have hB : 0 ≤ amplitudeConstant W |Cm (momentParameters U) 1| := by unfold amplitudeConstant; positivity
  have hcα : c * StepLaw.amplitude (StepLaw.ofWeight τ) T.energyRatio ^ 2 * α ≤ T.Cs := by
    simpa only [StepLaw.amplitude, one_pow, mul_one] using! hGle
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcα (Real.exp_pos _).le)
  refine hFz t x s (StepLaw.ofWeight τ) F F' V V' Y Y' q ι j j' α _ _ hx hs hs1 ⟨hτ, hτ1⟩
    hTF hTF' hV hV' hAg hpair (mul_nonneg hB (add_nonneg hC h1)) a.smooth a'.smooth ?_
  refine WeightedResponses.GradientMoves.compare (T := U) (V := V) (V' := V') hLaw hDist hρ hκ hcut
    hodd hn hx1 FB hW0 sums ⟨hTF, hV, .ofWeight s τ hs hs1 hτ hτ1⟩
    ⟨hTF', hV', .ofWeight s τ hs hs1 hτ hτ1⟩ hAg hpair hC h1 ?_ ?_ a a' ?_
  · refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hB
    exact mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))
  · refine (abs_sub _ _).trans ((add_le_add a₀ a₀').trans ?_)
    rw [← two_mul]; exact le_add_of_nonneg_right (abs_nonneg _)
  · intro hnq ξ hξ
    have st : InterpolatedComparisonSetting U t x s V V' Y Y' q j j' 0 :=
      ⟨hx, ⟨hs, hs1⟩, hTF, hTF', hV, hV', hAg, hnq, hpair, fun i => by simp⟩
    have cmp := pairedPartsCompareSmoothly_three hρ (sl t x s F F' V V' Y Y' q ι j j' 0 st)
      (ga t x s F F' V V' Y Y' q ι j j' 0 st) (ha t x s F F' V V' Y Y' q ι j j' 0 st)
    have bound := (cmp.2 ξ hξ).1; have square := paired_cellQuadratic (T := U) hDist hodd hn st ξ
    rw [SharedProofs.add_siteOfCoords_zero F Y, SharedProofs.add_siteOfCoords_zero F' Y'] at bound square
    change cellQuadratic U.chainParams.lam x Y' (toTorus j' ξ) =
      cellQuadratic U.chainParams.lam x Y (toTorus j ξ) at square
    rw [cellExponentRemainder, cellExponentRemainder, square, sub_sub_sub_cancel_right, abs_sub_comm]
    refine bound.trans ?_; rw [mul_comm U.Ct, mul_assoc (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
      (add_nonneg (mul_nonneg hx0.le (by unfold weightedSqNormNear; positivity)) zero_le_one)
end TorusFreezing
end YangMills.Construction

open MeasureTheory
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusComparison TorusFreezing Freezing Interpolation Estimates
  ConvexObservables CellCounting SummableBounds
namespace TorusFreezing
namespace Decoupling
open YangMills.Construction.ColdStepAtMirrorFrames.LocalCalculus
section BallLaws
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {p : ℝ → ℝ}
theorem ballExpectation_sub_eq_neg (V : BondField ι → ℝ) (f g : BondField ι → ℝ) : ballExpectation
    (cutoffFactor ρ p) V (fun η => f η - g η) = - ballExpectation (cutoffFactor ρ p) V (fun η => g η - f η) := by
  simpa only [neg_sub, neg_one_mul] using
    (BallExpectation.const_mul (r := cutoffFactor ρ p) (Ψ := V) (f := fun η => g η - f η) (-1))
theorem hasFrozenGradientBound_of_hasGradientBound {P : Type} {pos : ι → P} {D : P → P → ℝ} {Y : P} {x κ h : ℝ}
    {T V H : BondField ι → ℝ} {dZ : ι → ℝ} (hd : ballDensity (cutoffFactor ρ p) T = ballDensity (cutoffFactor ρ p) V)
    (hs : ContDiffOn ℝ 1 H (openPolyball ι ρ)) (hg : HasGradientBound ρ (cutoffFactor ρ p) V x κ h dZ H)
    (hZ : ∀ b, dZ b = D (pos b) Y) (hh : 0 ≤ h) : HasFrozenGradientBound ρ κ (Real.sqrt x * h) p pos D Y T H := by
  obtain ⟨hm, hn⟩ := hg; refine ⟨hs, ?_, fun b => ?_, fun b => ?_⟩
  · exact hd.symm ▸ (by simpa only [sq_abs] using hm)
  · exact hd.symm ▸ (by simpa only [sq_abs] using (hn b).1)
  · have h2 := (hn b).2; simp only [sq_abs] at h2
    unfold ballL2Norm; rw [RemainderProof.ballExpectation_congr_of_density hd]
    have hB : 0 ≤ Real.sqrt x * h * Real.exp (-(2 * κ * dZ b)) := by positivity
    exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq hB, hZ b])
end BallLaws
section CellDistances
variable {F : BlockFrame}
theorem segmentInterpolant_eq_freezingHomotopy {Φ Ψ : StepVariable (finiteCells F) → ℝ} {ρ lam x v : ℝ}
    (hρ : 0 < ρ) (Λ : Finset (FrameChordBond F)) (h : ∀ η ∈ openPolyball _ ρ, Ψ η = Φ η) :
    ∀ η ∈ openPolyball _ ρ, segmentInterpolant (frozenPotential Λ (x * lam) Ψ) Ψ v η =
      freezingHomotopy lam x Λ Φ v η := fun η hη => by
  have e1 := h η hη
  have e2 := h _ (restrictToBonds_mem_openPolyball hρ Λ hη)
  simp only [segmentInterpolant, frozenPotential, freezingHomotopy, frozenExponent, halfSqNormOn]
  have hrest := RemainderProof.freezeOutside_eq_restrict Λ η
  unfold freezeOutside at hrest; rw [hrest, e1, e2, Finset.compl_eq_univ_sdiff]
theorem isPseudoMetricOnBonds_realCellDist : IsPseudoMetricOnBonds (realCellDist (F := F)) := by
  refine ⟨fun b => ?_, fun b b' => ?_, fun b b' b'' => ?_⟩
  · simp [realCellDist, PatchLocality.cellSupDist_self]
  · simp only [realCellDist]; rw [PatchLocality.cellSupDist_comm]
  · simp only [realCellDist]; exact_mod_cast PatchLocality.cellSupDist_triangle b b' b''
end CellDistances
theorem abs_expectation_sub_frozen_le (hF1 : frozenExpectationDifferenceBound) {F : BlockFrame}
    [Fintype F.Cell] {ρ κ S lam x c α : ℝ} {p : ℝ → ℝ} {Φ Ψ A : StepVariable (finiteCells F) → ℝ}
    {θ : F.Cell → StepVariable (finiteCells F) → ℝ} {Y : F.Cell} {q : ℕ}
    (hρ : 0 < ρ) (hκ : 0 < κ) (hlam : 0 < lam) (hx : 1 ≤ x) (hc : 1 ≤ c) (hα : 0 ≤ α) (hp : IsCutoff ρ p)
    (hag : ∀ η ∈ openPolyball _ ρ, Ψ η = Φ η)
    (hgood : IsAdmissiblePotential ρ (x * lam / 4) κ (fun b b' => realCellDist (bondCell b) (bondCell b')) Ψ)
    (hS : ∀ z : F.Cell, ∑ b : FrameChordBond F, Real.exp (-(κ / 4 * realCellDist (bondCell b) z)) ≤ S)
    (hSp : ∀ z : F.Cell, ∑ z' : F.Cell, Real.exp (-(κ / 4 * realCellDist z' z)) ≤ S)
    (hθ : ∀ z, IsLocalTermAt ρ κ c x bondCell realCellDist z (θ z)) (hsum : ∀ η ∈ openPolyball _ ρ, Ψ η = ∑ z, θ z η)
    (hA : ContDiffOn ℝ 1 A (openPolyball _ ρ)) (hadm : ComparisonHypothesesOnTorus ρ lam x κ α p q Y Φ A) :
    |ballExpectation (cutoffFactor ρ p) Φ A -
      ballExpectation (cutoffFactor ρ p) (frozenPotential (bondsNearCell Y q) (x * lam) Ψ)
        (fun η => A (restrictToBonds (bondsNearCell Y q) η))| ≤
      α * Real.exp (-(4 * κ * q)) + α * c * freezeGradientConstant lam S * Real.exp (-(κ * q / 16)) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hΛ (b) : b ∈ bondsNearCell Y q ↔ realCellDist (bondCell b) Y ≤ (q : ℝ) / 2 := by
    simp only [_root_.YangMills.Construction.TorusComparison.bondsNearCell, Finset.mem_filter, Finset.mem_univ, true_and, realCellDist, bondCell]
    constructor <;> intro h
    · have : ((2 * cellSupDist (enclosingCell b.1.1) Y : ℕ) : ℝ) ≤ q := by exact_mod_cast h
      push_cast at this; linarith
    · suffices ((2 * cellSupDist (enclosingCell b.1.1) Y : ℕ) : ℝ) ≤ q by exact_mod_cast this
      · push_cast; linarith
  have hfz : (fun η => A (freezeOutside (bondsNearCell Y q) η)) =
      fun η => A (restrictToBonds (bondsNearCell Y q) η) := funext fun η => by
    rw [RemainderProof.freezeOutside_eq_restrict]
  have key := hF1 ((FrameChordBond F)) F.Cell ρ κ S lam x c (q : ℝ) (Real.sqrt x * α)
    (α * Real.exp (-(4 * κ * q))) p bondCell realCellDist Ψ A θ Y (bondsNearCell Y q) hρ hκ hlam hx hc hq0
    (by positivity) hp isPseudoMetricOnBonds_realCellDist hgood hS hSp hθ hsum hΛ (fun v hv0 hv1 => by
      have hd := CutoffExpectation.density_congr (p := p)
        (segmentInterpolant_eq_freezingHomotopy (v := v) (lam := lam) (x := x) hρ (bondsNearCell Y q) hag)
      refine ⟨hasFrozenGradientBound_of_hasGradientBound hd hA (hadm.hasGradientBound v hv0 hv1)
        (fun b => rfl) hα, ?_, ?_⟩
      · have h3 := hadm.hasGradientBound_freeze v hv0 hv1; rw [hfz] at h3
        exact hasFrozenGradientBound_of_hasGradientBound hd
          (FreezingBound.contDiffOn_restrictedFn hρ (bondsNearCell Y q) hA) h3 (fun b => rfl) hα
      · have h3 := hadm.expectation_freeze_sub_le v hv0 hv1
        simp only [RemainderProof.freezeOutside_eq_restrict] at h3
        rw [RemainderProof.ballExpectation_congr_of_density hd]
        exact h3)
  rw [RemainderProof.ballExpectation_congr_of_density (CutoffExpectation.density_congr hag).symm A]
  exact key.trans (le_of_eq (by field_simp))
theorem exists_offset_matching (hDist : cellOffsetStatement) {F F' : BlockFrame} [Fintype F.Cell]
    [Fintype F'.Cell] (hL : Odd F.blockSide) (hL' : Odd F'.blockSide) {q : ℕ} (hq : ∀ i, 2 * q + 2 < F.extent i)
    (hq' : ∀ i, 2 * q + 2 < F'.extent i) (Y : F.Cell) (Y' : F'.Cell) :
    ∃ (M : Finset F.Cell) (M' : Finset F'.Cell) (φ : {z // z ∈ M} ≃ {z // z ∈ M'}),
      (∀ z, z ∉ M → (q : ℝ) / 8 ≤ realCellDist z Y) ∧ (∀ z, z ∉ M' → (q : ℝ) / 8 ≤ realCellDist z Y') ∧
      ∀ z : {z // z ∈ M}, ∃ h : Fin 4 → ℤ, (∀ i, 8 * |h i| ≤ q) ∧ z.1 = Y + siteOfCoords F.top h ∧
        (φ z).1 = Y' + siteOfCoords F'.top h := by
  -- Match both neighborhoods to the same box of integral offsets.
  let Offset := {h : Fin 4 → ℤ // ∀ i, 8 * |h i| ≤ q}
  have box {G : BlockFrame} [Fintype G.Cell] (Z : G.Cell) (ho : Odd G.blockSide) (he : ∀ i, 2 * q + 2 < G.extent i) :
      ∃ (M : Finset G.Cell) (e : {z // z ∈ M} ≃ Offset), (∀ z, z ∉ M → (q : ℝ) / 8 ≤ realCellDist z Z) ∧
        ∀ z : {z // z ∈ M}, z.1 = Z + siteOfCoords G.top (e z).1 := by
    obtain ⟨-, recover, bound, small⟩ := hDist G ho (fun i => by have := he i; omega)
    let M : Finset G.Cell := Finset.univ.filter fun z => ∀ i, 8 * |cellOffset Z z i| ≤ q
    have back (h : Offset) : cellOffset Z (Z + siteOfCoords G.top h.1) = h.1 := by
      have hh (i) : 2 * |h.1 i| ≤ q := by linarith [h.2 i, abs_nonneg (h.1 i)]
      exact (small q he Z h.1 h.1 hh hh).1
    let toBox : {z // z ∈ M} → Offset := fun z => ⟨cellOffset Z z.1, (Finset.mem_filter.mp z.2).2⟩
    let fromBox : Offset → {z // z ∈ M} := fun h =>
      ⟨Z + siteOfCoords G.top h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [back h]; exact h.2⟩⟩
    refine ⟨M, ⟨toBox, fromBox, fun z => Subtype.ext (recover Z z.1), fun h => Subtype.ext (back h)⟩,
      ?_, fun z => (recover Z z.1).symm⟩
    intro z hz
    have hfar : ¬ 8 * cellSupDist z Z ≤ q := fun h => by
      apply hz; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.mul_le_mul_left 8 (bound Z z i)).trans h
    unfold realCellDist; linarith [(show (q : ℝ) < 8 * cellSupDist z Z by exact_mod_cast not_le.1 hfar)]
  obtain ⟨M, e, far, hb⟩ := box Y hL hq
  obtain ⟨M', e', far', hb'⟩ := box Y' hL' hq'
  refine ⟨M, M', e.trans e'.symm, far, far', fun z => ⟨(e z).1, (e z).2, hb z, ?_⟩⟩
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using hb' (e'.symm (e z))
theorem three_term_bound {α c N₁ e₁ e₂ e₃ e₄ : ℝ} (hα : 0 ≤ α) (hc : 1 ≤ c) (h1 : 0 ≤ N₁)
    (he₁ : e₁ ≤ e₄) (he₂ : e₂ ≤ e₄) (he₃ : e₃ ≤ e₄) (he₄ : 0 ≤ e₄) : (α * e₁ + α * c * N₁ * e₂) +
    (α * e₁ + α * c * N₁ * (e₁ + e₃)) + (α * e₁ + α * c * N₁ * e₂) ≤ α * c * (3 + 4 * N₁) * e₄ := by
  have a1 : α * e₁ ≤ α * c * e₄ :=
    (mul_le_mul_of_nonneg_left (he₁.trans (le_mul_of_one_le_left he₄ hc)) hα).trans_eq (mul_assoc _ _ _).symm
  have a2 : α * c * N₁ * e₂ ≤ α * c * N₁ * e₄ := mul_le_mul_of_nonneg_left he₂ (by positivity)
  suffices a3 : α * c * N₁ * (e₁ + e₃) ≤ α * c * N₁ * (2 * e₄) by nlinarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end Decoupling
open Decoupling YangMills.Construction.ColdStepAtMirrorFrames.LocalCalculus in
theorem expectationDecouples_of_parts (hP : stepLawLocalDecomposition) (hM : matchedCellPartsGradientBound)
    (hF1 : frozenExpectationDifferenceBound) (hF2 : expectationComparisonBound)
    (hFz : FrozenPotentialExpectationFactorizes) (hW : _root_.YangMills.Construction.CellCounting.ExpDecaySumBounded)
    (hCnt : cellBondsCardStatement) (hDist : cellOffsetStatement) : expectationDecouples := by
  choose! Wf hW0f hWf using frameDecaySums hW hCnt
  set Sf : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ := fun U => Wf U.L (U.κ / 4) with hSf
  set G : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ → ℝ := fun U c =>
    max (c * (3 + 4 * freezeGradientConstant U.chainParams.lam (Sf U))) (Real.exp (U.κ * U.blockIndex / 2 ^ 7)) with hG
  refine SummableBounds.joinAtLoweredSmallnessConstant StepLawLocalDecomposition matchedCellPartsGradientBoundAt ExpectationDecouples G hP hM ?_
  intro T c hc hodd hn hy hE hη hη1 hκ hσ hch hcut hGle hParts hMatch
  intro t x s l F F' V V' Y Y' q ι _ _ j j' α A A' hx hs hs1 hl hTF hTF' hV hV' hAg hpair hα hdA hdA' hadm
  have hρ := StepParameters.ballRadius_pos_of hσ
  have hlam : 0 < T.chainParams.lam := hch.positivity.2.2.1
  have hx1 : 1 ≤ x := hy.trans hx; have hκ4 : 0 < T.κ / 4 := by positivity
  set S := Sf T with hSdef; have hSn : 0 ≤ S := hW0f _ _
  obtain ⟨bonds, cells, _⟩ := hWf T.L _ hκ4 hodd _ le_rfl
  have hq (i) := (hAg.1 i).resolve_left (hTF.extent_ne_zero hn i)
  have hq' (i) := (hAg.2.1 i).resolve_left (hTF'.extent_ne_zero hn i)
  have hL : Odd F.blockSide := by rw [hTF.1]; exact hodd
  have hL' : Odd F'.blockSide := by rw [hTF'.1]; exact hodd
  haveI := hTF.finite_cells hn; haveI := hTF'.finite_cells hn
  letI : Fintype F.Cell := Fintype.ofFinite _
  letI : Fintype F'.Cell := Fintype.ofFinite _
  have hS := bonds F hTF.1 (fun i => (Nat.le_add_left _ _).trans (hq i).le)
  have hS2 := bonds F' hTF'.1 (fun i => (Nat.le_add_left _ _).trans (hq' i).le)
  have hSp := cells F; have hSp2 := cells F'
  obtain ⟨Ψ, ag, good, sum, terms⟩ := hParts t x s l F V hx hs hs1 hl hTF hV
  obtain ⟨Ψ', ag', good', sum', terms'⟩ := hParts t x s l F' V' hx hs hs1 hl hTF' hV'
  set Eo := l.amplitude T.energyRatio with hEo
  have hE₃ : 0 ≤ T.energyRatio := div_nonneg (zero_le_one.trans hE) hη.le
  have hEo1 : 1 ≤ Eo := by cases l <;> simp [hEo, StepLaw.amplitude, hE₃]
  specialize terms 1 le_rfl hEo1 hx1
  specialize terms' 1 le_rfl hEo1 hx1; rw [div_one] at terms terms'
  set cc := c * Eo with hcc; have hcc1 : 1 ≤ cc := one_le_mul_of_one_le_of_one_le hc hEo1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set Φ := l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V with hΦ
  set Φ' := l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V' with hΦ'
  set e₄ := Real.exp (-(T.κ * q / 2 ^ 7)) with he₄; have he₄0 : 0 < e₄ := Real.exp_pos _
  have hnum : (max (c * (3 + 4 * freezeGradientConstant T.chainParams.lam S)) (Real.exp (T.κ * T.blockIndex / 2 ^ 7))) ≤ T.Cs := hGle
  obtain ⟨hCs1, hCs2⟩ := max_le_iff.mp hnum; have hEo2 : Eo ≤ Eo ^ 2 := by nlinarith
  rcases lt_or_ge q T.blockIndex with hnq | hnq
  · refine hadm.expectation_sub_le.trans ?_
    have hexp : 1 ≤ T.Cs * e₄ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hCs2 he₄0.le)
      rw [he₄, ← Real.exp_add]; apply Real.one_le_exp
      linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnq.le) hκ.le]
    have h1 : 1 ≤ T.Cs * e₄ * Eo ^ 2 := one_le_mul_of_one_le_of_one_le hexp (one_le_pow₀ hEo1)
    exact (le_mul_of_one_le_left hα h1).trans_eq (by ring)
  have hS1 := abs_expectation_sub_frozen_le hF1 (F := F) (Y := Y) (q := q) (A := A) hρ hκ hlam hx1 hcc1 hα
    hcut ag good hS hSp terms sum hdA hadm.left
  have hS3 := abs_expectation_sub_frozen_le hF1 (F := F') (Y := Y') (q := q) (A := A') hρ hκ hlam hx1 hcc1 hα
    hcut ag' good' hS2 hSp2 terms' sum' hdA' hadm.right
  have hpr := hpair.isBoxPairing; have hμ : 0 ≤ x * T.chainParams.lam := by positivity
  have splitOf (G : BlockFrame) (Ψ₀ H₀ : StepVariable (finiteCells G) → ℝ) (Z : G.Cell)
      (j₀ : ι → ↥(chordBonds (finiteCells G))) (hc₀ : Continuous Ψ₀) (hinj : Function.Injective j₀)
      (hrange : ∀ b, b ∈ bondsNearCell Z q ↔ ∃ i, j₀ i = b) :
      ballExpectation (cutoffFactor T.ballRadius T.p) (frozenPotential (bondsNearCell Z q) (x * T.chainParams.lam) Ψ₀)
        (fun η => H₀ (restrictToBonds (bondsNearCell Z q) η)) =
      ballExpectation (cutoffFactor T.ballRadius T.p) (fun ξ => Ψ₀ (pushforwardField j₀ ξ))
        (fun ξ => H₀ (pushforwardField j₀ ξ)) := by
    let e₀ : ι ≃ {b // b ∈ bondsNearCell Z q} :=
      (Equiv.ofInjective j₀ hinj).trans (Equiv.subtypeEquivRight fun b => (hrange b).symm)
    exact hFz (↥(chordBonds (finiteCells G))) ι (bondsNearCell Z q) e₀ T.ballRadius (x * T.chainParams.lam) T.p Ψ₀ H₀
      hρ hcut hc₀ hμ
  rw [splitOf F Ψ A Y j good.continuous hpr.injective_left hpr.mem_left_iff] at hS1
  rw [splitOf F' Ψ' A' Y' j' good'.continuous hpr.injective_right hpr.mem_right_iff] at hS3
  obtain ⟨hdist, hYd⟩ := IsShortPairing.distances hDist hL (hTF'.1.trans hTF.1.symm) hq hq' hpair
  obtain ⟨M, M', φ, hfar, hfar', hmatch⟩ := exists_offset_matching hDist hL hL' hq hq' Y Y'
  have embAg : ∀ ξ ∈ openPolyball ι T.ballRadius, Ψ (pushforwardField j ξ) = Φ (pushforwardField j ξ) :=
    fun ξ hξ => ag _ (pushforwardField_mem_openPolyball hρ j hpr.injective_left hξ)
  have embAg' : ∀ ξ ∈ openPolyball ι T.ballRadius, Ψ' (pushforwardField j' ξ) = Φ' (pushforwardField j' ξ) :=
    fun ξ hξ => ag' _ (pushforwardField_mem_openPolyball hρ j' hpr.injective_right hξ)
  have segAg (v : ℝ) (ξ) (hξ : ξ ∈ openPolyball ι T.ballRadius) : segmentInterpolant (fun ξ =>
    Ψ (pushforwardField j ξ)) (fun ξ => Ψ' (pushforwardField j' ξ)) v ξ = pairingHomotopy j j' Φ Φ' (1 - v) ξ := by
    simp only [segmentInterpolant, pairingHomotopy, embAg ξ hξ, embAg' ξ hξ, sub_sub_cancel]; exact add_comm _ _
  have hS2' := hF2 ((FrameChordBond F)) ((FrameChordBond F')) ι F.Cell F'.Cell T.ballRadius
    T.κ S T.chainParams.lam x cc (Real.exp (-(4 * T.κ * q))) (q : ℝ) (Real.sqrt x * α) (α * Real.exp (-(4 * T.κ * q)))
    T.p bondCell realCellDist Ψ
    (stepLawCellPart l s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V) Y
    bondCell realCellDist Ψ' (stepLawCellPart l s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V') Y'
    j j' M M' φ (fun ξ => A (pushforwardField j ξ)) (fun ξ => A' (pushforwardField j' ξ)) hρ hκ hlam hx1 hcc1
    (Real.exp_pos _).le hq0 (by positivity) hcut isPseudoMetricOnBonds_realCellDist
    isPseudoMetricOnBonds_realCellDist good good' hS hSp hS2 hSp2
    terms sum terms' sum' hpr.injective_left hpr.injective_right
    (fun k k' => congrArg Nat.cast (hdist k k')) hYd hfar hfar'
    (fun z ξ hξ k => by
      obtain ⟨h, hh, e1, e2⟩ := hmatch z
      have := hMatch t x s l F F' V V' Y Y' q ι j j' h hx hs hs1 hl hTF hTF' hV hV' hAg hpair hnq hh ξ hξ k
      rwa [e1, e2])
    (fun v hv0 hv1 => by
      have hd := CutoffExpectation.density_congr (p := T.p) (segAg v)
      obtain ⟨g1, g2⟩ := hadm.hasGradientBound_shared (1 - v) (by linarith) (by linarith)
      refine ⟨hasFrozenGradientBound_of_hasGradientBound hd
          (BlockComparison.contDiffOn_restrictToBlock hρ j hpr.injective_left hdA) g1 (fun b => rfl) hα,
        hasFrozenGradientBound_of_hasGradientBound hd
          (BlockComparison.contDiffOn_restrictToBlock hρ j' hpr.injective_right hdA') g2 (fun b => rfl) hα, ?_⟩
      rw [RemainderProof.ballExpectation_congr_of_density hd, ballExpectation_sub_eq_neg, abs_neg]
      exact hadm.expectation_shared_le hnq (1 - v) (by linarith) (by linarith))
  rw [mul_comm (Real.sqrt x) α, mul_inv_cancel_right₀ (show Real.sqrt x ≠ 0 by positivity)] at hS2'
  set N₁ := freezeGradientConstant T.chainParams.lam S with hN₁
  have hN₁0 : 0 ≤ N₁ := by simp only [hN₁, freezeGradientConstant]; positivity
  have hκq : 0 ≤ T.κ * q := by positivity
  have decay {r : ℝ} (hr : T.κ * q / 2 ^ 7 ≤ r) : Real.exp (-r) ≤ e₄ := Real.exp_le_exp.mpr (neg_le_neg hr)
  have l1 : Real.exp (-(4 * T.κ * q)) ≤ e₄ := decay (by linarith)
  have l2 : Real.exp (-(T.κ * q / 16)) ≤ e₄ := decay (by linarith)
  have l3 : Real.exp (-(T.κ * q / 32)) ≤ e₄ := decay (by linarith)
  have tri {a b c d g h : ℝ} (hab : |a - b| ≤ g) (hcb : |c - b| ≤ h) (hdc : |d - c| ≤ g) : |a - d| ≤ g + h + g := by
    rw [abs_sub_comm] at hcb hdc
    exact (abs_sub_le a c d).trans (add_le_add ((abs_sub_le a b c).trans (add_le_add hab hcb)) hdc)
  refine (tri hS1 hS2' hS3).trans ((three_term_bound hα hcc1 hN₁0 l1 l2 l3 he₄0.le).trans ?_)
  have h5 : c * (3 + 4 * N₁) * Eo ≤ T.Cs * Eo ^ 2 :=
    mul_le_mul hCs1 hEo2 (zero_le_one.trans hEo1) ((Real.exp_pos _).le.trans hCs2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 hα) he₄0.le)
  rw [hcc]; exact le_of_eq (by ring)
end TorusFreezing
end YangMills.Construction

namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
open TorusComparison.BlockExpansionAdmissibility (bondDeriv_const_mul)
namespace FlatLimitOfFamily
theorem subtractTrivial_smul (c : ℝ) (h : LocalFamily) (F : BlockFrame) (y : F.Site F.depth) :
    subtractTrivial (c • h) F y = fun U => c * subtractTrivial h F y U :=
  funext fun _ => (mul_sub _ _ _).symm

theorem cellCentredExpansion_smul {F : BlockFrame} (star : Bool) (a ρA : ℝ) (m : ℕ) (c : ℝ)
    (h : LocalFamily) (Y : F.Cell) (η : StepVariable (finiteCells F)) :
    cellCentredExpansion star a ρA m (c • h) Y η = fun V => c * cellCentredExpansion star a ρA m h Y η V := by
  funext V; simp only [cellCentredExpansion, centredExpansion, subtractTrivial_smul, Finset.mul_sum]

theorem isRegularFamily_scaleFamily {L t n₀ : ℕ} {σ δ ε ε₃ c b : ℝ} {h : LocalFamily} (hc : 0 ≤ c)
    (hcb : c ≤ b) (hh : IsRegularFamily L t n₀ σ δ ε ε₃ h) : IsRegularFamily L t n₀ σ δ (b * ε) (b * ε₃) (c • h) := by
  refine ⟨fun F hF y W hW k b X => contDiffAt_const.mul (hh.smooth F hF y W hW k b X),
    fun F hF y W γ hW => congrArg (c * ·) (hh.gauge_invariant F hF y W γ hW),
    fun F hF y g W hW => congrArg (c * ·) (hh.translation_invariant F hF y g W hW), ?_, ?_, ?_⟩
  · intro F hF y W k b X hW h1 h3 hX
    have e : bondDeriv ((c • h) F y) W b X = c * bondDeriv (h F y) W b X := bondDeriv_const_mul c (h F y) W b X
    rw [e, abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul hcb (hh.decay F hF y W k b X hW h1 h3 hX) (abs_nonneg _) (hc.trans hcb)).trans_eq ?_
    split_ifs <;> ring
  · intro F F' hF hF' y y' W W' r k e X hW hW' hA hk he hX
    rw [subtractTrivial_smul, subtractTrivial_smul, bondDeriv_const_mul, bondDeriv_const_mul,
      ← mul_sub, abs_mul, abs_of_nonneg hc, mul_div_assoc]
    exact mul_le_mul hcb (hh.locality F F' hF hF' y y' W W' r k e X hW hW' hA hk he hX) (abs_nonneg _) (hc.trans hcb)
  · obtain ⟨q, hq, hz⟩ := hh.flat_limit; refine ⟨fun b b' X X' => c * q b b' X X', @fun b b' X X' => ?_, ?_⟩
    · refine ((hq b b' X X').const_mul c).congr fun n => ?_
      exact (bondDeriv_const_mul c (h (cubicTorusFrame L t n) 0) _ _ _).symm
    · intro Fm Fm' B B' h1 h2 h3 h4; simpa using (hz Fm Fm' B B' h1 h2 h3 h4).mul_left c
theorem normalize {T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters} {t : ℕ} {ε : ℝ}
    {h : LocalFamily} (hE : 1 ≤ T.E) (hε : 0 < ε) (hh : IsRegularFamily T.L t T.n₀ T.σ T.decayRate ε (ε / T.η₃) h) :
    ∃ c : ℝ, 0 < c ∧ c * ε = T.E ∧ IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio (c • h) := by
  have hc := div_pos (zero_lt_one.trans_le hE) hε
  have he := div_mul_cancel₀ T.E hε.ne'; refine ⟨_, hc, he, ?_⟩
  have hrow := isRegularFamily_scaleFamily hc.le le_rfl hh; rwa [← mul_div_assoc, he] at hrow
theorem flatLimitOfFamily_of_aboveFrame (hF : flatLimitAboveFrameStatement) : flatLimitOfFamilyStatement := by
  refine EventuallyInParameters.mono_ordered hF ?_; intro T hE hT t x ε h hx hε hh
  obtain ⟨c, hc, -, hrow⟩ := normalize (T := T) hE.one_le_E hε hh; obtain ⟨q, hq, hv⟩ := hT t x (c • h) hx hrow
  refine ⟨fun b b' X X' => c⁻¹ * q b b' X X', fun b b' X X' => ?_, fun X μ ν hX hμ => ?_⟩
  · refine ((hq b b' X X').const_mul c⁻¹).congr fun n => ?_
    unfold secondDerivAtUniform expansionAtFrameFamily
    rw [cellCentredExpansion_smul, bondDeriv_const_mul, inv_mul_cancel_left₀ hc.ne']
  · obtain ⟨v, hs, hb⟩ := hv X μ ν hX hμ; rw [abs_nonpos_iff.mp hb] at hs
    exact ⟨_, hs.mul_left c⁻¹, by simp⟩
end FlatLimitOfFamily

open FlatLimitOfFamily (cellCentredExpansion_smul)
private theorem unscale {c d A E ε D : ℝ} (hc : 0 < c) (he : c * ε = E) (h : |c * d| ≤ A * E / D) :
    |d| ≤ A * ε / D := by
  rw [abs_mul, abs_of_pos hc, ← he, mul_left_comm A, mul_div_assoc] at h; exact le_of_mul_le_mul_left h hc
theorem TransportOfFamily.transportAtEveryScale_of_scaling (hT : expansionTransportStatement) :
    TransportAtEveryScale := by
  refine EventuallyInParameters.mono_ordered hT ?_; intro T hE ht ε hε t x h F V hx hh hF hV star
  obtain ⟨c, hc, hcε, hrow⟩ := FlatLimitOfFamily.normalize (T := T) hE.one_le_E hε hh
  obtain ⟨hA, hB⟩ := ht t x (c • h) F V hx hrow hF hV star
  have hE₃ : c * (ε / T.η₃) = T.energyRatio := by rw [← mul_div_assoc, hcε] <;> rfl
  refine ⟨⟨@fun Y k b X => ?_, ?_, @fun Y η b X hη' hX => ?_⟩, ?_⟩
  · have h0 := hA.smooth Y k b X; rw [cellCentredExpansion_smul] at h0
    have h1 := (contDiffAt_const (c := c⁻¹)).mul h0
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ((inv_mul_cancel_left₀ hc.ne' _).symm))
  · intro Y k b X h1 h2 hX; have hbound := hA.lowDeriv Y k b X h1 h2 hX
    rw [cellCentredExpansion_smul, bondDeriv_const_mul] at hbound; exact unscale hc hcε hbound
  · have hbound := hA.thirdDeriv Y η b X hη' hX
    rw [cellCentredExpansion_smul, bondDeriv_const_mul] at hbound; exact unscale hc hE₃ hbound
  · intro F' V' Y Y' r hF' hV' hAg k e X hk he hX
    have hbound := hB F' V' Y Y' r hF' hV' hAg k e X hk he hX
    rw [cellCentredExpansion_smul, cellCentredExpansion_smul, bondDeriv_const_mul, bondDeriv_const_mul, ← mul_sub] at hbound
    exact unscale hc hcε hbound
end YangMills.Construction.Interpolation
