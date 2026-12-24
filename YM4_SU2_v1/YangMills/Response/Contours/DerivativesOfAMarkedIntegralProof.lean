import YangMills.Polymers.Contours.FramesAlongUnitsProof
import YangMills.Polymers.Contours.JetsOfAMarkedFamilyProof
import YangMills.Response.States.ProductsOfMarksAtOneLevelProof
open scoped Classical
noncomputable section
open scoped Quaternion Topology
open MeasureTheory Filter
namespace YangMills.Construction
namespace AvoidingParts
open BlockAverages LumpContours TorusFields StepSettings
def AvoidingPartNonnegAntitone : Prop := ∀ R : StepSetup, R.HasExpansions → ∀ n [NeZero n], R.params.n₀ ≤ n →
    ∀ W : TorusField (n * R.params.side), (∀ A : Finset (TorusSite n), 0 ≤ R.avoidingPart A W) ∧
    ∀ A B : Finset (TorusSite n), B ⊆ A → R.avoidingPart A W ≤ R.avoidingPart B W
end AvoidingParts

namespace ClusterExpansionOfAStep
open MeasureTheory StepSettings TorusLumps TorusFields
theorem avoidingPart_nonneg_antitone : AvoidingParts.AvoidingPartNonnegAntitone := by
  refine @fun R hR n _ hn W => ⟨fun A => ENNReal.toReal_nonneg, fun A B hBA => ?_⟩
  refine ENNReal.toReal_mono ?_ (Finset.sum_le_sum_of_subset ?_)
  · refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R.functional (n * R.params.side) W)) ?_
    rw [← hR.2.sum (n * R.params.side) (IsBlockTorusSide.of_coarse_floor hn) W]
    refine Finset.sum_le_sum_of_subset fun Y hY => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢; exact hY.1
  intro Y hY; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
  refine ⟨hY.1, hY.2.mono_right (@fun z hz => ?_)⟩
  simp only [sitesInBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hBA hz
end ClusterExpansionOfAStep

open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps TorusBalls StepSettings RenormalizationStepParameters
  StepMarks StepCosts MarkedIntegrals MovedTopMarks BondMoves PolymerCumulant KernelVariation StepGas AvoidingParts
namespace ClusterExpansionOfAStep.LogMarkedIntegral
variable {n : ℕ}
def kernelAtField (R : StepSetup) [NeZero n] (V : TorusField n) {k : ℕ} (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (W : TorusField (n * R.params.side)) (u : Fin k → ℝ) : ℝ :=
  kernelAlongPerturbation R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W) V c X u
abbrev KernelDerivativeBounds (R : StepSetup) (Cp : ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (V : TorusField n) (k : ℕ) (c : Fin k → TorusBond n)
  (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
  ∀ W, ContDiff ℝ 40 (kernelAtField R V c X W) ∧ (∀ u, 0 ≤ kernelAtField R V c X W u) ∧
  (∀ u, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (kernelAtField R V c X W) u‖ ≤
    (Cp * (R.params.coupling * R.coupling) * ((k : ℝ) + 1) ^ 2) ^ i * kernelAtField R V c X W u) ∧
  ∀ u, kernelAtField R V c X W u ≤ Real.exp (2 * (R.params.coupling * R.coupling) * k) * kernelAtField R V c X W 0
def markAtField (R : StepSetup) (V : TorusField n) {k : ℕ} (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (b : TorusBond (n * R.params.side))
    (W : TorusField (n * R.params.side)) (u : Fin k → ℝ) : ℝ := R.bondMark (perturb c X u V) W b
-- Both kinds of bond have a logarithmic mark. The chart of a noncrossing
-- bond has stationary centre, corresponding to the zero linear map.
private theorem markAtField_eq_log (R : StepSetup) [NeZero n] (V : TorusField n) {k : ℕ}
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (b : TorusBond (n * R.params.side)) (W : TorusField (n * R.params.side)) :
    ∃ (Ξ : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions) (g : UnitQuaternion),
      (Ξ = 0 ∨ Ξ = bondMoveLinear c X (parentBlock R.params.side b.1, b.2)) ∧
      markAtField R V c X b W = markAlongLog (fun v => cutoffFactor (R.params.threshold / 64) R.barrierFn ‖v‖)
        Ξ g (frameAlongMove R.params R.anchorRadius R.depth R.frameReach V c X b) := by
  let Y := parentBlock R.params.side b.1
  let gauge := BlockTrees.blockGauge R.params.side W
  let g := gauge b.1 * W b.1 b.2 * (gauge (b.1 + TorusFields.unitStep _ b.2))⁻¹
  have hmark (u) : markAtField R V c X b W u = StepSettings.bondMark R (perturb c X u V) W b := rfl
  by_cases hx : IsCrossingBond (F := stepBlockFrame R.params.side n)
      (torusSiteInFrame (stepBlockFrame R.params.side n) 0 b.1, b.2)
  · refine ⟨bondMoveLinear c X (Y, b.2), g * (V Y b.2)⁻¹, Or.inr rfl, funext fun u => ?_⟩
    simp only [hmark, StepSettings.bondMark, StepSetup.ballRadius, markAlongLog, frameAlongMove,
      BlockTrees.chartCoord_eq, if_pos hx, perturb_eq_expUnit_mul, mul_inv_rev, mul_assoc, g, Y, gauge]
  · refine ⟨0, g, Or.inl rfl, funext fun u => ?_⟩
    simp only [hmark, StepSettings.bondMark, StepSetup.ballRadius, markAlongLog, frameAlongMove,
      BlockTrees.chartCoord_eq, if_neg hx, _root_.zero_apply, TorusFields.expUnit_zero, inv_one, mul_one, g, gauge]
abbrev massWithKernel (R : StepSetup) [NeZero n] (V : TorusField n) {k : ℕ} (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (K : TorusField (n * R.params.side) → (Fin k → ℝ) → ℝ)
    (A : Finset (TorusSite n)) (u : Fin k → ℝ) : ℝ := bondWeightedIntegral (fieldHaar (n * R.params.side))
    (chartBondsInBlocks R.params.side) (fun A W => R.avoidingPart A W) K (fun b => markAtField R V c X b) A u
theorem card_le_of_near_bonds (L : ℕ) [NeZero L] [NeZero n] {k m : ℕ}
    (c : Fin k → TorusBond n) (near : Finset (TorusBond (n * L))) {x : ℝ} (hx : 1 ≤ x) (hm : (m : ℝ) ≤ 2 * x)
    (hk : (k : ℝ) ≤ 9) (hin : 4 * m + 5 < n → ∀ b ∈ near, ∃ l, supDist (parentBlock L b.1) (c l).1 ≤ m) :
    (near.card : ℝ) ≤ 9 * (13 * x) ^ 4 * (4 * (2 * (L : ℝ)) ^ 4) := by
  obtain ⟨D, hD, hmem⟩ : ∃ D : Finset (TorusSite n), (D.card : ℝ) ≤ 9 * (13 * x) ^ 4 ∧
      ∀ b ∈ near, parentBlock L b.1 ∈ D := by
    by_cases hs : 4 * m + 5 < n
    · let A := Finset.univ.image fun l => (c l).1; have ha : A.card ≤ k := Finset.card_image_le.trans (by simp)
      refine ⟨thickening m A, ?_, fun b hb => ?_⟩
      · have ht : ((thickening m A).card : ℝ) ≤ k * (2 * (m : ℝ) + 1) ^ 4 := by
          exact_mod_cast (card_thickening_finset_le m A).trans (Nat.mul_le_mul_right _ ha)
        exact ht.trans (mul_le_mul hk (pow_le_pow_left₀ (by positivity) (by linarith) 4) (by positivity) (by norm_num))
      · obtain ⟨l, hl⟩ := hin hs b hb
        exact (mem_thickening _ _ _).mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), hl⟩
    · refine ⟨Finset.univ, ?_, fun b _ => Finset.mem_univ _⟩
      have hn : (n : ℝ) ≤ 13 * x := by linarith [show (n : ℝ) ≤ 4 * (m : ℝ) + 5 by exact_mod_cast not_lt.mp hs]
      simpa [TorusSite, ZMod.card] using (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 4).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 9))
  have hb : (near.card : ℝ) ≤ D.card * (L : ℝ) ^ 4 * 4 := by
    exact_mod_cast BlockPlaces.card_bonds_inBlocks_le near hmem
  refine hb.trans ?_; rw [mul_assoc, mul_comm _ (4 : ℝ)]
  exact mul_le_mul hD (by linarith [show 0 ≤ (L : ℝ) ^ 4 by positivity]) (by positivity) (by positivity)
theorem rate_product_le {N G Cp a Q x k : ℝ} (hN : N ≤ 9 * (13 * x) ^ 4 * G) (hx : 1 ≤ x) (hk0 : 0 ≤ k)
    (hk : k ≤ 9) (hCp : 1 ≤ Cp) (ha : 1 ≤ a) (hQ : 1 ≤ Q) (hG : 0 ≤ G) :
    (N + 1) * (2 * (Cp * (a * x) * (k + 1) ^ 2) * Q) ≤ ((9 * 13 ^ 4 * G + 1) * (200 * Cp * a * Q)) * x ^ 5 := by
  have hN1 : N + 1 ≤ (9 * 13 ^ 4 * G + 1) * x ^ 4 := by
    rw [add_mul, one_mul]; exact add_le_add (hN.trans_eq (by ring)) (one_le_pow₀ hx)
  have hk10 : (k + 1) ^ 2 ≤ 100 := by nlinarith
  have hP2 : 2 * (Cp * (a * x) * (k + 1) ^ 2) * Q ≤ (200 * Cp * a * Q) * x := by
    calc _ ≤ 2 * (Cp * (a * x) * 100) * Q := by gcongr
         _ = _ := by ring
  exact (mul_le_mul hN1 hP2 (by positivity) (by positivity)).trans_eq (by ring)
theorem one_le_marked_rate {L Cp a Q : ℝ} (hCp1 : 1 ≤ Cp) (ha : 1 ≤ a) (hQ : 1 ≤ Q) :
    1 ≤ (9 * 13 ^ 4 * (4 * (2 * L) ^ 4) + 1) * (200 * Cp * a * Q) := by
  have h0 : 0 ≤ 9 * 13 ^ 4 * (4 * (2 * L) ^ 4) := by positivity
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hCp1) ha) hQ)
theorem marked_threshold_bounds {yg yf y x c D : ℝ} (hc : 0 < c)
    (hy : max (max yg yf) (max 1 (max (1 / c) D)) ≤ y) (hyx : y ≤ x) : yg ≤ y ∧ yf ≤ x ∧ 1 ≤ x ∧ D ≤ x ∧ 1 ≤ c * x := by
  simp only [max_le_iff] at hy; obtain ⟨⟨hyg, hyf⟩, hy1, hyc, hyD⟩ := hy
  exact ⟨hyg, hyf.trans hyx, hy1.trans hyx, hyD.trans hyx,
    by simpa only [mul_comm x c] using (div_le_iff₀ hc).mp (hyc.trans hyx)⟩

theorem cutoffMarkDerivativeBounds (hMk : LogMarkSmoothness) (hCut : QuaternionCutoffSmoothBounded)
    {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hsmall : ρ ≤ 1 / 64) (hcut : IsCutoff ρ p) :
    ∃ q : ℝ → ℝ → ℝ, MarkDerivativeBounds (fun v => cutoffFactor ρ p ‖v‖) q := by
  obtain ⟨hψs, hψb⟩ := hCut ρ p hρ hcut
  refine hMk (fun v => cutoffFactor ρ p ‖v‖) ρ hsmall ?_ hψb (@fun v hv => ?_)
  · have h40 := contDiff_infty.mp hψs 40; have hc : ((40 : ℕ) : WithTop ℕ∞) = 40 := by norm_num
    rwa [hc] at h40
  · unfold cutoffFactor; rw [if_neg (not_lt.mpr hv)]

def rateCoefficient (R : StepSetup) (Cp Q₀ : ℝ) : ℝ :=
  (9 * 13 ^ 4 * (4 * (2 * (R.params.side : ℝ)) ^ 4) + 1) * (200 * Cp * R.params.coupling * Q₀)
structure KernelJetBounds (R : StepSetup) (Kf : ℕ → ℝ) (q : ℝ → ℝ → ℝ) (Cp : ℝ) : Prop where
  hasExpansions : R.HasExpansions
  avoiding : AvoidingParts.AvoidingPartNonnegAntitone
  one_le_coupling : 1 ≤ R.coupling
  threshold_pos : 0 < R.params.threshold
  anchorRadius_le_one : R.anchorRadius ≤ 1
  one_le_paramCoupling : 1 ≤ R.params.coupling
  frameConst_nonneg : ∀ j, 0 ≤ Kf j
  frames : FrameDerivativeBounds R.params R.anchorRadius R.depth R.frameReach Kf
  markBounds : MarkDerivativeBounds (fun v => cutoffFactor (R.params.threshold / 64) R.barrierFn ‖v‖) q
  coldNear : ColdNearStatement
  one_le_kernelRate : 1 ≤ Cp
  kernel : KernelDerivativeBounds R Cp
  integral_pos : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V' : TorusField n,
    IsCold (9 / 8 * R.params.threshold) V' → ∀ A : Finset (TorusSite n), 0 < R.markedIntegral A V'
  insert_le : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ V' : TorusField n, IsCold (9 / 8 * R.params.threshold) V' →
    ∀ (A : Finset (TorusSite n)) (Y : TorusSite n), R.markedIntegral A V' ≤ 2 * R.markedIntegral (insert Y A) V'
  cutoff_mem : ∀ s : ℝ, 0 ≤ s → 0 ≤ cutoffFactor (R.params.threshold / 64) R.barrierFn s ∧
    cutoffFactor (R.params.threshold / 64) R.barrierFn s ≤ 1
def logConstant : ℝ := (Nat.factorial 40 : ℝ) * ∑ i ∈ Finset.range 41, ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖
theorem logConstant_nonneg : 0 ≤ logConstant := by unfold logConstant; positivity
def nearMarkBound (Kf : ℕ → ℝ) (q : ℝ → ℝ → ℝ) : ℝ := max 1 (q ((∑ i ∈ Finset.range 41, 9 ^ i * Kf i) + 1) 9)
set_option maxRecDepth 4096 in
/-- Derivatives of the log mass and of normalized marked observables
use the same positive denominator and the same set of moving bonds. -/
theorem marked_integral_at_zero {R : StepSetup} {Kf : ℕ → ℝ} {q : ℝ → ℝ → ℝ} {Cp : ℝ}
    (S : KernelJetBounds R Kf q Cp) (hD : ParametricIntegral.ContDiffOnIntegralStatement)
    (n : ℕ) [NeZero n] (hn : R.params.n₀ ≤ n) (A : Finset (TorusSite n))
    (V : TorusField n) (hV : IsCold (9 / 8 * R.params.threshold) V)
    (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hu : AreUnitVectors X) :
    let Z := fun u => R.markedIntegral A (perturb c X u V)
    let D := rateCoefficient R (2 * Cp) (nearMarkBound Kf q) * R.coupling ^ 5
    (ContDiffAt ℝ 40 (fun u => Real.log (Z u)) 0 ∧ (k ≤ 9 → ∀ j, 1 ≤ j → j ≤ 40 →
      ‖iteratedFDeriv ℝ j (fun u => Real.log (Z u)) 0‖ ≤ logConstant * D ^ j)) ∧
    ∀ (g : TorusField (n * R.params.side) → (Fin k → ℝ) → ℝ) (B : ℝ), 0 ≤ B → (∀ u, Measurable (fun W => g W u)) →
      (∀ W, ContDiff ℝ 40 (g W) ∧ ∀ u, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (g W) u‖ ≤ ((k : ℝ) + 1) ^ i * B) →
      let f := fun u => massWithKernel R V c X (fun W t => g W t * kernelAtField R V c X W t) A u / Z u
      ContDiffAt ℝ 40 f 0 ∧ (k ≤ 9 → ∀ j, 1 ≤ j → j ≤ 40 →
        ‖iteratedFDeriv ℝ j f 0‖ ≤ B * (quotientConstant * D ^ j)) := by
  intro Z D; obtain ⟨hrow, hL, hx1, hσ, hρA1, ha1, hKf, hfr, hq, hC, hCp1, hKer, hpos, hhalf, hcutb⟩ := S
  let K := kernelAtField R V c X; let P := Cp * (R.params.coupling * R.coupling) * ((k : ℝ) + 1) ^ 2
  let κ := Real.exp (2 * (R.params.coupling * R.coupling) * k)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hkp : (k : ℝ) + 1 ≤ P := by
    refine (le_self_pow₀ hk1 (by norm_num : (2 : ℕ) ≠ 0)).trans ?_
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le hCp1 (one_le_mul_of_one_le_of_one_le ha1 hx1))
  have hP1 : 1 ≤ P := hk1.trans hkp; have hker := hKer n V k c X hu
  have hposK : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ∀ Z, 0 < massWithKernel R V c X K Z u :=
    (hC n V k c X 0 (9 / 8 * R.params.threshold) (by simpa only [TorusFields.perturb_zero] using hV)).mono fun u hu Z => hpos n hn _ hu Z
  have hV54 : IsCold (5 / 4 * R.params.threshold) V := fun p μ ν h => (hV p μ ν h).trans (by linarith)
  let all := chartBonds R.params.side n
  let f := fun b => frameAlongMove R.params R.anchorRadius R.depth R.frameReach V c X b
  have hfacts := hfr n hn V hV54 k c X hu
  let M : ℝ := max (k : ℝ) 9; have hkM : (k : ℝ) ≤ M := le_max_left _ _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS : ∑ l, ‖X l‖ ≤ M := by
    simpa only [hu _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hkM
  let near := all.filter fun b =>
    4 * R.frameReach + 5 < n → ∃ l, supDist (parentBlock R.params.side b.1) (c l).1 ≤ R.frameReach
  have hnear : near ⊆ all := Finset.filter_subset _ _
  have hoff (b) (hb : b ∈ all) (hbn : b ∉ near) : (∀ᶠ u in 𝓝 (0 : Fin k → ℝ), f b u = f b 0) ∧
        ¬ ∃ l, c l = (parentBlock R.params.side b.1, b.2) := by
    have hno : ¬ (4 * R.frameReach + 5 < n → ∃ l, supDist (parentBlock R.params.side b.1) (c l).1 ≤ R.frameReach) :=
      fun h => hbn (Finset.mem_filter.mpr ⟨hb, h⟩)
    rw [Classical.not_imp] at hno; refine ⟨(hfacts b hb).2.2.2 hno.1 (fun l h hh he => hno.2 ⟨l, ?_⟩), ?_⟩
    · rw [he]; exact TorusFields.supDist_add_le_of_offsetInBox _ hh.1
    · exact fun ⟨l, he⟩ => hno.2 ⟨l, by rw [he]; simp [supDist_self]⟩
  -- A single neighbourhood controls every marked bond and every derivative we need.
  let F₀ := ∑ i ∈ Finset.range 41, M ^ i * Kf i
  have hcont (b) (hb : b ∈ all) (i : ℕ) (hi : i ∈ Finset.Icc 1 40) :
      ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), ‖iteratedFDeriv ℝ i (f b) u‖ < F₀ + 1 := by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have h1 := (hfacts b hb).2.2.1 i hi1 hi2
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hkM i) (hKf i)
    have h3 := Finset.single_le_sum (f := fun i => M ^ i * Kf i)
      (fun i _ => mul_nonneg (pow_nonneg (hk0.trans hkM) i) (hKf i)) (Finset.mem_range.mpr (show i < 41 by omega))
    exact ((hfacts b hb).1.continuousAt_iteratedFDeriv (show (i : WithTop ℕ∞) ≤ 40 by exact_mod_cast hi2)).norm.eventually_lt continuousAt_const
      ((h1.trans (h2.trans h3)).trans_lt (lt_add_one F₀))
  have hev : ∀ᶠ u in 𝓝 (0 : Fin k → ℝ), (∀ A : Finset (TorusSite n), 0 < massWithKernel R V c X K A u) ∧
      (∀ b ∈ all, ContDiffAt ℝ 40 (f b) u) ∧ (∀ b ∈ all, ∀ i ∈ Finset.Icc 1 40, ‖iteratedFDeriv ℝ i (f b) u‖ < F₀ + 1) ∧
      (∀ b ∈ all, b ∉ near → f b u = f b 0) := by
    refine hposK.and (((Filter.eventually_all_finset all).mpr fun b hb => (hfacts b hb).1.eventually (by simp)).and
      (((Filter.eventually_all_finset all).mpr fun b hb =>
        (Filter.eventually_all_finset _).mpr (hcont b hb)).and ?_))
    refine (Filter.eventually_all_finset all).mpr fun b hb => ?_
    by_cases hbn : b ∈ near
    · exact Eventually.of_forall fun u h => absurd hbn h
    · exact (hoff b hb hbn).1.mono fun u h _ => h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let U : Set (Fin k → ℝ) := Metric.ball 0 ε; have hUo : IsOpen U := Metric.isOpen_ball
  have h0U : (0 : Fin k → ℝ) ∈ U := Metric.mem_ball_self hε
  have hfU : ∀ b ∈ all, ContDiffOn ℝ 40 (f b) U := fun b hb u hu => ((hball u hu).2.1 b hb).contDiffWithinAt
  have hmark (b) (hb : b ∈ all) (W) : ContDiffOn ℝ 40 (markAtField R V c X b W) U ∧ ∀ u ∈ U, ∀ j, 1 ≤ j → j ≤ 40 →
        ‖iteratedFDeriv ℝ j (markAtField R V c X b W) u‖ ≤ q (F₀ + 1) M := by
    obtain ⟨Ξ, g, hm, he⟩ := markAtField_eq_log R V c X b W
    have hΞ : ‖Ξ‖ ≤ M := by
      rcases hm with rfl | rfl
      · exact (norm_zero (E := (Fin k → ℝ) →L[ℝ] imaginaryQuaternions)).trans_le (hk0.trans hkM)
      · exact (norm_bondMoveLinear_le c X _).trans hS
    rw [he]
    have h := hq k U (f b) hUo (hfU b hb) (fun u _ => ((hfacts b hb).2.1 u).trans hρA1) Ξ g
    exact ⟨h.1, fun u hu => h.2 u hu (F₀ + 1) M hΞ fun i hi1 hi2 =>
      ((hball u hu).2.2.1 b hb i (Finset.mem_Icc.mpr ⟨hi1, hi2⟩)).le⟩
  have hmark01 (b W u) : 0 ≤ markAtField R V c X b W u ∧ markAtField R V c X b W u ≤ 1 := hcutb _ (norm_nonneg _)
  have hNc : ((40 : ℕ) : WithTop ℕ∞) ≤ 40 := by norm_num
  -- The kernel and marks now satisfy the hypotheses of the logarithmic derivative estimate.
  have hfam : BondExpansion (fieldHaar (n * R.params.side)) 40 U 0
      (fun b : TorusBond (n * R.params.side) => parentBlock R.params.side b.1) all near
      (chartBondsInBlocks R.params.side) (fun A W => R.avoidingPart A W)
      K (fun b => markAtField R V c X b) (P + P) (max 1 (q (F₀ + 1) M)) κ :=
    { isOpen := hUo
      center_mem := h0U
      mem_bonds := fun A b => by simp [chartBondsInBlocks, all]
      integral_pos := fun A u hu => (hball u hu).1 A
      integral_le_two_mul_insert := hhalf n hn (perturb c X 0 V) (by simpa only [TorusFields.perturb_zero] using hV)
      weight_nonneg := fun A W => ((hL R hrow n hn W).1 A)
      weight_antitone := fun A B W h => (hL R hrow n hn W).2 A B h
      kernel_nonneg := fun W u _ => (hker W).2.1 u
      kernel_contDiffOn := fun W => ((hker W).1.of_le hNc).contDiffOn
      kernel_iteratedFDeriv_le := fun W i hi u _ => ((hker W).2.2.1 u i hi).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hP1)
          (le_add_of_nonneg_right (zero_le_one.trans hP1)) i) ((hker W).2.1 u))
      kernel_le_center := fun W u _ => (hker W).2.2.2 u
      mark_nonneg := fun b _ W u _ => (hmark01 b W u).1
      mark_le_one := fun b _ W u _ => (hmark01 b W u).2
      mark_contDiffOn := fun b hb W => (hmark b hb W).1.of_le hNc
      mark_iteratedFDeriv_le := fun b hb W i hi1 hi2 u hu =>
        ((hmark b (hnear hb) W).2 u hu i hi1 hi2).trans (le_max_right _ _)
      mark_eq_center := fun b hb hbn W u hu => by
        have hfix := (hball u hu).2.2.2 b hb hbn; unfold f at hfix
        obtain ⟨Ξ, g, hm, he⟩ := markAtField_eq_log R V c X b W
        have hzero : Ξ = 0 := by
          rcases hm with h | rfl
          · exact h
          exact Finset.sum_eq_zero fun l _ => if_neg fun e => (hoff b hb hbn).2 ⟨l, e⟩
        rw [he, hzero]; simp only [markAlongLog, _root_.zero_apply, hfix]
      one_le_rate := by linarith
      one_le_markBound := le_max_left _ _ }
  let d := ((near.card : ℝ) + 1) * (2 * (P + P) * max 1 (q (F₀ + 1) M))
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd (hk9 : k ≤ 9) : d ≤ D := by
    have hk9' : (k : ℝ) ≤ 9 := by exact_mod_cast hk9
    have hM : M = 9 := max_eq_right hk9'
    have hr : boxRadius R.coupling ≤ clusterRange R.coupling := Nat.div_le_self _ _
    have hcard := card_le_of_near_bonds R.params.side c near hx1 ((Nat.cast_le.mpr hr).trans
      (StateLaws.clusterRange_le_two_mul hx1)) hk9' fun hs _ hb => (Finset.mem_filter.mp hb).2 hs
    have hQ1 : (1 : ℝ) ≤ nearMarkBound Kf q := le_max_left _ _
    have he : P + P = 2 * Cp * (R.params.coupling * R.coupling) * ((k : ℝ) + 1) ^ 2 := by unfold P; ring
    unfold d F₀; rw [he, hM]
    exact rate_product_le hcard hx1 hk0 hk9' (by linarith : 1 ≤ 2 * Cp) ha1 hQ1 (by positivity)
  have hZ : ∀ u ∈ U, 0 < Z u := hfam.integral_pos A
  obtain ⟨hs, hj⟩ := bondWeightedIntegral_contDiffOn_and_iteratedFDeriv_le hfam hD A
    zero_le_one hfam.kernel_contDiffOn
    (fun W i hi u hu => by rw [one_mul]; exact hfam.kernel_iteratedFDeriv_le W i hi u hu)
    (fun u hu => (integrable_bondIntegrand hfam A hu).aestronglyMeasurable)
  have hZj (i) (hi : i ≤ 40) : ‖iteratedFDeriv ℝ i Z 0‖ ≤ d ^ i * Z 0 := by simpa only [one_mul] using! hj i hi
  have hNc' : (40 : WithTop ℕ∞) ≤ ((40 : ℕ) : WithTop ℕ∞) := by norm_num
  have hZs : ContDiffOn ℝ 40 Z U := hs.of_le hNc'
  constructor
  · refine ⟨(hZs.contDiffAt (hUo.mem_nhds h0U)).log (hZ 0 h0U).ne', fun hk9 j hj1 hj40 => ?_⟩
    exact (norm_iteratedFDeriv_log_le hj1 hj40 hUo h0U hs hZ hZj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 (hd hk9) j) logConstant_nonneg)
  intro g B hB hm hg f; let J := fun W u => g W u * K W u
  have hsJ (W) : ContDiff ℝ 40 (J W) := (hg W).1.mul (hker W).1
  have hjJ (W i) (hi : i ≤ 40) (u) (_ : u ∈ U) : ‖iteratedFDeriv ℝ i (J W) u‖ ≤ (P + P) ^ i * (B * K W u) := by
    refine FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add (hg W).1 (hker W).1 u (n := i)
      (by exact_mod_cast hi) (p := P) (q := P) (fun j hj => ?_)
      (fun j hj => (hker W).2.2.1 u j (hj.trans hi))
    exact ((hg W).2 u j (hj.trans hi)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkp j) hB)
  obtain ⟨hs', hj'⟩ := bondWeightedIntegral_contDiffOn_and_iteratedFDeriv_le hfam hD A hB
    (J := J) (fun W => ((hsJ W).of_le hNc).contDiffOn) hjJ (fun u hu => by
      refine ((hm u).aestronglyMeasurable.mul
        (integrable_bondIntegrand hfam A hu).aestronglyMeasurable).congr (ae_of_all _ fun W => ?_)
      simp only [J, Pi.mul_apply]
      ring)
  obtain ⟨hf, hfj⟩ := norm_iteratedFDeriv_div_le hUo h0U (hs'.of_le hNc') hZs hZ hj' hZj
  refine ⟨hf, fun hk9 j _ hj40 => (hfj j hj40).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hd0 (hd hk9) j) quotientConstant_nonneg) hB
theorem norm_iteratedFDeriv_comp_le_of_vanish {k k' : ℕ} (Lz : (Fin k' → ℝ) → ℝ) (Af : (Fin k → ℝ) → (Fin k' → ℝ))
    (τ : Fin k → ℝ) (hz1 : ContDiffAt ℝ 40 Lz 0) (hAc : ContDiffAt ℝ 40 Af τ) (hA0 : Af τ = 0) {CC Dd : ℝ}
    (hCC : 0 ≤ CC) (hDd : 1 ≤ Dd) (hLz : ∀ i, 1 ≤ i → i ≤ 40 → ‖iteratedFDeriv ℝ i Lz 0‖ ≤ CC)
    (hAf : ∀ i, 1 ≤ i → i ≤ 40 → ‖iteratedFDeriv ℝ i Af τ‖ ≤ Dd ^ i) :
    ‖iteratedFDeriv ℝ 40 (Lz ∘ Af) τ‖ ≤ (Nat.factorial 40 : ℝ) * CC * Dd ^ 40 := by
  rw [← iteratedFDeriv_sub_const_apply (f := Lz ∘ Af) (show 1 ≤ 40 by decide) (Lz 0)]
  refine norm_iteratedFDeriv_comp_at (g := fun w => Lz w - Lz 0) (f := Af) (x := τ) (N := 40)
    le_rfl (by rw [hA0]; exact hz1.sub contDiffAt_const) hAc hCC hDd ?_ hAf
  intro i hi; rw [hA0]
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rwa [norm_iteratedFDeriv_zero, sub_self, norm_zero]
  · rw [iteratedFDeriv_sub_const_apply hi1]; exact hLz i hi1 hi
theorem smooth_perturbation_of_at_zero {k : ℕ} (V : TorusField n) (c : Fin k → TorusBond n)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (f : TorusField n → ℝ) {ay : ℕ → ℝ}
    (hA : PerturbReparametrization ay V c X τ)
    {B Cs cB Dd x : ℝ} (hB : 0 ≤ B) (hCs : 0 ≤ Cs) (hcB : 1 ≤ cB) (hDd : 1 ≤ Dd)
    (hay : ∀ i, i ≤ 40 → ay i ≤ Dd) (hx : 1 ≤ x) (hc : (Nat.factorial 40 : ℝ) * (Cs * cB ^ 40) * Dd ^ 40 ≤ x)
    (hzero : ∀ (q : ℕ) (C : Fin q → TorusBond n) (Y : Fin q → imaginaryQuaternions), AreUnitVectors Y →
      let L := fun w => f (perturb C Y w (perturb c X τ V))
      ContDiffAt ℝ 40 L 0 ∧ (q ≤ 9 → ∀ j, 1 ≤ j → j ≤ 40 → ‖iteratedFDeriv ℝ j L 0‖ ≤ B * (Cs * (cB * x ^ 5) ^ j))) :
    ContDiffAt ℝ 40 (fun u => f (perturb c X u V)) τ ∧
      (k ≤ 3 → AreUnitVectors X → ‖iteratedFDeriv ℝ 40 (fun u => f (perturb c X u V)) τ‖ ≤ x ^ (201 : ℝ) * B) := by
  obtain ⟨q, C, Y, A, hq, hY, hAc, hA0, hAev, hAj⟩ := hA
  specialize hzero q C Y hY; let L := fun w => f (perturb C Y w (perturb c X τ V))
  have hev : (fun u => f (perturb c X u V)) =ᶠ[𝓝 τ] L ∘ A := hAev.mono fun u h => congrArg f h
  have hAt : ContDiffAt ℝ 40 L (A τ) := hA0.symm ▸ hzero.1
  refine ⟨(hAt.comp τ hAc).congr_of_eventuallyEq hev, fun hk hX => ?_⟩
  rw [(hev.iteratedFDeriv (𝕜 := ℝ) 40).eq_of_nhds]
  have hbase : 1 ≤ cB * x ^ 5 := one_le_mul_of_one_le_of_one_le hcB (one_le_pow₀ hx)
  have hL (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 40) : ‖iteratedFDeriv ℝ i L 0‖ ≤ B * (Cs * (cB * x ^ 5) ^ 40) :=
    (hzero.2 (by omega) i hi hi').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hi') hCs) hB)
  have hm := norm_iteratedFDeriv_comp_le_of_vanish L A τ hzero.1 hAc hA0 (by positivity) hDd hL
    (fun i hi hi' => (hAj hk hX i hi hi').trans ((hay i hi').trans (le_self_pow₀ hDd (by omega))))
  calc _ ≤ _ := hm
    _ = ((Nat.factorial 40 : ℝ) * (Cs * cB ^ 40) * Dd ^ 40) * x ^ 200 * B := by
      rw [mul_pow cB (x ^ 5), ← pow_mul]; ring
    _ ≤ x ^ (201 : ℝ) * B := by
      rw [show (201 : ℝ) = (201 : ℕ) by norm_num, Real.rpow_natCast,
        show x ^ (201 : ℕ) = x * x ^ 200 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hB

end ClusterExpansionOfAStep.LogMarkedIntegral
end YangMills.Construction
end
