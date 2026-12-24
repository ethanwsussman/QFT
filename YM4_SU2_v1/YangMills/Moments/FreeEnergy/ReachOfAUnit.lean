import YangMills.Moments.FreeEnergy.ResponseParameterFilter
import YangMills.Moments.FreeEnergy.IndependentNoiseRegions
open scoped Classical
namespace YangMills.Construction.ChainNoise
open MeasureTheory
def existsNoiseRuleStatement : Prop := ∀ (ℓ : TorusLumps.StepParameters), ℓ.Admissible →
    ∀ T : WeightedResponses.StageTower ℓ, ∃ rule : ChainNoise.NoiseRule ℓ, rule.IsAdmissible T

def translatedCopiesBoundStatement : Prop :=
  ∀ (ℓ : TorusLumps.StepParameters) (β : ℝ) (u n : ℕ) [NeZero n] (g : ChessboardGrids.MirrorGrid),
    0 < g.side → 2 * g.side ∣ n → ∀ (c₀ : Fin 4 → ℕ)
      (Φ : TorusFields.TorusField (WeightedResponses.fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ),
      ChainNoise.IsCellObservable ℓ g u n c₀ Φ →
      (g.atDepth ℓ.side u).chessboardNormAt β (WeightedResponses.fineSide ℓ.side u n) c₀
          (ChainNoise.noiseExpectation ℓ u n Φ) ^ ChessboardGrids.numCells n g.side ≤
        ChainNoise.pairExpectation ℓ β u n fun p => ∏ e ∈ g.evenTranslations n,
          Φ (ChainNoise.pairTranslate ℓ u n (fun i => 2 * (g.side : ℤ) * (e i : ℤ)) p) ^ 16

open TorusLumps TorusFields WeightedResponses
def ruleDrawsChainStatement : Prop := ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (T : StageTower ℓ) (rule : NoiseRule ℓ)
    (β : ℝ), ColdStepAtMirrorFrames.IsCutoff (ℓ.threshold / 64) T.base.barrierFn → T.MarksMeasurable →
    rule.IsAdmissible T → ∀ (s n : ℕ) [NeZero n], ℓ.side ∣ n → 64 ≤ n → Measurable (fun p : TorusField
    (fineSide ℓ.side s n) × ChainNoise ℓ s n => rule.chain T s n p.1 p.2) ∧ ((wilsonLaw β (fineSide ℓ.side s n)).prod
    (chainNoiseLaw ℓ s n)).map (fun p => rule.chain T s n p.1 p.2) = markedSampleLaw T β s n

open Filter
def noiseRepresentationStatement : Prop := HullTrees.EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (Tb.stepParameters y)), HullTrees.HullChain Tb y g β K m T →
    (∃ rule : ChainNoise.NoiseRule (Tb.stepParameters y), rule.IsAdmissible T) ∧
    ∀ rule : ChainNoise.NoiseRule (Tb.stepParameters y), rule.IsAdmissible T →
      ∀ (u n : ℕ) [NeZero n], HullTrees.HullChainAtLevel Tb y g β K m T u n →
      Measurable (fun p : TorusFields.TorusField (WeightedResponses.fineSide (Tb.stepParameters y).side u n) ×
          ChainNoise.ChainNoise (Tb.stepParameters y) u n => rule.chain T u n p.1 p.2) ∧
      ((WeightedResponses.wilsonLaw β (WeightedResponses.fineSide (Tb.stepParameters y).side u n)).prod
          (ChainNoise.chainNoiseLaw (Tb.stepParameters y) u n)).map
          (fun p => rule.chain T u n p.1 p.2) = WeightedResponses.markedSampleLaw T β u n
end YangMills.Construction.ChainNoise

open MeasureTheory
namespace YangMills.Construction.HullTrees
open TorusFields RenormalizationStepParameters WeightedResponses ChainNoise ChessboardGrids
def localHullMomentBound : Prop := ∃ CE : ParameterAssignment → ℝ, EventuallyInParameters fun Tb Kr y =>
    ∀ (g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullChainAtLevel Tb y g β K m T u n → ∀ (z : TorusSite n) (D : ℝ), 0 < D →
    ∫ w, Real.exp (localWeight T Kr.s₁ u n z D w / 16) ∂(markedSampleLaw T β u n) ≤ Real.exp (CE Tb *
    Real.log (stageCoupling T u) * (((Tb.stepParameters y).side : ℝ) * (16 * D + 40 * (stageRange T u : ℝ))) ^ 4)

def unitIndicatorLocal : Prop :=
  EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullChainAtLevel Tb y g β K m T u n → ∀ rule : NoiseRule (Tb.stepParameters y), rule.IsAdmissible T →
      Measurable (fun p : TorusField (fineSide (Tb.stepParameters y).side u n) ×
        ChainNoise.ChainNoise (Tb.stepParameters y) u n => rule.chain T u n p.1 p.2) →
      ∀ z : TorusSite n, MeasurableSet {w | IsUnit T u n w z} ∧
      ∀ (G : MirrorGrid) (c : Fin 4 → ℕ), box z (7 * stageRange T u) ⊆ G.cellSites n c →
        IsCellObservable (Tb.stepParameters y) G u n c (unitIndicator rule T u n z)
end YangMills.Construction.HullTrees

namespace YangMills.Construction.HullsInEveryVolume
open TorusFields WeightedResponses RenormalizationStepParameters TorusLumps HullTrees ChainNoise
def localHullLocalityStatement : Prop :=
  EventuallyInParameters fun Tb Kr y => ∀ (g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullChainAtLevel Tb y g β K m T u n →
    ∀ rule : NoiseRule (Tb.stepParameters y), rule.IsAdmissible T → ∀ (z : TorusSite n) (D : ℝ), 0 < D →
      DependsAbove (Tb.stepParameters y) u n (HullTrees.box z (⌊2 * D⌋₊ + 6 * stageRange T u))
        (localScore rule T Kr.s₁ u n z D) ∧
      ∀ (h : Fin 4 → ℤ) (p : TorusField (fineSide (Tb.stepParameters y).side u n) × ChainNoise.ChainNoise (Tb.stepParameters y) u n),
        localScore rule T Kr.s₁ u n z D
            (pairTranslate (Tb.stepParameters y) u n (fun i => ((Tb.stepParameters y).side : ℤ) * h i) p) =
          localScore rule T Kr.s₁ u n (z + siteOfInt fun i => ((Tb.stepParameters y).side : ℤ) * h i) D p

def unitTranslationStatement : Prop :=
  EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullChainAtLevel Tb y g β K m T u n →
    ∀ rule : NoiseRule (Tb.stepParameters y), rule.IsAdmissible T → ∀ (z : TorusSite n) (w : Fin 4 → ℤ)
      (p : TorusField (fineSide (Tb.stepParameters y).side u n) × ChainNoise.ChainNoise (Tb.stepParameters y) u n),
      unitIndicator rule T u n z
          (pairTranslate (Tb.stepParameters y) u n (fun i => ((Tb.stepParameters y).side : ℤ) * w i) p) =
        unitIndicator rule T u n (z + siteOfInt fun i => ((Tb.stepParameters y).side : ℤ) * w i) p

open Filter in
theorem exists_threshold_affine_log_range_le (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → 2 + D * Real.log x * (TorusLumps.clusterRange x : ℝ) ^ 4 ≤ c * x / 2 := by
  have ev : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x ∧ 2 + D * Real.log x * (TorusLumps.clusterRange x : ℝ) ^ 4 ≤ c * x / 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), Filter.eventually_ge_atTop (8 / c),
      StepFloors.eventually_clusterRange_pow_mul_log_le (D + 1) (by positivity) 4 (1 / 2) (by norm_num),
      StepFloors.eventually_rpow_le_mul (1 / 2) (c / 4) (by norm_num) (by positivity)] with x hx hc' hlog hpow
    rw [div_le_iff₀ hc] at hc'
    have h0 := mul_nonneg (Real.log_nonneg hx) (pow_nonneg (Nat.cast_nonneg (clusterRange x) : (0 : ℝ) ≤ _) 4)
    exact ⟨hx, by linarith only [hlog, hpow, hc', h0]⟩
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev; exact ⟨x₀, (hx₀ x₀ le_rfl).1, fun x hx => (hx₀ x hx).2⟩
namespace UnitNormBound
variable {ℓ : StepParameters}
noncomputable def eventIndicator (rule : ChainNoise.NoiseRule ℓ) (T : WeightedResponses.StageTower ℓ)
    (u n : ℕ) [NeZero n] (E : WeightedResponses.MarkedSample ℓ u n → TorusFields.TorusSite n → Prop)
    (z : TorusFields.TorusSite n)
    (p : TorusFields.TorusField (WeightedResponses.fineSide ℓ.side u n) × ChainNoise.ChainNoise ℓ u n) : ℝ :=
  if E (rule.chain T u n p.1 p.2) z then 1 else 0
lemma measureReal_events_eq_integral (T : StageTower ℓ) (β : ℝ) (u n : ℕ) [NeZero n] (rule : NoiseRule ℓ)
    [IsProbabilityMeasure (wilsonLaw β (fineSide ℓ.side u n))]
    (hchain : Measurable (fun p : TorusField (fineSide ℓ.side u n) × ChainNoise.ChainNoise ℓ u n =>
      rule.chain T u n p.1 p.2))
    (hlaw : ((wilsonLaw β (fineSide ℓ.side u n)).prod (chainNoiseLaw ℓ u n)).map
      (fun p => rule.chain T u n p.1 p.2) = markedSampleLaw T β u n)
    (E : MarkedSample ℓ u n → TorusSite n → Prop) (I : Finset (TorusSite n))
    (hA : ∀ z, MeasurableSet {w | E w z}) : (markedSampleLaw T β u n).real {w | ∀ z ∈ I, E w z} =
      ∫ W, ∫ U, ∏ z ∈ I, eventIndicator rule T u n E z (W, U) ∂(chainNoiseLaw ℓ u n)
        ∂(wilsonLaw β (fineSide ℓ.side u n)) := by
  have hS : MeasurableSet {w | ∀ z ∈ I, E w z} := by
    rw [show {w | ∀ z ∈ I, E w z} = ⋂ z ∈ I, {w | E w z} by ext; simp]
    exact Finset.measurableSet_biInter _ fun z _ => hA z
  have hpre := hchain hS
  have := ChainNoise.chainNoiseLaw_isProbability ℓ u n
  rw [← hlaw, measureReal_def, Measure.map_apply hchain hS, ← measureReal_def, ← integral_indicator_one hpre]
  refine (integral_prod _ ((integrable_const (1 : ℝ)).indicator hpre)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun W => integral_congr_ae (ae_of_all _ fun U => ?_))
  by_cases h : ∀ z ∈ I, E (rule.chain T u n W U) z <;>
    simp [eventIndicator, Finset.prod_boole, Set.indicator, h]
/-- Both the translated grid and a single small torus obey the same volume
per marked site bound. Absorb the entire volume penalty at once. -/
theorem unitCostBound (c x Lg CEv L r n : ℝ) (a : ℕ) (ha : 1 ≤ a) (hLg : 0 ≤ Lg)
    (hn : n ^ 4 ≤ a * (80 * L * r) ^ 4) (hfl : 2 + |CEv| * (80 * L) ^ 4 * Lg * r ^ 4 ≤ c * x / 2) :
    (2 : ℝ) ^ (1 + a) * Real.exp (CEv * Lg * n ^ 4 - c * x * a) ≤ Real.exp (-(c * x * a / 2)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (2 : ℝ) ^ (1 + a) ≤ Real.exp ((1 + a : ℕ) : ℝ) := by
    have e : Real.exp ((1 + a : ℕ) : ℝ) = Real.exp 1 ^ (1 + a) := by rw [← Real.exp_natCast_mul, mul_one]
    exact e.symm ▸ pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hce : CEv * Lg * n ^ 4 ≤ a * (|CEv| * (80 * L) ^ 4 * Lg * r ^ 4) := by
    calc CEv * Lg * n ^ 4 ≤ |CEv| * Lg * n ^ 4 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLg) (by positivity)
      _ ≤ |CEv| * Lg * (a * (80 * L * r) ^ 4) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  have hsum : ((1 + a : ℕ) : ℝ) + (CEv * Lg * n ^ 4 - c * x * a) ≤ -(c * x * a / 2) := by
    push_cast
    suffices h4 : (a : ℝ) * (2 + |CEv| * (80 * L) ^ 4 * Lg * r ^ 4) ≤ a * (c * x / 2) by nlinarith
    · exact mul_le_mul_of_nonneg_left hfl (by linarith)
  calc (2 : ℝ) ^ (1 + a) * Real.exp (CEv * Lg * n ^ 4 - c * x * a)
      ≤ Real.exp ((1 + a : ℕ) : ℝ) * Real.exp (CEv * Lg * n ^ 4 - c * x * a) := by gcongr
    _ = Real.exp (((1 + a : ℕ) : ℝ) + (CEv * Lg * n ^ 4 - c * x * a)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(c * x * a / 2)) := Real.exp_le_exp.mpr hsum
end UnitNormBound
end YangMills.Construction.HullsInEveryVolume

namespace YangMills.Construction.ChainNoise
open TorusFields TorusLumps ChessboardGrids WeightedResponses
private theorem zmod_val_intCast_toNat (m : ℕ) [NeZero m] (a : ℤ) : ((a : ZMod m)).val = (a % (m : ℤ)).toNat := by
  exact (ZMod.val_intCast (n := m) a) ▸ (Int.toNat_natCast _).symm
private theorem cellIndex_below {L n : ℕ} (l : ℕ) (hL : Odd L) (hn : 0 < n) (X o : ℤ) :
    ((X - ((L : ℤ) * o + ((L : ℤ) - 1) / 2 + 1)) % ((n * L : ℕ) : ℤ)).toNat / (l * L) =
      ((((X + ((L : ℤ) - 1) / 2) / (L : ℤ)) - (o + 1)) % (n : ℤ)).toNat / l := by
  have hLz : 0 < (L : ℤ) := by exact_mod_cast hL.pos
  have shift : X - ((L : ℤ) * o + ((L : ℤ) - 1) / 2 + 1) = X + ((L : ℤ) - 1) / 2 - (L : ℤ) * (o + 1) := by
    rw [mul_add, mul_one]
    obtain ⟨t, ht⟩ := hL; omega
  have reduce (a : ℤ) : a % ((L : ℤ) * n) / L = a / L % n := by
    rw [Int.emod_def, mul_assoc, Int.sub_mul_ediv_left _ _ hLz.ne', ← Int.ediv_ediv_of_nonneg hLz.le, ← Int.emod_def]
  rw [shift, Nat.cast_mul, mul_comm (n : ℤ), mul_comm l L, ← Nat.div_div_eq_div_mul]
  apply congrArg (fun d : ℕ => d / l); apply Int.natCast_inj.mp
  rw [Int.natCast_ediv, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (L : ℤ) * n ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (n : ℤ) ≠ 0)), reduce, Int.sub_mul_ediv_left _ _ hLz.ne']
private theorem atDepth_one_atDepth {L : ℕ} (hL : Odd L) (gr : MirrorGrid) (u : ℕ) :
    (gr.atDepth L 1).atDepth L u = gr.atDepth L (u + 1) := by
  -- For odd sides there is no rounding error in a half-width.
  have half (k : ℕ) : 2 * (((L : ℤ) ^ k - 1) / 2) = (L : ℤ) ^ k - 1 := by
    obtain ⟨t, ht⟩ := hL
    obtain ⟨s, hs⟩ : Odd ((L : ℤ) ^ k) := Odd.pow (by rw [ht]; exact ⟨t, by push_cast; ring⟩)
    omega
  simp only [MirrorGrid.atDepth, pow_one]; congr 1
  · ring
  · funext i; have h := half 1; have h' := half (u + 1)
    rw [pow_one] at h
    rw [pow_succ] at h' ⊢; linarith only [h', half u, congrArg (fun a => (L : ℤ) ^ u * a) h]
private theorem sitesInBlocks_cellSites {L n : ℕ} [NeZero L] [NeZero n] (hL : Odd L) (gr : MirrorGrid) (c : Fin 4 → ℕ) :
    sitesInBlocks L (gr.cellSites n c) ⊆ (gr.atDepth L 1).cellSites (n * L) c := fun {x} hx => by
  have hx1 : parentBlock L x ∈ gr.cellSites n c := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Eq.trans ?_ ((Finset.mem_filter.mp hx1).2)⟩
  funext i; have hi := cellIndex_below gr.side hL (NeZero.pos n) ((x i).cast : ℤ) (gr.offset i)
  rw [← zmod_val_intCast_toNat, ← zmod_val_intCast_toNat] at hi
  simpa only [MirrorGrid.cellIndex, MirrorGrid.atDepth, pow_one, parentBlock,
    Int.cast_sub, ZMod.intCast_zmod_cast] using hi
theorem sitesUnder_mono {L : ℕ} [NeZero L] (u : ℕ) : ∀ (n : ℕ) [NeZero n] {Q Q' : Finset (TorusSite n)}, Q ⊆ Q' →
    sitesUnder L u n Q ⊆ sitesUnder L u n Q' := by
  induction u with
  | zero => intro n _ Q Q' h; exact h
  | succ u ih => exact @fun n _ Q Q' h => ih (n * L) (sitesInBlocks_mono h)
theorem DependsAbove.mono {ℓ : StepParameters} {u n : ℕ} [NeZero n] {Q Q' : Finset (TorusSite n)}
    {Φ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ} (hΦ : DependsAbove ℓ u n Q Φ)
    (h : Q ⊆ Q') : DependsAbove ℓ u n Q' Φ := fun W W' U U' hW hU => hΦ W W' U U'
    (fun b h1 h2 => hW b (sitesUnder_mono u n h h1) (sitesUnder_mono u n h h2)) (noiseAgreeAbove_anti ℓ u n h _ _ hU)
private theorem sitesUnder_cellSites {L : ℕ} [NeZero L] (hL : Odd L) (u : ℕ) : ∀ (n : ℕ) [NeZero n] (gr : MirrorGrid)
    (c : Fin 4 → ℕ), sitesUnder L u n (gr.cellSites n c) ⊆ (gr.atDepth L u).cellSites (fineSide L u n) c := by
  induction u with
  | zero =>
    intro n _ gr c
    have h : gr.atDepth L 0 = gr := by cases gr; simp [MirrorGrid.atDepth]
    exact h.symm ▸ Finset.Subset.refl _
  | succ u ih =>
    intro n _ gr c; have h := ih (n * L) (gr.atDepth L 1) c; rw [atDepth_one_atDepth hL] at h
    exact (sitesUnder_mono u (n * L) (sitesInBlocks_cellSites hL gr c)).trans h

section NoiseExpectation
attribute [local instance] chainNoiseLaw_isProbability
variable (ℓ : StepParameters)
theorem measurable_noiseExpectation {u n : ℕ} [NeZero n] {Φ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ}
    (hΦ : Measurable Φ) : Measurable (noiseExpectation ℓ u n Φ) :=
  (hΦ.stronglyMeasurable.integral_prod_right' (ν := chainNoiseLaw ℓ u n)).measurable
theorem abs_noiseExpectation_le {u n : ℕ} [NeZero n]
    {Φ : TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ} {C : ℝ}
    (hC : ∀ p, |Φ p| ≤ C) (W : TorusField (fineSide ℓ.side u n)) : |noiseExpectation ℓ u n Φ W| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := chainNoiseLaw ℓ u n) (f := fun U => Φ (W, U)) (C := C)
    (Filter.Eventually.of_forall fun U => hC (W, U))
  simpa [noiseExpectation] using this
end NoiseExpectation

private theorem cellIndices_atDepth_fineSide {L v n : ℕ} (hL : 0 < L) (gr : MirrorGrid) :
    (gr.atDepth L v).cellIndices (fineSide L v n) = gr.cellIndices n := by
  simp only [MirrorGrid.cellIndices, MirrorGrid.atDepth, fineSide_eq]
  rw [Nat.mul_div_mul_right _ _ (pow_pos hL v)]

theorem separateCellsExpectation_atGrid
    (ℓ : StepParameters) (β : ℝ) (u n : ℕ) [NeZero n] (g : MirrorGrid) (hodd : Odd ℓ.side)
    (hCh : chessboardEstimateStatement) (h16 : 2 ^ 16 ≤ ℓ.side) (hb : 0 < β) {M : ℕ}
    (hM : 2 ≤ M + u) (hn : n = 2 * ℓ.side ^ M) (hg : IsGridOfTorus g ℓ.side M)
    {ι : Type} (I : Finset ι) (c : ι → Fin 4 → ℕ) (Φ : ι → TorusField (fineSide ℓ.side u n) × ChainNoise ℓ u n → ℝ)
    (hc : ∀ i ∈ I, c i ∈ g.cellIndices n) (hinj : Set.InjOn c I) (hin : ∀ i ∈ I, IsCellObservable ℓ g u n (c i) (Φ i)) :
    ∫ W, noiseExpectation ℓ u n (fun p => ∏ i ∈ I, Φ i p) W ∂(wilsonLaw β (fineSide ℓ.side u n)) ≤
      ∏ i ∈ I, (g.atDepth ℓ.side u).chessboardNormAt β (fineSide ℓ.side u n) (c i) (noiseExpectation ℓ u n (Φ i)) := by
  have hN : fineSide ℓ.side u n = 2 * ℓ.side ^ (M + u) := by rw [fineSide_eq, hn, pow_add, mul_assoc]
  have hgrid : IsGridOfTorus (g.atDepth ℓ.side u) ℓ.side (M + u) := by
    obtain ⟨p, hp, hpM, hs⟩ := hg; exact ⟨p + u, by omega, by omega, by simp [MirrorGrid.atDepth, hs, pow_add]⟩
  have chess := hCh _ _ _ _ _ hodd h16 hM hb hN hgrid
  have hind := cellIndices_atDepth_fineSide (v := u) (n := n) hodd.pos g
  set F : ι → TorusField (fineSide ℓ.side u n) → ℝ := fun i => noiseExpectation ℓ u n (Φ i) with hF
  have hsplit (W) : noiseExpectation ℓ u n (fun p => ∏ i ∈ I, Φ i p) W = ∏ i ∈ I, F i W := by
    refine integral_prod_of_disjoint_noise_regions ℓ I (fun i => g.cellSites n (c i)) ?_
      (fun i U => Φ i (W, U)) (fun i hi => (hin i hi).measurable.comp measurable_prodMk_left) ?_
    · refine @fun i hi i' hi' hii => Finset.disjoint_left.2 fun x hx hx' => hii (hinj hi hi' ?_)
      exact ((Finset.mem_filter.1 hx).2).symm.trans ((Finset.mem_filter.1 hx').2)
    · exact fun i hi U U' h => (hin i hi).depends W W U U' (fun _ _ _ => rfl) h
  let G : (Fin 4 → ℕ) → TorusField (fineSide ℓ.side u n) → ℝ := fun c' =>
    if h : ∃ i ∈ I, c i = c' then F h.choose else fun _ => 1
  have hG (i) (hi : i ∈ I) : G (c i) = F i := by
    have h : ∃ i' ∈ I, c i' = c i := ⟨i, hi, rfl⟩
    simp only [G, dite_eq_left h]; rw [hinj h.choose_spec.1 hi h.choose_spec.2]
  have hall : ∀ c' ∈ I.image c, IsCellFunction (g.atDepth ℓ.side u) (fineSide ℓ.side u n) c' (G c') := by
    intro c' hc'; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc'; rw [hG i hi]
    have hiΦ := hin i hi; obtain ⟨C, hC⟩ := hiΦ.bounded
    refine ⟨measurable_noiseExpectation ℓ hiΦ.measurable, ⟨C, abs_noiseExpectation_le ℓ hC⟩,
      fun W => integral_nonneg fun U => hiΦ.nonneg _, fun W W' h => ?_⟩
    have hs := sitesUnder_cellSites hodd u n g (c i)
    exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
      hiΦ.depends W W' U U (fun b h1 h2 => h b (hs h1) (hs h2)) (noiseAgreeAbove_refl ℓ u n _ U))
  have hsub : I.image c ⊆ (g.atDepth ℓ.side u).cellIndices (fineSide ℓ.side u n) := by
    rw [hind]
    intro c' h; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h; exact hc i hi
  have move (L : (Fin 4 → ℕ) → (TorusField (fineSide ℓ.side u n) → ℝ) → ℝ) :
      ∏ i ∈ I, L (c i) (F i) = ∏ c' ∈ I.image c, L c' (G c') := by
    rw [Finset.prod_image hinj]; exact Finset.prod_congr rfl fun i hi => by rw [hG i hi]
  refine le_trans (le_of_eq ?_) ((chess (I.image c) G hsub hall).trans_eq
    (move ((g.atDepth ℓ.side u).chessboardNormAt β (fineSide ℓ.side u n))).symm)
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    (hsplit W).trans (move fun _ f => f W))

open RenormalizationStepParameters HullTrees
theorem noiseRepresentation (hR : existsNoiseRuleStatement) (hD : ruleDrawsChainStatement) :
    noiseRepresentationStatement := by
  refine HullTrees.EventuallyInParameters.of_floor fun Tb hdrawn => ⟨0, fun y _ Kr hfit _ g β K m T hrun => ?_⟩
  refine ⟨hR _ hfit T, @fun rule hr u n _ hat => ?_⟩
  obtain ⟨-, -, -, hblock, h64⟩ := hat.dimensions hdrawn
  exact hD _ hfit T rule β hrun.cutoff_bottom hrun.marks hr u n hblock.1 h64
end YangMills.Construction.ChainNoise
