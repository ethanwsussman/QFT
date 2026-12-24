import YangMills.Expansion.Observables.CalculusOfTheSmoothMoves
import YangMills.Expansion.Bounds.BlockExpansionHasTheConditionsOfThirdOrderProof
import YangMills.Expansion.Observables.MeanOfASlotOfOrderTwoProof
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames
open MeasureTheory Interpolation TorusComparison ConvexObservables FamilyNorms GradientMoves in
theorem comparisonFromGradientBounds_holds (hFr : interpolatedFramesStatement)
    (hLaw : normalizedBallLawIsProbabilityStatement) (hOff : Estimates.cellOffsetStatement)
    (hSum : CellCounting.ExpDecaySumBounded) (hFew : Estimates.cellBondsCardStatement)
    (hOne : SummableBounds.couplingAtLeastOneStatement)
    (hLet : transportConditionsEventually) : comparisonFromGradientBoundsStatement := by
  classical
  obtain ⟨Cq, Cz, Cr, hF⟩ := hFr
  choose! Wf hW0 hW using frameDecaySums hSum hFew
  refine ⟨fun T => amplitudeConstant (Wf T.L T.κ) |Cq (momentParameters T) 1|, fun T => ?_, ?_⟩
  · unfold amplitudeConstant; positivity [hW0 T.L T.κ]
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and (hOne _ hF) (hLet (fun _ => 0))) (fun T hdr h => ?_)
  obtain ⟨⟨hFB, hy⟩, hl⟩ := h
  have hn : 2 ≤ T.n₀ := by
    have := hl.2.2.1; omega
  intro t x f F F' V V' Y Y' q ι _ _ j j' g₀ g₁ α A A' hst hst' hag hnp hg₀ hg₁ hαge hbase hA hA' hsh
  refine GradientMoves.compare (V := V) (V' := V') hLaw hOff
    (ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of hdr.σ_pos) hdr.κ_pos hdr.cutoff
    hdr.odd_L (by omega) (hy.trans hst.coupling_le) (hFB t x hst.coupling_le) (hW0 _ _)
    (hW T.L T.κ hdr.κ_pos hdr.odd_L T.κ le_rfl).1
    ⟨hst.torus, hst.small_curvature, .ofFamily 1 f zero_le_one le_rfl hst.family_bounded⟩
    ⟨hst'.torus, hst'.small_curvature, .ofFamily 1 f zero_le_one le_rfl hst'.family_bounded⟩
    hag hnp hg₀ hg₁ hαge hbase hA hA' hsh
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison WeightedResponses
open MeasureTheory Estimates ConvexObservables LinearResponse CellCounting FamilyNorms
namespace RemainderCalculus
variable {F : BlockFrame}
structure CorrectionBounds (T : StepParameters) (A : ℝ) (Y : F.Cell)
    (G : AboveFrames F) (V : F.GaugeField F.top) : Prop where
  smooth : JointlyContDiffOnBalls T.ballRadius V G
  mixed : ∀ (l k : ℕ) (b : Fin l → FrameChordBond F) (u : Fin l → BondVector)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)), 1 ≤ l → l + k ≤ 3 →
    (∀ b, ‖η b‖ ≤ T.ballRadius) → (∀ i, ‖u i‖ = 1) → AreUnitVectors X → |jointMixedDeriv G η V b u c X| ≤
      A * Real.exp (-(2 ^ 7 * T.κ * cellSetDiameter ({Y} ∪ chordBondCells b ∪ topBondCells c)))

theorem CorrectionBounds.kernel {T : StepParameters} {A : ℝ} {Y : F.Cell} {G : AboveFrames F} {V : F.GaugeField F.top}
    (h : CorrectionBounds T A Y G V) : KernelBoundsThrough 2 T.ballRadius A (2 ^ 7 * T.κ) Y G V := by
  refine ⟨h.smooth, fun k c X η b u hk hη hu hX => h.mixed 1 k ![b] ![u] c X η le_rfl (by omega) hη ?_ hX⟩
  exact fun i => by rw [Subsingleton.elim i 0]; exact hu
end RemainderCalculus

namespace SlotLemmas
open scoped Classical
-- Block
variable {F : BlockFrame}
noncomputable def sitesOfBlock (Y : F.Cell) : Finset (F.Site F.depth) :=
  (sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y
theorem sites_and_period {L t n : ℕ} (hFew : SitesPerCellLePow) (ho : Odd L) (hF : IsCubicTopTorus L t n F) (hs : ∀ i,
    2 < F.extent i) : (∀ Y : F.Cell, ((sitesOfBlock Y).card : ℝ) ≤ (L : ℝ) ^ 4) ∧ ∀ i, 2 < F.period F.depth i := by
  refine ⟨fun Y => ?_, fun i => ?_⟩
  · simpa only [hF.1] using! card_sites_filter_le hFew (hF.1 ▸ ho) (fun i => (hs i).le) Y
  · rw [F.depth_period_eq_extent_mul_side, hF.1]; exact (hs i).trans_le (Nat.le_mul_of_pos_right _ ho.pos)
noncomputable abbrev BlockSumDerivBounds (ρ κ B : ℝ) := KernelBoundsThrough (F := F) 2 ρ B (2 ^ 7 * κ)
theorem blockSumDerivBounds_of_expansion {T : StepParameters} {Cb e e₃ N : ℝ} {G : F.Site F.depth → AboveFrames F}
    {Y : F.Cell} {V : F.GaugeField F.top} (hCb : 0 ≤ Cb) (he : 0 ≤ e) (hee : e ≤ e₃)
    (hN : ((sitesOfBlock Y).card : ℝ) ≤ N) (hs : HasMixedDerivBounds T.ballRadius T.κ Cb e e₃ G V) :
    RemainderCalculus.CorrectionBounds T (N * (Cb * e₃)) Y (fun η W => ∑ y ∈ sitesOfBlock Y, G y η W) V := by
  have he₃ : 0 ≤ e₃ := he.trans hee
  refine ⟨fun k c X η hη => ContDiffAt.sum fun y _ => hs.smooth y k c X η hη, ?_⟩
  intro l k b u c X ξ hl hk hξ hu hX
  rw [ChartDisplacement.jointMixedDeriv_sum (sitesOfBlock Y) G b u c X
    (fun y _ => (hs.smooth y k c X ξ hξ).of_le (by exact_mod_cast hk))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (mul_nonneg hCb he₃)) (Real.exp_pos _).le))
  rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => (hs.mixed y ξ l k b u c X hξ hu hl hk hX).trans ?_
  rw [(Finset.mem_filter.1 hy).2]; simp only [Finset.singleton_union, Finset.insert_union]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by split <;> first | exact hee | exact le_rfl) hCb)
    (Real.exp_pos _).le
theorem abs_remainder_sub_le {L : ℕ} {σ δ e e₃ : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e e₃ r)
    (hper : ∀ i, 2 < F.period F.depth i) (y : F.Site F.depth) {W W' : F.GaugeField F.depth}
    (hW : IsSmallCurvature σ W) (hW' : IsSmallCurvature σ W') : |r y W - r y W'| ≤ e := by
  have hag : AgreeOnBox W W' y y 0 := by
    refine ⟨fun i => by simpa using hper i, fun i => by simpa using hper i, fun b hb => ?_⟩; exfalso
    have h1 := hb.1 b.2; have h4 : b.1 b.2 = 0 := abs_nonpos_iff.1 (show |b.1 b.2| ≤ 0 from by simpa using h1)
    have h5 : |b.1 b.2 + 1| ≤ 0 := by simpa using (hb.2 b.2)
    simp [h4] at h5
  have h := hr.agreement y W W' 0 0 Fin.elim0 Fin.elim0 hW hW' hag (Nat.zero_le _) (fun l => l.elim0) (fun l => l.elim0)
  rw [SharedProofs.bondDeriv_fin_zero, SharedProofs.bondDeriv_fin_zero] at h
  simpa [remainderHat, sub_sub_sub_cancel_right, torusDecayFactor] using h
end SlotLemmas
open SlotLemmas WeightedResponses.KernelSlots in
theorem remaindersAreSlots (hRow : remainderExpansionAboveFramesStatement) (hAt : InterpolatedExpansionsCompare)
    (hFB : interpolatedFramesStatement) (hCmp : comparisonFromGradientBoundsStatement)
    (hLaw : normalizedBallLawIsProbabilityStatement) (hFew : SitesPerCellLePow) (hG : CubicTorusCellGeometry) :
    remaindersAreSlotsStatement := by
  classical
  obtain ⟨Cr, hCr, hExpansionT⟩ := hRow; obtain ⟨Cq₀, Cz, Crm, hP⟩ := id hFB
  obtain ⟨Cg, hCg, hCgT⟩ := hCmp; obtain ⟨Cq, hCq, hL⟩ := growthLaws hFB hLaw hG
  let C (U : ColdStepAtMirrorFrames.StepParameters) : ℝ := 1 + |(U.L : ℝ) ^ 4 * Cr U| +
      |Cg U * ((U.L : ℝ) ^ 4 * Cr U + max U.Ct ((U.L : ℝ) ^ 4))|
  refine ⟨Cq, C, hCq, fun U => by unfold C; positivity, ?_⟩
  have hBounds : EventuallyInParameters fun T => 3 ≤ T.n₀ ∧ 1 ≤ T.coupling := .size_and_coupling 3 1
  refine EventuallyInParameters.mono_ordered (hP.and (hExpansionT.and (EventuallyInParameters.and hAt
    (hCgT.and (hL.and hBounds))))) ?_
  rintro T hDr ⟨hPT, hRT, hAT, hCG, hLT, hB⟩
  set Cb := Cr (parametersBeforeSide T) with hCb
  set Cg' := Cg (parametersBeforeSide T) with hCg'
  set Cc := C (parametersBeforeSide T) with hCc
  set N : ℝ := (T.L : ℝ) ^ 4 with hN; let G₀ := max T.Ct N
  have hκ := hDr.κ_pos; have hη₃ := hDr.η₃_pos
  have hσ := hDr.σ_pos
  have scale {e : ℝ} (he : 0 < e) : e ≤ e / T.η₃ := (le_div_iff₀ hη₃).mpr (by nlinarith [hDr.η₃_le_one])
  have hρ := StepParameters.ballRadius_pos_of hDr.σ_pos; have hCb0 : 0 < Cb := hCr _
  have hc1 : N * Cb ≤ Cc :=
    (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hcG : Cg' * (N * Cb + G₀) ≤ Cc :=
    (le_abs_self _).trans (le_add_of_nonneg_left (add_nonneg zero_le_one (abs_nonneg _)))
  have geo (t : ℕ) (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) :=
    sites_and_period hFew hDr.odd_L hF (hF.extent_ge hB.1)
  have hsl (t : ℕ) (x e : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
      (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (Y : F.Cell) (hst : IsAdmissibleAt T t x f F V) (he : 0 < e)
      (hr : IsDecayingSiteFamily T.L T.σ T.decayRate e (e / T.η₃) r) :
      BlockSumDerivBounds T.ballRadius T.κ (N * (Cb * (e / T.η₃))) Y ((coldHalfLawAt T x f).blockSum r Y) V := by
    obtain ⟨hNy, -⟩ := geo t F hst.torus
    have hs := hRT t x e f F V r hst.coupling_le hst.torus hst.small_curvature he hr
    exact (blockSumDerivBounds_of_expansion hCb0.le he.le (scale he) (hNy Y) hs).kernel
  refine ⟨?_, fun t x e f F V V' r Y q ι _ _ j j' hst hst' hrow he hr hag hpair => ?_⟩
  · intro t x e f F V r Y hst hrow he hr; have hx1 : 1 ≤ x := hB.2.trans hst.coupling_le
    have hbs := hsl t x e f F V r Y hst he hr.decaying
    let Q := coldHalfLawAt T x f; have h := hLT t x f F V Y hst
    have hG1 : N * (Cb * (e / T.η₃)) ≤ Cc * (e / T.η₃) := by
      rw [← mul_assoc N]; exact mul_le_mul_of_nonneg_right hc1 (by positivity)
    have hx := zero_lt_one.trans_le hx1; have hb : 0 ≤ N * (Cb * (e / T.η₃)) := by positivity
    obtain ⟨hslot, hm⟩ := h.slopeSlot (K := Q.blockSum r Y) (n := 2) le_rfl (by decide)
      (show 0 ≤ Cc * (e / T.η₃) * x ^ (-(1 / 2) : ℝ) by positivity) hbs.smooth
      fun k c X hk hX η hη b u hu =>
        (kernelSlope (Q := Q) hκ hb hbs c X hk hX η hη b u hu).trans
          (scaledKernelSlope hx hb hG1 (Real.exp_pos _).le (Real.exp_pos _).le (one_le_weightedBallGrowth _ _ _ _))
    refine ⟨hslot, fun k c X hk hX => (hm k c X hk hX).trans_eq ?_⟩
    simp only [spanWeight, coldHalfLawAt]; ring
  · obtain ⟨hNy, hper⟩ := geo t F hst.torus
    have hx1 : 1 ≤ x := hB.2.trans hst.coupling_le; have hx0 : 0 ≤ x := (zero_le_one : (0 : ℝ) ≤ 1).trans hx1
    let u := e / T.η₃; let G := G₀ * u
    have hu : 0 ≤ u := by positivity
    have hB0 : 0 ≤ N * (Cb * u) := by positivity
    have hCtG : T.Ct * u ≤ G := mul_le_mul_of_nonneg_right (le_max_left _ _) hu
    have hM₀ : N * e ≤ G := mul_le_mul (le_max_right _ _) (scale he) he.le
      ((show 0 ≤ N by positivity).trans (le_max_right _ _))
    have hGu : 0 ≤ G := (show 0 ≤ N * e by positivity).trans hM₀
    have hα : Cg' * (N * (Cb * u) * x ^ (-(1 / 2) : ℝ) + G) ≤ Cc * u := by
      have hxPow := Real.rpow_le_one_of_one_le_of_nonpos hx1 (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_right hB0 hxPow) le_rfl) (hCg _)).trans ?_
      unfold G
      rw [← mul_assoc N, ← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hcG hu
    have hcoldF (U : F.GaugeField F.top) (hU : IsSmallCurvature (5 / 4 * T.σ) U) :
        IsSmallCurvature T.σ (interpolatedField 1 T.a T.chainParams.ρA (frameRadius x) U 0) := fun p hp =>
      (((hPT t x hst.coupling_le).one_torus F U 1 hst.torus hU zero_le_one le_rfl).small.small_curvature_nearby 0
        (fun _ => by simpa using! hρ.le) p hp).trans (by linarith)
    let Q := coldHalfLawAt T x f
    have move (U : F.GaugeField F.top) (hs : IsAdmissibleAt T t x f F U) :
        IsMoveWithGradient T.ballRadius x T.κ (N * (Cb * u)) G Y (fun η => Q.blockSum r Y η U) := by
      simpa only [sub_zero] using! SmoothIncrementBounds.kernelMove hκ hx0 hB0 le_rfl hGu
        (hsl t x e f F U r Y hs he hr.decaying) 0
    have hBase : |Q.blockSum r Y 0 V - Q.blockSum r Y 0 V'| ≤ G := by
      unfold ColdHalfLaw.blockSum; rw [← Finset.sum_sub_distrib]
      exact (abs_sum_le_mul_of_card_le (hNy Y) he.le (fun y _ => abs_remainder_sub_le hr hper y
        (hcoldF V hst.small_curvature) (hcoldF V' hst'.small_curvature))).trans hM₀
    have p := move V hst; have p' := move V' hst'
    refine ⟨p.smooth, p'.smooth, hCG t x f F F V V' Y Y q ι j j' _ _ _ _ _
      hst hst' hag hpair hB0 hGu hα hBase p p' (fun hq ζ hζ => ?_)⟩
    let g := SingleFrameDerivativeExtension.supportedOn F r
    have hd := SingleFrameDerivativeExtension.hasBoundedDerivatives (L := T.L) (t := t) (n₀ := T.n₀)
      (fun _ => hr.decaying) he.le hu
    have hf : IsMatchedExpansion T.L t T.n₀ T.σ T.decayRate e u g Y Y := by
      refine ⟨⟨fun H hH y W hW k c X => by exact_mod_cast hd.smooth H hH y W hW k c X, hd.decay⟩, ?_⟩
      intro _ _ d o W W' m k b X
      have heq : subtractTrivial g F = remainderHat r := by
        unfold subtractTrivial g; rw [SingleFrameDerivativeExtension.supportedOn_self]; rfl
      exact heq.symm ▸ hr.agreement (fineBondAt Y d o 0).1 W W' m k b X
    have st : InterpolatedComparisonSetting T t x 1 V V' Y Y q j j' 0 :=
      ⟨hst.coupling_le, ⟨zero_le_one, le_rfl⟩, hst.torus, hst.torus, hst.small_curvature,
        hst'.small_curvature, hag, hq, hpair, fun i => by simp⟩
    have bound := ((hAT t x 1 e g F F V V' Y Y q ι j j' 0 st he.le hf).2 ζ hζ).1
    rw [BlockAverages.siteOfCoords_zero, add_zero] at bound
    have diff : interpolatedBlockExpansion 1 T.a T.chainParams.ρA (frameRadius x) g Y (pushforwardField j' ζ) V' -
        interpolatedBlockExpansion 1 T.a T.chainParams.ρA (frameRadius x) g Y (pushforwardField j ζ) V =
        Q.blockSum r Y (pushforwardField j' ζ) V' - Q.blockSum r Y (pushforwardField j ζ) V := by
      simp only [interpolatedBlockExpansion, interpolatedExpansion, subtractTrivial, g,
        SingleFrameDerivativeExtension.supportedOn_self, ColdHalfLaw.blockSum, ColdHalfLaw.liftedExpansion,
        Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
      rfl
    rw [diff, abs_sub_comm] at bound
    refine bound.trans ?_; rw [mul_comm (T.Ct * (e / T.η₃)), mul_assoc (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hCtG
      (add_nonneg (mul_nonneg hx0 (by unfold weightedSqNormNear; positivity)) zero_le_one)
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation YangMills.Construction.Estimates
open SingleFrameDerivativeExtension in
theorem mixedDerivBounds_lifted (hJS : JointlyContDiffOnBallsOfDisplacements)
    {T : StepParameters} {C : ℝ} {Ck : ℕ → ℝ} {x e s : ℝ} {t : ℕ}
    {F : BlockFrame} {V : F.GaugeField F.top} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hPT : TransportBoundsAt T C Ck) (hC : 0 < C) (hx : T.coupling ≤ x) (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (he : 0 < e) (hle : e ≤ e / T.η₃) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hr : IsDecayingSiteFamily T.L T.σ T.decayRate e (e / T.η₃) r) : HasMixedDerivBounds T.ballRadius T.κ C e (e / T.η₃)
      (fun y η W => r y (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W η)) V := by
  have hle0 : 0 ≤ e / T.η₃ := he.le.trans hle
  let bounds (j : ℕ) := if j = 3 then e / T.η₃ else e
  have hD := hasBoundedDerivatives (t := t) (n₀ := T.n₀) (F := F) (fun _ => hr) he.le hle0
  have hnn (j) : 0 ≤ bounds j := by unfold bounds; split_ifs <;> first | exact hle0 | exact he.le
  have htr : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
      IsTransportBounded s T.a T.chainParams.ρA T.κ T.decayRate C Ck T.L
        (frameRadius x) 3 T.blockIndex bounds (supportedOn F r) V η := fun η hη' =>
    hPT x t 3 _ _ F V s η hx le_rfl (by norm_num) hnn hD hF hV hs0 hs1 hη'
  set G₀ : F.Site F.depth → AboveFrames F := fun y =>
    interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) (supportedOn F r) y with hG₀
  let G : F.Site F.depth → AboveFrames F := fun y η W => r y (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W η)
  change HasMixedDerivBounds T.ballRadius T.κ C e (e / T.η₃) G V
  have hGe (y) : G y = fun η W => G₀ y η W + r y (uniformField F F.depth) := by
    funext η V'
    simp only [G, hG₀, interpolatedExpansion, ColdStepAtMirrorFrames.subtractTrivial, supportedOn_self]
    rw [sub_add_cancel]
  have hJ0 (y) : JointlyContDiffOnBalls T.ballRadius V (G₀ y) :=
    hJS F T.ballRadius V (G₀ y) fun η hη' l j b u c X hu hX => by
      exact_mod_cast (htr η hη').smooth y l j b u c X hu hX
  refine ⟨fun y => ?_, fun y ζ l k b u c X hζ hu hl hk hX => ?_⟩
  · intro k c X η hη'; rw [hGe]; exact (hJ0 y k c X η hη').add contDiffAt_const
  · rw [hGe]; unfold jointMixedDeriv jointDisplacement
    rw [iteratedFDeriv_add_const_apply (show 1 ≤ l + k by omega)]
    refine ((htr ζ hζ).jointDeriv_le y l k b u c X (by omega) hk hu hX).trans ?_
    have hr : runningMax bounds (l + k) ≤ (if l + k = 3 then e / T.η₃ else e) := by
      have hi := ObservableSizes.runningMax_le he hle (l + k - 1) (by omega)
      rwa [show 1 + (l + k - 1) = l + k by omega, if_congr (by omega : l + k - 1 = 2 ↔ l + k = 3) rfl rfl] at hi
    have := Real.exp_pos (-(2 ^ 7 * T.κ *
      (cellSetDiameter (insert (enclosingCell y) (chordBondCells b ∪ topBondCells c)) : ℝ)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) this.le

theorem remainderExpansionAboveFrames_proof (hT : transportBoundsStatement)
    (hJS : JointlyContDiffOnBallsOfDisplacements) : remainderExpansionAboveFramesStatement := by
  obtain ⟨C₀, Ck, hC₀, hCk, hP⟩ := hT
  refine ⟨fun U => C₀ (rateParameters U), fun U => hC₀ _, EventuallyInParameters.mono_ordered hP ?_⟩
  intro T hDr hPT t x e f F V r hx hF hV he hr
  have hle : e ≤ e / T.η₃ := (le_div_iff₀ hDr.η₃_pos).mpr (by nlinarith [hDr.η₃_le_one])
  exact mixedDerivBounds_lifted hJS hPT (hC₀ _) hx hF hV he hle zero_le_one le_rfl hr
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.TorusComparison
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation Estimates ConvexObservables
  CellCounting SummableBounds FamilyNorms ResponseInTheExpansion ResponseInTheExpansion.SlotLemmas
  WeightedResponses WeightedResponses.GradientMoves

theorem blockExpansionExpectationDecouples_holds (hFr : interpolatedFramesStatement) (hTr : transportBoundsStatement)
    (hRo : InterpolatedExpansionsCompare) (hLaw : normalizedBallLawIsProbabilityStatement)
    (hOff : cellOffsetStatement) (hSum : _root_.YangMills.Construction.CellCounting.ExpDecaySumBounded)
    (hFew : cellBondsCardStatement) (hSites : SitesPerCellLePow)
    (hJS : JointlyContDiffOnBallsOfDisplacements) (hPair : bondsNearCellsPairStatement)
    (hDec : TorusFreezing.expectationDecouples) : TorusFreezing.blockExpansionExpectationDecouples := by
  classical
  obtain ⟨Cqf, Cz, Cr, hF⟩ := hFr; obtain ⟨Cf, Ck, hCf, -, hTr⟩ := hTr
  choose! Wf hW0f hW using frameDecaySums hSum hFew
  let Kf : StepParameters → ℝ := fun T =>
    let W := Wf T.L T.κ; let B := (T.L : ℝ) ^ 4 * Cf (rateParameters T)
    amplitudeConstant W |Cqf T 1| * (B + (2 * (T.L : ℝ) ^ 4 + |T.Ct|))
  have ordered : EventuallyInParameters fun T => T.IsOrdered ∧ 1 ≤ T.coupling :=
    .of_floors (fun _ => 0) 0 1 fun _ ho _ _ hy => ⟨ho, hy⟩
  refine SummableBounds.joinAtLoweredConstants _ _ TorusFreezing.BlockExpansionExpectationDecouples (fun _ => 0)
    (fun T => T.Cs * (1 + T.E / T.η₃) ^ 2 * Kf (momentParameters T) / T.η₃)
    (EventuallyInParameters.and ordered hF) (EventuallyInParameters.and hDec (EventuallyInParameters.and hTr hRo)) ?_
  rintro T c c' _ _ hodd hn _ hη₃ hη1 _ hK ⟨⟨ho, hy⟩, hP⟩ ⟨hFz, hTr, hRo⟩
  intro t x s ε φ h F F' V V' Y Y' q hx hs0 hs1 hε hφ hh hTF hTF' hV hV' hAg
  obtain ⟨ι, _, _, j, j', hnp⟩ := TorusFreezing.exists_shortPairing_of_agreeOnBall hPair hodd hn hTF hTF' hAg
  let U := { T with Cs := c, CE := c' }
  have hκ : 0 < T.κ := ho.κ_pos; have hσ : 0 < T.σ := ho.σ_pos
  let Cq := Cqf (momentParameters T)
  let C := Cf (rateParameters T); let W := Wf T.L T.κ
  have hW0 : 0 ≤ W := hW0f _ _; have hC : 0 < C := hCf _
  have hρ : 0 < T.ballRadius := div_pos hσ (by norm_num)
  have hx1 : 1 ≤ x := hy.trans hx; have hxp : 0 < x := by linarith
  have sd (i) := (hAg.1 i).resolve_left (hTF.extent_ne_zero hn i)
  have sd' (i) := (hAg.2.1 i).resolve_left (hTF'.extent_ne_zero hn i)
  have hs2 : ∀ i, 2 < F.extent i := fun i => by have := sd i; omega
  have hs2' : ∀ i, 2 < F'.extent i := fun i => by have := sd' i; omega
  have FB := hP t x hx; have sums := (hW T.L T.κ hκ hodd T.κ le_rfl).1
  have hL4 : 0 ≤ (T.L : ℝ) ^ 4 := by positivity
  let e := ε / T.η₃; have he0 : 0 ≤ e := (div_pos hε hη₃).le
  have hεe : ε ≤ e := (le_div_iff₀ hη₃).2 (mul_le_of_le_one_right hε.le hη1)
  let g := (2 * (T.L : ℝ) ^ 4 + |T.Ct|) * e
  have hg : 0 ≤ g := by unfold g; positivity
  have hg0 : 0 ≤ (T.L : ℝ) ^ 4 * (C * e) := by positivity
  have decay {G : BlockFrame} {W : G.GaugeField G.top} (hG : IsCubicTopTorus T.L t T.n₀ G)
      (hw : IsSmallCurvature (5 / 4 * T.σ) W) (hs : ∀ i, 2 < G.extent i) (Z : G.Cell) :
      IsMoveWithGradient T.ballRadius x T.κ ((T.L : ℝ) ^ 4 * (C * e)) g Z
        (fun η => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h Z η W) ∧
      |interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h Z 0 W| ≤ (T.L : ℝ) ^ 4 * ε := by
    have low := CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hodd.pos hG
    have hr := centred_remainder low hh
    obtain ⟨hcard, hper⟩ := sites_and_period hSites hodd hG hs
    have hsums := mixedDerivBounds_lifted hJS hTr hC hx hG hw hε hεe hs0 hs1 hr.decaying
    have hk := (blockSumDerivBounds_of_expansion (Y := Z) hC.le hε.le hεe (hcard Z) hsums).kernel
    constructor
    · simpa only [sub_zero] using! SmoothIncrementBounds.kernelMove hκ hxp.le hg0 le_rfl hg hk 0
    · have hcold : IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA (frameRadius x) W 0) :=
        fun p hp => ((FB.one_torus G W s hG hw hs0 hs1).small.small_curvature_nearby 0
          (fun _ => by simpa using! hρ.le) p hp).trans (by linarith)
      refine CellCounting.abs_sum_le_mul_of_card_le (hcard Z) hε.le fun y _ => ?_
      have hb := abs_remainder_sub_le hr hper y hcold (uniformField_small hσ)
      rwa [show subtractTrivial h G y (uniformField G G.depth) = 0 from sub_self _, sub_zero] at hb
  obtain ⟨sl, bl⟩ := decay hTF hV hs2 Y; obtain ⟨sl', bl'⟩ := decay hTF' hV' hs2' Y'
  have family {G : BlockFrame} (Wg : G.GaugeField G.top) : IsIntermediateLaw T.a T.chainParams.ρA T.chainParams.lam x
    (frameRadius x) (IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio) Wg
    (familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ Wg) := IsIntermediateLaw.ofFamily s φ hs0 hs1 hφ
  let B := amplitudeConstant W |Cq 1|
  have hB : 0 ≤ B := by unfold B amplitudeConstant; positivity
  let α := B * ((T.L : ℝ) ^ 4 * C + (2 * (T.L : ℝ) ^ 4 + |T.Ct|))
  have hα : 0 ≤ α := by unfold α; positivity
  have hce : c * StepLaw.amplitude (StepLaw.ofFamily φ) T.energyRatio ^ 2 * (α * e) ≤ T.CE * ε := by
    have hk : c * (1 + T.E / T.η₃) ^ 2 * α / T.η₃ ≤ T.CE := hK
    simp only [StepLaw.amplitude, StepParameters.energyRatio, e]
    exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hk hε.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le)
  refine hFz t x s (StepLaw.ofFamily φ) F F' V V' Y Y' q ι j j' (α * e) _ _ hx hs0 hs1 hφ
    hTF hTF' hV hV' hAg hnp (mul_nonneg hα he0) sl.smooth sl'.smooth ?_
  refine WeightedResponses.GradientMoves.compare (T := U) (V := V) (V' := V') hLaw hOff hρ hκ ho.cutoff
    hodd hn hx1 FB hW0 sums ⟨hTF, hV, family V⟩ ⟨hTF', hV', family V'⟩ hAg hnp hg0 hg ?_ ?_ sl sl' ?_
  · unfold α; rw [mul_assoc B, add_mul ((T.L : ℝ) ^ 4 * C)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hB
    refine (mul_le_of_le_one_right hg0 (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))).trans ?_
    rw [mul_assoc]
  · refine (abs_sub _ _).trans ((add_le_add bl bl').trans ?_); rw [← two_mul, ← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) hεe hε.le (by positivity)
  · intro hq ζ hζ
    have st : InterpolatedComparisonSetting U t x s V V' Y Y' q j j' 0 :=
      ⟨hx, ⟨hs0, hs1⟩, hTF, hTF', hV, hV', hAg, hq, hnp, fun i => by simp⟩
    have bound := ((hRo t x s ε h F F' V V' Y Y' q ι j j' 0 st hε.le (.of_family hh)).2 ζ hζ).1
    rw [BlockAverages.siteOfCoords_zero, BlockAverages.siteOfCoords_zero, add_zero, add_zero] at bound
    rw [abs_sub_comm]; refine bound.trans ?_
    rw [mul_comm (U.Ct * (ε / U.η₃)), mul_assoc (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (by positivity) ?_) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity))) he0)
      (add_nonneg (mul_nonneg hxp.le (by unfold weightedSqNormNear; positivity)) zero_le_one)
end YangMills.Construction.TorusComparison
