import YangMills.Expansion.Bounds.BlockExpansionIsAdmittedProof
import YangMills.Expansion.Bounds.FlatFormOfTheMeanProof
import YangMills.Expansion.Bounds.MeanOfAnExpansionIsInvariantProof
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation DerivativeInterpolation TorusFreezing
  SummableBounds FamilyNorms Estimates Filter Topology
namespace BlockMeans
namespace TwoTorusMean
variable {F : BlockFrame}
theorem conditionalExpansionMean_eq_ballExpectation (star : Bool) (a ρA ρ x : ℝ)
    (m : ℕ) (p : ℝ → ℝ) (φ h : LocalFamily) (F : BlockFrame) (Y : F.Cell) (V : F.GaugeField F.top) :
    conditionalExpansionMean star a ρA ρ x m p φ h F Y V = ballExpectation (cutoffFactor ρ p) (familyLawExponent
    (segmentEnd star) a ρA x m φ V) (fun η => interpolatedBlockExpansion (segmentEnd star) a ρA m h Y η V) := by
  simp only [conditionalExpansionMean, interpolatedBlockExpansion, cellCentredExpansion,
    interpolatedExpansion_segmentEnd, funext (familyLawExponent_segmentEnd star a ρA x m φ V)] <;> rfl
noncomputable def thirdDerivConstant (η₃ c : ℝ) : ℝ := 2⁻¹ ^ 6 / η₃ + 2 * c
noncomputable def radiusFloorConstant (σ η₃ c C : ℝ) : ℝ :=
  C * (thirdDerivConstant η₃ c * (1 + 64 / σ + (64 / σ) ^ 2) + thirdDerivConstant η₃ c)
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem twoTorusMeanBoundsAt_of (hb : DerivDiffLeOfCloseAlongLines)
    (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (ns : ℕ)
    (h1 : 1 ≤ T.CE) (hy1 : 1 ≤ T.coupling) (hσ : 0 < T.σ) (hη : 0 < T.η₃) (hκ : 0 < T.κ)
    (hone : SingleTorusMeanBoundsAt T) (hfr : BlockExpansionExpectationDecouples T)
    (htr : ∀ ε : ℝ, 0 < ε → TransportAtScale T ε) (hva : ∀ t x F, T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
      fieldAboveFrame false T.a T.chainParams.ρA (frameRadius x) (uniformField F F.top) 0 = uniformField F F.depth)
    (hns : ∀ r : ℕ, ns ≤ r → radiusFloorConstant T.σ T.η₃ T.CE hb.choose *
      Real.exp (-(T.κ / 384 * r)) * torusDecayFactor T.L T.decayRate r ≤ 2⁻¹ ^ 4)
    (hy : ∀ x : ℝ, T.coupling ≤ x → 4 * T.CE * x ^ (-(1 / 2 : ℝ)) ≤ 2⁻¹ ^ 5 / torusDecayFactor T.L T.decayRate ns) :
    TwoTorusMeanBoundsAt T := by
  obtain ⟨hC₂, hbb⟩ := hb.choose_spec
  intro t x φ h ε hx hε hφ hh; let star := false
  have one := hone t x φ h ε hx hε hφ hh; have hx1 : 1 ≤ x := hy1.trans hx
  have hδ0 : 0 ≤ T.decayRate := div_nonneg hκ.le (by norm_num)
  have hfam := IsNormBoundedLocalFamily.of_regular hh
  let M := conditionalExpansionMean star T.a T.chainParams.ρA (T.σ / 64) x (frameRadius x) T.p φ h
  have hc54 : (0 : ℝ) < 5 / 4 * T.σ := by positivity
  have hcold98 : 9 / 8 * T.σ ≤ 5 / 4 * T.σ := by linarith
  have hdecay (n : ℕ) : Real.exp (-(T.κ / 2 ^ 6 * (n : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hsmall (r : ℕ) (hr : r < ns) : 4 * (T.CE * ε * x ^ (-(1 / 2 : ℝ))) + 2⁻¹ ^ 5 *
    ε / torusDecayFactor T.L T.decayRate r ≤ 2⁻¹ ^ 4 * ε / torusDecayFactor T.L T.decayRate r := by
    have h := (hy x hx).trans (div_le_div_of_nonneg_left (by norm_num) (torusDecayFactor_positive _ _ _)
      (torusDecayFactor_mono_of_nonneg T.L hδ0 (Nat.cast_nonneg r) (Nat.cast_le.mpr hr.le)))
    rw [← le_sub_iff_add_le]
    calc
      _ = 4 * T.CE * x ^ (-(1 / 2 : ℝ)) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h hε.le
      _ = _ := by ring
  have near (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) (k : ℕ) (hk : k ≤ 2) (c : Fin k → F.Cell × Fin 4)
      (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) : |bondDeriv (centredFamily M F Y) V c X -
        bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) h Y 0) V c X| ≤
        2 * (T.CE * ε * x ^ (-(1 / 2 : ℝ))) := by
    have point (W : F.GaugeField F.top) (hW : IsSmallCurvature (5 / 4 * T.σ) W) :=
      (one.near_block F hF Y W k c X hW hk hX).trans (mul_le_of_le_one_right (by positivity) (hdecay _))
    have a := point V hV
    unfold centredFamily; by_cases h0 : k = 0
    · subst k
      have b := point _ (uniformField_small hc54); simp only [SharedProofs.bondDeriv_fin_zero] at a b ⊢
      have flat : cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) h Y 0
          (uniformField F F.top) = 0 := by
        simp [cellCentredExpansion, centredExpansion, subtractTrivial, star, hva t x F hx hF]
      rw [flat, sub_zero] at b
      rw [sub_right_comm, two_mul]; exact (abs_sub _ _).trans (add_le_add a b)
    · rw [bondDeriv_sub_const_of_ne_zero h0, two_mul]; exact a.trans (le_add_of_nonneg_right (by positivity))
  intro F F' hF hF' Y Y' V V' r k hs X hV hV' hA hk hbox hX
  have hw := hV.mono hcold98; have hw' := hV'.mono hcold98
  by_cases hr : r < ns
  · have a := near F hF Y V hw k hk (bondsAt Y hs) X hX
    have b := near F' hF' Y' V' hw' k hk (bondsAt Y' hs) X hX
    have d := (htr ε hε t x h F V hx hh hF hw star).2 F' V' Y Y' r hF' hw' hA k hs X hk hbox hX
    change |bondDeriv (centredFamily M F Y) V (bondsAt Y hs) X -
      bondDeriv (centredFamily M F' Y') V' (bondsAt Y' hs) X| ≤ _
    rw [abs_le] at a b d ⊢
    constructor <;> linarith! only [a.1, a.2, b.1, b.2, d.1, d.2, hsmall r hr]
  have hD : 2 * T.CE ≤ thirdDerivConstant T.η₃ T.CE := le_add_of_nonneg_left (by positivity)
  have hD0 : 0 < thirdDerivConstant T.η₃ T.CE := lt_of_lt_of_le (by linarith) hD
  have hthird (F'' : BlockFrame) (Y'' : F''.Cell) (hF'' : IsCubicTopTorus T.L t T.n₀ F'') :
      ThirdDerivativeControl (centredFamily M F'' Y'') (5 / 4 * T.σ) (ε * thirdDerivConstant T.η₃ T.CE) := by
    refine @fun W hW => ⟨fun n c X => (one.density.smooth F'' hF'' Y'' W hW n c X).sub contDiffAt_const, ?_⟩
    intro c X' hX'
    unfold centredFamily; rw [bondDeriv_sub_const_of_ne_zero (by decide : 3 ≠ 0)]
    have a := one.decay F'' hF'' Y'' W 3 c X' hW (by norm_num) le_rfl hX'; refine a.trans ?_
    beta_reduce
    simp only [if_true]
    have t1 : 2⁻¹ ^ 6 * (ε / T.η₃) / torusDecayFactor T.L T.decayRate (bondSpan Y'' c) ≤ 2⁻¹ ^ 6 * (ε / T.η₃) :=
      div_le_self (by positivity) (one_le_torusDecayFactor_of_nonneg T.L hδ0 (Nat.cast_nonneg (bondSpan Y'' c)))
    have hx' := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hprod : 0 ≤ T.CE * ε := by positivity
    have t2 := mul_le_of_le_one_right (show 0 ≤ T.CE * ε * x ^ (-(1 / 2 : ℝ)) by positivity) (hdecay (bondSpan Y'' c))
    refine (add_le_add t1 (t2.trans (mul_le_of_le_one_right hprod hx'))).trans ?_
    unfold thirdDerivConstant; rw [mul_add, show 2⁻¹ ^ 6 * (ε / T.η₃) = ε * (2⁻¹ ^ 6 / T.η₃) by ring]
    exact add_le_add le_rfl (by rw [mul_comm ε, mul_assoc]; exact le_mul_of_one_le_left hprod one_le_two)
  refine (bondDeriv_difference_of_agreement hbb hC₂ hσ hκ (mul_pos hε hD0) hk hV hV' hA hbox hX
    (hthird F Y hF) (hthird F' Y' hF') ?_).trans ?_
  · intro W W' hW hW' hAW
    have hAf : AgreeOnBall (finiteCells F) (uniformField F F.top) (finiteCells F')
        (uniformField F' F'.top) Y Y' r := ⟨hA.1, hA.2.1, hA.2.2.1, fun _ _ => rfl⟩
    have freeze (U : F.GaugeField F.top) (U' : F'.GaugeField F'.top) :=
      hfr t x (segmentEnd star) ε φ h F F' U U' Y Y' r hx zero_le_one le_rfl
        hε (IsNormBoundedLocalFamily.of_regular hφ) hfam hF hF'
    have a := freeze W W' hW hW' hAW
    have b := freeze _ _ (uniformField_small hc54) (uniformField_small hc54) hAf
    unfold centredFamily; rw [sub_sub_sub_comm]
    simp only [M, conditionalExpansionMean_eq_ballExpectation]
    refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
    rw [← two_mul, ← mul_assoc, ← mul_assoc, mul_comm ε]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hε.le) (Real.exp_pos _).le
  · rw [le_div_iff₀ (torusDecayFactor_positive _ _ _)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hns r (not_lt.mp hr)) hε.le)
    unfold radiusFloorConstant; ring
end TwoTorusMean
open TwoTorusMean in
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem twoTorusMeanStatement_holds (hone : singleTorusMeanStatement) (hfr : blockExpansionExpectationDecouples)
    (htr : TransportAtEveryScale) (hva : ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters) (m : ℕ), c.Admissible a L →
    16 ≤ m → ∀ F : BlockFrame, IsBlockTorus L F → fieldAboveFrame false a c.ρA m (uniformField F F.top) 0 =
    uniformField F F.depth) (hb : DerivDiffLeOfCloseAlongLines) : twoTorusMeanStatement := by
  obtain ⟨g, hg⟩ := eventually_atTop.mp (tendsto_frameRadius.eventually_ge_atTop 16)
  have hP := EventuallyInParameters.and hone (EventuallyInParameters.and hfr htr)
  refine ColdStepAtMirrorFrames.EventuallyInParameters.map_after_cutoff hP ?_
  rintro T hT ⟨C₁, p₇⟩; refine ⟨C₁, fun Cs hCs E hE => ?_⟩
  obtain ⟨m₁, p₈⟩ := p₇ Cs hCs E hE; refine ⟨max 64 m₁, fun n₀ hn₀ => ?_⟩
  obtain ⟨D₁, p₉⟩ := p₈ n₀ ((le_max_right ..).trans hn₀); refine ⟨max 1 D₁, fun CE hCE => ?_⟩
  have hCE1 : 1 ≤ CE := (le_max_left _ _).trans hCE
  obtain ⟨y₁, p₁₀⟩ := p₉ CE ((le_max_right _ _).trans hCE); have hκ := hT.κ_pos
  obtain ⟨ns, hns⟩ := eventually_const_mul_exp_neg_mul_torusDecayFactor_le T.L
    (radiusFloorConstant T.σ T.η₃ CE hb.choose) (show T.κ / 2 ^ 10 < T.κ / 384 by linarith) (by norm_num : (0 : ℝ) < 2⁻¹ ^ 4)
  have hGns := torusDecayFactor_positive T.L (T.κ / 2 ^ 10) ns
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (4 * CE); rw [mul_zero] at ht
  obtain ⟨Yv, hYv⟩ := eventually_atTop.mp (ht.eventually_le_const
    (show 0 < 2⁻¹ ^ 5 / torusDecayFactor T.L (T.κ / 2 ^ 10) ns by positivity))
  refine ⟨max 1 (max g (max y₁ Yv)), fun y hy => ?_⟩
  obtain ⟨hy1, hg₀, hy₂⟩ := (max_le_iff.mp hy).imp_right max_le_iff.mp
  obtain ⟨c1, c2, c3⟩ := p₁₀ y ((le_max_left _ _).trans hy₂)
  refine twoTorusMeanBoundsAt_of hb { T with Cs, E, n₀, CE, coupling := y } ns hCE1 hy1
    hT.σ_pos hT.η₃_pos hκ c1 c2 c3 ?_ hns ?_
  · rintro t x F hx ⟨hFL, _, n, hn, hnn⟩
    exact hva T.a T.L T.chainParams _ hT.chain_admissible (by exact_mod_cast hg x (hg₀.trans hx)) F
      ⟨hFL, n, ((le_max_left ..).trans hn₀).trans hnn, hn⟩
  exact fun x hx => hYv x (((le_max_right _ _).trans hy₂).trans hx)
end BlockMeans
end YangMills.Construction

namespace YangMills.Construction.BlockMeans
open BlockAverages ColdStepAtMirrorFrames Interpolation Estimates SummableBounds WeightedResponses
  ResponseInTheExpansion TwoTorusMean

/- Use the ordinary conditional law. Its centred block sum is already a
slot, so the derivative and near-value estimates apply without expanding
the top derivative a second time. -/
open Estimates.ExpansionMean in
theorem singleTorusMean_holds (hFr : interpolatedFramesStatement) (hFam : TransportAtEveryScale)
    (hAd : AdjointActionLinearIsometry) (hCh : chartEquivarianceStatement) (hM : slotExpectationDerivStatement)
    (hRS : remaindersAreSlotsStatement) (hW : expectationBoundedStatement) : singleTorusMeanStatement := by
  classical
  obtain ⟨S, _, hS, _, hB⟩ := blockSumExpectationBounds hM hRS; obtain ⟨_, _, _, hFr⟩ := hFr
  have hall := (((EventuallyInParameters.and hFr hFam).and hB).and hW).and
    (eventuallyInParameters_iff.mpr stepParameters_eventually_ordered)
  refine SummableBounds.joinAtLoweredConstants _ _ SingleTorusMeanBoundsAt (fun c => c) (fun T => S T / T.η₃)
    hall (EventuallyInParameters.size_and_coupling 2 1) ?_
  rintro T₀ c c' _ _ _ _ _ _ _ _ hK ⟨⟨⟨⟨hframes, htrans⟩, -, hMean⟩, hWT⟩, hD⟩ ⟨hn₂, hy⟩
  let T := { T₀ with Cs := c, CE := c' }
  intro t x φ h ε hx hε hφ hr; let star := false; let s := segmentEnd star
  let m := frameRadius x; have hs0 : 0 ≤ s := zero_le_one
  have hs1 : s ≤ 1 := le_rfl; have hσ : 0 < T.σ := hD.σ_pos
  have hη : 0 < T.η₃ := hD.η₃_pos; have hκ : 0 < T.κ := hD.κ_pos
  have hxp : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (one_pos.trans_le (hy.trans hx)) _
  let Sv := S (parametersBeforeSide T); have hsv : 0 < Sv := hS _
  have hcost : Sv / T.η₃ ≤ T₀.CE := hK
  have lowOf (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) :=
    CentredExpansionNearUniformTopProof.isCubicTorusAbove_of_isCubicTopTorus hD.odd_L.pos hF
  have chart (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) :=
    hCh F T.a (hF.1 ▸ hD.odd_L) (IsCubicTopTorus.extent_ge hF hn₂)
  have cold {F : BlockFrame} {V : F.GaugeField F.top} (hF : IsCubicTopTorus T.L t T.n₀ F)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) (η : StepVariable (finiteCells F))
      (hη : ∀ b, ‖η b‖ < T.σ / 64) : IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA m V η) := by
    exact @fun q hq => (((hframes t x hx).one_torus F V s hF hV hs0 hs1).small.small_curvature_nearby η
      (fun b => (hη b).le) q hq).trans (by linarith)
  let Q := coldHalfLawAt T x φ
  let M := conditionalExpansionMean star T.a T.chainParams.ρA (T.σ / 64) x m T.p φ h
  let A := fun (F : BlockFrame) (Y : F.Cell) => cellCentredExpansion star T.a T.chainParams.ρA m h Y
  have top (F : BlockFrame) (hF : IsCubicTopTorus T.L t T.n₀ F) (Y : F.Cell) (V : F.GaugeField F.top)
      (hV : IsSmallCurvature (5 / 4 * T.σ) V) : ContDiffThreeAlongBonds (M F Y) V ∧
      (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
        AreUnitVectors X → |bondDeriv (M F Y) V c X - bondDeriv (A F Y 0) V c X| ≤
          T₀.CE * ε * x ^ (-(1/2:ℝ)) * Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c))) ∧
      ∀ (c : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions), AreUnitVectors X →
        |bondDeriv (M F Y) V c X| ≤ 2⁻¹ ^ 6 * (ε / T.η₃) / torusDecayFactor T.L T.decayRate (bondSpan Y c) +
          T₀.CE * ε * x ^ (-(1/2:ℝ)) * Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c)) := by
    have hst : IsAdmissibleAt T t x φ F V := ⟨hx, FamilyNorms.IsNormBoundedLocalFamily.of_regular hφ, hF, hV⟩
    let r := subtractTrivial h F
    have hR := centred_remainder (lowOf F hF) (FamilyNorms.IsNormBoundedLocalFamily.of_regular hr)
    obtain ⟨hsm, low, gap⟩ := hMean t x ε φ F V r Y hst hφ hε hR
    have hA : Q.blockSum r Y = A F Y := by
      funext η W; unfold ColdHalfLaw.blockSum A cellCentredExpansion
      exact Finset.sum_congr rfl fun y _ => interpolatedExpansion_segmentEnd star T.a T.chainParams.ρA m h y η W
    have hM : M F Y = Q.expectationOf (Q.blockSum r Y) := funext fun W => by
      exact conditionalExpansionMean_eq_ballExpectation star T.a T.chainParams.ρA (T.σ / 64) x m T.p φ h F Y W
    have hsum (d : ℝ) : Sv * (ε / T.η₃) * x ^ (-(1/2:ℝ)) * Real.exp d ≤ T₀.CE * ε * x ^ (-(1/2:ℝ)) * Real.exp d := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcost hε.le) hxp.le) (Real.exp_pos _).le)
      ring
    refine ⟨by rw [hM]; exact hsm, fun k b X hk hX => ?_, fun b X hX => ?_⟩
    · rw [hM, ← hA]; exact (low k b X hk hX).trans (hsum _)
    · have decay : Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y b)) ≤ Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y b)) :=
        Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ T.κ * bondSpan Y b by positivity])
      have hsmall := (gap 3 b X (by decide) le_rfl hX).trans
        ((mul_le_mul_of_nonneg_left decay (by positivity : 0 ≤ Sv * (ε / T.η₃) * x ^ (-(1/2:ℝ)))).trans (hsum _))
      have h₃ := hWT t x φ F V (fun η => bondDeriv (A F Y η) V b X) _ hst
        (fun η hη => (htrans ε hε t x h F V hx hr hF hV star).1.thirdDeriv Y η b X hη hX)
      rw [hM]; rw [← hA] at h₃
      exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hsmall)).trans (add_le_add h₃ le_rfl)
  refine ⟨⟨fun F hF Y V hV => (top F hF Y V hV).1, fun F hF Y V γ hV => ?_, fun F hF Y h' V hV => ?_⟩,
    fun F hF Y V k c X hV hk hX => (top F hF Y V hV).2.1 k c X hk hX, fun F hF Y V k c X hV h1 h3 hX => ?_⟩
  · have hM := chart F hF; have hLow := lowOf F hF
    have hfr : ∀ b ∈ chordBonds (finiteCells F),
        interpolatedFrame s T.a T.chainParams.ρA m b (BlockAverages.gaugeTransform γ V) =
          ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1)) (interpolatedFrame s T.a T.chainParams.ρA m b V) :=
      fun b hb => Subtype.ext (((hframes t x hx).one_torus F V s hF hV hs0 hs1).small.gauge_covariant b hb γ)
    choose R hR using fun b : FrameChordBond F => hAd (γ (enclosingCell b.1.1))
    rw [conditionalExpansionMean_eq_ballExpectation, conditionalExpansionMean_eq_ballExpectation]
    refine expectation_gauge hM hfr hR
      (interpolatedExpansion_gauge hM hfr hR (cold hF hV) (hφ.gauge_invariant F hLow)) fun η hη => ?_
    exact Finset.sum_congr rfl fun y _ =>
      interpolatedExpansion_gauge hM hfr hR (cold hF hV) (hr.gauge_invariant F hLow) y η hη
  · have hM := chart F hF; have hLow := lowOf F hF
    have hcar := fun b hb => ((hframes t x hx).one_torus F V s hF hV hs0 hs1).small.translation_invariant b hb h'
    have hcold := cold hF hV
    have hflat : IsSmallCurvature T.σ (uniformField F F.depth) := uniformField_small hσ
    rw [conditionalExpansionMean_eq_ballExpectation, conditionalExpansionMean_eq_ballExpectation]
    refine expectation_translate hM hcar
      (interpolatedExpansion_translate hM hcar hcold hflat (hφ.translation_invariant F hLow)) fun η hη => ?_
    have hY (Z : F.Cell) : Z + h' = Y + h' ↔ Z = Y := add_left_inj h'
    unfold interpolatedBlockExpansion
    rw [Finset.sum_filter, Finset.sum_filter,
      ← sum_sitesOfCells_sub hM h' fun y => if enclosingCell y = Y then interpolatedExpansion s T.a T.chainParams.ρA m h y η V else 0]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : enclosingCell y = enclosingCell (y - cellCentre F.depth h') + h' := by
      rw [← hM.enclosingCell_translate h' (y - cellCentre F.depth h'), sub_add_cancel]
    have hc2 : enclosingCell (y - cellCentre F.depth h') = Y ↔ enclosingCell y = Y + h' := by rw [hc, hY]
    simp only [hc2]; split_ifs
    · exact interpolatedExpansion_translate hM hcar hcold hflat (hr.translation_invariant F hLow) y η hη
    · rfl
  · beta_reduce
    rcases (open Classical in Decidable.em (k = 3)) with rfl | hk3
    · rw [if_pos rfl]; exact (top F hF Y V hV).2.2 c X hX
    · rw [if_neg hk3]; have hk2 : k ≤ 2 := by omega
      have nr := (top F hF Y V hV).2.1 k c X hk2 hX
      have lw := (((htrans ε hε) t x h F V hx hr hF hV star).1).lowDeriv Y k c X h1 hk2 hX
      exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans nr)).trans (add_le_add lw le_rfl)

end YangMills.Construction.BlockMeans
