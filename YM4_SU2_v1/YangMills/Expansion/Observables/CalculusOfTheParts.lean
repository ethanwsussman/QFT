import YangMills.Expansion.Bounds.MeanOfAnExpansionIsInvariantProof
import YangMills.Expansion.Contours.NumberOfFourDensitiesProof
import YangMills.Expansion.Observables.ResponseAlongTheFlowProof
namespace YangMills.Construction.ResponseInTheExpansion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.WeightedResponses
def ExpectationsEquivariantAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (f : LocalFamily), T.coupling ≤ x →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    ∀ (F : BlockFrame) (V : F.GaugeField F.top), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
    (∀ (γ : F.Cell → UnitQuaternion) (Y : F.Cell),
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).linearBlockPart Y) (BlockAverages.gaugeTransform γ V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).linearBlockPart Y) V ∧
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).blockIncrement Y) (BlockAverages.gaugeTransform γ V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).blockIncrement Y) V) ∧
    (∀ (γ : F.Cell → UnitQuaternion) (c : F.Site F.top × Fin 4),
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).scoreRemainderAt c) (BlockAverages.gaugeTransform γ V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).scoreRemainderAt c) V) ∧
    (∀ (h Y : F.Cell),
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).linearBlockPart (Y + h)) (translateField h V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).linearBlockPart Y) V ∧
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).blockIncrement (Y + h)) (translateField h V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).blockIncrement Y) V) ∧
    ∀ (h : F.Cell) (c : F.Site F.top × Fin 4),
      (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).scoreRemainderAt (c.1 + h, c.2)) (translateField h V) =
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).scoreRemainderAt c) V
def expectationsEquivariantStatement : Prop :=
  ∀ T : StepParameters, T.IsOrdered → 2 ^ 40 ≤ T.L → 64 ≤ T.n₀ → FramesEquivariantAt T → ExpectationsEquivariantAt T

open Interpolation MeasureTheory
variable {F : BlockFrame}
open Estimates.ExpansionMean RemainderInvariance in
theorem expectationsEquivariantStatement_holds (hCh : chartEquivarianceStatement)
    (hAd : AdjointActionLinearIsometry) (hB : CellEnergyShareInvariant) :
    expectationsEquivariantStatement := fun T hD hL hn₀ hFr t x f hx hf F V hF hV => by
  obtain ⟨hFL, hFt, n, hside, hn⟩ := id hF
  have hs2 := hF.extent_ge (by omega : 2 ≤ T.n₀)
  have hodd : Odd F.blockSide := hFL.symm ▸ hD.odd_L
  obtain ⟨hgauge, hshift, habove⟩ := hFr t x hx F V hF hV
  have hend : segmentEnd false = 1 := rfl; simp only [← interpolatedFrame_segmentEnd, hend] at hgauge hshift
  simp only [← interpolatedField_segmentEnd, ← interpolatedCoords_segmentEnd, hend] at habove
  set Q := coldHalfLawAt T x f
  rw [show T.a = Q.a from rfl, show T.chainParams.ρA = Q.chartRadius from rfl,
    show frameRadius x = Q.mirrorRadius from rfl] at hgauge hshift habove
  have hM : ChartEquivariance F Q.a := hCh F Q.a hodd hs2
  have hρ0 : 0 ≤ T.ballRadius := div_nonneg hD.σ_pos.le (by norm_num)
  have hcold : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < Q.ballRadius) →
      IsSmallCurvature T.σ (interpolatedField 1 Q.a Q.chartRadius Q.mirrorRadius V η) := fun η hη q hq => by
    exact ((habove η fun b => (hη b).le).1 q hq).trans_le (by linarith only [hD.σ_pos])
  have hLow : IsCubicTorusAbove T.L t T.n₀ F :=
    ⟨hFL, hFt, n, hside, le_trans hn (Nat.le_mul_of_pos_right n hD.odd_L.pos)⟩
  have hflat : IsSmallCurvature T.σ (uniformField F F.depth) :=
    YangMills.Construction.ColdStepAtMirrorFrames.uniformField_small hD.σ_pos
  have hChain : IsBlockTorus T.L F := ⟨hFL, n, hn₀.trans hn, hside⟩
  let expansionG (γ : F.Cell → UnitQuaternion) {A : FrameChordBond F → BondVector ≃ₗᵢ[ℝ] BondVector}
    (hA : ∀ b v, toImaginary (A b v) = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1.1))
    (toImaginary v)) := interpolatedExpansion_gauge hM (hgauge γ) hA hcold (g := Q.family) (hf.gauge_invariant F hLow)
  let expansionS (h : F.Cell) :=
    interpolatedExpansion_translate hM (hshift h) hcold hflat (g := Q.family) (hf.translation_invariant F hLow)
  have smallAt : ∀ η : StepVars F, (∀ b, ‖η b‖ ≤ T.ballRadius) → IsAdmissibleChartPoint T.L T.chainParams.σA
    (interpolatedCoords 1 Q.a Q.chartRadius Q.mirrorRadius V η) V := fun η hη => (habove η hη).2
  have zero_ball (b : FrameChordBond F) : ‖(0 : StepVars F) b‖ ≤ T.ballRadius := by simpa using hρ0
  have costG : ∀ (γ : F.Cell → UnitQuaternion) {A : (FrameChordBond F) → BondVector ≃ₗᵢ[ℝ] BondVector}
      (_ : ∀ b v, toImaginary (A b v) = ColdStepAtMirrorFrames.adjointAction (γ (enclosingCell b.1.1)) (toImaginary v)) (Y : F.Cell)
      (η : StepVars F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
      Q.blockCost Y (rotateBonds A η) (BlockAverages.gaugeTransform γ V) = Q.blockCost Y η V := fun γ A hA Y η hη => by
    unfold ColdHalfLaw.blockCost
    refine (hB Q.a T.L T.chainParams (hD.one_le_a) hD.odd_L hL (hD.chain_admissible) F _ _ V hChain
      (smallAt η hη) Y).1 γ fun b hb => ?_
    have := interpolatedCoords_gauge hM (hgauge γ) hA η b.1 b.2 (not_axialTree_of_chord ⟨b, hb⟩)
    exact congrArg (fun u : imaginaryQuaternions => (u : Quaternion ℝ)) this
  have costS (h Y : F.Cell) (η : StepVars F) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
      Q.blockCost (Y + h) (translateVars (chordTranslate hM h) η) (translateField h V) = Q.blockCost Y η V := by
    unfold ColdHalfLaw.blockCost
    refine (hB Q.a T.L T.chainParams (hD.one_le_a) hD.odd_L hL (hD.chain_admissible) F _ _ V hChain
      (smallAt η hη) Y).2 h fun b hb => ?_
    have := interpolatedCoords_shift hM (hshift h) η (b.1 + cellCentre F.depth h) b.2
      (not_axialTree_of_chord ⟨_, ((hM.chordBonds_translate h b).mpr hb)⟩)
    rwa [add_sub_cancel_right] at this
  refine ⟨fun γ Y => ?_, fun γ c => ?_, fun h Y => ⟨?_, ?_⟩, fun h c => ?_⟩
  · choose A hA using fun b : (FrameChordBond F) => hAd (γ (enclosingCell b.1.1))
    refine ⟨?_, ?_⟩ <;> show Q.expectation _ _ = Q.expectation _ _
    · unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
      refine expectation_gauge hM (hgauge γ) hA (expansionG γ hA) fun η _ => ?_
      have hblock := (RemainderInvariance.gauge_termPreserving (x := Q.coupling) (lam := 0)
        (ρ := Q.ballRadius) (p := Q.cutoff) hM (hgauge γ) hA Y).block_eq η
      have haar (b : FrameChordBond F) :=
        interpolatedCoords_gauge hM (hgauge γ) hA η b.1.1 b.1.2 (not_axialTree_of_chord b)
      simp only [interpolatedBlockExponent, haarGapExcess, interpolatedField_gauge hM (hgauge γ) hA,
        hM.norm_contourAverage_gaugeTransform, haarLogRatio, haar, GaugeCovariance.norm_adjointAction,
        sub_left_inj] at hblock
      exact hblock
    · unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
      refine expectation_gauge hM (hgauge γ) hA (expansionG γ hA) fun η hη => ?_
      unfold ColdHalfLaw.blockIncrement
      have e0 := costG γ hA Y 0 zero_ball; rw [rotateBonds_zero] at e0
      rw [costG γ hA Y η fun b => (hη b).le, e0]
  · choose A hA using fun b : (FrameChordBond F) => hAd (γ (enclosingCell b.1.1))
    have score (η : StepVars F) :
        Q.scoreRemainderAt c (rotateBonds A η) (BlockAverages.gaugeTransform γ V) = Q.scoreRemainderAt c η V := by
      unfold ColdHalfLaw.scoreRemainderAt ColdHalfLaw.contourAverageSize
      rw [interpolatedField_gauge hM (hgauge γ) hA, hM.norm_contourAverage_gaugeTransform]
    show Q.expectation _ _ = Q.expectation _ _
    unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
    exact expectation_gauge hM (hgauge γ) hA (expansionG γ hA) fun η _ => score η
  · show Q.expectation _ _ = Q.expectation _ _
    unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
    refine expectation_translate hM (hshift h) (expansionS h) fun η _ => ?_; unfold ColdHalfLaw.linearBlockPart
    refine congrArg (fun z : ℝ => Q.coupling * z) ?_; set e := chordTranslate hM h
    have hcell (b : FrameChordBond F) : enclosingCell (e b).1.1 = enclosingCell b.1.1 + h :=
      hM.enclosingCell_translate h b.1.1
    have happ (b) : translateVars e η (e b) = η b := by simp [translateVars]
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hcell, add_left_inj, happ]; split_ifs
    · exact intervalIntegral.integral_congr fun v _ =>
        chartedSlope_shift hM (interpolatedCoords_shift hM (hshift h) (v • η)) b.1 _
    · rfl
  · show Q.expectation _ _ = Q.expectation _ _
    unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
    refine expectation_translate hM (hshift h) (expansionS h) fun η hη => ?_; unfold ColdHalfLaw.blockIncrement
    have e0 := costS h Y 0 zero_ball; rw [translateVars_zero] at e0
    rw [costS h Y η fun b => (hη b).le, e0]
  · have score (η : StepVars F) : Q.scoreRemainderAt (c.1 + h, c.2) (translateVars (chordTranslate hM h) η)
      (translateField h V) = Q.scoreRemainderAt c η V := by
      unfold ColdHalfLaw.scoreRemainderAt ColdHalfLaw.contourAverageSize
      rw [interpolatedField_shift hM (hshift h), hM.contourAverage_translate]; simp
    show Q.expectation _ _ = Q.expectation _ _
    unfold ColdHalfLaw.expectation ColdHalfLaw.exponent ColdHalfLaw.radialWeight
    exact expectation_translate hM (hshift h) (expansionS h) fun η _ => score η
end YangMills.Construction.ResponseInTheExpansion
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
namespace TermCalculus
open ColdStepAtMirrorFrames FamilyNorms TorusFields TorusLumps BlockAverages
alias torusDecayFactor_eq_weight := _root_.YangMills.Construction.ClusterExpansionOfAStep.ColdStepDensities.torusDecayFactor_eq_weight
theorem derivDecay_mono {L t n₀ : ℕ} {s : ℝ} {g : TopLevelFamily} {e e' : ℕ → ℕ → ℝ}
    (h : DerivDecay L t n₀ s g e) (he : ∀ k m, 1 ≤ k → k ≤ 3 → e k m ≤ e' k m) : DerivDecay L t n₀ s g e' :=
  fun F hF Y V k c X hV h1 h3 hX => (h F hF Y V k c X hV h1 h3 hX).trans (he _ _ h1 h3)
theorem isLocalOnTori_mono {L t n₀ : ℕ} {s : ℝ} {g : TopLevelFamily} {e e' : ℕ → ℝ} (h : IsLocalOnTori L t n₀ s g e)
    (he : ∀ m, e m ≤ e' m) : IsLocalOnTori L t n₀ s g e' := fun F F' hF hF' Y Y' V V' r k b X hV hV' hA hk hb hX =>
    (h F F' hF hF' Y Y' V V' r k b X hV hV' hA hk hb hX).trans (he r)
theorem isCold_trivialField {s : ℝ} (hs : 0 < s) (n : ℕ) : IsCold s (trivialField n) := by apply SharedProofs.trivialField_isCold <;> assumption
theorem gasRate_exp_bound {c : ℝ} (hc : 0 < c / 2) (p : ℝ) :
    ∃ y₀ : ℝ, ∀ x : ℝ, y₀ ≤ x → Real.exp (-(c * x / 2)) ≤ x ^ (-p) := by
  obtain ⟨y₀, hy⟩ := Filter.eventually_atTop.mp
    (LocalChainFloorsAux.eventually_mul_exp_neg_le_rpow_of_radius one_pos hc one_pos 1 p)
  refine ⟨y₀, fun x hx => ?_⟩
  suffices hR : x ^ (1 : ℝ) ≤ 1 * (x + 1) by simpa only [one_mul, div_mul_eq_mul_div] using hy x hx x hR
  rw [Real.rpow_one, one_mul]; exact le_add_of_nonneg_right zero_le_one
end TermCalculus

open WeightedResponses TorusFields TorusLumps TorusBlocks StepSettings RenormalizationStepParameters StepGas StepCosts ShareFamilies
  BlockAverages TermCalculus
namespace GasTermBounds
variable {R : StepSetup} {n : ℕ}
theorem weightNorm_constOneWeight (L t m : ℕ) [NeZero m] : weightNorm L t (constOneWeight m) = 1 := by
  haveI : Nonempty (OrientedPlaquette m) := ⟨⟨(0, 0, 1), show (0 : Fin 4) < 1 by decide⟩⟩
  simp [weightNorm, weightSup, weightLipschitz, constOneWeight, ciSup_const]
def translateBack [NeZero n] (u : TorusSite n) : TorusIsometry := TranslationKernel.translation fun i => (u i).cast
theorem translateBack_mapSite [NeZero n] (u x : TorusSite n) : (translateBack u).mapSite x = x - u := funext fun i => by
  simp [TorusIsometry.mapSite, translateBack, TranslationKernel.translation, sub_eq_add_neg]
theorem translateBack_transports [NeZero n] (u : TorusSite n) (W : TorusField n) :
    (translateBack u).Transports W (TorusFields.translate u W) := by
  simpa only [BlockOffsets.siteOfInt_cast_self] using! TranslationKernel.translation_transports (fun i => (u i).cast) W
theorem blockConstantTerm_add {A : ResponseSetup R} (hA : A.HasControl) (hσ : 0 < R.params.threshold) [NeZero n]
    (hn : R.params.n₀ ≤ n) (Y u : TorusSite n) : blockConstantTerm A n Y = blockConstantTerm A n (Y + u) := by
  classical
  unfold blockConstantTerm; rw [dif_neg (NeZero.ne n), dif_neg (NeZero.ne n)]
  have hnL := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne R.params.side))
  have hg (x : TorusSite (n * R.params.side)) : A.cold (n * R.params.side) x (trivialField _) (constOneWeight _) =
      A.cold (n * R.params.side) 0 (trivialField _) (constOneWeight _) := by
    have h := hA.bounds.cold_carried (n * R.params.side) (hn.trans hnL) (translateBack x) x (trivialField _)
      (trivialField _) (TorusFields.isCold_trivialField_of_pos hσ _) (translateBack_transports x (trivialField _))
    rw [translateBack_mapSite, sub_self] at h; exact h.symm
  simp only [hg, Finset.sum_const, BlockPlaces.card_sitesInBlocks_singleton_eq]
theorem gasTerm_eq {A : ResponseSetup R} [NeZero n] (Y : TorusSite n) :
    gasTerm A n Y = fun V => gasTermAtBlock A (coldCaseGround R V) Y (constOneWeight _) := funext fun V => by
  simp only [gasTerm, dif_neg (NeZero.ne n)]
end GasTermBounds
end YangMills.Construction.ResponseInTheExpansion
end

namespace YangMills.Construction.ResponseInTheExpansion
open scoped Topology
namespace ResponseSubShare
open TorusFields
section Calculus
variable {n k : ℕ}
theorem mixedDeriv_const {d : ℝ} (hk : k ≠ 0) (W : TorusField n) (c : Fin k → TorusBond n)
    (X : Fin k → BlockAverages.imaginaryQuaternions) : mixedDeriv (fun _ => d) W c X = 0 := by
  rw [mixedDeriv, iteratedFDeriv_const_of_ne hk]; rfl
variable [NeZero n] {s : ℝ} {G H : TorusField n → ℝ} {W : TorusField n}
variable (hc : ColdNearStatement) (hW : IsCold s W) (h : ∀ V, IsCold s V → G V = H V)
include hc hW h
theorem perturb_congr_of_isCold (c : Fin k → TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions) :
    (fun t => G (perturb c X t W)) =ᶠ[𝓝 0] fun t => H (perturb c X t W) :=
  (hc n W k c X 0 s (by rwa [perturb_zero])).mono fun _ ht => h _ ht
theorem mixedDeriv_congr_of_isCold (c : Fin k → TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions) :
    mixedDeriv G W c X = mixedDeriv H W c X := by
  unfold mixedDeriv; rw [((perturb_congr_of_isCold hc hW h c X).iteratedFDeriv ℝ k).eq_of_nhds]
theorem contDiffThreeAt_congr_of_isCold (hH : ContDiffThreeAt H W) : ContDiffThreeAt G W :=
  fun k c X => (hH k c X).congr_of_eventuallyEq (perturb_congr_of_isCold hc hW h c X)
end Calculus
section Terms
variable {ℓ : TorusLumps.StepParameters} {e e₃ c e' e₃' c' : ℝ} {g g' : TorusLumps.LocalDensity}
open TermCalculus (weight_pos)
theorem termBounds_of_siteConstant (κ : (n : ℕ) → TorusSite n → ℝ) (hκ : ∀ n [NeZero n],
    ℓ.n₀ ≤ n → ∀ y u : TorusSite n, κ n y = κ n (y + u)) : TermBounds ℓ 0 0 0 fun n y _ => κ n y := by
  refine ⟨⟨fun n _ hn y W hW k cc X => contDiffAt_const, fun _ _ _ _ _ _ _ => rfl, fun n _ hn y u W _ => hκ n hn y u⟩,
    fun n _ hn y W hW k cc X hk1 hk3 hX => ?_,
    fun n n' _ _ hn hn' y y' W W' m h2 h2' cW cW' ag k b X hk hb hu => ?_⟩
  · rw [mixedDeriv_const (by omega : k ≠ 0) W cc X]; simp
  · unfold TorusLumps.centeredFamily TorusLumps.centered; simp [WilsonExpansion.mixedDeriv_zero]
attribute [local irreducible] TorusLumps.StepParameters.weight in
theorem halfDensityBounds_of_termBounds (hc : ColdNearStatement) (hσ : 0 < ℓ.threshold)
    {F G : TorusLumps.LocalDensity} {E η₃ : ℝ} (h : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (W : TorusField n),
    IsCold ℓ.threshold W → F n y W = G n y W) (hG : TermBounds ℓ e e₃ c G) (he : e ≤ 1 / 2 * E)
    (he₃ : e₃ ≤ 1 / 2 * (E / η₃)) (hcc : c ≤ 1 / 2 * E) : WeightedResponses.HalfDensityBounds ℓ E η₃ F := by
  refine ⟨⟨fun n _ hn y W hW => ?_, fun n _ hn y γ W hW => ?_, fun n _ hn y u W hW => ?_⟩,
    fun n _ hn y W hW k cc X hk1 hk3 hX => ?_, fun n n' _ _ hn hn' y y' W W' m h2 h2' cW cW' ag k b X hk hb hu => ?_⟩
  · exact contDiffThreeAt_congr_of_isCold hc hW (h n hn y) (hG.admissible.smooth n hn y W hW)
  · have hg : IsCold ℓ.threshold (_root_.YangMills.Construction.TorusFields.gaugeTransform γ W) := fun x μ ν hμ => by
      simpa only [_root_.YangMills.Construction.TorusFields.curvature_gaugeTransform] using! hW x μ ν hμ
    rw [h n hn y _ hg, h n hn y _ hW, hG.admissible.gauge n hn y γ W hW]
  · rw [h n hn y _ (TopFamilyEvaluations.isCold_translate hW u), h n hn (y + u) _ hW,
      hG.admissible.translation n hn y u W hW]
  · rw [mixedDeriv_congr_of_isCold hc hW (fun V hV => h n hn y V hV)]
    refine (hG.derivDecay n hn y W hW k cc X hk1 hk3 hX).trans ?_
    refine div_le_div_of_nonneg_right ?_ (weight_pos ℓ (supportDiam y cc)).le
    split_ifs <;> assumption
  · have centered_eq : ∀ {p : ℕ} [NeZero p] (hp : ℓ.n₀ ≤ p) (z : TorusSite p) (V : TorusField p),
        IsCold ℓ.threshold V → TorusLumps.centeredFamily F p z V = TorusLumps.centeredFamily G p z V := by
      intro p _ hp z V hV; simp only [TorusLumps.centeredFamily, TorusLumps.centered]
      rw [h p hp z V hV, h p hp z _ (TorusLumps.DensityExpansion.trivialField_isCold hσ p)]
    rw [mixedDeriv_congr_of_isCold hc cW (fun V hV => centered_eq hn y V hV),
      mixedDeriv_congr_of_isCold hc cW' (fun V hV => centered_eq hn' y' V hV)]
    refine (hG.centered_compare n n' hn hn' y y' W W' m h2 h2' cW cW' ag k b X hk hb hu).trans ?_
    exact (div_le_div_of_nonneg_right hcc (weight_pos ℓ m).le : c / ℓ.weight m ≤ 1 / 2 * E / ℓ.weight m)
end Terms
-- Arithmetic
theorem rpow_neg_half_le_two_mul {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (h : x' ≤ 4 * x) :
    x ^ (-(1 / 2) : ℝ) ≤ 2 * x' ^ (-(1 / 2) : ℝ) := by
  rw [FiniteInversePowerSums.rpow_neg_half_eq_inv_sqrt hx, FiniteInversePowerSums.rpow_neg_half_eq_inv_sqrt hx']
  rw [inv_eq_one_div, ← div_eq_mul_inv (2 : ℝ), div_le_div_iff₀ (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hx'),
    one_mul, Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx.le]
-- The same contraction works at the square-root scale and the inverse scale.
theorem termBounds_sum_le_half {C K s s' t η : ℝ} (hs : 0 < s) (ht : t ≤ s) (hr : s ≤ 2 * s')
    (hC : 0 ≤ C) (hK : 32 * C ≤ K) (hk : 0 < K) (hη : 0 < η) (hη1 : η ≤ 1) : C * t +
    C * s + 2⁻¹ ^ 5 * (K * s) + C * t + C * t ≤ 1 / 2 * (K * s') ∧ C * t + C * s + 2⁻¹ ^ 5 * (K * s / η) +
    C * t + C * t ≤ 1 / 2 * (K * s' / η) ∧ C * t + C * s + 2⁻¹ ^ 4 * (K * s) + C * t + C * t ≤ 1 / 2 * (K * s') := by
  have hsmall := mul_le_mul_of_nonneg_left ht hC
  have hsize := mul_le_mul_of_nonneg_right hK hs.le
  have hstep : K * s ≤ 2 * (K * s') := by linarith [mul_le_mul_of_nonneg_left hr hk.le]
  have hdiv := le_div_self (mul_pos hk hs).le hη hη1
  have hnext := div_le_div_of_nonneg_right hstep hη.le; rw [mul_div_assoc (2 : ℝ)] at hnext
  rw [show (2⁻¹ : ℝ) ^ 5 = 1 / 32 by norm_num, show (2⁻¹ : ℝ) ^ 4 = 1 / 16 by norm_num]
  have hpos := mul_pos hk hs
  exact ⟨by linarith, by linarith, by linarith⟩
end ResponseSubShare

open ColdStepAtMirrorFrames BlockAverages TorusLumps RenormalizationStepParameters StepSettings WeightedResponses TermCalculus
namespace SmoothTermsBounds
variable {ℓ : TorusLumps.StepParameters} {T' : ColdStepAtMirrorFrames.StepParameters}
structure ParametersMatch (ℓ : TorusLumps.StepParameters) (T' : ColdStepAtMirrorFrames.StepParameters) : Prop where
  side : ℓ.side = T'.L
  n₀ : ℓ.n₀ = T'.n₀
  threshold : ℓ.threshold = T'.σ
  rate : ℓ.rt = T'.κ
private noncomputable def lawMean (K : ColdHalfLaw → FramedFamily) (Q : ColdHalfLaw) : TopLevelFamily :=
  fun F Y => Q.expectationOf (K Q F Y)
theorem cellBond_add {F : BlockFrame} (Y h : F.Cell) (i : Fin 4) (back : Bool) :
    cellBond (Y + h) i back = ((cellBond Y i back).1 + h, (cellBond Y i back).2) := by
  cases back
  · rfl
  · simp only [cellBond, if_true]; congr 1; abel
private theorem termBounds_of_lawFamily (hA : TorusLumps.TopFamilyOnTori) (hF : ℓ.Admissible)
    (hT : ParametersMatch ℓ T') {t : ℕ} {x h : ℝ} {f : LocalFamily} {Q : ColdHalfLaw}
    (hQ : coldHalfLawAt T' x f = Q) (K : ColdHalfLaw → FramedFamily)
    (hd : ExpectationDecays T' t x f h (K (coldHalfLawAt T' x f)))
    (hl : ExpectationIsLocal T' t x f h (K (coldHalfLawAt T' x f))) (hB : 0 ≤ T'.CE * h)
    (hg : ∀ (F : BlockFrame) (Y : F.Cell) (V : F.GaugeField F.top) (γ : F.Cell → UnitQuaternion),
      IsCubicTopTorus T'.L t T'.n₀ F → IsSmallCurvature (5 / 4 * T'.σ) V →
      lawMean K (coldHalfLawAt T' x f) F Y (BlockAverages.gaugeTransform γ V) = lawMean K (coldHalfLawAt T' x f) F Y V)
    (hc : ∀ (F : BlockFrame) (Y h' : F.Cell) (V : F.GaugeField F.top), IsCubicTopTorus T'.L t T'.n₀ F →
      IsSmallCurvature (5 / 4 * T'.σ) V →
      lawMean K (coldHalfLawAt T' x f) F (Y + h') (translateField h' V) = lawMean K (coldHalfLawAt T' x f) F Y V) :
    TermBounds ℓ (weightGrowthSup ℓ.rt ℓ.n₁ * (T'.CE * h)) (weightGrowthSup ℓ.rt ℓ.n₁ * (T'.CE * h))
      (2 * (weightGrowthSup ℓ.rt ℓ.n₁ * (T'.CE * h))) (densityOfTopFamily ℓ.side t (lawMean K Q)) := by
  subst hQ; have hσ := hF.σ_pos
  have hrt := hF.rt_pos; rw [hT.rate] at hrt
  have hs : ℓ.threshold ≤ 5 / 4 * T'.σ := by rw [hT.threshold] at hσ ⊢; linarith
  have hs' : ℓ.threshold ≤ 9 / 8 * T'.σ := by rw [hT.threshold] at hσ ⊢; linarith
  obtain ⟨p, d, -, -, -⟩ := hA ℓ hF t _ (lawMean K (coldHalfLawAt T' x f)) hs
  obtain ⟨-, -, c, -, -⟩ := hA ℓ hF t _ (lawMean K (coldHalfLawAt T' x f)) hs'
  refine DensityExpansion.termBounds_of_plain hF (p ?_) (d (fun _ m => T'.CE * h * Real.exp (-(T'.κ / 2 ^ 5 * m))) ?_)
    (c (fun q => T'.CE * h * Real.exp (-(2 * T'.decayRate * q))) ?_) (fun _ => mul_nonneg hB (Real.exp_pos _).le)
    (DensityExpansion.mul_exp_bound hF hB (κ := T'.κ / 2 ^ 5) ?_)
    (DensityExpansion.mul_exp_bound hF hB (κ := 2 * T'.decayRate) ?_)
  · rw [hT.side, hT.n₀]
    exact ⟨fun F hF Y V hV => (hd F Y V hF hV).1, fun F hF Y V γ hV => hg F Y V γ hF hV,
      fun F hF Y h' V hV => hc F Y h' V hF hV⟩
  · rw [hT.side, hT.n₀]; exact fun F hF Y V k c X hV => (hd F Y V hF hV).2 k c X
  · rw [hT.side, hT.n₀]
    exact fun F F' hF hF' Y Y' V V' r k b X hV hV' => hl F F' Y Y' V V' r k b X hF hF' hV hV'
  · rw [hT.rate]; linarith
  · rw [hT.rate]; exact le_rfl
attribute [local irreducible] TorusLumps.StepParameters.weight in
theorem termBounds_of_frameFamily (hA : TorusLumps.TopFamilyOnTori) (hF : ℓ.Admissible) (hn : ℓ.n₁ =
    (ℓ.side : ℝ) ^ (1 / 640 : ℝ)) (hT : ParametersMatch ℓ T') {t : ℕ} {ε : ℝ} {g : TopLevelFamily} (hε : 0 ≤ ε)
    (hd : IsLocalDensity T'.L t T'.n₀ (9 / 8 * T'.σ) g) (hdec : DerivDecay T'.L t T'.n₀ (9 / 8 * T'.σ) g fun _ m =>
    ε / torusDecayFactor T'.L T'.decayRate m) (hloc : IsLocalOnTori T'.L t T'.n₀ (9 / 8 * T'.σ) g fun r =>
    ε / torusDecayFactor T'.L T'.decayRate r) : TermBounds ℓ ε ε (2 * ε) (densityOfTopFamily ℓ.side t g) := by
  have hσ := hF.σ_pos
  have hs : ℓ.threshold ≤ 9 / 8 * T'.σ := by rw [hT.threshold] at hσ ⊢; linarith
  obtain ⟨p, d, c, -, -⟩ := hA ℓ hF t (9 / 8 * T'.σ) g hs
  have hw (m : ℕ) : torusDecayFactor T'.L T'.decayRate m = ℓ.weight m := by
    have := torusDecayFactor_eq_weight hn m; rwa [hT.side, hT.rate] at this
  rw [← hT.side, ← hT.n₀] at hd
  simp only [hw] at hdec hloc; rw [← hT.side, ← hT.n₀] at hdec hloc
  exact DensityExpansion.termBounds_of_plain hF (p hd) (d _ hdec) (c _ hloc)
    (fun m => div_nonneg hε (weight_pos ℓ m).le) (fun _ => le_rfl) (fun _ => le_rfl)
private theorem scaled_bounds {g : LocalDensity} {e d b M : ℝ} (h : TermBounds ℓ e e d g)
    (he : e ≤ d) (hM : |b| * d ≤ M) : TermBounds ℓ M M M (scaledDensity b g) := by
  have h' := (mul_le_mul_of_nonneg_left he (abs_nonneg b)).trans hM
  exact termBounds_mono h' h' hM (termBounds_scaled_abs h)
theorem termBounds_sum_eight {e d : ℝ} (P : Fin 4 → Bool → LocalDensity) (h : ∀ i b, TermBounds ℓ e e d (P i b)) :
    TermBounds ℓ (8 * e) (8 * e) (8 * d) (fun n y W => ∑ i, ∑ b, P i b n y W) := by
  have a (i) := termBounds_add (h i true) (h i false)
  have s := termBounds_add (termBounds_add (termBounds_add (a 0) (a 1)) (a 2)) (a 3)
  simp only [Fin.sum_univ_four, Fintype.sum_bool]
  exact termBounds_mono (le_of_eq (by ring)) (le_of_eq (by ring)) (le_of_eq (by ring)) s
end SmoothTermsBounds
open SmoothTermsBounds in
theorem smoothTermsBoundsStatement_holds (hRB : ColdExpansionRegular) (hA : TorusLumps.TopFamilyOnTori)
    (hMv : expectationsEquivariantStatement) : smoothTermsBoundsStatement := by
  rintro T hD ⟨c', nss', hTies', hAll'⟩ ⟨c, nss, hTies, hAll⟩; have hδ := hD.δc_pos
  obtain ⟨y₁, hy₁⟩ := Filter.eventually_atTop.mp
    (eventually_mul_exp_neg_frameRadius_le_rpow (4 * T.Ct) (3 / 2) (show 0 < T.δc / 8 by positivity))
  have hG0 : 0 ≤ weightGrowthSup T.rt T.n₁ := ClusterExpansionOfAStep.weightGrowthSup_nonneg _ _
  have hCE0 := hD.CE_pos; have ha0 : 0 < T.coupling := lt_of_lt_of_le one_pos hD.a_ge
  refine ⟨1 + 4 * weightGrowthSup T.rt T.n₁ * T.CE + 16 * T.coupling * weightGrowthSup T.rt T.n₁ * T.CE,
    max (max T.floorMin T.yC) y₁, by positivity, fun y hy R A hR hal => ?_⟩
  set C : ℝ := 1 + 4 * weightGrowthSup T.rt T.n₁ * T.CE + 16 * T.coupling * weightGrowthSup T.rt T.n₁ * T.CE with hC
  obtain ⟨⟨hy₀, hyC⟩, hyP⟩ := (max_le_iff.mp hy).imp max_le_iff.mp id
  have hℓ := hR.params_eq; have hF : R.params.Admissible := hℓ ▸ hD.fits y hy₀
  have hx : y ≤ R.coupling := hR.le_coupling; have hx1 : 1 ≤ R.coupling := hD.yC_ge.trans (hyC.trans hx)
  have hx0 : 0 < R.coupling := lt_of_lt_of_le one_pos hx1
  have hn₁ : R.params.n₁ = (R.params.side : ℝ) ^ (1 / 640 : ℝ) := by rw [hℓ]; rfl
  have hGe : weightGrowthSup R.params.rt R.params.n₁ = weightGrowthSup T.rt T.n₁ := by rw [hℓ]; rfl
  have expansionF := hRB R.params R.depth R.coupling R.functional R.density hF hn₁ hR.isStep.1.1
  rw [hℓ] at expansionF
  have hTd : ParametersMatch R.params (T.stepParamsAt c nss y) :=
    ⟨by rw [hℓ]; rfl, by rw [hℓ]; rfl, by rw [hℓ]; rfl, by rw [hℓ]; rfl⟩
  have hρA : c.ρA = T.ρA := hTies.2.2.1; have hρA' : c'.ρA = T.ρA := hTies'.2.2.1
  have hδ₂ : c'.δ₂ = T.δc := hTies'.2.2.2.2.2.2.1
  have hQ : coldHalfLawAt (T.stepParamsAt c nss y) R.coupling (localFamilyOfDensity R.density) = coldHalfLawOf R := by
    rw [coldHalfLawOf, StepSetup.ballRadius, hℓ, hR.anchorRadius_eq, hR.barrierFn_eq, ← hρA]; rfl
  set St := T.stepParamsAt c nss y with hSt; have H := hAll y hyC
  have hDraw : St.IsOrdered := ⟨hD.a_ge, hD.L_odd, hTies.2.2.2.2.2.2.2, hD.rt_pos, hD.η₃_pos, hD.η₃_le, hD.σ_pos, hD.cut,
    (by have := (hD.fits y hy₀).E_pos; have hB := hD.B_ge; show (1 : ℝ) ≤ 4 * T.B; linarith)⟩
  have hL40 : 2 ^ 40 ≤ St.L := hD.L_ge; have hn64 : 64 ≤ St.n₀ := le_trans (by norm_num) hD.n₀_ge
  have hcar := hMv St hDraw hL40 hn64 H.equivariance R.depth R.coupling (localFamilyOfDensity R.density) hx expansionF
  obtain ⟨m1, m2, m3, m4, m5⟩ := H.smoothIncrements R.depth R.coupling (localFamilyOfDensity R.density) hx expansionF
  have hxh0 : 0 ≤ R.coupling ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
  have hxt0 : 0 < R.coupling ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hal0 : |A.coeff| / R.coupling ≤ 2 / R.coupling := div_le_div_of_nonneg_right hal hx0.le
  have hbs : |A.coeff / R.coupling| = |A.coeff| / R.coupling := by rw [abs_div, abs_of_pos hx0]
  have hce : 0 ≤ 4 * weightGrowthSup T.rt T.n₁ * T.CE := by positivity
  have htail : 0 ≤ 16 * T.coupling * weightGrowthSup T.rt T.n₁ * T.CE := by positivity
  have hCge : 1 ≤ C := by rw [hC]; linarith only [hce, htail]
  have hC1 : 4 * weightGrowthSup T.rt T.n₁ * T.CE ≤ C := by rw [hC]; linarith only [htail]
  have hC3 : 16 * T.coupling * weightGrowthSup T.rt T.n₁ * T.CE ≤ C := by rw [hC]; linarith only [hce]
  have Ps := termBounds_of_lawFamily hA hF hTd hQ (fun Q _ Y => Q.linearBlockPart Y)
    m3 m4 (mul_nonneg hCE0.le zero_le_one) (fun F Y V γ hF hV => ((hcar F V hF hV).1 γ Y).1)
    (fun F Y h' V hF hV => ((hcar F V hF hV).2.2.1 h' Y).1)
  have Pm := termBounds_of_lawFamily hA hF hTd hQ (fun Q _ Y => Q.blockIncrement Y) m1 m2 (mul_nonneg hCE0.le hxh0)
    (fun F Y V γ hF hV => ((hcar F V hF hV).1 γ Y).2) (fun F Y h' V hF hV => ((hcar F V hF hV).2.2.1 h' Y).2)
  rw [hGe] at Ps Pm
  have Pt : ∀ (i : Fin 4) (back : Bool), TermBounds R.params (weightGrowthSup T.rt T.n₁ * T.CE)
      (weightGrowthSup T.rt T.n₁ * T.CE) (2 * (weightGrowthSup T.rt T.n₁ * T.CE))
      (densityOfTopFamily R.params.side R.depth fun _ Y V =>
        (coldHalfLawOf R).expectationOf ((coldHalfLawOf R).scoreRemainderAt (cellBond Y i back)) V) := fun i back => by
    have mv := m5 i back
    have PB := termBounds_of_lawFamily hA hF hTd hQ (fun Q _ Y => Q.scoreRemainderAt (cellBond Y i back))
      mv.1 mv.2 (mul_nonneg hCE0.le zero_le_one) (fun F Y V γ hF' hV => (hcar F V hF' hV).2.1 γ _)
      (fun F Y h' V hF' hV => by
        simp only [lawMean, cellBond_add]
        exact (hcar F V hF' hV).2.2.2 h' _)
    rwa [hGe, mul_one] at PB
  have hx2 : (R.coupling ^ 2)⁻¹ ≤ R.coupling ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hx0.le]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have haR : R.params.coupling = T.coupling := by rw [hℓ]; rfl
  have hbT : |-(R.params.coupling / 2 * A.coeff * (R.coupling ^ 2)⁻¹)| ≤ T.coupling * R.coupling ^ (-(3 / 2) : ℝ) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by rw [haR]; positivity : 0 < R.params.coupling / 2),
      abs_of_pos (by positivity : 0 < (R.coupling ^ 2)⁻¹), haR]
    have h1 : T.coupling / 2 * |A.coeff| ≤ T.coupling :=
      (mul_le_mul_of_nonneg_left hal (half_pos ha0).le).trans_eq (div_mul_cancel₀ _ two_ne_zero)
    exact mul_le_mul h1 hx2 (by positivity) ha0.le
  have Ptails : TermBounds R.params (C * R.coupling ^ (-(3 / 2) : ℝ)) (C * R.coupling ^ (-(3 / 2) : ℝ))
      (C * R.coupling ^ (-(3 / 2) : ℝ)) (scoreTailTerm A) := by
    have hE0 : 0 ≤ weightGrowthSup T.rt T.n₁ * T.CE := by positivity
    refine scaled_bounds (b := -(R.params.coupling / 2 * A.coeff * (R.coupling ^ 2)⁻¹))
      (termBounds_sum_eight _ Pt) (by linarith only [hE0]) ?_
    refine (mul_le_mul_of_nonneg_right hbT (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hC3 hxt0.le)
  have hTd' : ParametersMatch R.params (T.stepParamsAt c' nss' y) :=
    ⟨by rw [hℓ]; rfl, by rw [hℓ]; rfl, by rw [hℓ]; rfl, by rw [hℓ]; rfl⟩
  have Dn := hAll' y hyC R.depth R.coupling hx (localFamilyOfDensity R.density) expansionF
  have eτ : blockFrameExcess R = (T.stepParamsAt c' nss' y).frameFamily R.coupling := funext fun F => funext fun Y => funext fun V => by
    show frameDensity false R.params.coupling R.anchorRadius R.coupling R.frameReach Y V =
      frameDensity false T.coupling c'.ρA R.coupling (frameRadius R.coupling) Y V
    rw [haR, hR.anchorRadius_eq, hρA']; rfl
  have hCt := hD.Ct_pos
  set Eτ : ℝ := Real.exp (-(T.δc / 8 * frameRadius R.coupling)) with hEτ; have hE0 : 0 < Eτ := Real.exp_pos _
  have Pf : TermBounds R.params (T.Ct * R.coupling * Eτ) (T.Ct * R.coupling * Eτ) (2 * (T.Ct * R.coupling * Eτ))
      (densityOfTopFamily R.params.side R.depth (blockFrameExcess R)) := by
    rw [eτ, hEτ, ← hδ₂]
    exact termBounds_of_frameFamily hA hF hn₁ hTd' (by positivity) Dn.localDensity_τ Dn.derivDecay_τ Dn.localOnTori_τ
  have hPs : 0 ≤ weightGrowthSup T.rt T.n₁ * (St.CE * 1) := mul_nonneg hG0 (mul_nonneg hCE0.le zero_le_one)
  refine ⟨scaled_bounds (b := -(A.coeff / R.coupling)) Pf ?_ ?_,
    scaled_bounds (b := A.coeff / R.coupling) Ps ?_ ?_, scaled_bounds (b := A.coeff) Pm ?_ ?_, Ptails⟩
  · exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [abs_neg, hbs]; refine (mul_le_mul_of_nonneg_right hal0 (by positivity)).trans ?_
    calc _ = 4 * T.Ct * Eτ := by field_simp; ring
      _ ≤ _ := (hy₁ R.coupling (hyP.trans hx)).trans (le_mul_of_one_le_left hxt0.le hCge)
  · exact le_mul_of_one_le_left hPs (by norm_num)
  · refine hbs.symm ▸ (mul_le_mul_of_nonneg_right hal0 (mul_nonneg zero_le_two hPs)).trans ?_
    change 2 / R.coupling * (2 * (weightGrowthSup T.rt T.n₁ * (T.CE * 1))) ≤ _
    exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hC1 hx0.le)
  · exact le_mul_of_one_le_left (mul_nonneg hG0 (mul_nonneg hCE0.le hxh0)) (by norm_num)
  · refine (mul_le_mul_of_nonneg_right hal (mul_nonneg (by norm_num)
      (mul_nonneg hG0 (mul_nonneg hCE0.le hxh0)))).trans ?_
    change 2 * (2 * (weightGrowthSup T.rt T.n₁ * (T.CE * R.coupling ^ (-(1 / 2) : ℝ)))) ≤ _
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hC1 hxh0)
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction
open ColdStepAtMirrorFrames FamilyNorms BlockMeans Estimates TorusLumps TorusFields RenormalizationStepParameters StepSettings
  BlockAverages WeightedResponses
namespace ResponseInTheExpansion
open TermCalculus
attribute [local irreducible] TorusLumps.StepParameters.weight in
theorem meanOfFamilyAtStepStatement_holds (hL : LimitFormVanishesOnLinearPotentials)
    (hA : TorusLumps.TopFamilyOnTori) : meanOfFamilyAtStepStatement := by
  rintro T hD ⟨c, nss, hTies, hAll⟩
  refine ⟨T.CE, max (max T.floorMin T.yC) ((2 ^ 6 * T.CE * weightGrowthSup T.rt T.n₁ + 1) ^ 2), hD.CE_pos.le,
    fun y hy R hR ε h hε hh => ?_⟩
  obtain ⟨⟨hy₀, hyC⟩, hyS⟩ := (max_le_iff.mp hy).imp max_le_iff.mp id
  have hF : (T.stepParameters y).Admissible := hD.fits y hy₀
  have hn₁ : (T.stepParameters y).n₁ = ((T.stepParameters y).side : ℝ) ^ (1 / 640 : ℝ) := rfl
  have expansionF := coldExpansionRegular_of_limitForm hL R.params R.depth R.coupling R.functional R.density (hR.params_eq ▸ hF)
    (by rw [hR.params_eq]; rfl) hR.isStep.1.1
  rw [hR.params_eq] at expansionF
  have hx : y ≤ R.coupling := hR.le_coupling
  have hxpos : 0 < R.coupling := lt_of_lt_of_le (lt_of_lt_of_le one_pos hD.yC_ge) (hyC.trans hx)
  rw [hR.params_eq] at hh ⊢
  have expansionS := regularFamily_of_limitForm hL R.depth (ε := ε) (ε₃ := ε / T.η₃)
    (f := h) hF hn₁ ⟨⟨hh.smooth, hh.gauge, hh.translation⟩, hh.decay, hh.local_density⟩ hh.no_curvature_term
  have M := (hAll y hyC).conditionalMean R.depth R.coupling (localFamilyOfDensity R.density)
    (localFamilyOfDensity h) ε hx hε expansionF expansionS
  let g := conditionalExpansionMean false T.coupling c.ρA (T.threshold / 64) R.coupling (frameRadius R.coupling)
    T.cutoff (localFamilyOfDensity R.density) (localFamilyOfDensity h)
  have hmean : blockConditionalMean R h = g := by
    unfold g; rw [show c.ρA = T.ρA from hTies.2.2.1]
    rw [blockConditionalMean, hR.coupling_eq, hR.anchorRadius_eq, hR.step_ballRadius_eq, hR.barrierFn_eq]; rfl
  have hCE0 : 0 < T.CE := hD.CE_pos; have hroot := Real.le_sqrt_of_sq_le (hyS.trans hx)
  have hB : T.CE * ε * R.coupling ^ (-(1 / 2 : ℝ)) * weightGrowthSup T.rt T.n₁ ≤ 2⁻¹ ^ 6 * ε := by
    rw [FiniteInversePowerSums.rpow_neg_half_eq_inv_sqrt hxpos]
    have h1 : T.CE * weightGrowthSup T.rt T.n₁ * (Real.sqrt R.coupling)⁻¹ ≤ 2⁻¹ ^ 6 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hxpos)]; nlinarith
    calc T.CE * ε * (Real.sqrt R.coupling)⁻¹ * weightGrowthSup T.rt T.n₁ =
          ε * (T.CE * weightGrowthSup T.rt T.n₁ * (Real.sqrt R.coupling)⁻¹) := by ring
      _ ≤ ε * 2⁻¹ ^ 6 := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 2⁻¹ ^ 6 * ε := mul_comm _ _
  have hEη : ε ≤ ε / T.η₃ := (le_div_iff₀ hD.η₃_pos).mpr (by nlinarith [hD.η₃_le])
  let ℓ := T.stepParameters y
  change MeanBounds ℓ.threshold R.coupling ℓ.rt (ℓ.rt / 2 ^ 10) ε (ε / T.η₃) T.CE ℓ.side R.depth ℓ.n₀ g at M
  rw [hmean]
  obtain ⟨p, d, -, -, -⟩ := hA ℓ hF R.depth (5 / 4 * ℓ.threshold) g (by linarith only [hF.σ_pos])
  obtain ⟨-, -, -, l, -⟩ := hA ℓ hF R.depth (9 / 8 * ℓ.threshold) g (by linarith only [hF.σ_pos])
  refine ⟨⟨p M.density, d _ (derivDecay_mono M.decay fun k m _ _ => ?_),
    l _ (isLocalOnTori_mono M.locality fun m => ?_)⟩, ?_⟩
  · rw [torusDecayFactor_eq_weight hn₁]; have hw := weight_pos ℓ m
    have h1 : T.CE * ε * R.coupling ^ (-(1 / 2 : ℝ)) * Real.exp (-(ℓ.rt / 2 ^ 6 * m)) ≤ 2⁻¹ ^ 6 * ε / ℓ.weight m := by
      have hB0 : 0 ≤ T.CE * ε * R.coupling ^ (-(1 / 2 : ℝ)) := by positivity
      refine (DensityExpansion.mul_exp_bound hF hB0 (κ := ℓ.rt / 2 ^ 6) ?_ m).trans ?_
      · linarith only [hF.rt_pos]
      · exact div_le_div_of_nonneg_right ((mul_comm _ _).le.trans hB) hw.le
    have h2 : ε ≤ (if k = 3 then ε / T.η₃ else ε) := by
      split_ifs
      · exact hEη
      · exact le_rfl
    refine (add_le_add le_rfl (h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by positivity)) hw.le))).trans (le_of_eq ?_)
    split_ifs <;> · rw [← add_div]; congr 1; ring
  · rw [torusDecayFactor_eq_weight hn₁]
  obtain ⟨hL, hb⟩ := ClusterExpansionOfAStep.ColdStepDensities.flatLimit_on_tori hA hF R.depth M.flat_form
  obtain ⟨v, hv, hvb⟩ := hb quaternionI 0 1 _root_.YangMills.Construction.FamilyNorms.norm_quaternionI (by decide)
  exact ⟨v, ⟨hL, hv⟩, hvb⟩
end ResponseInTheExpansion
end YangMills.Construction
