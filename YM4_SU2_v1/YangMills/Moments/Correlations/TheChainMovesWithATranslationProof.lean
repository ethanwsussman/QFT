import YangMills.Flow.Towers.TranslationsCarryTheWeightOfADraw
import YangMills.Moments.FreeEnergy.TranslationsCarryTheBasesAtEverySide
import YangMills.Moments.Observables.LawOfTheDrawsBelowProof
section
namespace YangMills.Construction.MomentLaw
open MeasureTheory
variable {ℓ : TorusLumps.StepParameters}
noncomputable def translateSample : (s n : ℕ) → [NeZero n] → (Fin 4 → ℤ) →
    WeightedResponses.MarkedSample ℓ s n → WeightedResponses.MarkedSample ℓ s n
  | 0, _, _, v, W => TorusFields.translate (TorusFields.siteOfInt v) W
  | s + 1, n, _, v, u =>
    (translateSample s (n * ℓ.side) (fun i => (ℓ.side : ℤ) * v i) u.1, CellWindows.translateOutcome v u.2)
end YangMills.Construction.MomentLaw
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction.MomentLaw.LimitScoreMeans
open MeasureTheory Filter
open TorusFields TorusLumps StepCosts StepSettings WeightedResponses ChainNoise MomentMethod LevelTestFunctions
  TopLevelSites TorusContours BaseTranslations ResponseInTheExpansion LumpContours RenormalizationStepParameters
open ClusterExpansionOfAStep.TranslationInvariance (scaleCoords blockSite_add torusSiteInFrame_add_scale
  toTorusSite_add_coarse)
theorem baseChoice_translate {ℓ : StepParameters} {n : ℕ} [NeZero n] (v : Fin 4 → ℤ)
    (o : TorusSite n → BlockOffset ℓ.side) : baseChoiceOfOffsets (ℓ := ℓ) (fun y => o (y + siteOfInt v)) =
      translateBases v (baseChoiceOfOffsets o) := funext fun y => by
  unfold translateBases baseChoiceOfOffsets; apply eq_sub_of_add_eq
  rw [toTorusSite_add_coarse (ℓ := ℓ), blockSite_add]; exact (torusSiteInFrame_add_scale (ℓ := ℓ) v _).symm
theorem _root_.YangMills.SharedProofs.stepOutcome_field_translate {ℓ : StepParameters}
    (rule : NoiseRule ℓ) (T : StageTower ℓ) (hr : rule.IsAdmissible T)
    (s n : ℕ) [NeZero n] (v : Fin 4 → ℤ) (W : TorusField (n * ℓ.side)) (U : StepNoise ℓ n) :
    (rule.stepOutcome T s n (TorusFields.translate (siteOfInt (scaleCoords ℓ.side v)) W)
        (fun y => U.1 (y + siteOfInt v), fun c => U.2.1 (c.1 + siteOfInt v, c.2),
          fun b => U.2.2 (b.1 + siteOfInt (scaleCoords ℓ.side v), b.2))).2.1 =
      TorusFields.translate (siteOfInt v) (rule.stepOutcome T s n W U).2.1 := funext fun y => funext fun i => by
  simp only [NoiseRule.stepOutcome, TorusFields.translate]
  have ho : (fun y => rule.base s n (TorusFields.translate (siteOfInt (scaleCoords ℓ.side v)) W) y
      (U.1 (y + siteOfInt v))) = fun y => (fun y => rule.base s n W y (U.1 y)) (y + siteOfInt v) :=
    funext fun y => hr.base_translate s n W v y _
  exact ho.symm ▸ hr.value_translate s n W (fun y => rule.base s n W y (U.1 y)) v (y, i) _
end YangMills.Construction.MomentLaw.LimitScoreMeans
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps StepSettings StepCosts RenormalizationStepParameters StepReturn StepMarks ColdChain BaseTranslations
  BlockAverages LumpContours TopLevelSites TorusContours HullTrees ChainNoise WeightedResponses ResponseInTheExpansion
  ClusterExpansionOfAStep StepFrames
open CellWindows (translateOutcome)
open ClusterExpansionOfAStep.TranslationInvariance (scaleCoords torusHotSites_translate thickening_translateSet
  mem_translateBonds markedBonds_translateSet bondMark_translate)
namespace ChainTranslation
alias stepOutcome_field_translate := _root_.YangMills.SharedProofs.stepOutcome_field_translate
-- Scale Flow
theorem isBlockTorusSide_of_level {Tb : ParameterAssignment} {y g β : ℝ} {K m : ℕ}
    {T : StageTower (Tb.stepParameters y)} {u n : ℕ} (hD : Tb.Admissible) (hlev : HullChainAtLevel Tb y g β K m T u n) :
    IsBlockTorusSide (Tb.stepParameters y) n := by
  obtain ⟨-, -, -, hblock, -⟩ := hlev.dimensions hD; exact hblock
-- Draws
variable {ℓ : StepParameters}
private theorem topField_translateSample (s n : ℕ) [NeZero n] (v : Fin 4 → ℤ) (u : MarkedSample ℓ s n) :
    topField ℓ s n (translateSample s n v u) = TorusFields.translate (siteOfInt v) (topField ℓ s n u) := by
  cases s <;> rfl
private theorem stepOutcome_translate (hfit : ℓ.Admissible) (rule : NoiseRule ℓ) (T : StageTower ℓ)
    (hr : rule.IsAdmissible T) (s n : ℕ) [NeZero n] (hB : IsBlockTorusSide ℓ n) (w : Fin 4 → ℤ)
    (hfr : ∀ V : TorusField n, ∀ c ∈ markedBonds (T.stage s).toStepSetup (hotCoreSites (T.stage s).toStepSetup V),
      frameCoord ℓ (T.stage s).anchorRadius (T.stage s).depth (T.stage s).toStepSetup.frameReach
        (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) V)
        (c.1 - siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w)), c.2) =
      frameCoord ℓ (T.stage s).anchorRadius (T.stage s).depth (T.stage s).toStepSetup.frameReach V c)
    (W : TorusField (n * ℓ.side)) (U : StepNoise ℓ n) :
    rule.stepOutcome T s n (TorusFields.translate (siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w))) W)
        (fun y => U.1 (y + siteOfInt (scaleCoords ℓ.side w)),
          fun c => U.2.1 (c.1 + siteOfInt (scaleCoords ℓ.side w), c.2),
          fun b => U.2.2 (b.1 + siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w)), b.2)) =
      translateOutcome (scaleCoords ℓ.side w) (rule.stepOutcome T s n W U) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show baseChoiceOfOffsets (fun y => rule.base s n
        (TorusFields.translate (siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w))) W) y
        (U.1 (y + siteOfInt (scaleCoords ℓ.side w)))) =
      translateBases (scaleCoords ℓ.side w) (baseChoiceOfOffsets fun y => rule.base s n W y (U.1 y))
    rw [← LimitScoreMeans.baseChoice_translate]; congr 1
    exact funext fun y => hr.base_translate s n W (scaleCoords ℓ.side w) y _
  · exact stepOutcome_field_translate rule T hr s n (scaleCoords ℓ.side w) W U
  · refine Finset.ext fun c => ?_; obtain ⟨x, i⟩ := c
    refine Iff.trans ?_ (mem_translateBonds (a := siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w)))
      (B := (rule.stepOutcome T s n W U).2.2) (c := (x, i))).symm
    classical
    have hn2 : 2 ≤ n := (by norm_num : 2 ≤ 4096).trans (hfit.n₀_ge.trans hB.coarse_floor)
    rw [mem_stepOutcome_bad_iff, mem_stepOutcome_bad_iff,
      stepOutcome_field_translate rule T hr s n (scaleCoords ℓ.side w) W U]
    generalize hV : (rule.stepOutcome T s n W U).2.1 = V
    have hhull : hotCoreSites (T.stage s).toStepSetup (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) V) =
        translateSet (siteOfInt (scaleCoords ℓ.side w)) (hotCoreSites (T.stage s).toStepSetup V) := by
      show thickening _ (torusHotSites ℓ (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) V)) =
        translateSet _ (thickening _ (torusHotSites ℓ V))
      rw [torusHotSites_translate hfit hB.1, thickening_translateSet]
    rw [hhull, markedBonds_translateSet (R := (T.stage s).toStepSetup) hfit.L_odd hn2, mem_translateBonds]
    refine and_congr_right fun hc => ?_
    have h := hfr V (x + siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w)), i) hc
    simp only [add_sub_cancel_right] at h
    rw [bondMark_translate (R := (T.stage s).toStepSetup) hfit.L_odd hn2 (scaleCoords ℓ.side w) V W x i h]
end ChainTranslation
open ChainTranslation in
theorem chainTranslationStatement_holds (hF : FrameCovariance) :
  HullTrees.EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullTrees.HullChainAtLevel Tb y g β K m T u n → ∀ w : Fin 4 → ℤ,
      ∀ rule : ChainNoise.NoiseRule (Tb.stepParameters y), rule.IsAdmissible T →
        ∀ p : TorusFields.TorusField (WeightedResponses.fineSide (Tb.stepParameters y).side u n) ×
            ChainNoise.ChainNoise (Tb.stepParameters y) u n,
          rule.chain T u n (ChainNoise.pairTranslate (Tb.stepParameters y) u n
                (fun i => ((Tb.stepParameters y).side : ℤ) * w i) p).1
              (ChainNoise.pairTranslate (Tb.stepParameters y) u n
                (fun i => ((Tb.stepParameters y).side : ℤ) * w i) p).2 =
            translateSample u n (fun i => ((Tb.stepParameters y).side : ℤ) * w i)
              (rule.chain T u n p.1 p.2) := by
  refine HullTrees.EventuallyInParameters.of_floor fun Tb hD => ⟨Tb.floorMin, ?_⟩
  intro y hy _ hfits _ g β K m T u; let ℓ := Tb.stepParameters y
  induction u with
  | zero =>
    intro n _ _ w rule _ p
    simp only [pairTranslate, pow_zero, one_mul, NoiseRule.chain, translateSample]; rfl
  | succ s ih =>
    intro n _ hlev w rule hr p
    have hs : s < K := hlev.le; have hblock := isBlockTorusSide_of_level hD hlev
    have h := ih (n * ℓ.side) (HullChainAtLevel.down s n hlev) (scaleCoords ℓ.side w) rule hr (p.1, p.2.1)
    simp only [pairTranslate, scaleCoords, pow_succ, mul_assoc] at h ⊢; refine Prod.ext h ?_
    change rule.stepOutcome T s n (topField ℓ s (n * ℓ.side) (rule.chain T s (n * ℓ.side) _ _)) _ = _
    erw [h, topField_translateSample]
    refine stepOutcome_translate hfits rule T hr s n hblock w (@fun V c hc => ?_) _ p.2.2
    have hrange (j : ℕ) (hj : j ≤ K) : 2 ^ 16 ≤ stageRange T j := by
      have h₂ : y ≤ (T.stage j).coupling := (hlev.chain.reads_flow.onFamily j hj).le_coupling
      exact hfits.range_ge.trans (Nat.ceil_mono (Real.rpow_le_rpow (zero_le_one.trans hfits.y₁_ge) h₂ (by norm_num)))
    have hfit2 : RangesAdmissible (T.stage s).toStepSetup.range (T.stage s).toStepSetup.nextRange :=
      ⟨(hlev.chain.reads_flow.onFamily s hs.le).isStep.2.2, hrange (s + 1) hs,
        (Nat.le_div_iff_mul_le (by norm_num)).mpr (le_trans (by norm_num) (hrange s hs.le))⟩
    have hρ : (T.stage s).anchorRadius = Tb.ρA := (hlev.chain.reads_flow.onFamily s hs.le).anchorRadius_eq
    have hC : ColdChainConstants (Tb.stepParameters y).coupling Tb.δ₁ (Tb.stepParameters y).side Tb.lam
        (T.stage s).anchorRadius Tb.σA Tb.cg Tb.N := hρ.symm ▸ hD.chain
    classical
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    exact (hF (Tb.stepParameters y) Tb.δ₁ Tb.lam (T.stage s).anchorRadius Tb.σA Tb.cg Tb.N hfits hC hD.σ_le
      (T.stage s).depth (T.stage s).toStepSetup.range (T.stage s).toStepSetup.nextRange n V _ _ _ hfit2
      (Or.inl ⟨hblock, rfl, rfl, rfl⟩) c hc1 hc2).2 _
end YangMills.Construction.MomentLaw
