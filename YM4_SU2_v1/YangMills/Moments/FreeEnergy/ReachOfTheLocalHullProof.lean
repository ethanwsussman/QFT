import YangMills.Moments.FreeEnergy.HullDescent
import YangMills.Moments.Correlations.TheChainMovesWithATranslationProof
open scoped Quaternion Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction.HullsInEveryVolume
open MeasureTheory
open TorusFields TorusLumps StepSettings StepCosts BlockAverages LumpContours ChainNoise HullTrees WeightedResponses
  RenormalizationStepParameters ColdChain StepMarks StepReturn BlockOffsets CongruentBoxes CongruentAdmission TopLevelSites TorusContours
  BlockZones SettingShifts TorusBalls FrameLocality StepFrames
open ClusterExpansionOfAStep.TranslationInvariance (thickening_translateSet translateBonds mem_translateBonds scaleCoords parentBlock_add_scale
  sitesInBlocks_translateSet attachedSites_translate coreBlocks_translateSet torusHotSites_translate markedBonds_translateSet bondMark_translate)
section
variable {ℓ : StepParameters}
private theorem localHullData_eq_of_agree
    (rule : NoiseRule ℓ) (T : StageTower ℓ) (hr : rule.IsAdmissible T) (hfit : ℓ.Admissible) (s₁ : ℝ) (u : ℕ)
    (hbig : ∀ j ≤ u, 2 ^ 16 + ℓ.side ≤ stageRange T j) (hnear : ∀ j < u, stageRange T j ≤ stageRange T (j + 1) + 1) :
    ∀ (s : ℕ), s ≤ u → ∀ (n : ℕ) [NeZero n] (hLn : ℓ.side ∣ n) (c Q : Finset (TorusSite n)) (W W' : TorusField (fineSide ℓ.side s n))
      (U U' : ChainNoise ℓ s n),
      (∀ b : TorusBond (fineSide ℓ.side s n), b.1 ∈ sitesUnder ℓ.side s n c →
        b.1 + TorusFields.unitStep (fineSide ℓ.side s n) b.2 ∈ sitesUnder ℓ.side s n c → W b.1 b.2 = W' b.1 b.2) →
      NoiseAgreeAbove ℓ s n c U U' → (∀ v ∈ Q, ∀ w, TorusFields.supDist w v ≤ 3 * stageRange T s → w ∈ c) →
      localHullData T s₁ s n (rule.chain T s n W U) Q = localHullData T s₁ s n (rule.chain T s n W' U') Q := by
  have hL : 8 ≤ ℓ.side := le_trans (by norm_num) hfit.L_ge
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs n _ hLn c Q W W' U U' hW hU hQ
    -- Both the initial hull and every subsequent update use this same hot set.
    have hot : thickening (2 * stageRange T s) (torusHotSites ℓ (topField ℓ s n (rule.chain T s n W U))) ∩ Q =
          thickening (2 * stageRange T s) (torusHotSites ℓ (topField ℓ s n (rule.chain T s n W' U'))) ∩ Q := by
      have hb := hbig s hs
      let d := 2 * stageRange T s + 2 ^ 15 + 3 + ℓ.side
      have hPQ : thickening 5 (thickening d Q) ⊆ c := fun {w} hw => by
        obtain ⟨x, hx, hwx⟩ := (mem_thickening _ _ _).mp hw; obtain ⟨v, hv, hxv⟩ := (mem_thickening _ _ _).mp hx
        exact hQ v hv w ((TorusFields.supDist_triangle w x v).trans (by unfold d at hxv; omega))
      have hV := topField_depends rule T hr hL s n _ c W W' U U' hPQ hW hU
      ext z; simp only [Finset.mem_inter]
      refine and_congr_left fun hz => TorusFieldLocality.mem_thickening_hotSites_iff_agree ℓ hfit hLn ?_
      exact fun b h₁ h₂ => hV b ((mem_thickening _ _ _).mpr ⟨z, hz, h₁⟩) ((mem_thickening _ _ _).mpr ⟨z, hz, h₂⟩)
    cases s with
    | zero => exact Prod.ext hot rfl
    | succ s =>
      have hbs := hbig s (by omega); have hbs' := hbig (s + 1) hs
      have hns := hnear s (by omega); rw [localHullData, localHullData]
      refine congrFun (congr (congr (congrArg (localHullUpdate T s₁ s n) ?_) ?_) hot) Q
      · refine ih s (Nat.lt_succ_self _) (by omega) (n * ℓ.side) (Nat.dvd_mul_left _ _)
          (sitesInBlocks ℓ.side c) (sitesInBlocks ℓ.side Q) W W' U.1 U'.1 hW hU.1 (@fun v hv w hw => ?_)
        refine CongruentBoxes.mem_sitesInBlocks.2 (hQ _ (CongruentBoxes.mem_sitesInBlocks.1 hv) _ ?_)
        refine (TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side w v).trans ?_
        apply Nat.succ_le_of_lt; apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
        have := Nat.mul_le_mul_left (3 * stageRange T (s + 1)) hL; omega
      · ext b; refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
        refine and_congr_left fun hbq => ?_
        exact UnitIndicatorLocality.badBond_iff_of_agree hfit T rule hr s n c hLn
          hbs' (by omega) (by omega) W W' U U' hW hU b (hQ _ (CongruentBoxes.mem_sitesInBlocks.1 hbq))
-- Translates
private theorem translate_inter {n : ℕ} [NeZero n] (a : TorusSite n) (X Y : Finset (TorusSite n)) :
    translateSet a X ∩ translateSet a Y = translateSet a (X ∩ Y) := by
  ext z; simp only [Finset.mem_inter, ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet]
private theorem translate_filter {n : ℕ} [NeZero n] (a : TorusSite n) (X : Finset (TorusSite n))
    (B : Finset (TorusBond n)) :
    (translateBonds a B).filter (fun b => b.1 ∈ translateSet a X) = translateBonds a (B.filter fun b => b.1 ∈ X) := by
  ext c
  simp only [Finset.mem_filter, mem_translateBonds, ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet]
private theorem localHullData_translate (T : StageTower ℓ) (hfit : ℓ.Admissible) (s₁ : ℝ) :
    ∀ (s n : ℕ) [NeZero n], IsBlockTorusSide ℓ n → ∀ (w : Fin 4 → ℤ) (d : MarkedSample ℓ s n)
      (Q : Finset (TorusSite n)),
      localHullData T s₁ s n (MomentLaw.translateSample s n (scaleCoords ℓ.side w) d)
        (translateSet (siteOfInt (scaleCoords ℓ.side w)) Q) =
        (translateSet (siteOfInt (scaleCoords ℓ.side w)) (localHullData T s₁ s n d Q).1,
          fun y => (localHullData T s₁ s n d Q).2 (y + siteOfInt (scaleCoords ℓ.side w))) := by
  intro s
  induction s with
  | zero =>
    refine @fun n _ hB w d Q => Prod.ext ?_ rfl
    let a : TorusSite n := siteOfInt (scaleCoords ℓ.side w)
    change thickening (2 * clusterRange T.base.coupling)
      (torusHotSites ℓ (TorusFields.translate a (show TorusField n from d))) ∩ translateSet a Q = _
    rw [torusHotSites_translate hfit hB.1 w, thickening_translateSet]; exact translate_inter a _ _
  | succ s ih =>
    intro n _ hB w d Q; let d' := MomentLaw.translateSample (s + 1) n (scaleCoords ℓ.side w) d
    have hI : localHullData T s₁ s (n * ℓ.side) d'.1
        (translateSet (siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w))) (sitesInBlocks ℓ.side Q)) = _ :=
      ih (n * ℓ.side) hB.mul_side (scaleCoords ℓ.side w) d.1 (sitesInBlocks ℓ.side Q)
    have hV : d'.2.2.1 = TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) d.2.2.1 := rfl
    have hbad : (show Finset (TorusBond (n * ℓ.side)) from d'.2.2.2) =
        translateBonds (siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w))) d.2.2.2 := rfl
    rw [localHullData, localHullData, sitesInBlocks_translateSet, hI, hV, hbad,
      hotCoreSites, torusHotSites_translate hfit hB.1 w, thickening_translateSet]
    rw [translate_filter (siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w)))
      (sitesInBlocks ℓ.side Q) d.2.2.2, translate_inter]
    simp only [localHullUpdate, attachedSites_translate, coreBlocks_translateSet,
      translate_inter, thickening_translateSet]
    refine Prod.ext rfl (funext fun y => ?_)
    simp only [ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet]
    refine if_congr Iff.rfl (congrArg (s₁ + ·) ?_) rfl
    let a : TorusSite (n * ℓ.side) := siteOfInt (scaleCoords ℓ.side (scaleCoords ℓ.side w))
    refine Finset.sum_equiv (Equiv.addRight a) (fun z => ?_) (fun _ _ => rfl)
    simp only [a, Equiv.coe_addRight, Finset.mem_inter, ClusterExpansionOfAStep.TranslationInvariance.mem_sitesInBlocks,
      ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet, parentBlock_add_scale, Finset.mem_singleton, add_left_inj]

-- Assembly
private theorem box_eq_translateSet {n : ℕ} [NeZero n] (z a : TorusSite n) (m : ℕ) :
    HullTrees.box z m = translateSet a (HullTrees.box (z + a) m) := by
  ext y; rw [ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet]
  simp only [mem_box_iff, ClusterExpansionOfAStep.TranslationInvariance.supDist_add_right]
end
theorem localHullLocality (hmoves : FrameCovariance) : localHullLocalityStatement := by
  refine HullTrees.EventuallyInParameters.mono_above (MomentLaw.chainTranslationStatement_holds hmoves) ?_
  refine @fun Tb hdrawn => ⟨(((2 ^ 16 + Tb.side : ℕ) : ℝ) ^ 100), ?_⟩
  intro y hy2 Kr hfit _ _ H g β K m T u n _ hat rule hrule z D _
  have hbig : ∀ j ≤ u, 2 ^ 16 + (Tb.stepParameters y).side ≤ stageRange T j := fun j hj =>
    TorusLumps.le_clusterRange_of_nat_pow_le (hy2.trans (hat.chain.reads_flow.onFamily j (hj.trans hat.le)).le_coupling)
  have hnear : ∀ j < u, stageRange T j ≤ stageRange T (j + 1) + 1 := fun j hj =>
    (hat.chain.reads_flow.onFamily j (hj.le.trans hat.le)).isStep.2.2
  have hB := MomentLaw.ChainTranslation.isBlockTorusSide_of_level hdrawn hat
  refine ⟨@fun W W' U U' hW hU => ?_, fun h p => ?_⟩
  · have key := localHullData_eq_of_agree rule T hrule hfit Kr.s₁ u hbig hnear u le_rfl n hB.1 _
      (localHullBox T u z D) W W' U U' hW hU (by
        intro v hv w hw
        obtain ⟨y, hy, hd⟩ := ClusterExpansionOfAStep.TranslationInvariance.mem_thickening_iff.1 hv
        rw [Finset.mem_singleton.1 hy] at hd
        exact ClusterExpansionOfAStep.TranslationInvariance.mem_thickening_iff.2
          ⟨z, Finset.mem_singleton_self _, (TorusFields.supDist_triangle w v z).trans (by omega)⟩)
    unfold localScore localWeight; rw [key]
  · have hm := H g β K m T u n hat h rule hrule p
    have hh := localHullData_translate T hfit Kr.s₁ u n hB h (rule.chain T u n p.1 p.2)
      (localHullBox T u (z + siteOfInt (scaleCoords (Tb.stepParameters y).side h)) D)
    have hbox : localHullBox T u z D =
        translateSet (siteOfInt (scaleCoords (Tb.stepParameters y).side h)) (localHullBox T u (z + siteOfInt (scaleCoords (Tb.stepParameters y).side h)) D) :=
      box_eq_translateSet z _ _
    unfold localScore localWeight
    rw [hbox, hm, hh]; simp only [ClusterExpansionOfAStep.TranslationInvariance.mem_translateSet]

namespace UnitTranslation
variable {ℓ : TorusLumps.StepParameters}
private theorem mem_box_translate {m : ℕ} [NeZero m] (a : TorusSite m) (z c : TorusSite m) (k : ℕ) :
    c ∈ HullTrees.box z k ↔ c + a ∈ HullTrees.box (z + a) k := by
  rw [HullTrees.mem_box_iff, HullTrees.mem_box_iff, ClusterExpansionOfAStep.TranslationInvariance.supDist_add_right]
private theorem containsHotPlaquette_translate {m : ℕ} [NeZero m] (a : TorusSite m) (V : TorusField m)
    (z : TorusSite m) (k : ℕ) : ContainsHotPlaquette ℓ (TorusFields.translate a V) (HullTrees.box z k) ↔
      ContainsHotPlaquette ℓ V (HullTrees.box (z + a) k) := by
  refine (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4 × Fin 4))).exists_congr ?_
  rintro ⟨x, μ, ν⟩
  change ((x, μ, ν) ∈ plaquettesIn (HullTrees.box z k) ∧ ℓ.threshold ≤ curvature (TorusFields.translate a V) x μ ν) ↔
    ((x + a, μ, ν) ∈ plaquettesIn (HullTrees.box (z + a) k) ∧ ℓ.threshold ≤ curvature V (x + a) μ ν)
  rw [ClusterExpansionOfAStep.TranslationInvariance.curvature_translate_eq]
  simp only [plaquettesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr (and_congr Iff.rfl ?_) Iff.rfl
  exact (Equiv.addRight a).forall_congr fun c => imp_congr
    (ClusterExpansionOfAStep.TranslationInvariance.mem_plaquetteVertices_add a x c μ ν) (mem_box_translate a z c k)
/-- Translating a marked sample translates its hot-plaquette and bad-block events. -/
theorem isUnit_translateSample (T : StageTower ℓ) (u n : ℕ) [NeZero n] (v : Fin 4 → ℤ)
    (d : MarkedSample ℓ u n) (z : TorusSite n) :
    HullTrees.IsUnit T u n (MomentLaw.translateSample u n v d) z ↔ HullTrees.IsUnit T u n d (z + siteOfInt v) := by
  have hfield : topField ℓ u n (MomentLaw.translateSample u n v d) =
      TorusFields.translate (siteOfInt v) (topField ℓ u n d) := by cases u <;> rfl
  unfold HullTrees.IsUnit; rw [hfield, containsHotPlaquette_translate]; apply or_congr Iff.rfl
  cases u with
  | zero => exact Iff.rfl
  | succ s =>
    let a : TorusSite (n * ℓ.side) := siteOfInt (scaleCoords ℓ.side v)
    let rad := 4 * stageRange T (s + 1); let bad : Finset (TorusBond (n * ℓ.side)) := d.2.2.2
    change (∃ b ∈ ClusterExpansionOfAStep.TranslationInvariance.translateBonds a bad, parentBlock ℓ.side b.1 ∈ HullTrees.box z rad) ↔
      ∃ b ∈ bad, parentBlock ℓ.side b.1 ∈ HullTrees.box (z + siteOfInt v) rad
    refine (Equiv.prodCongr (Equiv.addRight a) (Equiv.refl (Fin 4))).exists_congr fun b =>
      and_congr ClusterExpansionOfAStep.TranslationInvariance.mem_translateBonds ?_
    change parentBlock ℓ.side b.1 ∈ HullTrees.box z rad ↔
      parentBlock ℓ.side (b.1 + a) ∈ HullTrees.box (z + siteOfInt v) rad
    rw [parentBlock_add_scale b.1 v]; exact mem_box_translate (siteOfInt v) z _ rad
end UnitTranslation

theorem unitTranslationStatement_holds (hF : StepFrames.FrameCovariance) : unitTranslationStatement := by
  refine HullTrees.EventuallyInParameters.mono_above (MomentLaw.chainTranslationStatement_holds hF) ?_
  refine @fun Tb hT => ⟨0, fun y _ Kr _ _ _ H g β K m T u n _ hlev rule hr z w p => ?_⟩
  have heq := H g β K m T u n hlev w rule hr p
  unfold unitIndicator; apply if_congr _ rfl rfl
  exact (iff_of_eq (congrArg (fun d => HullTrees.IsUnit T u n d z) heq)).trans
    (UnitTranslation.isUnit_translateSample T u n _ _ z)
end YangMills.Construction.HullsInEveryVolume
