import YangMills.Polymers.Contours.FactorOfAClassIsOneRuleProof
import YangMills.Polymers.Contours.ContoursFromBases
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages LumpContours TorusFields TorusLumps StepSettings StepCosts BaseTranslations
open ColdStepAtMirrorFrames hiding StepParameters
namespace TranslationInvariance
section SetTranslations
variable {m : ℕ} [NeZero m]
theorem mem_translateSet {a z : TorusSite m} {Y : Finset (TorusSite m)} : z ∈ translateSet a Y ↔ z + a ∈ Y := by
  simp [translateSet]
theorem translateSet_neg_translateSet (a : TorusSite m) (Y : Finset (TorusSite m)) :
    translateSet (-a) (translateSet a Y) = Y := by ext z; simp [mem_translateSet]
theorem supDist_add_right (a x y : TorusSite m) : supDist (x + a) (y + a) = supDist x y := by
  simp [TorusFields.supDist]
theorem mem_thickening_iff {k : ℕ} {X : Finset (TorusSite m)} {z : TorusSite m} :
    z ∈ thickening k X ↔ ∃ x ∈ X, supDist z x ≤ k := by apply _root_.YangMills.Construction.TorusFields.mem_thickening
theorem thickening_translateSet (k : ℕ) (a : TorusSite m) (X : Finset (TorusSite m)) :
    thickening k (translateSet a X) = translateSet a (thickening k X) := by
  ext z; rw [mem_translateSet, mem_thickening_iff, mem_thickening_iff]
  refine (Equiv.addRight a).exists_congr fun x => ?_
  change _ ↔ x + a ∈ X ∧ supDist (z + a) (x + a) ≤ k; rw [mem_translateSet, supDist_add_right]
theorem chainConnected_of_translateSet {r : ℕ} {a : TorusSite m} {Y : Finset (TorusSite m)} {z w : TorusSite m}
    (h : ChainConnected r (translateSet a Y) z w) : ChainConnected r Y (z + a) (w + a) := by
  unfold ChainConnected at h ⊢; refine Relation.ReflTransGen.lift (· + a) (@fun u v hs => ?_) z w h
  exact ⟨mem_translateSet.mp hs.1, mem_translateSet.mp hs.2.1, (supDist_add_right _ _ _).trans_le hs.2.2⟩
theorem chainConnected_translateSet {r : ℕ} {a : TorusSite m} {Y : Finset (TorusSite m)} {z w : TorusSite m} :
    ChainConnected r (translateSet a Y) z w ↔ ChainConnected r Y (z + a) (w + a) := by
  refine ⟨chainConnected_of_translateSet, fun h => ?_⟩
  have h' : ChainConnected r (translateSet (-a) (translateSet a Y)) (z + a) (w + a) := by
    rwa [translateSet_neg_translateSet]
  simpa using chainConnected_of_translateSet h'
theorem chainComponents_translateSet (r : ℕ) (a : TorusSite m) (Y : Finset (TorusSite m)) :
    chainComponents r (translateSet a Y) = (chainComponents r Y).image (translateSet a) := by
  ext X; rw [chainComponents, chainComponents, Finset.image_image, Finset.mem_image, Finset.mem_image]
  refine (Equiv.addRight a).exists_congr fun y => ?_
  have eq : (translateSet a Y).filter (ChainConnected r (translateSet a Y) y) =
      translateSet a (Y.filter (ChainConnected r Y (y + a))) := by
    ext z; simp only [mem_translateSet, Finset.mem_filter, chainConnected_translateSet]
  simp only [eq, mem_translateSet, Equiv.coe_addRight, Function.comp_apply]
def translateBonds (a : TorusSite m) (B : Finset (TorusBond m)) : Finset (TorusBond m) :=
  open Classical in Finset.univ.filter fun c => (c.1 + a, c.2) ∈ B
theorem mem_translateBonds {a : TorusSite m} {B : Finset (TorusBond m)} {c : TorusBond m} :
    c ∈ translateBonds a B ↔ (c.1 + a, c.2) ∈ B := by simp [translateBonds]
theorem image_fst_translateBonds (a : TorusSite m) (B : Finset (TorusBond m)) :
    (open Classical in (translateBonds a B).image Prod.fst) = translateSet a (open Classical in B.image Prod.fst) := by
  ext z; simp only [Finset.mem_image, mem_translateSet, mem_translateBonds, Prod.exists]
  exact (Equiv.addRight a).exists_congr fun x => by simp [Equiv.coe_addRight]
def translateSetEquiv (a : TorusSite m) : Finset (TorusSite m) ≃ Finset (TorusSite m) where
  toFun := translateSet a
  invFun := translateSet (-a)
  left_inv := translateSet_neg_translateSet a
  right_inv Y := by simpa using translateSet_neg_translateSet (-a) Y
theorem translateBonds_neg_translateBonds (a : TorusSite m) (B : Finset (TorusBond m)) :
    translateBonds (-a) (translateBonds a B) = B := by ext c; simp [mem_translateBonds]
end SetTranslations
section ScaledCoordinates
variable {n L : ℕ}
abbrev scaleCoords (L : ℕ) (v : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => (L : ℤ) * v i
open CongruentBoxes in
theorem blockSite_add [NeZero n] [NeZero L] (y : TorusSite n) (o : BlockOffset L) (v : Fin 4 → ℤ) :
    (blockSite (y + siteOfInt v) o : TorusSite (n * L)) = blockSite y o + siteOfInt (scaleCoords L v) := by
  rw [blockSite_eq_blockCentre_add, blockCentre_add, blockSite_eq_blockCentre_add, add_right_comm]
private theorem translated_blockSite [NeZero n] [NeZero L] (x : TorusSite (n * L)) (v : Fin 4 → ℤ) :
    blockSite (parentBlock L x + siteOfInt v) (siteOffset x) = x + siteOfInt (scaleCoords L v) := by
  rw [blockSite_add, BlockPlaces.blockSite_parentBlock_siteOffset]
theorem parentBlock_add_scale [NeZero n] [NeZero L] (x : TorusSite (n * L)) (v : Fin 4 → ℤ) :
    parentBlock L (x + siteOfInt (scaleCoords L v)) = parentBlock L x + siteOfInt v := by
  rw [← translated_blockSite, BlockPlaces.parentBlock_blockSite]
theorem siteOffset_add_scale [NeZero n] [NeZero L] (x : TorusSite (n * L)) (v : Fin 4 → ℤ) :
    siteOffset (x + siteOfInt (scaleCoords L v)) = siteOffset x := by
  rw [← translated_blockSite, BlockPlaces.siteOffset_blockSite]
end ScaledCoordinates
section Clusters
variable {n L : ℕ} [NeZero n] [NeZero L]
alias mem_sitesInBlocks := _root_.YangMills.Construction.ClusterExpansionOfAStep.mem_sitesInBlocks
theorem sitesInBlocks_translateSet (v : Fin 4 → ℤ) (S : Finset (TorusSite n)) : sitesInBlocks L
    (translateSet (siteOfInt v) S) = translateSet (siteOfInt (scaleCoords L v)) (sitesInBlocks L S) := by
  ext x; rw [mem_translateSet, mem_sitesInBlocks, mem_sitesInBlocks, mem_translateSet, parentBlock_add_scale]
theorem translateSet_inter_nonempty {m : ℕ} [NeZero m] (a : TorusSite m) (X Y : Finset (TorusSite m)) :
    (open Classical in (translateSet a X ∩ translateSet a Y).Nonempty) ↔ (open Classical in (X ∩ Y).Nonempty) := by
  simp only [Finset.Nonempty, Finset.mem_inter, mem_translateSet]
  exact (Equiv.addRight a).exists_congr fun _ => Iff.rfl
private theorem translateSet_biUnion {m : ℕ} [NeZero m] (a : TorusSite m) (S : Finset (Finset (TorusSite m))) :
    (S.image (translateSet a)).biUnion id = translateSet a (S.biUnion id) := by
  rw [Finset.image_biUnion]; ext z; simp only [Finset.mem_biUnion, id, mem_translateSet]
variable (r : ℕ) (v : Fin 4 → ℤ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L)))
  (C : Finset (TorusSite n))
theorem clusterComponents_translate : clusterComponents L r (translateBonds (siteOfInt (scaleCoords L v)) bad)
        (translateSet (siteOfInt (scaleCoords L v)) Yt) (translateSet (siteOfInt v) C) =
      (clusterComponents L r bad Yt C).image (translateSet (siteOfInt (scaleCoords L v))) := by
  unfold clusterComponents; rw [← chainComponents_translateSet]; congr 1
  rw [image_fst_translateBonds, sitesInBlocks_translateSet]; ext z; simp [mem_translateSet]
theorem attachedSites_translate : attachedSites L r (translateBonds (siteOfInt (scaleCoords L v)) bad)
        (translateSet (siteOfInt (scaleCoords L v)) Yt) (translateSet (siteOfInt v) C) =
      translateSet (siteOfInt (scaleCoords L v)) (attachedSites L r bad Yt C) := by
  unfold attachedSites
  rw [clusterComponents_translate, sitesInBlocks_translateSet, Finset.filter_image, translateSet_biUnion]
  simp only [translateSet_inter_nonempty]
theorem coreBlocks_translateSet (θ : Finset (TorusSite (n * L))) :
    coreBlocks L r (translateSet (siteOfInt (scaleCoords L v)) θ) = translateSet (siteOfInt v) (coreBlocks L r θ) := by
  ext y; rw [mem_translateSet]
  simp only [coreBlocks, Finset.mem_filter, Finset.mem_univ, true_and, thickening_translateSet]
  have hs : translateSet (siteOfInt v) ({y + siteOfInt v} : Finset (TorusSite n)) = {y} := by
    ext z; simp [mem_translateSet]
  have hi := translateSet_inter_nonempty (siteOfInt (scaleCoords L v))
    (sitesInBlocks L {y + siteOfInt v}) (thickening (4 * r) θ)
  rwa [← sitesInBlocks_translateSet, hs] at hi
theorem storedBlocks_translate : storedBlocks L r (translateBonds (siteOfInt (scaleCoords L v)) bad)
        (translateSet (siteOfInt (scaleCoords L v)) Yt) (translateSet (siteOfInt v) C) =
      translateSet (siteOfInt v) (storedBlocks L r bad Yt C) := by
  unfold storedBlocks; rw [attachedSites_translate, coreBlocks_translateSet]
  ext z; simp [mem_translateSet]
end Clusters
section HotLumps
variable {ℓ : StepParameters} {m : ℕ} [NeZero m]
alias curvature_translate_eq := _root_.YangMills.Construction.TorusFields.curvature_translate
theorem mem_plaquetteVertices_add (a : TorusSite m) (x z : TorusSite m) (μ ν : Fin 4) :
    z ∈ plaquetteVertices x μ ν ↔ z + a ∈ plaquetteVertices (x + a) μ ν := by
  simp only [plaquetteVertices, List.mem_cons, List.not_mem_nil, or_false, add_right_comm x a, add_left_inj,
    add_right_comm (x + TorusFields.unitStep m μ) a]
theorem translateSet_torusLumpOf (hfit : ℓ.Admissible) (hLm : ℓ.side ∣ m) (w : Fin 4 → ℤ) (z : TorusSite m) :
    translateSet (siteOfInt (scaleCoords ℓ.side w)) (torusLumpOf ℓ (z + siteOfInt (scaleCoords ℓ.side w))) =
      torusLumpOf ℓ z := by
  ext x; simp only [mem_translateSet, torusLumpOf, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [lumpCorner_add_side_mul hfit hLm, lumpCorner_add_side_mul hfit hLm, add_left_inj]
theorem torusHotLumps_translate (hfit : ℓ.Admissible) (hLm : ℓ.side ∣ m) (w : Fin 4 → ℤ) (W : TorusField m) :
    torusHotLumps ℓ (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) W) =
      (torusHotLumps ℓ W).image (translateSet (siteOfInt (scaleCoords ℓ.side w))) := by
  set a : TorusSite m := siteOfInt (scaleCoords ℓ.side w) with ha; ext l
  have hinj : Function.Injective (translateSet a) := (translateSetEquiv a).injective
  obtain ⟨k, hk⟩ := (translateSetEquiv a).surjective l; change translateSet a k = l at hk
  rw [← hk, hinj.mem_finset_image, mem_torusHotLumps_iff ℓ hfit hLm, mem_torusHotLumps_iff ℓ hfit hLm]
  refine (Equiv.addRight a).exists_congr fun x => exists_congr fun μ => exists_congr fun ν => and_congr Iff.rfl ?_
  rw [curvature_translate_eq]
  refine and_congr Iff.rfl ((Equiv.addRight a).exists_congr fun z =>
    and_congr (mem_plaquetteVertices_add a x z μ ν) ?_)
  rw [← translateSet_torusLumpOf hfit hLm w z]; exact hinj.eq_iff
theorem torusHotSites_translate (hfit : ℓ.Admissible) (hLm : ℓ.side ∣ m) (w : Fin 4 → ℤ) (W : TorusField m) :
    torusHotSites ℓ (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) W) =
      translateSet (siteOfInt (scaleCoords ℓ.side w)) (torusHotSites ℓ W) := by
  unfold torusHotSites; rw [torusHotLumps_translate hfit hLm, translateSet_biUnion]
theorem isHullState_translate_iff (hfit : ℓ.Admissible) (hLm : ℓ.side ∣ m) (w : Fin 4 → ℤ) (r : ℕ) {W : TorusField m}
    {Y : Finset (TorusSite m)} : IsHullState ℓ r (TorusFields.translate (siteOfInt (scaleCoords ℓ.side w)) W)
    (translateSet (siteOfInt (scaleCoords ℓ.side w)) Y) ↔ IsHullState ℓ r W Y := by
  unfold IsHullState
  rw [torusHotSites_translate hfit hLm, thickening_translateSet, chainComponents_translateSet,
    torusHotLumps_translate hfit hLm]
  refine and_congr ?_ ?_
  · simp only [Finset.subset_iff, mem_translateSet]
    exact (Equiv.addRight (siteOfInt (scaleCoords ℓ.side w) : TorusSite m)).forall_congr fun _ => Iff.rfl
  · simp only [Finset.forall_mem_image, Finset.exists_mem_image, translateSet_inter_nonempty]
end HotLumps
section CoarseStates
variable {R : StepSetup} {n : ℕ} [NeZero n]
def translateState (q : CoarseState R n) (a : TorusSite n) : CoarseState R n :=
  ⟨translateSet a q.1, translateLabel a q.1 q.2⟩
theorem markAt_translateState (q : CoarseState R n) (a y : TorusSite n) :
    (translateState q a).markAt y = q.markAt (y + a) := by
  by_cases h : y + a ∈ q.1
  · have h' : y ∈ (translateState q a).1 := mem_translateSet.mpr h
    simp only [CoarseState.markAt, dif_pos h, dif_pos h']; rfl
  · have h' : y ∉ (translateState q a).1 := fun e => h (mem_translateSet.mp e)
    rw [markAt_of_not_mem h, markAt_of_not_mem h']
theorem translateState_neg (q : CoarseState R n) (a : TorusSite n) : translateState (translateState q a) (-a) = q := by
  refine ClusterExpansionOfAStep.coarseState_ext _ _ (translateSet_neg_translateSet a q.1) fun y => ?_
  rw [markAt_translateState, markAt_translateState]; simp
theorem translateState_eq_iff (q r : CoarseState R n) (a : TorusSite n) :
    translateState q a = translateState r a ↔ q = r := by
  have inv : Function.LeftInverse (fun p => translateState p (-a)) (fun p : CoarseState R n => translateState p a) :=
    fun p => translateState_neg p a
  exact inv.injective.eq_iff
theorem labelAt_translateState (q : CoarseState R n) (v : Fin 4 → ℤ) (z : TorusSite (n * R.params.side)) :
    (translateState q (siteOfInt v)).labelAt z = q.labelAt (z + siteOfInt (scaleCoords R.params.side v)) := by
  simp only [CoarseState.labelAt]; rw [markAt_translateState, ← parentBlock_add_scale, siteOffset_add_scale]
theorem fieldWithStoredLinks_translateState (q : CoarseState R n) (v : Fin 4 → ℤ) (W : TorusField (n * R.params.side)) :
    (translateState q (siteOfInt v)).fieldWithStoredLinks
        (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) W) =
      TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) (q.fieldWithStoredLinks W) := funext fun x => funext fun i => by
  simp only [CoarseState.fieldWithStoredLinks, TorusFields.translate]
  rw [markAt_translateState, ← parentBlock_add_scale, siteOffset_add_scale]
def unlabelledEquiv (q : CoarseState R n) (v : Fin 4 → ℤ) (Yt : Finset (TorusSite (n * R.params.side))) :
    (translateState q (siteOfInt v)).unlabelled (translateSet (siteOfInt (scaleCoords R.params.side v)) Yt) ≃
      q.unlabelled Yt where
  toFun z := ⟨z.1 + siteOfInt (scaleCoords R.params.side v), by
    simpa only [CoarseState.unlabelled, Finset.mem_filter, mem_translateSet, labelAt_translateState] using z.2⟩
  invFun z := ⟨z.1 - siteOfInt (scaleCoords R.params.side v), by
    simpa only [CoarseState.unlabelled, Finset.mem_filter, mem_translateSet, labelAt_translateState,
      sub_add_cancel] using z.2⟩
  left_inv z := by simp
  right_inv z := by simp
theorem fillLabels_translateState (q : CoarseState R n) (v : Fin 4 → ℤ) (Yt : Finset (TorusSite (n * R.params.side)))
    (ν : q.unlabelled Yt → R.labels.Ω) : (translateState q (siteOfInt v)).fillLabels
    (translateSet (siteOfInt (scaleCoords R.params.side v)) Yt) (fun z => ν (unlabelledEquiv q v Yt z)) =
    translateLabel (siteOfInt (scaleCoords R.params.side v)) Yt (q.fillLabels Yt ν) := by
  funext ⟨z, hz⟩; have hz' : z + siteOfInt (scaleCoords R.params.side v) ∈ Yt := mem_translateSet.mp hz
  show _ = q.fillLabels Yt ν ⟨z + siteOfInt (scaleCoords R.params.side v), hz'⟩
  rcases h : q.labelAt (z + siteOfInt (scaleCoords R.params.side v)) with ⟨⟩ | a
  · have h1 : z + siteOfInt (scaleCoords R.params.side v) ∈ q.unlabelled Yt := Finset.mem_filter.mpr ⟨hz', h⟩
    have h2 : z ∈ (translateState q (siteOfInt v)).unlabelled
        (translateSet (siteOfInt (scaleCoords R.params.side v)) Yt) :=
      Finset.mem_filter.mpr ⟨hz, (labelAt_translateState q v z).trans h⟩
    rw [fillLabels_of_mem_unlabelled _ _ _ _ hz h2, fillLabels_of_mem_unlabelled _ _ _ _ hz' h1]; rfl
  · rw [fillLabels_of_labelled _ hz ((labelAt_translateState q v z).trans h), fillLabels_of_labelled ν hz' h]
end CoarseStates
section StepFrame
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem torusSiteInFrame_add_scale (v : Fin 4 → ℤ) (x : TorusSite (n * ℓ.side)) :
    torusSiteInFrame (stepBlockFrame ℓ.side n) (stepBlockFrame ℓ.side n).depth (x + siteOfInt (scaleCoords ℓ.side v)) =
      torusSiteInFrame (stepBlockFrame ℓ.side n) (stepBlockFrame ℓ.side n).depth x +
        siteOfCoords (stepBlockFrame ℓ.side n).depth (scaleCoords ℓ.side v) := by
  have hp : ∀ i, (stepBlockFrame ℓ.side n).period (stepBlockFrame ℓ.side n).depth i = n * ℓ.side :=
    TorusContours.stepBlockFrame_period_zero
  rw [TopLevelSites.torusSiteInFrame_add hp, TopLevelSites.torusSiteInFrame_siteOfInt hp]
theorem toTorusSite_add_coarse (v : Fin 4 → ℤ) (y : (stepBlockFrame ℓ.side n).Cell) :
    toTorusSite n (y + siteOfCoords (stepBlockFrame ℓ.side n).top v) = toTorusSite n y + siteOfInt v := by
  exact TopLevelSites.toTorusSite_add_siteOfCoords TorusContours.stepBlockFrame_period_one y v
theorem add_mem_chartBonds_iff (hL : Odd ℓ.side) (hn : 2 ≤ n) (v : Fin 4 → ℤ) (x : TorusSite (n * ℓ.side)) (i : Fin 4) :
    (x + siteOfInt (scaleCoords ℓ.side v), i) ∈ chartBonds ℓ.side n ↔ (x, i) ∈ chartBonds ℓ.side n := by
  rw [CongruentAdmission.mem_chartBonds_iff hL hn, CongruentAdmission.mem_chartBonds_iff hL hn, siteOffset_add_scale]
end StepFrame
section Weights
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem markedBonds_translateSet (hL : Odd R.params.side) (hn : 2 ≤ n) (v : Fin 4 → ℤ) (C : Finset (TorusSite n)) :
    markedBonds R (translateSet (siteOfInt v) C) =
      translateBonds (siteOfInt (scaleCoords R.params.side v)) (markedBonds R C) := by
  ext ⟨x, i⟩; simp only [mem_translateBonds, markedBonds, Finset.mem_filter, mem_translateSet]
  rw [add_mem_chartBonds_iff hL hn, parentBlock_add_scale]
theorem bondMark_translate (hL : Odd R.params.side) (hn : 2 ≤ n) (v : Fin 4 → ℤ) (V : TorusField n)
    (W : TorusField (n * R.params.side)) (x : TorusSite (n * R.params.side)) (i : Fin 4)
    (h : frameCoord R.params R.anchorRadius R.depth R.frameReach (TorusFields.translate (siteOfInt v) V) (x, i) =
      frameCoord R.params R.anchorRadius R.depth R.frameReach V (x + siteOfInt (scaleCoords R.params.side v), i)) :
    bondMark R (TorusFields.translate (siteOfInt v) V)
        (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) W) (x, i) =
      bondMark R V W (x + siteOfInt (scaleCoords R.params.side v), i) := by
  unfold bondMark; rw [h]
  set Y := parentBlock R.params.side x
  obtain ⟨o, ho, hx⟩ := BlockOffsets.exists_fineSite_of_parentBlock hL Y x rfl
  have shift (a b) : fineSite R.params.side Y a b + siteOfInt (scaleCoords R.params.side v) =
      fineSite R.params.side (Y + siteOfInt v) a b := by
    rw [InBoxTransfer.fineSite_eq_blockCentre_add, InBoxTransfer.fineSite_eq_blockCentre_add,
      CongruentBoxes.blockCentre_add, add_right_comm]
  have step : OffsetInBox 1 (0 + Pi.single i 1) := by
    intro j
    by_cases hji : j = i <;> simp [Pi.single_apply, hji]
  rw [hx, shift]
  have eq := InBoxTransfer.chartCoord_fineSite_congr (R := R)
    (V := TorusFields.translate (siteOfInt v) V) (V' := V)
    (W := TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) W) (W' := W)
    (Y := Y) (Y' := Y + siteOfInt v) (a := 0) (i := i) hL hn hn (fun j => by simp) step ho
    (fun a b _ _ j => congrArg (fun z => W z j) (shift a b)) (by simp [TorusFields.translate, siteOfInt_zero_offset])
  rw [eq]
theorem markProduct_translate (hL : Odd R.params.side) (hn : 2 ≤ n) (v : Fin 4 → ℤ) (C : Finset (TorusSite n))
    (V : TorusField n) (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side)))
    (hfr : ∀ c ∈ markedBonds R C, frameCoord R.params R.anchorRadius R.depth R.frameReach
      (TorusFields.translate (siteOfInt v) V) (c.1 - siteOfInt (scaleCoords R.params.side v), c.2) =
        frameCoord R.params R.anchorRadius R.depth R.frameReach V c) :
    markProduct R (translateSet (siteOfInt v) C) (TorusFields.translate (siteOfInt v) V)
        (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) W)
        (translateBonds (siteOfInt (scaleCoords R.params.side v)) bad) = markProduct R C V W bad := by
  unfold markProduct; rw [markedBonds_translateSet hL hn]
  refine Finset.prod_nbij' (fun c => (c.1 + siteOfInt (scaleCoords R.params.side v), c.2))
    (fun c => (c.1 - siteOfInt (scaleCoords R.params.side v), c.2))
    (fun c hc => mem_translateBonds.mp hc) (fun c hc => mem_translateBonds.mpr (by simpa using hc))
    (fun c _ => by simp) (fun c _ => by simp) ?_
  rintro ⟨x, i⟩ hc
  have hc' : (x + siteOfInt (scaleCoords R.params.side v), i) ∈ markedBonds R C := mem_translateBonds.mp hc
  have h := hfr _ hc'; simp only [add_sub_cancel_right] at h
  simp only [mem_translateBonds]; rw [bondMark_translate (R := R) hL hn v V W x i h]
end Weights
section BaseTranslation
variable {L n : ℕ} [NeZero L] [NeZero n]
theorem siteOfCoords_scaleCoords_neg (v : Fin 4 → ℤ) : (siteOfCoords (F := stepBlockFrame L n) 0 (scaleCoords L (-v))) =
      - siteOfCoords (F := stepBlockFrame L n) 0 (scaleCoords L v) := funext fun i => by
  simp [siteOfCoords]
theorem translateBases_neg_translateBases (v : Fin 4 → ℤ) (b : BaseChoice L n) :
    translateBases (-v) (translateBases v b) = b := funext fun y => by
  have e : (y + siteOfCoords (stepBlockFrame L n).top (-v) + siteOfCoords (stepBlockFrame L n).top v :
      (stepBlockFrame L n).Cell) = y := funext fun i => by
    simp [siteOfCoords]
  unfold translateBases
  erw [e, siteOfCoords_scaleCoords_neg (L := L) (n := n) v, sub_neg_eq_add, sub_add_cancel]
def translateBasesEquiv (v : Fin 4 → ℤ) : BaseChoice L n ≃ BaseChoice L n where
  toFun := translateBases v
  invFun := translateBases (-v)
  left_inv := translateBases_neg_translateBases v
  right_inv b := by simpa using translateBases_neg_translateBases (-v) b
end BaseTranslation
section StatesOfCases
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem baseOffset_translateBases (v : Fin 4 → ℤ) (b : BaseChoice R.params.side n) (y : TorusSite n) :
    baseOffset R (translateBases v b) y = baseOffset R b (y + siteOfInt v) := by
  have hp : ∀ i, (stepBlockFrame R.params.side n).period 1 i = n := TorusContours.stepBlockFrame_period_one
  unfold baseOffset translateBases
  erw [TopLevelSites.torusSiteInFrame_add hp, TopLevelSites.torusSiteInFrame_siteOfInt hp,
    sub_eq_add_neg, ← siteOfCoords_scaleCoords_neg (L := R.params.side) (n := n) v,
    TopLevelSites.toTorusSite_add_siteOfCoords TorusContours.stepBlockFrame_period_zero]
  exact siteOffset_add_scale _ (-v)
theorem blockConfigAt_translate (v : Fin 4 → ℤ) (C Z : Finset (TorusSite n)) (F : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) (y : TorusSite n) :
    blockConfigAt R (translateSet (siteOfInt v) C) (translateSet (siteOfInt v) Z)
        (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) F)
        (translateSet (siteOfInt (scaleCoords R.params.side v)) Yt)
        (translateLabel (siteOfInt (scaleCoords R.params.side v)) Yt ωt)
        (translateBonds (siteOfInt (scaleCoords R.params.side v)) bad) (translateBases v b) y =
      blockConfigAt R C Z F Yt ωt bad b (y + siteOfInt v) := by
  refine blockConfig_ext ?_ ?_ ?_ (baseOffset_translateBases v b y) ?_
  · simp only [blockConfigAt, mem_translateSet]
  · funext c; simp only [blockConfigAt, mem_translateBonds, blockSite_add]
  · funext o; simp only [blockConfigAt]
    by_cases h : blockSite (y + siteOfInt v) o ∈ Yt
    · have h' : blockSite y o ∈ translateSet (siteOfInt (scaleCoords R.params.side v)) Yt := by
        rwa [mem_translateSet, ← blockSite_add]
      simp only [dif_pos h, dif_pos h', translateLabel, Sum.inr.injEq]
      congr 2; exact (blockSite_add y o v).symm
    · have h' : blockSite y o ∉ translateSet (siteOfInt (scaleCoords R.params.side v)) Yt := by
        rwa [mem_translateSet, ← blockSite_add]
      rw [dif_neg h, dif_neg h']
  · funext c
    have e : parentBlock R.params.side (blockSite (L := R.params.side) y c.1 +
      TorusFields.unitStep (n * R.params.side) c.2) + siteOfInt v = parentBlock R.params.side
      (blockSite (L := R.params.side) (y + siteOfInt v) c.1 + TorusFields.unitStep (n * R.params.side) c.2) := by
      rw [blockSite_add, add_right_comm, parentBlock_add_scale]
    simp only [blockConfigAt, mem_translateSet, e, TorusFields.translate, blockSite_add]
theorem coarseStateOf_translate (v : Fin 4 → ℤ) (C : Finset (TorusSite n)) (F : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n) :
    coarseStateOf R (translateSet (siteOfInt v) C) (TorusFields.translate (siteOfInt (scaleCoords R.params.side v)) F)
        (translateSet (siteOfInt (scaleCoords R.params.side v)) Yt)
        (translateLabel (siteOfInt (scaleCoords R.params.side v)) Yt ωt)
        (translateBonds (siteOfInt (scaleCoords R.params.side v)) bad) (translateBases v b) =
      translateState (coarseStateOf R C F Yt ωt bad b) (siteOfInt v) := by
  refine ClusterExpansionOfAStep.coarseState_ext _ _ ?_ (fun y => ?_)
  · exact (congrArg (fun X => thickening (R.nextRange / 2) X) (storedBlocks_translate R.range v bad Yt C)).trans
      (thickening_translateSet _ _ _)
  rw [markAt_translateState, ClusterExpansionOfAStep.markAt_coarseStateOf, ClusterExpansionOfAStep.markAt_coarseStateOf, storedBlocks_translate]
  simp only [mem_translateSet, blockConfigAt_translate]
end StatesOfCases
-- Integrals
theorem lintegral_translate {m : ℕ} [NeZero m] (a : TorusSite m) (f : TorusField m → ENNReal) :
    ∫⁻ W, f (TorusFields.translate a W) ∂(fieldHaar m) = ∫⁻ W, f W ∂(fieldHaar m) :=
  lintegral_pi_comp_equiv (Measure.pi fun _ : Fin 4 => haarUnit) (Equiv.addRight a) f
-- Mass
variable {R : StepSetup} {n : ℕ} [NeZero n]
/-- Translation reindexes the bad-bond subsets, fine site sets and base choices, preserving the mass. -/
theorem coarseStateMass_translate (hR : R.IsWellPosed) (hK : BaseTranslations.TranslationPreservesBaseKernel)
    (hn : R.params.n₀ ≤ n) (v : Fin 4 → ℤ) (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n)
    (hfr : ∀ c ∈ markedBonds R C, frameCoord R.params R.anchorRadius R.depth R.frameReach
      (TorusFields.translate (siteOfInt v) V) (c.1 - siteOfInt (scaleCoords R.params.side v), c.2) =
        frameCoord R.params R.anchorRadius R.depth R.frameReach V c) :
    coarseStateMass R (translateSet (siteOfInt v) C) (TorusFields.translate (siteOfInt v) V)
        (translateState q (siteOfInt v)) =
      coarseStateMass R C V q := by
  unfold coarseStateMass; symm
  have hfit := hR.admissible; have hn2 : 2 ≤ n := (by decide : 2 ≤ 4096).trans (hfit.n₀_ge.trans hn)
  rw [markedBonds_translateSet hfit.L_odd hn2]
  refine Finset.sum_nbij' (translateBonds (siteOfInt (scaleCoords R.params.side v)))
    (translateBonds (-siteOfInt (scaleCoords R.params.side v))) ?_ ?_ ?_ ?_ ?_
  · refine @fun B hB => Finset.mem_powerset.mpr fun c hc => ?_
    exact mem_translateBonds.mpr (Finset.mem_powerset.mp hB (mem_translateBonds.mp hc))
  · refine @fun B hB => Finset.mem_powerset.mpr fun c hc => ?_
    simpa using mem_translateBonds.mp (Finset.mem_powerset.mp hB (mem_translateBonds.mp hc))
  · exact fun B _ => translateBonds_neg_translateBonds _ B
  · intro B _
    simpa using translateBonds_neg_translateBonds (-siteOfInt (scaleCoords R.params.side v) : TorusSite (n * R.params.side)) B
  · intro bad _
    refine Fintype.sum_equiv (translateSetEquiv (siteOfInt (scaleCoords R.params.side v))) _ _ fun Yt => ?_
    refine Fintype.sum_equiv (translateBasesEquiv v) _ _ fun b => ?_
    have hYt : translateSetEquiv (siteOfInt (scaleCoords R.params.side v)) Yt =
        translateSet (siteOfInt (scaleCoords R.params.side v)) Yt := rfl
    have hb' : translateBasesEquiv v b = translateBases v b := rfl; rw [hYt, hb']; symm
    rw [← lintegral_translate (siteOfInt (scaleCoords R.params.side v))]; refine lintegral_congr fun W => ?_
    rw [← lintegral_pi_comp_equiv R.labels.μ (unlabelledEquiv q v Yt)]; refine lintegral_congr fun ν => ?_
    have hLm : R.params.side ∣ n * R.params.side := Dvd.intro_left _ rfl
    rw [fieldWithStoredLinks_translateState q v W, fillLabels_translateState q v Yt ν, coarseStateOf_translate v C
      (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b, isHullState_translate_iff hfit hLm]
    simp only [translateState_eq_iff]; split_ifs with h
    · refine congrArg ENNReal.ofReal ?_
      set U := q.fieldWithStoredLinks W; obtain ⟨h1, h2, h3⟩ := hK R.params hfit R.coupling n hn v U V b
      have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
      have hD := hR.hasExpansions.2.translation (n * R.params.side) hside U Yt (q.fillLabels Yt ν)
        (siteOfInt (scaleCoords R.params.side v)) ⟨v, rfl⟩ h.1
      unfold stepWeight; rw [markProduct_translate hfit.L_odd hn2 v C V U bad hfr, hD]
      unfold baseLaw; by_cases hb : b ∈ baseChoices R.params (fineLevelField R.params n U)
      · rw [if_pos (h1.mpr hb), if_pos hb, h2, h3 hb]
      · rw [if_neg (mt h1.mp hb), if_neg hb]; simp
    · rfl
end TranslationInvariance

theorem ranges_of_wellPosed {R : StepSetup} (hR : R.IsWellPosed) : StepMarks.RangesAdmissible R.range R.nextRange := by
  have := hR.range_ge_side; have := hR.admissible.L_ge
  exact ⟨hR.range_le, hR.nextRange_ge, by omega⟩
theorem coarseWeightExpansion_translationInvariant (hK : BaseTranslations.TranslationPreservesBaseKernel)
    (hF : StepFrames.FrameCovariance) : CoarseWeightExpansionTranslationInvariant := by
  intro R hR hFit n _ hB V Y ω u hu hY; obtain ⟨w, rfl⟩ := hu
  obtain ⟨δ, lam, σA, cg, N, hC, h2, -⟩ := hFit; have hfits := hR.admissible
  have hhull : hotCoreSites R
    (TorusFields.translate (siteOfInt (TranslationInvariance.scaleCoords R.params.side w)) V) =
    translateSet (siteOfInt (TranslationInvariance.scaleCoords R.params.side w)) (hotCoreSites R V) := by
    unfold hotCoreSites
    rw [TranslationInvariance.torusHotSites_translate hfits hB.1, TranslationInvariance.thickening_translateSet]
  simp only [coarseWeightExpansion, dif_neg (NeZero.ne n), hhull]
  refine congrArg ENNReal.toReal (TranslationInvariance.coarseStateMass_translate hR hK hB.coarse_floor
    (TranslationInvariance.scaleCoords R.params.side w) (hotCoreSites R V) V ⟨Y, ω⟩ (@fun c hc => ?_))
  obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
  exact (hF R.params δ lam R.anchorRadius σA cg N hfits hC h2 R.depth R.range R.nextRange n V _ _ _
    (ranges_of_wellPosed hR) (Or.inl ⟨hB, rfl, rfl, rfl⟩) c hc1 hc2).2 _
end YangMills.Construction.ClusterExpansionOfAStep
end
