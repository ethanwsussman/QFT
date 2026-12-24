import YangMills.Polymers.Defects.BasesAtTwoFramesProof
import YangMills.Polymers.Defects.TorusAtAFrameDefsProof
import YangMills.Polymers.Frames.SecondOrderOfADensityAtConstantCurvatureProof
open scoped Quaternion Classical
namespace YangMills.Construction.HoleOnTori
open BlockAverages LumpContours FrameTransfer HoleBounds TorusFields TorusLumps StepCosts
open FrameTorusAction (siteOfTorusSite_toTorusSite readAtLevel_siteOfTorusSite)
namespace FrameComparison
variable {F : BlockFrame} {j : ℕ}
theorem lumpsNeighbourhood_eq_thicken (H : Finset (Finset (F.Site j))) :
    lumpsNeighbourhood H = thicken lumpRange (H.biUnion id) := by
  rw [lumpsNeighbourhood, thicken, Finset.biUnion_biUnion]; rfl
theorem sameScale (L t n : ℕ) : SameScale (torusFrame L t n) (stepBlockFrame L n) := ⟨rfl, rfl⟩
theorem transfer_torusBond {F' : BlockFrame} {j' n : ℕ} (hp : ∀ i, F.period j i = F'.period j' i) (c : TorusBond n) :
    transferBond F' j' (torusSiteInFrame F j c.1, c.2) = (torusSiteInFrame F' j' c.1, c.2) :=
  Prod.ext (FrameTorusAction.transferSite_siteOfCoords hp (fun i => ((c.1 i).cast : ℤ))) rfl
variable (ℓ : StepParameters) (cE : ℝ) (t : ℕ) {n : ℕ}
theorem stepHotLumps_eq_transfer (X : Finset (TorusSite (n * ℓ.side))) (W : TorusField (n * ℓ.side)) :
    stepHotLumps ℓ X W = transferLumps (stepBlockFrame ℓ.side n) 0
      (hotLumps ℓ.grid ℓ.threshold (sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth X)
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W)) := by
  have h := (sameScale ℓ.side t n).period_depth; erw [← hotLumps_transfer h ℓ.grid, transferField_readAtLevel h]
  unfold stepHotLumps; congr 1; exact (transferSet_sitesOfTorus h X).symm
theorem sitesOfTorus_stepLumpSites (h : Finset (Finset ((torusFrame ℓ.side t n).Site (torusFrame ℓ.side t n).depth))) :
    sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth
        (stepLumpSites ℓ (transferLumps (stepBlockFrame ℓ.side n) 0 h)) = h.biUnion id := by
  unfold sitesOfTorus stepLumpSites transferLumps
  rw [Finset.image_biUnion, Finset.biUnion_image]; refine Finset.biUnion_congr rfl fun l _ => ?_
  rw [transferSet, Finset.image_image, Finset.image_image]; refine Eq.trans ?_ Finset.image_id
  refine Finset.image_congr fun x _ => ?_; simp only [Function.comp_apply]
  erw [TorusFrames.HotStepLumps.toTorusSite_transferSite (sameScale ℓ.side t n).period_depth]
  exact siteOfTorusSite_toTorusSite (CongruentAdmission.torusFrame_period_depth ℓ.side t n) x
theorem holeSaving_of_working [NeZero n] (hA : ActionAtLevelIsCutAction) (hodd : Odd ℓ.side)
    (ha : 0 ≤ ℓ.coupling) (hκ : 0 ≤ ℓ.κ) (hcE : 0 ≤ cE) (S₀ S : Finset (TorusSite n))
    (hV : Finset (Finset (torusFrame ℓ.side t n).Cell)) (m : ℕ) (hm : hV.card = m) (V : TorusField n)
    (W Wl : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n)
    (hs : HoleSavingInequality ℓ.grid ℓ.coupling ℓ.κ ℓ.threshold cE ℓ.baseDepth
      (cellsOfSites (torusFrame ℓ.side t n) S₀) (cellsOfSites (torusFrame ℓ.side t n) S) hV
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W)
      (transferBases (F := stepBlockFrame ℓ.side n) (torusFrame ℓ.side t n) b)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl)) :
    HoleSavingOnTorus ℓ cE t S₀ S m V W Wl b := by
  obtain ⟨hA1, hA2⟩ := hA ℓ.coupling ha ℓ.side hodd n (torusFrame ℓ.side t n) rfl (fun _ => rfl)
  obtain ⟨w1, -, w3, -, w5, w6, w7, -⟩ := TorusFrames.torusFrame_facts ℓ.side hodd n (torusFrame ℓ.side t n) rfl (fun _ => rfl)
  have H := sameScale ℓ.side t n
  unfold HoleSavingInequality at hs; unfold HoleSavingOnTorus
  set X := sitesInBlocks ℓ.side S₀ with hX
  set WF := readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W with hWF
  set WlF := readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl with hWlF
  set VF := readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V with hVF
  set bF := transferBases (F := stepBlockFrame ℓ.side n) (torusFrame ℓ.side t n) b with hbF
  rw [← w1 S₀, ← hX] at hs
  set hF := hotLumps ℓ.grid ℓ.threshold
    (sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth X) WF with hhF
  have hh := stepHotLumps_eq_transfer ℓ t X W
  have hcard : (stepHotLumps ℓ X W).card = hF.card := by
    simpa only [hh] using! FrameTransfer.card_transferLumps H.period_depth hF
  have e1 : cutEffectiveAction ℓ.coupling (torusFrame ℓ.side t n).top
      (cellsOfSites (torusFrame ℓ.side t n) S) VF = actionAtLevel ℓ.coupling ℓ.side (t + 1) S V := hA1 S V
  have e2 : cutEffectiveAction ℓ.coupling (torusFrame ℓ.side t n).depth
      (sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth X \ lumpsNeighbourhood hF) WF =
      actionAtLevel ℓ.coupling ℓ.side t (X \ thickening lumpRange (stepLumpSites ℓ (stepHotLumps ℓ X W))) W := by
    have e3 : lumpsNeighbourhood hF = sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth
        (thickening lumpRange (stepLumpSites ℓ (stepHotLumps ℓ X W))) := by
      rw [w5, hh, sitesOfTorus_stepLumpSites ℓ t hF, lumpsNeighbourhood_eq_thicken]
    rw [e3, sitesOfTorus_eq_image, sitesOfTorus_eq_image,
      ← Finset.image_sdiff _ _ (siteOfTorusSite_injective (j := (torusFrame ℓ.side t n).depth)
        (CongruentAdmission.torusFrame_period_depth ℓ.side t n))]
    exact hA2 (X \ thickening lumpRange (stepLumpSites ℓ (stepHotLumps ℓ X W))) W
  have e5 : ∑ c ∈ cutBonds (cellsOfSites (torusFrame ℓ.side t n) S₀), contourFit ℓ.baseDepth hF bF WF VF c =
      ∑ c ∈ bondsWithin S₀, bondFit ℓ (stepHotLumps ℓ X W) W V b c := by
    rw [w6 S₀, Finset.sum_image]
    · refine Finset.sum_congr rfl fun c _ => ?_
      have h5 := contourFit_transfer H ℓ.baseDepth hF bF WF VF
        (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top c.1, c.2)
      rw [← h5, hh, hbF, transferBases_transferBases H.symm b, hWF, hVF, transferField_readAtLevel H.period_depth,
        transferField_readAtLevel H.period_top, transfer_torusBond H.period_top c]
      rfl
    · intro c _ c' _ hcc
      exact match Prod.mk.inj hcc with | ⟨h1, h2⟩ => Prod.ext (siteOfTorusSite_injective (CongruentAdmission.torusFrame_period_succ ℓ.side t n) h1) h2
  have e6 : (chartDeviationSites ℓ (ℓ.threshold / 128) S V W Wl).card ≤
      (badCells (ℓ.threshold / 128) (cellsOfSites (torusFrame ℓ.side t n) S) VF WF WlF).card := by
    refine Finset.card_le_card_of_injOn (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top) ?_
      ((siteOfTorusSite_injective (CongruentAdmission.torusFrame_period_succ ℓ.side t n)).injOn)
    intro y hy; obtain ⟨hyS, c, hc, hcy, hr⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hy))
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨y, hyS, rfl⟩, ?_⟩)
    refine ⟨(torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth c.1, c.2), ?_, ?_, ?_⟩
    · rw [← w1 S, w7]; exact Finset.mem_image.2 ⟨c, hc, rfl⟩
    · simp only; rw [w3, hcy]
    · have hcoord (U : TorusField (n * ℓ.side)) : bondCoordinate 1 VF
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth U)
        (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth c.1, c.2) = chartCoord ℓ V U c := by
        have h6 := bondCoordinate_transfer H 1 VF (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth U)
          (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth c.1, c.2)
        rw [← h6, hVF, transferField_readAtLevel H.period_top, transferField_readAtLevel H.period_depth,
          transfer_torusBond H.period_depth c]
        rfl
      rwa [hcoord W, hcoord Wl]
  rw [e1, e2, e5, hm, ← hcard] at hs
  have h6 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e6) hcE
  have htop : 0 ≤ ℓ.κ * ℓ.threshold ^ 2 * (m : ℝ) := by positivity
  have hfine : 0 ≤ ℓ.κ * ℓ.threshold ^ 2 * ((stepHotLumps ℓ X W).card : ℝ) := by positivity
  linarith only [hs, h6, htop, hfine]
theorem cellsOfSites_thickening [NeZero n] (H : Finset (Finset (TorusSite n))) : cellsOfSites (torusFrame ℓ.side t n)
    (thickening lumpRange (H.biUnion id)) = lumpsNeighbourhood (H.image (cellsOfSites (torusFrame ℓ.side t n))) := by
  have hn : ∀ i, (torusFrame ℓ.side t n).extent i = n := fun _ => rfl
  ext c; rw [TopLevelSites.mem_cellsOfSites_iff hn]
  exact (TopLevelSites.mem_biUnion_thicken_iff hn lumpRange H c).symm
theorem isBaseChoice_transferBases (X : Finset (TorusSite (n * ℓ.side))) (W : TorusField (n * ℓ.side))
    (b : BaseChoice ℓ.side n) (h : IsBaseChoice ℓ.baseDepth (stepHotLumps ℓ X W) b) : IsBaseChoice ℓ.baseDepth
    (hotLumps ℓ.grid ℓ.threshold (sitesOfTorus (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth X)
    (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W))
    (transferBases (F := stepBlockFrame ℓ.side n) (torusFrame ℓ.side t n) b) := by
  have H := sameScale ℓ.side t n
  have hb := isBaseChoice_transfer H.symm h
  erw [stepHotLumps_eq_transfer ℓ t, transferLumps_transferLumps H.period_depth] at hb; exact hb
end FrameComparison
theorem holeSavingOnTori (hA : ActionAtLevelIsCutAction) (ℓ : StepParameters) (cE : ℝ)
    (hodd : Odd ℓ.side) (ha : 0 ≤ ℓ.coupling) (hκ : 0 ≤ ℓ.κ) (hcE : 0 ≤ cE) (hs : 0 < ℓ.threshold)
    (h₁ : RenormalizationStepParameters.HoleSavingAt ℓ.grid ℓ.coupling ℓ.κ 1 ℓ.threshold cE ℓ.baseDepth)
    (h₂ : RenormalizationStepParameters.HoleSavingAt ℓ.grid ℓ.coupling ℓ.κ (9 / 8) ℓ.threshold cE ℓ.baseDepth) :
    HoleSavingBounds ℓ cE := by
  refine ⟨?_, ?_⟩
  · intro t n _ hdvd hn H hH V W Wl b hap hleast hcold hag hbases
    obtain ⟨w1, w2, w3, -, -, -, w7, w8, -, w12⟩ :=
      TorusFrames.torusFrame_facts ℓ.side hodd n (torusFrame ℓ.side t n) rfl (fun _ => rfl)
    obtain ⟨w13, w14⟩ := w12 ℓ rfl hdvd
    have hinjS := siteOfTorusSite_injective (CongruentAdmission.torusFrame_period_succ ℓ.side t n)
    have off (X : Finset (TorusSite n)) (J : Finset (Finset (TorusSite n))) :
        cellsOfSites (torusFrame ℓ.side t n) X \ lumpsNeighbourhood (J.image (cellsOfSites (torusFrame ℓ.side t n))) =
          cellsOfSites (torusFrame ℓ.side t n) (X \ thickening lumpRange (J.biUnion id)) := by
      rw [← FrameComparison.cellsOfSites_thickening ℓ t J]; exact (Finset.image_sdiff _ _ hinjS).symm
    have e1 : cellsOffLumps (torusFrame ℓ.side t n) (H.image (cellsOfSites (torusFrame ℓ.side t n))) =
        cellsOfSites (torusFrame ℓ.side t n) (awayFromLumps H) := by
      unfold cellsOffLumps awayFromLumps; rw [← w8]; exact off _ _
    have hlumps (l) (hl : l ∈ H.image (cellsOfSites (torusFrame ℓ.side t n))) : IsLump ℓ.grid l := by
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl; exact (w13 l') (hH l' hl')
    have hw := FromThresholds.hasLumpWall_of_isCold (F := torusFrame ℓ.side t n) hodd rfl ℓ.grid hs
      (H.image (cellsOfSites (torusFrame ℓ.side t n))) (readAtLevel (torusFrame ℓ.side t n)
      (torusFrame ℓ.side t n).top V) (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl)
    have h := (h₁ (torusFrame ℓ.side t n) rfl ⟨fun _ => rfl, hn⟩).1 hdvd _ hlumps
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V) (readAtLevel (torusFrame ℓ.side t n)
      (torusFrame ℓ.side t n).depth W) (transferBases (F := stepBlockFrame ℓ.side n) (torusFrame ℓ.side t n) b)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl)
    simp only [one_mul] at h; rw [e1, w14, off] at h hw
    refine FrameComparison.holeSaving_of_working ℓ cE t hA hodd ha hκ hcE _ _ _ _
      (Finset.card_image_of_injective _ (Finset.image_injective hinjS)) V W Wl b
      (h (hw (fun hne => hcold (Finset.image_nonempty.mp hne)) ?_ ?_) ?_ hleast)
    · rw [← FrameComparison.cellsOfSites_thickening ℓ t, ← FrameComparison.cellsOfSites_thickening ℓ t]
      intro x hx y hy; obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
      have := hap x' hx' y' hy'; rwa [← w2] at this
    · rw [← FrameComparison.cellsOfSites_thickening ℓ t]
      intro bd hb z hz hd; rw [← w1, w7] at hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb; obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
      have h2 := hag c hc z' hz' (show supDist (parentBlock ℓ.side c.1) z' ≤ wallMargin from by
        rw [← w2]
        exact (w3 c.1) ▸ hd)
      have r1 := readAtLevel_siteOfTorusSite (CongruentAdmission.torusFrame_period_depth ℓ.side t n) W c.1 c.2
      exact r1.trans (h2.trans (readAtLevel_siteOfTorusSite
        (CongruentAdmission.torusFrame_period_depth ℓ.side t n) Wl c.1 c.2 :).symm)
    · rw [← w1]; exact FrameComparison.isBaseChoice_transferBases ℓ t _ W b hbases
  · intro t n _ hn V W Wl b hcold hleast hbases
    obtain ⟨w1, -, -, -, -, -, -, w8, w11, -⟩ :=
      TorusFrames.torusFrame_facts ℓ.side hodd n (torusFrame ℓ.side t n) rfl (fun _ => rfl)
    have h := (h₂ (torusFrame ℓ.side t n) rfl ⟨fun _ => rfl, hn⟩).2 (readAtLevel (torusFrame ℓ.side t n)
      (torusFrame ℓ.side t n).top V) (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth W)
      (transferBases (F := stepBlockFrame ℓ.side n) (torusFrame ℓ.side t n) b)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl) (w11 _ V hcold)
    rw [← w8] at h
    refine FrameComparison.holeSaving_of_working ℓ cE t hA hodd ha hκ hcE _ _ ∅ 0 rfl V W Wl b (h ?_ hleast)
    rw [← w1]; exact FrameComparison.isBaseChoice_transferBases ℓ t _ W b hbases
end YangMills.Construction.HoleOnTori
