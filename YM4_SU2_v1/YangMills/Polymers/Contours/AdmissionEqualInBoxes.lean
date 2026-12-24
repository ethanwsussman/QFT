import YangMills.Polymers.Contours.AttachedClustersOfAStep
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace YangMills.Construction.CongruentStates
variable {R : StepSettings.StepSetup} {n n' : ℕ} [NeZero n] [NeZero n'] {y : TorusFields.TorusSite n}
  {y' : TorusFields.TorusSite n'} {m : ℕ}
structure RecordsAgree (p : StepSettings.CoarseState R n) (p' : StepSettings.CoarseState R n')
    (y : TorusFields.TorusSite n) (y' : TorusFields.TorusSite n') (m : ℕ) : Prop where
  markAt_eq : ∀ a, TorusFields.OffsetInBox m a →
    p.markAt (y + TorusFields.siteOfInt a) = p'.markAt (y' + TorusFields.siteOfInt a)
  support_left : ∀ z, (p.markAt z).isSome → ∃ a, TorusFields.OffsetInBox m a ∧ z = y + TorusFields.siteOfInt a
  support_right : ∀ z, (p'.markAt z).isSome → ∃ a, TorusFields.OffsetInBox m a ∧ z = y' + TorusFields.siteOfInt a
variable {p : StepSettings.CoarseState R n} {p' : StepSettings.CoarseState R n'}
theorem RecordsAgree.symm (hagree : RecordsAgree p p' y y' m) : RecordsAgree p' p y' y m :=
  ⟨fun a ha => (hagree.markAt_eq a ha).symm, hagree.support_right, hagree.support_left⟩
theorem RecordsAgree.markedZone_congruent (hagree : RecordsAgree p p' y y' m) :
    TorusLumps.CongruentInBoxes p.markedZone p'.markedZone y y' m := by
  refine ⟨fun z hz => hagree.support_left z (ClusterExpansionOfAStep.mem_controlRegion.mp hz),
    fun z hz => hagree.support_right z (ClusterExpansionOfAStep.mem_controlRegion.mp hz), fun a ha => ?_⟩
  rw [ClusterExpansionOfAStep.mem_controlRegion, ClusterExpansionOfAStep.mem_controlRegion, hagree.markAt_eq a ha]
abbrev refinedCentre (R : StepSettings.StepSetup) (y : TorusFields.TorusSite n) :
    TorusFields.TorusSite (n * R.params.side) := CongruentBoxes.blockCentre R.params.side y
abbrev refinedBox (R : StepSettings.StepSetup) (m : ℕ) : ℕ := CongruentBoxes.refinedRadius R.params.side m
-- Refined
theorem mem_bondStarts_iff {S : Finset (TorusFields.TorusBond n)} {z : TorusFields.TorusSite n} :
    z ∈ S.image Prod.fst ↔ ∃ i, (z, i) ∈ S := by rw [Finset.mem_image, Prod.exists, exists_comm]; simp
variable (hL : Odd R.params.side)
include hL
theorem RecordsAgree.markAt_parentBlock (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) :
    p.markAt (TorusLumps.parentBlock R.params.side (refinedCentre R y + TorusFields.siteOfInt h)) =
      p'.markAt (TorusLumps.parentBlock R.params.side (refinedCentre R y' + TorusFields.siteOfInt h)) := by
  rw [CongruentBoxes.parentBlock_blockCentre_add, CongruentBoxes.parentBlock_blockCentre_add]
  exact hagree.markAt_eq _ ((CongruentBoxes.offsetInBox_refinedRadius_iff hL).mp hh)
theorem RecordsAgree.storedField_eq (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) (i : Fin 4) : p.storedField (refinedCentre R y +
    TorusFields.siteOfInt h) i = p'.storedField (refinedCentre R y' + TorusFields.siteOfInt h) i := by
  simp only [StepSettings.CoarseState.storedField, StepSettings.CoarseState.fieldWithStoredLinks,
    hagree.markAt_parentBlock hL hh, CongruentBoxes.siteOffset_blockCentre_add, TorusFields.trivialField]
theorem RecordsAgree.labelAt_eq (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) : p.labelAt (refinedCentre R y + TorusFields.siteOfInt h) =
      p'.labelAt (refinedCentre R y' + TorusFields.siteOfInt h) := by
  simp only [StepSettings.CoarseState.labelAt, hagree.markAt_parentBlock hL hh,
    CongruentBoxes.siteOffset_blockCentre_add]
theorem RecordsAgree.exists_offset_of_marked (hagree : RecordsAgree p p' y y' m)
    {x : TorusFields.TorusSite (n * R.params.side)} (hx : TorusLumps.parentBlock R.params.side x ∈ p.markedZone) :
    ∃ h, TorusFields.OffsetInBox (refinedBox R m) h ∧ x = refinedCentre R y + TorusFields.siteOfInt h :=
  CongruentBoxes.exists_refinedOffset_of_parentBlock hL (x := x) (hagree.support_left _ (ClusterExpansionOfAStep.mem_controlRegion.mp hx))
open ClusterExpansionOfAStep (parentBlock_mem_markedZone_of_bad parentBlock_mem_markedZone_of_label)
theorem RecordsAgree.labelSet_congruent (hagree : RecordsAgree p p' y y' m) :
    TorusLumps.CongruentInBoxes p.labelSet p'.labelSet (refinedCentre R y) (refinedCentre R y') (refinedBox R m) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun h hh => ?_⟩
  · exact hagree.exists_offset_of_marked hL (parentBlock_mem_markedZone_of_label hz)
  · exact hagree.symm.exists_offset_of_marked hL (parentBlock_mem_markedZone_of_label hz)
  · rw [ClusterExpansionOfAStep.mem_labelSet, ClusterExpansionOfAStep.mem_labelSet, hagree.labelAt_eq hL hh]
theorem RecordsAgree.labeling_eq (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) (hz : refinedCentre R y + TorusFields.siteOfInt h ∈ p.labelSet)
    (hz' : refinedCentre R y' + TorusFields.siteOfInt h ∈ p'.labelSet) : p.labeling ⟨_, hz⟩ = p'.labeling ⟨_, hz'⟩ := by
  have e1 := ClusterExpansionOfAStep.labelAt_eq_inr_labeling p ⟨_, hz⟩
  have e2 := ClusterExpansionOfAStep.labelAt_eq_inr_labeling p' ⟨_, hz'⟩
  have e3 := hagree.labelAt_eq hL hh; simp only at e1 e2
  rw [e1, e2] at e3; exact Sum.inr.inj e3
theorem RecordsAgree.mem_storedBadBonds_iff (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) (i : Fin 4) :
    ((refinedCentre R y + TorusFields.siteOfInt h, i) : TorusFields.TorusBond _) ∈ p.storedBadBonds ↔
      ((refinedCentre R y' + TorusFields.siteOfInt h, i) : TorusFields.TorusBond _) ∈ p'.storedBadBonds := by
  rw [ClusterExpansionOfAStep.mem_storedBadBonds, ClusterExpansionOfAStep.mem_storedBadBonds]
  simp only [hagree.markAt_parentBlock hL hh, CongruentBoxes.siteOffset_blockCentre_add]
theorem RecordsAgree.mem_storedFieldBonds_iff (hagree : RecordsAgree p p' y y' m) {h : Fin 4 → ℤ}
    (hh : TorusFields.OffsetInBox (refinedBox R m) h) (i : Fin 4) :
    ((refinedCentre R y + TorusFields.siteOfInt h, i) : TorusFields.TorusBond _) ∈ p.storedFieldBonds ↔
      ((refinedCentre R y' + TorusFields.siteOfInt h, i) : TorusFields.TorusBond _) ∈ p'.storedFieldBonds := by
  rw [ClusterExpansionOfAStep.mem_storedFieldBonds, ClusterExpansionOfAStep.mem_storedFieldBonds]
  simp only [hagree.markAt_parentBlock hL hh, CongruentBoxes.siteOffset_blockCentre_add]
theorem RecordsAgree.badSites_congruent (hagree : RecordsAgree p p' y y' m) :
    TorusLumps.CongruentInBoxes (p.storedBadBonds.image Prod.fst) (p'.storedBadBonds.image Prod.fst)
      (refinedCentre R y) (refinedCentre R y') (refinedBox R m) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun h hh => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    exact hagree.exists_offset_of_marked hL (parentBlock_mem_markedZone_of_bad hc)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
    exact hagree.symm.exists_offset_of_marked hL (parentBlock_mem_markedZone_of_bad hc)
  · rw [mem_bondStarts_iff, mem_bondStarts_iff]
    exact exists_congr fun i => hagree.mem_storedBadBonds_iff hL hh i
end YangMills.Construction.CongruentStates
namespace YangMills.Construction.CongruentAdmission
open BlockAverages LumpContours TorusLumps TorusFields StepSettings CongruentBoxes CongruentStates TopLevelSites
  StepCosts BlockPlaces ClusterExpansionOfAStep FiniteDifferences
section Frames
variable {n : ℕ} [NeZero n] {L : ℕ} [NeZero L]
theorem torusFrame_period_depth (L t n : ℕ) (i : Fin 4) : (torusFrame L t n).period t i = n * L := by
  simp [BlockFrame.period, torusFrame, BlockFrame.top]
theorem torusFrame_period_succ (L t n : ℕ) (i : Fin 4) : (torusFrame L t n).period (t + 1) i = n := by
  simp [BlockFrame.period, torusFrame, BlockFrame.top]
theorem torusSiteInFrame_blockSite (t : ℕ) (w : TorusSite n) (o : BlockOffset L) :
    torusSiteInFrame (torusFrame L t n) t (blockSite w o : TorusSite (n * L)) =
      cellCentre t (torusSiteInFrame (torusFrame L t n) (t + 1) w) + siteOfCoords t (refinedOffset L 0 o) := by
  rw [blockSite_eq_blockCentre_add, blockCentre_add_siteOfInt,
    torusSiteInFrame_siteOfInt (torusFrame_period_depth L t n)]
  exact BlockOffsets.siteOfCoords_blockPoint_depth (F := torusFrame L t n)
    (fun i => ((w i).cast : ℤ)) (refinedOffset L 0 o)
theorem mem_chartBonds_iff (hL : Odd L) (h2 : 2 ≤ n) (x : TorusSite (n * L)) (i : Fin 4) :
    (x, i) ∈ chartBonds L n ↔ ¬ IsTreeOffset L (refinedOffset L 0 (siteOffset x), i) := by
  have hs : ∀ i, 2 ≤ (stepBlockFrame L n).extent i := fun _ => h2
  have e : torusSiteInFrame (stepBlockFrame L n) 0 x = cellCentre 0 (torusSiteInFrame
    (stepBlockFrame L n) 1 (parentBlock L x)) + siteOfCoords 0 (refinedOffset L 0 (siteOffset x)) := by
    have := torusSiteInFrame_blockSite (n := n) (L := L) 0 (parentBlock L x) (siteOffset x)
    rwa [blockSite_parentBlock_siteOffset] at this
  simp only [chartBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.symm ▸ not_congr (isAxialTreeBond_iff (F := stepBlockFrame L n) hL hs _ _ (refinedOffset_mem_centredCube hL _) i)
end Frames
section Numbers
variable {n : ℕ}
theorem lt_of_isBlockTorusSide {ℓ : StepParameters} (hfit : ℓ.Admissible) (hb : IsBlockTorusSide ℓ n) : 2 ^ 17 < n := by
  have h1 := hb.2
  have : 2 ^ 16 * 4096 ≤ ℓ.side * ℓ.n₀ := Nat.mul_le_mul hfit.L_ge hfit.n₀_ge; omega
def localityRadius (R : StepSetup) : ℕ := 10 * R.range + 2 ^ 17
theorem localityRadius_add_side_le {R : StepSetup} (hR : R.IsWellPosed) :
    localityRadius R + R.params.side ≤ R.params.side * (R.nextRange / 2) := by
  have h1 := hR.range_le; have h2 := hR.range_ge_side
  have h3 := hR.admissible.L_ge; have h4 := Nat.mul_le_mul_right (R.nextRange / 2) h3
  unfold localityRadius; omega
end Numbers
section Small
variable {n : ℕ} [NeZero n] {y : TorusSite n} {m : ℕ}
theorem add_siteOfInt_mem_thickening {S : Finset (TorusSite n)} {z : TorusSite n} (hz : z ∈ S) {ρ : ℕ}
    {e : Fin 4 → ℤ} (he : ∀ i, |e i| ≤ (ρ : ℤ)) : z + siteOfInt e ∈ thickening ρ S :=
  (mem_thickening _ _ _).mpr ⟨z, hz, by
    rw [supDist_comm]
    exact TorusFields.supDist_add_le_of_offsetInBox _ he⟩
theorem ballsInBox_of_thickening_subset {S X : Finset (TorusSite n)} {ρ : ℕ} (hn : 2 * m + 2 < n)
    (hX : ∀ x ∈ X, ∃ a, OffsetInBox m a ∧ x = y + siteOfInt a) (h : thickening ρ S ⊆ X) : BallsInBox y m S ρ :=
  fun a ha hz => offsetInBox_add_of_ball_subset hn hX ha rfl fun e he => h (add_siteOfInt_mem_thickening hz he)
theorem mem_coreBlocks_iff {L r : ℕ} [NeZero L] {θ : Finset (TorusSite (n * L))} {w : TorusSite n} :
    w ∈ coreBlocks L r θ ↔ ∃ x ∈ thickening (4 * r) θ, parentBlock L x = w := by
  rw [ClusterExpansionOfAStep.mem_coreBlocks_iff_exists]
  exact exists_congr fun x => (and_congr Iff.rfl (mem_thickening (4 * r) θ x).symm).trans and_comm
theorem dvd_cast_intCast_mul {L : ℕ} [NeZero L] (c : ℤ) : (L : ℤ) ∣ ((((L : ℤ) * c : ℤ) : ZMod (n * L)).cast : ℤ) := by
  rw [Int.dvd_iff_emod_eq_zero, cast_intCast_emod, ← Int.dvd_iff_emod_eq_zero]; exact dvd_mul_right _ _
end Small
theorem frameHotLumpSites_eq_hotLumpsOn {n : ℕ} [NeZero n] (ℓ : StepParameters) (S : Finset (TorusSite (n * ℓ.side)))
    (W : TorusField (n * ℓ.side)) : frameHotLumpSites ℓ S W = hotLumpsOn ℓ S W := by
  unfold frameHotLumpSites frameHotLumps hotLumpsOn HoleOnTori.stepHotLumps HoleOnTori.topHotLumps
  rw [Nat.mul_div_cancel _ (NeZero.pos ℓ.side)]
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n'] {V : TorusField n} {V' : TorusField n'}
  {X : Finset (TorusSite n)} {X' : Finset (TorusSite n')} {p : CoarseState R n} {p' : CoarseState R n'}
  {y : TorusSite n} {y' : TorusSite n'} {m : ℕ}
/-- Passing to parent blocks preserves matching of the thickened supports. -/
theorem coreBlocks_congruent {L r : ℕ} [NeZero L] {S : Finset (TorusSite (n * L))}
    {S' : Finset (TorusSite (n' * L))} (hodd : Odd L) (hn : 2 * m + 2 < n) (hn' : 2 * m + 2 < n')
    (hw : CongruentInBoxes (thickening (4 * r) S) (thickening (4 * r) S') (blockCentre L y)
    (blockCentre L y') (refinedRadius L m)) : CongruentInBoxes (coreBlocks L r S) (coreBlocks L r S') y y' m := by
  refine congruentInBoxes_of_lifts hn hn' (@fun w hw' => ?_) (@fun w hw' => ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_coreBlocks_iff.mp hw'; obtain ⟨h, hh, rfl⟩ := hw.1 x hx
    exact ⟨_, (offsetInBox_refinedRadius_iff hodd).mp hh, parentBlock_blockCentre_add _ _,
      mem_coreBlocks_iff.mpr ⟨_, (hw.2.2 h hh).mp hx, parentBlock_blockCentre_add _ _⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_coreBlocks_iff.mp hw'; obtain ⟨h, hh, rfl⟩ := hw.2.1 x hx
    exact ⟨_, (offsetInBox_refinedRadius_iff hodd).mp hh, parentBlock_blockCentre_add _ _,
      mem_coreBlocks_iff.mpr ⟨_, (hw.2.2 h hh).mpr hx, parentBlock_blockCentre_add _ _⟩⟩
theorem sameBlockPosition_blockCentre {ℓ : StepParameters} (y : TorusSite n) (y' : TorusSite n') :
    SameBlockPosition ℓ (blockCentre ℓ.side y) (blockCentre ℓ.side y') := fun i =>
  Int.emod_eq_zero_of_dvd (dvd_sub (dvd_cast_intCast_mul _) (dvd_cast_intCast_mul _))
structure MatchedRecords (R : StepSetup) (V : TorusField n) (V' : TorusField n') (X : Finset (TorusSite n))
    (X' : Finset (TorusSite n')) (p : CoarseState R n) (p' : CoarseState R n') (y : TorusSite n) (y' : TorusSite n')
    (m : ℕ) : Prop where
  wellPosed : R.IsWellPosed
  isBlockTorusSide : IsBlockTorusSide R.params n
  isBlockTorusSide' : IsBlockTorusSide R.params n'
  box_lt : 2 * m + 2 < n
  box_lt' : 2 * m + 2 < n'
  sameBlock : SameBlockPosition R.params y y'
  congruent : CongruentInBoxes X X' y y' m
  agree : FieldsAgreeOnSet V V' y y' m X
  recordsAgree : RecordsAgree p p' y y' m
namespace MatchedRecords
variable (K : MatchedRecords R V V' X X' p p' y y' m)
include K
theorem symm : MatchedRecords R V' V X' X p' p y' y m :=
  ⟨K.wellPosed, K.isBlockTorusSide', K.isBlockTorusSide, K.box_lt', K.box_lt, sameBlockPosition_symm K.sameBlock,
    congruentInBoxes_symm K.congruent, fieldsAgreeOnSet_symm K.congruent K.agree, K.recordsAgree.symm⟩
theorem side_odd : Odd R.params.side := K.wellPosed.admissible.L_odd
theorem refinedBox_lt : 2 * refinedBox R m + 2 < n * R.params.side := refinedRadius_lt_side K.side_odd K.box_lt
theorem two_le : 2 ≤ n := by have := K.box_lt; omega
theorem lt_refinedSide : 2 ^ 17 < n * R.params.side :=
  (lt_of_isBlockTorusSide K.wellPosed.admissible K.isBlockTorusSide).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))
variable (A : p.IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X)
include A
theorem markedZone_subset : p.markedZone ⊆ X := fun z hz => A.eq_thickening.symm ▸ subset_thickening_self _ _ hz
theorem ballsInBox_controlRegion : BallsInBox y m p.markedZone (R.nextRange / 2) :=
  ballsInBox_of_thickening_subset K.box_lt K.congruent.1 (le_of_eq A.eq_thickening.symm)
theorem congruent_hotNeighbourhood :
    CongruentInBoxes (hotNeighbourhoodOn R X V) (hotNeighbourhoodOn R X' V') y y' m := by
  have hfit := K.wellPosed.admissible
  have hr := K.wellPosed.nextRange_ge
  have hb : BallsInBox y m ((hotLumpsOn R.params X V).biUnion id) (2 * R.nextRange) :=
    ballsInBox_of_thickening_subset K.box_lt K.congruent.1 (fun _ h => K.markedZone_subset A (A.subset_dataZone h))
  refine congruentInBoxes_thickening K.box_lt K.box_lt' (congruentInBoxes_hotLumps hfit K.isBlockTorusSide.1
    K.isBlockTorusSide'.1 (lt_of_isBlockTorusSide hfit K.isBlockTorusSide)
    (lt_of_isBlockTorusSide hfit K.isBlockTorusSide') K.box_lt K.box_lt' K.sameBlock K.congruent K.agree ?_) hb
  exact hb.mono (Finset.Subset.refl _) (by omega)
theorem eq_thickening' : X' = thickening (R.nextRange / 2) p'.markedZone := by
  have h := K.congruent; rw [A.eq_thickening] at h
  exact eq_of_congruentInBoxes_of_congruentInBoxes h
    (congruentInBoxes_thickening K.box_lt K.box_lt' K.recordsAgree.markedZone_congruent (K.ballsInBox_controlRegion A))
theorem congruent_sitesInBlocks : CongruentInBoxes (sitesInBlocks R.params.side p.markedZone)
    (sitesInBlocks R.params.side p'.markedZone) (refinedCentre R y) (refinedCentre R y') (refinedBox R m) :=
  congruentInBoxes_sitesInBlocks K.side_odd K.recordsAgree.markedZone_congruent
theorem ballsInBox_sitesInBlocks' :
    BallsInBox (refinedCentre R y) (refinedBox R m) (sitesInBlocks R.params.side p.markedZone) (localityRadius R) :=
  ballsInBox_sitesInBlocks K.side_odd (localityRadius_add_side_le K.wellPosed) (K.ballsInBox_controlRegion A)
theorem congruent_clusterSites : CongruentInBoxes (clusterSites p.storedBadBonds p.labelSet (hotNeighbourhoodOn R X V))
    (clusterSites p'.storedBadBonds p'.labelSet (hotNeighbourhoodOn R X' V')) (refinedCentre R y) (refinedCentre R y')
      (refinedBox R m) :=
  congruentInBoxes_union (congruentInBoxes_union (K.recordsAgree.badSites_congruent K.side_odd)
    (K.recordsAgree.labelSet_congruent K.side_odd)) (congruentInBoxes_sitesInBlocks K.side_odd (K.congruent_hotNeighbourhood A))
theorem ballsInBox_clusterSites (ρ : ℕ) (hρ : ρ ≤ localityRadius R) :
    BallsInBox (refinedCentre R y) (refinedBox R m) (clusterSites p.storedBadBonds p.labelSet (hotNeighbourhoodOn R X V)) ρ := by
  rw [clusterSites, ← A.attached_eq]
  refine (K.ballsInBox_sitesInBlocks' A).mono (fun z hz => CongruentBoxes.mem_sitesInBlocks.mpr ?_) hρ
  rw [← A.storedBlocks_eq]; exact ClusterExpansionOfAStep.parentBlock_mem_storedBlocks _ _ _ _ hz
theorem attached_eq' : attachedSites R.params.side R.range p'.storedBadBonds p'.labelSet (hotNeighbourhoodOn R X' V') =
      clusterSites p'.storedBadBonds p'.labelSet (hotNeighbourhoodOn R X' V') := by
  refine Finset.Subset.antisymm (attachedSites_subset _ _ _ _) fun z hz => ?_
  have hU := K.congruent_clusterSites A
  have hd := K.ballsInBox_clusterSites A (10 * R.range) (by unfold localityRadius; omega)
  have hB := congruentInBoxes_sitesInBlocks K.side_odd (K.congruent_hotNeighbourhood A)
  obtain ⟨a, ha, rfl⟩ := hU.2.1 z hz
  have h := (hU.2.2 a ha).mpr hz; rw [clusterSites, ← A.attached_eq] at h
  obtain ⟨K₀, hK, hzK, w, hw⟩ := (mem_attachedSites_iff _ _ _ _).mp h
  obtain ⟨K', hK', hs⟩ := exists_congruent_component K.refinedBox_lt K.symm.refinedBox_lt hU hd hK
  obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw; obtain ⟨b, hb, rfl⟩ := hB.1 w hw2
  exact (mem_attachedSites_iff _ _ _ _).mpr ⟨K', hK', (hs.2.2 a ha).mp hzK, _,
    Finset.mem_inter.mpr ⟨(hs.2.2 b hb).mp hw1, (hB.2.2 b hb).mp hw2⟩⟩
theorem mem_bondsOverBlocks_iff {h : Fin 4 → ℤ} (hh : OffsetInBox (refinedBox R m) h)
    (hin : refinedCentre R y + siteOfInt h ∈ sitesInBlocks R.params.side p.markedZone) (i : Fin 4) :
    ((refinedCentre R y + siteOfInt h, i) : TorusBond _) ∈ bondsOverBlocks R.params.side p.markedZone ↔
      ((refinedCentre R y' + siteOfInt h, i) : TorusBond _) ∈ bondsOverBlocks R.params.side p'.markedZone := by
  have hS := K.congruent_sitesInBlocks A
  have hd := K.ballsInBox_sitesInBlocks' A h hh hin (Pi.single i 1) (fun k => by
    exact (PeriodicLattice.IsometryInvariance.abs_single_one_le i k).trans (by unfold localityRadius; omega))
  have e₁ := hS.2.2 h hh; have e₂ := hS.2.2 _ hd
  rw [CongruentBoxes.mem_sitesInBlocks, CongruentBoxes.mem_sitesInBlocks] at e₁ e₂
  simp only [bondsOverBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [unitStep_eq_siteOfInt, unitStep_eq_siteOfInt, ← add_siteOfInt_add, ← add_siteOfInt_add, e₁, e₂]
theorem mem_markedBonds_iff {h : Fin 4 → ℤ} (hh : OffsetInBox (refinedBox R m) h) (i : Fin 4) :
    ((refinedCentre R y + siteOfInt h, i) : TorusBond _) ∈ markedBonds R (hotNeighbourhoodOn R X V) ↔
      ((refinedCentre R y' + siteOfInt h, i) : TorusBond _) ∈ markedBonds R (hotNeighbourhoodOn R X' V') := by
  simp only [markedBonds, Finset.mem_filter, mem_chartBonds_iff K.side_odd K.two_le,
    mem_chartBonds_iff K.side_odd K.symm.two_le, siteOffset_blockCentre_add, parentBlock_blockCentre_add]
  rw [(K.congruent_hotNeighbourhood A).2.2 _ ((offsetInBox_refinedRadius_iff K.side_odd).mp hh)]
theorem storedFieldBonds_eq' : p'.storedFieldBonds = bondsOverBlocks R.params.side p'.markedZone := by
  have hS := K.congruent_sitesInBlocks A; have hodd := K.side_odd
  ext ⟨x, i⟩
  constructor <;> intro hc
  · obtain ⟨s, hs, -⟩ := ClusterExpansionOfAStep.mem_storedFieldBonds.mp hc
    obtain ⟨h, hh, rfl⟩ := K.recordsAgree.symm.exists_offset_of_marked hodd (x := x)
      (mem_controlRegion.mpr (Option.isSome_iff_exists.mpr ⟨s, hs⟩))
    have h1 := (K.recordsAgree.mem_storedFieldBonds_iff hodd hh i).mpr hc; rw [A.fieldBonds_eq] at h1
    have hin : refinedCentre R y + siteOfInt h ∈ sitesInBlocks R.params.side p.markedZone :=
      CongruentBoxes.mem_sitesInBlocks.mpr (Finset.mem_filter.mp h1).2.1
    exact (K.mem_bondsOverBlocks_iff A hh hin i).mp h1
  · have hx : x ∈ sitesInBlocks R.params.side p'.markedZone := CongruentBoxes.mem_sitesInBlocks.mpr (Finset.mem_filter.mp hc).2.1
    obtain ⟨h, hh, rfl⟩ := hS.2.1 x hx
    have h1 := (K.mem_bondsOverBlocks_iff A hh ((hS.2.2 h hh).mpr hx) i).mpr hc
    rw [← A.fieldBonds_eq] at h1; exact (K.recordsAgree.mem_storedFieldBonds_iff hodd hh i).mp h1
theorem storedBadBonds_subset' : p'.storedBadBonds ⊆ markedBonds R (hotNeighbourhoodOn R X' V') := by
  rintro ⟨x, i⟩ hc; have hodd := K.side_odd
  obtain ⟨h, hh, rfl⟩ := K.recordsAgree.symm.exists_offset_of_marked hodd (parentBlock_mem_markedZone_of_bad hc)
  exact (K.mem_markedBonds_iff A hh i).mp (A.badBonds_subset ((K.recordsAgree.mem_storedBadBonds_iff hodd hh i).mpr hc))
theorem agree_storedField (S : Finset (TorusSite (n * R.params.side))) :
    FieldsAgreeOnSet p.storedField p'.storedField (refinedCentre R y) (refinedCentre R y') (refinedBox R m) S :=
  fun b hb _ _ => K.recordsAgree.storedField_eq K.side_odd hb.1 b.2
omit A in
theorem side_dvd_refined : R.params.side ∣ n * R.params.side := Dvd.intro_left _ rfl
theorem ballsInBox_labelSet (ρ : ℕ) (hρ : ρ ≤ localityRadius R) : BallsInBox
    (refinedCentre R y) (refinedBox R m) p.labelSet ρ := (K.ballsInBox_sitesInBlocks' A).mono
    (fun _ hz => CongruentBoxes.mem_sitesInBlocks.mpr (parentBlock_mem_markedZone_of_label hz)) hρ
theorem ballsInBox_frameHotLumps (ρ : ℕ) (hρ : ρ ≤ localityRadius R) : BallsInBox (refinedCentre R y) (refinedBox R m)
      ((frameHotLumpSites R.params (sitesInBlocks R.params.side p.markedZone) p.storedField).biUnion id) ρ :=
  (K.ballsInBox_labelSet A ρ hρ).mono (fun _ hz => A.hotHull_subset (subset_thickening_self _ _ hz)) le_rfl
theorem congruent_frameHotLumps :
    CongruentInBoxes ((frameHotLumpSites R.params (sitesInBlocks R.params.side p.markedZone) p.storedField).biUnion id)
      ((frameHotLumpSites R.params (sitesInBlocks R.params.side p'.markedZone) p'.storedField).biUnion id)
      (refinedCentre R y) (refinedCentre R y') (refinedBox R m) := by
  have hd := K.ballsInBox_frameHotLumps A (2 ^ 15) (by unfold localityRadius; omega)
  rw [frameHotLumpSites_eq_hotLumpsOn] at hd
  rw [frameHotLumpSites_eq_hotLumpsOn, frameHotLumpSites_eq_hotLumpsOn]
  exact congruentInBoxes_hotLumps K.wellPosed.admissible K.side_dvd_refined K.symm.side_dvd_refined K.lt_refinedSide
    K.symm.lt_refinedSide K.refinedBox_lt K.symm.refinedBox_lt (sameBlockPosition_blockCentre y y')
    (K.congruent_sitesInBlocks A) (K.agree_storedField A _)
    hd
theorem component_meets' : ∀ Xc ∈ chainComponents R.range p'.labelSet,
    ∃ l ∈ frameHotLumpSites R.params (sitesInBlocks R.params.side p'.markedZone) p'.storedField,
      (open Classical in (l ∩ Xc).Nonempty) := fun Xc' hX' => by
  obtain ⟨Xc, hXc, hs⟩ := exists_congruent_component_symm K.refinedBox_lt K.symm.refinedBox_lt
    (K.recordsAgree.labelSet_congruent K.side_odd)
    (K.ballsInBox_labelSet A R.range (by unfold localityRadius; omega)) hX'
  obtain ⟨l, hl, u, hu⟩ := A.component_meets Xc hXc
  obtain ⟨hul, huX⟩ := Finset.mem_inter.mp hu
  obtain ⟨h, hh, rfl⟩ := hs.1 u huX
  have h1 := ((K.congruent_frameHotLumps A).2.2 h hh).mp (Finset.mem_biUnion.mpr ⟨l, hl, hul⟩)
  exact match Finset.mem_biUnion.mp h1 with | ⟨l', hl', hul'⟩ => ⟨l', hl', _, Finset.mem_inter.mpr ⟨hul', (hs.2.2 h hh).mp huX⟩⟩
theorem isAdmissibleOn' : p'.IsAdmissibleCoarseState (hotNeighbourhoodOn R X' V') X' where
  eq_thickening := K.eq_thickening' A
  isCore_eq := fun z s hs => by
    obtain ⟨a, ha, rfl⟩ := K.recordsAgree.support_right z (by simp [hs])
    exact (A.isCore_eq _ _ ((K.recordsAgree.markAt_eq a ha).trans hs)).trans
      (decide_eq_decide.mpr ((K.congruent_hotNeighbourhood A).2.2 a ha))
  subset_dataZone := subset_of_congruentInBoxes (K.congruent_hotNeighbourhood A)
    K.recordsAgree.markedZone_congruent A.subset_dataZone
  badBonds_subset := K.storedBadBonds_subset' A
  fieldBonds_eq := K.storedFieldBonds_eq' A
  attached_eq := K.attached_eq' A
  storedBlocks_eq := by
    refine eq_of_congruentInBoxes_of_eq (congruentInBoxes_union (K.congruent_hotNeighbourhood A) ?_)
      K.recordsAgree.markedZone_congruent A.storedBlocks_eq
    rw [K.attached_eq' A, A.attached_eq]
    exact coreBlocks_congruent K.side_odd K.box_lt K.box_lt'
      (congruentInBoxes_thickening K.refinedBox_lt K.symm.refinedBox_lt (K.congruent_clusterSites A)
        (K.ballsInBox_clusterSites A (4 * R.range) (by unfold localityRadius; omega)))
  hotHull_subset := subset_of_congruentInBoxes
    (congruentInBoxes_thickening K.refinedBox_lt K.symm.refinedBox_lt (K.congruent_frameHotLumps A)
      (K.ballsInBox_frameHotLumps A (2 * R.range) (by unfold localityRadius; omega)))
    (K.recordsAgree.labelSet_congruent K.side_odd) A.hotHull_subset
  component_meets := K.component_meets' A
theorem prod_clusterFactor_eq : ∏ Xc ∈ chainComponents R.range p.labelSet, R.clusterFactor
    (n * R.params.side) p.storedField p.labelSet p.labeling Xc = ∏ Xc ∈ chainComponents R.range p'.labelSet,
    R.clusterFactor (n' * R.params.side) p'.storedField p'.labelSet p'.labeling Xc := by
  have hl := K.recordsAgree.labelSet_congruent K.side_odd
  have hd := K.ballsInBox_labelSet A R.range (by unfold localityRadius; omega)
  refine prod_congruent_components K.refinedBox_lt K.symm.refinedBox_lt hl hd _ _ fun a ha b hb hr => ?_
  exact K.wellPosed.hasExpansions.2.one_rule _ _ (IsBlockTorusSide.mul_side K.isBlockTorusSide)
    (IsBlockTorusSide.mul_side K.isBlockTorusSide') _ _ _ _ _ _ a b (refinedCentre R y) (refinedCentre R y')
    (refinedBox R m) K.refinedBox_lt K.symm.refinedBox_lt ha hb (sameBlockPosition_blockCentre y y') hr
    (K.agree_storedField A a) (fun h hh hz hz' _ => K.recordsAgree.labeling_eq K.side_odd hh hz hz')
end MatchedRecords
end YangMills.Construction.CongruentAdmission
end
