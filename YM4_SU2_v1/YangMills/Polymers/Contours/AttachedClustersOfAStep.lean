import YangMills.Polymers.Contours.OffsetsOfABlock
import YangMills.Polymers.Contours.StatesOfGivenShapes
import YangMills.Polymers.Contours.LabelDataOfAStep
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace YangMills.Construction.ClusterExpansionOfAStep
open MeasureTheory Set LumpContours TorusFields TorusLumps StepSettings StepCosts BlockPlaces
open BlockAverages hiding unitStep
section Clusters
variable {n L : ℕ} [NeZero n] [NeZero L]
alias mem_sitesInBlocks := CongruentBoxes.mem_sitesInBlocks
variable (r : ℕ) (bad : Finset (TorusBond (n * L))) (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n))
abbrev clusterSites : Finset (TorusSite (n * L)) := bad.image Prod.fst ∪ Yt ∪ sitesInBlocks L C
theorem clusterSites_cut (P : TorusSite n → Prop) {B B' : Finset (TorusBond (n * L))}
    {Y Y' : Finset (TorusSite (n * L))} {C C' : Finset (TorusSite n)} (hb : ∀ b, b ∈ B' ↔ b ∈ B ∧ P
    (parentBlock L b.1)) (hy : ∀ z, z ∈ Y' ↔ z ∈ Y ∧ P (parentBlock L z)) (hc : ∀ y, y ∈ C' ↔ y ∈ C ∧ P y)
    (u : TorusSite (n * L)) : u ∈ clusterSites B' Y' C' ↔ u ∈ clusterSites B Y C ∧ P (parentBlock L u) := by
  simp only [clusterSites, Finset.mem_union, mem_sitesInBlocks, hy, hc, or_and_right]
  refine or_congr (or_congr ?_ Iff.rfl) Iff.rfl
  simp only [Finset.mem_image, hb]; constructor
  · rintro ⟨b, ⟨hb, hp⟩, rfl⟩; exact ⟨⟨b, hb, rfl⟩, hp⟩
  · rintro ⟨⟨b, hb, rfl⟩, hp⟩; exact ⟨b, ⟨hb, hp⟩, rfl⟩
theorem mem_attachedSites_iff {z : TorusSite (n * L)} : z ∈ attachedSites L r bad Yt C ↔
      ∃ X ∈ chainComponents (10 * r) (clusterSites bad Yt C), z ∈ X ∧ (X ∩ sitesInBlocks L C).Nonempty := by
  simp only [attachedSites, clusterComponents, clusterSites, Finset.mem_biUnion, Finset.mem_filter,
    id, and_assoc, and_left_comm, and_comm]
theorem attachedSites_subset : attachedSites L r bad Yt C ⊆ clusterSites bad Yt C := fun {z} hz => by
  obtain ⟨X, hX, hzX, -⟩ := (mem_attachedSites_iff r bad Yt C).mp hz; exact subset_of_mem_chainComponents hX hzX
theorem sitesInBlocks_subset_attachedSites : sitesInBlocks L C ⊆ attachedSites L r bad Yt C := by
  intro z hz; have hzS : z ∈ clusterSites bad Yt C := Finset.mem_union_right _ hz
  obtain ⟨X, hX, hzX⟩ := exists_mem_chainComponents (r := 10 * r) hzS
  exact (mem_attachedSites_iff r bad Yt C).mpr ⟨X, hX, hzX, z, Finset.mem_inter.mpr ⟨hzX, hz⟩⟩
theorem mem_attachedSites_of_supDist_le {z u : TorusSite (n * L)} (hz : z ∈ attachedSites L r bad Yt C)
    (hu : u ∈ clusterSites bad Yt C) (hd : supDist z u ≤ 10 * r) : u ∈ attachedSites L r bad Yt C := by
  obtain ⟨X, hX, hzX, hne⟩ := (mem_attachedSites_iff r bad Yt C).mp hz
  exact (mem_attachedSites_iff r bad Yt C).mpr ⟨X, hX, mem_of_chainConnected_of_mem_chainComponents hX hzX hu
    (chainConnected_of_supDist_le (subset_of_mem_chainComponents hX hzX) hu hd), hne⟩
theorem mem_storedBlocks_iff {y : TorusSite n} : y ∈ storedBlocks L r bad Yt C ↔
      ∃ p : TorusSite (n * L), parentBlock L p = y ∧ ∃ z ∈ attachedSites L r bad Yt C, supDist p z ≤ 4 * r := by
  rw [storedBlocks]; exact mem_union_coreBlocks_iff (sitesInBlocks_subset_attachedSites r bad Yt C)
theorem parentBlock_mem_storedBlocks_of_near {z u : TorusSite (n * L)} (hz : z ∈ attachedSites L r bad Yt C)
    (hd : supDist u z ≤ 4 * r) : parentBlock L u ∈ storedBlocks L r bad Yt C := by
  exact (mem_storedBlocks_iff r bad Yt C).mpr ⟨u, rfl, z, hz, hd⟩
theorem parentBlock_mem_storedBlocks {z : TorusSite (n * L)} (hz : z ∈ attachedSites L r bad Yt C) :
    parentBlock L z ∈ storedBlocks L r bad Yt C :=
  parentBlock_mem_storedBlocks_of_near r bad Yt C hz (by rw [supDist_self]; omega)
theorem attached_path_to_core {u : TorusSite (n * L)} (hu : u ∈ attachedSites L r bad Yt C) :
    ∃ v ∈ sitesInBlocks L C, ChainConnected (10 * r) (clusterSites bad Yt C) u v := by
  obtain ⟨X, hX, huX, v, hv⟩ := (mem_attachedSites_iff r bad Yt C).mp hu
  obtain ⟨hvX, hvC⟩ := Finset.mem_inter.mp hv; exact ⟨v, hvC, chainConnected_of_mem_chainComponents hX huX hvX⟩
theorem attached_near_stored (hL : 2 ^ 16 ≤ L) {z : TorusSite n} (hz : z ∈ storedBlocks L r bad Yt C) :
    ∃ a ∈ attachedSites L r bad Yt C, supDist z (parentBlock L a) ≤ 4 * r / 65536 + 1 := by
  obtain ⟨x, rfl, a, ha, hxa⟩ := (mem_storedBlocks_iff r bad Yt C).mp hz
  exact ⟨a, ha, (TorusBalls.supDist_parentBlock_le_div_add_one L x a).trans
    (Nat.add_le_add_right ((Nat.div_le_div_right hxa).trans (Nat.div_le_div_left hL (by norm_num))) _)⟩
theorem attached_chain_parents {r' : ℕ} (hL : 2 ^ 16 ≤ L) (hrr : r ≤ r' + 1) (hr' : 2 ^ 16 ≤ r')
    (u : TorusSite (n * L)) (hu : u ∈ attachedSites L r bad Yt C) (v : TorusSite (n * L))
    (huv : ChainConnected (10 * r) (clusterSites bad Yt C) u v) : v ∈ attachedSites L r bad Yt C ∧
      ChainConnected r' (coarseHull L r r' bad Yt C) (parentBlock L u) (parentBlock L v) := by
  have mem (a) (ha : a ∈ attachedSites L r bad Yt C) : parentBlock L a ∈ coarseHull L r r' bad Yt C :=
    subset_thickening_self _ _ (parentBlock_mem_storedBlocks r bad Yt C ha)
  induction huv with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    have hv := mem_attachedSites_of_supDist_le r bad Yt C ih.1 hs.2.1 hs.2.2
    refine ⟨hv, ih.2.trans (chainConnected_of_supDist_le (mem _ ih.1) (mem _ hv) ?_)⟩
    refine (TorusBalls.supDist_parentBlock_le_div_add_one L _ _).trans ?_
    have hd := (Nat.div_le_div_right (c := L) hs.2.2).trans (Nat.div_le_div_left hL (by norm_num)); omega
theorem mem_attachedSites_of_parentBlock_mem (hL : L ≤ 6 * r) {u : TorusSite (n * L)} (hu : u ∈ clusterSites bad Yt C)
    (hb : parentBlock L u ∈ storedBlocks L r bad Yt C) : u ∈ attachedSites L r bad Yt C := by
  obtain ⟨v, hvb, t, ht, hvt⟩ := (mem_storedBlocks_iff r bad Yt C).mp hb
  refine mem_attachedSites_of_supDist_le r bad Yt C ht hu ?_
  have h1 := BlockPlaces.sameParent_supDist_le hvb
  have h2 := supDist_triangle_left t v u; omega
end Clusters
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- Parts
theorem markAt_restrict (q : CoarseState R n) (X : Finset (TorusSite n)) (y : TorusSite n) :
    (q.restrict X).markAt y = open Classical in if y ∈ X then q.markAt y else none := by
  by_cases hX : y ∈ X <;> by_cases hy : y ∈ q.1 <;>
    simp [CoarseState.markAt, CoarseState.restrict, hy, hX]
theorem mem_controlRegion {q : CoarseState R n} {y : TorusSite n} : y ∈ q.markedZone ↔ (q.markAt y).isSome := by
  simp only [CoarseState.markedZone, Finset.mem_filter, and_iff_right_iff_imp]; intro h
  by_contra hy; rw [markAt_of_not_mem hy] at h; simp at h
theorem mem_controlRegion_restrict {q : CoarseState R n} {X : Finset (TorusSite n)} {y : TorusSite n} :
    y ∈ (q.restrict X).markedZone ↔ y ∈ q.markedZone ∧ y ∈ X := by
  rw [mem_controlRegion, mem_controlRegion, markAt_restrict]
  by_cases hX : y ∈ X <;> simp [hX]
theorem labelAt_restrict (q : CoarseState R n) (X : Finset (TorusSite n)) (z : TorusSite (n * R.params.side)) :
    (q.restrict X).labelAt z =
      open Classical in if parentBlock R.params.side z ∈ X then q.labelAt z else Sum.inl () := by
  simp only [CoarseState.labelAt, markAt_restrict]
  by_cases hX : parentBlock R.params.side z ∈ X <;> simp [hX]
theorem mem_labelSet_restrict {q : CoarseState R n} {X : Finset (TorusSite n)} {z : TorusSite (n * R.params.side)} :
    z ∈ (q.restrict X).labelSet ↔ z ∈ q.labelSet ∧ parentBlock R.params.side z ∈ X := by
  rw [mem_labelSet, mem_labelSet, labelAt_restrict]
  by_cases hX : parentBlock R.params.side z ∈ X <;> simp [hX]
theorem mem_storedBadBonds {q : CoarseState R n} {c : TorusBond (n * R.params.side)} :
    c ∈ q.storedBadBonds ↔ ∃ s, q.markAt (parentBlock R.params.side c.1) = some s ∧
      s.badBond (siteOffset c.1, c.2) = true := by simp [CoarseState.storedBadBonds]
theorem parentBlock_mem_markedZone_of_label {q : CoarseState R n} {z : TorusSite (n * R.params.side)}
    (hz : z ∈ q.labelSet) : parentBlock R.params.side z ∈ q.markedZone := by
  refine mem_controlRegion.mpr (Decidable.byContradiction fun h => ?_)
  exact mem_labelSet.mp hz (labelAt_of_decorationAt_none (Option.not_isSome_iff_eq_none.mp h))
theorem parentBlock_mem_markedZone_of_bad {q : CoarseState R n} {c : TorusBond (n * R.params.side)}
    (hc : c ∈ q.storedBadBonds) : parentBlock R.params.side c.1 ∈ q.markedZone := by
  obtain ⟨s, hs, -⟩ := mem_storedBadBonds.mp hc
  exact mem_controlRegion.mpr (Option.isSome_iff_exists.mpr ⟨s, hs⟩)
theorem mem_storedBadBonds_restrict {q : CoarseState R n} {X : Finset (TorusSite n)}
    {c : TorusBond (n * R.params.side)} :
    c ∈ (q.restrict X).storedBadBonds ↔ c ∈ q.storedBadBonds ∧ parentBlock R.params.side c.1 ∈ X := by
  rw [mem_storedBadBonds, mem_storedBadBonds, markAt_restrict]
  by_cases hX : parentBlock R.params.side c.1 ∈ X <;> simp [hX]
theorem mem_storedFieldBonds {q : CoarseState R n} {c : TorusBond (n * R.params.side)} :
    c ∈ q.storedFieldBonds ↔ ∃ s, q.markAt (parentBlock R.params.side c.1) = some s ∧
      s.linkValue (siteOffset c.1, c.2) ≠ Sum.inl () := by simp [CoarseState.storedFieldBonds]
theorem mem_storedFieldBonds_restrict {q : CoarseState R n} {X : Finset (TorusSite n)}
    {c : TorusBond (n * R.params.side)} :
    c ∈ (q.restrict X).storedFieldBonds ↔ c ∈ q.storedFieldBonds ∧ parentBlock R.params.side c.1 ∈ X := by
  rw [mem_storedFieldBonds, mem_storedFieldBonds, markAt_restrict]
  by_cases hX : parentBlock R.params.side c.1 ∈ X <;> simp [hX]
-- Ext
theorem coarseState_ext (q q' : CoarseState R n) (h1 : q.1 = q'.1) (h2 : ∀ y, q.markAt y = q'.markAt y) : q = q' := by
  obtain ⟨Y, ω⟩ := q; obtain ⟨Y', ω'⟩ := q'
  simp only at h1; subst h1
  refine congrArg (Sigma.mk Y) (funext fun y => ?_)
  have h3 := h2 y; simp only [CoarseState.markAt, dif_pos y.2] at h3
  rcases ha : ω y with ⟨⟩ | s <;> rcases hb : ω' y with ⟨⟩ | s' <;>
    simpa [ha, hb] using h3
section Case
variable (C : Finset (TorusSite n)) (W : TorusField (n * R.params.side))
  (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
  (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
theorem storedBlocks_subset_coarseHull : storedBlocks R.params.side R.range bad Yt C ⊆
    coarseHull R.params.side R.range R.nextRange bad Yt C := subset_thickening_self _ _
theorem markAt_coarseStateOf (y : TorusSite n) :
    (coarseStateOf R C W Yt ωt bad b).markAt y = open Classical in
      if y ∈ storedBlocks R.params.side R.range bad Yt C then
        some (blockConfigAt R C (storedBlocks R.params.side R.range bad Yt C) W Yt ωt bad b y) else none := by
  by_cases hy : y ∈ storedBlocks R.params.side R.range bad Yt C
  · simp [CoarseState.markAt, coarseStateOf, hy, storedBlocks_subset_coarseHull C Yt bad hy]
  · by_cases hm : y ∈ coarseHull R.params.side R.range R.nextRange bad Yt C <;>
      simp [CoarseState.markAt, coarseStateOf, hy, hm]
theorem markedZone_coarseStateOf :
    (coarseStateOf R C W Yt ωt bad b).markedZone = storedBlocks R.params.side R.range bad Yt C := by
  ext y; rw [mem_controlRegion, markAt_coarseStateOf]
  by_cases hy : y ∈ storedBlocks R.params.side R.range bad Yt C <;> simp [hy]
theorem labelAt_coarseStateOf (z : TorusSite (n * R.params.side)) :
    (coarseStateOf R C W Yt ωt bad b).labelAt z = open Classical in
      if h : z ∈ Yt ∧ parentBlock R.params.side z ∈ storedBlocks R.params.side R.range bad Yt C then
        Sum.inr (ωt ⟨z, h.1⟩) else Sum.inl () := by
  simp only [CoarseState.labelAt, markAt_coarseStateOf]
  if hb : parentBlock R.params.side z ∈ storedBlocks R.params.side R.range bad Yt C then ?pos else simp [hb]
  · simp only [if_pos hb, blockConfigAt, blockSite_parentBlock_siteOffset]
    by_cases hz : z ∈ Yt
    · simp [hz, hb]
    · simp [hz]
theorem mem_labelSet_coarseStateOf {z : TorusSite (n * R.params.side)} :
    z ∈ (coarseStateOf R C W Yt ωt bad b).labelSet ↔
      z ∈ Yt ∧ parentBlock R.params.side z ∈ storedBlocks R.params.side R.range bad Yt C := by
  rw [mem_labelSet, labelAt_coarseStateOf]
  split <;> rename_i h <;> simp [h]
theorem labeling_coarseStateOf (z : TorusSite (n * R.params.side)) (hz : z ∈ Yt) (h : z ∈
    (coarseStateOf R C W Yt ωt bad b).labelSet) : (coarseStateOf R C W Yt ωt bad b).labeling ⟨z, h⟩ = ωt ⟨z, hz⟩ := by
  have h1 := labelAt_eq_inr_labeling (coarseStateOf R C W Yt ωt bad b) ⟨z, h⟩
  rw [labelAt_coarseStateOf, dif_pos ((mem_labelSet_coarseStateOf C W Yt ωt bad b).mp h)] at h1
  exact (Sum.inr_injective h1).symm
theorem mem_storedBadBonds_coarseStateOf {c : TorusBond (n * R.params.side)} :
    c ∈ (coarseStateOf R C W Yt ωt bad b).storedBadBonds ↔
      c ∈ bad ∧ parentBlock R.params.side c.1 ∈ storedBlocks R.params.side R.range bad Yt C := by
  rw [mem_storedBadBonds, markAt_coarseStateOf]
  by_cases hb : parentBlock R.params.side c.1 ∈ storedBlocks R.params.side R.range bad Yt C
  · simp [hb, blockConfigAt, blockSite_parentBlock_siteOffset]
  · simp [hb]
theorem mem_storedFieldBonds_coarseStateOf {c : TorusBond (n * R.params.side)} :
    c ∈ (coarseStateOf R C W Yt ωt bad b).storedFieldBonds ↔ parentBlock R.params.side c.1 ∈
    storedBlocks R.params.side R.range bad Yt C ∧ parentBlock R.params.side
    (c.1 + TorusFields.unitStep (n * R.params.side) c.2) ∈ storedBlocks R.params.side R.range bad Yt C := by
  rw [mem_storedFieldBonds, markAt_coarseStateOf]
  by_cases hb : parentBlock R.params.side c.1 ∈ storedBlocks R.params.side R.range bad Yt C
  · by_cases hc : parentBlock R.params.side (c.1 + TorusFields.unitStep (n * R.params.side) c.2) ∈
        storedBlocks R.params.side R.range bad Yt C <;>
      simp [hb, blockConfigAt, blockSite_parentBlock_siteOffset, hc]
  · simp [hb]
theorem fieldWithStoredLinks_coarseStateOf (W' : TorusField (n * R.params.side)) (c : TorusBond (n * R.params.side))
    (h : c ∈ (coarseStateOf R C W Yt ωt bad b).storedFieldBonds) :
    (coarseStateOf R C W Yt ωt bad b).fieldWithStoredLinks W' c.1 c.2 = W c.1 c.2 := by
  obtain ⟨h1, h2⟩ := (mem_storedFieldBonds_coarseStateOf C W Yt ωt bad b).mp h
  simp only [CoarseState.fieldWithStoredLinks, markAt_coarseStateOf, if_pos h1, blockConfigAt]
  rw [blockSite_parentBlock_siteOffset c.1, if_pos h2]
theorem storedSites_subset_attached (hL : R.params.side ≤ 6 * R.range) :
    clusterSites (coarseStateOf R C W Yt ωt bad b).storedBadBonds
      (coarseStateOf R C W Yt ωt bad b).labelSet C ⊆ attachedSites R.params.side R.range bad Yt C := by
  intro u hu
  have h := clusterSites_cut (fun y => y ∈ storedBlocks R.params.side R.range bad Yt C)
    (fun _ => mem_storedBadBonds_coarseStateOf C W Yt ωt bad b) (fun _ => mem_labelSet_coarseStateOf C W Yt ωt bad b)
    (C := C) (C' := C) (fun _ => ⟨fun h => ⟨h, Finset.mem_union_left _ h⟩, And.left⟩) u
  exact mem_attachedSites_of_parentBlock_mem R.range bad Yt C hL (h.mp hu).1 (h.mp hu).2
theorem coarseStateOf_isExtension (hL : R.params.side ≤ 6 * R.range) :
    (coarseStateOf R C W Yt ωt bad b).IsExtension C W Yt ωt bad b := by
  have hstored := storedSites_subset_attached C W Yt ωt bad b hL
  have hfar {z} (hz : z ∈ clusterSites bad Yt C)
      (hb : parentBlock R.params.side z ∉ (coarseStateOf R C W Yt ωt bad b).markedZone)
      {u} (hu : u ∈ attachedSites R.params.side R.range bad Yt C) : 10 * R.range < supDist z u := by
    rw [markedZone_coarseStateOf] at hb; by_contra! hd
    exact hb (parentBlock_mem_storedBlocks R.range bad Yt C
      (mem_attachedSites_of_supDist_le R.range bad Yt C hu hz (by rwa [supDist_comm])))
  refine
    { field_eq := fun c hc => (fieldWithStoredLinks_coarseStateOf C W Yt ωt bad b _ c hc).symm
      mem_support_iff := fun z => ?_
      labeling_eq := fun z hz hz' => (labeling_coarseStateOf C W Yt ωt bad b z hz hz').symm
      mem_badBonds_iff := fun c => ?_
      baseOffset_eq := fun y s hs => ?_
      far_badBonds := fun c hc hb u hu => hfar
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hc))) hb (hstored hu)
      far_support := fun z hz hb u hu => hfar (Finset.mem_union_left _ (Finset.mem_union_right _ hz)) hb (hstored hu) }
  · rw [markedZone_coarseStateOf]; exact mem_labelSet_coarseStateOf C W Yt ωt bad b
  · rw [markedZone_coarseStateOf]; exact mem_storedBadBonds_coarseStateOf C W Yt ωt bad b
  · rw [markAt_coarseStateOf] at hs; split at hs
    · rw [← Option.some.inj hs]; rfl
    · cases hs
end Case
section Shape
variable (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
  (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
def hullShape (y : TorusSite n) : Option (BlockShape R.params.side) :=
  if y ∈ storedBlocks R.params.side R.range bad Yt C then
    some (decide (y ∈ C), fun q => decide ((blockSite y q.1, q.2) ∈ bad),
      Finset.univ.filter (fun o => blockSite y o ∈ Yt), baseOffset R b y,
      Finset.univ.filter fun q => parentBlock R.params.side
        (blockSite (L := R.params.side) y q.1 + unitStep (n * R.params.side) q.2) ∈
        storedBlocks R.params.side R.range bad Yt C)
  else none
abbrev hullSites : Finset (TorusSite n) := coarseHull R.params.side R.range R.nextRange bad Yt C
theorem labelShape_coarseStateOf (W : TorusField (n * R.params.side)) (ωt : Yt → R.labels.Ω) (y : hullSites
    (R := R) C bad Yt) : labelShape ((coarseStateOf R C W Yt ωt bad b).2 y) = hullShape (R := R) C bad Yt b y := by
  simp only [coarseStateOf, hullShape]
  by_cases hy : (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C
  · simp only [hy, if_true, labelShape, BlockLabels.shape, blockConfigAt, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · ext o
      by_cases ho : blockSite (y : TorusSite n) o ∈ Yt <;> simp [ho]
    · ext c
      by_cases hc : parentBlock R.params.side
          (blockSite (L := R.params.side) (y : TorusSite n) c.1 + unitStep (n * R.params.side) c.2) ∈
        storedBlocks R.params.side R.range bad Yt C <;> simp [hc]
  · simp only [hy, if_false, labelShape]
abbrev hullShapes : hullSites (R := R) C bad Yt → Option (BlockShape R.params.side) :=
  fun y => hullShape (R := R) C bad Yt b y
/-- A stored block can be recovered from its shape, labels, and links. -/
theorem blockConfigAt_eq {q : CoarseState R n} {y : TorusSite n} {s : BlockLabels R.labels.Ω R.params.side}
    {C Z : Finset (TorusSite n)} {W U : TorusField (n * R.params.side)}
    {Yt : Finset (TorusSite (n * R.params.side))} {ωt : Yt → R.labels.Ω}
    {bad : Finset (TorusBond (n * R.params.side))} {b : BaseChoice R.params.side n}
    (hs : q.markAt y = some s) (hcore : decide (y ∈ C) = s.isCore)
    (hbad : (fun c : BlockBond R.params.side => decide ((blockSite y c.1, c.2) ∈ bad)) = s.badBond)
    (hbase : baseOffset R b y = s.basePoint) (hsite : ∀ o, s.siteLabel o ≠ Sum.inl () ↔ blockSite y o ∈ Yt)
    (hlink : ∀ c, s.linkValue c ≠ Sum.inl () ↔ parentBlock R.params.side
      (blockSite (L := R.params.side) y c.1 + unitStep (n * R.params.side) c.2) ∈ Z)
    (hω : ∀ z (hz : z ∈ Yt) (hz' : z ∈ q.labelSet), ωt ⟨z, hz⟩ = q.labeling ⟨z, hz'⟩)
    (hW : ∀ e ∈ q.storedFieldBonds, W e.1 e.2 = q.fieldWithStoredLinks U e.1 e.2) :
    blockConfigAt R C Z W Yt ωt bad b y = s := by
  refine blockConfig_ext hcore hbad ?_ hbase ?_
  · funext o; simp only [blockConfigAt]
    split
    · rename_i h
      have hz : blockSite y o ∈ q.labelSet := mem_labelSet.mpr (by rw [labelAt_blockSite hs]; exact (hsite o).mpr h)
      rw [hω _ h hz, ← labelAt_blockSite hs]; exact (labelAt_eq_inr_labeling q ⟨_, hz⟩).symm
    · rename_i h
      exact (not_not.mp (h ∘ (hsite o).mp)).symm
  · funext c; simp only [blockConfigAt]
    split
    · rename_i h
      have hin : (blockSite y c.1, c.2) ∈ q.storedFieldBonds :=
        mem_storedFieldBonds.mpr ⟨s, by simpa only [parentBlock_blockSite] using hs,
          by simpa only [siteOffset_blockSite] using (hlink c).mpr h⟩
      have hw := hW _ hin
      simp only [CoarseState.fieldWithStoredLinks, parentBlock_blockSite, hs, siteOffset_blockSite] at hw
      rcases hg : s.linkValue c with ⟨⟩ | g
      · exact absurd hg ((hlink c).mpr h)
      · simp [hg] at hw; exact congrArg Sum.inr hw
    · rename_i h
      exact (not_not.mp (h ∘ (hlink c).mp)).symm
end Shape
section Inner
variable (C : Finset (TorusSite n)) (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side)))
  (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
theorem fillLabels_shapeState_eq_joinOnSubset (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side))
    (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) (ν : (shapeState Y σ p).unlabelled Yt → R.labels.Ω)
    (ν' : (Yt \ shapeLabelSites Y σ : Finset _) → R.labels.Ω) (hν : ∀ z hz hz', ν ⟨z, hz⟩ = ν' ⟨z, hz'⟩) :
    (shapeState Y σ p).fillLabels Yt ν =
      joinOnSubset Yt (shapeLabelSites Y σ) (fun z => p.1 ((shapeLabelEquiv Y σ).symm z), ν') := by
  funext z; have hS := labelSet_shapeState Y σ p
  by_cases hz : (z : TorusSite (n * R.params.side)) ∈ shapeLabelSites Y σ
  · have hz' : (z : TorusSite (n * R.params.side)) ∈ (shapeState Y σ p).labelSet := hS ▸ hz
    rw [joinOnSubset, dif_pos hz]; obtain ⟨z, hzY⟩ := z
    rw [fillLabels_of_mem (shapeState Y σ p) Yt ν z hzY hz']; exact labeling_shapeState Y σ p z hz' hz
  · have hr : (z : TorusSite (n * R.params.side)) ∈ (shapeState Y σ p).unlabelled Yt := by
      rw [unlabelled_eq_sdiff, hS]; exact Finset.mem_sdiff.mpr ⟨z.2, hz⟩
    rw [joinOnSubset, dif_neg hz]; obtain ⟨z, hzY⟩ := z
    exact Eq.trans (fillLabels_of_mem_unlabelled (shapeState Y σ p) Yt ν z hzY hr) (hν z hr _)
end Inner
theorem asShape (hS : CoarseLabelMeasureByShapes) (Y : Finset (TorusSite n))
    (ω : Y → CoarseLabel R.labels.Ω R.params.side) : ∃ σ p, labelsOfShapes σ p = ω :=
  by
    let σ := fun y => labelShape (ω y); refine ⟨σ, ?_⟩; change ω ∈ range (labelsOfShapes σ)
    rw [((hS R.labels.Ω R.labels.μ R.params.side).2.2 Y σ).2.2.1]; exact fun _ => rfl
theorem measurable_by_shapes (hS : CoarseLabelMeasureByShapes) (Y : Finset (TorusSite n)) {Ξ β : Type}
    [MeasurableSpace Ξ] [MeasurableSpace β] {f : Ξ × (Y → CoarseLabel R.labels.Ω R.params.side) → β}
    (hf : ∀ σ : Y → Option (BlockShape R.params.side), Measurable fun p : Ξ ×
    (ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) => f (p.1, labelsOfShapes σ p.2)) : Measurable f := by
  have hh := hS R.labels.Ω R.labels.μ R.params.side
  have hsb : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := hh.2.1 inferInstance
  let e := fun σ : Y → Option (BlockShape R.params.side) => Prod.map (id : Ξ → Ξ) (labelsOfShapes (Ω := R.labels.Ω) σ)
  refine StateMeasurability.measurable_of_charts e (fun σ => ?_) ?_ hf
  · obtain ⟨hm, hi, -⟩ := hh.2.2 Y σ; exact MeasurableEmbedding.id.prodMap (hm.measurableEmbedding hi)
  · rintro ⟨ξ, ω⟩; obtain ⟨σ, p, hp⟩ := asShape (R := R) hS Y ω
    exact ⟨σ, ⟨ξ, p⟩, Prod.ext rfl hp⟩
namespace ShapeMass
section Inner
variable (C : Finset (TorusSite n)) (bad : Finset (TorusBond (n * R.params.side)))
  (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
def stateMass (G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) (q : CoarseState R n) : ENNReal :=
  ∫⁻ W, ∫⁻ ν : q.unlabelled Yt → R.labels.Ω,
      (if IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧ coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q then
        G (q.fieldWithStoredLinks W) (q.fillLabels Yt ν) else 0)
      ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
def heldIntegral (G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) (A : Finset (TorusSite (n * R.params.side)))
    (S : Finset (TorusBond (n * R.params.side))) (r : (A → R.labels.Ω) × (S → UnitQuaternion)) : ENNReal :=
  ∫⁻ W, ∫⁻ ν : (Yt \ A : Finset _) → R.labels.Ω, G (overwriteBonds S (r.2, W)) (joinOnSubset Yt A (r.1, ν))
    ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
theorem stateMass_shapeState (G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal)
    (hoffG : ∀ W ωt, ¬ IsHullState R.params R.range W Yt → G W ωt = 0)
    (p : ShapeLabelData R.labels.Ω (hullShapes (R := R) C bad Yt b) × ShapeLinkData (hullShapes (R := R) C bad Yt b))
    (hsh : ∀ y, labelShape (labelsOfShapes (hullShapes (R := R) C bad Yt b) p y) = hullShapes (R := R) C bad Yt b y) :
    stateMass C bad Yt b G (shapeState (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b) p) =
      heldIntegral Yt G (shapeLabelSites (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b))
        (shapeLinkBonds (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b))
        (fun z => p.1 ((shapeLabelEquiv _ _).symm z), fun c => p.2 ((shapeLinkEquiv _ _).symm c)) := by
  unfold stateMass heldIntegral; refine lintegral_congr fun W => ?_
  let q := shapeState (R := R) (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b) p
  have hr : q.unlabelled Yt = Yt \ shapeLabelSites (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b) := by
    unfold q; rw [unlabelled_eq_sdiff, labelSet_shapeState]
  refine lintegral_pi_congr_finset R.labels.μ hr _ _ fun ν ν' hν => ?_
  have hf : q.fieldWithStoredLinks W = overwriteBonds (shapeLinkBonds _ (hullShapes (R := R) C bad Yt b))
      ((fun c => p.2 ((shapeLinkEquiv _ _).symm c)), W) :=
    funext fun x => funext fun i => fieldWithStoredLinks_shapeState (R := R) _ _ p W x i
  rw [← hf, ← (fillLabels_shapeState_eq_joinOnSubset Yt _ _ p ν ν' hν)]
  by_cases hh : IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt
  · have hst : coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q := by
      refine congrArg (Sigma.mk (hullSites (R := R) C bad Yt)) (funext fun y => ?_)
      have hs := hsh y
      rcases hl : labelsOfShapes (hullShapes (R := R) C bad Yt b) p y with ⟨⟩ | s
      · by_cases hy : (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C
        · simp [hl, labelShape, hullShapes, hullShape, hy] at hs
        · rw [if_neg hy]
      rw [hl] at hs; by_cases hy : (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C
      · rw [if_pos hy]
        simp only [labelShape, hullShapes, hullShape, if_pos hy, Option.some.injEq,
          BlockLabels.shape, Prod.mk.injEq] at hs
        obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hs
        have hst : q.markAt y = some s := markAt_of_inr (q := q) y.2 hl
        refine congrArg Sum.inr (blockConfigAt_eq (U := W) hst e₁.symm e₂.symm e₄.symm ?_ ?_
          (fillLabels_of_mem q Yt ν) (fun _ _ => rfl))
        · intro o; simpa using Finset.ext_iff.mp e₃ o
        · intro c; simpa using Finset.ext_iff.mp e₅ c
      · simp [labelShape, hullShapes, hullShape, hy] at hs
    rw [if_pos ⟨hh, hst⟩]
  · rw [if_neg fun h => hh h.1, hoffG _ _ hh]
theorem measurable_heldIntegral {Ξ : Type} [MeasurableSpace Ξ]
    {G : Ξ → TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal}
    (hG : Measurable fun p : Ξ × TorusField (n * R.params.side) × (Yt → R.labels.Ω) => G p.1 p.2.1 p.2.2)
    (A : Finset (TorusSite (n * R.params.side))) (hA : A ⊆ Yt) (S : Finset (TorusBond (n * R.params.side))) :
    Measurable fun r : Ξ × (A → R.labels.Ω) × (S → UnitQuaternion) => heldIntegral Yt (G r.1) A S r.2 := by
  have hf := (measurePreserving_overwriteBonds (m := n * R.params.side) S).measurable
  have hu := (measurePreserving_joinOnSubset Yt A hA R.labels.μ).measurable
  have hM : Measurable fun x : ((Ξ × (A → R.labels.Ω) × (S → UnitQuaternion)) ×
      TorusField (n * R.params.side)) × ((Yt \ A : Finset _) → R.labels.Ω) =>
      G x.1.1.1 (overwriteBonds S (x.1.1.2.2, x.1.2)) (joinOnSubset Yt A (x.1.1.2.1, x.2)) := by
    exact hG.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((hf.comp ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
        (measurable_snd.comp measurable_fst))).prodMk
        (hu.comp ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk measurable_snd))))
  exact hM.lintegral_prod_right'.lintegral_prod_right'
theorem stateMass_eq_zero_of_not_reached (G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) (q : CoarseState R n)
    (hq : ∀ W ν, ¬ (IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
      coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q)) : stateMass C bad Yt b G q = 0 :=
  lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun W =>
    lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ν => if_neg (hq W ν)))
theorem stateMass_eq_zero_of_not_shape (G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal)
    (ω : hullSites (R := R) C bad Yt → CoarseLabel R.labels.Ω R.params.side)
    (hω : ω ∉ {ω : hullSites (R := R) C bad Yt → CoarseLabel R.labels.Ω R.params.side |
      ∀ y, labelShape (ω y) = hullShapes (R := R) C bad Yt b y}) :
    stateMass C bad Yt b G ⟨hullSites (R := R) C bad Yt, ω⟩ = 0 := by
  refine stateMass_eq_zero_of_not_reached C bad Yt b G _ fun W ν h => hω (fun y => ?_)
  rw [← eq_of_heq (Sigma.mk.inj h.2).2]; exact labelShape_coarseStateOf C bad Yt b _ _ y
theorem shapeLabelSites_subset : shapeLabelSites (hullSites (R := R) C bad Yt) (hullShapes (R := R) C bad Yt b) ⊆ Yt := by
  intro z hz
  simp only [shapeLabelSites, Finset.mem_filter, Finset.mem_univ, true_and] at hz; obtain ⟨y, hy, hm⟩ := hz
  by_cases hyz : (y : TorusSite n) ∈ storedBlocks R.params.side R.range bad Yt C
  · simp only [hullShapes, hullShape, if_pos hyz, storedOffsets, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rwa [← hy, blockSite_parentBlock_siteOffset] at hm
  · simp only [hullShapes, hullShape, if_neg hyz, storedOffsets] at hm; exact absurd hm (Finset.notMem_empty _)
variable (hS : CoarseLabelMeasureByShapes)
include hS
theorem labelShape_labelsOfShapes {Y : Finset (TorusSite n)} (σ : Y → Option (BlockShape R.params.side))
    (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) :
    ∀ y, labelShape (labelsOfShapes (Ω := R.labels.Ω) σ p y) = σ y := by
  have h := mem_range_self (f := labelsOfShapes (Ω := R.labels.Ω) σ) p
  rwa [((hS R.labels.Ω R.labels.μ R.params.side).2.2 Y σ).2.2.1] at h
theorem measurable_configurationMass {Ξ : Type} [MeasurableSpace Ξ] {G : Ξ → TorusField (n * R.params.side) →
    (Yt → R.labels.Ω) → ENNReal} (hG : Measurable fun p : Ξ × TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
    G p.1 p.2.1 p.2.2) (hoffG : ∀ ξ W ωt, ¬ IsHullState R.params R.range W Yt → G ξ W ωt = 0) :
    Measurable fun p : Ξ × (hullSites (R := R) C bad Yt → CoarseLabel R.labels.Ω R.params.side) =>
    stateMass C bad Yt b (G p.1) ⟨hullSites (R := R) C bad Yt, p.2⟩ := by
  refine measurable_by_shapes (R := R) hS _ fun σ => ?_
  by_cases hσ : σ = hullShapes (R := R) C bad Yt b
  · subst σ; let Y := hullSites (R := R) C bad Yt
    let σ := hullShapes (R := R) C bad Yt b
    have hmp1 := measurePreserving_comp_equiv R.labels.μ (shapeLabelEquiv Y σ).symm
    have hmp2 := measurePreserving_comp_equiv (haarUnit : Measure UnitQuaternion) (shapeLinkEquiv Y σ).symm
    have hm := measurable_heldIntegral (R := R) Yt (G := G) hG _ (shapeLabelSites_subset (R := R) C bad Yt b)
      (shapeLinkBonds Y σ)
    convert hm.comp (measurable_fst.prodMk ((hmp1.prod hmp2).measurable.comp measurable_snd)) using 1
    exact funext fun x => stateMass_shapeState C bad Yt b (G x.1) (hoffG x.1) x.2
      (labelShape_labelsOfShapes (R := R) hS _ x.2)
  · have hzero (ξ : Ξ) (p : ShapeLabelData R.labels.Ω σ × ShapeLinkData σ) :=
      stateMass_eq_zero_of_not_shape C bad Yt b (G ξ) (labelsOfShapes σ p)
        (fun h => hσ (funext fun y => (labelShape_labelsOfShapes (R := R) hS σ p y).symm.trans (h y)))
    exact measurable_const' fun a b => (hzero a.1 a.2).trans (hzero b.1 b.2).symm
private theorem integral_stateMass {G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal}
    (hG : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => G p.1 p.2)
    (hoffG : ∀ W ωt, ¬ IsHullState R.params R.range W Yt → G W ωt = 0) :
    ∫⁻ ω, stateMass C bad Yt b G ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩
        ∂(Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side) =
      ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω, G W ωt ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) := by
  have hh := hS R.labels.Ω R.labels.μ R.params.side
  have hsb : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := hh.2.1 inferInstance
  let Y := hullSites (R := R) C bad Yt
  let σ := hullShapes (R := R) C bad Yt b
  obtain ⟨hfill, hinj, hrange, hlaw⟩ := hh.2.2 Y σ
  have hemb := Measurable.measurableEmbedding hfill hinj
  have hI : MeasurableSet {ω : Y → CoarseLabel R.labels.Ω R.params.side | ∀ y, labelShape (ω y) = σ y} := by
    rw [← hrange]; exact hemb.measurableSet_range
  have hsh := labelShape_labelsOfShapes (R := R) hS σ
  have hoff := stateMass_eq_zero_of_not_shape C bad Yt b G
  have hAYt := shapeLabelSites_subset (R := R) C bad Yt b
  have hm := measurable_heldIntegral (R := R) Yt (G := fun _ : Unit => G) (hG.comp measurable_snd)
    (shapeLabelSites Y σ) hAYt (shapeLinkBonds Y σ)
  have hHa := hm.comp (Measurable.prodMk (measurable_const (a := ())) measurable_id)
  simp only [Function.comp_def] at hHa
  have hmp := (measurePreserving_comp_equiv R.labels.μ (shapeLabelEquiv Y σ).symm).prod
    (measurePreserving_comp_equiv (haarUnit : Measure UnitQuaternion) (shapeLinkEquiv Y σ).symm)
  have hind : (fun ω => stateMass C bad Yt b G ⟨Y, ω⟩) =
      {ω : Y → CoarseLabel R.labels.Ω R.params.side |
        ∀ y, labelShape (ω y) = σ y}.indicator
        (fun ω => stateMass C bad Yt b G ⟨Y, ω⟩) := by
    symm; exact Set.indicator_eq_self.mpr fun ω hω => Classical.byContradiction fun h => hω (hoff ω h)
  show ∫⁻ ω, stateMass C bad Yt b G ⟨Y, ω⟩ ∂_ = _; rw [hind, lintegral_indicator hI, hlaw, hemb.lintegral_map]
  refine (lintegral_congr fun p => stateMass_shapeState C bad Yt b G hoffG p (hsh p)).trans
    ((hmp.lintegral_comp hHa).trans ?_)
  exact lintegral_joint (G := G) (measurePreserving_overwriteBonds (shapeLinkBonds Y σ))
    (measurePreserving_joinOnSubset Yt _ hAYt R.labels.μ) hG
theorem stateMass_properties {G : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal}
    (hG : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => G p.1 p.2)
    (hoffG : ∀ W ωt, ¬ IsHullState R.params R.range W Yt → G W ωt = 0) :
    (∀ q : CoarseState R n, q.1 ≠ coarseHull R.params.side R.range R.nextRange bad Yt C → stateMass C bad Yt b G q = 0) ∧
    Measurable (fun ω => stateMass C bad Yt b G ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩) ∧
    ∫⁻ ω, stateMass C bad Yt b G ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩
        ∂(Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side) =
      ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω, G W ωt ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) := by
  have hm := measurable_configurationMass C bad Yt b hS (G := fun _ : Unit => G)
    (hG.comp measurable_snd) (fun _ => hoffG)
  refine ⟨@fun q hq => ?_, ?_, integral_stateMass C bad Yt b hS hG hoffG⟩
  · exact stateMass_eq_zero_of_not_reached C bad Yt b G q fun W ν h => hq (congrArg Sigma.fst h.2.symm)
  · have hu : Measurable fun ω : hullSites (R := R) C bad Yt → CoarseLabel R.labels.Ω R.params.side =>
        ((), ω) := measurable_const.prodMk measurable_id
    have hcomp := hm.comp hu; simp only [Function.comp_def] at hcomp; exact hcomp

omit hS in
theorem configurationMass_eq_stateMass (V : TorusField n) : ∀ q, configurationMass R C V bad Yt b q = stateMass C bad Yt b (configurationWeight R C V bad Yt b) q := by
  intro q; unfold configurationMass stateMass configurationWeight
  refine lintegral_congr fun W => lintegral_congr fun ν => ?_
  by_cases h : IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt
  · rw [if_pos h]
  · simp [h]
end Inner
end ShapeMass
theorem configurationSupportedOnCoarseHull_holds (hS : CoarseLabelMeasureByShapes)
    (hw : ConfigurationWeightMeasurable) : ConfigurationSupportedOnCoarseHull := by
  intro R hR n _ hn C V bad Yt b; simp_rw [ShapeMass.configurationMass_eq_stateMass]
  exact ShapeMass.stateMass_properties C bad Yt b hS (hw R hR n hn C V bad Yt b) (fun W ωt h => if_neg h)
section Facts
variable (hS : CoarseLabelMeasureByShapes)
include hS
theorem measurableSet_labelShape_eq (Y : Finset (TorusSite n)) (σ : Y → Option (BlockShape R.params.side)) :
    MeasurableSet {ω : Y → CoarseLabel R.labels.Ω R.params.side | ∀ y, labelShape (ω y) = σ y} := by
  have hh := hS R.labels.Ω R.labels.μ R.params.side
  have : StandardBorelSpace (CoarseLabel R.labels.Ω R.params.side) := hh.2.1 inferInstance
  obtain ⟨hm, hi, hr, -⟩ := hh.2.2 Y σ
  rw [← hr]; exact (hm.measurableEmbedding hi).measurableSet_range
theorem coarseGaugeAct_one (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) :
    coarseGaugeAct (R := R) Y (fun _ => 1) ω = ω := by
  obtain ⟨σ, p, rfl⟩ := asShape (R := R) hS Y ω
  rw [coarseGaugeAct_labelsOfShapes]; apply congrArg (labelsOfShapes σ)
  have hunit : blockConstantGauge R.params.side (fun _ : TorusSite n => (1 : UnitQuaternion)) = fun _ => 1 := rfl
  exact Prod.ext (funext fun x => by simp [shapeGaugeAct, hunit, R.labels.act_one])
    (funext fun c => by simp [shapeGaugeAct, blockConstantGauge])
theorem coarseGaugeAct_mul (Y : Finset (TorusSite n)) (g g' : TorusSite n → UnitQuaternion)
    (ω : Y → CoarseLabel R.labels.Ω R.params.side) :
    coarseGaugeAct (R := R) Y (g * g') ω = coarseGaugeAct (R := R) Y g (coarseGaugeAct (R := R) Y g' ω) := by
  obtain ⟨σ, p, rfl⟩ := asShape (R := R) hS Y ω
  simp only [coarseGaugeAct_labelsOfShapes]; apply congrArg (labelsOfShapes σ)
  refine Prod.ext (funext fun x => ?_) (funext fun c => ?_)
  · have hmul : blockConstantGauge R.params.side (g * g') =
        blockConstantGauge R.params.side g * blockConstantGauge R.params.side g' := rfl
    simp [shapeGaugeAct, hmul, R.labels.act_mul]
  · simp [shapeGaugeAct, blockConstantGauge, mul_assoc]
theorem measurable_coarseGaugeAct (Y : Finset (TorusSite n)) :
    Measurable fun p : (TorusSite n → UnitQuaternion) × (Y → CoarseLabel R.labels.Ω R.params.side) =>
      coarseGaugeAct (R := R) Y p.1 p.2 := measurable_by_shapes (R := R) hS Y fun σ => by
  simp_rw [coarseGaugeAct_labelsOfShapes]
  exact ((hS R.labels.Ω R.labels.μ R.params.side).2.2 Y σ).1.comp (measurable_shapeGaugeAct Y σ)
/-- The shape decomposition is shared by the gauge action and the price estimate. -/
theorem coarseLabelMeasure_by_shape (Y : Finset (TorusSite n)) : Measure.pi
    (fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) = Measure.sum fun σ : Y →
    Option (BlockShape R.params.side) => ((Measure.pi fun _ : Σ y, storedOffsets (σ y) => R.labels.μ).prod
    (Measure.pi fun _ : Σ y, storedBonds (σ y) => haarUnit)).map (labelsOfShapes σ) := by
  let S (σ : Y → Option (BlockShape R.params.side)) :=
    {ω : Y → CoarseLabel R.labels.Ω R.params.side | ∀ y, labelShape (ω y) = σ y}
  have hd : Pairwise (Function.onFun Disjoint S) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ h₁ h₂ => h (funext fun y => (h₁ y).symm.trans (h₂ y))
  have hc : (⋃ σ, S σ) = univ := Set.eq_univ_of_forall fun ω => mem_iUnion.mpr ⟨fun y => labelShape (ω y), fun _ => rfl⟩
  have hs := Measure.restrict_iUnion
    (μ := Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) hd (measurableSet_labelShape_eq hS Y)
  rw [hc, Measure.restrict_univ] at hs
  exact hs.trans (congrArg Measure.sum (funext fun σ =>
    ((hS R.labels.Ω R.labels.μ R.params.side).2.2 Y σ).2.2.2))
theorem lintegral_le_of_shapes (Y : Finset (TorusSite n)) (F : (Y → CoarseLabel R.labels.Ω R.params.side) → ENNReal)
    (c : ENNReal) (h : ∀ (σ : Y → Option (BlockShape R.params.side)) (g : ShapeLinkData σ),
    ∫⁻ u : ShapeLabelData R.labels.Ω σ, F (labelsOfShapes σ (u, g)) ∂Measure.pi (fun _ => R.labels.μ) ≤ c) :
    ∫⁻ ω, F ω ∂Measure.pi (fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) ≤
    ((blockDataCount R.params.side ^ Fintype.card Y : ℕ) : ENNReal) * c := by
  rw [coarseLabelMeasure_by_shape (R := R) hS Y, lintegral_sum_measure, tsum_fintype]
  refine (Finset.sum_le_sum (g := fun _ => c) fun σ _ => ?_).trans_eq ?_
  · refine (lintegral_map_le F (((hS R.labels.Ω R.labels.μ R.params.side).2.2 Y σ).1).aemeasurable).trans ?_
    rw [← Measure.prod_swap]
    refine (lintegral_map_le _ measurable_swap.aemeasurable).trans ((lintegral_prod_le _).trans ?_)
    exact (lintegral_mono (fun g => h σ g)).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, blockDataCount]
theorem measurePreserving_coarseGaugeAct (Y : Finset (TorusSite n)) (g : TorusSite n → UnitQuaternion) :
    MeasurePreserving (coarseGaugeAct (R := R) Y g)
      (Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)
      (Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) := by
  have hh := hS R.labels.Ω R.labels.μ R.params.side
  have hm : Measurable (coarseGaugeAct (R := R) Y g) :=
    (measurable_coarseGaugeAct hS Y).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩; rw [coarseLabelMeasure_by_shape (R := R) hS Y, Measure.map_sum hm.aemeasurable]
  refine congrArg Measure.sum (funext fun σ => ?_)
  have hfill := (hh.2.2 Y σ).1; have hg := measurePreserving_shapeGaugeAct (R := R) Y σ g
  have eq : coarseGaugeAct (R := R) Y g ∘ labelsOfShapes σ =
      labelsOfShapes σ ∘ shapeGaugeAct Y σ g := funext (coarseGaugeAct_labelsOfShapes Y σ g)
  rw [Measure.map_map hm hfill, eq, ← Measure.map_map hfill hg.measurable, hg.map_eq]
end Facts
theorem coarseLabelsStandard_holds (hS : CoarseLabelMeasureByShapes) : CoarseLabelsStandard := fun R hL => by
  have hh := hS R.labels.Ω R.labels.μ R.params.side
  exact
    { standardBorel := hh.2.1 inferInstance
      sigmaFinite := hh.1
      measurable_act := fun Y => measurable_coarseGaugeAct hS Y
      act_one := coarseGaugeAct_one hS
      act_mul := coarseGaugeAct_mul hS
      measurePreserving_act := fun Y g => measurePreserving_coarseGaugeAct hS Y g
      act_local := fun Y Y' g g' ω ω' y hy hy' => coarseGaugeAct_local hL Y Y' g g' ω ω' y hy hy'
      act_free := fun Y g ω y hg => by
        have h := coarseGaugeAct_local hL Y Y g (fun _ => 1) ω ω y y.2 y.2 hg (fun _ _ => Iff.rfl) (fun _ _ _ _ => rfl)
        rwa [coarseGaugeAct_one hS] at h }
end YangMills.Construction.ClusterExpansionOfAStep
end
namespace YangMills.Construction.KeptRegion
open TorusFields TorusLumps StepSettings BlockOffsets TorusBalls BlockAverages LumpContours
variable {n L : ℕ} [NeZero n] [NeZero L]
open ClusterExpansionOfAStep (clusterSites)
theorem div_side_add_one_le_div (hL : 2 ^ 16 ≤ L) {r m : ℕ} (hr : 2 ^ 16 ≤ r) (hm : m ≤ 11 * r) :
    m / L + 1 ≤ r / 64 := by
  have h1 : m / L ≤ m / 2 ^ 16 := Nat.div_le_div_left hL (by norm_num); omega
theorem mem_componentsWithin_of_closed {r : ℕ} {Y K : Finset (TorusSite (n * L))} {p : TorusSite (n * L)}
    (hp : p ∈ Y) (hk : p ∈ K) (step : ∀ u ∈ K, ∀ v ∈ Y, supDist u v ≤ r → v ∈ K) : p ∈ componentsWithin L r Y K := by
  obtain ⟨X, hX, hpX⟩ := exists_mem_chainComponents (r := r) hp
  refine Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, fun v hv => ?_⟩, hpX⟩
  exact (chainConnected_of_closed step hk (chainConnected_of_mem_chainComponents hX hpX hv)).1
theorem componentsWithin_subset {r : ℕ} {Y K : Finset (TorusSite (n * L))} : componentsWithin L r Y K ⊆ K :=
  Finset.biUnion_subset.mpr fun _ hX => (Finset.mem_filter.mp hX).2
variable {r r' : ℕ} {bad : Finset (TorusBond (n * L))} {Yt : Finset (TorusSite (n * L))}
  {C : Finset (TorusSite n)} {P : Finset (Finset (TorusSite n))}
structure KeptPartData (L r r' : ℕ) [NeZero L] (bad : Finset (TorusBond (n * L)))
    (Yt : Finset (TorusSite (n * L))) (C : Finset (TorusSite n)) (P : Finset (Finset (TorusSite n))) : Prop where
  attached_eq : attachedSites L r bad Yt C = clusterSites bad Yt C
  subset_components : P ⊆ chainComponents r' (coarseHull L r r' bad Yt C)
  side_ge : 2 ^ 16 ≤ L
  range_ge : 8 * L ≤ r
  range_floor : 2 ^ 16 ≤ r
  range_le : r ≤ r' + 1
variable (d : KeptPartData L r r' bad Yt C P)
include d
theorem div_side_add_one_le_nextRange (m : ℕ) (hm : m ≤ 11 * r) : m / L + 1 ≤ r' := by
  have := div_side_add_one_le_div d.side_ge d.range_floor hm; have h1 := d.range_le
  have h2 := d.range_floor; omega
theorem storedBlocks_subset_coarseHull : storedBlocks L r bad Yt C ⊆ coarseHull L r r' bad Yt C :=
  subset_thickening_self _ _
theorem mem_biUnion_of_supDist_le {a b : TorusSite n} (ha : a ∈ P.biUnion id)
    (hb : b ∈ coarseHull L r r' bad Yt C) (h : supDist a b ≤ r') : b ∈ P.biUnion id := by
  obtain ⟨X, hX, haX⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨X, hX, mem_of_mem_chainComponents_of_supDist_le (d.subset_components hX) haX hb h⟩
theorem parentBlock_mem_storedBlocks {u : TorusSite (n * L)} (hu : u ∈ clusterSites bad Yt C) :
    parentBlock L u ∈ storedBlocks L r bad Yt C := by
  exact ClusterExpansionOfAStep.parentBlock_mem_storedBlocks r bad Yt C (d.attached_eq ▸ hu)
theorem mem_attachedInBlocks_iff {u : TorusSite (n * L)} : u ∈ attachedInBlocks L r bad Yt C (P.biUnion id) ↔
      u ∈ clusterSites bad Yt C ∧ parentBlock L u ∈ P.biUnion id := by
  simp [attachedInBlocks, d.attached_eq, sitesInBlocks]
theorem attached_closed {u v : TorusSite (n * L)} (hu : u ∈ attachedInBlocks L r bad Yt C (P.biUnion id)) (hv : v ∈
    clusterSites bad Yt C) (h : supDist u v ≤ 11 * r) : v ∈ attachedInBlocks L r bad Yt C (P.biUnion id) := by
  refine (mem_attachedInBlocks_iff d).mpr ⟨hv, mem_biUnion_of_supDist_le d
    ((mem_attachedInBlocks_iff d).mp hu).2 (storedBlocks_subset_coarseHull d (parentBlock_mem_storedBlocks d hv)) ?_⟩
  exact (supDist_parentBlock_le_div_add_one L u v).trans (div_side_add_one_le_nextRange d _ h)
theorem exists_clusters_eq_attachedInBlocks :
    ∃ K' ⊆ clusterComponents L r bad Yt C, K'.biUnion id = attachedInBlocks L r bad Yt C (P.biUnion id) := by
  refine ⟨chainComponents (10 * r) (attachedInBlocks L r bad Yt C (P.biUnion id)), ?_, biUnion_chainComponents⟩
  intro X hX
  refine mem_chainComponents_of_closed (S := clusterSites bad Yt C)
    (fun _ hu => ((mem_attachedInBlocks_iff d).mp hu).1) ?_ hX
  exact fun _ hu _ hv huv => attached_closed d hu hv (by omega)
theorem mem_clusterSites_of_mem_support {z : TorusSite (n * L)} (hz : z ∈ Yt) : z ∈ clusterSites bad Yt C := by
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
theorem mem_componentsWithin {z : TorusSite (n * L)} (hz : z ∈ Yt) (hb : parentBlock L z ∈ P.biUnion id) :
    z ∈ componentsWithin L r Yt (attachedInBlocks L r bad Yt C (P.biUnion id)) := by
  refine mem_componentsWithin_of_closed hz ((mem_attachedInBlocks_iff d).mpr ⟨mem_clusterSites_of_mem_support d hz, hb⟩) ?_
  exact fun _ hu _ hv huv => attached_closed d hu (mem_clusterSites_of_mem_support d hv) (by omega)
theorem componentsWithin_subset_support : componentsWithin L r Yt (attachedInBlocks L r bad Yt C (P.biUnion id)) ⊆ Yt :=
  Finset.biUnion_subset.mpr fun _ hX => subset_of_mem_chainComponents (Finset.mem_filter.mp hX).1
theorem exists_attached_near {y : TorusSite (n * L)}
    (hy : parentBlock L y ∈ blocksNear L r (attachedInBlocks L r bad Yt C (P.biUnion id))) :
    ∃ u ∈ attachedInBlocks L r bad Yt C (P.biUnion id), supDist y u ≤ 5 * r + L := by
  obtain ⟨w, hw, u, hu, hwu⟩ := mem_blocksNear.mp hy; refine ⟨u, hu, ?_⟩
  have := BlockPlaces.sameParent_supDist_le hw.symm
  have h2 := supDist_triangle y w u; omega
theorem quarter_le_supDist {z y : TorusSite (n * L)} (hz : z ∈ Yt)
    (hnot : z ∉ componentsWithin L r Yt (attachedInBlocks L r bad Yt C (P.biUnion id))) (hy : y ∈
    sitesInBlocks L (blocksNear L r (attachedInBlocks L r bad Yt C (P.biUnion id)))) : (r : ℝ) / 4 ≤ supDist y z := by
  by_contra! hlt
  have hlt' : 4 * supDist y z < r := by exact_mod_cast (show (4 * supDist y z : ℝ) < r by linarith)
  obtain ⟨u, hu, hyu⟩ := exists_attached_near d (ClusterExpansionOfAStep.mem_sitesInBlocks.mp hy)
  have h2 := supDist_triangle_left u y z; have := d.range_ge
  have hz' := attached_closed d hu (mem_clusterSites_of_mem_support d hz) (by omega)
  exact hnot (mem_componentsWithin d hz ((mem_attachedInBlocks_iff d).mp hz').2)
theorem mem_nearSites_of_mem_blocksNear {Y : TorusSite n}
    (hY : Y ∈ blocksNear L r (attachedInBlocks L r bad Yt C (P.biUnion id))) : Y ∈ nearSites r' (P.biUnion id) := by
  obtain ⟨w, hb, u, hu, hwu⟩ := mem_blocksNear.mp hY
  have hub := ((mem_attachedInBlocks_iff d).mp hu).2
  have h1 : supDist Y (parentBlock L u) ≤ r / 64 := by
    refine hb ▸ (supDist_parentBlock_le_div_add_one L w u).trans (div_side_add_one_le_div d.side_ge d.range_floor ?_)
    omega
  simp only [nearSites, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨_, hub, ?_⟩
  have h2 := d.range_le; have h3 := d.range_floor
  have h4 : 4 * supDist Y (parentBlock L u) < r' := by omega
  linarith [(show (4 * supDist Y (parentBlock L u) : ℝ) < r' by exact_mod_cast h4)]
theorem eighth_lt_supDist {Y Z : TorusSite n} (hY : Y ∈ nearSites r' (P.biUnion id))
    (hN : Y ∉ blocksNear L r (attachedInBlocks L r bad Yt C (P.biUnion id)))
    (hZ : Z ∈ storedBlocks L r bad Yt C) : r < 8 * (L * supDist Y Z) := by
  refine lt_of_not_ge fun hle => ?_
  obtain ⟨z', hz', hYz⟩ : ∃ z' ∈ P.biUnion id, (supDist Y z' : ℝ) < (r' : ℝ) / 4 := by simpa [nearSites] using hY
  have hYz' : 4 * supDist Y z' < r' := by exact_mod_cast (show (4 * supDist Y z' : ℝ) < r' by linarith)
  have hYZ : supDist Y Z ≤ r / 64 := by
    have := Nat.mul_le_mul_right (supDist Y Z) d.side_ge; omega
  have hZP : Z ∈ P.biUnion id := mem_biUnion_of_supDist_le d hz' (storedBlocks_subset_coarseHull d hZ) (by
    have h2 := supDist_triangle_left z' Y Z; have h3 := d.range_le
    omega)
  obtain ⟨w, hw, u, hu, hwu⟩ := (ClusterExpansionOfAStep.mem_storedBlocks_iff r bad Yt C).mp hZ
  have huU : u ∈ clusterSites bad Yt C := d.attached_eq ▸ hu
  have huP : parentBlock L u ∈ P.biUnion id := by
    refine mem_biUnion_of_supDist_le d hZP (storedBlocks_subset_coarseHull d (parentBlock_mem_storedBlocks d huU)) ?_
    rw [← hw]
    exact (supDist_parentBlock_le_div_add_one L w u).trans (div_side_add_one_le_nextRange d _ (by omega))
  obtain ⟨y, hy⟩ := ClusterExpansionOfAStep.exists_parentBlock_eq L Y
  refine hN (mem_blocksNear.mpr ⟨y, hy, u, (mem_attachedInBlocks_iff d).mpr ⟨huU, huP⟩, ?_⟩)
  have hyw := CongruentBoxes.supDist_le_mul_parentBlock_add y w; rw [hy, hw] at hyw
  have := d.range_ge
  exact (supDist_triangle y w u).trans (by omega)
end YangMills.Construction.KeptRegion
