import YangMills.Polymers.Contours.AdmissionEqualInBoxes
open scoped Classical
namespace YangMills.Construction.ClusterExpansionOfAStep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Set TorusFields TorusLumps StepSettings StepCosts BlockPlaces TorusBalls LumpContours
namespace CoarseFactors
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
section StoredFields
variable (V : TorusField n) (W : TorusField (n * R.params.side))
  (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
  (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
  {q : CoarseState R n} {X : Finset (TorusSite n)}
theorem storedField_restrict_eq_of_coarseStateOf (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q)
    (x : TorusSite (n * R.params.side)) (i : Fin 4) (h1 : parentBlock R.params.side x ∈ (q.restrict X).markedZone)
    (h2 : parentBlock R.params.side (x + TorusFields.unitStep (n * R.params.side) i) ∈ (q.restrict X).markedZone) :
    (q.restrict X).storedField x i = W x i := by
  subst hq; have h1' := mem_controlRegion_restrict.mp h1
  have h2' := mem_controlRegion_restrict.mp h2; rw [markedZone_coarseStateOf] at h1' h2'
  simp only [CoarseState.storedField, CoarseState.fieldWithStoredLinks, markAt_restrict, if_pos h1'.2]
  exact fieldWithStoredLinks_coarseStateOf _ W Yt ωt bad b _ (x, i)
    ((mem_storedFieldBonds_coarseStateOf _ W Yt ωt bad b).mpr ⟨h1'.1, h2'.1⟩)
theorem hotLumpsOn_restrict (hfit : R.params.Admissible) (hq : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q)
    (X : Finset (TorusSite n)) : hotLumpsOn R.params (sitesInBlocks R.params.side (q.restrict X).markedZone)
    (q.restrict X).storedField = hotLumpsOn R.params (sitesInBlocks R.params.side (q.restrict X).markedZone) W := by
  refine hotLumpsOn_congr hfit (Dvd.intro_left n rfl) fun x μ ν _ h => ?_
  rw [TorusFields.curvature_eq_on_vertices (P := fun z => parentBlock R.params.side z ∈ (q.restrict X).markedZone)
    (storedField_restrict_eq_of_coarseStateOf V W Yt ωt bad b (X := X) hq) fun z hz => mem_sitesInBlocks.mp (h z hz)]
end StoredFields
end CoarseFactors

namespace ComponentAdmission
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
section Forward
variable (hR : R.ReadsCaseTests) (hLn : R.params.side ∣ n) (V : TorusField n) (W : TorusField (n * R.params.side))
  (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
  (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
include hR
theorem supDist_parentBlock_le_nextRange {u v : TorusSite (n * R.params.side)} (h : supDist u v ≤ 10 * R.range) :
    supDist (parentBlock R.params.side u) (parentBlock R.params.side v) ≤ R.nextRange := by
  have h1 := supDist_parentBlock_le_div_add_one R.params.side u v
  have hL := hR.admissible.L_ge
  have h2 : supDist u v / R.params.side ≤ supDist u v / 16 := Nat.div_le_div_left (by omega) (by norm_num)
  have h3 := hR.range_le
  have h4 := hR.nextRange_ge; omega
include hLn in
theorem restrict_coarseStateOf_isAdmissibleState
    (hbad : bad ⊆ markedBonds R (hotCoreSites R V)) (hW : IsHullState R.params R.range W Yt) {X : Finset (TorusSite n)}
    (hX : X ∈ chainComponents R.nextRange (coarseHull R.params.side R.range R.nextRange bad Yt (hotCoreSites R V))) :
    ((coarseStateOf R (hotCoreSites R V) W Yt ωt bad b).restrict X).IsAdmissibleCoarseState
      (hotNeighbourhoodOn R X V) X := by
  have hfit := hR.admissible; have hr' := hR.nextRange_ge
  have hL6 := hR.side_le_six_mul_range
  have hL2 : 2 ≤ R.params.side := by have := hfit.L_ge; omega
  set C := hotCoreSites R V with hC
  set q := coarseStateOf R C W Yt ωt bad b with hq
  set Z := storedBlocks R.params.side R.range bad Yt C with hZ
  set Y₀ := coarseHull R.params.side R.range R.nextRange bad Yt C with hY₀
  set CX := hotNeighbourhoodOn R X V with hCXdef
  have hZY : Z ⊆ Y₀ := storedBlocks_subset_coarseHull C Yt bad
  have hCZ : C ⊆ Z := Finset.subset_union_left
  have hsub : thickening (2 * R.nextRange) (torusHotSites R.params V) ⊆ Y₀ := hCZ.trans hZY
  have hXof : ∀ {y y' : TorusSite n}, y ∈ X → y' ∈ Y₀ → supDist y y' ≤ R.nextRange → y' ∈ X :=
    fun hy hy' => mem_of_mem_chainComponents_of_supDist_le hX hy hy'
  have hCXiff : ∀ {y}, y ∈ X → (y ∈ CX ↔ y ∈ C) := fun hy => mem_hotNeighbourhoodOn_iff R hfit hLn hr' hsub hX hy
  have hCXsub : CX ⊆ X := hotNeighbourhoodOn_subset R hfit hLn hr' hsub hX
  have hCXC : CX ⊆ C := fun y hy => (hCXiff (hCXsub hy)).mp hy
  have hzone {y} : y ∈ (q.restrict X).markedZone ↔ y ∈ Z ∧ y ∈ X := by
    rw [mem_controlRegion_restrict, markedZone_coarseStateOf]
  have hlab {z} : z ∈ (q.restrict X).labelSet ↔
      (z ∈ Yt ∧ parentBlock R.params.side z ∈ Z) ∧ parentBlock R.params.side z ∈ X := by
    rw [mem_labelSet_restrict, mem_labelSet_coarseStateOf]
  have hbadS {c : TorusBond (n * R.params.side)} : c ∈ (q.restrict X).storedBadBonds ↔
      (c ∈ bad ∧ parentBlock R.params.side c.1 ∈ Z) ∧ parentBlock R.params.side c.1 ∈ X := by
    rw [mem_storedBadBonds_restrict, mem_storedBadBonds_coarseStateOf]
  set T := clusterSites (q.restrict X).storedBadBonds (q.restrict X).labelSet CX with hT
  have hcut (u) : u ∈ T ↔ u ∈ clusterSites bad Yt C ∧ parentBlock R.params.side u ∈ Z ∧ parentBlock R.params.side u ∈
    X := clusterSites_cut (fun y => y ∈ Z ∧ y ∈ X) (fun _ => hbadS.trans and_assoc) (fun _ => hlab.trans and_assoc)
    (fun _ => ⟨fun h => ⟨hCXC h, hCZ (hCXC h), hCXsub h⟩, fun h => (hCXiff h.2.2).mpr h.1⟩) u
  have hTmem (u) (hu : u ∈ clusterSites bad Yt C) (hb : parentBlock R.params.side u ∈ Z)
      (hx : parentBlock R.params.side u ∈ X) : u ∈ T := (hcut u).mpr ⟨hu, hb, hx⟩
  have hTfacts (u) (hu : u ∈ T) :
      u ∈ attachedSites R.params.side R.range bad Yt C ∧ parentBlock R.params.side u ∈ X := by
    obtain ⟨h, hz, hx⟩ := (hcut u).mp hu
    exact ⟨mem_attachedSites_of_parentBlock_mem R.range bad Yt C hL6 h hz, hx⟩
  have hstep : ∀ {v u}, v ∈ T → u ∈ clusterSites bad Yt C → supDist v u ≤ 10 * R.range → u ∈ T := fun {v} {u} hv hu hd => by
    obtain ⟨h1, h2⟩ := hTfacts v hv; have h3 := mem_attachedSites_of_supDist_le R.range bad Yt C h1 hu hd
    have h4 := parentBlock_mem_storedBlocks R.range bad Yt C h3
    exact hTmem u hu h4 (hXof h2 (hZY h4) (supDist_parentBlock_le_nextRange hR hd))
  have hatt : attachedSites R.params.side R.range (q.restrict X).storedBadBonds
      (q.restrict X).labelSet CX = T := by
    refine Finset.Subset.antisymm (attachedSites_subset R.range _ _ _) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hTfacts z hz
    obtain ⟨X₁, hX₁, hzX₁, c, hc⟩ := (mem_attachedSites_iff R.range bad Yt C).mp hz1
    obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc
    have hlocal := restrict_chainComponents_of_closed (P := T) (S := clusterSites bad Yt C) (r := 10 * R.range)
      (fun u hu => ((hcut u).mp hu).1) (fun _ hv _ hu hd => hstep hv hu hd) hX₁ hzX₁ hz
    have hcX := (hTfacts c (subset_of_mem_chainComponents hlocal hc1)).2
    have hcC : c ∈ sitesInBlocks R.params.side CX := mem_sitesInBlocks.mpr ((hCXiff hcX).mpr (mem_sitesInBlocks.mp hc2))
    exact (mem_attachedSites_iff R.range _ _ _).mpr ⟨X₁, hlocal, hzX₁, c, Finset.mem_inter.mpr ⟨hc1, hcC⟩⟩
  have hcore : storedBlocks R.params.side R.range (q.restrict X).storedBadBonds
      (q.restrict X).labelSet CX = (q.restrict X).markedZone := by
    ext y; rw [hzone, mem_storedBlocks_iff, hatt]
    refine ⟨?_, fun ⟨hyZ, hyX⟩ => ?_⟩
    · rintro ⟨u, rfl, t, ht, hut⟩; obtain ⟨h1, h2⟩ := hTfacts t ht
      have hu := parentBlock_mem_storedBlocks_of_near R.range bad Yt C h1 hut
      exact ⟨hu, hXof h2 (hZY hu) (supDist_parentBlock_le_nextRange hR (u := t) (v := u) (by rw [supDist_comm]; omega))⟩
    · obtain ⟨u, rfl, t, ht, hut⟩ := (mem_storedBlocks_iff R.range bad Yt C).mp hyZ
      have hb := parentBlock_mem_storedBlocks R.range bad Yt C ht
      have hx := hXof hyX (hZY hb) (supDist_parentBlock_le_nextRange hR (u := u) (v := t) (by omega))
      exact ⟨u, rfl, t, hTmem t (attachedSites_subset R.range bad Yt C ht) hb hx, hut⟩
  have hhot := CoarseFactors.hotLumpsOn_restrict V W Yt ωt bad b hfit hq.symm X
  have hLn' : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
  have hnearlab {v u : TorusSite (n * R.params.side)} : v ∈ (q.restrict X).labelSet → u ∈ Yt →
      supDist v u ≤ 10 * R.range → u ∈ (q.restrict X).labelSet := fun hv hu hd => by
    have hvT : v ∈ T := Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    have hb := (hcut u).mp (hstep hvT (Finset.mem_union_left _ (Finset.mem_union_right _ hu)) hd)
    exact hlab.mpr ⟨⟨hu, hb.2.1⟩, hb.2.2⟩
  have hr2 : 2 ^ 17 ≤ R.range := by nlinarith [hR.range_ge_side, hfit.L_ge]
  refine
    { eq_thickening := ?_
      isCore_eq := ?_
      subset_dataZone := fun y hy => hzone.mpr ⟨hCZ (hCXC hy), hCXsub hy⟩
      badBonds_subset := ?_
      fieldBonds_eq := ?_
      attached_eq := hatt
      storedBlocks_eq := hcore
      hotHull_subset := ?_
      component_meets := ?_ }
  · ext y
    constructor <;> intro hy
    · obtain ⟨z, hz, hyz⟩ := (mem_thickening _ _ _).mp (subset_of_mem_chainComponents hX hy)
      exact (mem_thickening _ _ _).mpr ⟨z, hzone.mpr ⟨hz, (hXof hy (hZY hz) (by omega) : z ∈ X)⟩, hyz⟩
    · obtain ⟨z, hz, hyz⟩ := (mem_thickening _ _ _).mp hy; obtain ⟨h1, h2⟩ := hzone.mp hz
      have hyY : y ∈ Y₀ := (mem_thickening _ _ _).mpr ⟨z, h1, hyz⟩
      exact hXof h2 hyY (by rw [supDist_comm]; omega)
  · intro y s hs; obtain ⟨hyZ, hyX⟩ := hzone.mp (mem_controlRegion.mpr (by rw [hs]; rfl))
    rw [markAt_restrict, if_pos hyX, markAt_coarseStateOf, if_pos hyZ] at hs; obtain rfl := Option.some.inj hs
    simp only [blockConfigAt, hCXiff hyX]
  · intro c hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hbadS.mp hc; have hm := hbad h1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, fun h => (Finset.mem_filter.mp hm).2 (hCXC h)⟩
  · ext c; rw [mem_storedFieldBonds_restrict, mem_storedFieldBonds_coarseStateOf]
    simp only [bondsOverBlocks, Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · refine fun ⟨⟨h1, h2⟩, h3⟩ => ⟨hzone.mpr ⟨h1, h3⟩, hzone.mpr ⟨h2, hXof h3 (hZY h2) ?_⟩⟩
      have := supDist_parentBlock_le_one hL2 c.1 (c.1 + unitStep (n * R.params.side) c.2) (supDist_add_unitStep_le _ _)
      omega
    · exact fun ⟨h1, h2⟩ => ⟨⟨(hzone.mp h1).1, (hzone.mp h2).1⟩, (hzone.mp h1).2⟩
  · intro z hz; obtain ⟨x, hx, hzx⟩ := (mem_thickening _ _ _).mp hz
    obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp hx
    rw [CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn, hhot] at hl
    have hlh := hotLumpsOn_subset_torusHotLumps hfit hLn' _ W hl
    obtain ⟨x₀, μ, ν, _, _, hcs, c, hc, rfl⟩ := (mem_hotLumpsOn_iff R.params hfit hLn' _ _ _).mp hl
    have hcl : c ∈ torusLumpOf R.params c := mem_torusLumpOf_self c
    have hhs : ∀ {w}, w ∈ torusLumpOf R.params c → w ∈ torusHotSites R.params W := fun hw =>
      by rw [torusHotSites, Finset.mem_biUnion]; exact ⟨_, hlh, hw⟩
    have hcY : c ∈ Yt := hW.1 ((mem_thickening _ _ _).mpr ⟨c, hhs hcl, by rw [supDist_self]; omega⟩)
    have hcb := hzone.mp (mem_sitesInBlocks.mp (hcs c hc))
    have hcL : c ∈ (q.restrict X).labelSet := hlab.mpr ⟨⟨hcY, hcb.1⟩, hcb.2⟩
    refine hnearlab hcL (hW.1 ((mem_thickening _ _ _).mpr ⟨x, hhs hxl, hzx⟩)) ?_
    have h5 := supDist_lt_of_mem_torusHotLumps hfit hLn' hlh hcl hxl
    have h6 := supDist_triangle_right c x z; omega
  · intro Xc hXc
    have hXt := mem_chainComponents_of_closed (S := Yt) (P := (q.restrict X).labelSet) (r := R.range)
      (fun _ hz => ((hlab.mp hz).1).1) (fun _ hv _ hu hd => hnearlab hv hu (by omega)) hXc
    obtain ⟨l, hl, w, hw⟩ := hW.2 Xc hXt; obtain ⟨hwl, hwX⟩ := Finset.mem_inter.mp hw
    have hlX := mem_hotLumpsOn_of_mem_chainComponents hfit hLn' (show 2 ^ 16 ≤ R.range by omega) hW.1 hXt hl hwl hwX
    refine ⟨l, ?_, w, hw⟩; rw [CongruentAdmission.frameHotLumpSites_eq_hotLumpsOn, hhot]
    obtain ⟨x, μ, ν, hlt, hK, hcorners, hcenter⟩ := (mem_hotLumpsOn_iff R.params hfit hLn' _ _ _).mp hlX
    refine (mem_hotLumpsOn_iff R.params hfit hLn' _ _ _).mpr ⟨x, μ, ν, hlt, hK, @fun u hu => ?_, hcenter⟩
    obtain ⟨⟨_, hz⟩, hx⟩ := hlab.mp (subset_of_mem_chainComponents hXc (hcorners u hu))
    exact mem_sitesInBlocks.mpr (hzone.mpr ⟨hz, hx⟩)
end Forward
-- Backward
variable (hR : R.ReadsCaseTests) (hLn : R.params.side ∣ n) (V : TorusField n) (W : TorusField (n * R.params.side))
  (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
  (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
include hR hLn
theorem coarseStateOf_eq_of_isAdmissibleState (q : CoarseState R n) (hq : IsHullState R.params R.nextRange V q.1)
    (hadm : ∀ X ∈ chainComponents R.nextRange q.1, (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X)
    (hc : q.IsExtension (hotCoreSites R V) W Yt ωt bad b) : coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q := by
  have hfit := hR.admissible; have hr' := hR.nextRange_ge
  have hL2 : 2 ≤ R.params.side := by have := hfit.L_ge; omega
  set C := hotCoreSites R V with hC
  have hsub : thickening (2 * R.nextRange) (torusHotSites R.params V) ⊆ q.1 := hq.1
  have hexX : ∀ {y}, y ∈ q.1 → ∃ X ∈ chainComponents R.nextRange q.1, y ∈ X := fun hy => exists_mem_chainComponents hy
  have hCXiff : ∀ {X y}, X ∈ chainComponents R.nextRange q.1 → y ∈ X → (y ∈ hotNeighbourhoodOn R X V ↔ y ∈ C) :=
    fun hX hy => mem_hotNeighbourhoodOn_iff R hfit hLn hr' hsub hX hy
  have hCXsub : ∀ {X}, X ∈ chainComponents R.nextRange q.1 → hotNeighbourhoodOn R X V ⊆ X :=
    fun hX => hotNeighbourhoodOn_subset R hfit hLn hr' hsub hX
  have hzq : q.markedZone ⊆ q.1 := Finset.filter_subset _ _
  have hCZ : C ⊆ q.markedZone := fun {y} hy => by
    obtain ⟨X, hX, hyX⟩ := hexX (hsub hy)
    exact (mem_controlRegion_restrict.mp ((hadm X hX).subset_dataZone ((hCXiff hX hyX).mpr hy))).1
  set T₀ := clusterSites q.storedBadBonds q.labelSet C with hT₀
  have hmarked (u) : u ∈ T₀ ↔ u ∈ clusterSites bad Yt C ∧ parentBlock R.params.side u ∈ q.markedZone :=
    clusterSites_cut (fun y => y ∈ q.markedZone) hc.mem_badBonds_iff hc.mem_support_iff
      (fun _ => ⟨fun h => ⟨h, hCZ h⟩, And.left⟩) u
  have hT₀block (u) (hu : u ∈ T₀) := ((hmarked u).mp hu).2
  have hclosed {v u} : v ∈ T₀ → u ∈ clusterSites bad Yt C → supDist v u ≤ 10 * R.range →
      u ∈ T₀ := fun hv hu hd => by
    refine (hmarked u).mpr ⟨hu, ?_⟩; by_contra hb; rw [supDist_comm] at hd
    rcases Finset.mem_union.mp hu with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨c, hcBad, rfl⟩ := Finset.mem_image.mp h
        exact (not_lt_of_ge hd) (hc.far_badBonds c hcBad hb v hv)
      · exact (not_lt_of_ge hd) (hc.far_support u h hb v hv)
    · exact hb (hCZ (mem_sitesInBlocks.mp h))
  have hcut {X} (hX : X ∈ chainComponents R.nextRange q.1) (u) : u ∈ clusterSites (q.restrict X).storedBadBonds
    (q.restrict X).labelSet (hotNeighbourhoodOn R X V) ↔ u ∈ T₀ ∧ parentBlock R.params.side u ∈ X :=
    clusterSites_cut (fun y => y ∈ X) (fun _ => mem_storedBadBonds_restrict) (fun _ => mem_labelSet_restrict)
    (fun _ => ⟨fun h => ⟨(hCXiff hX (hCXsub hX h)).mp h, hCXsub hX h⟩, fun h => (hCXiff hX h.2).mpr h.1⟩) u
  have hlocal {X} (hX : X ∈ chainComponents R.nextRange q.1) (u) : u ∈ attachedSites R.params.side R.range
    (q.restrict X).storedBadBonds (q.restrict X).labelSet (hotNeighbourhoodOn R X V) ↔
    u ∈ T₀ ∧ parentBlock R.params.side u ∈ X := by
    rw [(hadm X hX).attached_eq]; exact hcut hX u
  have hatt : attachedSites R.params.side R.range bad Yt C = T₀ := by
    refine Finset.Subset.antisymm ?_ ?_ <;> intro z hz
    · obtain ⟨X₁, hX₁, hzX₁, c, hc'⟩ := (mem_attachedSites_iff R.range bad Yt C).mp hz
      obtain ⟨hc1, hc2⟩ := Finset.mem_inter.mp hc'; have hcT : c ∈ T₀ := Finset.mem_union_right _ hc2
      have hcomp := restrict_chainComponents_of_closed (P := T₀) (S := clusterSites bad Yt C) (r := 10 * R.range)
        (fun u hu => ((hmarked u).mp hu).1) (fun _ hv _ hu hd => hclosed hv hu hd) hX₁ hc1 hcT
      exact subset_of_mem_chainComponents hcomp hzX₁
    · obtain ⟨X, hX, hyX⟩ := hexX (hzq (hT₀block z hz))
      obtain ⟨c, hc, hzc⟩ := attached_path_to_core R.range _ _ _ ((hlocal hX z).mpr ⟨hz, hyX⟩)
      have hb := mem_sitesInBlocks.mp hc
      have hcC : c ∈ attachedSites R.params.side R.range bad Yt C := sitesInBlocks_subset_attachedSites R.range bad Yt C
        (mem_sitesInBlocks.mpr ((hCXiff hX (hCXsub hX hb)).mp hb))
      exact (attached_chain_parents R.range bad Yt C hfit.L_ge hR.range_le hr' c hcC z
        (chainConnected_mono (fun u hu => ((hmarked u).mp ((hcut hX u).mp hu).1).1) (chainConnected_symm hzc))).1
  have hZ : storedBlocks R.params.side R.range bad Yt C = q.markedZone := by
    ext y; rw [mem_storedBlocks_iff, hatt]
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨u, rfl, t, ht, hut⟩; obtain ⟨X, hX, htX⟩ := hexX (hzq (hT₀block t ht))
      have hu := parentBlock_mem_storedBlocks_of_near R.range _ _ _ ((hlocal hX t).mpr ⟨ht, htX⟩) hut
      rw [(hadm X hX).storedBlocks_eq] at hu; exact (mem_controlRegion_restrict.mp hu).1
    · obtain ⟨X, hX, hyX⟩ := hexX (hzq hy)
      have hyp : y ∈ (q.restrict X).markedZone := mem_controlRegion_restrict.mpr ⟨hy, hyX⟩
      rw [← (hadm X hX).storedBlocks_eq, mem_storedBlocks_iff] at hyp
      obtain ⟨u, hu, t, ht, hut⟩ := hyp; exact ⟨u, hu, t, ((hlocal hX t).mp ht).1, hut⟩
  have hY : coarseHull R.params.side R.range R.nextRange bad Yt C = q.1 := by
    ext z; simp only [coarseHull, hZ]
    constructor <;> intro hz
    · obtain ⟨y, hy, hzy⟩ := (mem_thickening _ _ _).mp hz; obtain ⟨X, hX, hyX⟩ := hexX (hzq hy)
      suffices z ∈ X from subset_of_mem_chainComponents hX this
      · rw [(hadm X hX).eq_thickening]
        exact (mem_thickening _ _ _).mpr ⟨y, mem_controlRegion_restrict.mpr ⟨hy, hyX⟩, hzy⟩
    · obtain ⟨X, hX, hzX⟩ := hexX hz; rw [(hadm X hX).eq_thickening] at hzX
      obtain ⟨y, hy, hzy⟩ := (mem_thickening _ _ _).mp hzX
      exact (mem_thickening _ _ _).mpr ⟨y, (mem_controlRegion_restrict.mp hy).1, hzy⟩
  refine coarseState_ext _ _ hY fun y => ?_; rw [markAt_coarseStateOf]
  by_cases hyZ : y ∈ q.markedZone
  · rw [if_pos (hZ ▸ hyZ)]
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (mem_controlRegion.mp hyZ); rw [hs]; congr 1
    obtain ⟨X, hX, hyX⟩ := hexX (hzq hyZ); have hadmX := hadm X hX
    have hps : (q.restrict X).markAt y = some s := by rw [markAt_restrict, if_pos hyX, hs]
    refine blockConfigAt_eq (U := trivialField _) hs ?_ ?_ (hc.baseOffset_eq y s hs)
      ?_ ?_ hc.labeling_eq hc.field_eq
    · simp only [hadmX.isCore_eq y s hps, hCXiff hX hyX]
    · funext c; rw [Bool.eq_iff_iff, decide_eq_true_iff]
      have h := hc.mem_badBonds_iff (blockSite y c.1, c.2)
      simp only [mem_storedBadBonds, parentBlock_blockSite, hs, Option.some.injEq,
        exists_eq_left', siteOffset_blockSite, hyZ, and_true] at h
      exact h.symm
    · intro o
      rw [← labelAt_blockSite hs, ← mem_labelSet, hc.mem_support_iff, parentBlock_blockSite, and_iff_left hyZ]
    · intro c; let x := blockSite (L := R.params.side) y c.1
      let z := parentBlock R.params.side (x + unitStep (n * R.params.side) c.2)
      have hnear : supDist y z ≤ 1 := by
        have h := supDist_parentBlock_le_one hL2 x _ (supDist_add_unitStep_le _ c.2)
        rwa [show parentBlock R.params.side x = y from parentBlock_blockSite _ _] at h
      have hz : z ∈ q.markedZone → z ∈ X := fun h => mem_of_mem_chainComponents_of_supDist_le hX hyX (hzq h) (by omega)
      have h := Finset.ext_iff.mp hadmX.fieldBonds_eq (blockSite y c.1, c.2)
      simp only [mem_storedFieldBonds, parentBlock_blockSite, hps, Option.some.injEq, exists_eq_left',
        siteOffset_blockSite, bondsOverBlocks, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_controlRegion_restrict, hyZ, hyX] at h
      exact hZ.symm ▸ h.trans ⟨And.left, fun h => ⟨h, hz h⟩⟩
  · rw [if_neg (hZ ▸ hyZ)]; exact (Option.not_isSome_iff_eq_none.mp (mt mem_controlRegion.mpr hyZ)).symm
end ComponentAdmission
open ComponentAdmission in
theorem admissionIffComponentTests_holds : AdmissionIffComponentTests := by
  intro R hR n _ hside V q hq W Yt ωt bad b hbad hW; refine ⟨fun h => ?_, ?_⟩
  · subst h
    exact ⟨fun X hX => restrict_coarseStateOf_isAdmissibleState hR hside.1 V W Yt ωt bad b hbad hW hX,
      coarseStateOf_isExtension _ _ _ _ _ _ hR.side_le_six_mul_range⟩
  · exact fun ⟨h1, h2⟩ => coarseStateOf_eq_of_isAdmissibleState hR hside.1 V W Yt ωt bad b q hq h1 h2
end YangMills.Construction.ClusterExpansionOfAStep
