import YangMills.Polymers.Defects.CarriedSitesAndPaths
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.HoleFilling
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.Holes YangMills.Construction.HoleSavings
namespace HoleFamilyProof
open Holes.LinkComponentFacts (mem_linkComponent exists_eq_linkComponent_of_mem linkComponent_eq_of_mem
  self_mem_linkComponent linkComponent_mono succ_le_card_stable_add_card)
-- Follow a path and charge the growth of f only to first visits. A bound
-- on each prefix suffices to keep the entire path in B.
theorem card_bound_of_reachable {α : Type*} [DecidableEq α] (Q : α → α → Prop) (f : α → ℕ) (c : ℕ)
    (B : Finset α) (a : α) (hstep : ∀ x y, Q x y → f y ≤ f x + c) (hkeep : ∀ x, Relation.ReflTransGen Q a x → f x ≤
    f a + c * B.card → x ∈ B) {b : α} (hb : Relation.ReflTransGen Q a b) : b ∈ B ∧ f b + c ≤ f a + c * B.card := by
  have grow : ∃ A : Finset α, A ⊆ B ∧ b ∈ A ∧ ∀ z ∈ A, f z + c ≤ f a + c * A.card := by
    induction hb with
    | refl =>
      exact ⟨{a}, Finset.singleton_subset_iff.2 (hkeep a Relation.ReflTransGen.refl (by omega)), by simp, by simp⟩
    | @tail x y hx hy ih =>
      obtain ⟨A, hAB, hxA, hA⟩ := ih
      by_cases hyA : y ∈ A
      · exact ⟨A, hAB, hyA, hA⟩
      have hfy := (hstep x y hy).trans (hA x hxA)
      have hcard := Nat.mul_le_mul_left c (Finset.card_le_card hAB)
      have hyB := hkeep y (hx.tail hy) (by omega)
      refine ⟨insert y A, Finset.insert_subset hyB hAB, Finset.mem_insert_self _ _, fun z hz => ?_⟩
      rw [Finset.card_insert_of_notMem hyA, mul_add, mul_one]
      rcases Finset.mem_insert.1 hz with rfl | hzA
      · omega
      · have := hA z hzA; omega
  obtain ⟨A, hAB, hbA, hA⟩ := grow
  exact ⟨hAB hbA, (hA b hbA).trans (Nat.add_le_add_left (Nat.mul_le_mul_left c (Finset.card_le_card hAB)) _)⟩
variable {F : BlockFrame}
variable (hOdd : Odd F.blockSide)
include hOdd
theorem isLump_spec {g : LumpGrid F.blockSide} {l : Finset (F.Site F.depth)} (hl : IsLump g l) :
    l.Nonempty ∧ (∀ u ∈ l, ∀ v ∈ l, _root_.YangMills.Construction.LumpContours.supDist u v < 2 ^ 15) ∧
      ∀ u ∈ l, l ⊆ sitesBelow F.depth (enclosingCell u) := by
  obtain ⟨x, rfl⟩ := hl
  obtain ⟨h1, h2, h3⟩ := lumpOf_facts hOdd g x; refine ⟨⟨x, h1⟩, h3, fun u hu => ?_⟩
  rwa [((LumpContours.mem_sitesBelow_iff hOdd u _).1 (h2 hu) : enclosingCell u = enclosingCell x)]
def lumpSpread (x₀ : F.Site F.depth) (l : Finset (F.Site F.depth)) : ℕ := l.sup (LumpContours.supDist x₀)
omit hOdd in
theorem le_lumpSpread {x₀ u : F.Site F.depth} {l : Finset (F.Site F.depth)} (hu : u ∈ l) :
    _root_.YangMills.Construction.LumpContours.supDist x₀ u ≤ lumpSpread x₀ l := Finset.le_sup hu
theorem lumpSpread_le_of_within {g : LumpGrid F.blockSide} (x₀ : F.Site F.depth) {l l' : Finset (F.Site F.depth)}
    {r : ℕ} (hl' : IsLump g l') (hw : AreWithin r (lumpNeighbourhood l) (lumpNeighbourhood l')) :
    lumpSpread x₀ l' ≤ lumpSpread x₀ l + (r + 2 ^ 13 + 2 ^ 15) := by
  obtain ⟨p, hp, p', hp', hd⟩ := hw
  obtain ⟨v, hv, hvp⟩ := (HoleSites.mem_thicken_iff (2 ^ 12) _ _).1 hp
  obtain ⟨v', hv', hvp'⟩ := (HoleSites.mem_thicken_iff (2 ^ 12) _ _).1 hp'
  refine Finset.sup_le fun u hu => ?_
  have a1 := le_lumpSpread (x₀ := x₀) hv; have a2 := (isLump_spec hOdd hl').2.1 v' hv' u hu
  have t1 := FrameDistance.supDist_triangle x₀ v u
  have t2 := FrameDistance.supDist_triangle v p u
  have t3 := FrameDistance.supDist_triangle p p' u
  have t4 := FrameDistance.supDist_triangle p' v' u
  rw [FrameDistance.supDist_comm p' v'] at t4; omega
omit hOdd in
theorem le_holeScale {J₀ : ℕ} (hJ : 1 ≤ J₀) (i : ℕ) : 2 ^ 16 ≤ holeScale J₀ i := by
  unfold holeScale lumpRange; nlinarith [(Nat.one_le_pow _ _ (by omega) : 1 ≤ (40 * J₀) ^ i)]
omit hOdd in
theorem holeScale_succ (J₀ i : ℕ) : holeScale J₀ (i + 1) = 10 * holeRadius J₀ i := by
  simp only [holeScale, holeRadius, pow_succ]; ring
omit hOdd in
theorem topScaleIndex_facts {J₀ L : ℕ} (hJ : 1 ≤ J₀) (hL : holeScale J₀ (2 * J₀) ^ 2 ≤ L) :
    2 * J₀ ≤ topScaleIndex J₀ L ∧ holeScale J₀ (topScaleIndex J₀ L) ^ 2 ≤ L ∧
      16 * J₀ * holeScale J₀ (topScaleIndex J₀ L) ≤ L := by
  have hlo : 16 * J₀ ≤ holeScale J₀ (2 * J₀) := by
    refine le_trans ?_ (Holes.LinkComponentFacts.holeScale_mono J₀ hJ (by omega : 1 ≤ 2 * J₀))
    simp only [holeScale, lumpRange, pow_one]; omega
  have h4 : 2 * J₀ ≤ L := by
    have : holeScale J₀ (2 * J₀) ≤ holeScale J₀ (2 * J₀) ^ 2 := le_self_pow₀ (by omega) (by decide); omega
  have a1 : 2 * J₀ ≤ topScaleIndex J₀ L := Nat.le_findGreatest h4 hL
  have a2 : holeScale J₀ (topScaleIndex J₀ L) ^ 2 ≤ L :=
    Nat.findGreatest_spec (P := fun i => holeScale J₀ i ^ 2 ≤ L) h4 hL
  refine ⟨a1, a2, ?_⟩
  have := hlo.trans (Holes.LinkComponentFacts.holeScale_mono J₀ hJ a1); nlinarith
theorem exists_cell_near {g : LumpGrid F.blockSide} {l : Finset (F.Site F.depth)} (hl : IsLump g l)
    {x₀ : F.Site F.depth} {y : F.Cell} (hx : enclosingCell x₀ = y) (hm : lumpSpread x₀ l ≤ 1 * F.blockSide) :
    ∃ z, cellSupDist y z ≤ 1 ∧ l ⊆ sitesBelow F.depth z := by
  obtain ⟨⟨u, hu⟩, _, h3⟩ := isLump_spec hOdd hl
  have hd := cellSupDist_enclosingCell_le hOdd 1 x₀ u ((le_lumpSpread hu).trans hm)
  rw [hx] at hd; exact ⟨enclosingCell u, hd, h3 u hu⟩
section HoleDataFacts
variable {a s θ : ℝ} {J₀ : ℕ} {g : LumpGrid F.blockSide} (D : HoleData F g a s θ J₀)
theorem hot_spec {l : Finset (F.Site F.depth)} (hl : l ∈ D.hotFineLumps) :
    IsLump g l ∧ ∃ y ∈ D.cells, l ⊆ sitesBelow F.depth y := by
  obtain ⟨p, hp, _, x, hx, rfl⟩ := TopHotPlaquetteCost.exists_hot_plaquette_of_mem_hotLumps g hl
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 ((Finset.mem_filter.1 hp).2.2 hx : x ∈ cutBelow F.depth D.cells)
  refine ⟨⟨x, rfl⟩, y, hy, ?_⟩
  simpa only [← (LumpContours.mem_sitesBelow_iff hOdd x y).1 hxy] using (lumpOf_facts hOdd g x).2.1
-- Use the same path bound inside a prescribed neighbourhood and inside
-- a component whose cardinality is already known.
theorem component_bound {r : ℕ} (hr : 2 ^ 16 ≤ r) {h : Finset (Finset (F.Site F.depth))}
    (hlump : ∀ l ∈ h, IsLump g l) {l₀ : Finset (F.Site F.depth)} (hl₀ : l₀ ∈ h) {x₀ : F.Site F.depth} (hx₀ : x₀ ∈ l₀)
    (A : Finset (Finset (F.Site F.depth))) (hcard : A.card < J₀) (hA : ∀ l ∈ linkComponent r h l₀, lumpSpread x₀ l ≤
    2 * J₀ * r → l ∈ A) : ∀ l ∈ linkComponent r h l₀, l ∈ A ∧ lumpSpread x₀ l + 2 * r ≤ 2 * J₀ * r := by
  have hbound : lumpSpread x₀ l₀ + 2 * r * A.card ≤ 2 * J₀ * r := by
    have hs : lumpSpread x₀ l₀ ≤ 2 ^ 15 :=
      Finset.sup_le fun u hu => ((isLump_spec hOdd (hlump l₀ hl₀)).2.1 x₀ hx₀ u hu).le
    have hmul := Nat.mul_le_mul_left (2 * r) (show A.card + 1 ≤ J₀ from hcard); linarith
  have step (x y) (hy : LumpsLinked r h x y) : lumpSpread x₀ y ≤ lumpSpread x₀ x + 2 * r := by
    have := lumpSpread_le_of_within hOdd x₀ (hlump y hy.2.1) hy.2.2; omega
  intro l hl
  obtain ⟨hm, hs⟩ := card_bound_of_reachable (LumpsLinked r h) (lumpSpread x₀) (2 * r) A l₀ step
    (fun x hx hx' => hA x (mem_linkComponent.2 ⟨by
      cases hx with
      | refl => exact hl₀
      | tail _ hy => exact hy.2.1, hx⟩) (hx'.trans hbound))
    (mem_linkComponent.1 hl).2
  exact ⟨hm, hs.trans hbound⟩
theorem component_small {r : ℕ} (hr : 2 ^ 16 ≤ r) (hbig : 16 * J₀ * r ≤ F.blockSide) {y : F.Cell}
    {h : Finset (Finset (F.Site F.depth))} (hlump : ∀ l ∈ h, IsLump g l) (hnc : ¬ IsCrowded J₀ h y)
    {l₀ : Finset (F.Site F.depth)} (hl₀ : l₀ ∈ h) (hy : l₀ ⊆ sitesBelow F.depth y) : (linkComponent r h l₀).card <
    J₀ ∧ ∀ l' ∈ linkComponent r h l₀, ∃ z, cellSupDist y z ≤ 1 ∧ l' ⊆ sitesBelow F.depth z := by
  obtain ⟨⟨x₀, hx₀⟩, _, _⟩ := isLump_spec hOdd (hlump l₀ hl₀)
  have hcell : enclosingCell x₀ = y := (LumpContours.mem_sitesBelow_iff hOdd x₀ y).1 (hy hx₀)
  have hlim : 2 * J₀ * r ≤ 1 * F.blockSide := by linarith [Nat.zero_le (J₀ * r)]
  have hcard : (nearbyLumps h y).card < J₀ := Nat.lt_of_not_ge hnc
  have hcover (l) (hl : l ∈ linkComponent r h l₀) (hs : lumpSpread x₀ l ≤ 2 * J₀ * r) : l ∈ nearbyLumps h y := by
    have hlh := (mem_linkComponent.1 hl).1
    obtain ⟨z, hz, hsub⟩ := exists_cell_near hOdd (hlump l hlh) hcell (hs.trans hlim)
    have hz' := (mem_cellBall_dist y 2 z).2 (hz.trans (by decide))
    exact Finset.mem_filter.2 ⟨hlh, hsub.trans (Finset.subset_biUnion_of_mem (sitesBelow F.depth) hz')⟩
  have bound := component_bound hOdd hr hlump hl₀ hx₀ _ hcard hcover
  have hsub : linkComponent r h l₀ ⊆ nearbyLumps h y := fun l hl => (bound l hl).1
  refine ⟨lt_of_le_of_lt (Finset.card_le_card hsub) hcard, fun l hl => ?_⟩
  have := (bound l hl).2
  exact exists_cell_near hOdd (hlump l (mem_linkComponent.1 hl).1) hcell (by omega)
structure HoleSetting (D : HoleData F g a s θ J₀) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) :
    Prop where
  one_le : 1 ≤ J₀
  odd_side : Odd F.blockSide
  extent_ge : ∀ i, 64 ≤ F.extent i
  top_ge : 2 * J₀ ≤ topScaleIndex J₀ F.blockSide
  top_sq_le : holeScale J₀ (topScaleIndex J₀ F.blockSide) ^ 2 ≤ F.blockSide
  top_mul_le : 16 * J₀ * holeScale J₀ (topScaleIndex J₀ F.blockSide) ≤ F.blockSide
  anchor_mem : ∀ k', (∃ l ∈ k', l ∈ D.hotFineLumps) → ∃ l ∈ k', o k' ∈ l
variable {D} {o : Finset (Finset (F.Site F.depth)) → F.Site F.depth}
omit hOdd
theorem mem_componentsWithin {r : ℕ} {h k k' : Finset (Finset (F.Site F.depth))} :
    k' ∈ componentsWithin r h k ↔ k' ∈ linkComponents r h ∧ k' ⊆ k := by simp [componentsWithin]
theorem eq_linkComponent_of_mem {r : ℕ} {k : Finset (Finset (F.Site F.depth))}
    (hk : k ∈ linkComponents r D.hotFineLumps)
    {l : Finset (F.Site F.depth)} (hl : l ∈ k) : k = linkComponent r D.hotFineLumps l ∧ l ∈ D.hotFineLumps := by
  obtain ⟨l₁, _, e⟩ := exists_eq_linkComponent_of_mem hk
  rw [e] at hl; exact ⟨(Eq.trans e (linkComponent_eq_of_mem hl).symm), (mem_linkComponent.1 hl).1⟩
theorem mem_lumpNeighbourhood_self {l : Finset (F.Site F.depth)} {x : F.Site F.depth} (hx : x ∈ l) :
    x ∈ lumpNeighbourhood l :=
  (HoleSites.mem_thicken_iff (2 ^ 12) _ _).2 ⟨x, hx, by rw [HoleFilling.supDist_self]; norm_num⟩
-- A stable component captures every hot neighbourhood meeting the
-- next scale, and all the captured points already lie at half radius.
theorem part_facts (X : HoleSetting D o) {k : Finset (Finset (F.Site F.depth))} (hkc : k.card < J₀) {i : ℕ}
    (hf : IsStableIndex J₀ D.hotFineLumps k i) {k' : Finset (Finset (F.Site F.depth))} (hk' : k' ∈
    componentsWithin (holeScale J₀ i) D.hotFineLumps k) : ∃ l₀ ∈ k', l₀ ∈ D.hotFineLumps ∧ o k' ∈ l₀ ∧ k' =
    linkComponent (holeScale J₀ (i + 1)) D.hotFineLumps l₀ ∧ ∀ l ∈ D.hotFineLumps, ∀ u ∈ lumpNeighbourhood l, l ∈ k' ∨
    LumpContours.supDist (o k') u ≤ holeScale J₀ (i + 1) → 2 * LumpContours.supDist (o k') u ≤ holeRadius J₀ i := by
  have hlump : ∀ l ∈ D.hotFineLumps, IsLump g l := fun l hl => (hot_spec X.odd_side D hl).1
  obtain ⟨h1, h2⟩ := mem_componentsWithin.1 hk'
  obtain ⟨l₁, hl₁, e₁⟩ := exists_eq_linkComponent_of_mem h1
  have hm : l₁ ∈ k' := e₁.symm ▸ self_mem_linkComponent _ hl₁
  obtain ⟨l₀, hl₀, hol⟩ := X.anchor_mem k' ⟨l₁, hm, hl₁⟩
  obtain ⟨e0, hl₀h⟩ := eq_linkComponent_of_mem h1 hl₀
  have hk'2 : k' ∈ componentsWithin (holeScale J₀ (i + 1)) D.hotFineLumps k := by rwa [← hf]
  have e3 := (eq_linkComponent_of_mem (mem_componentsWithin.1 hk'2).1 hl₀).1
  refine ⟨l₀, hl₀, hl₀h, hol, e3, ?_⟩
  have hcard : (linkComponent (holeScale J₀ i) D.hotFineLumps l₀).card < J₀ :=
    e0 ▸ lt_of_le_of_lt (Finset.card_le_card h2) hkc
  intro l hhot u hu h
  have hl : l ∈ k' := h.elim id fun hd => e3.symm ▸ mem_linkComponent.2
    ⟨hhot, Relation.ReflTransGen.single ⟨hl₀h, hhot, o k', mem_lumpNeighbourhood_self hol, u, hu, hd⟩⟩
  rw [e0] at hl
  have hscale := le_holeScale X.one_le i
  have hs := (component_bound X.odd_side hscale hlump hl₀h hol _ hcard (fun _ h _ => h) l hl).2
  obtain ⟨v, hv, hvu⟩ := (HoleSites.mem_thicken_iff (2 ^ 12) _ _).1 hu; have := le_lumpSpread (x₀ := o k') hv
  have ht := FrameDistance.supDist_triangle (o k') v u
  have he : holeRadius J₀ i = 2 * (2 * J₀ * holeScale J₀ i) := by unfold holeRadius; ring
  omega
theorem mem_outerBox (H : Hole F) (p : F.Site F.depth) : p ∈ H.outerBox ↔ _root_.YangMills.Construction.LumpContours.supDist H.centre p ≤ 2 * H.radius := by
  unfold Hole.outerBox; simp [HoleSites.mem_thicken_iff]
theorem mem_innerBox (H : Hole F) (p : F.Site F.depth) : p ∈ H.innerBox ↔ _root_.YangMills.Construction.LumpContours.supDist H.centre p ≤ H.radius := by
  unfold Hole.innerBox; simp [HoleSites.mem_thicken_iff]
def partHole (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) (J₀ i : ℕ)
    (k' : Finset (Finset (F.Site F.depth))) : Hole F := ⟨k', o k', holeRadius J₀ i⟩
theorem holeRadius_facts (X : HoleSetting D o) {i : ℕ} (hi : i < topScaleIndex J₀ F.blockSide) :
    99 ≤ holeRadius J₀ i ∧ 100 * holeRadius J₀ i ^ 2 ≤ F.blockSide ∧ 10 * holeRadius J₀ i ≤ holeScale J₀
    (topScaleIndex J₀ F.blockSide) ∧ holeRadius J₀ i = 4 * J₀ * holeScale J₀ i ∧ 2 ^ 16 ≤ holeScale J₀ i := by
  have hJ := X.one_le; have h1 := le_holeScale hJ i
  have h2 := holeScale_succ J₀ i
  have h3 : holeScale J₀ (i + 1) ≤ holeScale J₀ (topScaleIndex J₀ F.blockSide) := Holes.LinkComponentFacts.holeScale_mono J₀ hJ hi
  have h4 : holeRadius J₀ i = 4 * J₀ * holeScale J₀ i := rfl
  have h5 : 4 * holeScale J₀ i ≤ holeRadius J₀ i := h4.symm ▸ (by nlinarith)
  refine ⟨by omega, ?_, by omega, h4, h1⟩
  have h6 : (10 * holeRadius J₀ i) ^ 2 ≤ holeScale J₀ (topScaleIndex J₀ F.blockSide) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith [X.top_sq_le]
/-- At a scale covering both radii and the gap, the two anchors are linked. -/
theorem linked_of_close_boxes {H H' : Hole F} {l l' : Finset (F.Site F.depth)}
    (hl : l ∈ D.hotFineLumps) (hl' : l' ∈ D.hotFineLumps) (ho : H.centre ∈ l) (ho' : H'.centre ∈ l') {gap r : ℕ}
    (hw : AreWithin gap H.outerBox H'.outerBox) (hr : 2 * H.radius + gap + 2 * H'.radius ≤ r) :
    linkComponent r D.hotFineLumps l = linkComponent r D.hotFineLumps l' := by
  obtain ⟨p, hp, q, hq, d⟩ := hw
  refine (linkComponent_eq_of_mem (mem_linkComponent.mpr ⟨hl',
    Relation.ReflTransGen.single ⟨hl, hl', H.centre, mem_lumpNeighbourhood_self ho,
      H'.centre, mem_lumpNeighbourhood_self ho', ?_⟩⟩)).symm
  refine (FrameDistance.supDist_triangle H.centre q H'.centre).trans ?_
  rw [FrameDistance.supDist_comm q H'.centre]
  exact (Nat.add_le_add ((FrameDistance.supDist_triangle _ p _).trans
    (Nat.add_le_add ((mem_outerBox _ p).mp hp) d)) ((mem_outerBox _ q).mp hq)).trans hr

theorem outer_apart (X : HoleSetting D o) {k : Finset (Finset (F.Site F.depth))} (hkc : k.card < J₀) {i : ℕ}
    (hf : IsStableIndex J₀ D.hotFineLumps k i) {k₁ k₂ : Finset (Finset (F.Site F.depth))} (h₁ : k₁ ∈ componentsWithin
    (holeScale J₀ i) D.hotFineLumps k) (h₂ : k₂ ∈ componentsWithin (holeScale J₀ i) D.hotFineLumps k) (hne : k₁ ≠
    k₂) : ¬ AreWithin (5 * holeRadius J₀ i) (partHole o J₀ i k₁).outerBox (partHole o J₀ i k₂).outerBox := by
  intro hw; obtain ⟨l₁, _, hl₁, ho₁, e₁, _⟩ := part_facts X hkc hf h₁
  obtain ⟨l₂, _, hl₂, ho₂, e₂, _⟩ := part_facts X hkc hf h₂; apply hne
  refine e₁.trans ((linked_of_close_boxes hl₁ hl₂ ho₁ ho₂ hw ?_).trans e₂.symm); simp only [partHole]
  have hR := holeScale_succ J₀ i; omega
theorem holeRadius_lt (hJ : 1 ≤ J₀) {i i' : ℕ} (hi : i < i') : 40 * holeRadius J₀ i ≤ holeRadius J₀ i' := by
  have h1 : holeScale J₀ (i + 1) ≤ holeScale J₀ i' := Holes.LinkComponentFacts.holeScale_mono J₀ hJ hi
  have h2 := holeScale_succ J₀ i
  have h3 : holeRadius J₀ i' = 4 * J₀ * holeScale J₀ i' := rfl; exact h3.symm ▸ (by nlinarith)
theorem annulus_disjoint_of_lt (X : HoleSetting D o) {k : Finset (Finset (F.Site F.depth))} (hkc : k.card < J₀)
    {i i' : ℕ} (hf : IsStableIndex J₀ D.hotFineLumps k i) (hf' : IsStableIndex J₀ D.hotFineLumps k i') (hii : i < i')
    {k₁ k₂ : Finset (Finset (F.Site F.depth))} (h₁ : k₁ ∈ componentsWithin (holeScale J₀ i) D.hotFineLumps k)
    (h₂ : k₂ ∈ componentsWithin (holeScale J₀ i') D.hotFineLumps k) {x : F.Site F.depth}
    (hx₁ : x ∈ (partHole o J₀ i k₁).annulus) (hx₂ : x ∈ (partHole o J₀ i' k₂).annulus) : False := by
  obtain ⟨l₁, m₁, hl₁, ho₁, _, _⟩ := part_facts X hkc hf h₁
  obtain ⟨l₂, m₂, hl₂, ho₂, _, hb₂⟩ := part_facts X hkc hf' h₂
  obtain ⟨a1, _⟩ := Finset.mem_sdiff.1 hx₁
  obtain ⟨a2, a3⟩ := Finset.mem_sdiff.1 hx₂; rw [mem_outerBox] at a1 a2
  rw [mem_innerBox] at a3; simp only [partHole] at a1 a2 a3
  have hR := holeRadius_lt X.one_le hii; have hR' := holeScale_succ J₀ i'
  have t1 := FrameDistance.supDist_triangle (o k₂) x (o k₁); rw [FrameDistance.supDist_comm x (o k₁)] at t1
  have h3 := hb₂ l₁ hl₁ (o k₁) (mem_lumpNeighbourhood_self ho₁) (Or.inr (by omega))
  have t2 := FrameDistance.supDist_triangle (o k₂) (o k₁) x; omega
-- The annulus lies in the very same cut used to estimate the unmodified
-- field. Its centre controls both the wall condition and the ball condition.
theorem annulus_subset_localCut (X : HoleSetting D o) {k : Finset (Finset (F.Site F.depth))}
    (hkc : k.card < J₀) {i : ℕ} (hf : IsStableIndex J₀ D.hotFineLumps k i) {k' : Finset (Finset (F.Site F.depth))}
    (hk' : k' ∈ componentsWithin (holeScale J₀ i) D.hotFineLumps k) (hi : i < topScaleIndex J₀ F.blockSide)
    {y : F.Cell} (hball : ∀ l ∈ k, ∃ z, cellSupDist y z ≤ 1 ∧ l ⊆ sitesBelow F.depth z) : (partHole o J₀ i k').annulus ⊆
      cutBelow F.depth (D.cells ∩ cellBall y 3) \ lumpsNeighbourhood D.hotFineLumps := fun x hx => by
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.1 hx
  obtain ⟨l₀, m₀, hl₀, ho₀, _, hb⟩ := part_facts X hkc hf hk'
  obtain ⟨r1, r2, _, hR, _⟩ := holeRadius_facts X hi
  have hdist := (mem_outerBox _ x).1 hp; simp only [partHole] at hdist
  refine Finset.mem_sdiff.2 ⟨?_, fun hnear => ?_⟩
  · obtain ⟨z, hz, hsub⟩ := (hot_spec X.odd_side D hl₀).2
    have hc := (LumpContours.mem_sitesBelow_iff X.odd_side _ _).1 (hsub ho₀)
    have hd : LumpContours.supDist (o k') x ≤ 1 * F.blockSide := by nlinarith
    have hcd := cellSupDist_enclosingCell_le X.odd_side 1 _ _ hd; rw [hc] at hcd
    refine AwayFromBadCells.mem_cutBelow.2 ⟨enclosingCell x, Finset.mem_inter.2 ⟨?_, ?_⟩, (LumpContours.mem_sitesBelow_iff X.odd_side x _).2 rfl⟩
    · by_contra hout
      have hs : ∀ i, 0 < F.extent i := fun i => by have := X.extent_ge i; omega
      have hw := D.wall_free l₀ hl₀ z hz hsub (enclosingCell x)
        (Finset.mem_sdiff.2 ⟨TopHotPlaquetteCost.mem_torusCells hs _, hout⟩)
      omega
    · obtain ⟨z', hz', hsub'⟩ := hball l₀ ((mem_componentsWithin.1 hk').2 m₀)
      have he : z' = z := ((LumpContours.mem_sitesBelow_iff X.odd_side _ _).1 (hsub' ho₀)).symm.trans hc
      rw [he] at hz'
      have := PatchLocality.cellSupDist_triangle y z (enclosingCell x)
      exact (mem_cellBall_dist y 3 _).2 (by omega)
  · obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.1 hnear
    have hs := holeScale_succ J₀ i; have hdist' := hb l hl x hxl (Or.inr (by omega))
    apply hn; exact (mem_innerBox _ x).2 (show LumpContours.supDist (o k') x ≤ holeRadius J₀ i by omega)
theorem mem_componentHoles {h k : Finset (Finset (F.Site F.depth))} {i : ℕ} {H : Hole F} :
    H ∈ componentHoles J₀ h k i o ↔ ∃ k' ∈ componentsWithin (holeScale J₀ i) h k, H = partHole o J₀ i k' := by
  simp only [componentHoles, Finset.mem_image, partHole]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm
theorem annulusEnergy_sum_le (X : HoleSetting D o) (ha : 0 ≤ a) {k : Finset (Finset (F.Site F.depth))}
    (hkc : k.card < J₀) {y₁ : F.Cell} (hball : ∀ l ∈ k, ∃ z, cellSupDist y₁ z ≤ 1 ∧ l ⊆ sitesBelow F.depth z)
    (Fr : Finset ℕ) (hFr : ∀ i ∈ Fr, i < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k i) : ∑ i ∈
    Fr, ∑ H ∈ componentHoles J₀ D.hotFineLumps k i o, H.annulusEnergy (D.chain 0) ≤ D.energyOver (cellBall y₁ 3) := by
  let holes (i : ℕ) := componentHoles J₀ D.hotFineLumps k i o
  -- Keep the scale as part of the index until disjointness is known.
  have pw : (Fr.sigma holes : Set (Sigma fun _ : ℕ => Hole F)).PairwiseDisjoint
      (fun z => cutPlaquettes (cutBelow 0 z.2.annulus)) := by
    rintro ⟨i, H⟩ hH ⟨i', H'⟩ hH' hne; refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    obtain ⟨hi, hHi⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hH)
    obtain ⟨hi', hHi'⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hH')
    change H ∈ holes i at hHi; change H' ∈ holes i' at hHi'
    obtain ⟨k₁, hk₁, rfl⟩ := mem_componentHoles.1 hHi; obtain ⟨k₂, hk₂, rfl⟩ := mem_componentHoles.1 hHi'
    obtain ⟨f, hf, hz⟩ := AwayFromBadCells.mem_cutBelow.1 (LumpContours.mem_cutPlaquettes.1 h1).1
    obtain ⟨f', hf', hz'⟩ := AwayFromBadCells.mem_cutBelow.1 (LumpContours.mem_cutPlaquettes.1 h2).1
    have e := BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow (Nat.zero_le _) (Nat.le_succ _) X.odd_side hz hz'
    subst e; rcases lt_trichotomy i i' with h | h | h
    · exact annulus_disjoint_of_lt X hkc (hFr i hi).2 (hFr i' hi').2 h hk₁ hk₂ hf hf'
    · subst h; have hkne : k₁ ≠ k₂ := fun e => hne (by rw [e])
      exact outer_apart X hkc (hFr i hi).2 hk₁ hk₂ hkne
        ⟨f, (Finset.mem_sdiff.1 hf).1, f, (Finset.mem_sdiff.1 hf').1, by rw [HoleFilling.supDist_self]; omega⟩
    · exact annulus_disjoint_of_lt X hkc (hFr i' hi').2 (hFr i hi).2 h hk₂ hk₁ hf' hf
  change ∑ i ∈ Fr, ∑ H ∈ holes i, H.annulusEnergy (D.chain 0) ≤ _
  rw [Finset.sum_sigma' Fr holes (fun _ H => H.annulusEnergy (D.chain 0))]
  unfold Hole.annulusEnergy; rw [← Finset.sum_biUnion pw]
  refine le_trans ?_ (AwayFromBadCells.cutChainEnergy_off_neighbourhood_le (D := D) ha X.odd_side
    (B := D.cells ∩ cellBall y₁ 3) (B₃ := cellBall y₁ 3) Finset.inter_subset_left Finset.inter_subset_right)
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg ha (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun c _ => BlockLevels.blockFit_nonneg _ _ c))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => CutAction.plaquetteEnergy_nonneg _ p
  obtain ⟨⟨i, H⟩, hH, hpH⟩ := Finset.mem_biUnion.1 hp; obtain ⟨hi, hHi⟩ := Finset.mem_sigma.mp hH
  change H ∈ holes i at hHi; obtain ⟨k₁, hk₁, rfl⟩ := mem_componentHoles.1 hHi
  have hsub := annulus_subset_localCut X hkc (hFr i hi).2 hk₁ (hFr i hi).1 hball
  exact BlockLevels.cutPlaquettes_mono (BlockLevels.cutBelow_mono 0 hsub) hpH
variable {C : ℝ}
theorem mem_componentsAtCore {k : Finset (Finset (F.Site F.depth))} : k ∈ D.componentsAtCore C ↔
      k ∈ linkComponents (holeScale J₀ (topScaleIndex J₀ F.blockSide)) D.hotFineLumps ∧
      ∃ l ∈ k, ∃ y ∈ D.coreCells C 3, l ⊆ sitesBelow F.depth y := by
  simp [HoleData.componentsAtCore, componentsNearCells]
theorem mem_holesAt {idx : Finset (Finset (F.Site F.depth)) → ℕ} {H : Hole F} :
    H ∈ D.holesAt C idx o ↔ ∃ k ∈ D.componentsAtCore C,
      ∃ k' ∈ componentsWithin (holeScale J₀ (idx k)) D.hotFineLumps k, H = partHole o J₀ (idx k) k' := by
  simp only [HoleData.holesAt, allHoles, Finset.mem_biUnion, mem_componentHoles, HoleData.componentsAtCore]
theorem exists_hole_of_core (X : HoleSetting D o) {idx : Finset (Finset (F.Site F.depth)) → ℕ} (hfree : ∀ k ∈
    D.componentsAtCore C, idx k < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k (idx k))
    {l : Finset (F.Site F.depth)} (hl : l ∈ D.hotFineLumps) {y : F.Cell} (hy : y ∈ D.coreCells C 3)
    (hsub : l ⊆ sitesBelow F.depth y) : ∃ H ∈ D.holesAt C idx o, l ∈ H.lumps := by
  let k := linkComponent (holeScale J₀ (topScaleIndex J₀ F.blockSide)) D.hotFineLumps l
  have hk : k ∈ D.componentsAtCore C :=
    mem_componentsAtCore.2 ⟨Finset.mem_image_of_mem _ hl, l, self_mem_linkComponent _ hl, y, hy, hsub⟩
  refine ⟨partHole o J₀ (idx k) (linkComponent (holeScale J₀ (idx k)) D.hotFineLumps l),
    mem_holesAt.2 ⟨k, hk, _, ?_, rfl⟩, self_mem_linkComponent _ hl⟩
  exact mem_componentsWithin.2 ⟨Finset.mem_image_of_mem _ hl,
    linkComponent_mono (Holes.LinkComponentFacts.holeScale_mono J₀ X.one_le (hfree k hk).1.le) l⟩
theorem exists_good_index (X : HoleSetting D o) (ha : 0 ≤ a) {k : Finset (Finset (F.Site F.depth))}
    (hk : k ∈ D.componentsAtCore C) : ∃ i, i < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k i ∧
    k.card < J₀ ∧ (∑ H ∈ componentHoles J₀ D.hotFineLumps k i o, H.annulusEnergy (D.chain 0)) *
    ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) ≤ C * s ^ 2 := by
  have hJ := X.one_le
  have hlump : ∀ l ∈ D.hotFineLumps, IsLump g l := fun l hl => (hot_spec X.odd_side D hl).1
  have hrI := le_holeScale hJ (topScaleIndex J₀ F.blockSide)
  obtain ⟨hc, l, hl, y, hy, hsub⟩ := mem_componentsAtCore.1 hk
  obtain ⟨e, hlh⟩ := eq_linkComponent_of_mem hc hl
  have hsm := component_small X.odd_side hrI X.top_mul_le hlump (D.not_isCrowded_of_mem_coreCells (by norm_num) hy) hlh hsub
  rw [← e] at hsm; obtain ⟨hkc, hball⟩ := hsm
  have hcount := succ_le_card_stable_add_card J₀ (topScaleIndex J₀ F.blockSide) hJ k hc
  have t1 := X.top_ge
  let I := (Finset.range (topScaleIndex J₀ F.blockSide)).filter (IsStableIndex J₀ D.hotFineLumps k)
  have hFr : ∀ i ∈ I, i < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k i :=
    fun i hi => (Finset.mem_filter.1 hi).imp_left Finset.mem_range.mp
  have hsum := annulusEnergy_sum_le X ha hkc hball _ hFr
  have hexc := D.energyOver_lt_of_core (C := C) (by norm_num) hy
  have hne : I.Nonempty := Finset.card_pos.mp (by unfold I; omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _
    (fun i => ∑ H ∈ componentHoles J₀ D.hotFineLumps k i o, H.annulusEnergy (D.chain 0)) hne
  refine ⟨i, (hFr i hi).1, (hFr i hi).2, hkc, ?_⟩
  have h1 := Finset.card_nsmul_le_sum _ _ _ hmin; rw [nsmul_eq_mul] at h1
  have hT : 0 ≤ ∑ H ∈ componentHoles J₀ D.hotFineLumps k i o, H.annulusEnergy (D.chain 0) :=
    Finset.sum_nonneg fun H _ => Finset.sum_nonneg fun p _ => CutAction.plaquetteEnergy_nonneg _ _
  have hcc : (topScaleIndex J₀ F.blockSide : ℝ) - J₀ ≤ I.card := by
    have ht : topScaleIndex J₀ F.blockSide ≤ I.card + J₀ := by unfold I; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast ht)
  nlinarith [mul_le_mul_of_nonneg_left hcc hT]
theorem isHoleFamily_of (X : HoleSetting D o) {idx : Finset (Finset (F.Site F.depth)) → ℕ}
    (hidx : ∀ k ∈ D.componentsAtCore C, idx k < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k
    (idx k) ∧ k.card < J₀ ∧ (∑ H ∈ componentHoles J₀ D.hotFineLumps k (idx k) o, H.annulusEnergy (D.chain 0)) *
    ((topScaleIndex J₀ F.blockSide : ℝ) - J₀) ≤ C * s ^ 2) : D.IsHoleFamily C idx o := by
  have hJ := X.one_le
  have hcard := fun k hk => (hidx k hk).2.2.1
  have hfree := fun k hk => (⟨(hidx k hk).1, (hidx k hk).2.1⟩ :
    idx k < topScaleIndex J₀ F.blockSide ∧ IsStableIndex J₀ D.hotFineLumps k (idx k))
  refine ⟨@fun H hH => ?_, @fun k hk H hH => ?_, ?_, ?_, fun k hk => (hidx k hk).2.2.2⟩
  · obtain ⟨k, hk, k', hk', rfl⟩ := mem_holesAt.1 hH
    have r := holeRadius_facts X (hfree k hk).1; exact ⟨r.1, r.2.1⟩
  · obtain ⟨k', hk', rfl⟩ := mem_componentHoles.1 hH
    obtain ⟨l, m, hl, ho, _, _⟩ := part_facts X (hcard k hk) (hfree k hk).2 hk'
    have htop := (eq_linkComponent_of_mem (mem_componentsAtCore.1 hk).1 ((mem_componentsWithin.1 hk').2 m)).1
    refine ⟨l, hl, htop.symm, fun x hx => ?_⟩
    exact (HoleSites.mem_thicken_iff _ _ _).2 ⟨o k', ho, (mem_outerBox _ x).1 hx⟩
  · intro H hH H' hH' hne hw; obtain ⟨ka, hka, k₁, hk₁, rfl⟩ := mem_holesAt.1 hH
    obtain ⟨kb, hkb, k₂, hk₂, rfl⟩ := mem_holesAt.1 hH'
    rcases (open Classical in Decidable.em (ka = kb)) with rfl | hab
    · have hk12 : k₁ ≠ k₂ := fun e => hne (by rw [e])
      refine outer_apart X (hcard ka hka) (hfree ka hka).2 hk₁ hk₂ hk12 ?_
      have hr := (holeRadius_facts X (hfree ka hka).1).1
      exact LinkComponentFacts.areWithin_mono (by omega) hw
    · obtain ⟨_, m₁, hl₁, ho₁, _, _⟩ := part_facts X (hcard ka hka) (hfree ka hka).2 hk₁
      obtain ⟨_, m₂, hl₂, ho₂, _, _⟩ := part_facts X (hcard kb hkb) (hfree kb hkb).2 hk₂
      have anchor (k) (hk : k ∈ D.componentsAtCore C) {l} (hl : l ∈ k) :=
        eq_linkComponent_of_mem (mem_componentsAtCore.1 hk).1 hl
      have e₁ := (anchor _ hka ((mem_componentsWithin.1 hk₁).2 m₁)).1
      have e₂ := (anchor _ hkb ((mem_componentsWithin.1 hk₂).2 m₂)).1
      refine hab (e₁.trans ((linked_of_close_boxes hl₁ hl₂ ho₁ ho₂ hw ?_).trans e₂.symm)); simp only [partHole]
      obtain ⟨ra, _, b1, _, _⟩ := holeRadius_facts X (hfree ka hka).1
      obtain ⟨_, _, b2, _, _⟩ := holeRadius_facts X (hfree kb hkb).1; omega
  · intro x hx hnear; obtain ⟨y, hy, hx2⟩ := AwayFromBadCells.mem_cutBelow.1 hx
    obtain ⟨l, hl, hx1⟩ := Finset.mem_biUnion.1 hnear
    obtain ⟨v, hv, hvx⟩ := (HoleSites.mem_thicken_iff (2 ^ 12) _ _).1 hx1
    have hcx : enclosingCell x = y := (LumpContours.mem_sitesBelow_iff X.odd_side _ _).1 hx2
    have hd : LumpContours.supDist v x ≤ 1 * F.blockSide := by
      have : 2 ^ 12 ≤ F.blockSide := by nlinarith [X.top_mul_le, le_holeScale hJ (topScaleIndex J₀ F.blockSide)]
      omega
    have hcd := cellSupDist_enclosingCell_le X.odd_side 1 _ _ hd; rw [hcx] at hcd
    obtain ⟨y', hy', hsub'⟩ := (hot_spec X.odd_side D hl).2
    rw [(LumpContours.mem_sitesBelow_iff X.odd_side _ _).1 (hsub' hv)] at hcd
    have hcore : y' ∈ D.coreCells C 3 := by
      refine (D.mem_coreCells).mpr ⟨hy', fun z hz => ?_⟩
      have a1 := ((D.mem_coreCells).mp hy).2 z hz
      have a2 := PatchLocality.cellSupDist_triangle y y' z
      rw [PatchLocality.cellSupDist_comm y y'] at a2; omega
    obtain ⟨H, hH, hlH⟩ := exists_hole_of_core X hfree hl hcore hsub'
    obtain ⟨k, hk, k', hk', rfl⟩ := mem_holesAt.1 hH
    obtain ⟨_, _, _, _, _, hb⟩ := part_facts X (hcard k hk) (hfree k hk).2 hk'
    have hdx := hb l hl x hx1 (Or.inl hlH)
    exact ⟨_, hH, (mem_innerBox _ x).2 (show LumpContours.supDist (o k') x ≤ holeRadius J₀ (idx k) by omega)⟩
end HoleDataFacts
end HoleFamilyProof
open HoleFamilyProof in
theorem holeFamilyExists : holeFamilyExistsStatement := fun J₀ hJ => by
  refine ⟨holeScale J₀ (2 * J₀) ^ 2, fun L hLo hLf => ?_⟩
  obtain ⟨t1, t2, t3⟩ := topScaleIndex_facts hJ hLf; refine ⟨t1, fun g a C s θ F D ha hFL hs => ?_⟩
  subst hFL; have hlump : ∀ l ∈ D.hotFineLumps, IsLump g l := fun l hl => (hot_spec hLo D hl).1
  have hex (k' : Finset (Finset (F.Site F.depth))) : ∃ x : F.Site F.depth,
      (∃ l ∈ k', l ∈ D.hotFineLumps) → ∃ l ∈ k', x ∈ l := by
    if h : ∃ l ∈ k', l ∈ D.hotFineLumps then ?pos else exact ⟨0, fun h' => absurd h' h⟩
    · obtain ⟨l, hl, hlh⟩ := h
      exact match isLump_spec hLo (hlump l hlh) with | ⟨⟨u, hu⟩, _, _⟩ => ⟨u, fun _ => ⟨l, hl, hu⟩⟩
  choose o ho using hex
  have X : HoleSetting D o := ⟨hJ, hLo, hs, t1, t2, t3, ho⟩
  choose! idx hidx using fun k (hk : k ∈ D.componentsAtCore C) => exists_good_index X (by linarith) hk
  exact ⟨idx, o, isHoleFamily_of X hidx⟩
end YangMills.Construction.HoleFilling
end
