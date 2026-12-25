import Solution.Polymers.Defects.TopHotPlaquettesPayProof  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.Holes  open BlockAverages LumpContours  open scoped Classical  variable {F : BlockFrame}
def holeScale (J₀ i : ℕ) : ℕ := 16 * lumpRange * (40 * J₀) ^ i
def topScaleIndex (J₀ L : ℕ) : ℕ := Nat.findGreatest (fun i => holeScale J₀ i ^ 2 ≤ L) L
def holeRadius (J₀ i : ℕ) : ℕ := 4 * J₀ * holeScale J₀ i
def LumpsLinked (r : ℕ) (h : Finset (Finset (F.Site F.depth))) (l l' : Finset (F.Site F.depth)) : Prop := l ∈ h ∧ l' ∈ h ∧ AreWithin r (lumpNeighbourhood l) (lumpNeighbourhood l')
def linkComponent (r : ℕ) (h : Finset (Finset (F.Site F.depth))) (l : Finset (F.Site F.depth)) : Finset (Finset (F.Site F.depth)) := h.filter fun l' => Relation.ReflTransGen (LumpsLinked r h) l l'
def linkComponents (r : ℕ) (h : Finset (Finset (F.Site F.depth))) : Finset (Finset (Finset (F.Site F.depth))) := h.image (linkComponent r h)
def componentsWithin (r : ℕ) (h k : Finset (Finset (F.Site F.depth))) : Finset (Finset (Finset (F.Site F.depth))) := (linkComponents r h).filter fun k' => k' ⊆ k
def IsStableIndex (J₀ : ℕ) (h k : Finset (Finset (F.Site F.depth))) (i : ℕ) : Prop := componentsWithin (holeScale J₀ i) h k = componentsWithin (holeScale J₀ (i + 1)) h k
def componentsNearCells (J₀ L : ℕ) (h : Finset (Finset (F.Site F.depth))) (Y : Finset F.Cell) : Finset (Finset (Finset (F.Site F.depth))) := (linkComponents (holeScale J₀ (topScaleIndex J₀ L)) h).filter fun k => ∃ l ∈ k, ∃ y ∈ Y, l ⊆ sitesBelow F.depth y
@[ext] structure Hole (F : BlockFrame) where
  lumps : Finset (Finset (F.Site F.depth))
  centre : F.Site F.depth
  radius : ℕ
def Hole.innerBox (H : Hole F) : Finset (F.Site F.depth) := thicken H.radius {H.centre}
def Hole.outerBox (H : Hole F) : Finset (F.Site F.depth) := thicken (2 * H.radius) {H.centre}
def Hole.annulus (H : Hole F) : Finset (F.Site F.depth) := H.outerBox \ H.innerBox
def componentHoles (J₀ : ℕ) (h k : Finset (Finset (F.Site F.depth))) (i : ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) : Finset (Hole F) := (componentsWithin (holeScale J₀ i) h k).image fun k' => ⟨k', o k', holeRadius J₀ i⟩
def allHoles (J₀ L : ℕ) (h : Finset (Finset (F.Site F.depth))) (Y : Finset F.Cell) (idx : Finset (Finset (F.Site F.depth)) → ℕ) (o : Finset (Finset (F.Site F.depth)) → F.Site F.depth) : Finset (Hole F) := (componentsNearCells J₀ L h Y).biUnion fun k => componentHoles J₀ h k (idx k) o
def holeSupport (𝓗 : Finset (Hole F)) : Finset (F.Site F.depth) := 𝓗.biUnion Hole.outerBox
namespace LinkComponentFacts  variable {h : Finset (Finset (F.Site F.depth))}
theorem areWithin_symm {j r : ℕ} {X Y : Finset (F.Site j)} (w : AreWithin r X Y) : AreWithin r Y X := by obtain ⟨x, hx, y, hy, d⟩ := w; exact ⟨y, hy, x, hx, by rwa [LumpContours.FrameDistance.supDist_comm]⟩
theorem areWithin_mono {j r r' : ℕ} {X Y : Finset (F.Site j)} (hr : r ≤ r') (w : AreWithin r X Y) : AreWithin r' X Y := by obtain ⟨x, hx, y, hy, d⟩ := w; exact ⟨x, hx, y, hy, d.trans hr⟩
theorem mem_linkComponent {r : ℕ} {l l' : Finset (F.Site F.depth)} : l' ∈ linkComponent r h l ↔ l' ∈ h ∧ Relation.ReflTransGen (LumpsLinked r h) l l' := by simp [linkComponent]
theorem self_mem_linkComponent (r : ℕ) {l : Finset (F.Site F.depth)} (hl : l ∈ h) : l ∈ linkComponent r h l := mem_linkComponent.2 ⟨hl, Relation.ReflTransGen.refl⟩
theorem linkComponent_eq_of_mem {r : ℕ} {l l' : Finset (F.Site F.depth)} (hm : l' ∈ linkComponent r h l) : linkComponent r h l' = linkComponent r h l := by obtain ⟨_, hr⟩ := mem_linkComponent.1 hm; ext x; simp only [mem_linkComponent]; constructor <;> rintro ⟨a, b⟩; · { exact ⟨a, hr.trans b⟩ }; · { exact ⟨a, (show Relation.ReflTransGen (LumpsLinked r h) l' l from Relation.ReflTransGen.mono (r := Function.swap (LumpsLinked r h)) (p := LumpsLinked r h) (fun _ _ e => ⟨e.2.1, e.1, areWithin_symm e.2.2⟩) _ _ (Relation.reflTransGen_swap.mpr hr)).trans b⟩ }
theorem linkComponent_mono {r r' : ℕ} (hr : r ≤ r') (l : Finset (F.Site F.depth)) : linkComponent r h l ⊆ linkComponent r' h l := fun {x} hx => by obtain ⟨a, b⟩ := mem_linkComponent.1 hx; exact mem_linkComponent.2 ⟨a, Relation.ReflTransGen.mono (r := LumpsLinked r h) (p := LumpsLinked r' h) (fun _ _ e => ⟨e.1, e.2.1, areWithin_mono hr e.2.2⟩) _ _ b⟩
theorem linkComponent_subset (r : ℕ) (l : Finset (F.Site F.depth)) : linkComponent r h l ⊆ h := fun _ hx => (mem_linkComponent.1 hx).1
theorem exists_eq_linkComponent_of_mem {r : ℕ} {k : Finset (Finset (F.Site F.depth))} (hk : k ∈ linkComponents r h) : ∃ l ∈ h, k = linkComponent r h l := by obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hk; exact ⟨l, hl, rfl⟩
theorem componentsWithin_eq_image {r r' : ℕ} {k : Finset (Finset (F.Site F.depth))} (hr : r ≤ r') (hk : k ∈ linkComponents r' h) : componentsWithin r h k = k.image (linkComponent r h) := by obtain ⟨l₀, hl₀, rfl⟩ := exists_eq_linkComponent_of_mem hk; ext x; simp only [componentsWithin, Finset.mem_filter, Finset.mem_image]; exact ⟨fun ⟨hx, hs⟩ => (by obtain ⟨l, hl, rfl⟩ := exists_eq_linkComponent_of_mem hx; exact ⟨l, hs (self_mem_linkComponent r hl), rfl⟩), (by rintro ⟨l, hl, rfl⟩; exact ⟨Finset.mem_image_of_mem _ (linkComponent_subset r' l₀ hl :), le_of_le_of_eq (linkComponent_mono hr l) (linkComponent_eq_of_mem hl)⟩)⟩
theorem holeScale_mono (J₀ : ℕ) (hJ : 1 ≤ J₀) {i j : ℕ} (hij : i ≤ j) : holeScale J₀ i ≤ holeScale J₀ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hij)
/-- Follow the partitions of one top-scale cluster. Each unstable step identifies two old components, so the number of components pays for all unstable steps. -/ theorem succ_le_card_stable_add_card (J₀ I : ℕ) (hJ : 1 ≤ J₀) (k : Finset (Finset (F.Site F.depth))) (hk : k ∈ linkComponents (holeScale J₀ I) h) : I + 1 ≤ ((Finset.range I).filter (IsStableIndex J₀ h k)).card + k.card := by
  let C := fun i => linkComponent (holeScale J₀ i) h; let P := fun i => k.image (C i); have parts {i} (hi : i ≤ I) : componentsWithin (holeScale J₀ i) h k = P i := componentsWithin_eq_image (holeScale_mono J₀ hJ hi) hk; obtain ⟨z, hz, hkz⟩ := exists_eq_linkComponent_of_mem hk; have sub : k ⊆ h := hkz.symm ▸ linkComponent_subset _ z; have mono {i j} (hij : i ≤ j) (x) : C i x ⊆ C j x := linkComponent_mono (holeScale_mono J₀ hJ hij) x; have step (i) (hi : i + 1 ≤ I) : (P (i + 1)).card ≤ (P i).card ∧ ((P (i + 1)).card = (P i).card → IsStableIndex J₀ h k i) := by
    let merge := fun A : Finset (Finset (F.Site F.depth)) => A.biUnion (C (i + 1)); have hm (x) (hx : x ∈ h) : merge (C i x) = C (i + 1) x := by ext y; unfold merge; rw [Finset.mem_biUnion]; refine ⟨?_, fun hy => ⟨x, self_mem_linkComponent _ hx, hy⟩⟩; rintro ⟨w, hw, hy⟩; have he : C (i + 1) w = C (i + 1) x := linkComponent_eq_of_mem (mono (Nat.le_succ i) x hw); exact he ▸ hy
    rw [(show P (i + 1) = (P i).image merge by
      rw [show (P i).image merge = _ from Finset.image_image]
      exact Finset.image_congr fun x hx => (hm x (sub hx)).symm), Finset.card_image_iff]; refine ⟨Finset.card_image_le, fun hinj => ?_⟩
    rw [IsStableIndex, parts (Nat.le_of_succ_le hi), parts hi]; refine Finset.image_congr fun x hx => Finset.Subset.antisymm (mono (Nat.le_succ i) x) fun y hy => ?_; have hyk : y ∈ k := (by rw [hkz] at hx ⊢; exact (linkComponent_eq_of_mem hx) ▸ mono hi x hy); have he : merge (C i y) = merge (C i x) := (by rw [hm y (sub hyk), hm x (sub hx)]; exact linkComponent_eq_of_mem hy); have eq := hinj (Finset.mem_image_of_mem (C i) hyk) (Finset.mem_image_of_mem (C i) hx) he; exact eq ▸ self_mem_linkComponent _ (sub hyk)
  have count (n) (hn : n ≤ I) : n + (P n).card ≤ ((Finset.range n).filter (IsStableIndex J₀ h k)).card + k.card := by
    induction n with
    | zero => simpa using (Finset.card_image_le (s := k) (f := C 0))
    | succ n ih =>
      obtain ⟨le, stable⟩ := step n hn; have prev := ih (by omega)
      rw [Finset.range_add_one, Finset.filter_insert]; split
      · { rw [Finset.card_insert_of_notMem (by simp)]; omega }; · { rename_i hnot; have := mt stable hnot; omega }
  exact (Nat.add_le_add_left (Finset.card_pos.mpr ((hkz.symm ▸ ⟨z, self_mem_linkComponent _ hz⟩ : k.Nonempty).image (C I))) I).trans (count I le_rfl)
end LinkComponentFacts  end YangMills.Construction.Holes  end  open scoped Quaternion Classical  noncomputable section  namespace YangMills.Construction  open BlockAverages LumpContours Holes  namespace HoleFilling  open HoleSavings  end HoleFilling  end YangMills.Construction  end  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.LumpContours  open BlockAverages
theorem mem_sitesBelow_iff (hL : Odd F.blockSide) (x : F.Site F.depth) (y : F.Cell) : x ∈ sitesBelow F.depth y ↔ enclosingCell x = y := GaugeFixing.mem_sitesBelow_depth hL y x
end YangMills.Construction.LumpContours  namespace YangMills.Construction.BlockSites  open BlockAverages LumpContours  end YangMills.Construction.BlockSites  namespace YangMills.Construction  open BlockAverages LumpContours Holes HoleSavings BlockSites  namespace HoleSites
theorem cellSupDist_self (y : F.Cell) : cellSupDist y y = 0 := by simp [cellSupDist]
theorem boxSites_diameter {j : ℕ} (lo hi : Fin 4 → ℤ) (hlen : ∀ i, hi i - lo i + 1 < 2 ^ 15) (u : F.Site j) (hu : u ∈ boxSites j lo hi) (v : F.Site j) (hv : v ∈ boxSites j lo hi) : supDist u v < 2 ^ 15 := by
  simp only [boxSites, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc] at hu hv; obtain ⟨z, hz, rfl⟩ := hu; obtain ⟨z', hz', rfl⟩ := hv
  suffices supDist (siteOfCoords j z : F.Site j) (siteOfCoords j z') ≤ 2 ^ 15 - 1 by omega
  rw [FrameDistance.supDist_le_iff]; intro i; simp only [siteOfCoords]; rw [← Int.cast_sub]; refine (BlockWeights.natAbs_valMinAbs_intCast_le _).trans ?_; have a := hz i; have b := hz' i; have c := hlen i; omega
theorem exists_offset_of_mem_plaquetteCorners {j : ℕ} {p : F.Site j × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2) {x : F.Site j} (hx : x ∈ plaquetteCorners p) : ∃ c : Fin 4 → ℤ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ x = p.1 + siteOfCoords j c := by obtain ⟨a, he, hb⟩ := BlockLines.corner_offset hp hx; exact ⟨a, fun i => by have := hb i; omega, he⟩
end HoleSites  namespace LumpContours
theorem cellSupDist_enclosingCell_le (hL : Odd F.blockSide) (m : ℕ) (x x' : F.Site F.depth) (hd : supDist x x' ≤ m * F.blockSide) : cellSupDist (enclosingCell x) (enclosingCell x') ≤ m := by have h := ColdStepAtMirrorFrames.blockSide_mul_cellSupDist_enclosingCell_le_pred hL x x'; change supDist x x' + _ ≥ _ at h; exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left (show F.blockSide * cellSupDist (enclosingCell x) (enclosingCell x') < F.blockSide * (m + 1) by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm F.blockSide m]; have hLp := hL.pos; omega))
theorem lumpOf_facts (hL : Odd F.blockSide) (g : LumpGrid F.blockSide) (x : F.Site F.depth) : x ∈ lumpOf g x ∧ lumpOf g x ⊆ sitesBelow F.depth (enclosingCell x) ∧ ∀ u ∈ lumpOf g x, ∀ v ∈ lumpOf g x, supDist u v < 2 ^ 15 := by
  have hLp : 0 < F.blockSide := hL.pos; have hb := fun i => (TorusLumps.offsetFromCentre_spec hLp hL (siteCoords x i)).2; have hg := fun i => g.mem_interval _ (hb i); have hside := fun i => g.interval_length _ (hb i); have hx := HoleSites.mem_lumpOf hLp hL g x; refine ⟨hx, ?_, ?_⟩
  · -- Every point of the lump has the same coarse representative.
    have hd (i : Fin 4) : ∃ a : ℤ, siteCoords x i - offsetFromCentre F.blockSide (siteCoords x i) = (F.blockSide : ℤ) * a := (TorusLumps.offsetFromCentre_spec hLp hL (siteCoords x i)).1; choose c hc using hd
    have hcell : lumpOf g x ⊆ sitesBelow F.depth (siteOfCoords F.top c : F.Cell) := fun u hu => by
      unfold lumpOf boxSites at hu; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu; simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hz; let o := fun i => z i - (F.blockSide : ℤ) * c i
      have ho : o ∈ centredCube F.blockSide := BlockLevels.mem_centredCube_iff.mpr fun i => by rw [abs_le]; unfold o; constructor <;> linarith only [hc i, (hz i).1, (hz i).2, (hg i).1, (hg i).2.2.2]
      have h := BlockLevels.siteOfCoords_mem_sitesBelow (F := F) (i := F.depth) (j := F.top) (Nat.le_succ _) le_rfl c o; simp only [GaugeFixing.top_sub_depth, pow_one] at h; simpa only [(fun i => show (F.blockSide : ℤ) * c i + o i = z i by unfold o; abel)] using h ho
    rwa [(mem_sitesBelow_iff hL _ _).mp (hcell hx)]
  · apply HoleSites.boxSites_diameter; intro i; have := (hside i).2; omega
end LumpContours  end YangMills.Construction  noncomputable section  namespace YangMills.Construction.HoleSavings  open BlockAverages LumpContours
def IsLumpCover (assign : F.Cell → Finset F.Cell) : Prop := ∀ x, x ∈ assign x ∧ ∀ v ∈ assign x, supDist x v < 2 ^ 15
theorem gridBox_isLumpCover (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) : IsLumpCover (F := F) fun x => gridBox G (siteCoords x) := fun x => by have hx : x ∈ gridBox G (siteCoords x) := (by simp only [gridBox, boxSites, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]; exact ⟨siteCoords x, fun i => ⟨(G i).left_le _, (G i).le_right _⟩, siteOfCoords_siteCoords x⟩); exact ⟨hx, HoleSites.boxSites_diameter (fun i => (G i).left (siteCoords x i)) (fun i => (G i).right (siteCoords x i)) (fun i => ((G i).interval_length _).2) x hx⟩
def blockLeftEnd (p r : ℤ) : ℤ := min (r / 16384) (p / 16384 - 1) * 16384
def blockRightEnd (p r : ℤ) : ℤ := if r / 16384 < p / 16384 - 1 then (r / 16384 + 1) * 16384 - 1 else p - 1
theorem blockEnds_bounds {p r : ℤ} (hp : 16384 ≤ p) (h0 : 0 ≤ r) (h1 : r < p) : 0 ≤ blockLeftEnd p r ∧ blockLeftEnd p r ≤ r ∧ r ≤ blockRightEnd p r ∧ blockRightEnd p r < p ∧ 16384 ≤ blockRightEnd p r - blockLeftEnd p r + 1 ∧ blockRightEnd p r - blockLeftEnd p r + 1 < 32768 := by unfold blockLeftEnd blockRightEnd; split_ifs <;> omega
theorem blockEnds_eq_of_mem {p r r' : ℤ} (h2 : blockLeftEnd p r ≤ r') (h3 : r' ≤ blockRightEnd p r) : blockLeftEnd p r' = blockLeftEnd p r ∧ blockRightEnd p r' = blockRightEnd p r := by unfold blockLeftEnd blockRightEnd at *; split_ifs at * <;> omega
def blockLineGrid (p : ℕ) (hp : 2 ^ 14 ≤ p) : PeriodicLineGrid p := by
  have hp' : (16384 : ℤ) ≤ p := (by exact_mod_cast hp); have bounds (c : ℤ) := blockEnds_bounds hp' (Int.emod_nonneg c (by omega)) (Int.emod_lt_of_pos c (by omega)); refine ⟨fun c => c - c % p + blockLeftEnd p (c % p), fun c => c - c % p + blockRightEnd p (c % p), by intro c; linarith [(bounds c).2.1], ?_, ?_, ?_, ?_⟩
  · intro c; linarith [(bounds c).2.2.1]
  · intro c c' h1 h2; obtain ⟨f1, _, _, f4, _, _⟩ := bounds c; set b := c - c % p; have rem : c' % p = c' - b := by
      exact (congrArg (· % (p : ℤ)) (show c' = c' - b + (p : ℤ) * (c / p) by unfold b; linarith only [Int.emod_add_mul_ediv c (p : ℤ)])).trans (by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)])
    have hs := blockEnds_eq_of_mem (p := p) (r := c % p) (r' := c' - b) (by omega) (by omega); rw [rem, sub_sub_cancel, hs.1, hs.2]; exact ⟨rfl, rfl⟩
  · intro c; obtain ⟨_, _, _, _, h5, h6⟩ := bounds c
    constructor <;> norm_num <;> omega
  · intro c; rw [Int.add_emod_right]
    constructor <;> ring
variable {L : ℕ} {g : LumpGrid L} {a s : ℝ} {J₀ : ℕ} (C : ℝ)
theorem isOrthantRegular_mono {S : Finset F.Cell} {m m' : ℕ} (h : m' ≤ m) (hr : IsOrthantRegular S m) : IsOrthantRegular S m' := fun z => by obtain ⟨e, he, hk⟩ := hr z; exact ⟨e, he, fun q hq hd k hs hb => hk q hq (hd.trans h) k hs fun i => (hb i).trans (by exact_mod_cast h)⟩
end YangMills.Construction.HoleSavings  namespace YangMills.Construction.CoreBondMeans  open BlockAverages LumpContours HoleSavings
def excludedBoxSide (J₀ : ℕ) : ℕ := 32770 * J₀
def excludedWidth (J₀ L : ℕ) : ℕ := excludedBoxSide J₀ * Nat.sqrt L
def coreCurvatureBound (C C₀ s : ℝ) : ℝ := Real.sqrt (C₀ * C) * s
