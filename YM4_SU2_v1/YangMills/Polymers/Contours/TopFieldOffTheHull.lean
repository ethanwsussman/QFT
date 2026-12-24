import YangMills.Polymers.Contours.MirrorOfABox
import YangMills.Polymers.Contours.SitesOfTheTopOfAStep
import YangMills.Polymers.Defects.TopHotPlaquettesPayProof
open scoped Classical
namespace YangMills.Construction.TopLevelSites
open BlockAverages LumpContours HoleBounds TorusFields TorusLumps TorusMirror StepMarks StepCosts
open ColdStepAtMirrorFrames hiding StepParameters
section Torus
variable {F : BlockFrame} {n : ℕ} [NeZero n]
theorem cellsOfSites_univ (hn : ∀ i, F.extent i = n) :
    cellsOfSites F (Finset.univ : Finset (TorusSite n)) = finiteCells F := by
  ext c; rw [mem_cellsOfSites_iff hn]
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  simp [mem_finiteCells hs c]
theorem isOrthantRegular_finiteCells (hs : ∀ i, 0 < F.extent i) (m : ℕ) : IsOrthantRegular (finiteCells F) m :=
  fun _ => ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ _ _ _ _ _ => mem_finiteCells hs _⟩
theorem isCold_readAtLevel {S : Finset F.Cell} {s : ℝ} {W : TorusField n} (hn : ∀ i, F.extent i = n)
    (h : TorusFields.IsCold s W) : BlockAverages.IsCold S F.top s (readAtLevel F F.top W) := by
  rintro ⟨c, μ, ν⟩ hp; have hlt : μ < ν := (Finset.mem_filter.mp hp).2.1
  exact lt_of_eq_of_lt (plaquetteDefect_readAtLevel_eq (period_top_of_extent hn) _ _ _ _) (h _ _ _ hlt)
theorem valMinAbs_intCast_cast {p N : ℕ} (hp : p = N) (a : ZMod p) :
    ((((ZMod.cast a : ℤ)) : ZMod N)).valMinAbs = a.valMinAbs := by subst hp; rw [ZMod.intCast_zmod_cast]
theorem readAtLevel_torusSiteInFrame_add (hn : ∀ i, F.extent i = n) (V : TorusField n) (y : TorusSite n)
    (e : Fin 4 → ℤ) (i : Fin 4) :
    readAtLevel F F.top V (torusSiteInFrame F F.top y + siteOfCoords F.top e) i = V (y + siteOfInt e) i := by
  have hp := period_top_of_extent hn
  rw [← torusSiteInFrame_siteOfInt hp, ← torusSiteInFrame_add hp, readAtLevel_torusSiteInFrame hp]
theorem reflectedField_readAtLevel (hn : ∀ i, F.extent i = n) {m : ℕ} (hm : 0 < m) (y : TorusSite n)
    (V : TorusField n) : reflectedField m (torusSiteInFrame F F.top y) (readAtLevel F F.top V) =
      readAtLevel (reflectedFrame F m) (reflectedFrame F m).top (TorusMirror.mirrorField m y V) := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hp' (i) : (reflectedFrame F m).period (reflectedFrame F m).top i = 4 * m := period_top _
  funext z i; set z' : TorusSite (4 * m) := toTorusSite (4 * m) z with hz'
  have hc (l) : (z l).valMinAbs = (z' l).valMinAbs := (valMinAbs_intCast_cast (hp' l) (z l)).symm
  have e1 : (fun l => reflectCoord m ((z l).valMinAbs)) = foldSite m z' := funext fun l => by rw [hc]; rfl
  have e2 : (fun l => reflectCoord m
      ((z l).valMinAbs + (Pi.single i 1 : Fin 4 → ℤ) l)) = foldSite m (z' + TorusFields.unitStep (4 * m) i) := by
    funext l; rcases (open Classical in Decidable.em (l = i)) with rfl | hl
    · rw [foldSite_add_unitStep_self hm, hc]; simp only [Pi.single_eq_same]; rfl
    · rw [foldSite_add_unitStep_of_ne z' i l hl, hc]
      simp only [Pi.single_eq_of_ne hl, add_zero]; rfl
  suffices key : ∀ (e e' : Fin 4 → ℤ), e = foldSite m z' → e' = foldSite m (z' + TorusFields.unitStep (4 * m) i) →
      (if e' i = e i + 1 then readAtLevel F F.top V (torusSiteInFrame F F.top y + siteOfCoords F.top e) i
        else (readAtLevel F F.top V (torusSiteInFrame F F.top y + siteOfCoords F.top e') i)⁻¹) =
        TorusMirror.mirrorField m y V z' i from key _ _ e1 e2
  · rintro _ _ rfl rfl; unfold TorusMirror.mirrorField
    rw [readAtLevel_torusSiteInFrame_add hn, readAtLevel_torusSiteInFrame_add hn]
theorem agreeOnBall_reflectedField (hn : ∀ i, F.extent i = n) {m : ℕ} (hm : 2 ≤ m) (hbig : 2 * m + 2 < n)
    {S : Finset (TorusSite n)} (V : TorusField n) (y : TorusSite n) (hbox : ∀ h, WithinRadius m h → y +
    siteOfInt h ∈ S) : AgreeOnBall (cellsOfSites F S) (readAtLevel F F.top V) (finiteCells (reflectedFrame F m))
    (reflectedField m (torusSiteInFrame F F.top y) (readAtLevel F F.top V)) (torusSiteInFrame F F.top y) 0 m := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hs' (i) : 0 < (reflectedFrame F m).extent i := show 0 < 4 * m by
    omega
  have hp' (i) : (reflectedFrame F m).period (reflectedFrame F m).top i = 4 * m := period_top _
  refine ⟨fun i => Or.inr (by rw [hn]; exact hbig), fun i => Or.inr ?_, ?_, ?_⟩
  · change 2 * m + 2 < 4 * m; omega
  · intro h hh
    constructor <;> intro _
    · exact mem_finiteCells hs' _
    · rw [← torusSiteInFrame_siteOfInt (period_top_of_extent hn), ← torusSiteInFrame_add (period_top_of_extent hn),
        torusSiteInFrame_mem_cellsOfSites_iff hn]
      exact hbox h hh
  · intro b hb
    rw [reflectedField_readAtLevel hn (by omega), _root_.YangMills.Construction.TopLevelSites.readAtLevel_torusSiteInFrame_add hn]
    rw [zero_add, ← torusSiteInFrame_siteOfInt hp', readAtLevel_torusSiteInFrame hp']
    exact (mirrorField_siteOfInt hm y V b hb).symm
end Torus
section Situations
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem isLump_image_torusLumpOf {F : BlockFrame} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hn : ∀ i, F.extent i = n)
    (z : TorusSite n) : open Classical in IsLump ℓ.grid ((torusLumpOf ℓ z).image (torusSiteInFrame F F.top)) := by
  refine ⟨torusSiteInFrame F F.top z, ?_⟩
  have e := TorusLumps.image_lumpOf_of_siteOfCoords hfit hLn
    (toTorusSite_siteOfCoords (period_top_of_extent hn)) (torusSiteInFrame F F.top z)
  rw [toTorusSite_torusSiteInFrame (period_top_of_extent hn)] at e; rw [← e, Finset.image_image]
  suffices hid : (torusSiteInFrame F F.top ∘ toTorusSite n : F.Cell → F.Cell) = id by rw [hid, Finset.image_id]
  · exact funext fun c => torusSiteInFrame_toTorusSite (period_top_of_extent hn) c
theorem mem_centredCube_iff_offset {m : ℕ} {h : Fin 4 → ℤ} : h ∈ centredCube (2 * m + 1) ↔ OffsetInBox m h := by
  simp only [PotentialMeans.mem_centredCube_odd_iff, OffsetInBox, abs_le]
section ParentBlocks
variable {F : BlockFrame} [NeZero (n * F.blockSide)]
theorem parentBlock_at_fineSite (hn : ∀ i, F.extent i = n) (x : F.Site F.depth) :
    parentBlock F.blockSide (toTorusSite (n * F.blockSide) x) = toTorusSite n (enclosingCell x) := by
  have h := enclosingCell_torusSiteInFrame hn (toTorusSite (n * F.blockSide) x)
  rw [torusSiteInFrame_toTorusSite (period_depth_of_extent hn)] at h
  rw [h, toTorusSite_torusSiteInFrame (period_top_of_extent hn)]
theorem supDist_parentBlock_of_mem_cutBelow (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide)
    {y : F.Cell} {z : F.Site F.depth} {r : ℕ} (hz : z ∈ cutBelow F.depth (cellBall y r)) :
    _root_.YangMills.Construction.TorusFields.supDist (parentBlock F.blockSide (toTorusSite (n * F.blockSide) z)) (toTorusSite n y) ≤ r := by
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨e, he, hcell⟩ := Finset.mem_image.mp ((GaugeFixing.mem_cutBelow_depth hs hL (cellBall y r) z).mp hz)
  rw [parentBlock_at_fineSite hn, ← hcell, toTorusSite_add (period_top_of_extent hn),
    toTorusSite_siteOfCoords (period_top_of_extent hn), _root_.YangMills.Construction.TorusFields.supDist_comm]
  exact TorusFields.supDist_add_le_of_offsetInBox _ (mem_centredCube_iff_offset.mp he)
end ParentBlocks
theorem mem_biUnion_thicken_iff {F : BlockFrame} (hn : ∀ i, F.extent i = n) (R : ℕ)
    (X : Finset (Finset (TorusSite n))) (c : F.Cell) : open Classical in c ∈ (X.image fun l =>
    l.image (torusSiteInFrame F F.top)).biUnion (thicken R) ↔ toTorusSite n c ∈ thickening R (X.biUnion id) := by
  have hp := period_top_of_extent hn
  rw [Finset.mem_biUnion, Finset.exists_mem_image, mem_thickening]
  simp only [HoleSites.mem_thicken_iff, Finset.exists_mem_image,
    ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist hp, toTorusSite_torusSiteInFrame hp]
  refine ⟨fun ⟨l, hl, x, hx, hd⟩ => ?_, fun ⟨x, hx, hd⟩ => ?_⟩
  · exact ⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩, by rwa [supDist_comm]⟩
  · obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.mp hx; exact ⟨l, hl, x, hx, by rwa [supDist_comm]⟩
theorem isOrthantRegular_cellsOfSites_compl_lumps {F : BlockFrame} (hc : ComplementOfThickenedLumpsRegular)
    (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hn : ∀ i, F.extent i = n)
    (𝓗 : Finset (Finset (TorusSite n))) (hlumps : ∀ l ∈ 𝓗, ∃ z, l = torusLumpOf ℓ z) :
    IsOrthantRegular (cellsOfSites F (Finset.univ \ thickening lumpRange (𝓗.biUnion id))) 2047 := by
  set H : Finset (Finset F.Cell) := 𝓗.image fun l => l.image (torusSiteInFrame F F.top) with hH
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hlump (l) (hl : l ∈ H) : IsLump ℓ.grid l := by
    obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl; obtain ⟨z, rfl⟩ := hlumps l₀ hl₀
    convert isLump_image_torusLumpOf hfit hLn hn z
  have hreg := hc.2 ℓ.side ℓ.grid F H hfit.L_odd hs (fun i => by rw [hn]; exact hLn) hlump
  have hnear (c : F.Cell) : c ∈ lumpsNeighbourhood H ↔ toTorusSite n c ∈ thickening lumpRange (𝓗.biUnion id) :=
    mem_biUnion_thicken_iff hn lumpRange 𝓗 c
  have e : cellsOffLumps F H = cellsOfSites F (Finset.univ \ thickening lumpRange (𝓗.biUnion id)) := by
    ext c; rw [mem_cellsOfSites_iff hn]; unfold cellsOffLumps
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, HoleSavings.TopHotPlaquetteCost.mem_torusCells hs c, hnear]
  rwa [← e]
theorem isOrthantRegular_cellsOfSites_compl_thickening {F : BlockFrame} (hc : ComplementOfThickenedLumpsRegular)
    (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hn : ∀ i, F.extent i = n) (V : TorusField n) :
    IsOrthantRegular (cellsOfSites F (Finset.univ \ thickening lumpRange (torusHotSites ℓ V))) 2047 := by
  apply isOrthantRegular_cellsOfSites_compl_lumps hc hfit hLn hn (torusHotLumps ℓ V)
  intro l hl; obtain ⟨x, μ, ν, _, _, z, _, rfl⟩ := (mem_torusHotLumps_iff ℓ hfit hLn V l).mp hl
  exact ⟨z, rfl⟩
theorem cold_off_hotSites (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {V : TorusField n} {x : TorusSite n}
    (hx : x ∈ Finset.univ \ thickening lumpRange (torusHotSites ℓ V)) {μ ν : Fin 4} (hlt : μ < ν) :
    curvature V x μ ν < ℓ.threshold := by
  refine lt_of_not_ge fun hs => (Finset.mem_sdiff.mp hx).2 (subset_thickening_self _ _ ?_)
  exact mem_torusHotSites_of_mem_plaquetteVertices hfit hLn hlt hs (base_mem_plaquetteVertices x μ ν)
theorem stepSituation_cold_at (hfit : ℓ.Admissible) {r' : ℕ} {V : TorusField n} {S C : Finset (TorusSite n)} {s : ℝ}
    (hsit : IsStepSituation ℓ r' V S C s) {x} (hx : x ∈ S) {μ ν : Fin 4} (hlt : μ < ν) : curvature V x μ ν < s := by
  rcases hsit with ⟨hb, rfl, -, rfl⟩ | ⟨-, hcold, -, -, rfl⟩
  · exact cold_off_hotSites hfit hb.1 hx hlt
  · exact hcold x μ ν hlt
theorem isCold_cellsOfSites_compl_thickening {F : BlockFrame} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n)
    (hn : ∀ i, F.extent i = n) (V : TorusField n) : BlockAverages.IsCold (cellsOfSites F
    (Finset.univ \ thickening lumpRange (torusHotSites ℓ V))) F.top ℓ.threshold (readAtLevel F F.top V) := by
  rintro ⟨c, μ, ν⟩ hp; have hlt : μ < ν := (Finset.mem_filter.mp hp).2.1
  have hc := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [BlockAverages.mem_sitesOfCells_top, mem_cellsOfSites_iff hn] at hc
  rw [plaquetteDefect_readAtLevel_eq (period_top_of_extent hn)]; exact cold_off_hotSites hfit hLn hc hlt
theorem stepSituation_regular_and_cold (hc : ComplementOfThickenedLumpsRegular) (hfit : ℓ.Admissible)
    {r' : ℕ} {V : TorusField n} {S C : Finset (TorusSite n)} {s : ℝ} (hsit : IsStepSituation ℓ r' V S C s) :
    0 < s ∧ s ≤ 2 * ℓ.threshold ∧ 4096 ≤ n ∧ ∀ F : BlockFrame, (∀ i, F.extent i = n) → IsOrthantRegular
    (cellsOfSites F S) 2047 ∧ BlockAverages.IsCold (cellsOfSites F S) F.top s (readAtLevel F F.top V) := by
  have hσ := hfit.σ_pos; have hn₀ := hfit.n₀_ge
  have hLge := hfit.L_ge
  rcases hsit with ⟨hb, rfl, rfl, rfl⟩ | ⟨hb, hcold, rfl, rfl, rfl⟩
  · refine ⟨hσ, by linarith, ?_, fun F hn =>
      ⟨isOrthantRegular_cellsOfSites_compl_thickening hc hfit hb.1 hn V,
        isCold_cellsOfSites_compl_thickening hfit hb.1 hn V⟩⟩
    nlinarith [hb.2]
  · refine ⟨by linarith, by linarith, by omega, fun F hn => ?_⟩; rw [cellsOfSites_univ hn]
    exact ⟨isOrthantRegular_finiteCells (fun i => by rw [hn]; omega) _, isCold_readAtLevel hn hcold⟩
theorem stepSituation_box_of_not_mem (hfit : ℓ.Admissible) {r r' : ℕ} (hr : RangesAdmissible r r')
    {V : TorusField n} {S C : Finset (TorusSite n)} {s : ℝ} (hsit : IsStepSituation ℓ r' V S C s)
    {y : TorusSite n} (hy : y ∉ C) : (∀ z, supDist y z ≤ r' → z ∈ S) ∧ ∀ (a : Fin 4 → ℤ) (μ ν : Fin 4), μ < ν →
      (∀ d ∈ plaquetteOffsets μ ν, OffsetInBox (r / 2 ^ 11) (a + d)) → curvature V (y + siteOfInt a) μ ν < s := by
  have hnear := hr.le_succ; have hlarge := hr.large
  have hbox (z) (hz : supDist y z ≤ r') : z ∈ S := by
    rcases hsit with ⟨_, rfl, rfl, _⟩ | ⟨_, _, rfl, _⟩
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hin => ?_⟩
      obtain ⟨x, hx, hd⟩ := (mem_thickening _ _ _).mp hin
      refine hy ((mem_thickening _ _ _).mpr ⟨x, hx, (supDist_triangle y z x).trans ?_⟩)
      unfold lumpRange at hd; omega
    · exact Finset.mem_univ _
  refine ⟨hbox, fun a μ ν hlt ha => stepSituation_cold_at hfit hsit (hbox (y + siteOfInt a) ?_) hlt⟩
  have hbx : OffsetInBox (r / 2 ^ 11) a := by simpa using ha 0 (by simp [plaquetteOffsets])
  exact (supDist_add_le_of_offsetInBox y hbx).trans (by omega)
theorem stepSituation_eq_univ_of_small (hfit : ℓ.Admissible) {r r' : ℕ} (hr : RangesAdmissible r r')
    {V : TorusField n} {S C : Finset (TorusSite n)} {s : ℝ} (hsit : IsStepSituation ℓ r' V S C s)
    {y : TorusSite n} (hy : y ∉ C) (hsmall : ¬ 4 * (r / 2 ^ 11) + 5 < n) : S = Finset.univ := by
  have hnear := hr.le_succ; have hlarge := hr.large
  refine Finset.eq_univ_of_forall fun z => (stepSituation_box_of_not_mem hfit hr hsit hy).1 z ?_
  exact (ClusterExpansionOfAStep.supDist_le_half_card y z).trans (by omega)
theorem isCold_reflectedField {F : BlockFrame} (hn : ∀ i, F.extent i = n) {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : 0 < s) (V : TorusField n) (y : TorusSite n) (hcold : ∀ (a : Fin 4 → ℤ) (μ ν : Fin 4),
    μ < ν → (∀ d ∈ plaquetteOffsets μ ν, OffsetInBox m (a + d)) → curvature V (y + siteOfInt a) μ ν < s) :
    BlockAverages.IsCold (finiteCells (reflectedFrame F m)) (reflectedFrame F m).top s
    (reflectedField m (torusSiteInFrame F F.top y) (readAtLevel F F.top V)) := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  rw [reflectedField_readAtLevel hn hm]
  exact isCold_readAtLevel (n := 4 * m) (fun _ => rfl) (isCold_mirrorField hm y V hs hcold)
end Situations
-- Bonds
variable {F : BlockFrame} {n : ℕ} [NeZero n]
instance (L t : ℕ) [NeZero L] : NeZero (n * (torusFrame L t n).blockSide) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne L)⟩
instance (L : ℕ) [NeZero L] : NeZero (n * (stepBlockFrame L n).blockSide) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne L)⟩
theorem fineBondAt_enclosingCell_cellOffset (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (x : F.Site F.depth) (i : Fin 4) : fineBondAt (enclosingCell x) 0 (cellOffset x) i = (x, i) := by
  simp only [fineBondAt, siteOfCoords_zero, add_zero, (centre_cellOffset hL hs x).2]
theorem cellCentre_zero (hne : ∀ i, NeZero (F.period F.top i)) :
    (cellCentre F.depth (0 : F.Cell) : F.Site F.depth) = 0 := funext fun l => by
  have := hne l; simp [cellCentre, siteOfCoords, siteCoords]
theorem cellOffset_torusSiteInFrame (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n)
    [NeZero (n * F.blockSide)] (x : TorusSite (n * F.blockSide)) (l : Fin 4) :
    cellOffset (torusSiteInFrame F F.depth x) l = offsetFromCentre F.blockSide ((x l).cast : ℤ) := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; exact h2
  obtain ⟨hc, he⟩ := centre_cellOffset hL hs (torusSiteInFrame F F.depth x)
  obtain ⟨e, hcoord⟩ := BlockOffsets.siteCoords_offset hL hs (enclosingCell (torusSiteInFrame F F.depth x)) _ hc l
  rw [he, siteCoords_torusSiteInFrame (period_depth_of_extent hn)] at hcoord
  have hLpos : 0 < F.blockSide := hL.pos; have hb := (mem_centredCube_iff _).mp hc l
  rw [hcoord]
  have e3 : (F.blockSide : ℤ) * siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l +
      cellOffset (torusSiteInFrame F F.depth x) l + (F.extent l : ℤ) * F.blockSide * e =
      ((F.blockSide : ℤ) * siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l +
        (F.extent l : ℤ) * F.blockSide * e) + cellOffset (torusSiteInFrame F F.depth x) l := by ring
  rw [e3, offsetFromCentre_add_of_dvd hLpos hL _ _
    ⟨siteCoords (enclosingCell (torusSiteInFrame F F.depth x)) l + (F.extent l : ℤ) * e, by ring⟩
    (abs_le.mpr hb)]
theorem isAxialTreeBond_torusSiteInFrame_iff (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n) [NeZero
    (n * F.blockSide)] (x : TorusSite (n * F.blockSide)) (i : Fin 4) : IsAxialTreeBond (torusSiteInFrame F F.depth x,
    i) ↔ IsTreeOffset F.blockSide ((fun l => offsetFromCentre F.blockSide ((x l).cast : ℤ)), i) := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; exact h2
  obtain ⟨hc, he⟩ := centre_cellOffset hL hs (torusSiteInFrame F F.depth x)
  have e : cellOffset (torusSiteInFrame F F.depth x) = fun l => offsetFromCentre F.blockSide ((x l).cast : ℤ) :=
    funext (cellOffset_torusSiteInFrame hn hL h2 x)
  rw [← e]
  conv_lhs => rw [← he]
  exact isAxialTreeBond_iff hL hs _ _ hc i
theorem isCrossingBond_torusSiteInFrame_iff (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n)
    [NeZero (n * F.blockSide)] (x : TorusSite (n * F.blockSide)) (i : Fin 4) : IsCrossingBond
    (torusSiteInFrame F F.depth x, i) ↔ offsetFromCentre F.blockSide ((x i).cast : ℤ) = halfWidth F.blockSide := by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hn]; exact h2
  obtain ⟨hc, he⟩ := centre_cellOffset hL hs (torusSiteInFrame F F.depth x)
  rw [← cellOffset_torusSiteInFrame hn hL h2 x i]
  conv_lhs => rw [← he]
  exact BlockOffsets.isCrossingBond_iff hL hs _ _ hc i
theorem torusSiteInFrame_mem_sitesOfCells (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n)
    [NeZero (n * F.blockSide)] {S : Finset (TorusSite n)} (u : TorusSite (n * F.blockSide))
    (hu : parentBlock F.blockSide u ∈ S) : torusSiteInFrame F F.depth u ∈ sitesOfCells (cellsOfSites F S) F.depth := by
  rwa [LumpContours.BlockLevels.mem_sitesOfCells_iff (Nat.le_succ _) hL,
    enclosingCell_torusSiteInFrame hn, torusSiteInFrame_mem_cellsOfSites_iff hn]
theorem mem_chordBonds_of_parentBlock (hn : ∀ i, F.extent i = n) (hL : Odd F.blockSide) (h2 : 2 ≤ n)
    [NeZero (n * F.blockSide)] {S : Finset (TorusSite n)} (x : TorusSite (n * F.blockSide)) (i : Fin 4)
    (hnt : ¬ IsAxialTreeBond (torusSiteInFrame F F.depth x, i)) (h1 : parentBlock F.blockSide x ∈ S)
    (h3 : parentBlock F.blockSide (x + TorusFields.unitStep (n * F.blockSide) i) ∈ S) :
    (torusSiteInFrame F F.depth x, i) ∈ chordBonds (cellsOfSites F S) := by
  have hsite := torusSiteInFrame_mem_sitesOfCells hn hL h2 (S := S)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsite x h1, Finset.mem_univ _⟩, ?_⟩, hnt⟩
  exact (torusSiteInFrame_step (period_depth_of_extent hn) x i) ▸ hsite _ h3
theorem not_tree_of_chartBond {L : ℕ} [NeZero L] (t : ℕ) (hL : Odd L) (h2 : 2 ≤ n)
    {b : TorusBond (n * L)} (hb : b ∈ chartBonds L n) : ¬ IsAxialTreeBond (F := torusFrame L t n)
    (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).depth b.1, b.2) := by
  intro ht
  have e := (isAxialTreeBond_torusSiteInFrame_iff (F := torusFrame L t n) (fun _ => rfl) hL h2 b.1 b.2).mp ht
  exact (Finset.mem_filter.mp hb).2
    ((isAxialTreeBond_torusSiteInFrame_iff (F := stepBlockFrame L n) (fun _ => rfl) hL h2 b.1 b.2).mpr e)
theorem frameCoord_of_small {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {ρA : ℝ} {t m : ℕ} (V : TorusField n)
    (b : TorusBond (n * ℓ.side)) (hbig : ¬ 4 * m + 5 < n) :
    frameCoord ℓ ρA t m V b = minimizingBondCoordinate ℓ.coupling ρA (finiteCells (torusFrame ℓ.side t n))
      (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1, b.2)
      (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V) := by
  unfold frameCoord bondFrameCoord; rw [if_neg (fun h => hbig (h 0))]
theorem frameCoord_on_reflected_box (ℓ : TorusLumps.StepParameters) (ρA : ℝ) (t : ℕ) {m : ℕ}
    (hbig : 4 * m + 5 < n) (V : TorusField n) (b : TorusBond (n * ℓ.side)) :
    frameCoord ℓ ρA t m V b = minimizingBondCoordinate ℓ.coupling ρA
        (finiteCells (reflectedFrame (torusFrame ℓ.side t n) m))
        (reflectedBond (F := torusFrame ℓ.side t n) m
          (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth b.1, b.2))
        (reflectedField m
          (torusSiteInFrame (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top (parentBlock ℓ.side b.1))
          (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)) := by
  have hsides : ∀ i, 4 * m + 5 < (torusFrame ℓ.side t n).extent i := fun _ => hbig
  unfold frameCoord bondFrameCoord; rw [if_pos hsides]; unfold reflectedBondCoord
  simp only
  erw [enclosingCell_torusSiteInFrame (F := torusFrame ℓ.side t n) (n := n) (fun _ => rfl) b.1]; rfl
theorem chord_in_full_frame (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (b : F.Site F.depth × Fin 4) (hb : ¬ IsAxialTreeBond b) : b ∈ chordBonds (finiteCells F) :=
  (blocksCoverLowerLevel.mem_chordBonds_iff hL (fun i => by have := hs i; omega) b).mpr hb
theorem isAxialTreeBond_reflected_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) {m : ℕ} (hm : 2 ≤ 4 * m)
    (x : F.Site F.depth) (i : Fin 4) : IsAxialTreeBond (reflectedBond m (x, i)) ↔ IsAxialTreeBond (x, i) := by
  let M := reflectedFrame F m
  have hLM : Odd M.blockSide := hL
  have hsM : ∀ k, 2 ≤ M.extent k := fun _ => hm
  obtain ⟨ho, he⟩ := centre_cellOffset hL hs x
  have hbase := isAxialTreeBond_iff hL hs (enclosingCell x) _ ho i
  have href := isAxialTreeBond_iff hLM hsM 0 _ (ho : cellOffset x ∈ centredCube M.blockSide) i
  have e0 := cellCentre_zero (F := M) fun i => ⟨by rw [period_top]; have := hsM i; omega⟩
  rw [he] at hbase; rw [e0, zero_add] at href; exact href.trans hbase.symm
end YangMills.Construction.TopLevelSites
namespace YangMills.Construction.FrameLocality
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps TorusMirror StepCosts
theorem mirrorField_eq_of_fieldsAgreeNear {n n' r : ℕ} (hr : 0 < r) (U : TorusField n) (U' : TorusField n')
    (x : TorusSite n) (x' : TorusSite n') (hagree : FieldsAgreeNear U U' x x' r) :
    mirrorField r x U = mirrorField r x' U' := by
  haveI : NeZero (4 * r) := ⟨by omega⟩
  funext z i; have hinBox := foldSite_inBox hr
  have hstep : foldSite r (z + TorusFields.unitStep (4 * r) i) i = foldSite r z i + 1 ∨
      foldSite r (z + TorusFields.unitStep (4 * r) i) i = foldSite r z i - 1 := by
    rw [foldSite_add_unitStep_self hr]; exact triangleFold_add_one r _
  unfold mirrorField
  by_cases hup : foldSite r (z + TorusFields.unitStep (4 * r) i) i = foldSite r z i + 1
  · rw [if_pos hup, if_pos hup]
    have hbond : TorusFields.BondOffsetInBox r (foldSite r z, i) := ⟨hinBox z, by
      simp only; rw [← foldSite_of_up hup]
      exact hinBox _⟩
    exact hagree _ hbond
  · rw [if_neg hup, if_neg hup]
    have hbond : TorusFields.BondOffsetInBox r (foldSite r (z + TorusFields.unitStep (4 * r) i), i) := ⟨hinBox _, by
      simp only; rw [← foldSite_of_down (hstep.resolve_left hup)]
      exact hinBox z⟩
    exact congrArg (·⁻¹) (hagree _ hbond)
theorem frameCoordLocal_of_odd : FrameCoordLocalFor (fun p => Odd p.side) := by
  intro p ρ d r n n' _ _ U U' b b' _ hr hlarge hlarge' hdir hoff hagree
  have hext : ∀ i, (torusFrame p.side d n).extent i = n := fun _ => rfl
  have hext' : ∀ i, (torusFrame p.side d n').extent i = n' := fun _ => rfl
  rw [frameCoord_on_reflected_box p ρ d hlarge, frameCoord_on_reflected_box p ρ d hlarge',
    reflectedField_readAtLevel hext hr, reflectedField_readAtLevel hext' hr,
    mirrorField_eq_of_fieldsAgreeNear hr U U' _ _ hagree]
  unfold ColdStepAtMirrorFrames.reflectedBond
  simp only
  rw [hoff, hdir]; rfl
theorem frameCoordLocal_holds : FrameCoordLocal :=
  fun p ρ d r n n' _ _ U U' b b' hfit => frameCoordLocal_of_odd p ρ d r n n' U U' b b' hfit.L_odd
end YangMills.Construction.FrameLocality
namespace YangMills.Construction.ClusterExpansionOfAStep.CoarseFactors
open BlockAverages StepCosts TorusFields TorusLumps
variable {n : ℕ} [NeZero n]
theorem image_toTorusSite_injective (ℓ : StepParameters) :
    Function.Injective (fun l : Finset ((stepBlockFrame ℓ.side n).Site 0) =>
      l.image (toTorusSite (n * ℓ.side))) :=
  Finset.image_injective fun _ _ h => TopLevelSites.toTorusSite_injective (N := n * ℓ.side)
    (F := stepBlockFrame ℓ.side n) (j := 0) (fun i => by simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]) h
omit [NeZero n] in
theorem image_stepHotLumps (ℓ : StepParameters) (W : TorusField (n * ℓ.side)) :
    (stepHotLumps ℓ W).image (fun l => l.image (toTorusSite (n * ℓ.side))) = torusHotLumps ℓ W := by
  have hq : n * ℓ.side / ℓ.side = n := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (NeZero.ne ℓ.side))
  unfold torusHotLumps stepHotLumps; generalize n * ℓ.side / ℓ.side = k at hq ⊢
  subst hq; rfl
open Classical
theorem mem_stepHotLumps_iff (ℓ : StepParameters) (W : TorusField (n * ℓ.side))
    (l : Finset ((stepBlockFrame ℓ.side n).Site 0)) :
    l ∈ stepHotLumps ℓ W ↔ l.image (toTorusSite (n * ℓ.side)) ∈ torusHotLumps ℓ W := by
  rw [← image_stepHotLumps]; exact (image_toTorusSite_injective ℓ).mem_finset_image.symm
theorem stepHotLumps_congr (ℓ : StepParameters) {W W' : TorusField (n * ℓ.side)}
    (h : torusHotLumps ℓ W = torusHotLumps ℓ W') : stepHotLumps ℓ W = stepHotLumps ℓ W' := by
  apply Finset.image_injective (image_toTorusSite_injective ℓ); rw [image_stepHotLumps, image_stepHotLumps, h]
end YangMills.Construction.ClusterExpansionOfAStep.CoarseFactors
namespace YangMills.Construction.InBoxTransfer
open TorusFields
section
open BlockAverages StepCosts TorusLumps LumpContours
variable {n : ℕ} [NeZero n] {ℓ : StepParameters}
private theorem image_imp_of_subset {A B : Type} [DecidableEq B] {f : A → B} {s t : Finset A} {w : B}
    (P : B → Prop) (hs : s ⊆ t) (hw : w ∈ s.image f) (hp : ∀ x ∈ t, P (f x)) : P w := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw; exact hp x (hs hx)
theorem exists_corner_of_hotLump_below (hfit : ℓ.Admissible)
    {W : TorusField (n * ℓ.side)} {y : (stepBlockFrame ℓ.side n).Cell}
    {l : Finset ((stepBlockFrame ℓ.side n).Site (stepBlockFrame ℓ.side n).depth)}
    (hl : l.image (toTorusSite (n * ℓ.side)) ∈ torusHotLumps ℓ W)
    (hsub : l ⊆ cutBelow (stepBlockFrame ℓ.side n).depth (cellBall y 2)) :
    ∃ z ∈ l.image (toTorusSite (n * ℓ.side)), TorusFields.supDist (parentBlock ℓ.side z) (toTorusSite n y) ≤ 2 ∧
        ∃ p μ ν, μ < ν ∧ ℓ.threshold ≤ curvature W p μ ν ∧ z ∈ plaquetteVertices p μ ν ∧
          l.image (toTorusSite (n * ℓ.side)) = torusLumpOf ℓ z := by
  obtain ⟨p, μ, ν, hμ, hhot, z, hz₀, he⟩ := (mem_torusHotLumps_iff ℓ hfit (Dvd.intro_left n rfl) W _).mp hl
  have hz : z ∈ l.image (toTorusSite (n * ℓ.side)) := he.symm ▸ mem_torusLumpOf_self z
  refine ⟨z, hz, ?_, p, μ, ν, hμ, hhot, hz₀, he⟩
  exact image_imp_of_subset (fun w => TorusFields.supDist (parentBlock ℓ.side w) (toTorusSite n y) ≤ 2) hsub hz
    (fun x => TopLevelSites.supDist_parentBlock_of_mem_cutBelow
      (F := stepBlockFrame ℓ.side n) (n := n) (fun _ => rfl) hfit.L_odd (y := y) (z := x) (r := 2))
theorem exists_site_of_nearbyLump (hfit : ℓ.Admissible) {W : TorusField (n * ℓ.side)} {y : TorusSite n}
    {l : Finset ((stepBlockFrame ℓ.side n).Site 0)}
    (hl : l ∈ nearbyLumps (stepHotLumps ℓ W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y)) :
    let L := l.image (toTorusSite (n * ℓ.side))
    L ∈ torusHotLumps ℓ W ∧ ∃ x ∈ L, TorusFields.supDist y (parentBlock ℓ.side x) ≤ 2 ∧
      ∃ p μ ν, μ < ν ∧ ℓ.threshold ≤ curvature W p μ ν ∧ x ∈ plaquetteVertices p μ ν := by
  have parts {F : BlockFrame} {s : Finset (Finset (F.Site F.depth))} {a : F.Cell} {t} :
      t ∈ nearbyLumps s a → t ∈ s ∧ t ⊆ cutBelow F.depth (cellBall a 2) := by
    simp only [nearbyLumps, Finset.mem_filter, imp_self]
  obtain ⟨hh, hsub⟩ := parts (F := stepBlockFrame ℓ.side n) hl
  have hT := (ClusterExpansionOfAStep.CoarseFactors.mem_stepHotLumps_iff ℓ W l).mp hh
  obtain ⟨z, hz, hd, p, μ, ν, hμ, hhot, hz₀, -⟩ := exists_corner_of_hotLump_below hfit hT hsub
  refine ⟨hT, z, hz, ?_, p, μ, ν, hμ, hhot, hz₀⟩
  erw [TorusFields.supDist_comm, TopLevelSites.toTorusSite_torusSiteInFrame (TopLevelSites.period_top_of_extent
    (F := stepBlockFrame ℓ.side n) (n := n) (fun _ => rfl))] at hd
  exact hd

theorem nearbyLumps_eq_empty_of_no_hot_site (hfit : ℓ.Admissible) (W : TorusField (n * ℓ.side)) (y₀ : TorusSite n)
    (hno : ∀ x ∈ torusHotSites ℓ W, TorusFields.supDist y₀ (parentBlock ℓ.side x) ≤ 2 → False) :
    nearbyLumps (stepHotLumps ℓ W) (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 y₀) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun l hl => ?_
  obtain ⟨hL, x, hx, hd, _⟩ := exists_site_of_nearbyLump hfit hl
  exact hno x (TorusLumps.mem_torusHotSites_iff.mpr ⟨_, hL, hx⟩) hd
end
alias supDist_le_two_of_mem_plaquetteVertices := TorusLumps.supDist_plaquette_origin
end YangMills.Construction.InBoxTransfer
