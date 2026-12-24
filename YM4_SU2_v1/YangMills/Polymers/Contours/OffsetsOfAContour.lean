import YangMills.Polymers.Defects.CrowdedCellsAreFewProof
import YangMills.Polymers.Defects.BoxesByTheirCorners
import YangMills.Polymers.Contours.ContoursFromBases
import YangMills.Polymers.States.HatsSumToTheFreeKernelProof
open scoped Classical
noncomputable section
namespace YangMills.Construction.BlockLocality
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.TorusLumps
open YangMills.Construction.TorusFields hiding unitStep supDist gaugeTransform
def BoxOrdered (q : OffsetBox) : Prop := ∀ i, q.1 i ≤ q.2 i
section Window
variable {F : BlockFrame}
def OffsetWindow (L : ℕ) (u : Fin 4 → ℤ) : Prop := ∀ i, -(7 * (L : ℤ)) ≤ u i ∧ u i ≤ 7 * (L : ℤ)
def BoxInWindow (L : ℕ) (q : OffsetBox) : Prop := BoxOrdered q ∧ OffsetWindow L q.1 ∧ OffsetWindow L q.2
def InOffsetBox (u : Fin 4 → ℤ) (q : OffsetBox) : Prop := ∀ i, q.1 i ≤ u i ∧ u i ≤ q.2 i
theorem siteAtOffset_apply (y : F.Cell) (u : Fin 4 → ℤ) (i : Fin 4) : (siteAtOffset y u : F.Site F.depth) i =
      (((F.blockSide : ℤ) * siteCoords y i + u i : ℤ) : ZMod (F.period F.depth i)) := by
  exact (TorusContours.siteAtOffset_eq y u).symm ▸ (by rfl)
theorem siteAtOffset_apply_eq_iff (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ)) (y : F.Cell)
    {u v : Fin 4 → ℤ} {i : Fin 4} (h : |u i - v i| ≤ 14 * (F.blockSide : ℤ)) (hL : 2 ≤ F.blockSide) :
    (siteAtOffset y u : F.Site F.depth) i = (siteAtOffset y v : F.Site F.depth) i ↔ u i = v i := by
  rw [siteAtOffset_apply, siteAtOffset_apply, ← sub_eq_zero, ← Int.cast_sub,
    add_sub_add_left_eq_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun hd => sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ?_), fun e => ?_⟩
  · have := hbig i; omega
  · rw [e, sub_self]; exact dvd_zero _
theorem abs_sub_le_of_window {L : ℕ} {u v : Fin 4 → ℤ} (hu : OffsetWindow L u) (hv : OffsetWindow L v) (i : Fin 4) :
    |u i - v i| ≤ 14 * (L : ℤ) := by
  have h1 := hu i; have h2 := hv i
  exact abs_le.mpr (by omega)
theorem siteAtOffset_eq_iff (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ)) (hL : 2 ≤ F.blockSide)
    (y : F.Cell) {u v : Fin 4 → ℤ} (hu : OffsetWindow F.blockSide u) (hv : OffsetWindow F.blockSide v) :
    (siteAtOffset y u : F.Site F.depth) = siteAtOffset y v ↔ u = v := by
  exact ⟨fun he => funext fun i =>
    (siteAtOffset_apply_eq_iff hbig y (abs_sub_le_of_window hu hv i) hL).mp (congrFun he i),
    congrArg (siteAtOffset y)⟩
theorem mem_boxAtOffset {y : F.Cell} {q : OffsetBox} {x : F.Site F.depth} :
    x ∈ boxAtOffset y q ↔ ∃ v, InOffsetBox v q ∧ x = siteAtOffset y v := by
  rw [boxAtOffset, boxSites, Finset.image_image]
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc, Function.comp_apply]
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm
theorem window_of_mem_box {L : ℕ} {q : OffsetBox} (hq : BoxInWindow L q) {v : Fin 4 → ℤ}
    (hv : InOffsetBox v q) : OffsetWindow L v := fun i => ⟨(hq.2.1 i).1.trans (hv i).1, (hv i).2.trans (hq.2.2 i).2⟩
theorem siteAtOffset_mem_boxAtOffset_iff (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ))
    (hL : 2 ≤ F.blockSide) (y : F.Cell) {u : Fin 4 → ℤ} {q : OffsetBox} (hu : OffsetWindow F.blockSide u)
    (hq : BoxInWindow F.blockSide q) : siteAtOffset y u ∈ boxAtOffset y q ↔ InOffsetBox u q := by
  rw [mem_boxAtOffset]; refine ⟨?_, fun h => ⟨u, h, rfl⟩⟩
  · rintro ⟨v, hv, he⟩; rwa [(siteAtOffset_eq_iff hbig hL y hu (window_of_mem_box hq hv)).mp he]
theorem lower_mem_box {q : OffsetBox} (hq : BoxOrdered q) : InOffsetBox q.1 q := fun i => ⟨le_rfl, hq i⟩
theorem upper_mem_box {q : OffsetBox} (hq : BoxOrdered q) : InOffsetBox q.2 q := fun i => ⟨hq i, le_rfl⟩
theorem boxAtOffset_injective (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ)) (hL : 2 ≤ F.blockSide)
    (y : F.Cell) {q q' : OffsetBox} (hq : BoxInWindow F.blockSide q) (hq' : BoxInWindow F.blockSide q')
    (h : boxAtOffset y q = boxAtOffset y q') : q = q' := by
  have same {u : Fin 4 → ℤ} (hu : OffsetWindow F.blockSide u) : InOffsetBox u q ↔ InOffsetBox u q' := by
    rw [← siteAtOffset_mem_boxAtOffset_iff hbig hL y hu hq, h, siteAtOffset_mem_boxAtOffset_iff hbig hL y hu hq']
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact le_antisymm ((same hq'.2.1).mpr (lower_mem_box hq'.1) i).1 ((same hq.2.1).mp (lower_mem_box hq.1) i).1
  · exact le_antisymm ((same hq.2.2).mp (upper_mem_box hq.1) i).2 ((same hq'.2.2).mpr (upper_mem_box hq'.1) i).2
theorem translate_boxSites {j : ℕ} (s lo hi : Fin 4 → ℤ) :
    (boxSites j lo hi : Finset (F.Site j)).image (siteOfCoords j s + ·) = boxSites j (s + lo) (s + hi) := by
  ext x
  simp only [boxSites, Finset.image_image, Function.comp_apply, Finset.mem_image,
    Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply, ← TorusContours.siteOfCoords_add]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨s + v, fun i => ⟨add_le_add_right (hv i).1 _, add_le_add_right (hv i).2 _⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩; refine ⟨v - s, fun i => ?_, by rw [add_sub_cancel]⟩
    have := hv i
    simp only [Pi.sub_apply]; omega
theorem boxAtOffset_eq_boxSites (y : F.Cell) (q : OffsetBox) : (boxAtOffset y q : Finset (F.Site F.depth)) =
      boxSites F.depth (fun i => (F.blockSide : ℤ) * siteCoords y i + q.1 i)
        (fun i => (F.blockSide : ℤ) * siteCoords y i + q.2 i) := by
  rw [boxAtOffset, TorusContours.cellCentre_eq, translate_boxSites]; rfl
theorem thicken_boxAtOffset (m : ℕ) (y : F.Cell) {q : OffsetBox} (hq : BoxOrdered q) :
    thicken m (boxAtOffset y q) = boxAtOffset y (fun i => q.1 i - m, fun i => q.2 i + m) := by
  rw [boxAtOffset_eq_boxSites, boxAtOffset_eq_boxSites,
    CornerBoxes.thicken_boxSites m _ _ (fun i => add_le_add_right (hq i) _)]
  simp only [CornerBoxes.boxOfCorners, add_assoc, add_sub_assoc]
def NearbyLumpBoxes (L : ℕ) (Q : Finset OffsetBox) : Prop :=
  ∀ q ∈ Q, ∀ i, -(3 * (L : ℤ)) ≤ q.1 i ∧ q.1 i ≤ q.2 i ∧ q.2 i ≤ 3 * (L : ℤ) ∧ q.2 i - q.1 i + 1 < 2 ^ 15
theorem lumpBoxes_inWindow {L : ℕ} {Q : Finset OffsetBox} (hQ : NearbyLumpBoxes L Q) {q : OffsetBox}
    (hq : q ∈ Q) : BoxInWindow L q := by
  refine ⟨fun i => (hQ q hq i).2.1, fun i => ?_, fun i => ?_⟩ <;> have := hQ q hq i <;> omega
def paddedBoxes (L J₀ : ℕ) (Q : Finset OffsetBox) : Finset OffsetBox :=
  let m := exclusionRadius L J₀
  Q.image fun q => (fun i => q.1 i - m, fun i => q.2 i + m)
theorem padded_inWindow {L J₀ : ℕ} {Q M : Finset OffsetBox} (hQ : NearbyLumpBoxes L Q)
    (hM : M = paddedBoxes L J₀ Q) {r : OffsetBox} (hr : r ∈ M) : BoxInWindow L r := by
  subst M; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
  have hm := (exclusionRadius_le L J₀).trans (Nat.sqrt_le_self L)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> have := hQ q hq i <;> simp only <;> omega
variable [∀ j i, NeZero (F.period j i)]
theorem excludedBoxes_of_lumpBoxes (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ))
    (hL : 2 ^ 16 ≤ F.blockSide) {J₀ : ℕ} (_hLam : 11 * 2 ^ 12 * J₀ < F.blockSide) {Q M : Finset OffsetBox}
    (hQ : NearbyLumpBoxes F.blockSide Q) (hM : M = paddedBoxes F.blockSide J₀ Q)
    {h : Finset (Finset (F.Site F.depth))} {y : F.Cell} (hb : nearbyLumps h y = Q.image (boxAtOffset y)) :
    (IsCrowded J₀ h y ↔ J₀ ≤ Q.card) ∧ (nearbyLumps h y = ∅ ↔ Q = ∅) ∧
      excludedBoxes J₀ h y = (open Classical in if J₀ ≤ Q.card then ∅ else M).image (boxAtOffset y) := by
  have hL2 : 2 ≤ F.blockSide := by omega
  have hcard : (nearbyLumps h y).card = Q.card := by
    rw [hb]
    exact Finset.card_image_of_injOn fun q hq q' hq' he =>
      boxAtOffset_injective hbig hL2 y (lumpBoxes_inWindow hQ hq) (lumpBoxes_inWindow hQ hq') he
  have hcr : IsCrowded J₀ h y ↔ J₀ ≤ Q.card := by rw [IsCrowded, hcard]
  refine ⟨hcr, by rw [hb, Finset.image_eq_empty], ?_⟩
  · unfold excludedBoxes
    if hc : J₀ ≤ Q.card then rw [if_pos (hcr.mpr hc), if_pos hc, Finset.image_empty] else ?neg
    · rw [if_neg (fun h' => hc (hcr.mp h')), if_neg hc, hb, hM, paddedBoxes, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun q hq => thicken_boxAtOffset _ y (fun i => (hQ q hq i).2.1)
end Window
-- Paths
def InOffsetRange (lo hi u : Fin 4 → ℤ) : Prop := ∀ k, lo k ≤ u k ∧ u k ≤ hi k
theorem axisPath_inRange {lo hi u h : Fin 4 → ℤ} (hu : InOffsetRange lo hi u) (hv : InOffsetRange lo hi (u + h))
    (π : Equiv.Perm (Fin 4)) : LatticePaths.AllAlong (InOffsetRange lo hi) u (axisPath h π) ∧
      LatticePaths.endpoint u (axisPath h π) = u + h := by
  obtain ⟨hp, he⟩ := LatticePaths.axisPath_spec h π
  have hp' := LatticePaths.allAlong_add (w := u) hp; rw [zero_add] at hp'
  refine ⟨LatticePaths.allAlong_mono (@fun v hb i => ?_) hp', ?_⟩
  · have hi := hb i; have h₀ := hu i
    have h₁ := hv i; simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply] at h₁
    simp only [min_le_iff, le_max_iff] at hi; omega
  · simpa only [zero_add, he, add_comm h u] using LatticePaths.endpoint_add 0 u (axisPath h π)
section Contours
variable {F F' : BlockFrame} [∀ j i, NeZero (F.period j i)] [∀ j i, NeZero (F'.period j i)]
theorem pathHolonomy_congr (P : (Fin 4 → ℤ) → Prop) (X : F.GaugeField F.depth)
    (X' : F'.GaugeField F'.depth) (y : F.Cell) (y' : F'.Cell) (hag : ∀ (u : Fin 4 → ℤ) (i : Fin 4),
    P u → P (u + Pi.single i 1) → X (siteAtOffset y u) i = X' (siteAtOffset y' u) i)
    (l : List PathStep) (u : Fin 4 → ℤ) (hp : LatticePaths.AllAlong P u l) :
    pathHolonomy X (siteAtOffset y u) l = pathHolonomy X' (siteAtOffset y' u) l := by
  exact BlockAverages.ChartCoordinates.pathHolonomy_congr_of_offset_edges X X'
    (cellCentre F.depth y) (cellCentre F'.depth y') (P := P) hag l u hp
theorem siteAtOffset_add_unitStep (y : F.Cell) (i : Fin 4) (v : Fin 4 → ℤ) :
    (siteAtOffset (y + unitStep F.top i) v : F.Site F.depth) = siteAtOffset y (v + Pi.single i (F.blockSide : ℤ)) := by
  simp only [siteAtOffset, TorusContours.cellCentre_add_unitStep, TorusContours.siteOfCoords_add]; abel
theorem window_of_mem_centredCube {L : ℕ} {z : Fin 4 → ℤ} (h : z ∈ centredCube L) : OffsetWindow L z := fun k => by
  have := TorusContours.mem_centredCube_iff.mp h k; omega
def IsBaseOffset (J₀ : ℕ) (Q M : Finset OffsetBox) (z : Fin 4 → ℤ) : Prop :=
  ((Q = ∅ ∨ J₀ ≤ Q.card) → z = 0) ∧ (¬ (Q = ∅ ∨ J₀ ≤ Q.card) → ∀ q ∈ M, ∀ v, InOffsetBox v q → ∀ i, v i ≠ z i)
variable (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ))
    (hL : 2 ^ 16 ≤ F.blockSide) {J₀ : ℕ} (hLam : 11 * 2 ^ 12 * J₀ < F.blockSide) {Q M : Finset OffsetBox}
    (hQ : NearbyLumpBoxes F.blockSide Q) (hM : M = paddedBoxes F.blockSide J₀ Q)
    {h : Finset (Finset (F.Site F.depth))} {y : F.Cell} (hb : nearbyLumps h y = Q.image (boxAtOffset y))
include hbig hL J₀ hLam Q M hQ hM h y hb
theorem siteAtOffset_mem_baseSitesAt_iff {z : Fin 4 → ℤ} (hz : z ∈ centredCube F.blockSide) :
    siteAtOffset y z ∈ baseSitesAt J₀ h y ↔ IsBaseOffset J₀ Q M z := by
  have hL2 : 2 ≤ F.blockSide := by omega
  obtain ⟨hcr, hem, hbx⟩ := excludedBoxes_of_lumpBoxes hbig hL hLam hQ hM hb
  have hC : (nearbyLumps h y = ∅ ∨ IsCrowded J₀ h y) ↔ (Q = ∅ ∨ J₀ ≤ Q.card) := by rw [hem, hcr]
  by_cases hc : Q = ∅ ∨ J₀ ≤ Q.card
  · unfold baseSitesAt; rw [if_pos (hC.mpr hc), Finset.mem_singleton]
    have h0 : (cellCentre F.depth y : F.Site F.depth) = siteAtOffset y 0 := by
      rw [siteAtOffset, TorusContours.siteOfCoords_zero, add_zero]
    rw [h0, siteAtOffset_eq_iff hbig hL2 y (window_of_mem_centredCube hz)
      (window_of_mem_centredCube (TorusContours.zero_mem_centredCube (by omega)))]
    exact ⟨fun h1 => ⟨fun _ => h1, fun h2 => absurd hc h2⟩, fun h1 => h1.1 hc⟩
  · rw [baseSitesAt, if_neg (fun h1 => hc (hC.mp h1))]
    simp only [Finset.mem_filter]
    have hnc : ¬ J₀ ≤ Q.card := fun h1 => hc (Or.inr h1); rw [if_neg hnc] at hbx
    constructor
    · rintro ⟨-, h2⟩; refine ⟨fun h3 => absurd h3 hc, fun _ q hq v hv i he => ?_⟩
      refine h2 (boxAtOffset y q) (hbx ▸ Finset.mem_image_of_mem _ hq) (siteAtOffset y v)
        (mem_boxAtOffset.mpr ⟨v, hv, rfl⟩) i ?_
      exact (siteAtOffset_apply_eq_iff hbig y (abs_sub_le_of_window
        (window_of_mem_box (padded_inWindow hQ hM hq) hv) (window_of_mem_centredCube hz) i) hL2).mpr he
    · rintro ⟨-, h2⟩
      refine ⟨(TorusContours.mem_sitesBelow_iff y _).mpr ⟨z, hz, rfl⟩, fun B hB x hx i he => ?_⟩
      rw [hbx] at hB; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨v, hv, rfl⟩ := mem_boxAtOffset.mp hx
      exact h2 hc q hq v hv i ((siteAtOffset_apply_eq_iff hbig y (abs_sub_le_of_window
          (window_of_mem_box (padded_inWindow hQ hM hq) hv) (window_of_mem_centredCube hz) i) hL2).mp he)
theorem card_baseSitesAt : (baseSitesAt J₀ h y).card =
      (open Classical in ((centredCube F.blockSide).filter (IsBaseOffset J₀ Q M)).card) := by
  have himg : baseSitesAt J₀ h y = ((centredCube F.blockSide).filter (IsBaseOffset J₀ Q M)).image (siteAtOffset y) := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (TorusContours.mem_sitesBelow_iff y x).mp
        (TorusContours.baseSitesAt_subset_sitesBelow (by omega) hx)
      exact ⟨z, ⟨hz, (siteAtOffset_mem_baseSitesAt_iff hbig hL hLam hQ hM hb hz).mp hx⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h1⟩, rfl⟩; exact (siteAtOffset_mem_baseSitesAt_iff hbig hL hLam hQ hM hb hz).mpr h1
  refine himg.symm ▸ Finset.card_image_of_injOn fun z hz z' hz' he => ?_
  exact (siteAtOffset_eq_iff hbig (by omega) y (window_of_mem_centredCube (Finset.mem_filter.mp hz).1)
    (window_of_mem_centredCube (Finset.mem_filter.mp hz').1)).mp he
end Contours
section Lumps
variable {F F' : BlockFrame} [∀ j i, NeZero (F.period j i)] [∀ j i, NeZero (F'.period j i)]
def lumpBox {L : ℕ} (g : LumpGrid L) (z : Fin 4 → ℤ) : OffsetBox := (fun i => z i - offsetFromCentre L (z i) +
    g.lower (offsetFromCentre L (z i)), fun i => z i - offsetFromCentre L (z i) + g.upper (offsetFromCentre L (z i)))
omit [∀ j i, NeZero (F.period j i)] [∀ j i, NeZero (F'.period j i)] in
theorem boxSites_add_period {j : ℕ} (a b s : Fin 4 → ℤ) (hs : ∀ i, (F.period j i : ℤ) ∣ s i) :
    (boxSites j (fun i => a i + s i) (fun i => b i + s i) : Finset (F.Site j)) = boxSites j a b := by
  have hz : (siteOfCoords j s : F.Site j) = 0 := funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hs i)
  change boxSites j (a + s) (b + s) = _
  rw [add_comm a, add_comm b, ← translate_boxSites, hz]; simp
/-- A translation by whole blocks commutes with taking the lump. Periods
also shift by whole blocks, so any integral representative can be used. -/
theorem lumpOf_shifted {j L : ℕ} (g : LumpGrid L) (d z : Fin 4 → ℤ)
    (hd : ∀ i, (L : ℤ) ∣ d i) (hp : ∀ i, (L : ℤ) ∣ F.period j i) : lumpOf g (siteOfCoords j (d + z) : F.Site j) =
      boxSites j (fun i => d i + (lumpBox g z).1 i) (fun i => d i + (lumpBox g z).2 i) := by
  let x := (siteOfCoords j (d + z) : F.Site j)
  let s i := siteCoords x i - (d i + z i)
  have hs (i) : (F.period j i : ℤ) ∣ s i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp; unfold s
    rw [Int.cast_sub, sub_eq_zero]; exact TorusContours.intCast_siteCoords x i
  have hoff (i) : offsetFromCentre L (siteCoords x i) = offsetFromCentre L (z i) := by
    have h : siteCoords x i = z i + (d i + s i) := by unfold s; ring
    rw [h, TorusLumps.offsetFromCentre_periodic _ _ (dvd_add (hd i) ((hp i).trans (hs i)))]
  conv_rhs => rw [← boxSites_add_period _ _ s hs]
  change lumpOf g x = _; simp only [lumpOf, lumpBox, hoff]
  congr 1 <;> funext i <;> dsimp [s] <;> ring
theorem lumpOf_siteAtOffset {g : LumpGrid F.blockSide} (y : F.Cell) (z : Fin 4 → ℤ) :
    lumpOf g (siteAtOffset y z : F.Site F.depth) = boxAtOffset y (lumpBox g z) := by
  rw [boxAtOffset_eq_boxSites, TorusContours.siteAtOffset_eq]
  exact lumpOf_shifted g (fun i => (F.blockSide : ℤ) * siteCoords y i) z
    (fun i => dvd_mul_right _ _) (fun i => by rw [TorusContours.period_depth, Nat.cast_mul]; exact dvd_mul_left _ _)
def InNearBlocks (L : ℕ) (z : Fin 4 → ℤ) : Prop := ∀ i, |z i| ≤ 2 * (L : ℤ) + ((L : ℤ) - 1) / 2
theorem lumpBox_spec {L : ℕ} (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (z : Fin 4 → ℤ) (i : Fin 4) :
    (lumpBox g z).1 i ≤ z i ∧ z i ≤ (lumpBox g z).2 i ∧ (lumpBox g z).2 i - (lumpBox g z).1 i + 1 < 2 ^ 15 := by
  have hsp := (TorusLumps.offsetFromCentre_spec hL hodd (z i)).2
  have h1 := g.mem_interval _ hsp
  have h2 := g.interval_length _ hsp
  simp only [lumpBox]; omega
theorem InNearBlocks.decompose {L : ℕ} {z : Fin 4 → ℤ} (hz : InNearBlocks L z) (hL : 0 < L) (hodd : Odd L) :
    ∃ m : Fin 4 → ℤ, (∀ i, -2 ≤ m i ∧ m i ≤ 2) ∧ ∀ i, z i - offsetFromCentre L (z i) = (L : ℤ) * m i := by
  have hsp := fun i => TorusLumps.offsetFromCentre_spec hL hodd (z i)
  have hdiv : ∀ i, ∃ a : ℤ, z i - offsetFromCentre L (z i) = (L : ℤ) * a := fun i => (hsp i).1
  choose m hm using hdiv
  refine ⟨m, fun i => ?_, hm⟩; have h1 := abs_le.mp (hz i)
  have h2 := abs_le.mp (hsp i).2; have h3 := hm i
  constructor
  · by_contra he
    have := mul_le_mul_of_nonneg_left (show m i ≤ -3 by omega) (Int.natCast_nonneg L); omega
  · by_contra he
    have := mul_le_mul_of_nonneg_left (show 3 ≤ m i by omega) (Int.natCast_nonneg L); omega
theorem lumpBox_in_block {L : ℕ} (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) {z : Fin 4 → ℤ}
    (hz : InNearBlocks L z) : ∃ m : Fin 4 → ℤ, (∀ i, -2 ≤ m i ∧ m i ≤ 2) ∧
      ∀ v, InOffsetBox v (lumpBox g z) → ∀ i, |v i - (L : ℤ) * m i| ≤ ((L : ℤ) - 1) / 2 := by
  obtain ⟨m, hm, he⟩ := hz.decompose hL hodd; refine ⟨m, hm, fun v hv i => ?_⟩
  have h1 := g.mem_interval _ (TorusLumps.offsetFromCentre_spec hL hodd (z i)).2
  have h2 := hv i; simp only [lumpBox] at h2
  rw [← he i, abs_le]; omega
theorem cellCentre_add_siteOfCoords (y : F.Cell) (m : Fin 4 → ℤ) :
    (cellCentre F.depth (y + siteOfCoords F.top m) : F.Site F.depth) =
      cellCentre F.depth y + siteOfCoords F.depth fun i => (F.blockSide : ℤ) * m i := by
  have h : (y + siteOfCoords F.top m : F.Cell) = siteOfCoords F.top (siteCoords y + m) := by
    rw [TorusContours.siteOfCoords_add, BlockAverages.siteOfCoords_siteCoords]
  rw [h, TorusContours.cellCentre_siteOfCoords, TorusContours.cellCentre_eq, ← TorusContours.siteOfCoords_add]
  congr 1; funext k; simp [mul_add]
theorem siteAtOffset_add_cell (y : F.Cell) (m w : Fin 4 → ℤ) : (siteAtOffset
    (y + siteOfCoords F.top m) w : F.Site F.depth) = siteAtOffset y (fun i => w i + (F.blockSide : ℤ) * m i) := by
  simp only [siteAtOffset, cellCentre_add_siteOfCoords]
  rw [add_assoc, ← TorusContours.siteOfCoords_add]; congr 2
  funext i; simp [add_comm]
theorem mem_cutBelow_cellBall_iff (hL : 2 ≤ F.blockSide) (hodd : Odd F.blockSide) (y : F.Cell) {x : F.Site F.depth} :
    x ∈ cutBelow F.depth (cellBall y 2) ↔ ∃ z, InNearBlocks F.blockSide z ∧ x = siteAtOffset y z := by
  rw [cutBelow, Finset.mem_biUnion, LumpContours.cellBall, Finset.exists_mem_image]
  simp only [PotentialMeans.mem_centredCube_odd_iff, TorusContours.mem_sitesBelow_iff, Nat.cast_ofNat]
  constructor
  · rintro ⟨m, hm, w, hw, rfl⟩
    refine ⟨fun i => w i + (F.blockSide : ℤ) * m i, fun i => ?_, siteAtOffset_add_cell y m w⟩
    have h1 := TorusContours.mem_centredCube_iff.mp hw i; have h2 := hm i
    rw [abs_le]; simp only []
    constructor <;> nlinarith
  · rintro ⟨z, hz, rfl⟩; obtain ⟨m, hm, he⟩ := hz.decompose (by omega) hodd
    refine ⟨m, hm, fun i => offsetFromCentre F.blockSide (z i), ?_, ?_⟩
    · refine TorusContours.mem_centredCube_iff.mpr fun i => ?_
      exact abs_le.mp (TorusLumps.offsetFromCentre_spec (by omega) hodd (z i)).2
    · rw [siteAtOffset_add_cell]; congr 1; funext i
      rw [← he i]; omega
omit [∀ j i, NeZero (F.period j i)] [∀ j i, NeZero (F'.period j i)] in
theorem mem_plaquetteCorners_iff {p : F.Site F.depth × Fin 4 × Fin 4} {x : F.Site F.depth} :
    x ∈ plaquetteCorners p ↔ ∃ δ ∈ plaquetteOffsets p.2.1 p.2.2, x = p.1 + siteOfCoords F.depth δ := by
  simp only [plaquetteCorners, plaquetteOffsets, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
    List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, TorusContours.siteOfCoords_add,
    TorusContours.siteOfCoords_zero, add_zero, unitStep]
  simp only [add_assoc]
theorem plaquetteDefect_congr {R : ℕ} (X : F.GaugeField F.depth) (X' : F'.GaugeField F'.depth) (y : F.Cell)
    (y' : F'.Cell) (hag : ∀ (u : Fin 4 → ℤ) (i : Fin 4), OffsetInBox R u → OffsetInBox R (u + Pi.single i 1) →
      X (siteAtOffset y u) i = X' (siteAtOffset y' u) i) (μ ν : Fin 4) (u : Fin 4 → ℤ)
    (hu : ∀ k, |u k| + 2 ≤ (R : ℤ)) :
    plaquetteDefect X (siteAtOffset y u, μ, ν) = plaquetteDefect X' (siteAtOffset y' u, μ, ν) := by
  simp only [plaquetteDefect, plaquetteHolonomy, ]; rw [pathHolonomy_congr (OffsetInBox R) X X' y y' hag]
  simp only [LatticePaths.AllAlong, FlatPairing.stepDisplacement, LatticeFractionalIntegration.basisVector,
    Bool.false_eq_true, ite_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro k <;> have h1 := hu k <;> have h2 := abs_le.mp (le_refl |u k|) <;>
    rw [abs_le] <;> (try simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply]) <;> (try split_ifs) <;> omega
theorem lumpBox_inWindow {L : ℕ} (hL : 2 ^ 16 ≤ L) (hodd : Odd L) (g : LumpGrid L) {z : Fin 4 → ℤ}
    (hz : InNearBlocks L z) : BoxInWindow L (lumpBox g z) ∧ (∀ v, InOffsetBox v (lumpBox g z) → InNearBlocks L v) := by
  obtain ⟨m, hm, hb⟩ := lumpBox_in_block (by omega) hodd g hz
  have hK : ∀ v, InOffsetBox v (lumpBox g z) → InNearBlocks L v := fun v hv i => by
    have h1 := abs_le.mp (hb v hv i); have h2 := hm i
    rw [abs_le]
    constructor <;> nlinarith
  have hord : BoxOrdered (lumpBox g z) := fun i => by
    have := lumpBox_spec (by omega) hodd g z i; omega
  have hw : ∀ v, InNearBlocks L v → OffsetWindow L v := fun v hv i => by
    have := abs_le.mp (hv i); omega
  exact ⟨⟨hord, hw _ (hK _ (lower_mem_box hord)), hw _ (hK _ (upper_mem_box hord))⟩, hK⟩
theorem mem_hotLumps_transfer (hL : 2 ^ 16 ≤ F.blockSide) (hodd : Odd F.blockSide)
    (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ))
    (g : LumpGrid F.blockSide) (g' : LumpGrid F'.blockSide)
    (hg : ∀ z, (lumpBox g z) = (lumpBox g' z)) (s : ℝ) (X : F.GaugeField F.depth) (X' : F'.GaugeField F'.depth)
    (y : F.Cell) (y' : F'.Cell) (S : Finset (F.Site F.depth)) (S' : Finset (F'.Site F'.depth))
    (hS : ∀ u, OffsetInBox (3 * F.blockSide) u → (siteAtOffset y u : F.Site F.depth) ∈ S →
      (siteAtOffset y' u : F'.Site F'.depth) ∈ S')
    (hag : ∀ (u : Fin 4 → ℤ) (i : Fin 4), OffsetInBox (3 * F.blockSide) u →
      OffsetInBox (3 * F.blockSide) (u + Pi.single i 1) → X (siteAtOffset y u) i = X' (siteAtOffset y' u) i)
    {z : Fin 4 → ℤ} (hz : InNearBlocks F.blockSide z)
    (hin : lumpOf g (siteAtOffset y z : F.Site F.depth) ∈ hotLumps g s S X) :
    lumpOf g' (siteAtOffset y' z : F'.Site F'.depth) ∈ hotLumps g' s S' X' := by
  have hL2 : 2 ≤ F.blockSide := by omega
  obtain ⟨⟨p₀, μ, ν⟩, hp, hl⟩ := Finset.mem_biUnion.mp hin
  obtain ⟨x, hx, hxl⟩ := Finset.mem_image.mp hl
  obtain ⟨hpc, hps⟩ := Finset.mem_filter.mp hp
  have hself : x ∈ lumpOf g (siteAtOffset y z : F.Site F.depth) := by
    rw [← hxl]; exact HoleSites.mem_lumpOf hodd.pos hodd g x
  rw [lumpOf_siteAtOffset] at hself; obtain ⟨v, hv, rfl⟩ := mem_boxAtOffset.mp hself
  obtain ⟨hzw, hzK⟩ := lumpBox_inWindow hL hodd g hz
  have hvK := hzK v hv; obtain ⟨hvw, -⟩ := lumpBox_inWindow hL hodd g hvK
  have hrep : lumpBox g v = lumpBox g z := boxAtOffset_injective hbig hL2 y hvw hzw (by
    rw [← lumpOf_siteAtOffset, ← lumpOf_siteAtOffset]
    exact hxl)
  obtain ⟨δ, hδ, hxδ⟩ := mem_plaquetteCorners_iff.mp hx; simp only [] at hδ hxδ
  have hp₀ : p₀ = siteAtOffset y (v - δ) := by
    have : (siteAtOffset y (v - δ) : F.Site F.depth) = siteAtOffset y v - siteOfCoords F.depth δ := by
      simp only [siteAtOffset, sub_eq_add_neg, TorusContours.siteOfCoords_add, TorusContours.siteOfCoords_neg]
      abel
    rw [this, hxδ]; abel
  subst hp₀
  have hbound (k) : |(v - δ) k| + 2 ≤ ((3 * F.blockSide : ℕ) : ℤ) := by
    have h1 := abs_le.mp (hvK k); have h2 := abs_le.mp (abs_le_two_of_mem_plaquetteOffsets hδ k)
    have h3 : |(v - δ) k| ≤ 2 * (F.blockSide : ℤ) + ((F.blockSide : ℤ) - 1) / 2 + 2 := by
      simp only [Pi.sub_apply]; rw [abs_le]; omega
    push_cast; omega
  have hcur := plaquetteDefect_congr X X' y y' hag μ ν (v - δ) hbound
  have hmemP := Finset.mem_filter.mp hpc; have hlt : μ < ν := hmemP.2.1
  have hnear {G : BlockFrame} (w : G.Cell) (c d : Fin 4 → ℤ) :
      (siteAtOffset w c : G.Site G.depth) + siteOfCoords G.depth d = siteAtOffset w (c + d) := by
    simp only [siteAtOffset, TorusContours.siteOfCoords_add, add_assoc]
  have hcorner (d) (hd : d ∈ plaquetteOffsets μ ν) : (siteAtOffset y' (v - δ + d) : F'.Site F'.depth) ∈ S' := by
    refine hS _ (fun k => ?_) (hmemP.2.2 (mem_plaquetteCorners_iff.mpr ⟨d, hd, (hnear y _ _).symm⟩))
    have h1 := hbound k; have h2 := abs_le.mp (abs_le_two_of_mem_plaquetteOffsets hd k)
    have h3 := abs_le.mp (le_refl |(v - δ) k|); simp only [abs_le, Pi.add_apply]
    constructor <;> omega
  have hx' : (siteAtOffset y' v : F'.Site F'.depth) ∈ plaquetteCorners (siteAtOffset y' (v - δ), μ, ν) := by
    refine mem_plaquetteCorners_iff.mpr ⟨δ, hδ, ?_⟩
    simp only [siteAtOffset, sub_eq_add_neg, TorusContours.siteOfCoords_add, TorusContours.siteOfCoords_neg]
    abel
  have hzero : (0 : Fin 4 → ℤ) ∈ plaquetteOffsets μ ν := by simp [plaquetteOffsets]
  refine Finset.mem_biUnion.mpr ⟨(siteAtOffset y' (v - δ), μ, ν), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · refine Finset.mem_filter.mpr ⟨?_, hlt, fun x hx => ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      simpa using hcorner 0 hzero
    · obtain ⟨d, hd, rfl⟩ := mem_plaquetteCorners_iff.mp hx
      simp only []; simpa only [hnear] using hcorner d hd
  · rwa [← hcur]
  · refine Finset.mem_image.mpr ⟨_, hx', ?_⟩; rw [lumpOf_siteAtOffset, lumpOf_siteAtOffset, ← hg v, ← hg z, hrep]
def nearBlockOffsets (L : ℕ) : Finset (Fin 4 → ℤ) := centredCube (2 * (2 * L + (L - 1) / 2) + 1)
theorem mem_nearBlockOffsets {L : ℕ} (hL : 1 ≤ L) {z : Fin 4 → ℤ} : z ∈ nearBlockOffsets L ↔ InNearBlocks L z := by
  unfold nearBlockOffsets InNearBlocks; rw [PotentialMeans.mem_centredCube_odd_iff]
  rw [(show ((2 * L + (L - 1) / 2 : ℕ) : ℤ) = 2 * (L : ℤ) + ((L : ℤ) - 1) / 2 from by omega)]; simp only [abs_le]
private theorem nearbyLumps_image (hL : 2 ^ 16 ≤ F.blockSide) (hodd : Odd F.blockSide)
    (g : LumpGrid F.blockSide) (s : ℝ) (X : F.GaugeField F.depth) (y : F.Cell) (S : Finset (F.Site F.depth)) :
    nearbyLumps (hotLumps g s S X) y =
      (((nearBlockOffsets F.blockSide).filter fun z =>
        lumpOf g (siteAtOffset y z : F.Site F.depth) ∈ hotLumps g s S X).image (lumpBox g)).image (boxAtOffset y) := by
  ext l; rw [nearbyLumps, Finset.mem_filter, Finset.subset_iff, Finset.image_image, Finset.mem_image]
  simp only [mem_cutBelow_cellBall_iff (by omega) hodd y, Finset.mem_filter,
    mem_nearBlockOffsets hodd.pos, Function.comp_apply, ← lumpOf_siteAtOffset]
  refine ⟨fun ⟨hl, hsub⟩ => ?_, ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hl; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨z, hz, he⟩ := hsub (HoleSites.mem_lumpOf hodd.pos hodd g x)
    subst x; exact ⟨z, ⟨hz, hl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hl⟩, rfl⟩; refine ⟨hl, fun x hx => ?_⟩
    rw [lumpOf_siteAtOffset] at hx; obtain ⟨v, hv, rfl⟩ := mem_boxAtOffset.mp hx
    exact ⟨v, (lumpBox_inWindow hL hodd g hz).2 v hv, rfl⟩
end Lumps
-- Step
theorem period_ge_stepBlockFrame (L k : ℕ) [NeZero L] [NeZero k] (h : 16 ≤ k) (i : Fin 4) :
    16 * ((stepBlockFrame L k).blockSide : ℤ) ≤ ((stepBlockFrame L k).period (stepBlockFrame L k).depth i : ℤ) := by
  show 16 * (L : ℤ) ≤ ((stepBlockFrame L k).period 0 i : ℤ); rw [TorusContours.stepBlockFrame_period_zero]
  push_cast; nlinarith
theorem sameNearbyLumps_of_agree {ℓ : StepParameters} (hfit : ℓ.Admissible)
    {n n' : ℕ} [NeZero n] [NeZero n'] (h16 : 16 ≤ n) (h16' : 16 ≤ n')
    (W : (stepBlockFrame ℓ.side n).GaugeField 0) (W' : (stepBlockFrame ℓ.side n').GaugeField 0)
    (y : (stepBlockFrame ℓ.side n).Cell) (y' : (stepBlockFrame ℓ.side n').Cell)
    (S : Finset ((stepBlockFrame ℓ.side n).Site 0)) (S' : Finset ((stepBlockFrame ℓ.side n').Site 0))
    (hS : ∀ u, OffsetInBox (3 * ℓ.side) u → (siteAtOffset y u ∈ S ↔ siteAtOffset y' u ∈ S'))
    (hag : ∀ u i, OffsetInBox (3 * ℓ.side) u → OffsetInBox (3 * ℓ.side) (u + Pi.single i 1) →
      W (siteAtOffset y u) i = W' (siteAtOffset y' u) i) :
    SameNearbyLumps (hotLumps ℓ.grid ℓ.threshold S W) (hotLumps ℓ.grid ℓ.threshold S' W') y y' := by
  have hL : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  have hodd := hfit.L_odd
  refine ⟨_, ?_,

    nearbyLumps_image (F := stepBlockFrame ℓ.side n) hL hodd ℓ.grid ℓ.threshold W y S, ?_⟩
  · intro q hq i; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hq
    have hzK := (mem_nearBlockOffsets hodd.pos).mp (Finset.mem_filter.mp hz).1
    obtain ⟨⟨hord, -, -⟩, hK⟩ := lumpBox_inWindow hL hodd ℓ.grid hzK
    have h1 := abs_le.mp (hK _ (lower_mem_box hord) i)
    have h2 := abs_le.mp (hK _ (upper_mem_box hord) i)
    have h3 := lumpBox_spec hodd.pos hodd ℓ.grid z i
    change -(3 * (ℓ.side : ℤ)) ≤ (lumpBox ℓ.grid z).1 i ∧ (lumpBox ℓ.grid z).1 i ≤ (lumpBox ℓ.grid z).2 i ∧
      (lumpBox ℓ.grid z).2 i ≤ 3 * (ℓ.side : ℤ) ∧ (lumpBox ℓ.grid z).2 i - (lumpBox ℓ.grid z).1 i + 1 < 2 ^ 15
    omega
  · refine (nearbyLumps_image (F := stepBlockFrame ℓ.side n') hL hodd ℓ.grid ℓ.threshold W' y' S').trans ?_
    refine congrArg (Finset.image (boxAtOffset y')) (congrArg (Finset.image (lumpBox ℓ.grid)) ?_)
    refine Finset.filter_congr fun z hz => ?_
    have hn := (mem_nearBlockOffsets hodd.pos).mp hz
    exact ⟨mem_hotLumps_transfer (F := stepBlockFrame ℓ.side n') (F' := stepBlockFrame ℓ.side n)
      hL hodd (period_ge_stepBlockFrame _ _ h16') ℓ.grid ℓ.grid (fun _ => rfl) ℓ.threshold W' W y' y S' S
      (fun u hu => (hS u hu).mpr) (fun u i h1 h2 => (hag u i h1 h2).symm) hn,
      mem_hotLumps_transfer (F := stepBlockFrame ℓ.side n) (F' := stepBlockFrame ℓ.side n')
      hL hodd (period_ge_stepBlockFrame _ _ h16) ℓ.grid ℓ.grid (fun _ => rfl) ℓ.threshold W W' y y' S S'
      (fun u hu => (hS u hu).mp) hag hn⟩
theorem blockDataIsLocal : BlockDataIsLocal := by
  intro ℓ hfit n n' _ _ h16 h16' W W' y y' hag; have hL : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  have hLam : 11 * 2 ^ 12 * ℓ.baseDepth < ℓ.side := hfit.depth_lt
  have hbig := period_ge_stepBlockFrame ℓ.side n h16
  have hbig' := period_ge_stepBlockFrame ℓ.side n' h16'
  intro S S' hS; obtain ⟨Q, hQ, e, e'⟩ := sameNearbyLumps_of_agree hfit h16 h16' W W' y y' S S' hS hag
  have hM : paddedBoxes ℓ.side ℓ.baseDepth Q = paddedBoxes ℓ.side ℓ.baseDepth Q := rfl
  refine ⟨(card_baseSitesAt (F := stepBlockFrame ℓ.side n) hbig hL hLam hQ hM e).trans
    (card_baseSitesAt (F := stepBlockFrame ℓ.side n') hbig' hL hLam hQ hM e').symm, fun z hz => ?_⟩
  exact (siteAtOffset_mem_baseSitesAt_iff (F := stepBlockFrame ℓ.side n) hbig hL hLam hQ hM e hz).trans
    (siteAtOffset_mem_baseSitesAt_iff (F := stepBlockFrame ℓ.side n') hbig' hL hLam hQ hM e' hz).symm
end YangMills.Construction.BlockLocality

namespace YangMills.Construction
open scoped Quaternion
namespace ContourOffsets
open BlockAverages LumpContours TorusLumps TorusContours
open TorusFields hiding unitStep supDist
open BlockLocality (InOffsetRange OffsetWindow BoxInWindow InOffsetBox)
def contourSteps (L : ℕ) (z₀ z₁ ξ : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) : List PathStep :=
  axisPath (ξ - z₀) π ++ List.replicate L (i, true) ++ reversePath (axisPath (ξ - z₁) π)
theorem contourSteps_inBounds {L : ℕ} {z₀ z₁ ξ lo hi : Fin 4 → ℤ}
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) (h₀ : InOffsetRange lo hi z₀) (hξ : InOffsetRange lo hi ξ)
    (h₁ : InOffsetRange lo hi (z₁ + Pi.single i (L : ℤ))) (hξ' : InOffsetRange lo hi (ξ + Pi.single i (L : ℤ))) :
    LatticePaths.AllAlong (InOffsetRange lo hi) z₀ (contourSteps L z₀ z₁ ξ π i) := by
  have hleft : z₀ + (ξ - z₀) = ξ := by abel
  obtain ⟨left, leftEnd⟩ := BlockLocality.axisPath_inRange (h := ξ - z₀) h₀ (by rw [hleft]; exact hξ) π
  rw [hleft] at leftEnd
  have hstep (k : ℕ) : (k : ℤ) • FlatPairing.stepDisplacement (i, true) = Pi.single i (k : ℤ) := by
    change (k : ℤ) • (Pi.single i 1 : Fin 4 → ℤ) = _; ext j
    by_cases h : j = i <;> simp [h]
  have hright : z₁ + Pi.single i (L : ℤ) + (ξ - z₁) = ξ + Pi.single i (L : ℤ) := by abel
  obtain ⟨right, rightEnd⟩ := BlockLocality.axisPath_inRange (h := ξ - z₁) h₁ (by rw [hright]; exact hξ') π
  rw [hright] at rightEnd
  refine LatticePaths.allAlong_append (LatticePaths.allAlong_append left ?_) ?_
  · rw [leftEnd]; refine LatticePaths.allAlong_replicate fun k hk => ?_
    rw [hstep]; intro j; have hl := hξ j
    have hr := hξ' j
    by_cases h : j = i
    · subst j; simp only [Pi.add_apply, Pi.single_eq_same] at hr ⊢; omega
    · simpa [h] using hl
  · rw [LatticePaths.endpoint_append, leftEnd, LatticePaths.endpoint_replicate, hstep, ← rightEnd]
    exact LatticePaths.allAlong_reversePath right
def slabLower (L : ℕ) : Fin 4 → ℤ := fun _ => -(((L : ℤ) - 1) / 2)
def slabUpper (L : ℕ) (i : Fin 4) : Fin 4 → ℤ := fun k => ((L : ℤ) - 1) / 2 + (Pi.single i (L : ℤ) : Fin 4 → ℤ) k
abbrev InSlab (L : ℕ) (i : Fin 4) (u : Fin 4 → ℤ) : Prop := InOffsetRange (slabLower L) (slabUpper L i) u
theorem contourSteps_inSlab {L : ℕ} {z₀ z₁ ξ : Fin 4 → ℤ} (h₀ : z₀ ∈ centredCube L) (h₁ : z₁ ∈ centredCube L)
    (hξ : ξ ∈ centredCube L) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    LatticePaths.AllAlong (InSlab L i) z₀ (contourSteps L z₀ z₁ ξ π i) := by
  have bounds {z : Fin 4 → ℤ} (hz : z ∈ centredCube L) : InSlab L i z ∧ InSlab L i (z + Pi.single i (L : ℤ)) := by
    constructor <;> intro k
    all_goals
      have := mem_centredCube_iff.mp hz k
      by_cases hk : k = i <;> simp [slabLower, slabUpper, hk] at this ⊢ <;> omega
  exact contourSteps_inBounds π i (bounds h₀).1 (bounds hξ).1 (bounds h₁).2 (bounds hξ).2
-- Contours
variable {F F' : BlockFrame} [∀ j i, NeZero (F.period j i)] [∀ j i, NeZero (F'.period j i)]
theorem contourPath_eq_contourSteps (hs : ∀ i, 2 ≤ F.extent i)
    {b : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4} {z₀ z₁ ξ : Fin 4 → ℤ}
    (h₀ : z₀ ∈ centredCube F.blockSide) (h₁ : z₁ ∈ centredCube F.blockSide) (hξ : ξ ∈ centredCube F.blockSide)
    (hb₀ : b y = siteAtOffset y z₀) (hb₁ : b (y + unitStep F.top i) = siteAtOffset (y + unitStep F.top i) z₁)
    (π : Equiv.Perm (Fin 4)) : contourPath b (y, i) ξ π = contourSteps F.blockSide z₀ z₁ ξ π i := by
  suffices hoff : ∀ (y₁ : F.Cell) {z : Fin 4 → ℤ}, z ∈ centredCube F.blockSide →
      minimalOffset (siteAtOffset y₁ z : F.Site F.depth) (cellCentre F.depth y₁ + siteOfCoords F.depth ξ) =
        ξ - z by simp only [contourPath, contourSteps, hb₀, hb₁, hoff _ h₀, hoff _ h₁]
  exact fun y₁ _ hz => BlockAverages.centeredOffsets_after_translation hs (cellCentre F.depth y₁) hz hξ
theorem contourSteps_inBox {L : ℕ} {z₀ z₁ ξ : Fin 4 → ℤ} (h₀ : z₀ ∈ centredCube L) (h₁ : z₁ ∈ centredCube L) (hξ : ξ ∈ centredCube L)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    LatticePaths.AllAlong (OffsetInBox (2 * L)) z₀ (contourSteps L z₀ z₁ ξ π i) := by
  refine LatticePaths.allAlong_mono (@fun p hp k => ?_) (contourSteps_inSlab h₀ h₁ hξ π i)
  have h := hp k; apply abs_le.mpr
  by_cases hk : k = i <;> simp [slabLower, slabUpper, hk] at h ⊢ <;> omega
/-- Transfer a test along the path using only its values inside the slab. -/
theorem pathSites_iff_of_allAlong (y : F.Cell) {u : Fin 4 → ℤ} {l : List PathStep} {P Q : (Fin 4 → ℤ) → Prop}
    {A : F.Site F.depth → Prop} (h : LatticePaths.AllAlong P u l) (ha : ∀ p, P p → (A (siteAtOffset y p) ↔ Q p)) :
    (∀ x ∈ pathSites (siteAtOffset y u) l, A x) ↔ LatticePaths.AllAlong Q u l := by
  induction l generalizing u with
  | nil => simpa [pathSites, LatticePaths.AllAlong] using ha u h
  | cons st r ih =>
    rw [pathSites, List.forall_mem_cons, LatticePaths.AllAlong, ha u h.1]
    suffices he : (siteAtOffset y u : F.Site F.depth) + stepDisplacement F.depth st =
        siteAtOffset y (u + FlatPairing.stepDisplacement st) by rw [he, ih h.2]
    simp only [siteAtOffset, ChartCoordinates.stepDisplacement_eq_siteOfCoords,
      TorusContours.siteOfCoords_add, add_assoc]
def IsGoodOffsetContour (L : ℕ) (M₀ M₁ : Finset OffsetBox) (z₀ z₁ : Fin 4 → ℤ) (i : Fin 4)
    (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : Prop := LatticePaths.AllAlong (fun p => (∀ q ∈ M₀, ¬ InOffsetBox p q) ∧
    ∀ q ∈ M₁, ¬ InOffsetBox (p - Pi.single i (L : ℤ)) q) z₀ (contourSteps L z₀ z₁ e.1 e.2 i)
def usedOffsetContours (c₀ c₁ : Prop) (L : ℕ) (M₀ M₁ : Finset OffsetBox) (z₀ z₁ : Fin 4 → ℤ) (i : Fin 4) :
    Finset ((Fin 4 → ℤ) × Equiv.Perm (Fin 4)) :=
  if c₀ ∨ c₁ ∨ ((centredCube L ×ˢ Finset.univ).filter (IsGoodOffsetContour L M₀ M₁ z₀ z₁ i)) = ∅ then centredCube L ×ˢ Finset.univ
  else (centredCube L ×ˢ Finset.univ).filter (IsGoodOffsetContour L M₀ M₁ z₀ z₁ i)
theorem mem_centredCube_of_mem_usedOffsetContours (c₀ c₁ : Prop) (L : ℕ) (M₀ M₁ : Finset OffsetBox) (z₀ z₁ : Fin 4 → ℤ) (i : Fin 4)
    {e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)} (he : e ∈ usedOffsetContours c₀ c₁ L M₀ M₁ z₀ z₁ i) : e.1 ∈ centredCube L := by
  unfold usedOffsetContours at he; split_ifs at he
  · exact (Finset.mem_product.mp he).1
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
theorem contourMean_eq (hbig : ∀ i, 16 * (F.blockSide : ℤ) ≤ (F.period F.depth i : ℤ)) (hL : 2 ≤ F.blockSide)
    (hs : ∀ k, 2 ≤ F.extent k) {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth} {y : F.Cell} {i : Fin 4}
    {z₀ z₁ : Fin 4 → ℤ} (h₀ : z₀ ∈ centredCube F.blockSide) (h₁ : z₁ ∈ centredCube F.blockSide)
    (hb₀ : b y = siteAtOffset y z₀) (hb₁ : b (y + unitStep F.top i) = siteAtOffset (y + unitStep F.top i) z₁)
    {M₀ M₁ : Finset OffsetBox} (hM₀ : ∀ q ∈ M₀, BoxInWindow F.blockSide q) (hM₁ : ∀ q ∈ M₁, BoxInWindow F.blockSide q)
    (hB₀ : excludedBoxes J₀ h y = M₀.image (boxAtOffset y))
    (hB₁ : excludedBoxes J₀ h (y + unitStep F.top i) = M₁.image (boxAtOffset (y + unitStep F.top i)))
    {c₀ c₁ : Prop} (hc₀ : IsCrowded J₀ h y ↔ c₀) (hc₁ : IsCrowded J₀ h (y + unitStep F.top i) ↔ c₁)
    (X : F.GaugeField F.depth) :
    contourMean J₀ h b X (y, i) = (1 / ((usedOffsetContours c₀ c₁ F.blockSide M₀ M₁ z₀ z₁ i).card : ℝ)) •
      ∑ e ∈ usedOffsetContours c₀ c₁ F.blockSide M₀ M₁ z₀ z₁ i,
        ((pathHolonomy X (siteAtOffset y z₀) (contourSteps F.blockSide z₀ z₁ e.1 e.2 i) : UnitQuaternion) : ℍ[ℝ]) := by
  have hf : (allContours F).filter (fun e => IsGoodContour J₀ h b (y, i) e.1 e.2) =
      (centredCube F.blockSide ×ˢ Finset.univ).filter (IsGoodOffsetContour F.blockSide M₀ M₁ z₀ z₁ i) := by
    refine Finset.filter_congr fun e hem => ?_
    have he : e.1 ∈ centredCube F.blockSide := (Finset.mem_product.mp hem).1
    simp only [IsGoodContour, IsGoodOffsetContour]
    rw [contourPath_eq_contourSteps hs h₀ h₁ he hb₀ hb₁ e.2, hb₀, hB₀, hB₁]
    refine pathSites_iff_of_allAlong y (contourSteps_inSlab h₀ h₁ he e.2 i) (@fun p hp => ?_)
    have hw : OffsetWindow F.blockSide p ∧ OffsetWindow F.blockSide (p - Pi.single i (F.blockSide : ℤ)) := by
      constructor <;> intro k
      all_goals
        have h := hp k
        by_cases hk : k = i <;> simp [slabLower, slabUpper, hk] at h ⊢ <;> omega
    simp only [Finset.forall_mem_union, Finset.forall_mem_image]
    refine and_congr (forall_congr' fun q => forall_congr' fun hq =>
      not_congr (BlockLocality.siteAtOffset_mem_boxAtOffset_iff hbig hL y hw.1 (hM₀ q hq))) ?_
    have hsh : (siteAtOffset y p : F.Site F.depth) =
        siteAtOffset (y + unitStep F.top i) (p - Pi.single i (F.blockSide : ℤ)) := by
      rw [BlockLocality.siteAtOffset_add_unitStep, sub_add_cancel]
    rw [hsh]
    exact forall_congr' fun q => forall_congr' fun hq =>
      not_congr (BlockLocality.siteAtOffset_mem_boxAtOffset_iff hbig hL _ hw.2 (hM₁ q hq))
  have hu : usedContours J₀ h b (y, i) = usedOffsetContours c₀ c₁ F.blockSide M₀ M₁ z₀ z₁ i := by
    simp only [usedContours, usedOffsetContours, hf, hc₀, hc₁] <;> rfl
  unfold contourMean; refine hu.symm ▸ congrArg _ (Finset.sum_congr rfl fun e he => ?_)
  have := mem_centredCube_of_mem_usedOffsetContours _ _ _ _ _ _ _ _ he
  simp only []; rw [contourPath_eq_contourSteps hs h₀ h₁ this hb₀ hb₁ e.2, hb₀]
-- Fine Level
variable {ℓ : StepParameters} {n n' : ℕ} [NeZero n] [NeZero n']
theorem fineLevelField_eq_of_agree {W : TorusField (n * ℓ.side)} {W' : TorusField (n' * ℓ.side)} {y : (stepBlockFrame ℓ.side n).Cell}
    {y' : (stepBlockFrame ℓ.side n').Cell} {m : ℕ}
    (h : FieldsAgreeNear W W' (cellCentreOnTorus ℓ.side y) (cellCentreOnTorus ℓ.side y') m) (u : Fin 4 → ℤ) (i : Fin 4)
    (h1 : OffsetInBox m u) (h2 : OffsetInBox m (u + Pi.single i 1)) :
    fineLevelField ℓ n W (siteAtOffset y u) i = fineLevelField ℓ n' W' (siteAtOffset y' u) i := by
  have e : ∀ {k : ℕ} [NeZero k] (y₁ : (stepBlockFrame ℓ.side k).Cell),
      toTorusSite (k * ℓ.side) (siteAtOffset y₁ u : (stepBlockFrame ℓ.side k).Site 0) = cellCentreOnTorus ℓ.side y₁ + siteOfInt u := by
    exact @fun k _ y₁ => TopLevelSites.toTorusSite_add_siteOfCoords (F := stepBlockFrame ℓ.side k)
      (j := 0) (N := k * ℓ.side) (fun i => stepBlockFrame_period_zero i) (cellCentre 0 y₁) u
  have := h (u, i) ⟨h1, h2⟩
  show W (toTorusSite _ (siteAtOffset y u : (stepBlockFrame ℓ.side n).Site 0)) i =
    W' (toTorusSite _ (siteAtOffset y' u : (stepBlockFrame ℓ.side n').Site 0)) i
  rwa [e, e]
end ContourOffsets
namespace TorusLumps
open BlockAverages LumpContours TorusFields TorusContours ContourOffsets
open BlockLocality (paddedBoxes NearbyLumpBoxes BoxInWindow)
theorem bondKernelLocality : BondKernelLocality := by
  intro ℓ hfit n n' _ _ h16 h16' W W' y y' hag
  have hLam := hfit.depth_lt; have hL : 2 ^ 16 ≤ ℓ.side := hfit.L_ge
  have hL2 : 2 ≤ ℓ.side := by omega
  have hbig := BlockLocality.period_ge_stepBlockFrame ℓ.side n h16
  have hbig' := BlockLocality.period_ge_stepBlockFrame ℓ.side n' h16'
  have same (u : (stepBlockFrame ℓ.side n).Cell) (u' : (stepBlockFrame ℓ.side n').Cell)
      (h : FieldsAgreeNear W W' (cellCentreOnTorus ℓ.side u) (cellCentreOnTorus ℓ.side u') (3 * ℓ.side)) :=
    BlockLocality.sameNearbyLumps_of_agree hfit h16 h16' (fineLevelField ℓ n W) (fineLevelField ℓ n' W') u u'
      (levelSites (stepBlockFrame ℓ.side n) 0) (levelSites (stepBlockFrame ℓ.side n') 0)
      (fun _ _ => iff_of_true (mem_levelSites_of_period _) (mem_levelSites_of_period _))
      (fun a i h1 h2 => fineLevelField_eq_of_agree h a i h1 h2)
  obtain ⟨Q₀, hQ₀, e₀, e₀'⟩ := same y y' hag; refine ⟨?_, ?_⟩
  · exact BlockLocality.blockDataIsLocal ℓ hfit n n' h16 h16' (fineLevelField ℓ n W) (fineLevelField ℓ n' W') y y'
      (fun a i h1 h2 => fineLevelField_eq_of_agree hag a i h1 h2) _ _
      (fun _ _ => iff_of_true (mem_levelSites_of_period _) (mem_levelSites_of_period _))
  · intro i b b' z₀ z₁ h₀ h₁ hb₀ hb₀' hb₁ hb₁' hag'
    obtain ⟨Q₁, hQ₁, e₁, e₁'⟩ := same (y + BlockAverages.unitStep (stepBlockFrame ℓ.side n).top i)
      (y' + BlockAverages.unitStep (stepBlockFrame ℓ.side n').top i) hag'
    let M₀ := paddedBoxes ℓ.side ℓ.baseDepth Q₀; let M₁ := paddedBoxes ℓ.side ℓ.baseDepth Q₁
    have hM₀ : M₀ = paddedBoxes ℓ.side ℓ.baseDepth Q₀ := rfl
    have hM₁ : M₁ = paddedBoxes ℓ.side ℓ.baseDepth Q₁ := rfl
    obtain ⟨c₀, -, r₀⟩ := BlockLocality.excludedBoxes_of_lumpBoxes (F := stepBlockFrame ℓ.side n) hbig hL hLam hQ₀ hM₀ e₀
    obtain ⟨c₀', -, r₀'⟩ := BlockLocality.excludedBoxes_of_lumpBoxes (F := stepBlockFrame ℓ.side n') hbig' hL hLam hQ₀ hM₀ e₀'
    obtain ⟨c₁, -, r₁⟩ := BlockLocality.excludedBoxes_of_lumpBoxes (F := stepBlockFrame ℓ.side n) hbig hL hLam hQ₁ hM₁ e₁
    obtain ⟨c₁', -, r₁'⟩ := BlockLocality.excludedBoxes_of_lumpBoxes (F := stepBlockFrame ℓ.side n') hbig' hL hLam hQ₁ hM₁ e₁'
    have hw {Q M : Finset OffsetBox} : NearbyLumpBoxes ℓ.side Q → M = paddedBoxes ℓ.side ℓ.baseDepth Q →
        ∀ q ∈ (if ℓ.baseDepth ≤ Q.card then ∅ else M), BoxInWindow ℓ.side q := fun hQ hM q hq => by
      split_ifs at hq
      · simp at hq
      · exact BlockLocality.padded_inWindow hQ hM hq
    refine (contourMean_eq (F := stepBlockFrame ℓ.side n) hbig hL2
      (fun _ => show 2 ≤ n by omega) h₀ h₁ hb₀ hb₁ (hw hQ₀ hM₀) (hw hQ₁ hM₁) r₀ r₁ c₀ c₁ _).trans
      (Eq.trans ?_ (contourMean_eq (F := stepBlockFrame ℓ.side n') hbig' hL2
        (fun _ => show 2 ≤ n' by omega) h₀ h₁ hb₀' hb₁' (hw hQ₀ hM₀) (hw hQ₁ hM₁)
        r₀' r₁' c₀' c₁' _).symm)
    refine congrArg _ (Finset.sum_congr rfl fun e he => ?_)
    exact congrArg Subtype.val (BlockLocality.pathHolonomy_congr (F := stepBlockFrame ℓ.side n) (F' := stepBlockFrame ℓ.side n')
      (OffsetInBox (2 * ℓ.side)) _ _ y y'
      (fun u k h1 h2 => fineLevelField_eq_of_agree hag u k
        (fun j => (h1 j).trans (by omega)) (fun j => (h2 j).trans (by omega))) _ z₀
      (contourSteps_inBox h₀ h₁ (mem_centredCube_of_mem_usedOffsetContours _ _ _ _ _ _ _ _ he) e.2 i))
end TorusLumps
end YangMills.Construction
end
