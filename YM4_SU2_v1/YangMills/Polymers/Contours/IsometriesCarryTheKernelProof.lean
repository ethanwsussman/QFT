import YangMills.Polymers.Chains.ComplexContours
import YangMills.Polymers.Defects.CarriedSitesAndPaths
import YangMills.Polymers.Contours.OffsetsOfAContour
open scoped Classical
noncomputable section
namespace YangMills.Construction.TranslationKernel
open scoped Quaternion
open BlockAverages LumpContours TorusContours TorusFields TorusLumps StepCosts BaseTranslations
private def cubic (g : TorusIsometry) : CubicSymmetry := ⟨g.axisPerm, g.axisSign, g.offset⟩
-- The signed-axis identities are independent of the side and period.
private theorem cubic_symmetry (g : TorusIsometry) :
    (cubic g).IsSymmetry (stepBlockFrame 1 1) := ⟨g.axisSign_unit, fun _ _ => rfl⟩
def linearPart (g : TorusIsometry) (z : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => g.axisSign i * z (g.axisPerm i)
theorem linearPart_add (g : TorusIsometry) (a b : Fin 4 → ℤ) :
    linearPart g (a + b) = linearPart g a + linearPart g b := funext fun i => by
  simp [linearPart, mul_add]
private def linearEquiv (g : TorusIsometry) : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) where
  toFun := linearPart g
  invFun := SymmetryTransport.linearPart (SymmetryTransport.symmInv (cubic g))
  left_inv := SymmetryTransport.linearPart_symmInv (cubic_symmetry g)
  right_inv z := by
    have h := SymmetryTransport.linearPart_symmInv (SymmetryTransport.symmInv_isSymmetry (cubic_symmetry g)) z
    rwa [SymmetryTransport.symmInv_symmInv (cubic_symmetry g)] at h
theorem linearPart_mem_centredCube (g : TorusIsometry) {M : ℕ} {z : Fin 4 → ℤ} (hz : z ∈ centredCube M) :
    linearPart g z ∈ centredCube M := SymmetryTransport.linearPart_mem_centredCube (cubic_symmetry g) hz
private theorem image_cube (g : TorusIsometry) {α β : Type} [DecidableEq α] [DecidableEq β]
    (a : (Fin 4 → ℤ) → α) (b : (Fin 4 → ℤ) → β) (e : α → β) (h : ∀ z, e (a z) = b (linearPart g z)) (M : ℕ) :
    ((centredCube M).image a).image e = (centredCube M).image b := by
  have perm : (centredCube M).image (linearPart g) = centredCube M :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ hz => linearPart_mem_centredCube g hz)
      (Finset.card_image_of_injective _ (linearEquiv g).injective).ge
  conv_rhs => rw [← perm]
  rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun z _ => h z
variable {F : BlockFrame} {j m : ℕ}
def siteMap (g : TorusIsometry) (u : Fin 4 → ℤ) (x : F.Site j) : F.Site j :=
  siteOfCoords j (linearPart g (siteCoords x) + u)
variable [periodNonzero : ∀ j i, NeZero (F.period j i)]
theorem siteOfCoords_congr (hp : ∀ i, F.period j i = m) {a b : Fin 4 → ℤ} (h : ∀ i, (a i : ZMod m) = (b i : ZMod m)) :
    (siteOfCoords j a : F.Site j) = siteOfCoords j b := funext fun i => by
  simp only [siteOfCoords]; rw [hp i]; exact h i
theorem siteMap_siteOfCoords (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u z : Fin 4 → ℤ) :
    (siteMap g u (siteOfCoords j z : F.Site j) : F.Site j) = siteOfCoords j (linearPart g z + u) := by
  refine siteOfCoords_congr hp fun i => ?_; simp only [linearPart, Pi.add_apply]; push_cast
  simp only [siteCoords, siteOfCoords, FrameTorusAction.intCast_cast_intCast (hp (g.axisPerm i))]
theorem siteMap_add (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u d : Fin 4 → ℤ) (x : F.Site j) :
    (siteMap g u (x + siteOfCoords j d) : F.Site j) = siteMap g u x + siteOfCoords j (linearPart g d) := by
  conv_lhs => rw [← BlockAverages.siteOfCoords_siteCoords x, ← TorusContours.siteOfCoords_add, siteMap_siteOfCoords hp,
    linearPart_add]
  rw [siteMap, ← TorusContours.siteOfCoords_add]; congr 1; abel
theorem toTorusSite_siteMap (g : TorusIsometry) (u : Fin 4 → ℤ) (hp : ∀ i, F.period j i = m) (x : F.Site j) :
    (toTorusSite m (siteMap g u x : F.Site j) : TorusSite m) =
      TorusIsometry.mapSite ⟨g.axisPerm, g.axisSign, u, g.axisSign_unit⟩ (toTorusSite m x) := by
  rw [siteMap, FrameTorusAction.toTorusSite_siteOfCoords hp]
  funext k; simp [siteOfInt, linearPart, TorusIsometry.mapSite, toTorusSite]
theorem siteMap_injective (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u : Fin 4 → ℤ) :
    Function.Injective (siteMap g u : F.Site j → F.Site j) := fun ⦃x⦄ ⦃x'⦄ h => by
  letI : NeZero m := hp 0 ▸ periodNonzero j 0
  have hcast := congrArg (toTorusSite m) h; rw [toTorusSite_siteMap g u hp, toTorusSite_siteMap g u hp] at hcast
  let g' : TorusIsometry := ⟨g.axisPerm, g.axisSign, u, g.axisSign_unit⟩
  exact TopLevelSites.toTorusSite_injective hp ((g'.siteEquiv (n := m)).injective hcast)
def siteMapEquiv (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u : Fin 4 → ℤ) : F.Site j ≃ F.Site j :=
  Equiv.ofBijective (siteMap g u) (Finite.injective_iff_bijective.mp (siteMap_injective hp g u))
def mapPathStep (g : TorusIsometry) (st : PathStep) : PathStep :=
  (g.imageAxis st.1, if g.axisSign (g.imageAxis st.1) = 1 then st.2 else !st.2)
theorem siteMap_add_stepDisplacement (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u : Fin 4 → ℤ)
    (x : F.Site j) (st : PathStep) :
    (siteMap g u (x + stepDisplacement j st) : F.Site j) = siteMap g u x + stepDisplacement j (mapPathStep g st) := by
  rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, siteMap_add hp,
    ChartCoordinates.stepDisplacement_eq_siteOfCoords]
  exact congrArg (fun z => siteMap g u x + siteOfCoords j z)
    (SymmetryTransport.linearPart_stepDisplacement (cubic_symmetry g) st)
def FieldTransported (g : TorusIsometry) (u : Fin 4 → ℤ) (X X' : F.GaugeField j) : Prop :=
  ∀ x k, if g.axisSign (g.imageAxis k) = 1 then X' (siteMap g u x) (g.imageAxis k) = X x k
    else (X' (siteMap g u x - BlockAverages.unitStep j (g.imageAxis k)) (g.imageAxis k))⁻¹ = X x k
theorem linkValue_mapPathStep (hp : ∀ i, F.period j i = m) {g : TorusIsometry} {u : Fin 4 → ℤ}
    {X X' : F.GaugeField j} (h : FieldTransported g u X X') (x : F.Site j) (st : PathStep) :
    linkValue X' (siteMap g u x) (mapPathStep g st) = linkValue X x st := by
  obtain ⟨k, f⟩ := st
  have forward (z : F.Site j) : linkValue X' (siteMap g u z) (mapPathStep g (k, true)) = X z k := by
    by_cases hs : g.axisSign (g.imageAxis k) = 1 <;>
      simpa [linkValue, mapPathStep, hs] using h z k
  cases f
  · let z := x - BlockAverages.unitStep j k
    have flip : mapPathStep g (k, false) = ((mapPathStep g (k, true)).1, !(mapPathStep g (k, true)).2) := by
      by_cases hs : g.axisSign (g.imageAxis k) = 1 <;> simp [mapPathStep, hs]
    have rev := GaugeFixing.linkValue_reverse X' (siteMap g u z) (mapPathStep g (k, true))
    have hz : z + stepDisplacement j (k, true) = x := by simp [z, stepDisplacement]
    rwa [← siteMap_add_stepDisplacement hp, hz, forward, ← flip] at rev
  · exact forward x
theorem pathHolonomy_map (hp : ∀ i, F.period j i = m) {g : TorusIsometry} {u : Fin 4 → ℤ}
    {X X' : F.GaugeField j} (h : FieldTransported g u X X') (x : F.Site j) (l : List PathStep) :
    pathHolonomy X' (siteMap g u x) (l.map (mapPathStep g)) = pathHolonomy X x l := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih =>
    simp only [List.map_cons, pathHolonomy]
    rw [linkValue_mapPathStep hp h, ← siteMap_add_stepDisplacement hp, ih]
theorem pathSites_map (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u : Fin 4 → ℤ) (x : F.Site j)
    (l : List PathStep) : pathSites (siteMap g u x) (l.map (mapPathStep g)) = (pathSites x l).map (siteMap g u) := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih => simp only [List.map_cons, pathSites]; rw [← siteMap_add_stepDisplacement hp, ih]
theorem axisPath_map (g : TorusIsometry) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) :
    (axisPath h π).map (mapPathStep g) = axisPath (linearPart g h) (π.trans g.axisPerm.symm) :=
  SymmetryTransport.map_axisPath (cubic_symmetry g) h π
-- Geometry
def imageBoxLower (g : TorusIsometry) (u lo hi : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => if g.axisSign i = 1 then lo (g.axisPerm i) + u i else - hi (g.axisPerm i) + u i
def imageBoxUpper (g : TorusIsometry) (u lo hi : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => if g.axisSign i = 1 then hi (g.axisPerm i) + u i else - lo (g.axisPerm i) + u i
theorem image_boxSites (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u lo hi : Fin 4 → ℤ) :
    (boxSites j lo hi : Finset (F.Site j)).image (siteMap g u) =
      boxSites j (imageBoxLower g u lo hi) (imageBoxUpper g u lo hi) := by
  let e := (linearEquiv g).trans (Equiv.addRight u)
  rw [boxSites, boxSites, Finset.image_image]; ext x
  simp only [Finset.mem_image, Function.comp_apply, Fintype.mem_piFinset, Finset.mem_Icc]
  refine e.exists_congr fun z => and_congr ?_ ?_
  · rw [g.axisPerm.surjective.forall]; refine forall_congr' fun i => ?_
    rcases g.axisSign_unit i with hs | hs <;>
      norm_num [imageBoxLower, imageBoxUpper, show e z = linearPart g z + u from rfl, linearPart, hs] <;> omega
  · exact iff_of_eq (congrArg (· = x) (siteMap_siteOfCoords hp g u z))
section Lumps
variable {L : ℕ}
theorem offsetFromCentre_neg (hL : 0 < L) (hodd : Odd L) (c : ℤ) :
    offsetFromCentre L (-c) = - offsetFromCentre L c := by
  obtain ⟨h1, h2⟩ := offsetFromCentre_spec hL hodd c
  have e : -c = -(c - offsetFromCentre L c) + -offsetFromCentre L c := by ring
  exact e.symm ▸ offsetFromCentre_add_of_dvd hL hodd _ _ ((dvd_neg).mpr h1) (by rwa [abs_neg])
def stripEnd (g : LumpGrid L) (c : ℤ) : ℤ := c - offsetFromCentre L c + g.upper (offsetFromCentre L c)
theorem stripStart_neg (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (c : ℤ) : stripStart g (-c) = - stripEnd g c := by
  unfold stripStart stripEnd; obtain ⟨_, h2⟩ := offsetFromCentre_spec hL hodd c
  rw [offsetFromCentre_neg hL hodd, g.lower_neg _ h2]; ring
theorem stripEnd_neg (hL : 0 < L) (hodd : Odd L) (g : LumpGrid L) (c : ℤ) : stripEnd g (-c) = - stripStart g c := by
  have h := stripStart_neg hL hodd g (-c)
  rw [neg_neg] at h; exact (neg_eq_iff_eq_neg.mp h.symm)
theorem lumpOf_siteMap (hL : 0 < L) (hodd : Odd L) (hp : ∀ i, F.period j i = m) (hm : (L : ℤ) ∣ m)
    (G : TorusIsometry) (u : Fin 4 → ℤ) (hu : ∀ i, (L : ℤ) ∣ u i) (g : LumpGrid L) (x : F.Site j) :
    lumpOf g (siteMap G u x : F.Site j) = (lumpOf g x).image (siteMap G u) := by
  have hd (i) : (L : ℤ) ∣ F.period j i := by rwa [hp i]
  change lumpOf g (siteOfCoords j (linearPart G (siteCoords x) + u) : F.Site j) =
    (boxSites j (fun i => stripStart g (siteCoords x i)) (fun i => stripEnd g (siteCoords x i))).image (siteMap G u)
  rw [add_comm _ u, BlockLocality.lumpOf_shifted g u _ hu hd, image_boxSites hp]
  have endpoint (i) (f f' : ℤ → ℤ) (reflect : ∀ c : ℤ, f (-c) = -f' c) : u i + f (linearPart G (siteCoords x) i) =
        if G.axisSign i = 1 then f (siteCoords x (G.axisPerm i)) + u i
        else -f' (siteCoords x (G.axisPerm i)) + u i := by
    rw [add_comm, linearPart]; rcases G.axisSign_unit i with hs | hs
    · rw [if_pos hs, hs, one_mul]
    · rw [if_neg (by omega : G.axisSign i ≠ 1), hs, neg_one_mul, reflect]
  congr 1
  · exact funext fun i => endpoint i _ _ (stripStart_neg hL hodd g)
  · exact funext fun i => endpoint i _ _ (stripEnd_neg hL hodd g)
end Lumps
section Paths
omit [∀ j i, NeZero (F.period j i)]
theorem reversePath_append (l l' : List PathStep) : reversePath (l ++ l') = reversePath l' ++ reversePath l := by
  simp [reversePath]
theorem reversePath_reversePath (l : List PathStep) : reversePath (reversePath l) = l := by
  simp [reversePath, List.map_reverse, Function.comp_def]
theorem reversePath_map (g : TorusIsometry) (l : List PathStep) : (reversePath l).map (mapPathStep g) =
    reversePath (l.map (mapPathStep g)) := SymmetryTransport.map_reversePath (g := cubic g) l
theorem mem_pathSites_reversePath (x : F.Site j) (l : List PathStep) (z : F.Site j) :
    z ∈ pathSites (x + GaugeFixing.pathDisplacement j l) (reversePath l) ↔ z ∈ pathSites x l := by
  refine ⟨BondContours.mem_pathSites_of_mem_reversePath l x z, fun hz => ?_⟩
  apply BondContours.mem_pathSites_of_mem_reversePath
  rwa [reversePath_reversePath, GaugeFixing.pathDisplacement_reversePath, add_neg_cancel_right]
end Paths
section Contour
variable {m₀ m₁ : ℕ}
def fineOffset (L : ℕ) (g : TorusIsometry) : Fin 4 → ℤ := fun i => (L : ℤ) * g.offset i
abbrev fineMap (g : TorusIsometry) (x : F.Site F.depth) : F.Site F.depth := siteMap g (fineOffset F.blockSide g) x
abbrev coarseMap (g : TorusIsometry) (y : F.Cell) : F.Cell := siteMap g g.offset y
theorem fineMap_cellCentre (hp₀ : ∀ i, F.period F.depth i = m₀) (g : TorusIsometry) (y : F.Cell) :
    fineMap g (cellCentre F.depth y : F.Site F.depth) = cellCentre F.depth (coarseMap g y) := by
  rw [cellCentre_eq, fineMap, siteMap_siteOfCoords hp₀, coarseMap, siteMap, cellCentre_siteOfCoords]
  congr 1; funext i
  simp only [linearPart, fineOffset, Pi.add_apply]; ring
theorem fineMap_siteAtOffset (hp₀ : ∀ i, F.period F.depth i = m₀) (g : TorusIsometry) (y : F.Cell) (z : Fin 4 → ℤ) :
    fineMap g (siteAtOffset y z : F.Site F.depth) = siteAtOffset (coarseMap g y) (linearPart g z) := by
  unfold siteAtOffset; rw [fineMap, siteMap_add hp₀, ← fineMap, fineMap_cellCentre hp₀]
def imageBases (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry) (b : F.Cell → F.Site F.depth) :
    F.Cell → F.Site F.depth := fun y => fineMap g (b ((siteMapEquiv hp₁ g g.offset).symm y))
theorem imageBases_coarseMap (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry)
    (b : F.Cell → F.Site F.depth) (y : F.Cell) : imageBases hp₁ g b (coarseMap g y) = fineMap g (b y) := by
  have : (siteMapEquiv hp₁ g g.offset).symm (coarseMap g y) = y := (siteMapEquiv hp₁ g g.offset).symm_apply_apply y
  rw [imageBases, this]
/-- The path argument only needs the displacements, independently of how bases were selected. -/
def OffsetsTransported (g : TorusIsometry) (b : F.Cell → F.Site F.depth) : Prop := ∀ y ξ, ξ ∈ centredCube F.blockSide →
    linearPart g (minimalOffset (b y) (cellCentre F.depth y + siteOfCoords F.depth ξ)) =
      minimalOffset (fineMap g (b y)) (cellCentre F.depth (coarseMap g y) + siteOfCoords F.depth (linearPart g ξ))
theorem offsetsTransported_of_bases (hp₀ : ∀ i, F.period F.depth i = m₀) (g : TorusIsometry)
    {b : F.Cell → F.Site F.depth} (hb : ∀ y, ∃ z ∈ centredCube F.blockSide, b y = siteAtOffset y z)
    (hs : ∀ i, 2 ≤ F.extent i) : OffsetsTransported g b := fun y ξ hξ => by
  obtain ⟨z, hz, hx⟩ := hb y
  have hoff (y : F.Cell) {u v : Fin 4 → ℤ} (hu : u ∈ centredCube F.blockSide) (hv : v ∈ centredCube F.blockSide) :
      minimalOffset (siteAtOffset y u) (cellCentre F.depth y + siteOfCoords F.depth v) = v - u :=
    BlockAverages.centeredOffsets_after_translation hs (cellCentre F.depth y) hu hv
  rw [hx, fineMap_siteAtOffset hp₀, hoff y hz hξ,
    hoff _ (linearPart_mem_centredCube g hz) (linearPart_mem_centredCube g hξ)]
  exact funext fun i => mul_sub (g.axisSign i) _ _
def imageBond (g : TorusIsometry) (c : F.Cell × Fin 4) : F.Cell × Fin 4 :=
  (if g.axisSign (g.imageAxis c.2) = 1 then coarseMap g c.1
    else coarseMap g c.1 - BlockAverages.unitStep F.top (g.imageAxis c.2), g.imageAxis c.2)
theorem imageBond_of_pos (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry) (c : F.Cell × Fin 4)
    (hs : g.axisSign (g.imageAxis c.2) = 1) : (imageBond g c).1 = coarseMap g c.1 ∧ (imageBond g c).1 +
    BlockAverages.unitStep F.top (imageBond g c).2 = coarseMap g (c.1 + BlockAverages.unitStep F.top c.2) := by
  refine ⟨by simp [imageBond, hs], ?_⟩
  simpa [imageBond, coarseMap, mapPathStep, stepDisplacement, hs] using
    (siteMap_add_stepDisplacement hp₁ g g.offset c.1 (c.2, true)).symm
theorem imageBond_of_neg (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry) (c : F.Cell × Fin 4) (hs : g.axisSign
    (g.imageAxis c.2) = -1) : (imageBond g c).1 = coarseMap g (c.1 + BlockAverages.unitStep F.top c.2) ∧
    (imageBond g c).1 + BlockAverages.unitStep F.top (imageBond g c).2 = coarseMap g c.1 := by
  have hne : g.axisSign (g.imageAxis c.2) ≠ 1 := by rw [hs]; omega
  refine ⟨?_, by simp [imageBond, hne]⟩
  simpa [imageBond, coarseMap, mapPathStep, stepDisplacement, hne, sub_eq_add_neg] using
    (siteMap_add_stepDisplacement hp₁ g g.offset c.1 (c.2, true)).symm
variable (hp₀ : ∀ i, F.period F.depth i = m₀) (hp₁ : ∀ i, F.period F.top i = m₁)
include hp₁ in
theorem contourPath_map (g : TorusIsometry) {b : F.Cell → F.Site F.depth}
    (hb : OffsetsTransported g b) (c : F.Cell × Fin 4)
    {ξ : Fin 4 → ℤ} (hξ : ξ ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    (contourPath b c ξ π).map (mapPathStep g) =
      (if g.axisSign (g.imageAxis c.2) = 1 then id else reversePath)
        (contourPath (imageBases hp₁ g b) (imageBond g c) (linearPart g ξ) (π.trans g.axisPerm.symm)) := by
  unfold contourPath
  rw [List.map_append, List.map_append, reversePath_map, axisPath_map, axisPath_map, hb c.1 ξ hξ,
    hb (c.1 + BlockAverages.unitStep F.top c.2) ξ hξ, List.map_replicate]
  rcases g.axisSign_unit (g.imageAxis c.2) with hs | hs
  · obtain ⟨h1, h2⟩ := imageBond_of_pos hp₁ g c hs
    rw [if_pos hs, h2, h1, imageBases_coarseMap, imageBases_coarseMap]; simp [mapPathStep, hs, imageBond]
  · obtain ⟨h1, h2⟩ := imageBond_of_neg hp₁ g c hs
    have hne : g.axisSign (g.imageAxis c.2) ≠ 1 := by omega
    rw [if_neg hne, h2, h1, imageBases_coarseMap,
      imageBases_coarseMap, reversePath_append, reversePath_append, reversePath_reversePath, List.append_assoc]
    simp [mapPathStep, hne, imageBond, reversePath]
end Contour
section ContourMeans
variable {m₀ m₁ : ℕ} (hp₀ : ∀ i, F.period F.depth i = m₀) (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry)
abbrev fineEquiv : F.Site F.depth ≃ F.Site F.depth := siteMapEquiv hp₀ g (fineOffset F.blockSide g)
abbrev coarseEquiv : F.Cell ≃ F.Cell := siteMapEquiv hp₁ g g.offset
include hp₀ in
theorem image_sitesBelow (y : F.Cell) :
    (sitesBelow F.depth y).image (fineEquiv hp₀ g) = sitesBelow F.depth (coarseMap g y) := by
  have cube (v : F.Cell) : sitesBelow F.depth v = (centredCube F.blockSide).image (siteAtOffset v) := by
    ext x; simp only [TorusContours.mem_sitesBelow_iff, Finset.mem_image, eq_comm]
  rw [cube, cube]; exact image_cube g _ _ (fineEquiv hp₀ g) (fineMap_siteAtOffset hp₀ g y) _
include hp₁ in
theorem image_cellBall (y : F.Cell) (r : ℕ) : (LumpContours.cellBall y r).image (coarseEquiv hp₁ g) =
    LumpContours.cellBall (coarseMap g y) r := image_cube g _ _ _ (fun h => siteMap_add hp₁ g g.offset h y) _
include hp₀ in
theorem image_cutBelow (S : Finset F.Cell) :
    (cutBelow F.depth S).image (fineEquiv hp₀ g) = cutBelow F.depth (S.image (coarseEquiv hp₁ g)) := by
  unfold cutBelow; rw [Finset.image_biUnion, Finset.biUnion_image]
  exact Finset.biUnion_congr rfl fun y _ => image_sitesBelow hp₀ g y
include hp₁ in
theorem nearbyLumps_image (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) : nearbyLumps (h.image
    (Finset.image (fineEquiv hp₀ g))) (coarseMap g y) = (nearbyLumps h y).image (Finset.image (fineEquiv hp₀ g)) := by
  unfold nearbyLumps; rw [Finset.filter_image]; congr 1
  refine Finset.filter_congr fun l _ => ?_; rw [← image_cellBall hp₁ g y 2, ← image_cutBelow hp₀ hp₁ g]
  exact Finset.image_subset_image_iff (fineEquiv hp₀ g).injective
include hp₁ in
theorem isCrowded_image_iff (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) :
    IsCrowded J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (coarseMap g y) ↔ IsCrowded J₀ h y := by
  unfold IsCrowded
  rw [nearbyLumps_image hp₀ hp₁, Finset.card_image_of_injective _ (Finset.image_injective (fineEquiv hp₀ g).injective)]
include hp₀ in
theorem image_thicken (k : ℕ) (l : Finset (F.Site F.depth)) :
    (thicken k l).image (fineEquiv hp₀ g) = thicken k (l.image (fineEquiv hp₀ g)) := by
  unfold thicken; rw [Finset.image_biUnion, Finset.biUnion_image]
  refine Finset.biUnion_congr rfl fun w _ => image_cube g _ _ _ (fun h => ?_) _
  exact siteMap_add hp₀ g (fineOffset F.blockSide g) h w
include hp₁ in
theorem excludedBoxes_image (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) :
    excludedBoxes J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (coarseMap g y) =
      (excludedBoxes J₀ h y).image (Finset.image (fineEquiv hp₀ g)) := by
  simp only [excludedBoxes, isCrowded_image_iff hp₀ hp₁, nearbyLumps_image hp₀ hp₁]; split_ifs
  · simp
  rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun l _ => (image_thicken hp₀ g _ l).symm
theorem siteMap_ne_iff (hp : ∀ i, F.period j i = m) (u : Fin 4 → ℤ) (x b : F.Site j) :
    (∀ i, (siteMap g u x : F.Site j) i ≠ (siteMap g u b : F.Site j) i) ↔ ∀ q, x q ≠ b q := by
  rw [g.axisPerm.surjective.forall (p := fun q => x q ≠ b q)]; refine forall_congr' fun i => not_congr ?_
  have cast (k) (a b : ℤ) : (a : ZMod (F.period j k)) = (b : ZMod (F.period j k)) ↔
      (a : ZMod m) = (b : ZMod m) := by rw [hp k]
  have eq := cast (g.axisPerm i) (siteCoords x (g.axisPerm i)) (siteCoords b (g.axisPerm i))
  rw [intCast_siteCoords, intCast_siteCoords] at eq
  simp only [siteMap, siteOfCoords]; rw [cast i, eq]
  rcases g.axisSign_unit i with hs | hs <;> simp [linearPart, hs]
include hp₀ hp₁ in
theorem mem_baseSitesAt_image_iff (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (y : F.Cell) (z : F.Site F.depth) :
    fineMap g z ∈ baseSitesAt J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (coarseMap g y) ↔
      z ∈ baseSitesAt J₀ h y := by
  simp only [baseSitesAt, nearbyLumps_image hp₀ hp₁, isCrowded_image_iff hp₀ hp₁, Finset.image_eq_empty]
  split_ifs
  · rw [Finset.mem_singleton, Finset.mem_singleton, ← fineMap_cellCentre hp₀]
    exact (siteMap_injective hp₀ g _).eq_iff
  rw [excludedBoxes_image hp₀ hp₁, ← image_sitesBelow hp₀ g y]; simp only [Finset.mem_filter]
  refine and_congr (fineEquiv hp₀ g).injective.mem_finset_image ?_; simp only [Finset.forall_mem_image]
  exact forall_congr' fun B => forall_congr' fun _ => forall_congr' fun x =>
    forall_congr' fun _ => siteMap_ne_iff g hp₀ _ x z
include hp₀ hp₁ in
theorem isBaseChoice_image_iff (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth) :
    IsBaseChoice J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (imageBases hp₁ g b) ↔ IsBaseChoice J₀ h b := by
  rw [TorusLumps.isBaseChoice_iff_membership, TorusLumps.isBaseChoice_iff_membership,
    (coarseEquiv hp₁ g).surjective.forall (p := fun y =>
      imageBases hp₁ g b y ∈ baseSitesAt J₀ (h.image (Finset.image (fineEquiv hp₀ g))) y)]
  refine forall_congr' fun y => ?_
  change imageBases hp₁ g b (coarseMap g y) ∈ baseSitesAt _ _ (coarseMap g y) ↔ _
  rw [imageBases_coarseMap]; exact mem_baseSitesAt_image_iff hp₀ hp₁ g _ _ _ _
def contourImage (g : TorusIsometry) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) : (Fin 4 → ℤ) × Equiv.Perm (Fin 4) :=
  (linearPart g e.1, e.2.trans g.axisPerm.symm)
theorem contourImage_injective : Function.Injective (contourImage g) := by
  rintro ⟨a, π⟩ ⟨a', π'⟩ h; simp only [contourImage, Prod.mk.injEq] at h
  refine Prod.ext ((linearEquiv g).injective h.1) ?_
  exact Equiv.ext fun k => g.axisPerm.symm.injective (congrArg (fun p : Equiv.Perm (Fin 4) => p k) h.2)
include hp₀ hp₁
theorem mem_pathSites_image_iff {b : F.Cell → F.Site F.depth} (hb : OffsetsTransported g b) (c : F.Cell × Fin 4)
    {ξ : Fin 4 → ℤ} (hξ : ξ ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) (z : F.Site F.depth) :
    fineEquiv hp₀ g z ∈ pathSites (imageBases hp₁ g b (imageBond g c).1) (contourPath (imageBases hp₁ g b)
    (imageBond g c) (linearPart g ξ) (π.trans g.axisPerm.symm)) ↔ z ∈ pathSites (b c.1) (contourPath b c ξ π) := by
  rcases g.axisSign_unit (g.imageAxis c.2) with hs | hs
  · have hpath := contourPath_map hp₁ g hb c hξ π; rw [if_pos hs, id_eq] at hpath
    rw [← hpath, (imageBond_of_pos hp₁ g c hs).1, imageBases_coarseMap, pathSites_map hp₀]
    exact List.mem_map_of_injective (fineEquiv hp₀ g).injective
  · have hend := pathEndpoint_contourPath (imageBases hp₁ g b) (imageBond g c) (linearPart g ξ)
      (π.trans g.axisPerm.symm)
    rw [(imageBond_of_neg hp₁ g c hs).2, imageBases_coarseMap] at hend
    have h1 := pathSites_map hp₀ g (fineOffset F.blockSide g) (b c.1) (contourPath b c ξ π)
    rw [contourPath_map hp₁ g hb c hξ π, if_neg (by omega : g.axisSign (g.imageAxis c.2) ≠ 1)] at h1
    change pathSites (fineMap g (b c.1)) _ = _ at h1; rw [← hend] at h1
    rw [← mem_pathSites_reversePath, h1]; exact List.mem_map_of_injective (fineEquiv hp₀ g).injective
theorem usedContours_image (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) {b : F.Cell → F.Site F.depth}
    (hb : OffsetsTransported g b) (c : F.Cell × Fin 4) : usedContours J₀ (h.image (Finset.image (fineEquiv hp₀ g)))
    (imageBases hp₁ g b) (imageBond g c) = (usedContours J₀ h b c).image (contourImage g) := by
  have hall : (allContours F).image (contourImage g) = allContours F :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ he =>
      Finset.mem_product.mpr ⟨linearPart_mem_centredCube g (Finset.mem_product.mp he).1, Finset.mem_univ _⟩)
      (by rw [Finset.card_image_of_injective _ (contourImage_injective g)])
  have ends {α : Type} (f : F.Cell → α) (op : α → α → α) (comm : ∀ x y, op x y = op y x) :
      op (f (imageBond g c).1) (f ((imageBond g c).1 + BlockAverages.unitStep F.top (imageBond g c).2)) =
        op (f (coarseMap g c.1)) (f (coarseMap g (c.1 + BlockAverages.unitStep F.top c.2))) := by
    rcases g.axisSign_unit (g.imageAxis c.2) with hs | hs
    · obtain ⟨h1, h2⟩ := imageBond_of_pos hp₁ g c hs; rw [h2, h1]
    · obtain ⟨h1, h2⟩ := imageBond_of_neg hp₁ g c hs; rw [h2, h1, comm]
  have hf : ((allContours F).filter fun e => IsGoodContour J₀ (h.image (Finset.image (fineEquiv hp₀ g)))
        (imageBases hp₁ g b) (imageBond g c) e.1 e.2) =
      ((allContours F).filter fun e => IsGoodContour J₀ h b c e.1 e.2).image (contourImage g) := by
    conv_lhs => rw [← hall, Finset.filter_image]
    refine congrArg (Finset.image (contourImage g)) (Finset.filter_congr ?_)
    rintro ⟨ξ, π⟩ he; have hξ : ξ ∈ centredCube F.blockSide := (Finset.mem_product.mp he).1
    simp only [contourImage, IsGoodContour]
    rw [ends (excludedBoxes J₀ (h.image (Finset.image (fineEquiv hp₀ g)))) (· ∪ ·) Finset.union_comm, excludedBoxes_image hp₀ hp₁,
      excludedBoxes_image hp₀ hp₁, ← Finset.image_union, (fineEquiv hp₀ g).surjective.forall]
    simp only [mem_pathSites_image_iff hp₀ hp₁ g hb c hξ π, Finset.forall_mem_image,
      (fineEquiv hp₀ g).injective.mem_finset_image]
  simp only [usedContours, hf, Finset.image_eq_empty, ← or_assoc,
    ends (IsCrowded J₀ (h.image (Finset.image (fineEquiv hp₀ g)))) Or (fun _ _ => propext or_comm), isCrowded_image_iff hp₀ hp₁]
  split_ifs <;> simp [hall]
variable (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) {X X' : F.GaugeField F.depth}
theorem contourMean_image_of_pos (hX : FieldTransported g (fineOffset F.blockSide g) X X')
    {b : F.Cell → F.Site F.depth} (hb : OffsetsTransported g b) (c : F.Cell × Fin 4) (hs : g.axisSign (g.imageAxis c.2) = 1) :
    contourMean J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (imageBases hp₁ g b) X' (imageBond g c) =
      contourMean J₀ h b X c := by
  unfold contourMean
  rw [usedContours_image hp₀ hp₁ g J₀ h hb c, Finset.card_image_of_injective _ (contourImage_injective g),
    Finset.sum_image fun _ _ _ _ e => contourImage_injective g e]
  congr 1; refine Finset.sum_congr rfl fun e he => ?_
  have hξ : e.1 ∈ centredCube F.blockSide := (Finset.mem_product.mp (usedContours_subset_allContours J₀ h b c he)).1
  simp only [contourImage]
  have hpath := contourPath_map hp₁ g hb c hξ e.2; rw [if_pos hs, id_eq] at hpath
  rw [← hpath, (imageBond_of_pos hp₁ g c hs).1, imageBases_coarseMap]
  exact congrArg (fun q : UnitQuaternion => (q : ℍ[ℝ])) (pathHolonomy_map hp₀ hX _ _)
theorem contourMean_image_of_neg (hX : FieldTransported g (fineOffset F.blockSide g) X X')
    {b : F.Cell → F.Site F.depth} (hb : OffsetsTransported g b) (c : F.Cell × Fin 4) (hs : g.axisSign (g.imageAxis c.2) = -1) :
    contourMean J₀ (h.image (Finset.image (fineEquiv hp₀ g))) (imageBases hp₁ g b) X' (imageBond g c) =
      star (contourMean J₀ h b X c) := by
  unfold contourMean
  rw [usedContours_image hp₀ hp₁ g J₀ h hb c, Finset.card_image_of_injective _ (contourImage_injective g),
    Finset.sum_image fun _ _ _ _ e => contourImage_injective g e, quaternion_star_real_smul, star_sum]
  congr 1; refine Finset.sum_congr rfl fun e he => ?_
  have hξ : e.1 ∈ centredCube F.blockSide := (Finset.mem_product.mp (usedContours_subset_allContours J₀ h b c he)).1
  have hend := pathEndpoint_contourPath (imageBases hp₁ g b) (imageBond g c) (linearPart g e.1)
    (e.2.trans g.axisPerm.symm)
  rw [(imageBond_of_neg hp₁ g c hs).2] at hend; replace hend := hend.trans (imageBases_coarseMap hp₁ g b c.1)
  have h1 := pathHolonomy_map hp₀ hX (b c.1) (contourPath b c e.1 e.2)
  rw [contourPath_map hp₁ g hb c hξ e.2, if_neg (by omega : g.axisSign (g.imageAxis c.2) ≠ 1)] at h1
  change pathHolonomy X' (fineMap g (b c.1)) _ = _ at h1
  rw [← hend, GaugeFixing.pathHolonomy_reversePath] at h1
  simp only [contourImage]; rw [← coe_inv_unitQuaternion, ← h1, inv_inv]
end ContourMeans
-- Evaluation Maps
theorem toTorusSite_sub_unitStep (hp : ∀ i, F.period j i = m) (a : F.Site j) (d : Fin 4) : (toTorusSite m
    (a - BlockAverages.unitStep j d : F.Site j) : TorusSite m) = toTorusSite m a - TorusFields.unitStep m d := by
  have h := FrameTorusAction.toTorusSite_add (F := F) (j := j) hp
    (a - BlockAverages.unitStep j d) (BlockAverages.unitStep j d)
  rw [sub_add_cancel, FrameTorusAction.toTorusSite_unitStep hp] at h; exact eq_sub_of_add_eq h.symm
theorem fieldTransported_of_transports (hp : ∀ i, F.period j i = m) (g : TorusIsometry) (u : Fin 4 → ℤ)
    {W W' : TorusField m} (h : TorusIsometry.Transports ⟨g.axisPerm, g.axisSign, u, g.axisSign_unit⟩ W W') :
    FieldTransported g u (readAtLevel F j W) (readAtLevel F j W') := fun x k => by
  have h1 := h (toTorusSite m x) k
  by_cases hs : g.axisSign (g.imageAxis k) = 1
  · have hs' : g.axisSign (g.axisPerm.symm k) = 1 := hs
    rw [if_pos hs]; simp only [if_pos hs'] at h1
    show W' (toTorusSite m (siteMap g u x : F.Site j)) (g.imageAxis k) = W (toTorusSite m x) k
    simpa only [toTorusSite_siteMap g u hp] using! h1
  · have hs' : ¬ g.axisSign (g.axisPerm.symm k) = 1 := hs
    rw [if_neg hs]; simp only [if_neg hs'] at h1
    show (W' (toTorusSite m (siteMap g u x - BlockAverages.unitStep j (g.imageAxis k) : F.Site j))
      (g.imageAxis k))⁻¹ = W (toTorusSite m x) k
    simpa only [toTorusSite_sub_unitStep hp, toTorusSite_siteMap g u hp] using! h1
section Hot
variable {L n : ℕ} [NeZero L] [NeZero n]
theorem hotLumps_image (hLodd : Odd L) (grid : LumpGrid L) (s : ℝ) (g : TorusIsometry)
    {W W' : TorusField (n * L)} (h : (g.scaledLift L).Transports W W') :
    hotLumps grid s (levelSites (stepBlockFrame L n) 0) (readAtLevel (stepBlockFrame L n) 0 W') =
      (hotLumps grid s (levelSites (stepBlockFrame L n) 0) (readAtLevel (stepBlockFrame L n) 0 W)).image
        (Finset.image (fineEquiv (F := stepBlockFrame L n) (m₀ := n * L) stepBlockFrame_period_zero g)) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hp : ∀ i, (stepBlockFrame L n).period 0 i = n * L := stepBlockFrame_period_zero
  have hm : (L : ℤ) ∣ ((n * L : ℕ) : ℤ) := by push_cast; exact Dvd.intro_left _ rfl
  have hu : ∀ i, (L : ℤ) ∣ fineOffset (stepBlockFrame L n).blockSide g i := fun i => Dvd.intro _ rfl
  have hlump : ∀ c : (stepBlockFrame L n).Site 0, lumpOf grid (siteMap g (fineOffset (stepBlockFrame L n).blockSide g) c :
      (stepBlockFrame L n).Site 0) =
        (lumpOf grid c).image (fineEquiv (F := stepBlockFrame L n) (m₀ := n * L) stepBlockFrame_period_zero g) :=
    fun c => lumpOf_siteMap hL hLodd hp hm g _ hu grid c
  let G := g.scaledLift L
  have hcurv (p : TorusPlaquette (n * L)) : curvature W' (G.mapPlaquette p).1
    (G.mapPlaquette p).2.1 (G.mapPlaquette p).2.2 = curvature W p.1 p.2.1 p.2.2 := by
    have he := plaquetteEnergy_mapPlaquette h p
    rw [plaquetteEnergy_eq_curvature_sq, plaquetteEnergy_eq_curvature_sq] at he
    have hs : ∀ a b : ℝ, a / 2 = b / 2 → a = b := fun a b hab => by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs _ _ he)
  let f := torusSiteInFrame (n := n * L) (stepBlockFrame L n) 0
  have hmap (z : TorusSite (n * L)) : lumpOf grid (f (G.mapSite z)) = (lumpOf grid (f z)).image
        (fineEquiv (F := stepBlockFrame L n) (m₀ := n * L) stepBlockFrame_period_zero g) := by
    rw [← hlump]; apply congrArg (lumpOf grid)
    apply TopLevelSites.toTorusSite_injective hp; unfold f
    rw [toTorusSite_siteMap g _ hp, TopLevelSites.toTorusSite_torusSiteInFrame hp]
    exact congrArg (G.mapSite (n := n * L)) (TopLevelSites.toTorusSite_torusSiteInFrame hp z).symm
  have mem_hotLumps_iff := TopLevelSites.mem_hotLumps_readAtLevel_iff hp (X := levelSites (stepBlockFrame L n) 0)
    (S := Finset.univ) (fun x => iff_of_true (mem_levelSites_of_period x) (Finset.mem_univ _)) grid s
  ext l; rw [mem_hotLumps_iff]
  refine ⟨?_, fun hl => ?_⟩
  · rintro ⟨p', hp', hs, z', hz', rfl⟩
    rw [← image_all_plaquettes G] at hp'; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ((plaquetteVertices_mapPlaquette G p).mem_iff.mpr hz')
    exact Finset.mem_image.mpr ⟨lumpOf grid (f z), (mem_hotLumps_iff W _).mpr
      ⟨p, hp, hs.trans_eq (hcurv p), z, hz, rfl⟩, (hmap z).symm⟩
  · obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨p, hp, hs, z, hz, rfl⟩ := (mem_hotLumps_iff W _).mp hl₀
    refine ⟨G.mapPlaquette p, ?_, hs.trans_eq (hcurv p).symm, G.mapSite z,
      (plaquetteVertices_mapPlaquette G p).mem_iff.mp (List.mem_map.mpr ⟨z, hz, rfl⟩), (hmap z).symm⟩
    rw [← image_all_plaquettes G]; exact Finset.mem_image_of_mem _ hp
end Hot
section Bonds
variable {m₀ m₁ : ℕ} (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry)
include hp₁ in
theorem imageBond_injective : Function.Injective (imageBond g : F.Cell × Fin 4 → F.Cell × Fin 4) := by
  rintro ⟨y, k⟩ ⟨y', k'⟩ h; simp only [imageBond, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h; have hk : k = k' := g.axisPerm.symm.injective h2; subst hk
  have hy : coarseMap g y = coarseMap g y' := by
    by_cases hs : g.axisSign (g.imageAxis k) = 1 <;> simpa [hs] using h1
  rw [siteMap_injective hp₁ g g.offset hy]
end Bonds
-- Main
theorem mem_baseChoices_iff (ℓ : StepParameters) {n : ℕ} [NeZero n] (W : (stepBlockFrame ℓ.side n).GaugeField 0)
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0) :
    b ∈ baseChoices ℓ W ↔ IsBaseChoice ℓ.baseDepth (fineHotLumps ℓ W) b := by
  simp only [baseChoices, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
theorem meanKernel_star_inv (s : ℝ) (q : ℍ[ℝ]) (v : UnitQuaternion) : meanKernel s (star q) v⁻¹ = meanKernel s q v := by
  unfold meanKernel; rw [norm_star, re_star_mul_inv_inv]
/-- The induced permutation of base choices, before restricting to admissible bases. -/
def transportedBases {m₀ m₁ : ℕ} (hp₀ : ∀ i, F.period F.depth i = m₀)
    (hp₁ : ∀ i, F.period F.top i = m₁) (g : TorusIsometry) :
    (F.Cell → F.Site F.depth) ≃ (F.Cell → F.Site F.depth) := Equiv.arrowCongr (coarseEquiv hp₁ g) (fineEquiv hp₀ g)

theorem transportedBases_mem (ℓ : StepParameters) (hfit : ℓ.Admissible) {n : ℕ} [NeZero n]
    (g : TorusIsometry) (W W' : TorusField (n * ℓ.side)) (hW : (g.scaledLift ℓ.side).Transports W W')
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0) :
    transportedBases stepBlockFrame_period_zero stepBlockFrame_period_one g b ∈ baseChoices ℓ (fineLevelField ℓ n W') ↔
      b ∈ baseChoices ℓ (fineLevelField ℓ n W) := by
  have hH : fineHotLumps ℓ (fineLevelField ℓ n W') = (fineHotLumps ℓ (fineLevelField ℓ n W)).image
    (Finset.image (fineEquiv stepBlockFrame_period_zero g)) := hotLumps_image hfit.L_odd ℓ.grid ℓ.threshold g hW
  refine (mem_baseChoices_iff ℓ _ _).trans (Iff.trans ?_ (mem_baseChoices_iff ℓ _ _).symm)
  rw [hH]; exact isBaseChoice_image_iff stepBlockFrame_period_zero stepBlockFrame_period_one g _ _ _

/-- A function of the contour mean and coarse link transports on each admissible bond whenever
it is unchanged by simultaneous quaternionic conjugation and inversion. -/
theorem bondObservable_transported {α : Type*} (ℓ : StepParameters) (hfit : ℓ.Admissible)
    (n : ℕ) [NeZero n] (hn : ℓ.n₀ ≤ n) (g : TorusIsometry) (W W' : TorusField (n * ℓ.side))
    (V V' : TorusField n) (hW : (g.scaledLift ℓ.side).Transports W W') (hV : g.Transports V V')
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (hb : b ∈ baseChoices ℓ (fineLevelField ℓ n W)) (c : (stepBlockFrame ℓ.side n).Cell × Fin 4)
    (f : ℍ[ℝ] → UnitQuaternion → α) (hinv : ∀ q v, f (star q) v⁻¹ = f q v) :
    f (contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W'))
      (imageBases stepBlockFrame_period_one g b) (fineLevelField ℓ n W') (imageBond g c))
      (coarseLevelField ℓ n V' (imageBond g c).1 (imageBond g c).2) =
    f (contourMean ℓ.baseDepth (fineHotLumps ℓ (fineLevelField ℓ n W)) b (fineLevelField ℓ n W) c)
      (coarseLevelField ℓ n V c.1 c.2) := by
  have hp₀ : ∀ i, (stepBlockFrame ℓ.side n).period (stepBlockFrame ℓ.side n).depth i = n * ℓ.side :=
    stepBlockFrame_period_zero
  have hp₁ : ∀ i, (stepBlockFrame ℓ.side n).period (stepBlockFrame ℓ.side n).top i = n := stepBlockFrame_period_one
  have hL1 : 1 ≤ (stepBlockFrame ℓ.side n).blockSide := Nat.pos_of_ne_zero (NeZero.ne ℓ.side)
  have hn2 : 2 ≤ n := (by decide : 2 ≤ 4096).trans (hfit.n₀_ge.trans hn)
  set X := fineLevelField ℓ n W with hXd
  set X' := fineLevelField ℓ n W' with hXd'
  set U := coarseLevelField ℓ n V with hUd
  set U' := coarseLevelField ℓ n V' with hUd'
  have hX : FieldTransported g (fineOffset (stepBlockFrame ℓ.side n).blockSide g) X X' :=
    fieldTransported_of_transports stepBlockFrame_period_zero g _ hW
  have hU : FieldTransported g g.offset U U' := fieldTransported_of_transports stepBlockFrame_period_one g _ hV
  have hH : fineHotLumps ℓ X' = (fineHotLumps ℓ X).image (Finset.image (fineEquiv hp₀ g)) :=
    hotLumps_image hfit.L_odd ℓ.grid ℓ.threshold g hW
  have hb' : IsBaseChoice ℓ.baseDepth (fineHotLumps ℓ X) b := (mem_baseChoices_iff ℓ X b).mp hb
  have hrep : ∀ y, ∃ z ∈ centredCube (stepBlockFrame ℓ.side n).blockSide, b y = siteAtOffset y z :=
    fun y => exists_centredCube_of_isBaseChoice hL1 hb' y
  have hoff := offsetsTransported_of_bases hp₀ g hrep (fun _ => hn2)
  rw [hH]; have hu := hU c.1 c.2
  rcases g.axisSign_unit (g.imageAxis c.2) with hs | hs
  · have he := contourMean_image_of_pos hp₀ hp₁ g ℓ.baseDepth (fineHotLumps ℓ X) hX hoff c hs
    rw [if_pos hs] at hu
    exact congrArg₂ f he (show U' (imageBond g c).1 (imageBond g c).2 = U c.1 c.2 by
      simpa only [imageBond, hs, if_true] using! hu)
  · have he := contourMean_image_of_neg hp₀ hp₁ g ℓ.baseDepth (fineHotLumps ℓ X) hX hoff c hs
    have hne : g.axisSign (g.imageAxis c.2) ≠ 1 := by rw [hs]; omega
    rw [if_neg hne] at hu
    have e : U' (imageBond g c).1 (imageBond g c).2 = (U c.1 c.2)⁻¹ := by
      simp only [imageBond, hne, if_false]; rw [← hu, inv_inv]; rfl
    exact (congrArg₂ f he e).trans (hinv _ _)

theorem bondKernelProduct_transported (ℓ : StepParameters) (hfit : ℓ.Admissible) (x : ℝ) (n : ℕ) [NeZero n]
    (hn : ℓ.n₀ ≤ n) (g : TorusIsometry) (W W' : TorusField (n * ℓ.side)) (V V' : TorusField n)
    (hW : (g.scaledLift ℓ.side).Transports W W') (hV : g.Transports V V')
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    (hb : b ∈ baseChoices ℓ (fineLevelField ℓ n W)) :
    (∏ c, bondKernel ℓ x (fineLevelField ℓ n W') (coarseLevelField ℓ n V') (imageBases stepBlockFrame_period_one g b) c) =
      ∏ c, bondKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V) b c := by
  let e := Equiv.ofBijective (imageBond (F := stepBlockFrame ℓ.side n) g)
    (Finite.injective_iff_bijective.mp (imageBond_injective stepBlockFrame_period_one g))
  symm; refine Fintype.prod_equiv e _ _ fun c => ?_
  exact (bondObservable_transported ℓ hfit n hn g W W' V V' hW hV b hb c
    (meanKernel (ℓ.coupling * x)) (meanKernel_star_inv _)).symm

theorem linearPart_translation (v z : Fin 4 → ℤ) : linearPart (translation v) z = z := funext fun i => by
  simp [linearPart, translation]
theorem siteMap_translation (v u : Fin 4 → ℤ) (x : F.Site j) : siteMap (translation v) u x = x + siteOfCoords j u := by
  rw [siteMap, linearPart_translation, TorusContours.siteOfCoords_add, BlockAverages.siteOfCoords_siteCoords]
theorem coarseMap_translation (v : Fin 4 → ℤ) (y : F.Cell) :
    coarseMap (translation v) y = y - siteOfCoords F.top v := by
  rw [coarseMap, siteMap_translation, sub_eq_add_neg, ← TorusContours.siteOfCoords_neg]; rfl
theorem fineMap_translation (v : Fin 4 → ℤ) (x : F.Site F.depth) :
    fineMap (translation v) x = x - siteOfCoords F.depth fun i => (F.blockSide : ℤ) * v i := by
  rw [fineMap, siteMap_translation, sub_eq_add_neg, ← TorusContours.siteOfCoords_neg]
  have e : fineOffset F.blockSide (translation v) = -fun i => (F.blockSide : ℤ) * v i :=
    funext fun i => mul_neg _ _
  rw [e]
theorem imageBases_translation {L n : ℕ} [NeZero L] [NeZero n] (v : Fin 4 → ℤ) (b : BaseChoice L n) :
    imageBases (F := stepBlockFrame L n) stepBlockFrame_period_one (translation v) b = translateBases v b := by
  funext y
  have h := imageBases_coarseMap (F := stepBlockFrame L n) stepBlockFrame_period_one
    (translation v) b (y + siteOfCoords (stepBlockFrame L n).top v)
  rw [coarseMap_translation, add_sub_cancel_right] at h
  exact h.trans (fineMap_translation (F := stepBlockFrame L n) v _)

theorem translationPreservesBaseKernel : TranslationPreservesBaseKernel := by
  intro ℓ hfit x n _ hn v W V b; set g := translation v
  set W' := TorusFields.translate (siteOfInt fun i => (ℓ.side : ℤ) * v i) W
  set V' := TorusFields.translate (siteOfInt v) V
  have hW : (g.scaledLift ℓ.side).Transports W W' := by
    rw [show g = translation v from rfl, scaledLift_translation]; exact translation_transports _ W
  have hV : g.Transports V V' := translation_transports v V
  let e := transportedBases (F := stepBlockFrame ℓ.side n) stepBlockFrame_period_zero stepBlockFrame_period_one g
  have himg (b' : BaseChoice ℓ.side n) : e b' = translateBases v b' := imageBases_translation v b'
  have hm := transportedBases_mem ℓ hfit g W W' hW
  refine ⟨?_, (Finset.card_equiv e fun b' => (hm b').symm).symm, fun hb => ?_⟩
  · rw [← himg b]; exact hm b
  · have hprod := bondKernelProduct_transported ℓ hfit x n hn g W W' V V' hW hV b hb; rwa [← himg b]
end YangMills.Construction.TranslationKernel

namespace YangMills.Construction.IsometryInvariance
open BlockAverages LumpContours TorusContours TorusLumps TorusFields
theorem isometriesPreserveAveragedKernel : TorusLumps.IsometriesPreserveAveragedKernel := by
  intro ℓ hfit x n _ hn g W W' V V' hW hV
  let e := TranslationKernel.transportedBases (F := stepBlockFrame ℓ.side n) stepBlockFrame_period_zero stepBlockFrame_period_one g
  have hm := TranslationKernel.transportedBases_mem ℓ hfit g W W' hW
  refine congrArg₂ (· * ·) (congrArg (fun k : ℕ => 1 / (k : ℝ)) (Finset.card_equiv e fun b => (hm b).symm).symm) ?_
  refine (Finset.sum_equiv e (fun b => (hm b).symm) fun b hb => ?_).symm
  exact (TranslationKernel.bondKernelProduct_transported ℓ hfit x n hn g W W' V V' hW hV b hb).symm
end YangMills.Construction.IsometryInvariance
end
