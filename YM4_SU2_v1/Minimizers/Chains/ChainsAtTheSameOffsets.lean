import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
import YangMills.Minimizers.Chains.SliceNormAgainstTheForm
open YangMills.Construction.TwistedTops (translateSite chartTranslate)
open scoped Quaternion
namespace YangMills.Construction.BlockAverages.SameOffsets
open LatticePaths LatticeFractionalIntegration
variable {F F' : BlockFrame} {j : ℕ}
-- Sites
noncomputable def siteAtOffset (Y : F.Cell) (j : ℕ) (p : Lattice4) : F.Site j := cellCentre j Y + siteOfCoords j p
noncomputable def scaleOffset (L : ℕ) (p : Lattice4) : Lattice4 := fun i => (L : ℤ) * p i
theorem siteAtOffset_add (Y : F.Cell) (j : ℕ) (p a : Lattice4) :
    siteAtOffset Y j (p + a) = siteAtOffset Y j p + siteOfCoords j a := by
  simp only [siteAtOffset, siteOfCoords_add, add_assoc]
theorem siteAtOffset_add_unitStep (Y : F.Cell) (j : ℕ) (p : Lattice4) (i : Fin 4) :
    siteAtOffset Y j p + unitStep j i = siteAtOffset Y j (p + basisVector i) := by
  rw [siteAtOffset_add, unitStep_eq]
theorem refineSite_siteAtOffset (hj : j + 1 ≤ F.top) (Y : F.Cell) (p : Lattice4) :
    refineSite (siteAtOffset Y (j + 1) p) = siteAtOffset Y j (scaleOffset F.blockSide p) := by
  simp only [siteAtOffset]
  rw [refineSite_add j hj, LocalQuarticNorms.refineSite_cellCentre j hj]; rfl
def IsSmallOffset (F : BlockFrame) (j : ℕ) (p : Lattice4) : Prop := ∀ i, |p i| < 32 * (F.blockSide : ℤ) ^ (F.top - j)
theorem valMinAbs_siteOfCoords (hamb : IsAdmissibleAmbient F) {p : Lattice4} (hp : IsSmallOffset F j p) (i : Fin 4) :
    ((siteOfCoords (F := F) j p) i).valMinAbs = p i := valMinAbs_of_level_offset hamb j i (hp i)
theorem translateSite_small_offset (hamb : IsAdmissibleAmbient F) (Y : F.Cell) (Y' : F'.Cell)
    {p : Lattice4} (hp : IsSmallOffset F j p) : translateSite Y Y' (siteAtOffset Y j p) = siteAtOffset Y' j p := by
  unfold translateSite siteAtOffset; congr 2
  funext i; simpa only [add_sub_cancel_left] using valMinAbs_siteOfCoords hamb hp i
theorem siteAtOffset_inj_of_small (hamb : IsAdmissibleAmbient F) (Y : F.Cell) {p q : Lattice4}
    (hp : IsSmallOffset F j p) (hq : IsSmallOffset F j q) (h : siteAtOffset Y j p = siteAtOffset Y j q) : p = q := by
  funext i; rw [← valMinAbs_siteOfCoords hamb hp i, add_left_cancel h, valMinAbs_siteOfCoords hamb hq i]
def IsNearCells (Y : F.Cell) (D : Finset F.Cell) : Prop :=
  ∀ y ∈ D, ∃ a : Lattice4, (∀ i, |a i| ≤ 1) ∧ y = Y + siteOfCoords F.top a
def IsRegionOffset (Y : F.Cell) (D : Finset F.Cell) (j : ℕ) (p : Lattice4) : Prop :=
  siteAtOffset Y j p ∈ sitesOfCells D j ∧ IsSmallOffset F j p
/-- A site in the central or a neighbouring block has displacement at most
twice the side length, with room for another step before reaching the cut. -/
theorem offset_bound_of_cube {K : ℕ} {a g : Lattice4} (ha : ∀ i, |a i| ≤ 1) (hg : g ∈ centredCube K) (i : Fin 4) :
    |(scaleOffset K a + g) i| ≤ 2 * (K : ℤ) := by
  have hi := centredCube_mem_abs.mp hg i
  simp only [Pi.add_apply, scaleOffset]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg K), two_mul]
  exact add_le_add (mul_le_of_le_one_right (Int.natCast_nonneg K) (ha i)) (by omega)

theorem abs_offset_le_of_region (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hj : j ≤ F.top)
    {Y : F.Cell} {D : Finset F.Cell} (hD : IsNearCells Y D) {p : Lattice4} (hp : IsRegionOffset Y D j p)
    (i : Fin 4) : |p i| ≤ 2 * (F.blockSide : ℤ) ^ (F.top - j) := by
  obtain ⟨y, hy, g, hg, e⟩ := mem_sitesOfCells.1 hp.1
  obtain ⟨a, ha, rfl⟩ := hD y hy
  let q : Lattice4 := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * a i) + g
  have bound (k) : |q k| ≤ 2 * (F.blockSide : ℤ) ^ (F.top - j) := by
    simpa only [q, Pi.add_apply, scaleOffset, Nat.cast_pow] using offset_bound_of_cube ha hg k
  have hq : IsSmallOffset F j q := fun k =>
    (bound k).trans_lt (mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by exact_mod_cast hodd.pos) _))
  rw [cellCentre_add j hj, add_assoc, ← siteOfCoords_add] at e
  simpa only [siteAtOffset_inj_of_small hamb Y hp.2 hq e] using bound i
-- Holonomy
theorem allAlong_of_translate {P : Lattice4 → Prop} (v₀ : Lattice4) : ∀ (l : List PathStep) (u : Lattice4),
    AllAlong (fun v => P (v₀ + v)) u l → AllAlong P (v₀ + u) l := fun l u h => by
  rw [add_comm]; refine allAlong_mono (fun x hx => ?_) (allAlong_add (w := v₀) h)
  simpa only [add_comm v₀, sub_add_cancel] using hx
theorem allAlong_and {P Q : Lattice4 → Prop} : ∀ (l : List PathStep) (u : Lattice4), AllAlong P u l →
    AllAlong Q u l → AllAlong (fun v => P v ∧ Q v) u l := fun l => by
  induction l with
  | nil => intro u h1 h2; exact ⟨h1, h2⟩
  | cons st r ih =>
    exact @fun u h1 h2 => ⟨⟨h1.1, h2.1⟩, ih _ h1.2 h2.2⟩
/-- Lift a plaquette into a region using its corner membership and a bound on each
coordinate change. The two directions need not be distinct when the margin is two. -/
theorem allAlong_plaquette_offset {P : Lattice4 → Prop} {D : Finset F.Cell}
    {Y : F.Cell} {q : Lattice4} {μ ν : Fin 4} {r : ℤ}
    (hc : plaquetteCorners (siteAtOffset Y 0 q, μ, ν) ⊆ sitesOfCells D 0) (hr : 1 ≤ r) (hs : μ = ν → 2 ≤ r)
    (h : ∀ v : Lattice4, siteAtOffset Y 0 (q + v) ∈ sitesOfCells D 0 → (∀ i, |v i| ≤ r) → P (q + v)) :
    AllAlong P q [(μ, true), (ν, true), (μ, false), (ν, false)] := by
  have bound : AllAlong (fun v : Lattice4 => ∀ i, |v i| ≤ r) 0
      [(μ, true), (ν, true), (μ, false), (ν, false)] := by
    have single (k i : Fin 4) : |basisVector k i| ≤ r := by
      simp only [basisVector, Pi.single_apply]
      split <;> norm_num <;> omega
    refine ChartCoordinates.allAlong_plaquette_iff.2 ⟨fun i => by simp; omega, single μ, single ν, fun i => ?_⟩
    simp only [Pi.add_apply, basisVector, Pi.single_apply]; split_ifs with hμ hν
    · exact (by norm_num : |(1 : ℤ) + 1| ≤ 2).trans (hs (hμ.symm.trans hν))
    all_goals norm_num <;> omega
  have vertices := allAlong_and _ _ (ChartCoordinates.allAlong_plaquette_of_corners hc) bound
  have lift := allAlong_of_translate (P := P) q _ 0
    (allAlong_mono (fun v hv => h v (by rw [siteAtOffset_add]; exact hv.1) hv.2) vertices)
  rwa [add_zero] at lift

theorem pathHolonomy_eq_of_agree {X : F.GaugeField j} {X' : F'.GaugeField j} {Y : F.Cell} {Y' : F'.Cell}
    {P : Lattice4 → Prop}
    (H : ∀ p i, P p → P (p + basisVector i) → X (siteAtOffset Y j p) i = X' (siteAtOffset Y' j p) i) :
    ∀ (l : List PathStep) (v : Lattice4), AllAlong P v l →
      pathHolonomy X (siteAtOffset Y j v) l = pathHolonomy X' (siteAtOffset Y' j v) l := ChartCoordinates.pathHolonomy_congr_of_offset_edges X X' (cellCentre j Y) (cellCentre j Y') H
variable {Y : F.Cell} {Y' : F'.Cell} {D : Finset F.Cell}
-- Means
def AgreeOnRegion (Y : F.Cell) (Y' : F'.Cell) (D : Finset F.Cell) (j : ℕ) (X : F.GaugeField j)
    (X' : F'.GaugeField j) : Prop := ∀ p i, IsRegionOffset Y D j p → IsRegionOffset Y D j
    (p + basisVector i) → X (siteAtOffset Y j p) i = X' (siteAtOffset Y' j p) i
theorem pathHolonomy_refineSite_eq (hL : F'.blockSide = F.blockSide) (hj : j + 1 ≤ F.top) (hj' : j + 1 ≤ F'.top)
    {X : F.GaugeField j} {X' : F'.GaugeField j} (h : AgreeOnRegion Y Y' D j X X') {q : Lattice4} {l : List PathStep}
    (hp : AllAlong (fun v => IsRegionOffset Y D j (scaleOffset F.blockSide q + v)) 0 l) : pathHolonomy X
    (refineSite (siteAtOffset Y (j + 1) q)) l = pathHolonomy X' (refineSite (siteAtOffset Y' (j + 1) q)) l := by
  rw [refineSite_siteAtOffset hj, refineSite_siteAtOffset hj', hL]
  have h1 := allAlong_of_translate (P := IsRegionOffset Y D j) (scaleOffset F.blockSide q) l 0 hp
  rw [add_zero] at h1; exact pathHolonomy_eq_of_agree h l _ h1
theorem isSmallOffset_scaleOffset_add (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hj : j + 1 ≤ F.top) (hD : IsNearCells Y D) {q : Lattice4} (hq : IsRegionOffset Y D (j + 1) q)
    {v : Lattice4} (hv : ∀ i, |v i| ≤ 2 * (F.blockSide : ℤ)) :
    IsSmallOffset F j (scaleOffset F.blockSide q + v) := fun i => by
  have h1 := abs_offset_le_of_region hamb hodd hj hD hq i
  have h2 := hv i
  have hL1 : (1 : ℤ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have e : (F.blockSide : ℤ) ^ (F.top - j) = (F.blockSide : ℤ) * (F.blockSide : ℤ) ^ (F.top - (j + 1)) := by
    rw [show F.top - j = (F.top - (j + 1)) + 1 by omega, pow_succ']
  set K : ℤ := (F.blockSide : ℤ) ^ (F.top - (j + 1)) with hK
  have hK1 : 1 ≤ K := one_le_pow₀ hL1
  rw [e]; simp only [Pi.add_apply, scaleOffset]; refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (F.blockSide : ℤ))]; nlinarith
theorem allAlong_axisPath_region (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    (hD : IsNearCells Y D) {q : Lattice4} (hq : IsRegionOffset Y D (j + 1) q) {h : Lattice4}
    (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    AllAlong (fun v => IsRegionOffset Y D j (scaleOffset F.blockSide q + v)) 0 (axisPath h π) := by
  have h1 := ChartCoordinates.allAlong_axisPath hodd hj hq.1 hh π
  have h2 := allAlong_axisPath_in_centredCube hh π
  refine allAlong_mono (fun v hv => ⟨?_, isSmallOffset_scaleOffset_add hamb hodd hj hD hq
    (fun i => by have := centredCube_mem_abs.mp hv.2 i; omega)⟩) (allAlong_and _ _ h1 h2)
  rw [siteAtOffset_add, ← refineSite_siteAtOffset hj]; exact hv.1
theorem allAlong_bondContour_region (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    (hD : IsNearCells Y D) {q : Lattice4} {i : Fin 4} (hq : IsRegionOffset Y D (j + 1) q) (hq' : IsRegionOffset Y D
    (j + 1) (q + basisVector i)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    AllAlong (fun v => IsRegionOffset Y D j (scaleOffset F.blockSide q + v)) 0 (bondContour F.blockSide h π i) := by
  have hc : ((siteAtOffset Y (j + 1) q, i) : F.Site (j + 1) × Fin 4) ∈ innerBonds D (j + 1) :=
    ChartCoordinates.mem_innerBonds hq.1 (by rw [siteAtOffset_add_unitStep]; exact hq'.1)
  have h1 := ChartCoordinates.allAlong_bondContour hodd hj hc hh π
  have h2 := (bondContour_spec π i hodd.pos hh).1
  refine allAlong_mono (fun v hv => ⟨?_, isSmallOffset_scaleOffset_add hamb hodd hj hD hq
    (fun μ => by
      have := BlockLines.natAbs_of_twoBlockHull hodd.pos hv.2 μ; rw [abs_le]
      omega)⟩) (allAlong_and _ _ h1 h2)
  rw [siteAtOffset_add, ← refineSite_siteAtOffset hj]; exact hv.1
theorem balancingGauge_eq_of_agree (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hL : F'.blockSide = F.blockSide) (hj : j + 1 ≤ F.top) (hj' : j + 1 ≤ F'.top) (hD : IsNearCells Y D)
    {X R : F.GaugeField j} {X' R' : F'.GaugeField j} (hX : AgreeOnRegion Y Y' D j X X')
    (hR : AgreeOnRegion Y Y' D j R R') {q : Lattice4} (hq : IsRegionOffset Y D (j + 1) q) :
    balancingGauge X R (siteAtOffset Y (j + 1) q) = balancingGauge X' R' (siteAtOffset Y' (j + 1) q) := by
  unfold balancingGauge; apply congrArg (fun q => (polarUnit q)⁻¹)
  unfold relativePathAverage; rw [hL]
  apply congrArg ((1 / (24 * (F.blockSide : ℝ) ^ 4)) • · : ℍ[ℝ] → ℍ[ℝ])
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun π _ => ?_
  have hp := allAlong_axisPath_region hamb hodd hj hD hq hh π
  rw [pathHolonomy_refineSite_eq hL hj hj' hX hp, pathHolonomy_refineSite_eq hL hj hj' hR hp]
theorem contourAverage_eq_of_agree (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hL : F'.blockSide =
    F.blockSide) (hj : j + 1 ≤ F.top) (hj' : j + 1 ≤ F'.top) (hD : IsNearCells Y D) {X : F.GaugeField j}
    {X' : F'.GaugeField j} (hX : AgreeOnRegion Y Y' D j X X') {q : Lattice4} {i : Fin 4} (hq : IsRegionOffset Y D
    (j + 1) q) (hq' : IsRegionOffset Y D (j + 1) (q + basisVector i)) : contourAverage X ((siteAtOffset Y (j + 1) q,
    i) : F.Site (j + 1) × Fin 4) = contourAverage X' ((siteAtOffset Y' (j + 1) q, i) : F'.Site (j + 1) × Fin 4) := by
  unfold contourAverage; rw [hL]; congr 1
  refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun π _ => ?_
  simp only
  rw [pathHolonomy_refineSite_eq hL hj hj' hX (allAlong_bondContour_region hamb hodd hj hD hq hq' hh π)]
-- Fields
theorem chartField_agree (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hL : F'.blockSide = F.blockSide) (hn : F'.top = F.top) (hD : IsNearCells Y D) (R : F.FieldChain)
    (R' : F'.FieldChain) (U' : ChainChart F') (hR : ∀ j, j < F.top → AgreeOnRegion Y Y' D j (R j) (R' j)) :
    ∀ j, j < F.top → AgreeOnRegion Y Y' D j (chartField R (chartTranslate Y Y' U') j)
      (chartField R' U' j) := fun j => by
  induction j with
  | zero =>
    intro h0 p i hp hp'; simp only [chartField, chartTranslate]
    rw [translateSite_small_offset hamb Y Y' hp.2, hR 0 h0 p i hp hp']
  | succ j ih =>
    intro hj p i hp hp'; have hj2 := hj.le
    have hj3 : j + 1 ≤ F'.top := by omega
    have hX := ih (by omega); have hRj := hR j (by omega)
    simp only [chartField, referenceDefect, gaugedContourAverage]
    rw [hR (j + 1) hj p i hp hp', contourAverage_eq_of_agree hamb hodd hL hj2 hj3 hD hRj hp hp',
      siteAtOffset_add_unitStep, siteAtOffset_add_unitStep,
      balancingGauge_eq_of_agree hamb hodd hL hj2 hj3 hD hX hRj hp,
      balancingGauge_eq_of_agree hamb hodd hL hj2 hj3 hD hX hRj hp',
      contourAverage_eq_of_agree hamb hodd hL hj2 hj3 hD hX hp hp']
    simp only [chartTranslate, translateSite_small_offset hamb Y Y' hp.2]
theorem chartGauge_eq_of_agree (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (hL : F'.blockSide = F.blockSide) (hn : F'.top = F.top) (hD : IsNearCells Y D) (R : F.FieldChain)
    (R' : F'.FieldChain) (U' : ChainChart F') (hR : ∀ j, j < F.top → AgreeOnRegion Y Y' D j (R j) (R' j))
    {j : ℕ} (hj : j < F.top) {q : Lattice4} (hq : IsRegionOffset Y D (j + 1) q) :
    chartGauge R (chartTranslate Y Y' U') (j + 1) (siteAtOffset Y (j + 1) q) =
      chartGauge R' U' (j + 1) (siteAtOffset Y' (j + 1) q) :=
  balancingGauge_eq_of_agree hamb hodd hL (by omega) (by omega) hD
    (chartField_agree hamb hodd hL hn hD R R' U' hR j hj) (hR j hj) hq
theorem isInnerOffset_of_region (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hD : IsNearCells Y D)
    {r : ℕ} (hr : 102 ≤ r) {j : ℕ} (hj : j ≤ F.top) {p : Lattice4} (hp : IsRegionOffset Y D j p) :
    IsInnerOffset F.blockSide F.top r j p := fun i => by
  have h1 := abs_offset_le_of_region hamb hodd hj hD hp i
  have hL1 : (0 : ℤ) < F.blockSide := by exact_mod_cast hodd.pos
  have e : (F.blockSide : ℤ) ^ F.top = (F.blockSide : ℤ) ^ j * (F.blockSide : ℤ) ^ (F.top - j) := by
    rw [← pow_add]; congr 1; omega
  have hj0 : (0 : ℤ) < (F.blockSide : ℤ) ^ j := by positivity
  have hk0 : (0 : ℤ) < (F.blockSide : ℤ) ^ F.top := by positivity
  suffices h2 : (F.blockSide : ℤ) ^ j * |p i| ≤ 2 * (F.blockSide : ℤ) ^ F.top by nlinarith
  · rw [e]; nlinarith
end YangMills.Construction.BlockAverages.SameOffsets
