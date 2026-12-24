import YangMills.Polymers.Contours.OffsetsOfAContour
import YangMills.Polymers.Defects.CarriedSitesAndPaths
namespace YangMills.Construction.FrameTransfer
open BlockAverages LumpContours
open FrameTorusAction (siteCoords_transferSite transferSite_siteOfCoords transferSite_transferSite
  transferSite_transferSite' transferSite_stepDisplacement transferSite_add transferSite_sub transferSite_unitStep)
/- The terminal step has two period vectors. Everything used to choose bases
   and contours is a function of these vectors, the block side and the level
   difference. Equality of these data transports the entire selection. -/
namespace TwoLevels
abbrev Period := Fin 4 → ℕ
abbrev Site (p : Period) := (i : Fin 4) → ZMod (p i)
def site (p : Period) (z : Fin 4 → ℤ) : Site p := fun i => (z i : ZMod (p i))
def coords {p : Period} (x : Site p) : Fin 4 → ℤ := fun i => ZMod.cast (x i)
def move {p : Period} (q : Period) (x : Site p) : Site q := site q (coords x)

theorem move_self (p : Period) : @move p p = id := by funext x i; simp [move, site, coords]

theorem transport {p q p' q' : Period} {L d L' d' : ℕ} {R : Type} (f : (p q : Period) → ℕ → ℕ → Finset
    (Finset (Site p)) → (Site q → Site p) → Site q × Fin 4 → R) (ep : p = p') (eq : q = q') (eL : L = L')
    (ed : d = d') (h : Finset (Finset (Site p))) (b : Site q → Site p) (c : Site q × Fin 4) : f p' q' L' d' (h.image
    (fun l => l.image (move p'))) (fun y => move p' (b (move q y))) (move q' c.1, c.2) = f p q L d h b c := by
  subst p' q' L' d'; simp only [move_self, Finset.image_id, id_eq, Finset.image_id']

def walk {p : Period} (x : Site p) (l : List PathStep) : List (Site p) :=
  l.scanl (fun y s => y + if s.2 then site p (Pi.single s.1 1) else - site p (Pi.single s.1 1)) x

theorem path_eq_walk {F : BlockFrame} {j : ℕ} (x : F.Site j) (l : List PathStep) : pathSites x l = walk x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [pathSites, ih, walk, walk, List.scanl_cons]; rfl

abbrev Contour := (Fin 4 → ℤ) × Equiv.Perm (Fin 4)
structure Selection where
  valid : Prop
  fallback : Prop
  all : Finset Contour
  allowed : Finset Contour
  route : Contour → List PathStep

open Classical in
noncomputable def decisions (J : ℕ) (p q : Period) (L d : ℕ)
    (h : Finset (Finset (Site p))) (b : Site q → Site p) (c : Site q × Fin 4) : Selection :=
  let center (y : Site q) := site p fun i => (L : ℤ) ^ d * coords y i
  let below (y : Site q) := (centredCube (L ^ d)).image fun r => site p fun i => (L : ℤ) ^ d * coords y i + r i
  let near (y : Site q) := h.filter fun l => l ⊆ ((centredCube (2 * 2 + 1)).image fun r => y + site q r).biUnion below
  let crowded (y : Site q) := J ≤ (near y).card
  let expand (l : Finset (Site p)) := l.biUnion fun x =>
    (centredCube (2 * exclusionRadius L J + 1)).image fun r => x + site p r
  let boxes (y : Site q) := @ite _ (crowded y) (Classical.propDecidable _) ∅ ((near y).image expand)
  let valid := ∀ y, ((near y = ∅ ∨ crowded y) → b y = center y) ∧ (¬ (near y = ∅ ∨ crowded y) → b y ∈ below y ∧
      ∀ B ∈ boxes y, ∀ x ∈ B, ∀ i, x i ≠ b y i)
  let dest := c.1 + site q (Pi.single c.2 1)
  let leg (y : Site q) (e : Contour) := axisPath (fun i => ((center y + site p e.1 - b y) i).valMinAbs) e.2
  let route (e : Contour) := leg c.1 e ++ List.replicate L (c.2, true) ++ reversePath (leg dest e)
  let all : Finset Contour := centredCube L ×ˢ Finset.univ
  let allowed := @Finset.filter Contour (fun e => ∀ x ∈ walk (b c.1) (route e),
    ∀ B ∈ boxes c.1 ∪ boxes dest, x ∉ B) (fun _ => Classical.propDecidable _) all
  ⟨valid, crowded c.1 ∨ crowded dest ∨ allowed = ∅, all, allowed, route⟩

end TwoLevels
open TwoLevels
structure SameScale (F F' : BlockFrame) : Prop where
  blockSide_eq : F.blockSide = F'.blockSide
  extent_eq : F.extent = F'.extent
variable {F F' : BlockFrame}
variable (H : SameScale F F')
include H
theorem SameScale.symm : SameScale F' F := ⟨H.blockSide_eq.symm, H.extent_eq.symm⟩
theorem SameScale.period_top : ∀ k, F.period F.top k = F'.period F'.top k := fun k => by
  simp only [BlockFrame.period, Nat.sub_self, pow_zero, H.extent_eq]
theorem SameScale.period_depth : ∀ k, F.period F.depth k = F'.period F'.depth k := fun k => by
  simp only [BlockFrame.period, GaugeFixing.top_sub_depth, H.extent_eq, H.blockSide_eq]
theorem SameScale.top_sub_depth_eq :
    F.top - F.depth = F'.top - F'.depth := by rw [GaugeFixing.top_sub_depth, GaugeFixing.top_sub_depth]
theorem cellCentre_transferSite (y : F.Cell) : cellCentre F'.depth (transferSite F' F'.top y) =
      transferSite F' F'.depth (cellCentre F.depth y) := by
  unfold cellCentre
  rw [siteCoords_transferSite H.period_top, transferSite_siteOfCoords H.period_depth,
    ← H.blockSide_eq, ← H.top_sub_depth_eq]
theorem enclosingCell_transferSite (x : F.Site F.depth) :
    enclosingCell (transferSite F' F'.depth x) = transferSite F' F'.top (enclosingCell x) := by
  unfold enclosingCell
  rw [siteCoords_transferSite H.period_depth, transferSite_siteOfCoords H.period_top,
    ← H.blockSide_eq, ← H.top_sub_depth_eq]
theorem transferBases_transferBases (b : F.Cell → F.Site F.depth) :
    transferBases F (transferBases F' b) = b := funext fun y => by
  simp only [transferBases, transferSite_transferSite H.period_top, transferSite_transferSite H.period_depth]
theorem isBaseChoice_transfer {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))} {b : F.Cell → F.Site F.depth}
    (hb : IsBaseChoice J₀ h b) : IsBaseChoice J₀ (transferLumps F' F'.depth h) (transferBases F' b) := by
  have e := transport (decisions J₀) (funext H.period_depth) (funext H.period_top)
    H.blockSide_eq H.top_sub_depth_eq h b (0,0)
  exact (congrArg Selection.valid e).mpr hb
theorem usedContours_transfer (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth)))
    (b : F.Cell → F.Site F.depth) (c : F.Cell × Fin 4) : usedContours J₀ (transferLumps F' F'.depth h)
    (transferBases F' b) (transferBond F' F'.top c) = usedContours J₀ h b c := by
  have e := transport (decisions J₀) (funext H.period_depth) (funext H.period_top)
    H.blockSide_eq H.top_sub_depth_eq h b c
  unfold usedContours IsGoodContour
  have eq (K : BlockFrame) (j : ℕ) : @pathSites K j = @walk (K.period j) :=
    funext fun x => funext fun l => path_eq_walk x l
  rw [eq F' F'.depth, eq F F.depth]
  classical
  apply if_congr
  · exact iff_of_eq (congrArg Selection.fallback e)
  · exact congrArg Selection.all e
  · exact congrArg Selection.allowed e
theorem contourMean_transfer (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth)
    (W : F.GaugeField F.depth) (c : F.Cell × Fin 4) : contourMean J₀ (transferLumps F' F'.depth h)
    (transferBases F' b) (transferField F' F'.depth W) (transferBond F' F'.top c) = contourMean J₀ h b W c := by
  unfold contourMean
  refine (usedContours_transfer H J₀ h b c).symm ▸ congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
  have same := transport (decisions J₀) (funext H.period_depth) (funext H.period_top)
    H.blockSide_eq H.top_sub_depth_eq h b c
  have path : contourPath (transferBases F' b) (transferBond F' F'.top c) e.1 e.2 =
      contourPath b c e.1 e.2 := congrFun (congrArg Selection.route same) e
  rw [path]; simp only [transferBond]
  rw [transferBases, transferSite_transferSite H.period_top, pathHolonomy_transfer H.period_depth]
theorem contourFit_transfer (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth))) (b : F.Cell → F.Site F.depth)
    (W : F.GaugeField F.depth) (V : F.GaugeField F.top) (c : F.Cell × Fin 4) :
    contourFit J₀ (transferLumps F' F'.depth h) (transferBases F' b) (transferField F' F'.depth W)
    (transferField F' F'.top V) (transferBond F' F'.top c) = contourFit J₀ h b W V c := by
  unfold contourFit
  rw [contourMean_transfer H]; simp only [transferField_apply H.period_top, transferBond]
theorem cellOffset_transferSite (x : F.Site F.depth) :
    cellOffset (transferSite F' F'.depth x) = cellOffset x := funext fun i => by
  unfold cellOffset
  rw [enclosingCell_transferSite H, cellCentre_transferSite H, ← transferSite_sub H.period_depth,
    valMinAbs_transferSite H.period_depth]
theorem axialGauge_transfer (π : Equiv.Perm (Fin 4)) (W : F.GaugeField F.depth) (x : F.Site F.depth) :
    axialGauge π (transferField F' F'.depth W) (transferSite F' F'.depth x) = axialGauge π W x := by
  unfold axialGauge
  rw [cellOffset_transferSite H, enclosingCell_transferSite H, cellCentre_transferSite H,
    pathHolonomy_transfer H.period_depth]
theorem gaugeTransform_axialGauge_transfer (π : Equiv.Perm (Fin 4))
    (W : F.GaugeField F.depth) (x : F.Site F.depth) (i : Fin 4) :
    _root_.YangMills.Construction.BlockAverages.gaugeTransform (axialGauge π (transferField F' F'.depth W)) (transferField F' F'.depth W)
        (transferSite F' F'.depth x) i =
      _root_.YangMills.Construction.BlockAverages.gaugeTransform (axialGauge π W) W x i := by
  unfold _root_.YangMills.Construction.BlockAverages.gaugeTransform
  rw [axialGauge_transfer H, transferField_apply H.period_depth,
    ← transferSite_unitStep H.period_depth, ← transferSite_add H.period_depth, axialGauge_transfer H]
theorem isCrossingBond_transferBond_iff (b : F.Site F.depth × Fin 4) :
    IsCrossingBond (transferBond F' F'.depth b) ↔ IsCrossingBond b := by
  simp only [IsCrossingBond, transferBond]
  rw [← transferSite_unitStep H.period_depth, ← transferSite_add H.period_depth,
    enclosingCell_transferSite H, enclosingCell_transferSite H]
  exact (transferSite_injective H.period_top).ne_iff
theorem bondCoordinate_transfer (π : Equiv.Perm (Fin 4)) (V : F.GaugeField F.top)
    (W : F.GaugeField F.depth) (b : F.Site F.depth × Fin 4) : bondCoordinate π (transferField F' F'.top V)
    (transferField F' F'.depth W) (transferBond F' F'.depth b) = bondCoordinate π V W b := by
  unfold bondCoordinate; by_cases hc : IsCrossingBond b
  · rw [ite_eq_left ((isCrossingBond_transferBond_iff H b).2 hc), ite_eq_left hc]; simp only [transferBond]
    rw [FrameTransfer.gaugeTransform_axialGauge_transfer H, enclosingCell_transferSite H,
      transferField_apply H.period_top]
  · rw [ite_eq_right (mt (isCrossingBond_transferBond_iff H b).1 hc), ite_eq_right hc]
    simp only [FrameTransfer.gaugeTransform_axialGauge_transfer H, transferBond]
end YangMills.Construction.FrameTransfer
