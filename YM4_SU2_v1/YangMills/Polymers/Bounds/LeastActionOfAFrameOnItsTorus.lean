import YangMills.Minimizers.Chains.ChartsOfCellsAndSites
import YangMills.Polymers.Frames.FamiliesOnFramesAndTori
import YangMills.Polymers.Frames.MirrorTorusAndFrames
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Construction.FrameTransfer
open BlockAverages
variable {F : BlockFrame}
def transferSite (F' : BlockFrame) (j' : ℕ) {j : ℕ} (x : F.Site j) : F'.Site j' := siteOfCoords j' (siteCoords x)
def transferField (F' : BlockFrame) (j' : ℕ) {j : ℕ} (X : F.GaugeField j) : F'.GaugeField j' :=
  fun x i => X (transferSite F j x) i
def transferBond (F' : BlockFrame) (j' : ℕ) {j : ℕ} (c : F.Site j × Fin 4) : F'.Site j' × Fin 4 :=
  (transferSite F' j' c.1, c.2)
end YangMills.Construction.FrameTransfer

namespace YangMills.Construction.FrameTorusAction
open BlockAverages TorusFields TorusLumps
section Casts
variable {a b c : ℕ}
theorem intCast_cast_self (u : ZMod a) : ((u.cast : ℤ) : ZMod a) = u := by simp
theorem intCast_cast_add (h : a = b) (u v : ZMod a) :
    (((u + v).cast : ℤ) : ZMod b) = ((u.cast : ℤ) : ZMod b) + ((v.cast : ℤ) : ZMod b) := by
  subst h; simp only [intCast_cast_self]
theorem intCast_cast_neg (h : a = b) (u : ZMod a) : (((-u).cast : ℤ) : ZMod b) = -((u.cast : ℤ) : ZMod b) := by
  subst h; simp only [intCast_cast_self]
theorem intCast_cast_intCast (h : a = b) (z : ℤ) : (((z : ZMod a).cast : ℤ) : ZMod b) = (z : ZMod b) := by
  subst h; simp only [intCast_cast_self]
theorem intCast_cast_roundTrip (h : a = b) (u : ZMod b) : (((((u.cast : ℤ) : ZMod a)).cast : ℤ) : ZMod b) = u := by
  subst h; simp only [intCast_cast_self]
theorem cast_intCast_cast (h : a = b) (u : ZMod a) : ((((u.cast : ℤ) : ZMod b)).cast : ℤ) = u.cast := by
  subst h; simp only [intCast_cast_self]
end Casts
section TwoFrames
variable {F F' : BlockFrame}
open FrameTransfer
variable {j j' : ℕ}
theorem siteCoords_transferSite (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) :
    siteCoords (transferSite F' j' x) = siteCoords x := funext fun i => cast_intCast_cast (h i) (x i)
theorem transferSite_transferSite (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) :
    transferSite F j (transferSite F' j' x) = x :=
  funext fun k => intCast_cast_roundTrip (h k).symm (x k)
theorem transferSite_transferSite' (h : ∀ i, F.period j i = F'.period j' i) (y : F'.Site j') :
    transferSite F' j' (transferSite F j y) = y := transferSite_transferSite (fun i => (h i).symm) y
theorem transferSite_siteOfCoords (h : ∀ i, F.period j i = F'.period j' i) (z : Fin 4 → ℤ) : transferSite F' j'
    (siteOfCoords j z : F.Site j) = siteOfCoords j' z := funext fun i => intCast_cast_intCast (h i) (z i)
theorem transferSite_add (h : ∀ i, F.period j i = F'.period j' i) (x y : F.Site j) : transferSite F' j'
    (x + y) = transferSite F' j' x + transferSite F' j' y := funext fun i => intCast_cast_add (h i) (x i) (y i)
theorem transferSite_neg (h : ∀ i, F.period j i = F'.period j' i) (x : F.Site j) :
    transferSite F' j' (- x) = - transferSite F' j' x := funext fun i => intCast_cast_neg (h i) (x i)
theorem transferSite_sub (h : ∀ i, F.period j i = F'.period j' i) (x y : F.Site j) :
    transferSite F' j' (x - y) = transferSite F' j' x - transferSite F' j' y := by
  rw [sub_eq_add_neg, transferSite_add h, transferSite_neg h, sub_eq_add_neg]
theorem transferSite_unitStep (h : ∀ i, F.period j i = F'.period j' i) (i : Fin 4) : transferSite F' j'
    (BlockAverages.unitStep j i : F.Site j) = BlockAverages.unitStep j' i := transferSite_siteOfCoords h _
theorem transferSite_stepDisplacement (h : ∀ i, F.period j i = F'.period j' i) (st : PathStep) :
    transferSite F' j' (stepDisplacement j st : F.Site j) = stepDisplacement j' st := by
  unfold stepDisplacement; split_ifs
  · exact transferSite_unitStep h _
  · rw [transferSite_neg h, transferSite_unitStep h]
theorem linkValue_transferField (hp : ∀ i, F.period j i = F'.period j' i) (W : F'.GaugeField j') (x : F.Site j)
    (st : PathStep) : linkValue (transferField F j W) x st = linkValue W (transferSite F' j' x) st := by
  unfold linkValue transferField; split_ifs
  · rfl
  · rw [transferSite_sub hp, transferSite_unitStep hp]
theorem pathHolonomy_transferField (hp : ∀ i, F.period j i = F'.period j' i) (W : F'.GaugeField j')
    (l : List PathStep) (x : F.Site j) :
    pathHolonomy (transferField F j W) x l = pathHolonomy W (transferSite F' j' x) l := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih =>
    simp only [pathHolonomy]
    rw [linkValue_transferField hp, ih, transferSite_add hp, transferSite_stepDisplacement hp]
theorem contourAverage_transferField (hL : F'.blockSide = F.blockSide) (hp : ∀ i, F.period j i = F'.period j' i)
    (hp1 : ∀ i, F.period (j + 1) i = F'.period (j' + 1) i) (W : F'.GaugeField j') (c : F.Site (j + 1) × Fin 4) :
    contourAverage (transferField F j W) c = contourAverage W (transferSite F' (j' + 1) c.1, c.2) := by
  have hd : transferSite F' j' (refineSite c.1) = refineSite (transferSite F' (j' + 1) c.1) := by
    unfold refineSite; rw [transferSite_siteOfCoords hp, siteCoords_transferSite hp1, hL]
  simp only [contourAverage, hL, pathHolonomy_transferField hp, hd]
theorem blockFit_transferField (hL : F'.blockSide = F.blockSide) (hp : ∀ i, F.period j i = F'.period j' i)
    (hp1 : ∀ i, F.period (j + 1) i = F'.period (j' + 1) i) (W : F'.GaugeField j') (V : F'.GaugeField (j' + 1))
    (c : F.Site (j + 1) × Fin 4) : blockFit (transferField F j W) (transferField F (j + 1) V) c =
      blockFit W V (transferSite F' (j' + 1) c.1, c.2) := by
  unfold blockFit; exact (@contourAverage_transferField F _ _ _ hL hp hp1 W c).symm ▸ (by rfl)
theorem mem_innerBonds_of_all_sites {S : Finset F.Cell} (h : ∀ x, x ∈ sitesOfCells S j) (c : F.Site j × Fin 4) :
    c ∈ innerBonds S j := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h _, Finset.mem_univ _⟩, h _⟩
theorem mem_innerPlaquettes_iff_of_all_sites {S : Finset F.Cell} (h : ∀ x, x ∈ sitesOfCells S j)
    (p : F.Site j × Fin 4 × Fin 4) : p ∈ innerPlaquettes S j ↔ p.2.1 < p.2.2 := by
  rw [innerPlaquettes, Finset.mem_filter]
  exact ⟨fun hp => hp.2.1, fun hlt => ⟨by simp [h], hlt, fun x _ => h x⟩⟩
end TwoFrames
-- Torus
open ColdStepAtMirrorFrames
variable {F : BlockFrame} {m j : ℕ}
def siteOfTorusSite (j : ℕ) (x : TorusSite m) : F.Site j := siteOfCoords j fun k => ((x k).cast : ℤ)
theorem toTorusSite_siteOfTorusSite (hp : ∀ i, F.period j i = m) (x : TorusSite m) :
    toTorusSite m (siteOfTorusSite (F := F) j x) = x :=
  funext fun k => intCast_cast_roundTrip (hp k) (x k)
theorem siteOfTorusSite_toTorusSite (hp : ∀ i, F.period j i = m) (y : F.Site j) :
    siteOfTorusSite j (toTorusSite m y) = y :=
  funext fun k => intCast_cast_roundTrip (hp k).symm (y k)
theorem toTorusSite_add (hp : ∀ i, F.period j i = m) (x y : F.Site j) :
    toTorusSite m (x + y) = toTorusSite m x + toTorusSite m y :=
  funext fun k => intCast_cast_add (hp k) (x k) (y k)
theorem siteOfInt_single (i : Fin 4) : (siteOfInt (Pi.single i 1) : TorusSite m) = TorusFields.unitStep m i := funext fun k => by
  simp only [siteOfInt, TorusFields.unitStep, Pi.single_apply]
  split_ifs <;> simp
theorem siteOfInt_basisVector (i : Fin 4) : (siteOfInt (LatticeFractionalIntegration.basisVector i) : TorusSite m) =
    TorusFields.unitStep m i := siteOfInt_single i
theorem toTorusSite_siteOfCoords (hp : ∀ i, F.period j i = m) (z : Fin 4 → ℤ) :
    toTorusSite m (siteOfCoords (F := F) j z) = (siteOfInt z : TorusSite m) :=
  funext fun k => intCast_cast_intCast (hp k) (z k)
theorem toTorusSite_unitStep (hp : ∀ i, F.period j i = m) (i : Fin 4) :
    toTorusSite m (BlockAverages.unitStep (F := F) j i) = TorusFields.unitStep m i :=
  by
    rw [BlockAverages.unitStep, toTorusSite_siteOfCoords hp, siteOfInt_single]
theorem siteOfTorusSite_add (hp : ∀ i, F.period j i = m) (x y : TorusSite m) :
    siteOfTorusSite (F := F) j (x + y) = siteOfTorusSite j x + siteOfTorusSite j y :=
  funext fun k => intCast_cast_add (hp k).symm (x k) (y k)
theorem siteOfTorusSite_sub (hp : ∀ i, F.period j i = m) (x y : TorusSite m) :
    siteOfTorusSite (F := F) j (x - y) = siteOfTorusSite j x - siteOfTorusSite j y :=
  map_sub (AddMonoidHom.mk' (siteOfTorusSite (F := F) j) (siteOfTorusSite_add hp)) x y
theorem siteOfTorusSite_siteOfInt (hp : ∀ i, F.period j i = m) (z : Fin 4 → ℤ) :
    siteOfTorusSite (F := F) j (siteOfInt z : TorusSite m) = siteOfCoords j z :=
  funext fun k => intCast_cast_intCast (hp k).symm (z k)
theorem siteOfTorusSite_unitStep (hp : ∀ i, F.period j i = m) (i : Fin 4) :
    siteOfTorusSite (F := F) j (TorusFields.unitStep m i) = BlockAverages.unitStep j i := by
  rw [← siteOfInt_single, siteOfTorusSite_siteOfInt hp, BlockAverages.unitStep]
theorem readAtLevel_siteOfTorusSite (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : TorusSite m) (i : Fin 4) :
    readAtLevel F j W (siteOfTorusSite j x) i = W x i := congrFun (congrArg W (toTorusSite_siteOfTorusSite hp x)) i
theorem restrictToTorus_toTorusSite (hp : ∀ i, F.period j i = m) (W : F.GaugeField j) (y : F.Site j) (i : Fin 4) :
    restrictToTorus m W (toTorusSite m y) i = W y i := congrFun (congrArg W (siteOfTorusSite_toTorusSite hp y)) i
theorem plaquetteHolonomy_eq_holonomy (hp : ∀ i, F.period j i = m) (W : F.GaugeField j) (y : F.Site j) (μ ν : Fin 4) :
    plaquetteHolonomy W (y, μ, ν) = TorusFields.holonomy (restrictToTorus m W) (toTorusSite m y) μ ν := by
  have shift (i : Fin 4) : toTorusSite m y + TorusFields.unitStep m i =
      toTorusSite m (y + BlockAverages.unitStep j i) := by
    rw [toTorusSite_add hp, toTorusSite_unitStep hp]
  simp only [plaquetteHolonomy_eq_four_edges, TorusFields.holonomy, shift, restrictToTorus_toTorusSite hp, mul_assoc]
theorem restrictToTorus_readAtLevel (hp : ∀ i, F.period j i = m) (W : TorusField m) :
    restrictToTorus m (readAtLevel F j W) = W :=
  funext fun x => funext (readAtLevel_siteOfTorusSite hp W x)
theorem plaquetteHolonomy_readAtLevel_eq (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : F.Site j) (μ ν : Fin 4) :
    plaquetteHolonomy (readAtLevel F j W) (x, μ, ν) = TorusFields.holonomy W (toTorusSite m x) μ ν := by
  rw [plaquetteHolonomy_eq_holonomy hp, restrictToTorus_readAtLevel hp]
theorem plaquetteDefect_readAtLevel_eq (hp : ∀ i, F.period j i = m) (W : TorusField m) (x : F.Site j)
    (μ ν : Fin 4) : plaquetteDefect (readAtLevel F j W) (x, μ, ν) = curvature W (toTorusSite m x) μ ν := by
  rw [plaquetteDefect, curvature, plaquetteHolonomy_readAtLevel_eq hp]
theorem isCold_restrictToTorus (hp : ∀ i, F.period j i = m) {s : ℝ} {W : F.GaugeField j}
    (h : IsSmallCurvature s W) : IsCold s (restrictToTorus m W) := fun x μ ν hμν => by
  have h1 := h (siteOfTorusSite j x, μ, ν) hμν; unfold plaquetteDefect at h1
  rwa [plaquetteHolonomy_eq_holonomy hp, toTorusSite_siteOfTorusSite hp] at h1
theorem mem_finiteCells (F : BlockFrame) (hs : ∀ i, 0 < F.extent i) (z : F.Cell) : z ∈ finiteCells F :=
  ColdStepAtMirrorFrames.mem_finiteCells_of_pos_extent hs z
end YangMills.Construction.FrameTorusAction
end
