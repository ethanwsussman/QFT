import YangMills.Polymers.Defects.BlocksOfTheLevels
import YangMills.Polymers.Contours.LumpsAreFibres
import YangMills.Polymers.Contours.LocalSharesAndCosts
namespace YangMills.Construction.LevelAction
open scoped Quaternion
open TorusFields BlockAverages ColdChain
variable {n : ℕ}
def IsRegularRegion (X : Finset (TorusSite n)) (m : ℕ) : Prop :=
  ∀ z : TorusSite n, ∃ ε : Fin 4 → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ q ∈ X, supDist q z ≤ m → ∀ h : Fin 4 → ℤ, (∀ i, 0 ≤ ε i * h i) → (∀ i, |h i| ≤ (m : ℤ)) → q + siteOfInt h ∈ X
def IsColdOn [NeZero n] (s : ℝ) (X : Finset (TorusSite n)) (W : TorusField n) : Prop :=
  ∀ p ∈ plaquettesIn X, curvature W p.1 p.2.1 p.2.2 < s
noncomputable def bondListSpread {k : ℕ} (c : Fin k → TorusBond n) : ℕ :=
  Finset.univ.sup fun l : Fin k => Finset.univ.sup fun l' : Fin k => supDist (c l).1 (c l').1
theorem bondListSpread_of_fin_one (c : Fin 1 → TorusBond n) [NeZero n] : bondListSpread c = 0 := by
  refine Nat.le_zero.mp (Finset.sup_le fun l _ => Finset.sup_le fun l' _ => ?_)
  rw [Subsingleton.elim l l', supDist_self]
theorem supDist_le_bondListSpread {k : ℕ} (c : Fin k → TorusBond n) (i j : Fin k) :
    supDist (c i).1 (c j).1 ≤ bondListSpread c :=
  (Finset.le_sup (f := fun j : Fin k => supDist (c i).1 (c j).1) (Finset.mem_univ j)).trans (Finset.le_sup
    (f := fun i : Fin k => Finset.univ.sup fun j : Fin k => supDist (c i).1 (c j).1) (Finset.mem_univ i))
def _root_.YangMills.Construction.CostDerivatives.ActionDerivativeBounds (a δ σA C : ℝ) (L : ℕ) : Prop :=
  ∀ (t n : ℕ) [NeZero n], 64 ≤ n → ∀ (X : Finset (TorusSite n)) (W : TorusField n),
    IsRegularRegion X 1024 → IsColdOn σA X W → ContDiffThreeAt (actionAtLevel a L t X) W ∧
      (∀ (k : ℕ) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors Xs →
        |mixedDeriv (actionAtLevel a L t X) W c Xs| ≤ C * Real.exp (-δ * bondListSpread c)) ∧
      ∀ (X' : Finset (TorusSite n)) (W' : TorusField n) (z : TorusSite n) (m : ℕ),
        IsRegularRegion X' 1024 → IsColdOn σA X' W' →
        2 * m + 2 < n → (∀ y, _root_.YangMills.Construction.TorusFields.supDist y z ≤ 2 * m → (y ∈ X ↔ y ∈ X')) →
        (∀ y i, _root_.YangMills.Construction.TorusFields.supDist y z ≤ 2 * m → _root_.YangMills.Construction.TorusFields.supDist (y + TorusFields.unitStep n i) z ≤ 2 * m → W y i = W' y i) →
        ∀ (k : ℕ) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 2 →
          AreUnitVectors Xs → (∀ l, 4 * _root_.YangMills.Construction.TorusFields.supDist (c l).1 z + 4 ≤ m) →
          |mixedDeriv (actionAtLevel a L t X) W c Xs - mixedDeriv (actionAtLevel a L t X') W' c Xs| ≤
            C * ((m : ℝ) + 1) ^ 4 * Real.exp (-δ * m / 8)
def ActionSmoothAlongMoves : Prop := ∀ (a δ : ℝ) (L : ℕ) (lam ρ σA cg : ℝ) (N : ℕ → ℝ), 0 < a → Odd L →
    ColdChainConstants a δ L lam ρ σA cg N → ∃ C : ℝ, 0 < C ∧ CostDerivatives.ActionDerivativeBounds a δ σA C L
end YangMills.Construction.LevelAction
open scoped Classical
noncomputable section
namespace YangMills.Construction
open scoped Quaternion
open BlockAverages TorusLumps StepCosts ColdStepAtMirrorFrames LumpContours
namespace TopLevelSites
section EvaluationOnTheTorus
variable {F : BlockFrame} {j N : ℕ} [sizeNonzero : NeZero N]
theorem period_neZero (hp : ∀ i, F.period j i = N) (i : Fin 4) : NeZero (F.period j i) :=
  ⟨by rw [hp]; exact NeZero.ne N⟩
alias toTorusSite_add := FrameTorusAction.toTorusSite_add
alias toTorusSite_siteOfCoords := FrameTorusAction.toTorusSite_siteOfCoords
alias toTorusSite_unitStep := FrameTorusAction.toTorusSite_unitStep
theorem toTorusSite_neg (hp : ∀ i, F.period j i = N) (x : F.Site j) : toTorusSite N (-x) = - toTorusSite N x :=
  funext fun k => FrameTorusAction.intCast_cast_neg (hp k) (x k)
theorem toTorusSite_add_siteOfCoords (hp : ∀ i, F.period j i = N) (x : F.Site j) (v : Fin 4 → ℤ) :
    toTorusSite N (x + siteOfCoords j v) = toTorusSite N x + TorusFields.siteOfInt v := by
  rw [toTorusSite_add hp, toTorusSite_siteOfCoords hp]
theorem toTorusSite_torusSiteInFrame (hp : ∀ i, F.period j i = N) (x : TorusFields.TorusSite N) :
    toTorusSite N (torusSiteInFrame F j x) = x := FrameTorusAction.toTorusSite_siteOfTorusSite hp x
theorem torusSiteInFrame_toTorusSite (hp : ∀ i, F.period j i = N) (x : F.Site j) :
    torusSiteInFrame F j (toTorusSite N x) = x := FrameTorusAction.siteOfTorusSite_toTorusSite hp x
def torusSiteEquiv (hp : ∀ i, F.period j i = N) : TorusFields.TorusSite N ≃ F.Site j where
  toFun := torusSiteInFrame F j
  invFun := toTorusSite N
  left_inv := FrameTorusAction.toTorusSite_siteOfTorusSite hp
  right_inv := FrameTorusAction.siteOfTorusSite_toTorusSite hp
theorem toTorusSite_injective (hp : ∀ i, F.period j i = N) {x y : F.Site j}
    (h : toTorusSite N x = toTorusSite N y) : x = y := (torusSiteEquiv hp).symm.injective h
theorem torusSiteInFrame_add (hp : ∀ i, F.period j i = N) (x y : TorusFields.TorusSite N) : torusSiteInFrame F j
    (x + y) = torusSiteInFrame F j x + torusSiteInFrame F j y := FrameTorusAction.siteOfTorusSite_add hp x y
theorem torusSiteInFrame_step (hp : ∀ i, F.period j i = N) (x : TorusFields.TorusSite N) (i : Fin 4) :
    torusSiteInFrame F j (x + TorusFields.unitStep N i) = torusSiteInFrame F j x + unitStep j i := by
  rw [torusSiteInFrame_add hp]
  exact congrArg (torusSiteInFrame F j x + ·) (FrameTorusAction.siteOfTorusSite_unitStep hp i)
theorem torusSiteInFrame_siteOfInt (hp : ∀ i, F.period j i = N) (c : Fin 4 → ℤ) :
    torusSiteInFrame F j (TorusFields.siteOfInt c : TorusFields.TorusSite N) = siteOfCoords j c :=
  FrameTorusAction.siteOfTorusSite_siteOfInt hp c
theorem readAtLevel_torusSiteInFrame (hp : ∀ i, F.period j i = N) (W : TorusFields.TorusField N)
    (x : TorusFields.TorusSite N) (i : Fin 4) : TorusFields.readAtLevel F j W (torusSiteInFrame F j x) i = W x i :=
  FrameTorusAction.readAtLevel_siteOfTorusSite hp W x i
omit sizeNonzero in
theorem siteCoords_torusSiteInFrame (hp : ∀ i, F.period j i = N) (x : TorusFields.TorusSite N) (i : Fin 4) :
    siteCoords (torusSiteInFrame F j x) i = ((x i).cast : ℤ) := FrameTorusAction.cast_intCast_cast (hp i).symm (x i)
alias plaquetteDefect_readAtLevel_eq := FrameTorusAction.plaquetteDefect_readAtLevel_eq
variable (hp : ∀ i, F.period j i = N) {S : Finset F.Cell} {X : Finset (TorusFields.TorusSite N)}
include hp
theorem mem_innerPlaquettes_of_mem_torusPlaquettes
    (hsite : ∀ x ∈ X, torusSiteInFrame F j x ∈ sitesOfCells S j) {x : TorusFields.TorusSite N} {μ ν : Fin 4}
    (h : (x, μ, ν) ∈ TorusFields.plaquettesIn X) : (torusSiteInFrame F j x, μ, ν) ∈ innerPlaquettes S j := by
  simp only [TorusFields.plaquettesIn, Finset.mem_filter, Finset.mem_univ, true_and] at h; obtain ⟨hlt, hc⟩ := h
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsite x (hc x (by simp [TorusFields.plaquetteVertices])),
    by simp⟩, hlt, fun q hq => ?_⟩
  have hv := (mem_plaquetteCorners_iff_toTorusSite hp (torusSiteInFrame F j x) μ ν q).mp hq
  rw [toTorusSite_torusSiteInFrame hp] at hv
  exact torusSiteInFrame_toTorusSite hp q ▸ hsite (toTorusSite N q) (hc _ hv)
theorem mem_torusPlaquettes_of_mem_innerPlaquettes (hsite : ∀ x ∈ sitesOfCells S j, toTorusSite N x ∈ X)
    {x : F.Site j} {μ ν : Fin 4} (h : (x, μ, ν) ∈ innerPlaquettes S j) :
    (toTorusSite N x, μ, ν) ∈ TorusFields.plaquettesIn X := by
  obtain ⟨-, hlt, hc⟩ := Finset.mem_filter.mp h
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun z hz => ?_⟩
  have hz' : torusSiteInFrame F j z ∈ plaquetteCorners (x, μ, ν) :=
    (mem_plaquetteCorners_iff_toTorusSite hp x μ ν _).mpr (by rwa [toTorusSite_torusSiteInFrame hp])
  simpa only [toTorusSite_torusSiteInFrame hp] using hsite _ (hc hz')
theorem isCold_readAtLevel_of_torusPlaquettes {s : ℝ} {W : TorusFields.TorusField N}
    (hsite : ∀ x ∈ sitesOfCells S j, toTorusSite N x ∈ X)
    (hW : ∀ p ∈ TorusFields.plaquettesIn X, TorusFields.curvature W p.1 p.2.1 p.2.2 < s) :
    IsCold S j s (TorusFields.readAtLevel F j W) :=
  fun p h =>
    have hmem : (toTorusSite N p.1, p.2.1, p.2.2) ∈ TorusFields.plaquettesIn X :=
      mem_torusPlaquettes_of_mem_innerPlaquettes (F := F) (j := j) (N := N) hp hsite h
    (plaquetteDefect_readAtLevel_eq hp W p.1 p.2.1 p.2.2).trans_lt (hW (toTorusSite N p.1, p.2.1, p.2.2) hmem)
end EvaluationOnTheTorus
section BlockGeometry
variable {F : BlockFrame}
theorem top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem period_top (i : Fin 4) : F.period F.top i = F.extent i := by simp [BlockFrame.period]
theorem period_depth (i : Fin 4) : F.period F.depth i = F.extent i * F.blockSide := by apply _root_.YangMills.Construction.ColdStepAtMirrorFrames.MinimizingChart.period_depth
theorem period_top_of_extent {n : ℕ} (hn : ∀ i, F.extent i = n) (i : Fin 4) : F.period F.top i = n := by
  rw [period_top, hn]
theorem period_depth_of_extent {n : ℕ} (hn : ∀ i, F.extent i = n) (i : Fin 4) :
    F.period F.depth i = n * F.blockSide := by rw [period_depth, hn]
open TorusFields in
theorem torusSiteInFrame_mem_cellsOfSites_iff {n : ℕ} [NeZero n] (hn : ∀ i, F.extent i = n)
    {S : Finset (TorusSite n)} {y : TorusSite n} : torusSiteInFrame F F.top y ∈ cellsOfSites F S ↔ y ∈ S := by
  have hinj : Function.Injective (torusSiteInFrame (n := n) F F.top) :=
    (torusSiteEquiv (period_top_of_extent hn)).injective
  exact hinj.mem_finset_image
open TorusFields in
theorem mem_cellsOfSites_iff {n : ℕ} [NeZero n] (hn : ∀ i, F.extent i = n) {S : Finset (TorusSite n)} {c : F.Cell} :
    c ∈ cellsOfSites F S ↔ toTorusSite n c ∈ S := by
  rw [← torusSiteInFrame_mem_cellsOfSites_iff hn, torusSiteInFrame_toTorusSite (period_top_of_extent hn)]
theorem enclosingCell_torusSiteInFrame {n : ℕ} (hn : ∀ i, F.extent i = n)
    (x : TorusFields.TorusSite (n * F.blockSide)) :
    enclosingCell (torusSiteInFrame F F.depth x) = torusSiteInFrame F F.top (parentBlock F.blockSide x) := funext fun i => by
  change (((siteCoords (torusSiteInFrame F F.depth x) i + ((F.blockSide : ℤ) ^ (F.top - F.depth) - 1) / 2) /
      (F.blockSide : ℤ) ^ (F.top - F.depth) : ℤ) : ZMod (F.period F.top i)) =
    ((((parentBlock F.blockSide x i).cast : ℤ)) : ZMod (F.period F.top i))
  rw [top_sub_depth, pow_one, siteCoords_torusSiteInFrame (period_depth_of_extent hn) x i]
  exact (FrameTorusAction.intCast_cast_intCast (period_top_of_extent hn i).symm
    ((((x i).cast : ℤ) + ((F.blockSide : ℤ) - 1) / 2) / (F.blockSide : ℤ)) :).symm
theorem finite_cell (hs : ∀ i, 0 < F.extent i) : Finite F.Cell := F.finite_cell_of_extent_ne_zero fun i => (hs i).ne'
theorem mem_finiteCells (hs : ∀ i, 0 < F.extent i) (z : F.Cell) : z ∈ finiteCells F := by apply FrameTorusAction.mem_finiteCells <;> assumption
def halfWidth (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
theorem mem_centredCube_iff {L : ℕ} (c : Fin 4 → ℤ) :
    c ∈ centredCube L ↔ ∀ i, -halfWidth L ≤ c i ∧ c i ≤ halfWidth L := by apply LatticePaths.mem_centredCube_iff
alias enclosingCell_centre_add := ColdStepAtMirrorFrames.BlockOffsets.enclosingCell_offset
def IsTreeOffset (L : ℕ) (b : (Fin 4 → ℤ) × Fin 4) : Prop := b.1 b.2 ≠ halfWidth L ∧ ∀ l, b.2 < l → b.1 l = 0
theorem isAxialTreeBond_iff (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (z : F.Cell)
    (c : Fin 4 → ℤ) (hc : c ∈ centredCube F.blockSide) (i : Fin 4) : IsAxialTreeBond
    ((cellCentre F.depth z + siteOfCoords F.depth c : F.Site F.depth), i) ↔ IsTreeOffset F.blockSide (c, i) := by
  unfold IsAxialTreeBond IsTreeOffset
  simp only [BlockOffsets.isCrossingBond_iff hL hs z c hc i, BlockOffsets.cellOffset_offset hL hs z c hc,
    halfWidth, BlockOffsets.halfSide]
variable (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (x : F.Site F.depth)
include hL hs
theorem exists_centre_add : ∃ (z : F.Cell) (h : Fin 4 → ℤ), h ∈ centredCube F.blockSide ∧
      x = cellCentre F.depth z + siteOfCoords F.depth h := by
  obtain ⟨o, ho, hx⟩ := BlockAverages.exists_offset_from_enclosingCell hL x
  exact ⟨enclosingCell x, o, by simpa only [top_sub_depth, pow_one] using ho, hx⟩
theorem centre_cellOffset : cellOffset x ∈ centredCube F.blockSide ∧
      cellCentre F.depth (enclosingCell x) + siteOfCoords F.depth (cellOffset x) = x :=
  GaugeFixing.cellOffset_mem_and_eq (fun i => lt_of_lt_of_le (by decide) (hs i)) hL x
theorem enclosingCell_add_unitStep (i : Fin 4) (hc : IsCrossingBond (x, i)) :
    enclosingCell (x + unitStep F.depth i) = enclosingCell x + unitStep F.top i :=
  (LumpContours.BlockLevels.enclosingCell_add_unitStep (Nat.le_succ _) hL x i).resolve_left hc
end BlockGeometry
end TopLevelSites
theorem TorusChain.natAbs_valMinAbs_sub_intCast_cast {p q : ℕ} (h : p = q) [NeZero p] (a b : ZMod p) :
    ((((a.cast : ℤ) : ZMod q) - ((b.cast : ℤ) : ZMod q)).valMinAbs).natAbs = ((a - b).valMinAbs).natAbs := by
  subst h; simp
theorem ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist
    {F : BlockFrame} {j N : ℕ} [NeZero N] (hp : ∀ i, F.period j i = N) (x y : F.Site j) :
    LumpContours.supDist x y = TorusFields.supDist (toTorusSite N x) (toTorusSite N y) := by
  refine Finset.sup_congr rfl fun i _ => ?_
  have := TopLevelSites.period_neZero hp i
  exact (TorusChain.natAbs_valMinAbs_sub_intCast_cast (hp i) (x i) (y i)).symm
namespace BlockAverages
variable {F : BlockFrame} {j : ℕ}
theorem linkValue_translate {X X' : F.GaugeField j} {u : F.Site j} (h : ∀ x i, X' x i = X (x + u) i)
    (x : F.Site j) (st : PathStep) : linkValue X' x st = linkValue X (x + u) st := by
  obtain ⟨k, f⟩ := st
  cases f
  · simp only [linkValue, Bool.false_eq_true, if_false, h]; rw [sub_add_eq_add_sub]
  · simp only [linkValue, if_true, h]
theorem pathHolonomy_translate {X X' : F.GaugeField j} {u : F.Site j} (h : ∀ x i, X' x i = X (x + u) i)
    (l : List PathStep) (x : F.Site j) : pathHolonomy X' x l = pathHolonomy X (x + u) l := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih => simp only [pathHolonomy]; rw [linkValue_translate h, ih, add_right_comm]
end BlockAverages
namespace ChartSymmetries
open TopLevelSites
variable {F : BlockFrame} (u : Fin 4 → ℤ)
def latticeTranslation (j : ℕ) : F.Site j := siteOfCoords j fun i => (F.blockSide : ℤ) ^ (F.top - j) * u i
def translateBy {j : ℕ} (X : F.GaugeField j) : F.GaugeField j := fun x i => X (x + latticeTranslation u j) i
theorem pathHolonomy_translateBy {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (l : List PathStep) :
    pathHolonomy (translateBy u X) x l = pathHolonomy X (x + latticeTranslation u j) l :=
  pathHolonomy_translate (X := X) (u := latticeTranslation u j) (fun _ _ => rfl) l x
theorem latticeTranslation_top : (latticeTranslation u F.top : F.Cell) = siteOfCoords F.top u := by
  unfold latticeTranslation; simp
theorem cellCentre_add_latticeTranslation (z : F.Cell) (h : Fin 4 → ℤ) :
    cellCentre F.depth z + siteOfCoords F.depth h + latticeTranslation u F.depth =
      cellCentre F.depth (z + siteOfCoords F.top u) + siteOfCoords F.depth h := by
  rw [cellCentre_add F.depth (by simp [BlockFrame.top])]; exact add_right_comm _ _ _
variable (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (x : F.Site F.depth)
include hL hs
theorem enclosingCell_add_latticeTranslation :
    enclosingCell (x + latticeTranslation u F.depth) = enclosingCell x + siteOfCoords F.top u := by
  obtain ⟨z, h, hh, rfl⟩ := exists_centre_add hL hs x
  rw [cellCentre_add_latticeTranslation, enclosingCell_centre_add hL hs _ _ hh, enclosingCell_centre_add hL hs _ _ hh]
theorem isCrossingBond_add_latticeTranslation (i : Fin 4) :
    IsCrossingBond (x + latticeTranslation u F.depth, i) ↔ IsCrossingBond (x, i) := by
  obtain ⟨z, h, hh, rfl⟩ := exists_centre_add hL hs x
  rw [cellCentre_add_latticeTranslation, BlockOffsets.isCrossingBond_iff hL hs _ _ hh,
    BlockOffsets.isCrossingBond_iff hL hs _ _ hh]
theorem isAxialTreeBond_add_latticeTranslation (i : Fin 4) :
    IsAxialTreeBond (x + latticeTranslation u F.depth, i) ↔ IsAxialTreeBond (x, i) := by
  obtain ⟨z, h, hh, rfl⟩ := exists_centre_add hL hs x
  rw [cellCentre_add_latticeTranslation, isAxialTreeBond_iff hL hs _ _ hh, isAxialTreeBond_iff hL hs _ _ hh]
theorem cellOffset_add_latticeTranslation : cellOffset (x + latticeTranslation u F.depth) = cellOffset x := by
  obtain ⟨z, h, hh, rfl⟩ := exists_centre_add hL hs x
  rw [cellCentre_add_latticeTranslation, BlockOffsets.cellOffset_offset hL hs _ _ hh, BlockOffsets.cellOffset_offset hL hs _ _ hh]
end ChartSymmetries
end YangMills.Construction

namespace YangMills.Construction.TorusShares
open scoped Quaternion
open BlockAverages TorusFields TorusLumps StepCosts ColdChain
variable {m : ℕ}
abbrev IsLocallyOrthantClosed (X : Finset (TorusSite m)) (k : ℕ) := LevelAction.IsRegularRegion X k
def IsColdOn (X : Finset (TorusSite m)) (s : ℝ) (W : TorusField m) : Prop :=
  ∀ x μ ν, μ < ν → (∀ z ∈ plaquetteVertices x μ ν, z ∈ X) → curvature W x μ ν < s
def RegionsAgreeNear (X X' : Finset (TorusSite m)) (W W' : TorusField m) (y : TorusSite m) (ρ : ℕ) : Prop :=
  2 * ρ + 2 < m ∧ (∀ h, OffsetInBox ρ h → (y + siteOfInt h ∈ X ↔ y + siteOfInt h ∈ X')) ∧ FieldsAgreeNear W W' y y ρ
theorem regionsAgreeNear_to_agreeOnBall {L t m' : ℕ} [NeZero m] [NeZero m']
    {X : Finset (TorusSite m)} {X' : Finset (TorusSite m')} {W : TorusField m} {W' : TorusField m'}
    {y : TorusSite m} {y' : TorusSite m'} {r : ℕ} (hside : 2 * r + 2 < m) (hside' : 2 * r + 2 < m')
    (hregion : ∀ v, OffsetInBox r v → (y + siteOfInt v ∈ X ↔ y' + siteOfInt v ∈ X'))
    (hfield : FieldsAgreeNear W W' y y' r) :
    AgreeOnBall (cellsOfSites (torusFrame L t m) X) (readAtLevel (torusFrame L t m) (torusFrame L t m).top W)
      (cellsOfSites (torusFrame L t m') X') (readAtLevel (torusFrame L t m') (torusFrame L t m').top W')
      (torusSiteInFrame (torusFrame L t m) (torusFrame L t m).top y)
      (torusSiteInFrame (torusFrame L t m') (torusFrame L t m').top y') r := by
  have hp (k : ℕ) (i : Fin 4) : (torusFrame L t k).period (torusFrame L t k).top i = k :=
    by simp [BlockFrame.period, torusFrame, BlockFrame.top]
  have hsite {k : ℕ} [NeZero k] (z : TorusSite k) (v : Fin 4 → ℤ) :
      torusSiteInFrame (torusFrame L t k) (torusFrame L t k).top (z + siteOfInt v) =
      torusSiteInFrame (torusFrame L t k) (torusFrame L t k).top z + siteOfCoords (torusFrame L t k).top v := by
    rw [TopLevelSites.torusSiteInFrame_add (hp k), TopLevelSites.torusSiteInFrame_siteOfInt (hp k)]
  refine ⟨fun _ => Or.inr hside, fun _ => Or.inr hside', fun v hv => ?_, fun b hb => ?_⟩
  · rw [← hsite y, ← hsite y',
      TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff (F := torusFrame L t m) (n := m) (fun _ => rfl),
      TopLevelSites.torusSiteInFrame_mem_cellsOfSites_iff (F := torusFrame L t m') (n := m') (fun _ => rfl)]
    exact hregion v hv
  · rw [← hsite y, ← hsite y', TopLevelSites.readAtLevel_torusSiteInFrame (hp m),
      TopLevelSites.readAtLevel_torusSiteInFrame (hp m')]
    exact hfield b hb
theorem levelShare_succ_sub_le_of_cells {a δ lam ρ σA cg : ℝ} {L : ℕ} {N : ℕ → ℝ}
    (hch : ColdChainConstants a δ L lam ρ σA cg N) (t : ℕ) {m m' : ℕ} [NeZero m] [NeZero m']
    (X : Finset (TorusSite m)) (X' : Finset (TorusSite m')) (W : TorusField m) (W' : TorusField m')
    (y : TorusSite m) (y' : TorusSite m') (r : ℕ) (s : ℝ)
    (hm : 64 ≤ m) (hm' : 64 ≤ m') (hs : 0 < s) (hsσ : s ≤ σA) (k : ℕ) (hk : 1024 ≤ k)
    (hX : IsOrthantRegular (cellsOfSites (torusFrame L t m) X) k)
    (hX' : IsOrthantRegular (cellsOfSites (torusFrame L t m') X') k)
    (hc : IsCold (cellsOfSites (torusFrame L t m) X) (torusFrame L t m).top s
      (readAtLevel (torusFrame L t m) (torusFrame L t m).top W))
    (hc' : IsCold (cellsOfSites (torusFrame L t m') X') (torusFrame L t m').top s
      (readAtLevel (torusFrame L t m') (torusFrame L t m').top W'))
    (hag : AgreeOnBall (cellsOfSites (torusFrame L t m) X) (readAtLevel (torusFrame L t m) (torusFrame L t m).top W)
      (cellsOfSites (torusFrame L t m') X') (readAtLevel (torusFrame L t m') (torusFrame L t m').top W')
      (torusSiteInFrame (torusFrame L t m) (torusFrame L t m).top y)
      (torusSiteInFrame (torusFrame L t m') (torusFrame L t m').top y') r) :
    |levelShare a L (t + 1) X y W - levelShare a L (t + 1) X' y' W'| ≤ s ^ 2 * N 0 * Real.exp (-δ * r) := by
  obtain ⟨-, -, -, -, -, -, -, hN, main⟩ := hch
  have hamb : IsAdmissibleAmbient (torusFrame L t m) := Or.inr fun _ => hm
  obtain ⟨-, -, -, -, compare⟩ := main (torusFrame L t m) k (cellsOfSites (torusFrame L t m) X)
    rfl hamb hk hX s (readAtLevel (torusFrame L t m) (torusFrame L t m).top W) hs hsσ hc
  have hamb' : IsAdmissibleAmbient (torusFrame L t m') := Or.inr fun _ => hm'
  have bound := (compare (torusFrame L t m') (cellsOfSites (torusFrame L t m') X')
    (readAtLevel (torusFrame L t m') (torusFrame L t m').top W') _ _ r
    rfl rfl hamb' hX' hc' hag).1 0 Fin.elim0 Fin.elim0 (fun j => j.elim0) (fun j => j.elim0)
  have zeroDerivative {F : BlockFrame} (G : F.GaugeField F.top → ℝ) (V : F.GaugeField F.top)
      (c : Fin 0 → F.Site F.top × Fin 4) (X : Fin 0 → imaginaryQuaternions) : mixedBondDerivative G V c X = G V :=
    ColdStepAtMirrorFrames.bondDeriv_eq_of_order_zero _ _ _ _
  rw [zeroDerivative, zeroDerivative] at bound
  simp only [derivativeScale, if_true] at bound; exact bound
def multiplyAtBond (b : TorusBond m) (v : imaginaryQuaternions) (W : TorusField m) : TorusField m :=
  fun x i => if (x, i) = b then expUnit v * W x i else W x i
structure ShareLocality (a : ℝ) (L : ℕ) (s₀ A δ : ℝ) : Prop where
  decay_of_agreement : ∀ (t m : ℕ) [NeZero m] (X X' : Finset (TorusSite m)) (W W' : TorusField m)
    (y : TorusSite m) (ρ : ℕ) (s : ℝ),
    64 ≤ m → 0 < s → s ≤ s₀ → IsLocallyOrthantClosed X 1024 → IsLocallyOrthantClosed X' 1024 →
    IsColdOn X s W → IsColdOn X' s W' →
    4 ≤ ρ → RegionsAgreeNear X X' W W' y ρ → |levelShare a L t X y W - levelShare a L t X' y W'| ≤ A * Real.exp (-(δ * ρ))
  twist_bound : ∀ (t m : ℕ) [NeZero m] (X : Finset (TorusSite m)) (W : TorusField m) (b : TorusBond m)
    (v : imaginaryQuaternions) (y : TorusSite m) (s : ℝ),
    64 ≤ m → 0 < s → s ≤ s₀ → IsLocallyOrthantClosed X 1024 →
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → IsColdOn X s (multiplyAtBond b (τ • v) W)) →
    |levelShare a L t X y (multiplyAtBond b v W) - levelShare a L t X y W| ≤
      A * ‖(v : ℍ[ℝ])‖ * Real.exp (-(δ * supDist y b.1))
def ShareLocalityExists : Prop := ∀ (a δ : ℝ) (L : ℕ) (lam ρ σA cg : ℝ) (N : ℕ → ℝ), 0 <
    a → Odd L → ColdChainConstants a δ L lam ρ σA cg N → ∃ A : ℝ, 0 < A ∧ ShareLocality a L σA A δ
end YangMills.Construction.TorusShares

namespace YangMills.Construction.ClusterExpansionOfAStep
open BlockAverages TorusFields TorusLumps TorusShares StepCosts ColdChain
variable {n : ℕ}
def minimizingField (a ρ : ℝ) (L t : ℕ) (S : Finset (TorusSite n)) (V : TorusField n) : TorusField (n * L) :=
  fun x i => chartedField (minimizingCoordinates a (cellsOfSites (torusFrame L t n) S)
    (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) ρ) (readAtLevel
    (torusFrame L t n) (torusFrame L t n).top V) (torusSiteInFrame (torusFrame L t n) (torusFrame L t n).depth x) i
def blockFitAt (L : ℕ) (W : TorusField (n * L)) (V : TorusField n) (c : TorusBond n) : ℝ :=
  blockFit (F := stepBlockFrame L n) (readAtLevel (stepBlockFrame L n) 0 W) (readAtLevel (stepBlockFrame L n) 1 V)
    (torusSiteInFrame (stepBlockFrame L n) 1 c.1, c.2)
def halfBlockFits (L : ℕ) (S : Finset (TorusSite n)) (W : TorusField (n * L)) (V : TorusField n)
    (Y : TorusSite n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 4,
    ((if Y + TorusFields.unitStep n i ∈ S then blockFitAt L W V (Y, i) else 0) +
      (if Y - TorusFields.unitStep n i ∈ S then
        blockFitAt L W V (Y - TorusFields.unitStep n i, i) else 0))
def LevelShareSplits : Prop := ∀ (a δ : ℝ) (L : ℕ) [NeZero L] (lam ρ σA cg : ℝ) (N : ℕ → ℝ), 0 <
    a → Odd L → ColdChainConstants a δ L lam ρ σA cg N → ∀ (t n : ℕ) [NeZero n] (S : Finset (TorusSite n))
    (V : TorusField n) (s : ℝ) (Y : TorusSite n), 64 ≤ n → 0 < s → s ≤ σA → IsLocallyOrthantClosed S 1024 →
    IsColdOn S s V → Y ∈ S → levelShare a L (t + 1) S Y V = ∑ y ∈ sitesInBlocks L {Y}, levelShare a L t
    (sitesInBlocks L S) y (minimizingField a ρ L t S V) + a * halfBlockFits L S (minimizingField a ρ L t S V) V Y
end YangMills.Construction.ClusterExpansionOfAStep
end
