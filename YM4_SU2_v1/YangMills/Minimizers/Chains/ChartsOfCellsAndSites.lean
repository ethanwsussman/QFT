import YangMills.Foundations.Analysis.FiniteMoments
import YangMills.Minimizers.Chains.HomotopyFormula
import YangMills.Minimizers.Chains.UnitPartsOfQuaternions
import YangMills.Minimizers.Defects.HoleContours
import YangMills.Minimizers.Chains.BoundedDifferences
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.CellTransport
open BlockAverages
variable {F' : BlockFrame}
structure FramePairing (S : Finset F.Cell) (S' : Finset F'.Cell) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop where
  blockSide_odd : Odd F.blockSide
  blockSide_eq : F'.blockSide = F.blockSide
  depth_eq : F'.depth = F.depth
  extent_cond : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i
  extent_cond' : ∀ i, F'.extent i = 0 ∨ 2 * r + 2 < F'.extent i
  mem_iff : ∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S')
end YangMills.Construction.CellTransport

namespace YangMills.Construction.BlockWeights
open BlockAverages
theorem cellSupDist_add_siteOfCoords_le (Y : F.Cell) (g : Fin 4 → ℤ) {D : ℕ} (hg : ∀ i, |g i| ≤ (D : ℤ)) :
    cellSupDist (Y + siteOfCoords F.top g) Y ≤ D := Finset.sup_le fun i _ => by
  have e : (Y + siteOfCoords F.top g : F.Cell) i - Y i = ((g i : ℤ) : ZMod (F.period F.top i)) := by
    simp [siteOfCoords]
  refine e.symm ▸ (natAbs_valMinAbs_intCast_le _).trans ?_
  have := hg i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

end YangMills.Construction.BlockWeights
namespace YangMills.Construction.GaugeMap
open YangMills.Construction.BlockAverages YangMills.Construction.LatticeFractionalIntegration
def cellSideLength (F : BlockFrame) : ℤ := (F.blockSide : ℤ) ^ F.top
def patchSite (S : Finset F.Cell) (z : F.Cell) (x : Lattice4) : F.Site 0 :=
  cellCentre 0 z + siteOfCoords 0 fun i => closedOrthant S z i * (x i - (cellSideLength F - 1) / 2)
def patchChart (S : Finset F.Cell) (z : F.Cell) (s : F.Site 0) : Lattice4 :=
  fun i => closedOrthant S z i * ((s - cellCentre 0 z) i).valMinAbs + (cellSideLength F - 1) / 2
def patchCorners (S : Finset F.Cell) (z : F.Cell) : Finset Lattice4 :=
  (cellBall S z 10).image fun y i => closedOrthant S z i * cellDisplacement z y i * cellSideLength F
def patchDomain (S : Finset F.Cell) (z : F.Cell) : Finset Lattice4 := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc
    (-(10 * cellSideLength F)) (21 * cellSideLength F - 1)).filter fun x => ∃ a ∈ patchCorners S z, ∀ i, a i ≤ x i
def cellTransport (S : Finset F.Cell) (V : F.GaugeField F.top) (z y : F.Cell) : UnitQuaternion :=
  pathHolonomy V y (axisPath (fun i => 21 * closedOrthant S z i - cellDisplacement z y i) 1)
def transportVector (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (s : F.Site 0) : F.Cell → ℍ[ℝ] :=
  fun y => Real.sqrt (cellPartition S s y) • ((cellTransport S V z y : UnitQuaternion) : ℍ[ℝ])
def frameChange (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (s : F.Site 0) : UnitQuaternion :=
  polarUnit (quaternionPairing S (leadingFrame S V s) (transportVector S V z s))
def localForm (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → ℍ[ℝ]) : Lattice4 → Fin 4 → ℍ[ℝ] :=
  fun x i =>
    let s := patchSite S z x; let s' := patchSite S z (x + basisVector i)
    adjointAction (frameChange S V z s)⁻¹
      (if closedOrthant S z i = 1 then u s i else - adjointAction (R s' i)⁻¹ (u s' i))
def localPotential (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → ℍ[ℝ]) : Lattice4 → ℍ[ℝ] :=
  randomPathMean (9 * (cellSideLength F).toNat) (fun _ => 12 * cellSideLength F) (localForm S V R z u)
def cellOffsets (F : BlockFrame) : Finset Lattice4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Ico (0 : ℤ) (cellSideLength F)
def localPotentialMean (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) (z : F.Cell) (u : F.Site 0 →
    Fin 4 → ℍ[ℝ]) : ℍ[ℝ] := (1 / (cellSideLength F : ℝ) ^ 4) • ∑ x ∈ cellOffsets F, localPotential S V R z u x
def gluedPotential (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0)
    (u : F.Site 0 → Fin 4 → ℍ[ℝ]) : F.Site 0 → ℍ[ℝ] := fun s => ∑ z ∈ S, cellPartition S s z •
    adjointAction (frameChange S V z s) (localPotential S V R z u (patchChart S z s) - localPotentialMean S V R z u)
def frameCellMean (S : Finset F.Cell) (V : F.GaugeField F.top) (y : F.Cell) (ξ : F.Site 0 → ℍ[ℝ]) : ℍ[ℝ] :=
  (1 / (cellSideLength F : ℝ) ^ 4) • ∑ x ∈ cellOffsets F,
    adjointAction (frameChange S V y (patchSite S y x))⁻¹ (ξ (patchSite S y x))
def interiorBump (s : F.Site 0) (y : F.Cell) : ℝ :=
  ∏ i, cutoffProfile (5 / 2 * (((s - cellCentre 0 y) i).valMinAbs : ℝ) / (cellSideLength F : ℝ))
def normalizedBump (S : Finset F.Cell) (s : F.Site 0) (y : F.Cell) : ℝ :=
  interiorBump s y / ((1 / (cellSideLength F : ℝ) ^ 4) * ∑ x ∈ cellOffsets F, interiorBump (patchSite S y x) y)
def gaugeMap (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0)
    (u : F.Site 0 → Fin 4 → ℍ[ℝ]) : F.Site 0 → ℍ[ℝ] := fun s => gluedPotential S V R u s -
    ∑ y ∈ S, normalizedBump S s y • adjointAction (frameChange S V y s) (frameCellMean S V y (gluedPotential S V R u))
def InGaugeSlice (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0) (u : F.Site 0 →
    Fin 4 → imaginaryQuaternions) : Prop := ∀ s ∈ sitesOfCells S 0, gaugeMap S V R (fun x i => u x i) s = 0
def CellMeanFree (S : Finset F.Cell) (V : F.GaugeField F.top) (ξ : F.Site 0 → ℍ[ℝ]) : Prop :=
  ∀ y ∈ S, frameCellMean S V y ξ = 0
end YangMills.Construction.GaugeMap

namespace YangMills.Construction.BlockAverages
def levelScale (F : BlockFrame) (j : ℕ) : ℝ := (1 / (F.blockSide : ℝ)) ^ (F.top - j)
def unitDeviation (g : UnitQuaternion) : ℝ := ‖(g : ℍ[ℝ]) - 1‖
def referenceInPatchFrame (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell) (j : ℕ) : F.GaugeField j :=
  gaugeTransform (fun x => (GaugeMap.frameChange S V z (baseSite x))⁻¹) (referenceFieldChain S V j)
def patchLocalSites (S : Finset F.Cell) (z : F.Cell) : Set LatticeFractionalIntegration.Lattice4 :=
  {x | (∀ i, -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i < 21 * GaugeMap.cellSideLength F) ∧
    GaugeMap.patchSite S z x ∈ sitesOfCells S 0}
/-- The reference estimate applies to every bond with both ends in the local chart. -/
def ReferencePatchBound (S : Finset F.Cell) (V : F.GaugeField F.top) (Cs : ℝ) : Prop :=
  ∀ j, j < F.top → ∀ z ∈ S, ∀ x : F.Site j, ∀ i, GaugeMap.patchChart S z (baseSite x) ∈ patchLocalSites S z →
    GaugeMap.patchChart S z (baseSite (x + unitStep j i)) ∈ patchLocalSites S z →
    unitDeviation (referenceInPatchFrame S V z j x i) ≤ Cs * levelScale F j
abbrev OnLargeColdTopFields (L₀ : ℕ) (c : ℝ) (P : (F : BlockFrame) → Finset F.Cell → ℝ → F.GaugeField F.top → Prop) :
    Prop := ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), Odd F.blockSide →
    L₀ ≤ F.blockSide → IsAdmissibleAmbient F → 1024 ≤ m → IsOrthantRegular S m →
    ∀ (s : ℝ) (V : F.GaugeField F.top), 0 < s → s ≤ c → IsCold S F.top s V → P F S s V
def referenceBoundsStatement : Prop :=
  ∃ (C c : ℝ) (L1 : ℕ), 0 < C ∧ 0 < c ∧ OnLargeColdTopFields L1 c fun F S s V =>
    ReferencePatchBound S V (C * s) ∧ (∀ j, j < F.top → ∀ p ∈ innerPlaquettes S j,
        plaquetteDefect (referenceFieldChain S V j) p ≤ C * s * levelScale F j ^ 2) ∧
      (∀ j, j + 1 < F.top → ∀ e ∈ innerBonds S (j + 1),
        unitDeviation (referenceDefect (referenceFieldChain S V) j e) ≤ C * s * levelScale F (j + 1) ^ 3) ∧
      (∀ e ∈ innerBonds S F.top, unitDeviation (referenceDefect (referenceFieldChain S V) F.depth e) ≤ C * s) ∧
      (∀ j, j < F.top → ∀ e ∈ innerBonds S (j + 1), ∀ h ∈ centredCube F.blockSide, ∀ π : Equiv.Perm (Fin 4),
        unitDeviation (pathHolonomy (referenceFieldChain S V j) (refineSite e.1)
            (bondContour F.blockSide h π e.2) * (polarUnit (contourAverage (referenceFieldChain S V j) e))⁻¹) ≤
          C * s * levelScale F (j + 1) ^ 2) ∧
      ∀ j, j < F.top → ∀ e ∈ innerBonds S (j + 1), 0 ≤ 1 - ‖contourAverage (referenceFieldChain S V j) e‖ ∧
          1 - ‖contourAverage (referenceFieldChain S V j) e‖ ≤ C * s ^ 2 * levelScale F (j + 1) ^ 4

def formPlusGaugeDiff (S : Finset F.Cell) (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    F.Site 0 → Fin 4 → ℍ[ℝ] := fun x i => (u x i : ℍ[ℝ]) + covariantDiff (referenceFieldChain S V 0)
    (GaugeMap.gaugeMap S V (referenceFieldChain S V 0) (fun y k => u y k)) x i
/-- Uniform in the field and its volume, for sufficiently cold fields and
large odd block sides. The same constant works for all such sides. -/
abbrev UniformColdEstimate (P : ℝ → (F : BlockFrame) → Finset F.Cell → ℝ → F.GaugeField F.top → Prop) : Prop :=
  ∃ (c C : ℝ) (L₀ : ℕ), 0 < c ∧ 0 < C ∧ OnLargeColdTopFields L₀ c (P C)

abbrev OnClassWeights (F : BlockFrame) (P : F.Site 0 → F.SiteWeights → Prop) : Prop :=
  ∀ (φ : F.Cell → ℝ) (θ δ : ℝ) (p : F.Site 0), |θ| ≤ 1 / 8 → |δ| ≤ 1 / 8 →
    (∀ y y', |φ y - φ y'| ≤ |δ| * cellSupDist y y') → P p (classWeight F φ θ p)

def gaugeMapCurlBoundStatement : Prop :=
  UniformColdEstimate fun C F S s V =>
    ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, OnClassWeights F fun p w => ∀ z₀ ∈ S,
      cellBondNorm 4 S (w 0) (formPlusGaugeDiff S V u) z₀ + cellBondNorm 2 S (fun x => w 0 x / scaleRadius F 0 p x)
            (formPlusGaugeDiff S V u) z₀ ≤
        C * ∑ z ∈ cellBall S z₀ 22, (cellPlaquetteNorm 2 S (w 0) (linearizedCurl (referenceFieldChain S V 0) u) z +
            cellTopNorm S (w F.top) (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) z) +
        C * s * ∑ z ∈ cellBall S z₀ 22, cellBondNorm 4 S (w 0) (fun x i => u x i) z
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockAverages.Offsets
open scoped Matrix.Norms.L2Operator
open BlockAverages
variable {F' : BlockFrame}
def siteAtOffset (j : ℕ) (Y : F.Cell) (p : Fin 4 → ℤ) : F.Site j := cellCentre j Y + siteOfCoords j p
def WithinCellRadius (L n ρ j : ℕ) (p : Fin 4 → ℤ) : Prop := ∀ i, (L : ℤ) ^ j * |p i| ≤ (ρ : ℤ) * (L : ℤ) ^ n
structure ChartsAgreeAtOffsets (Y : F.Cell) (Y' : F'.Cell) (ρ : ℕ) (A : ChainChart F) (A' : ChainChart F') :
    Prop where
  fine : ∀ (p : Fin 4 → ℤ) (i : Fin 4), WithinCellRadius F.blockSide F.top ρ 0 p →
    A.fine (siteAtOffset 0 Y p) i = A'.fine (siteAtOffset 0 Y' p) i
  coarse : ∀ (j : ℕ) (p : Fin 4 → ℤ) (i : Fin 4), j + 1 < F.top → WithinCellRadius F.blockSide F.top ρ (j + 1) p →
    A.coarse j (siteAtOffset (j + 1) Y p) i = A'.coarse j (siteAtOffset (j + 1) Y' p) i
structure SupportedNear (S : Finset F.Cell) (Y : F.Cell) (ρ : ℕ) (A : ChainChart F) : Prop where
  fine : ∀ b ∈ innerBonds S 0, ρ < cellSupDist (enclosingCell b.1) Y → A.fine b.1 b.2 = 0
  coarse : ∀ (j : ℕ), j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), ρ < cellSupDist (enclosingCell b.1) Y →
    A.coarse j b.1 b.2 = 0
def chartSmul (χ : F.SiteWeights) (A : ChainChart F) : ChainChart F :=
  ⟨fun x i => χ 0 x • A.fine x i, fun j y i => χ (j + 1) y • A.coarse j y i⟩
def tentCutoff (F : BlockFrame) (Y : F.Cell) (ρ : ℝ) : F.SiteWeights :=
  fun _ x => max 0 (min 1 (ρ - (baseDistance x (cellCentre 0 Y) : ℝ) / (F.blockSide : ℝ) ^ F.top))
end YangMills.Construction.BlockAverages.Offsets

namespace YangMills.Construction.PatchFrames
open BlockAverages GaugeMap LatticeFractionalIntegration
def leadingTransport (S : Finset F.Cell) (V : F.GaugeField F.top) (s s' : F.Site 0) : UnitQuaternion :=
  polarUnit (quaternionPairing S (leadingFrame S V s) (leadingFrame S V s'))
end YangMills.Construction.PatchFrames

namespace YangMills.Construction.BlockAverages
def treeHolonomy (X : F.GaugeField F.depth) (x : F.Site F.depth) : UnitQuaternion :=
  pathHolonomy X (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) 1)
def gaugedBondElement (X : F.GaugeField F.depth) (k : F.Cell → UnitQuaternion) (V : F.GaugeField F.top)
    (b : F.Site F.depth × Fin 4) : UnitQuaternion :=
  k (enclosingCell b.1) * treeHolonomy X b.1 * X b.1 b.2 * (treeHolonomy X (b.1 + unitStep F.depth b.2))⁻¹ *
    (k (enclosingCell (b.1 + unitStep F.depth b.2)))⁻¹ *
      if IsCrossingBond b then (V (enclosingCell b.1) b.2)⁻¹ else 1
def bondChartCoord (R : F.FieldChain) (V : F.GaugeField F.top) (b : F.Site F.depth × Fin 4) (U : ChainChart F)
    (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : imaginaryQuaternions :=
  LumpContours.minimalLog (gaugedBondElement (chartField R U F.depth) (chartGauge R U F.top) (rotatedField v V) b)
def gaugedCellShare (a : ℝ) (S : Finset F.Cell) (Y : F.Cell) (X : F.FieldChain) (k : F.SiteGauge) : ℝ :=
  ∑ p ∈ innerPlaquettes S 0, (∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0) *
      (1 - ((plaquetteHolonomy (X 0) p : UnitQuaternion) : ℍ[ℝ]).re) +
    a * ∑ j ∈ Finset.range F.top, ∑ c ∈ innerBonds S (j + 1),
      ((if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
        (if enclosingCell (c.1 + unitStep (j + 1) c.2) = Y then (1 / 2 : ℝ) else 0)) *
      gaugedBlockFit (X j) (k (j + 1)) (X (j + 1)) c
def localCellShare (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) (Y : F.Cell)
    (U : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ :=
  gaugedCellShare a S Y (chartChain R U (rotatedField v V)) (chartGauge R U)
def topVariationAlong {ι : Type} [Fintype ι] (e : ι → F.Site F.top → Fin 4 → imaginaryQuaternions)
    (t : ι → ℝ) : F.Site F.top → Fin 4 → imaginaryQuaternions := fun y i => ∑ l, t l • e l y i
def topVariationNorm (B : Finset (F.Site F.top × Fin 4)) (e : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ :=
  ∑ b ∈ B, ‖e b.1 b.2‖
def localDirectionSize (S : Finset F.Cell) (R : F.FieldChain) (B : Finset (F.Site F.top × Fin 4)) (z : F.Cell)
    (A : ChainChart F) (e : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ :=
  localNorm S R A (oneSiteWeights F) z + topVariationNorm B e
theorem localDirectionSize_nonneg (S : Finset F.Cell) (R : F.FieldChain) (B : Finset (F.Site F.top × Fin 4))
    (z : F.Cell) (A : ChainChart F) (e : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    0 ≤ localDirectionSize S R B z A e := add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
def localIteratedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (Φ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E) (U : ChainChart F)
    (A : Fin m → ChainChart F) (e : Fin m → F.Site F.top → Fin 4 → imaginaryQuaternions) : E :=
  iteratedFDeriv ℝ m (fun t : Fin m → ℝ => Φ (chartShiftAlong U A t) (topVariationAlong e t)) 0 (fun l => Pi.single l 1)
structure IsLocalRepresentation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset F.Cell) (R : F.FieldChain)
    (z : F.Cell) (B : Finset (F.Site F.top × Fin 4)) (Ck : ℕ → ℝ) (U : ChainChart F)
    (Φ : ChainChart F → (F.Site F.top → Fin 4 → imaginaryQuaternions) → E) : Prop where
  congr_of_agree : ∀ U' U'' v, ChartEqOnBonds S U' U'' → Φ U' v = Φ U'' v
  analyticAt : ∀ {m : ℕ} (A : Fin m → ChainChart F) (e : Fin m → F.Site F.top → Fin 4 → imaginaryQuaternions),
    AnalyticAt ℝ (fun t : Fin m → ℝ => Φ (chartShiftAlong U A t) (topVariationAlong e t)) 0
  iteratedDeriv_le : ∀ (m : ℕ) (A : Fin m → ChainChart F) (e : Fin m → F.Site F.top → Fin 4 → imaginaryQuaternions),
    ‖localIteratedDeriv Φ U A e‖ ≤ Ck m * ∏ l, localDirectionSize S R B z (A l) (e l)

def topBondsAt (b : F.Site F.depth × Fin 4) : Finset (F.Site F.top × Fin 4) :=
  if IsCrossingBond b then {(enclosingCell b.1, b.2)} else ∅
def chartLocalityStatement : Prop := ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ (c : ℝ)
    (C : ℕ → ℝ), 0 < c ∧ (∀ k, 0 ≤ C k) ∧ OnColdTopFields L c fun F m S s V =>
    ∀ (U : ChainChart F) (b : F.Site F.depth × Fin 4), b ∈ chordBonds S → (enclosingCell b.1 ∈ S →
    localNorm S (referenceFieldChain S V) U (oneSiteWeights F) (enclosingCell b.1) ≤ c) → IsLocalRepresentation S
    (referenceFieldChain S V) (enclosingCell b.1) (topBondsAt b) C U (bondChartCoord (referenceFieldChain S V) V b)

def topBondsMeetingCell (S : Finset F.Cell) (Y : F.Cell) : Finset (F.Site F.top × Fin 4) :=
  (innerBonds S F.top).filter fun b => b.1 = Y ∨ b.1 + unitStep F.top b.2 = Y

def referenceChordNearOneStatement : Prop := ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ OnColdTopFields L c fun F m S s V => ∀ b ∈ chordBonds S,
    ‖((gaugedBondElement (referenceFieldChain S V F.depth) (fun _ => 1) V b : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C * s

abbrev LocalShareEstimates {F : BlockFrame} (a s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (U : ChainChart F) (Y : F.Cell) (Ck : ℕ → ℝ) : Prop :=
  IsLocalRepresentation S (referenceFieldChain S V) Y (topBondsMeetingCell S Y) Ck U
    (localCellShare a S (referenceFieldChain S V) V Y) ∧
  ∀ r : ℝ, 0 ≤ r → (Y ∈ S → s + localNorm S (referenceFieldChain S V) U (oneSiteWeights F) Y ≤ r) →
    |localCellShare a S (referenceFieldChain S V) V Y U fun _ _ => 0| ≤ Ck 0 * r ^ 2 ∧
    IsLocalRepresentation S (referenceFieldChain S V) Y (topBondsMeetingCell S Y)
      (fun n => if n = 1 then r * Ck 1 else Ck n) U (localCellShare a S (referenceFieldChain S V) V Y)

def cellShareIsLocalStatement : Prop := ∀ a : ℝ, 0 < a → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ (c : ℝ) (Ck : ℕ → ℝ),
    0 < c ∧ (∀ k, 0 ≤ Ck k) ∧ OnColdTopFields L c fun F m S s V => ∀ (U : ChainChart F) (Y : F.Cell),
    (Y ∈ S → localNorm S (referenceFieldChain S V) U (oneSiteWeights F) Y ≤ c) → LocalShareEstimates a s S V U Y Ck
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.TwistedTops
open BlockAverages
structure HasTopLocalBounds (θ CL s : ℝ) (S : Finset F.Cell) (V V' : F.GaugeField F.top)
    (U : ChainChart F) : Prop where
  gap_le : ∀ (j : ℕ), j < F.top → ∀ b ∈ innerBonds S j,
    normSubOne (chartField (referenceFieldChain S V) U j b.1 b.2 * (referenceFieldChain S V j b.1 b.2)⁻¹) ≤ CL * s
  misfit_le : ∀ (j : ℕ), j < F.top → ∀ b ∈ innerBonds S (j + 1),
    normSubOne (chartBondMisfit (referenceFieldChain S V) U V' j b) ≤ CL * s
end YangMills.Construction.TwistedTops

namespace YangMills.Construction.BlockAverages
open YangMills.Construction.GaugeMap YangMills.Construction.LatticeFractionalIntegration YangMills.Construction.FiniteDifferences
theorem siteOfCoords_add (j : ℕ) (a b : Lattice4) :
    siteOfCoords (F := F) j (a + b) = siteOfCoords j a + siteOfCoords j b := funext fun i => by
  simp [siteOfCoords]
theorem siteOfCoords_zero (j : ℕ) : siteOfCoords (F := F) j (0 : Lattice4) = 0 := funext fun i => by
  simp [siteOfCoords]
theorem siteOfCoords_neg (j : ℕ) (a : Lattice4) : siteOfCoords (F := F) j (-a) = - siteOfCoords j a := funext fun i => by
  simp [siteOfCoords]
theorem siteOfCoords_sub (j : ℕ) (a b : Lattice4) :
    siteOfCoords (F := F) j (a - b) = siteOfCoords j a - siteOfCoords j b := funext fun i => by
  simp [siteOfCoords]
theorem siteOfCoords_siteCoords {j : ℕ} (x : F.Site j) : siteOfCoords j (siteCoords x) = x := funext fun i => by
  simp [siteOfCoords, siteCoords]
theorem unitStep_eq (j : ℕ) (i : Fin 4) : unitStep (F := F) j i = siteOfCoords j (basisVector i) := rfl
theorem intCast_mul_eq_of_eq {p q : ℕ} {c a b : ℤ} (hq : (q : ℤ) = p * c) (h : (a : ZMod p) = (b : ZMod p)) :
    ((c * a : ℤ) : ZMod q) = ((c * b : ℤ) : ZMod q) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  rw [hq, mul_comm (p : ℤ), ← mul_sub]; exact mul_dvd_mul_left _ h
theorem period_zero_eq (j : ℕ) (hj : j ≤ F.top) (i : Fin 4) :
    ((F.period 0 i : ℕ) : ℤ) = (F.period j i : ℕ) * (F.blockSide : ℤ) ^ j := by
  have : F.top - 0 = (F.top - j) + j := by omega
  simp only [BlockFrame.period, this, pow_add, Nat.cast_mul, Nat.cast_pow, mul_assoc]
theorem period_eq_top_mul (j : ℕ) (hj : j ≤ F.top) (i : Fin 4) :
    ((F.period j i : ℕ) : ℤ) = (F.period F.top i : ℕ) * (F.blockSide : ℤ) ^ (F.top - j) := by
  simp [BlockFrame.period]
theorem period_eq_succ_mul (j : ℕ) (hj : j + 1 ≤ F.top) (i : Fin 4) :
    ((F.period j i : ℕ) : ℤ) = (F.period (j + 1) i : ℕ) * (F.blockSide : ℤ) := by
  have : F.top - j = (F.top - (j + 1)) + 1 := by omega
  simp only [BlockFrame.period, this, pow_succ, Nat.cast_mul, Nat.cast_pow, mul_assoc]
theorem siteCoords_add_cast {j : ℕ} (x : F.Site j) (a : Lattice4) (i : Fin 4) :
    ((siteCoords (x + siteOfCoords j a) i : ℤ) : ZMod (F.period j i)) =
      ((siteCoords x i + a i : ℤ) : ZMod (F.period j i)) := by simp [siteCoords, siteOfCoords]
theorem siteCoords_cast {j : ℕ} (a : Lattice4) (i : Fin 4) :
    ((siteCoords (siteOfCoords (F := F) j a) i : ℤ) : ZMod (F.period j i)) =
      ((a i : ℤ) : ZMod (F.period j i)) := by simp [siteCoords, siteOfCoords]
-- All three lifts are multiplication of coordinates by the ratio of the periods.
private theorem scaled_siteCoords_add {j k : ℕ} {c : ℤ} (h : ∀ i, (F.period k i : ℤ) = F.period j i * c)
    (x : F.Site j) (a : Lattice4) : siteOfCoords (F := F) k (fun i => c * siteCoords (x + siteOfCoords j a) i) =
      siteOfCoords k (fun i => c * siteCoords x i) + siteOfCoords k (fun i => c * a i) := funext fun i => by
  simp only [siteOfCoords, Pi.add_apply, ← Int.cast_add, ← mul_add]
  exact intCast_mul_eq_of_eq (h i) (siteCoords_add_cast x a i)
theorem baseSite_add (j : ℕ) (hj : j ≤ F.top) (x : F.Site j) (a : Lattice4) :
    baseSite (x + siteOfCoords j a) = baseSite x + siteOfCoords 0 (fun i => (F.blockSide : ℤ) ^ j * a i) :=
  scaled_siteCoords_add (F := F) (period_zero_eq (F := F) j hj) x a
theorem baseSite_refineSite (j : ℕ) (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) :
    baseSite (refineSite y) = baseSite y := funext fun i => by
  have h := intCast_mul_eq_of_eq (period_zero_eq j (by omega) i)
    (siteCoords_cast (F := F) (j := j) (fun i => (F.blockSide : ℤ) * siteCoords y i) i)
  simp only [baseSite, refineSite, siteOfCoords] at h ⊢; rw [h, ← mul_assoc, ← pow_succ]
theorem refineSite_add (j : ℕ) (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) (a : Lattice4) :
    refineSite (y + siteOfCoords (j + 1) a) = refineSite y + siteOfCoords j (fun i => (F.blockSide : ℤ) * a i) :=
  scaled_siteCoords_add (F := F) (period_eq_succ_mul (F := F) j hj) y a
theorem cellCentre_add (j : ℕ) (hj : j ≤ F.top) (z : F.Cell) (a : Lattice4) : cellCentre j (z + siteOfCoords F.top a) =
      cellCentre j z + siteOfCoords j (fun i => (F.blockSide : ℤ) ^ (F.top - j) * a i) :=
  scaled_siteCoords_add (F := F) (period_eq_top_mul (F := F) j hj) z a
theorem cellCentre_top (z : F.Cell) : cellCentre F.top z = z := by
  simpa only [cellCentre, Nat.sub_self, pow_zero, one_mul] using siteOfCoords_siteCoords z
theorem baseSite_cellCentre (j : ℕ) (hj : j ≤ F.top) (z : F.Cell) :
    baseSite (cellCentre j z) = cellCentre 0 z := funext fun i => by
  have h := intCast_mul_eq_of_eq (period_zero_eq j hj i)
    (siteCoords_cast (F := F) (j := j) (fun i => (F.blockSide : ℤ) ^ (F.top - j) * siteCoords z i) i)
  simp only [baseSite, cellCentre, siteOfCoords] at h ⊢
  rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, Nat.sub_zero]
private theorem valMinAbs_scale {n m : ℕ} (hm : 0 < m) (v : ZMod n) :
    (((m : ℤ) * v.valMinAbs : ℤ) : ZMod (n * m)).valMinAbs = m * v.valMinAbs := by
  rcases eq_zero_or_neZero n with rfl | hn
  · rw [Nat.zero_mul]; exact Int.cast_id
  letI : NeZero (n * m) := ⟨mul_ne_zero (NeZero.ne n) hm.ne'⟩
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩ <;> rw [Nat.cast_mul]
  · linarith only [mul_lt_mul_of_pos_left v.valMinAbs_mem_Ioc.1 hm']
  · linarith only [mul_le_mul_of_nonneg_left v.valMinAbs_mem_Ioc.2 hm'.le]
theorem valMinAbs_cellCentre_sub {j : ℕ} (hL : 0 < F.blockSide) (w d : F.Cell) (i : Fin 4) :
    (cellCentre j w i - cellCentre j d i).valMinAbs = (F.blockSide : ℤ) ^ (F.top - j) * (w i - d i).valMinAbs := by
  have hcast : ((siteCoords w i - siteCoords d i : ℤ) : ZMod (F.period F.top i)) =
      (((w i - d i).valMinAbs : ℤ) : ZMod (F.period F.top i)) := by
    simp [siteCoords, ZMod.coe_valMinAbs]
  have hper : (F.period j i : ℤ) = F.period F.top i * (F.blockSide : ℤ) ^ (F.top - j) := by simp [BlockFrame.period]
  simp only [cellCentre, siteOfCoords, ← Int.cast_sub, ← mul_sub]; rw [intCast_mul_eq_of_eq hper hcast]
  have hp : F.period j i = F.period F.top i * F.blockSide ^ (F.top - j) := by exact_mod_cast hper
  have hh := valMinAbs_scale (m := F.blockSide ^ (F.top - j)) (pow_pos hL _) (w i - d i)
  rw [← hp] at hh; simpa only [Nat.cast_pow] using hh
theorem natAbs_valMinAbs_cellCentre_sub {j : ℕ} (hL : 0 < F.blockSide) (w d : F.Cell) (i : Fin 4) :
    ((cellCentre j w i - cellCentre j d i).valMinAbs).natAbs =
      F.blockSide ^ (F.top - j) * ((w i - d i).valMinAbs).natAbs := by
  rw [valMinAbs_cellCentre_sub hL, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
theorem supDistance_cellCentre {j : ℕ} (hj : j ≤ F.top) (hL : 0 < F.blockSide) (w d : F.Cell) :
    (Finset.univ.sup fun i : Fin 4 => ((cellCentre j w i - cellCentre j d i).valMinAbs).natAbs) =
      F.blockSide ^ (F.top - j) * cellSupDist w d := by
  simp only [natAbs_valMinAbs_cellCentre_sub hL, cellSupDist]; rw [Finset.mul_sup₀]
theorem valMinAbs_intCast_of_small {p : ℕ} {A : ℤ} (h : p = 0 ∨ 2 * |A| < p) : ((A : ZMod p)).valMinAbs = A := by
  rcases h with rfl | h
  · rfl
  have := abs_nonneg A
  haveI : NeZero p := ⟨by omega⟩
  have := neg_le_abs A; have := le_abs_self A
  exact (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by omega, by omega⟩
theorem AgreeingPairs.valMinAbs_of_bounded_offset (hL : 0 < F.blockSide) {ρ : ℕ}
    (hs : ∀ i, F.extent i = 0 ∨ 2 * ρ + 2 < F.extent i)
    (j : ℕ) (i : Fin 4) {a : ℤ} (ha : |a| ≤ (ρ : ℤ) * (F.blockSide : ℤ) ^ (F.top - j)) :
    ((a : ZMod (F.period j i))).valMinAbs = a := by
  apply valMinAbs_intCast_of_small; rcases hs i with hz | h
  · left; simp [BlockFrame.period, hz]
  · right
    have hp : (0 : ℤ) < (F.blockSide : ℤ) ^ (F.top - j) := by positivity
    have he : 2 * (ρ : ℤ) + 2 < F.extent i := by exact_mod_cast h
    simp only [BlockFrame.period, Nat.cast_mul, Nat.cast_pow]; nlinarith [mul_lt_mul_of_pos_right he hp]
theorem valMinAbs_of_small_top_offset {r : ℕ} (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) (i : Fin 4) {A : ℤ}
    (hA : |A| ≤ (r : ℤ) + 1) : ((A : ZMod (F.period F.top i))).valMinAbs = A := by
  apply valMinAbs_intCast_of_small; rw [F.top_period_eq_extent i]
  rcases hs i with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)
theorem siteOfCoords_top_injective_on_ball {r : ℕ} (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) {a b : Fin 4 → ℤ}
    (ha : ∀ i, |a i| ≤ (r : ℤ)) (hb : ∀ i, |b i| ≤ (r : ℤ))
    (h : siteOfCoords (F := F) F.top a = siteOfCoords F.top b) : a = b := funext fun i => by
  have hval := congrArg ZMod.valMinAbs (congrFun h i); simp only [siteOfCoords] at hval
  rwa [valMinAbs_of_small_top_offset hs i (by linarith [ha i]),
    valMinAbs_of_small_top_offset hs i (by linarith [hb i])] at hval
theorem centeredSite_injective {j l M : ℕ} (hM : 0 < M) (hper : ∀ i, (F.period j i : ℤ) = (F.period l i : ℤ) * M)
    {y y' : F.Site l} {u v : Lattice4} (hu : u ∈ centredCube M) (hv : v ∈ centredCube M)
    (e : siteOfCoords j (fun i => (M : ℤ) * siteCoords y i) + siteOfCoords j u =
    (siteOfCoords j (fun i => (M : ℤ) * siteCoords y' i) + siteOfCoords j v : F.Site j)) : y = y' ∧ u = v := by
  have key (i) : y i = y' i ∧ u i = v i := by
    have hi := congrFun e i; simp only [siteOfCoords, Pi.add_apply] at hi
    rw [← Int.cast_add, ← Int.cast_add, ZMod.intCast_eq_intCast_iff_dvd_sub, hper i] at hi; obtain ⟨w, hw⟩ := hi
    have hy : siteCoords y' i = (F.period l i : ℤ) * w + siteCoords y i :=
      OddRadixDigits.uniqueQuotient (B := (M : ℤ)) (r := v i) (r' := u i)
        (by exact_mod_cast hM) (by have := centredCube_mem_abs.1 hv i; omega)
        (by have := centredCube_mem_abs.1 hu i; omega) (by linear_combination hw)
    have cy := congrFun (siteOfCoords_siteCoords y) i
    have cy' := congrFun (siteOfCoords_siteCoords y') i; simp only [siteOfCoords] at cy cy'
    rw [← cy, ← cy', ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨⟨w, sub_eq_iff_eq_add.2 hy⟩, by linear_combination (M : ℤ) * hy - hw⟩
  exact ⟨funext fun i => (key i).1, funext fun i => (key i).2⟩
theorem cellCentre_offset_injective (hL : 0 < F.blockSide) {j : ℕ} {y y' : F.Cell} {u v : Lattice4}
    (hu : u ∈ centredCube (F.blockSide ^ (F.top - j))) (hv : v ∈ centredCube (F.blockSide ^ (F.top - j)))
    (e : cellCentre j y + siteOfCoords j u = cellCentre j y' + siteOfCoords j v) : y = y' ∧ u = v := by
  refine centeredSite_injective (j := j) (pow_pos hL _) (fun i => by simp [BlockFrame.period]) hu hv ?_
  simpa only [cellCentre, Nat.cast_pow] using e

theorem centeredSite_remainder {j l M : ℕ} (hM : Odd M)
    (hper : ∀ i, (F.period j i : ℤ) = (F.period l i : ℤ) * M) (x : F.Site j) :
    let q := fun i => (siteCoords x i + ((M : ℤ) - 1) / 2) / M
    ∃ r ∈ centredCube M, x =
      siteOfCoords j (fun i => (M : ℤ) * siteCoords (siteOfCoords l q : F.Site l) i) + siteOfCoords j r := by
  dsimp only
  let q := fun i => (siteCoords x i + ((M : ℤ) - 1) / 2) / M
  refine ⟨fun i => siteCoords x i - (M : ℤ) * q i, centredCube_mem_abs.2
    (fun i => OddRadixDigits.quotient_residual_bound hM (siteCoords x i)), ?_⟩
  funext i
  change x i = (((M : ℤ) * siteCoords (siteOfCoords l q : F.Site l) i : ℤ) : ZMod (F.period j i)) +
    ((siteCoords x i - (M : ℤ) * q i : ℤ) : ZMod (F.period j i))
  rw [intCast_mul_eq_of_eq (hper i) (siteCoords_cast (F := F) (j := l) q i), ← Int.cast_add]
  rw [add_comm, sub_add_cancel]; simp [siteCoords]

theorem exists_offset_from_enclosingCell (hL : Odd F.blockSide) {j : ℕ} (x : F.Site j) :
    ∃ o ∈ centredCube (F.blockSide ^ (F.top - j)), x = cellCentre j (enclosingCell x) + siteOfCoords j o := by
  have hp (i) : (F.period j i : ℤ) = (F.period F.top i : ℤ) * ((F.blockSide ^ (F.top - j) : ℕ) : ℤ) := by
    simp [BlockFrame.period]
  simpa only [cellCentre, enclosingCell, Nat.cast_pow] using centeredSite_remainder hL.pow hp x

theorem centredCube_depth_valMinAbs {o : Fin 4 → ℤ} (ho : o ∈ centredCube F.blockSide) (i : Fin 4) :
    ((o i : ZMod (F.period F.depth i))).valMinAbs = o i := by
  apply valMinAbs_intCast_of_small
  have hp : F.period F.depth i = F.extent i * F.blockSide := by simp [BlockFrame.period, BlockFrame.top]
  by_cases hz : F.extent i = 0
  · exact Or.inl (by simp [hp, hz])
  · have hle : F.blockSide ≤ F.period F.depth i := by
      rw [hp]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hz)
    have := centredCube_mem_abs.1 ho i
    exact Or.inr (by omega)

theorem centeredOffset_after_translation (x : F.Site F.depth) {o : Fin 4 → ℤ} (ho : o ∈ centredCube F.blockSide) :
    (fun i => ((x + siteOfCoords F.depth o - x : F.Site F.depth) i).valMinAbs) = o := funext fun i => by
  simpa only [add_sub_cancel_left, siteOfCoords] using centredCube_depth_valMinAbs ho i

theorem centeredOffsets_after_translation (hsize : ∀ i, 2 ≤ F.extent i) (x : F.Site F.depth)
    {u v : Fin 4 → ℤ} (hu : u ∈ centredCube F.blockSide) (hv : v ∈ centredCube F.blockSide) :
    (fun i => (((x + siteOfCoords F.depth v) - (x + siteOfCoords F.depth u) : F.Site F.depth) i).valMinAbs) = v - u := by
  funext i; rw [add_sub_add_left_eq_sub, ← siteOfCoords_sub]
  simp only [siteOfCoords, Pi.sub_apply]; apply valMinAbs_intCast_of_small
  have hper : 2 * F.blockSide ≤ F.period F.depth i := by
    simpa [BlockFrame.period, BlockFrame.top] using Nat.mul_le_mul_right F.blockSide (hsize i)
  have hu' := centredCube_mem_abs.1 hu i; have hv' := centredCube_mem_abs.1 hv i
  have := abs_sub (v i) (u i)
  exact Or.inr (by omega)

theorem cellOffset_of_centered_decomposition {x : F.Site F.depth} {o : Fin 4 → ℤ} (ho : o ∈ centredCube F.blockSide)
    (he : x = cellCentre F.depth (enclosingCell x) + siteOfCoords F.depth o) : cellOffset x = o := by
  funext i; change ((x - cellCentre F.depth (enclosingCell x)) i).valMinAbs = o i
  simpa only [sub_eq_of_eq_add' he, siteOfCoords] using centredCube_depth_valMinAbs ho i

-- Cutoffs
theorem cutoffProfile_neg (t : ℝ) : cutoffProfile (-t) = cutoffProfile t := by simp [cutoffProfile, abs_neg]
theorem cutoffProfile_eq_one {t : ℝ} (h : |t| ≤ 0.6) : cutoffProfile t = 1 := by
  apply Real.smoothTransition.one_of_one_le; exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
theorem cutoffProfile_eq_zero {t : ℝ} (h : 0.9 ≤ |t|) : cutoffProfile t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg <;> linarith
theorem abs_lt_of_cutoffProfile_ne_zero {t : ℝ} (h : cutoffProfile t ≠ 0) : |t| < 0.9 :=
  Decidable.byContradiction fun hc => h (cutoffProfile_eq_zero (not_lt.1 hc))
theorem cutoffProfile_nonneg (t : ℝ) : 0 ≤ cutoffProfile t := Real.smoothTransition.nonneg _
theorem cutoffProfile_le_one (t : ℝ) : cutoffProfile t ≤ 1 := Real.smoothTransition.le_one _
theorem cutoffProfile_contDiff : ContDiff ℝ (⊤ : ℕ∞) cutoffProfile := by
  let g (t : ℝ) := Real.smoothTransition ((0.9 - t) / 0.3)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by unfold g; exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have one (x : ℝ) (hx : x ≤ 0) : g x = 1 := by
    apply Real.smoothTransition.one_of_one_le; exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have e : cutoffProfile = fun t => g t * g (-t) := funext fun t => by
    rcases le_total 0 t with h | h
    · rw [one _ (neg_nonpos.mpr h), mul_one, cutoffProfile, abs_of_nonneg h]
    · rw [one _ h, one_mul, cutoffProfile, abs_of_nonpos h]
  rw [e]; exact hg.mul (hg.comp contDiff_neg)
theorem cutoffProfile_hasCompactSupport : HasCompactSupport cutoffProfile := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-0.9 : ℝ)) (b := 0.9)) fun t ht => ?_
  have h : ¬ |t| ≤ 0.9 := fun h => ht (abs_le.mp h); exact cutoffProfile_eq_zero (lt_of_not_ge h).le
theorem _root_.YangMills.Construction.FiniteDifferences.DerivBound.mono {k : ℕ} {M M' : ℝ} {g : ℝ → ℝ}
    (hM : M ≤ M') (h : DerivBound k M g) : DerivBound k M' g := by
  induction k generalizing g with
  | zero => exact fun t => (h t).trans hM
  | succ k ih => exact ⟨fun t => (h.1 t).trans hM, h.2.1, ih h.2.2⟩
theorem exists_derivBound (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) : ∃ M, DerivBound k M g := by
  obtain ⟨M0, hM0⟩ := hc.exists_bound_of_continuous hg.continuous
  induction k generalizing g M0 with
  | zero => exact ⟨M0, fun t => by simpa using hM0 t⟩
  | succ k ih =>
    have hd := (contDiff_infty_iff_deriv.1 hg)
    obtain ⟨M1, hM1⟩ := hc.deriv.exists_bound_of_continuous hd.2.continuous
    obtain ⟨M, hM⟩ := ih hd.2 hc.deriv M1 hM1
    exact ⟨max M0 M, fun t => ((by simpa using hM0 t : |g t| ≤ M0)).trans (le_max_left _ _), hd.1,
      hM.mono (le_max_right _ _)⟩
def cutoffBound : ℝ :=
  max 1 (Classical.choose (exists_derivBound 3 cutoffProfile_contDiff cutoffProfile_hasCompactSupport))
theorem one_le_cutoffBound : 1 ≤ cutoffBound := le_max_left _ _
theorem cutoffProfile_derivBound : DerivBound 3 cutoffBound cutoffProfile := (Classical.choose_spec
    (exists_derivBound 3 cutoffProfile_contDiff cutoffProfile_hasCompactSupport)).mono (le_max_right _ _)
theorem mem_signVectors {e : Fin 4 → ℤ} : e ∈ signVectors ↔ ∀ i, e i = 1 ∨ e i = -1 := by
  simp only [signVectors, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]; constructor
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · exact fun he => ⟨e 0, he 0, e 1, he 1, e 2, he 2, e 3, he 3, funext fun i => by fin_cases i <;> rfl⟩
theorem closedOrthant_signs (S : Finset F.Cell) (z : F.Cell) (i : Fin 4) :
    closedOrthant S z i = 1 ∨ closedOrthant S z i = -1 := by
  unfold closedOrthant; generalize hfind : List.find? _ signVectors = r
  cases r with
  | none => simp
  | some e => exact mem_signVectors.mp (List.mem_of_find?_eq_some hfind) i
theorem abs_closedOrthant {S : Finset F.Cell} {z : F.Cell} (i : Fin 4) : |closedOrthant S z i| = 1 := by
  rcases closedOrthant_signs S z i with h | h <;> simp [h]
section Local
variable (S : Finset F.Cell) (z : F.Cell)
def localCell (v : Lattice4) : F.Cell := z + siteOfCoords F.top (fun i => closedOrthant S z i * v i)
theorem localCell_zero : localCell S z 0 = z := funext fun i => by simp [localCell, siteOfCoords]
def localCutoff (F : BlockFrame) (v x : Lattice4) : ℝ :=
  ∏ i, cutoffProfile (((x i - (cellSideLength F - 1) / 2 - cellSideLength F * v i : ℤ) : ℝ) / (F.blockSide : ℝ) ^ F.top)
theorem patchSite_sub_cellCentre (x v : Lattice4) (i : Fin 4) : (patchSite S z x - cellCentre 0 (localCell S z v)) i =
      ((closedOrthant S z i * (x i - (cellSideLength F - 1) / 2 - cellSideLength F * v i) : ℤ) :
        ZMod (F.period 0 i)) := by
  have h := cellCentre_add 0 (Nat.zero_le _) z (fun i => closedOrthant S z i * v i)
  simp only [localCell, patchSite, h, Pi.sub_apply, Pi.add_apply, siteOfCoords, Nat.sub_zero, cellSideLength]
  push_cast; ring
variable {S z}
theorem valMinAbs_of_level_offset (hamb : IsAdmissibleAmbient F) (j : ℕ) (i : Fin 4) {A : ℤ}
    (hA : |A| < 32 * (F.blockSide : ℤ) ^ (F.top - j)) : ((A : ZMod (F.period j i))).valMinAbs = A := by
  apply valMinAbs_intCast_of_small; rcases hamb with h | h
  · left; simp [BlockFrame.period, h i]
  · right
    have hsize := mul_le_mul_of_nonneg_right (show (64 : ℤ) ≤ F.extent i by exact_mod_cast h i)
      (show (0 : ℤ) ≤ (F.blockSide : ℤ) ^ (F.top - j) by positivity)
    simp only [BlockFrame.period, Nat.cast_mul, Nat.cast_pow]; linarith
theorem blockScale_pos (F : BlockFrame) (hL : 0 < F.blockSide) : 0 < (F.blockSide : ℝ) ^ F.top :=
  pow_pos (Nat.cast_pos.mpr hL) _
theorem cellSideLength_pos (hL : 0 < F.blockSide) : 0 < cellSideLength F := by unfold cellSideLength; positivity
theorem patch_offset_valMinAbs (hamb : IsAdmissibleAmbient F) (hL : 0 < F.blockSide) {x v : Lattice4}
    (hx : ∀ i, -(10 * cellSideLength F) ≤ x i ∧ x i < 21 * cellSideLength F)
    (hv : ∀ i, -11 ≤ v i ∧ v i ≤ 21) (i : Fin 4) : ((patchSite S z x - cellCentre 0 (localCell S z v)) i).valMinAbs =
      closedOrthant S z i * (x i - (cellSideLength F - 1) / 2 - cellSideLength F * v i) := by
  have hN := cellSideLength_pos (F := F) hL
  rw [patchSite_sub_cellCentre]; apply valMinAbs_of_level_offset hamb 0 i
  rw [abs_mul, abs_closedOrthant, one_mul, abs_lt]
  change -(32 * cellSideLength F) < _ ∧ _ < 32 * cellSideLength F
  have h1 := hx i; have a1 := mul_le_mul_of_nonneg_left (hv i).2 hN.le
  have a2 := mul_le_mul_of_nonneg_left (hv i).1 hN.le
  constructor <;> omega
theorem cellCutoff_eq_localCutoff (hamb : IsAdmissibleAmbient F) (hL : 0 < F.blockSide) {x v : Lattice4}
    (hx : ∀ i, -(10 * cellSideLength F) ≤ x i ∧ x i < 21 * cellSideLength F) (hv : ∀ i, -11 ≤ v i ∧ v i ≤ 21) :
    cellCutoff (patchSite S z x) (localCell S z v) = localCutoff F v x := by
  refine Finset.prod_congr rfl fun i _ => ?_; rw [patch_offset_valMinAbs hamb hL (S := S) (z := z) hx hv i]
  rcases closedOrthant_signs S z i with h | h <;> simp only [h, one_mul, neg_one_mul, Int.cast_neg, neg_div, cutoffProfile_neg]
theorem mem_sitesOfCells {S : Finset F.Cell} {j : ℕ} {x : F.Site j} : x ∈ sitesOfCells S j ↔
      ∃ y ∈ S, ∃ h ∈ centredCube (F.blockSide ^ (F.top - j)), x = cellCentre j y + siteOfCoords j h := by
  simp only [sitesOfCells, Finset.mem_biUnion, Finset.mem_image, eq_comm]
end Local

theorem mem_sitesOfCells_of_all_cells (hodd : Odd F.blockSide) {S : Finset F.Cell}
    (hS : ∀ z : F.Cell, z ∈ S) {j : ℕ} (x : F.Site j) : x ∈ sitesOfCells S j := by
  exact mem_sitesOfCells.2 ⟨enclosingCell x, hS _, exists_offset_from_enclosingCell hodd x⟩

variable {S : Finset F.Cell} {z : F.Cell}
-- Index
theorem abs_lt_cellSideLength_of_cutoff {t : ℤ} (hL : 0 < F.blockSide)
    (h : cutoffProfile ((t : ℝ) / (F.blockSide : ℝ) ^ F.top) ≠ 0) : |t| < cellSideLength F := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  have ht := (abs_lt_of_cutoffProfile_ne_zero h).trans (by norm_num : (0.9 : ℝ) < 1)
  rw [show (F.blockSide : ℝ) ^ F.top = (cellSideLength F : ℝ) by simp [cellSideLength],
    abs_div, abs_of_pos hN, div_lt_iff₀ hN, one_mul] at ht
  exact_mod_cast ht
theorem cellCutoff_displacement_lt (hL : 0 < F.blockSide) {s : F.Site 0} {y : F.Cell}
    (hb : cellCutoff s y ≠ 0) (i : Fin 4) : |((s - cellCentre 0 y) i).valMinAbs| < cellSideLength F :=
  abs_lt_cellSideLength_of_cutoff hL ((Finset.prod_ne_zero_iff.1 hb) i (Finset.mem_univ i))
theorem cellSideLength_half (hodd : Odd F.blockSide) :
    0 ≤ (cellSideLength F - 1) / 2 ∧ 2 * ((cellSideLength F - 1) / 2) + 1 = cellSideLength F := by
  have h1 : Odd (cellSideLength F) := (show Odd (F.blockSide : ℤ) by exact_mod_cast hodd).pow
  obtain ⟨k, hk⟩ := h1
  have hp := cellSideLength_pos (F := F) (hodd.pos : 0 < F.blockSide)
  constructor <;> omega
-- Signs
theorem abs_closedOrthant_le_one (S : Finset F.Cell) (z : F.Cell) (i : Fin 4) :
    |closedOrthant S z i| ≤ 1 := (abs_closedOrthant i).le
theorem closedOrthant_spec {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) (z : F.Cell) :
    (∀ i, closedOrthant S z i = 1 ∨ closedOrthant S z i = -1) ∧ IsOrthantClosedNear S z (closedOrthant S z) := by
  refine ⟨closedOrthant_signs S z, ?_⟩; obtain ⟨eps, he, hc⟩ := hreg z
  have hcl : IsOrthantClosedNear S z eps := fun q hq hd h hh hb =>
    hc q hq (hd.trans hm) h hh (fun i => (hb i).trans (by exact_mod_cast hm))
  have hsome : (signVectors.find? fun e => decide (IsOrthantClosedNear S z e)).isSome := by
    rw [List.find?_isSome]; exact ⟨eps, mem_signVectors.mpr he, by simpa using hcl⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
  rw [(show closedOrthant S z = r from by simp [closedOrthant, hr])]; simpa using List.find?_some hr
theorem closedOrthant_mul_self (i : Fin 4) : closedOrthant S z i * closedOrthant S z i = 1 := by
  rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> norm_num
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.PatchPoints
open BlockAverages GaugeMap LatticeFractionalIntegration
variable {S : Finset F.Cell} {z : F.Cell}
theorem patchChart_patchSite (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {a : Lattice4} (ha : ∀ i, -(10 * cellSideLength F) ≤ a i ∧ a i < 21 * cellSideLength F) :
    patchChart S z (patchSite S z a) = a := funext fun i => by
  have hv := patch_offset_valMinAbs hamb hodd.pos (v := 0) (S := S) (z := z) ha (by intro i; simp) i
  simp only [localCell_zero, Pi.zero_apply, mul_zero, sub_zero] at hv
  rw [patchChart, hv, ← mul_assoc, closedOrthant_mul_self, one_mul, sub_add_cancel]
theorem patchSite_patchChart (s : F.Site 0) : patchSite S z (patchChart S z s) = s := funext fun i => by
  simp only [patchSite, patchChart, siteOfCoords, Pi.add_apply]
  rw [add_sub_cancel_right, ← mul_assoc, closedOrthant_mul_self, one_mul, ZMod.coe_valMinAbs]; simp
theorem eq_add_siteOfCoords_cellDisplacement (y y' : F.Cell) :
    y' = y + siteOfCoords F.top (cellDisplacement y y') := funext fun i => by
  simp only [siteOfCoords, cellDisplacement, Pi.add_apply, Pi.sub_apply, ZMod.coe_valMinAbs]; ring
theorem localCell_signedOffset (S : Finset F.Cell) (z y : F.Cell) :
    localCell S z (fun i => closedOrthant S z i * cellDisplacement z y i) = y := by
  simp only [localCell, ← mul_assoc, closedOrthant_mul_self, one_mul]
  exact (eq_add_siteOfCoords_cellDisplacement z y).symm
theorem patchChart_cellCentre (hL : 0 < F.blockSide) (S : Finset F.Cell) (z y : F.Cell) (i : Fin 4) :
    patchChart S z (cellCentre 0 y) i =
      closedOrthant S z i * cellDisplacement z y i * cellSideLength F + (cellSideLength F - 1) / 2 := by
  simp only [patchChart, Pi.sub_apply, valMinAbs_cellCentre_sub hL, Nat.sub_zero, cellSideLength, cellDisplacement]
  ring
/-- Inside the period margin, chart coordinates translate by the signed displacement. -/
theorem patchChart_shift (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {s t : F.Site 0} {u : ℤ} (i : Fin 4)
    (hr : -(30 * cellSideLength F) ≤ patchChart S z s i ∧ patchChart S z s i < 31 * cellSideLength F)
    (hu : |u| ≤ cellSideLength F) (ht : t i = s i + (u : ZMod (F.period 0 i))) :
    patchChart S z t i = patchChart S z s i + closedOrthant S z i * u := by
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  let d := ((s - cellCentre 0 z) i).valMinAbs
  have hb : |d + u| < 32 * cellSideLength F := by
    have ha : -(30 * cellSideLength F) ≤ closedOrthant S z i * d + (cellSideLength F - 1) / 2 ∧
        closedOrthant S z i * d + (cellSideLength F - 1) / 2 < 31 * cellSideLength F := hr
    have := abs_le.1 hu
    rcases closedOrthant_signs S z i with hs | hs <;> rw [hs] at ha <;> rw [abs_lt] <;> constructor <;> omega
  have e : (t - cellCentre 0 z) i = ((d + u : ℤ) : ZMod (F.period 0 i)) := by
    simp only [d, Pi.sub_apply, ht, Int.cast_add, ZMod.coe_valMinAbs]; abel
  rw [patchChart, e, valMinAbs_of_level_offset hamb 0 i hb]; simp only [patchChart, d]; ring
theorem patchChart_add_offset (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {s : F.Site 0} (hr : ∀ i, -(10 * cellSideLength F) ≤ patchChart S z s i ∧
      patchChart S z s i < 21 * cellSideLength F) {u : Lattice4} (hu : ∀ i, |u i| ≤ cellSideLength F) :
    patchChart S z (s + siteOfCoords 0 u) = fun i => patchChart S z s i + closedOrthant S z i * u i := by
  funext i; have hi := hr i
  exact patchChart_shift hamb hodd (S := S) (z := z) (s := s) (t := s + siteOfCoords 0 u) i
    (by constructor <;> omega) (hu i) rfl
theorem patchChart_sub (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {a : Lattice4} (ha : ∀ i, -(10 * cellSideLength F) ≤ a i ∧ a i < 21 * cellSideLength F)
    {p : F.Site 0} (i : Fin 4) (h : |((patchSite S z a - p) i).valMinAbs| ≤ cellSideLength F) :
    a i - patchChart S z p i = closedOrthant S z i * ((patchSite S z a - p) i).valMinAbs := by
  have hi := ha i
  have eq := patchChart_shift hamb hodd (S := S) (z := z) (s := patchSite S z a) (t := p)
    (u := -((patchSite S z a - p) i).valMinAbs) i
    (by rw [patchChart_patchSite hamb hodd (S := S) (z := z) ha]; constructor <;> omega)
    (by rwa [abs_neg]) (by rw [Int.cast_neg, ZMod.coe_valMinAbs, Pi.sub_apply]; abel)
  rw [patchChart_patchSite hamb hodd (S := S) (z := z) ha, mul_neg] at eq; rw [eq]; abel
end YangMills.Construction.PatchPoints

namespace YangMills.Construction.BlockAverages
open GaugeMap LatticeFractionalIntegration FiniteDifferences
section
variable {S : Finset F.Cell} {z : F.Cell}
theorem exists_localCell_of_cellCutoff_ne_zero (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {x : Lattice4} (hx : ∀ i, -(10 * cellSideLength F) ≤ x i ∧ x i < 21 * cellSideLength F) {y : F.Cell}
    (hb : cellCutoff (patchSite S z x) y ≠ 0) : ∃ v : Lattice4, (∀ i, -11 ≤ v i ∧ v i ≤ 21) ∧ y = localCell S z v := by
  let v : Lattice4 := fun i => closedOrthant S z i * cellDisplacement z y i
  refine ⟨v, fun i => ?_, (PatchPoints.localCell_signedOffset S z y).symm⟩
  have hN := cellSideLength_pos (F := F) hodd.pos
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  have ht := cellCutoff_displacement_lt hodd.pos hb i
  have hdist : |x i - (v i * cellSideLength F + (cellSideLength F - 1) / 2)| < cellSideLength F := by
    dsimp only [v]
    rw [← PatchPoints.patchChart_cellCentre hodd.pos S z y i,
      PatchPoints.patchChart_sub hamb hodd (S := S) (z := z) hx i ht.le, abs_mul, abs_closedOrthant, one_mul]
    exact ht
  have := hx i; obtain ⟨hl, hu⟩ := abs_lt.1 hdist
  constructor
  · by_contra! h
    have := mul_le_mul_of_nonneg_right (show v i ≤ -12 by omega) hN.le; omega
  · by_contra! h
    have := mul_le_mul_of_nonneg_right (show 22 ≤ v i by omega) hN.le; omega
theorem cellCutoff_self (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (y : F.Cell) {h : Lattice4}
    (hh : h ∈ centredCube (F.blockSide ^ F.top)) : cellCutoff (cellCentre 0 y + siteOfCoords 0 h) y = 1 := by
  have hNr := blockScale_pos F hodd.pos
  refine Finset.prod_eq_one fun i _ => ?_
  have hm : 2 * |h i| < ((F.blockSide ^ F.top : ℕ) : ℤ) := by
    have := centredCube_mem_abs.mp hh i; omega
  rw [Nat.cast_pow] at hm; simp only [add_sub_cancel_left, siteOfCoords]
  rw [valMinAbs_of_level_offset hamb 0 i (A := h i) (by rw [Nat.sub_zero]; linarith only [hm, abs_nonneg (h i)])]
  apply cutoffProfile_eq_one; rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
  have hm' : 2 * |(h i : ℝ)| < (F.blockSide : ℝ) ^ F.top := by exact_mod_cast hm
  norm_num; linarith
def localCellIndex (S : Finset F.Cell) (z : F.Cell) : Finset Lattice4 :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-11 : ℤ) 21).filter fun v => localCell S z v ∈ S
theorem mem_localCellIndex {v : Lattice4} :
    v ∈ localCellIndex S z ↔ (∀ i, -11 ≤ v i ∧ v i ≤ 21) ∧ localCell S z v ∈ S := by
  simp [localCellIndex, Fintype.mem_piFinset]
theorem card_localCellIndex_le : (localCellIndex S z).card ≤ 33 ^ 4 := by
  exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_piFinset])
theorem cellDisplacement_add_siteOfCoords (hamb : IsAdmissibleAmbient F) (y : F.Cell) {a : Lattice4}
    (ha : ∀ i, |a i| < 32) : cellDisplacement y (y + siteOfCoords F.top a) = a := funext fun i => by
  have : (y + siteOfCoords F.top a - y : F.Cell) i = ((a i : ℤ) : ZMod (F.period F.top i)) := by simp [siteOfCoords]
  simpa only [cellDisplacement, this] using valMinAbs_of_level_offset hamb F.top i (A := a i) (by simpa using ha i)
theorem localCell_injective (hamb : IsAdmissibleAmbient F) {v v' : Lattice4} (hv : ∀ i, -11 ≤ v i ∧ v i ≤ 21)
    (hv' : ∀ i, -11 ≤ v' i ∧ v' i ≤ 21) (h : localCell S z v = localCell S z v') : v = v' := by
  have recover {w : Lattice4} (hw : ∀ i, -11 ≤ w i ∧ w i ≤ 21) :
      (fun i => closedOrthant S z i * cellDisplacement z (localCell S z w) i) = w := by
    have hb (i) : |closedOrthant S z i * w i| < 32 := by
      rw [abs_mul, abs_closedOrthant, one_mul, abs_lt]; have := hw i
      constructor <;> omega
    simp only [localCell, cellDisplacement_add_siteOfCoords hamb z hb, ← mul_assoc, closedOrthant_mul_self, one_mul]
  exact (recover hv).symm.trans (by rw [h]; exact recover hv')
theorem sum_eq_sum_localCellIndex {M : Type} [AddCommMonoid M] (hamb : IsAdmissibleAmbient F)
    (hodd : Odd F.blockSide) {x : Lattice4} (hx : ∀ i, -(10 * cellSideLength F) ≤ x i ∧ x i < 21 * cellSideLength F)
    (G : F.Cell → M) (hG : ∀ y ∈ S, cellCutoff (patchSite S z x) y = 0 → G y = 0) :
    ∑ y ∈ S, G y = ∑ v ∈ localCellIndex S z, G (localCell S z v) := by
  have hsub : (localCellIndex S z).image (localCell S z) ⊆ S := fun {y} hy => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy; exact (mem_localCellIndex.1 hv).2
  rw [← Finset.sum_subset hsub, Finset.sum_image]
  · intro a ha b hb hab
    exact localCell_injective hamb (S := S) (z := z) (mem_localCellIndex.1 ha).1 (mem_localCellIndex.1 hb).1 hab
  · refine @fun y hy hny => hG y hy ?_; by_contra hb
    obtain ⟨v, hv, rfl⟩ := exists_localCell_of_cellCutoff_ne_zero hamb hodd (S := S) (z := z) hx hb
    exact hny (Finset.mem_image.2 ⟨v, mem_localCellIndex.2 ⟨hv, hy⟩, rfl⟩)
theorem _root_.YangMills.Construction.PotentialMeans.mem_centredCube_odd_iff (k : ℕ) (h : Lattice4) :
    h ∈ centredCube (2 * k + 1) ↔ ∀ i, -(k : ℤ) ≤ h i ∧ h i ≤ k := by simp [centredCube, Fintype.mem_piFinset]
theorem _root_.YangMills.Construction.PotentialMeans.centredCube_one : centredCube 1 = {(0 : Lattice4)} := by
  ext h; simp [centredCube, funext_iff]
theorem mem_sitesOfCells_top {y : F.Cell} : y ∈ sitesOfCells S F.top ↔ y ∈ S := by
  simp [sitesOfCells, PotentialMeans.centredCube_one, siteOfCoords_zero, cellCentre_top]
theorem sitesOfCells_at_top : sitesOfCells S F.top = S := Finset.ext fun _ => mem_sitesOfCells_top
theorem sum_bond_endpoints_le {j : ℕ} (f : F.Site j → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (∑ c ∈ innerBonds S j, f c.1 ≤ 4 * ∑ y ∈ sitesOfCells S j, f y) ∧
    ∑ c ∈ innerBonds S j, f (c.1 + unitStep j c.2) ≤ 4 * ∑ y ∈ sitesOfCells S j, f y := by
  have bound (u : Fin 4 → F.Site j) (h : ∀ c ∈ innerBonds S j, c.1 + u c.2 ∈ sitesOfCells S j) :
      ∑ c ∈ innerBonds S j, f (c.1 + u c.2) ≤ 4 * ∑ y ∈ sitesOfCells S j, f y := by
    let T (c : F.Site j × Fin 4) := (c.1 + u c.2, c.2)
    refine (FinitePowerEstimates.sum_comp_le_of_injOn (T := T) (g := fun d => f d.1)
      (B := sitesOfCells S j ×ˢ Finset.univ) ?_ (fun c hc => Finset.mem_product.2 ⟨h c hc, Finset.mem_univ _⟩)
      (fun _ _ => hf _)).trans_eq ?_
    · rintro ⟨x, i⟩ _ ⟨y, k⟩ _ he; simp only [T, Prod.mk.injEq] at he
      obtain ⟨a, rfl⟩ := he; exact Prod.ext (add_right_cancel a) rfl
    · rw [Finset.sum_product]; simp [Finset.mul_sum]
  refine ⟨?_, bound (unitStep j) fun _ hc => (Finset.mem_filter.1 hc).2⟩
  simpa only [add_zero] using bound (fun _ => 0) (fun _ hc => by
    rw [add_zero]
    exact (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).1)
theorem sum_top_bond_endpoints_le (f : F.Cell → ℝ) (hf : ∀ y, 0 ≤ f y) : (∑ c ∈ innerBonds S F.top,
    f c.1 ≤ 4 * ∑ y ∈ S, f y) ∧ ∑ c ∈ innerBonds S F.top, f (c.1 + unitStep F.top c.2) ≤ 4 * ∑ y ∈ S, f y := by
  simpa only [sitesOfCells_at_top] using sum_bond_endpoints_le (S := S) (j := F.top) f hf
theorem localCell_add (v : Lattice4) (a : Lattice4) :
    localCell S z (v + a) = localCell S z v + siteOfCoords F.top (fun i => closedOrthant S z i * a i) := by
  unfold localCell; rw [add_assoc, ← siteOfCoords_add]; congr 2
  funext i; simp [mul_add]
theorem localCell_mem_of_le (hcl : IsOrthantClosedNear S z (closedOrthant S z)) {a w : Lattice4}
    (ha : localCell S z a ∈ S) (hb : ∀ i, -11 ≤ a i ∧ a i ≤ w i ∧ w i ≤ 21) : localCell S z w ∈ S := by
  have e := localCell_add (S := S) (z := z) a (w - a); rw [add_sub_cancel] at e
  rw [e]; refine hcl _ ha ?_ _ (fun i => ?_) (fun i => ?_)
  · refine (BlockWeights.cellSupDist_add_siteOfCoords_le z _ (D := 21) fun i => ?_).trans (by norm_num)
    rw [abs_mul, abs_closedOrthant, one_mul, abs_le]; have := hb i
    constructor <;> omega
  · rw [← mul_assoc, closedOrthant_mul_self, one_mul]; exact sub_nonneg.mpr (hb i).2.1
  · rw [abs_mul, abs_closedOrthant, one_mul, Pi.sub_apply, abs_le]; have := hb i
    constructor <;> omega
end
theorem LocalQuarticNorms.refineSite_cellCentre (j : ℕ) (hj : j + 1 ≤ F.top) (z : F.Cell) :
    refineSite (cellCentre (j + 1) z) = cellCentre j z := funext fun i => by
  have h := intCast_mul_eq_of_eq (period_eq_succ_mul j hj i)
    (siteCoords_cast (F := F) (j := j + 1) (fun i => (F.blockSide : ℤ) ^ (F.top - (j + 1)) * siteCoords z i) i)
  have e : F.top - j = (F.top - (j + 1)) + 1 := by omega
  simp only [refineSite, cellCentre, siteOfCoords] at h ⊢; rw [h, e, pow_succ', mul_assoc]
theorem refineSite_add_offset_in_cell {j : ℕ} (hL : 0 < F.blockSide) (hj : j + 1 ≤ F.top)
    {z : F.Cell} {y : F.Site (j + 1)} (hy : ∃ q ∈ centredCube (F.blockSide ^ (F.top - (j + 1))),
    y = cellCentre (j + 1) z + siteOfCoords (j + 1) q) {g : Lattice4} (hg : g ∈ centredCube F.blockSide) : ∃ q ∈
    centredCube (F.blockSide ^ (F.top - j)), refineSite y + siteOfCoords j g = cellCentre j z + siteOfCoords j q := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [refineSite_add j hj, LocalQuarticNorms.refineSite_cellCentre j hj]
  refine ⟨fun i => (F.blockSide : ℤ) * q i + g i, ?_, ?_⟩
  · rw [(show F.top - j = (F.top - (j + 1)) + 1 by omega), pow_succ']; exact centredCube_join_digits hL hq hg
  · rw [add_assoc, ← siteOfCoords_add]; rfl
theorem refineSite_add_mem_sitesOfCells_of_pos {j : ℕ} (hL : 0 < F.blockSide) (hj : j + 1 ≤ F.top)
    {D : Finset F.Cell} {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells D (j + 1))
    {g : Lattice4} (hg : g ∈ centredCube F.blockSide) : refineSite y + siteOfCoords j g ∈ sitesOfCells D j := by
  obtain ⟨z, hz, hcell⟩ := mem_sitesOfCells.1 hy
  obtain ⟨q, hq, heq⟩ := refineSite_add_offset_in_cell hL hj hcell hg
  exact mem_sitesOfCells.2 ⟨z, hz, q, hq, heq⟩

def gaugedChainFields (X : F.FieldChain) (Γ : F.SiteGauge) : (j : ℕ) → F.GaugeField j :=
  fun j => gaugeTransform (Γ j) (X j)
def gaugedLink (k Γ : F.SiteGauge) (j : ℕ) (y : F.Site (j + 1)) : UnitQuaternion :=
  Γ (j + 1) y * k (j + 1) y * (Γ j (refineSite y))⁻¹
structure IsCriticalChainOverTop (a θ δ Ca CL s : ℝ) (S : Finset F.Cell) (V V' : F.GaugeField F.top)
    (U : ChainChart F) : Prop where
  critical : ∀ A : ChainChart F, IsStationaryAlong a S (referenceFieldChain S V) V' U A
  weighted : WeightedChartBound S (referenceFieldChain S V) U δ θ (Ca * s)
  bounds : TwistedTops.HasTopLocalBounds θ CL s S V V' U

def patchTransportStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), Odd F.blockSide → IsAdmissibleAmbient F →
    1024 ≤ m → IsOrthantRegular S m → ∀ (s : ℝ) (V : F.GaugeField F.top), 0 ≤ s → IsCold S F.top s V → ∀ z ∈ S,
      (∀ v ∈ localCellIndex S z, ∀ v' ∈ localCellIndex S z, supNorm (v' - v) ≤ 3 →
        ‖(((GaugeMap.cellTransport S V z (localCell S z v))⁻¹ *
            cellParallelTransport S V (localCell S z v) (localCell S z v') *
            GaugeMap.cellTransport S V z (localCell S z v') : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C * s) ∧
      ∀ i, z + unitStep F.top i ∈ S → ‖(((GaugeMap.cellTransport S V z z)⁻¹ * V z i *
            GaugeMap.cellTransport S V z (z + unitStep F.top i) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C * s
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.TwistedTops
open YangMills.Construction.BlockAverages YangMills.Construction.GaugeMap Filter Topology
def chartMixedDeriv {k m : ℕ} (T : (Fin k → ℝ) → ChainChart F) (e : Fin m ↪ Fin k) : ChainChart F :=
  ⟨fun x i => iteratedFDeriv ℝ m (fun ζ => (T ζ).fine x i) 0 (fun l => Pi.single (e l) 1),
    fun j y i => iteratedFDeriv ℝ m (fun ζ => (T ζ).coarse j y i) 0 (fun l => Pi.single (e l) 1)⟩
structure IsTwistedCriticalChain (a θ del Ca CL s : ℝ) (Ck : ℕ → ℝ) (S : Finset F.Cell)
    (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (U : ChainChart F) (T : (Fin k → ℝ) → ChainChart F) : Prop where
  eq_zero : ChartEqOnBonds S (T 0) U
  analytic_fine : ∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun ζ => (T ζ).fine b.1 b.2) 0
  analytic_coarse : ∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1),
    AnalyticAt ℝ (fun ζ => (T ζ).coarse j b.1 b.2) 0
  mem_gaugeSlice : ∀ᶠ ζ in 𝓝 (0 : Fin k → ℝ), InGaugeSlice S V (referenceFieldChain S V 0) (T ζ).fine
  isCritical : ∀ σ : ℝ, s < σ → ∀ᶠ ζ in 𝓝 (0 : Fin k → ℝ), ∃ s' : ℝ, 0 < s' ∧ s' ≤ σ ∧ IsCold S F.top s' V ∧
    (∀ y i, ‖bondSpread c X ζ y i‖ ≤ s') ∧
    IsCriticalChainOverTop a θ del Ca CL s' S V (rotatedField (bondSpread c X ζ) V) (T ζ)
  mixedDeriv_decay : ∀ (m : ℕ) (e : Fin m ↪ Fin k) (z : F.Cell), 1 ≤ m →
    localNorm S (referenceFieldChain S V) (chartMixedDeriv T e) (oneSiteWeights F) z ≤
      Ck m * Real.exp (-del * bondListDistance z (c ∘ e))
def translateSite {F' : BlockFrame} (Y : F.Cell) (Y' : F'.Cell) {j : ℕ} (x : F.Site j) : F'.Site j :=
  cellCentre j Y' + siteOfCoords j fun i => ((x - cellCentre j Y) i).valMinAbs
def chartTranslate {F' : BlockFrame} (Y : F.Cell) (Y' : F'.Cell) (U' : ChainChart F') : ChainChart F :=
  ⟨fun x i => U'.fine (translateSite Y Y' x) i, fun j y i => U'.coarse j (translateSite Y Y' y) i⟩
end YangMills.Construction.TwistedTops

namespace YangMills.Construction.BlockAverages
open BlockAverages TwistedTops GaugeMap
def twistedTopLocalBoundsStatement : Prop := ∀ θ δ Ca : ℝ, 0 < δ → δ ≤ 1 / 8 → 0 < Ca → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L →
    L₀ ≤ L → ∃ s₂ C₂ : ℝ, 0 < s₂ ∧ 0 < C₂ ∧ OnSmallRotationsOfColdTops L s₂ fun F m S s V v => ∀ U : ChainChart F,
    WeightedChartBound S (referenceFieldChain S V) U δ θ (Ca * s) → HasTopLocalBounds θ C₂ s S V (rotatedField v V) U

structure IsSliceCriticalPoint (a θ del Ca s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (U : ChainChart F) : Prop where
  mem_slice : GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) U.fine
  critical : ∀ A : ChainChart F, IsStationaryAlong a S (referenceFieldChain S V) V U A
  weighted : WeightedChartBound S (referenceFieldChain S V) U del θ (Ca * s)

theorem IsSliceCriticalPoint.overTop {F : BlockFrame} {a θ δ Ca CL s : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top}
    {U : ChainChart F} (hU : IsSliceCriticalPoint a θ δ Ca s S V U) (hB : HasTopLocalBounds θ CL s S V V U) :
    IsCriticalChainOverTop a θ δ Ca CL s S V V U := ⟨hU.critical, hU.weighted, hB⟩
def criticalChainsStatement : Prop := ∀ a : ℝ, 0 < a → ∃ θ δ Ca : ℝ, 0 < θ ∧ θ ≤ 1 / 8 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Ca ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ (sL CL : ℝ) (Ck : ℕ → ℝ), 0 < sL ∧ 0 < CL ∧ (∀ k, 0 < Ck k) ∧
      (OnColdTopFields L sL fun F m S s V =>
          ∃ U : ChainChart F, IsSliceCriticalPoint a θ δ Ca s S V U ∧ HasTopLocalBounds θ CL s S V V U ∧
            ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X →
              ∃ T : (Fin k → ℝ) → ChainChart F, IsTwistedCriticalChain a θ δ Ca CL s Ck S V c X U T) ∧
      ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∀ (F F' : BlockFrame) (m : ℕ) (S : Finset F.Cell) (S' : Finset F'.Cell),
        F.blockSide = L → F'.blockSide = L → F'.depth = F.depth →
        IsAdmissibleAmbient F → IsAdmissibleAmbient F' → 1024 ≤ m → IsOrthantRegular S m → IsOrthantRegular S' m →
        ∀ (s : ℝ) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
          0 < s → s ≤ sL → IsCold S F.top s V → IsCold S' F'.top s V' → 1000 ≤ r → AgreeOnBall S V S' V' Y Y' r →
          ∀ (U : ChainChart F) (U' : ChainChart F'), IsSliceCriticalPoint a θ δ Ca s S V U →
            IsSliceCriticalPoint a θ δ Ca s S' V' U' → (∀ z : F.Cell, cellSupDist z Y ≤ 3 →
              localNorm S (referenceFieldChain S V) (chartMove U (chartTranslate Y Y' U') (-1)) (oneSiteWeights F) z ≤
                Ccmp * s * Real.exp (-δ * r / 4))

def minimizerEqCriticalChainChartStatement : Prop :=
  ∀ a θ δ Ca : ℝ, 0 < a → 0 < θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 0 < Ca →
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ C₁ ρ : ℝ, 0 < C₁ → 0 < ρ → ρ ≤ 1 → ∃ σ N₀ : ℝ, 0 < σ ∧ 0 < N₀ ∧
      OnSmallRotationsOfColdTops L σ fun F m S s V v =>
          ∀ U : ChainChart F, IsCriticalChainOverTop a θ δ Ca C₁ s S V (rotatedField v V) U →
            minimalAction a S F.top (rotatedField v V) =
              chartAction a S (referenceFieldChain S V) U (rotatedField v V) ∧
            (∀ X : F.FieldChain, IsMinimalChain a S (rotatedField v V) X → ∀ Y : F.Cell,
              cellShare a S Y X = localCellShare a S (referenceFieldChain S V) V Y U v) ∧
            HasColdMinimizer a ρ N₀ s S (rotatedField v V) ∧
            ∀ b ∈ chordBonds S, minimizingBondCoordinate a ρ S b (rotatedField v V) =
                bondChartCoord (referenceFieldChain S V) V b U v ∧
                ‖minimizingBondCoordinate a ρ S b (rotatedField v V)‖ ≤ N₀ * s
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.FlatPairing
open YangMills.Construction.BlockAverages YangMills.Construction.LatticeFractionalIntegration YangMills.Construction.FiniteDifferences
def stepDisplacement (st : PathStep) : Lattice4 := if st.2 then basisVector st.1 else - basisVector st.1
def pathProduct (R : Lattice4 → Lattice4 → UnitQuaternion) : Lattice4 → List PathStep → UnitQuaternion
  | _, [] => 1
  | x, st :: r => R x (x + stepDisplacement st) * pathProduct R (x + stepDisplacement st) r
def scaledPairNorm (κ : ℝ) (a : Lattice4 × Lattice4) : ℝ := κ * ((supNorm a.1 : ℝ) + supNorm a.2)
def pairingValue (P0 : Lattice4 × Lattice4 → ℝ) (P1 : Lattice4 × Lattice4 → ℍ[ℝ]) (a b : Lattice4) : ℍ[ℝ] :=
  (P0 (a, b) : ℍ[ℝ]) + P1 (a, b)
def twoBlockHull (L : ℕ) (i : Fin 4) : Set Lattice4 :=
  {x | ∀ μ, -(((L : ℤ) - 1) / 2) ≤ x μ ∧ x μ ≤ ((L : ℤ) - 1) / 2 + if μ = i then (L : ℤ) else 0}
def closedBlockContour (R : Lattice4 → Lattice4 → UnitQuaternion) (L : ℕ) (h : Lattice4) (π : Equiv.Perm (Fin 4))
    (i : Fin 4) : UnitQuaternion := pathProduct R 0 (bondContour L h π i) * R ((L : ℤ) • basisVector i) 0
def NearlyFlatBounds (B C r : ℝ) : Prop :=
  ∀ (κ ρ : ℝ) (D : Set Lattice4) (P0 : Lattice4 × Lattice4 → ℝ) (P1 : Lattice4 × Lattice4 → ℍ[ℝ]),
      0 ≤ κ → 0 ≤ ρ → ρ ≤ 1 → FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) B P0 →
      FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) ρ P1 →
      (∀ a b, pairingValue P0 P1 b a = star (pairingValue P0 P1 a b)) →
      (∀ a ∈ D, 1 ≤ (pairingValue P0 P1 a a).re) → (∀ a ∈ D, ∀ b ∈ D, κ * supNorm (b - a) ≤ r →
        1 / 2 ≤ (pairingValue P0 P1 a b).re ∧ pairingValue P0 P1 a b ≠ 0 ∧
        ‖((polarUnit (pairingValue P0 P1 a b) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C * ρ * (κ * supNorm (b - a))) ∧
      (∀ y ∈ D, ∀ x ∈ D, ∀ t : Lattice4, x + t ∈ D → κ * supNorm (x - y) ≤ r → κ * supNorm t ≤ r →
        ‖((polarUnit (pairingValue P0 P1 y x) * polarUnit (pairingValue P0 P1 x (x + t)) *
            polarUnit (pairingValue P0 P1 (x + t) y) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
          C * ρ * (κ * supNorm (x - y)) * (κ * supNorm t)) ∧
      ∀ (L : ℕ) (i : Fin 4), Odd L → 3 ≤ L → κ * (3 * L) ≤ r → (∀ x ∈ twoBlockHull L i, x ∈ D) →
        (∀ h ∈ centredCube L, ∀ π : Equiv.Perm (Fin 4),
          ‖((closedBlockContour (fun a b => polarUnit (pairingValue P0 P1 a b)) L h π i : UnitQuaternion)
            : ℍ[ℝ]) - 1‖ ≤ C * ρ * (κ * L) ^ 2) ∧
        ‖(1 / (24 * (L : ℝ) ^ 4)) • ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4),
          pureComponent ((closedBlockContour (fun a b => polarUnit (pairingValue P0 P1 a b)) L h π i
            : UnitQuaternion) : ℍ[ℝ])‖ ≤ C * ρ * (κ * L) ^ 3
def nearlyFlatPairingStatement : Prop := ∀ B : ℝ, 1 ≤ B → ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ NearlyFlatBounds B C r
end YangMills.Construction.FlatPairing

namespace YangMills.Construction.BlockAverages
def patchPairingLocalFormStatement : Prop :=
  ∃ B C c : ℝ, 1 ≤ B ∧ 0 < C ∧ 0 < c ∧ ∀ (F : BlockFrame) (m : ℕ) (S : Finset F.Cell), Odd F.blockSide →
    IsAdmissibleAmbient F → 1024 ≤ m → IsOrthantRegular S m →
    ∀ (s : ℝ) (V : F.GaugeField F.top), 0 < s → s ≤ c → IsCold S F.top s V → ∀ z ∈ S,
      ∃ (P0 : LatticeFractionalIntegration.Lattice4 × LatticeFractionalIntegration.Lattice4 → ℝ)
        (P1 : LatticeFractionalIntegration.Lattice4 × LatticeFractionalIntegration.Lattice4 → ℍ[ℝ]),
        FiniteDifferences.FiniteDiffBound (FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ))) 3
          (patchLocalSites S z ×ˢ patchLocalSites S z) B P0 ∧
        FiniteDifferences.FiniteDiffBound (FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ))) 3
          (patchLocalSites S z ×ˢ patchLocalSites S z) (C * s) P1 ∧
        (∀ a b, FlatPairing.pairingValue P0 P1 b a = star (FlatPairing.pairingValue P0 P1 a b)) ∧
        (∀ a ∈ patchLocalSites S z, 1 ≤ (FlatPairing.pairingValue P0 P1 a a).re) ∧
        (∀ a ∈ patchLocalSites S z, ∀ b ∈ patchLocalSites S z, FlatPairing.pairingValue P0 P1 a b ≠ 0 →
          polarUnit (quaternionPairing S (leadingFrame S V (GaugeMap.patchSite S z a))
              (leadingFrame S V (GaugeMap.patchSite S z b))) =
            GaugeMap.frameChange S V z (GaugeMap.patchSite S z a) * polarUnit (FlatPairing.pairingValue P0 P1 a b) *
              (GaugeMap.frameChange S V z (GaugeMap.patchSite S z b))⁻¹) ∧
        ∀ y ∈ S, ∀ a ∈ patchLocalSites S z, GaugeMap.patchSite S z a = cellCentre 0 y →
          GaugeMap.frameChange S V z (GaugeMap.patchSite S z a) = GaugeMap.cellTransport S V z y

end YangMills.Construction.BlockAverages

namespace YangMills.Construction.ColdStepAtMirrorFrames.CellEnergyKernels
open BlockAverages
def bondsAtCell (y : F.Cell) : Finset (F.Cell × Fin 4) := by
  classical exact (Finset.univ.image fun i : Fin 4 => (y, i)) ∪
    (Finset.univ.image fun i : Fin 4 => (y - unitStep F.top i, i))
theorem card_bondsAtCell_le (y : F.Cell) : (bondsAtCell y).card ≤ 8 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.univ.image fun i : Fin 4 => (y, i)).card ≤ 4 := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := fun i : Fin 4 => (y, i))
  suffices h2 : (Finset.univ.image fun i : Fin 4 => (y - unitStep F.top i, i)).card ≤ 4 by omega
  · simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))
      (f := fun i : Fin 4 => (y - unitStep F.top i, i))
theorem mem_bondsAtCell {y : F.Cell} {c : F.Cell × Fin 4} (h : y = c.1 ∨ y = c.1 + unitStep F.top c.2) :
    c ∈ bondsAtCell y := by
  rw [bondsAtCell, Finset.mem_union]; rcases h with h | h
  · left; exact Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, by rw [h]⟩
  · right; exact Finset.mem_image.mpr ⟨c.2, Finset.mem_univ _, by rw [h]; simp⟩
end YangMills.Construction.ColdStepAtMirrorFrames.CellEnergyKernels
namespace YangMills.Construction.PotentialMeans
open BlockAverages
theorem enclosingCell_self (y : F.Cell) : enclosingCell y = y := funext fun k => by
  simp [enclosingCell, siteOfCoords, siteCoords]
end YangMills.Construction.PotentialMeans
end
