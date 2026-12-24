import YangMills.Polymers.Bounds.LeastActionOfAFrameOnItsTorus
import YangMills.Polymers.Contours.ParametersOfARenormalizationStep
import YangMills.Polymers.Contours.LocalSharesAndCosts
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours
open BlockAverages
theorem mem_cutPlaquettes {j : ℕ} {X : Finset (F.Site j)} {p : F.Site j × Fin 4 × Fin 4} :
    p ∈ cutPlaquettes X ↔ p.1 ∈ X ∧ p.2.1 < p.2.2 ∧ plaquetteCorners p ⊆ X := by simp [cutPlaquettes]
theorem mem_cutBonds {j : ℕ} {X : Finset (F.Site j)} {c : F.Site j × Fin 4} :
    c ∈ cutBonds X ↔ c.1 ∈ X ∧ c.1 + unitStep j c.2 ∈ X := by simp [cutBonds]

structure PeriodicLineGrid (p : ℕ) where
  left : ℤ → ℤ
  right : ℤ → ℤ
  left_le : ∀ c, left c ≤ c
  le_right : ∀ c, c ≤ right c
  interval_eq : ∀ c c', left c ≤ c' → c' ≤ right c → left c' = left c ∧ right c' = right c
  interval_length : ∀ c, 2 ^ 14 ≤ right c - left c + 1 ∧ right c - left c + 1 < 2 ^ 15
  periodic : ∀ c, left (c + p) = left c + p ∧ right (c + p) = right c + p
noncomputable def gridBox (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (c : Fin 4 → ℤ) : Finset F.Cell :=
  boxSites F.top (fun i => (G i).left (c i)) (fun i => (G i).right (c i))
def ComplementOfThickenedLumpsRegular : Prop :=
  (∀ (F : BlockFrame) (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (H : Finset (Finset F.Cell)),
    (∀ i, 0 < F.extent i) → (∀ l ∈ H, ∃ c, l = gridBox G c) → IsOrthantRegular (HoleBounds.cellsOffLumps F H) 2047) ∧
  ∀ (L : ℕ) (g : LumpGrid L) (F : BlockFrame) (H : Finset (Finset F.Cell)), Odd L → (∀ i, 0 < F.extent i) →
    (∀ i, L ∣ F.extent i) → (∀ l ∈ H, IsLump g l) → IsOrthantRegular (HoleBounds.cellsOffLumps F H) 2047

noncomputable def lexBondCoordinate (V : F.GaugeField F.top) (W : F.GaugeField F.depth) (b : F.Site F.depth × Fin 4) :
    imaginaryQuaternions := bondCoordinate 1 V W b
def LiesNearTop (r : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (W : F.GaugeField F.depth) : Prop :=
  (∀ p ∈ cutPlaquettes (cutBelow F.depth S), plaquetteDefect W p ≤ r) ∧ ∀ c ∈ cutBonds S, blockFit W V c ≤ r ^ 2
end YangMills.Construction.LumpContours

noncomputable section
namespace YangMills.Construction.FrameTransfer
open BlockAverages TorusFields
def transferSet (F' : BlockFrame) (j' : ℕ) {j : ℕ} (X : Finset (F.Site j)) : Finset (F'.Site j') :=
  X.image (transferSite F' j')
def transferLumps (F' : BlockFrame) (j' : ℕ) {j : ℕ} (H : Finset (Finset (F.Site j))) :
    Finset (Finset (F'.Site j')) := H.image (transferSet F' j')
def transferBases (F' : BlockFrame) (b : F.Cell → F.Site F.depth) : F'.Cell → F'.Site F'.depth :=
  fun y => transferSite F' F'.depth (b (transferSite F F.top y))
def sitesOfTorus (F : BlockFrame) (j : ℕ) {m : ℕ} (X : Finset (TorusSite m)) : Finset (F.Site j) :=
  X.image fun x => siteOfCoords j fun i => ((x i).cast : ℤ)
end YangMills.Construction.FrameTransfer
end

namespace YangMills.Construction.LumpContours
open BlockAverages TorusFields FrameTransfer
def ActionAtLevelIsCutAction : Prop := ∀ (a : ℝ), 0 ≤ a → ∀ (L : ℕ) [NeZero L], Odd L → ∀ (n : ℕ) [NeZero n]
    (F : BlockFrame), F.blockSide = L → (∀ i, F.extent i = n) → (∀ (S : Finset (TorusSite n)) (V : TorusField n),
    cutEffectiveAction a F.top (cellsOfSites F S) (readAtLevel F F.top V) = actionAtLevel a L F.top S V) ∧
    ∀ (X : Finset (TorusSite (n * L))) (W : TorusField (n * L)), cutEffectiveAction a F.depth
    (sitesOfTorus F F.depth X) (readAtLevel F F.depth W) = actionAtLevel a L F.depth X W

def WholeCellCostEqualsMinimalAction : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell), Odd F.blockSide → 0 ≤ a →
    (∀ j, j ≤ F.top → cutBelow j S = sitesOfCells S j) ∧
    (∀ j, j ≤ F.top → ∀ V : F.GaugeField j, cutEffectiveAction a j (cutBelow j S) V = minimalAction a S j V) ∧
    ∀ (W : F.GaugeField F.depth) (V : F.GaugeField F.top), plainBlockEnergy a S W V = blockEnergy a S F.depth W V

noncomputable section
def cellsNear (S D : Finset F.Cell) (m : ℕ) : Finset F.Cell := S.filter fun z => ∃ y ∈ D, cellSupDist z y ≤ m
def reinsertionBound (a C r : ℝ) (S S₁ : Finset F.Cell) (V : F.GaugeField F.top) : ℝ :=
  cutEffectiveAction a F.top S₁ V + C * r ^ 2 * (cellsNear S (S \ S₁) 330).card
def ReinsertionCostEstimate : Prop := ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, 0 < Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (F : BlockFrame) (S S₁ : Finset F.Cell), F.blockSide = L → IsAdmissibleAmbient F →
    S₁ ⊆ S → IsOrthantRegular S 1024 → IsOrthantRegular S₁ 1024 → ∀ (r : ℝ) (V : F.GaugeField F.top), 0 <
    r → r ≤ r₀ → BlockAverages.IsCold S F.top r V → cutEffectiveAction a F.top S V ≤ reinsertionBound a Ca r S S₁ V
end

def ChainCoercivity : Prop := ∃ cK : ℝ, 0 < cK ∧ cK ≤ 1 / 2 ∧ ∃ L₀ : ℕ, ∀ (a : ℝ) (L : ℕ), 1 ≤ a → Odd L → L₀ ≤ L →
    RenormalizationStepParameters.CoercivityBound cK a L
end YangMills.Construction.LumpContours

noncomputable section
namespace YangMills.Construction.HoleSavings
open BlockAverages LumpContours HoleBounds
structure HoleData (F : BlockFrame) {L : ℕ} (g : LumpGrid L) (a s θ : ℝ) (J₀ : ℕ) where
  cells : Finset F.Cell
  topField : F.GaugeField F.top
  fineField : F.GaugeField F.depth
  base : F.Cell → F.Site F.depth
  chain : F.FieldChain
  chain_top : chain F.depth = fineField
  chain_minimal : cutChainEnergy a F.depth
      (cutBelow F.depth cells \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth cells) fineField)) chain =
    cutEffectiveAction a F.depth
      (cutBelow F.depth cells \ lumpsNeighbourhood (hotLumps g s (cutBelow F.depth cells) fineField)) fineField
  wall_free : HasLumpWall cells (hotLumps g s (cutBelow F.depth cells) fineField)
  isBaseChoice : IsBaseChoice J₀ (hotLumps g s (cutBelow F.depth cells) fineField) base
namespace HoleData
variable {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
def hotFineLumps : Finset (Finset (F.Site F.depth)) := hotLumps g s (cutBelow F.depth D.cells) D.fineField
def hotTopLumps : Finset (Finset F.Cell) := hotLumps g θ D.cells D.topField
def keptCells : Finset F.Cell := D.cells \ lumpsNeighbourhood D.hotTopLumps
def chainSites : Finset (F.Site F.depth) := cutBelow F.depth D.cells \ lumpsNeighbourhood D.hotFineLumps
def topBondFit (c : F.Cell × Fin 4) : ℝ := contourFit J₀ D.hotFineLumps D.base D.fineField D.topField c
def energyOn (X : Finset F.Cell) : ℝ :=
  cutChainEnergy a F.depth (D.chainSites ∩ cutBelow F.depth X) D.chain + a * ∑ c ∈ cutBonds X, D.topBondFit c
def totalEnergy : ℝ := D.energyOn D.cells
def energyOver (B : Finset F.Cell) : ℝ := ∑ p ∈ (cutPlaquettes (cutBelow 0 D.chainSites)).filter
    (fun p => ∃ x ∈ plaquetteCorners p, x ∈ cutBelow 0 B), plaquetteEnergy (D.chain 0) p + a * ∑ i ∈
    Finset.range F.depth, ∑ c ∈ (cutBonds (cutBelow (i + 1) D.chainSites)).filter (fun c => c.1 ∈ cutBelow
    (i + 1) B ∨ c.1 + unitStep (i + 1) c.2 ∈ cutBelow (i + 1) B), blockFit (D.chain i) (D.chain (i + 1)) c +
    a * ∑ c ∈ (cutBonds D.cells).filter (fun c => c.1 ∈ B ∨ c.1 + unitStep F.top c.2 ∈ B), D.topBondFit c
def excitedCells (C : ℝ) : Finset F.Cell := D.cells.filter fun y => C * s ^ 2 ≤ D.energyOver (cellBall y 3)
def crowdedCells : Finset F.Cell := D.cells.filter fun y => IsCrowded J₀ D.hotFineLumps y
def badCells (C : ℝ) : Finset F.Cell := D.excitedCells C ∪ D.crowdedCells
def coreCells (C : ℝ) (k : ℕ) : Finset F.Cell := D.cells.filter fun y => ∀ z ∈ D.badCells C, k ≤ cellSupDist y z
def IsAdmissibleDomain : Prop := (∃ H : Finset (Finset F.Cell), (∀ l ∈ H, IsLump g l) ∧
    L ∣ F.extent 0 ∧ D.cells = cellsOffLumps F H) ∨ (D.cells = torusCells F ∧ IsCold D.cells F.top θ D.topField)
def nearbyFineLumps (X : Finset F.Cell) : Finset (Finset (F.Site F.depth)) := X.biUnion (nearbyLumps D.hotFineLumps)
theorem nearbyFineLumps_subset (X : Finset F.Cell) : D.nearbyFineLumps X ⊆ D.hotFineLumps :=
  Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _
def IsFillingChain (C ε CJ : ℝ) (U2 : F.FieldChain) : Prop := U2 F.top = D.topField ∧ (∀ X ⊆ D.coreCells C 5,
    cutChainEnergy a F.top X U2 ≤ D.energyOn X + ε * s ^ 2 * (D.nearbyFineLumps X).card) ∧ (∀ y ∈ D.coreCells C 6,
    ∀ X ⊆ cellBall y 1 ∩ D.coreCells C 5, cutChainEnergy a F.top X U2 ≤ CJ * s ^ 2) ∧ ∀ b ∈ cutBonds (cutBelow F.depth
    (D.coreCells C 5)), nearbyLumps D.hotFineLumps (enclosingCell b.1) = ∅ → nearbyLumps D.hotFineLumps
    (enclosingCell (b.1 + unitStep F.depth b.2)) = ∅ → U2 F.depth b.1 b.2 = D.fineField b.1 b.2

/-- The part of the kept cells on which the filling can be compared to a minimizer.
The last bound controls the boundary cost for every comparison radius. -/
structure IsTrimmed (C : ℝ) (S : Finset F.Cell) : Prop where
  regular_kept : IsOrthantRegular D.keptCells 1024
  cold : IsCold D.keptCells F.top θ D.topField
  subset : S ⊆ D.keptCells
  regular : IsOrthantRegular S 1024
  far : ∀ y ∈ S, ∀ z ∈ D.badCells C, 10 < cellSupDist y z
  boundary : ∀ m : ℕ, (cellsNear D.keptCells (D.keptCells \ S) m).card ≤
    max ((2 ^ 17 + 2 * m) ^ 4) (2 ^ 72) * ((D.excitedCells C).card + D.crowdedCells.card)

theorem IsTrimmed.core {D : HoleData F g a s θ J₀} {C : ℝ} {S : Finset F.Cell}
    (h : D.IsTrimmed C S) {k : ℕ} (hk : k ≤ 11) : S ⊆ D.coreCells C k := fun y hy =>
  Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (h.subset hy)).1, fun z hz => hk.trans (h.far y hy z hz)⟩
end HoleData

def BadCellsBound : Prop := ∀ (a κ ε Θ C CJ : ℝ) (J₀ : ℕ), 1 ≤ a → 0 < κ → κ ≤ 4 → 1 ≤ Θ → 0 < CJ → 625 ≤ J₀ → ∃ L₀ : ℕ,
    ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ g : LumpGrid L, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∃ cE : ℝ, 0 < cE ∧ ∀ (F : BlockFrame) (D : HoleData F g a s (Θ * s) J₀) (U2 : F.FieldChain)
        (S₁ : Finset F.Cell) (Wl : F.GaugeField F.depth), F.blockSide = L → IsCubicTorus F 4096 →
        D.IsFillingChain C ε CJ U2 → D.IsTrimmed C S₁ → IsMinimizingField a D.keptCells D.topField Wl →
        cE * (HoleBounds.badCells (s / 128) D.keptCells D.topField D.fineField Wl).card ≤
          (κ / 4) * s ^ 2 * D.hotFineLumps.card + s ^ 2 * (D.excitedCells C).card +
          (plainBlockEnergy a S₁ (U2 F.depth) D.topField - cutEffectiveAction a F.top S₁ D.topField)

def KeptCellsAwayFromBad : Prop :=
  ∀ (F : BlockFrame) (L : ℕ) (g : LumpGrid L) (a s θ C : ℝ) (J₀ : ℕ) (D : HoleData F g a s θ J₀),
    F.blockSide = L → Odd L → IsCubicTorus F 4096 → D.IsAdmissibleDomain → ∃ S₁ : Finset F.Cell, D.IsTrimmed C S₁

def CrowdedCellsBound : Prop :=
  ∀ (F : BlockFrame) (L : ℕ) (g : LumpGrid L) (a s θ : ℝ) (J₀ : ℕ) (D : HoleData F g a s θ J₀),
    F.blockSide = L → Odd L → IsCubicTorus F 4096 → J₀ * (D.crowdedCells).card ≤ 625 * D.hotFineLumps.card

def topHotPlaquettesPaidStatement : Prop := ∃ cP : ℝ, 0 < cP ∧ ∀ (J₀ : ℕ) (a Θ C CJ ε : ℝ), 1 ≤ a → 1 ≤ Θ → 0 < ε →
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ g : LumpGrid L, ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (F : BlockFrame) (D : HoleData F g a s (Θ * s) J₀) (U : F.FieldChain) (S : Finset F.Cell), F.blockSide = L →
        IsCubicTorus F 4096 → D.IsFillingChain C ε CJ U → S ⊆ D.keptCells →
        ∃ v : ℕ, cP * s ^ 2 * v ≤ D.totalEnergy - D.energyOn S + ε * s ^ 2 * D.hotFineLumps.card ∧
          D.hotTopLumps.card ≤ v + 28561 * ((D.excitedCells C).card + (D.crowdedCells).card)

end YangMills.Construction.HoleSavings
end

namespace YangMills.Construction.HoleFilling
open BlockAverages LumpContours HoleSavings HoleBounds
def holesFilledStatement : Prop := ∀ (a ε Θ C : ℝ) (J₀ : ℕ), 1 ≤ a → 0 < ε → 1 ≤ Θ → 0 <
    C → 625 ≤ J₀ → ∃ CJ : ℝ, 0 < CJ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ g : LumpGrid L, ∃ s₀ : ℝ, 0 <
    s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → ∀ (F : BlockFrame) (D : HoleData F g a s (Θ * s) J₀), F.blockSide =
    L → IsCubicTorus F 4096 → D.IsAdmissibleDomain → ∃ U₂ : F.FieldChain, D.IsFillingChain C ε CJ U₂
end YangMills.Construction.HoleFilling

namespace YangMills.Construction.HoleSavings
open BlockAverages LumpContours HoleBounds
theorem mem_innerPlaquettes_top_iff {F : BlockFrame} {S : Finset F.Cell} {p : F.Cell × Fin 4 × Fin 4} :
    p ∈ innerPlaquettes S F.top ↔ p ∈ cutPlaquettes S := by
  simp only [innerPlaquettes, cutPlaquettes, sitesOfCells_at_top]
theorem hotTopLumps_eq_empty {F : BlockFrame} {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ}
    (D : HoleData F g a s θ J₀) (hc : IsCold D.cells F.top θ D.topField) : D.hotTopLumps = ∅ := by
  have e : (cutPlaquettes D.cells).filter (fun p => θ ≤ plaquetteDefect D.topField p) = ∅ := by
    apply Finset.filter_eq_empty_iff.2; exact @fun p hp => not_le.2 (hc p (mem_innerPlaquettes_top_iff.2 hp))
  simp only [HoleData.hotTopLumps, hotLumps, e, Finset.biUnion_empty]
end YangMills.Construction.HoleSavings

noncomputable section
namespace YangMills.Construction.HoleBounds
open BlockAverages LumpContours
def holeSavingStatement : Prop := ∀ a : ℝ, 1 ≤ a → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ ∀ Θ : ℝ, 1 ≤ Θ →
    ∃ Jf : ℕ, ∀ J₀ : ℕ, Jf ≤ J₀ → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ g : LumpGrid L, ∃ s₀ : ℝ, 0 < s₀ ∧
    ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cE ≤ c₀, RenormalizationStepParameters.HoleSavingAt g a κ Θ s cE J₀

def wallMargin : ℕ := 5
def CellsSeparated (m : ℕ) (X Y : Finset F.Cell) : Prop := ∀ x ∈ X, ∀ y ∈ Y, m ≤ cellSupDist x y
def AgreesWithMinimizerNear (X S : Finset F.Cell) (W Wl : F.GaugeField F.depth) : Prop :=
  ∀ e ∈ cutBonds (cutBelow F.depth S), ∀ z ∈ X, cellSupDist (enclosingCell e.1) z ≤ wallMargin → W e.1 e.2 = Wl e.1 e.2
end YangMills.Construction.HoleBounds

namespace YangMills.Construction.HoleOnTori
open BlockAverages LumpContours HoleBounds TorusFields TorusLumps StepCosts
variable {n : ℕ}
def IsTopLump (ℓ : StepParameters) (l : Finset (TorusSite n)) : Prop := open Classical in
    ∃ x : (stepBlockFrame ℓ.side (n / ℓ.side)).Site 0, l = (lumpOf ℓ.grid x).image (toTorusSite n)
def bondFit (ℓ : StepParameters) (h : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0)))
    (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n) (c : TorusBond n) : ℝ :=
  contourFit ℓ.baseDepth h b (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V)
    (torusSiteInFrame (stepBlockFrame ℓ.side n) 1 c.1, c.2)
def stepLumpSites (ℓ : StepParameters) (h : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))) :
    Finset (TorusSite (n * ℓ.side)) := open Classical in h.biUnion fun l => l.image (toTorusSite (n * ℓ.side))
def bondsWithin [NeZero n] (X : Finset (TorusSite n)) : Finset (TorusBond n) :=
  Finset.univ.filter fun c => c.1 ∈ X ∧ c.1 + TorusFields.unitStep n c.2 ∈ X
def chartDeviationSites [NeZero n] (ℓ : StepParameters) (r : ℝ) (S : Finset (TorusSite n)) (V : TorusField n)
    (W Wl : TorusField (n * ℓ.side)) : Finset (TorusSite n) := S.filter fun y => ∃ c ∈ bondsWithin
    (sitesInBlocks ℓ.side S), parentBlock ℓ.side c.1 = y ∧ r ≤ ‖(chartCoord ℓ V W c : ℍ[ℝ]) - chartCoord ℓ V Wl c‖
def HoleSavingOnTorus [NeZero n] (ℓ : StepParameters) (cE : ℝ) (t : ℕ) (S₀ S : Finset (TorusSite n)) (m : ℕ)
    (V : TorusField n) (W Wl : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n) : Prop :=
  actionAtLevel ℓ.coupling ℓ.side (t + 1) S V + 6 * ℓ.κ * ℓ.threshold ^ 2 * m +
      (ℓ.κ / 4) * ℓ.threshold ^ 2 * (stepHotLumps ℓ (sitesInBlocks ℓ.side S₀) W).card +
      cE * (chartDeviationSites ℓ (ℓ.threshold / 128) S V W Wl).card ≤
    actionAtLevel ℓ.coupling ℓ.side t (sitesInBlocks ℓ.side S₀ \
        thickening lumpRange (stepLumpSites ℓ (stepHotLumps ℓ (sitesInBlocks ℓ.side S₀) W))) W +
      ℓ.κ * ℓ.threshold ^ 2 * (stepHotLumps ℓ (sitesInBlocks ℓ.side S₀) W).card +
      ℓ.coupling * ∑ c ∈ bondsWithin S₀, bondFit ℓ (stepHotLumps ℓ (sitesInBlocks ℓ.side S₀) W) W V b c
def awayFromLumps [NeZero n] (H : Finset (Finset (TorusSite n))) : Finset (TorusSite n) :=
  Finset.univ \ thickening lumpRange (H.biUnion id)
structure HoleSavingBounds (ℓ : StepParameters) (cE : ℝ) : Prop where
  holed : ∀ (t n : ℕ) [NeZero n], ℓ.side ∣ n → 4096 ≤ n → ∀ H : Finset (Finset (TorusSite n)),
    (∀ l ∈ H, IsTopLump ℓ l) → ∀ (V : TorusField n) (W Wl : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n),
      (∀ y ∈ thickening lumpRange ((topHotLumps ℓ (awayFromLumps H) V).biUnion id),
        ∀ z ∈ thickening lumpRange (H.biUnion id), 2 * wallMargin ≤ supDist y z) →
      IsMinimizingField ℓ.coupling (cellsOfSites (torusFrame ℓ.side t n) (awayFromLumps H \
          thickening lumpRange ((topHotLumps ℓ (awayFromLumps H) V).biUnion id)))
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl) →
      (H.Nonempty → BlockAverages.IsCold (cellsOfSites (torusFrame ℓ.side t n) (awayFromLumps H \
          thickening lumpRange ((topHotLumps ℓ (awayFromLumps H) V).biUnion id)))
        (torusFrame ℓ.side t n).depth (ℓ.threshold / 8)
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl)) →
      (∀ c ∈ bondsWithin (sitesInBlocks ℓ.side (awayFromLumps H \
          thickening lumpRange ((topHotLumps ℓ (awayFromLumps H) V).biUnion id))),
        ∀ z ∈ thickening lumpRange (H.biUnion id), supDist (parentBlock ℓ.side c.1) z ≤ wallMargin →
        W c.1 c.2 = Wl c.1 c.2) →
      IsBaseChoice ℓ.baseDepth (stepHotLumps ℓ (sitesInBlocks ℓ.side (awayFromLumps H)) W) b →
      HoleSavingOnTorus ℓ cE t (awayFromLumps H)
        (awayFromLumps H \ thickening lumpRange ((topHotLumps ℓ (awayFromLumps H) V).biUnion id))
        (topHotLumps ℓ (awayFromLumps H) V).card V W Wl b
  cold : ∀ (t n : ℕ) [NeZero n], 4096 ≤ n → ∀ (V : TorusField n) (W Wl : TorusField (n * ℓ.side))
      (b : BaseChoice ℓ.side n),
      IsCold (9 / 8 * ℓ.threshold) V →
      IsMinimizingField ℓ.coupling (cellsOfSites (torusFrame ℓ.side t n) (Finset.univ : Finset (TorusSite n)))
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).top V)
        (readAtLevel (torusFrame ℓ.side t n) (torusFrame ℓ.side t n).depth Wl) →
      IsBaseChoice ℓ.baseDepth (stepHotLumps ℓ (sitesInBlocks ℓ.side Finset.univ) W) b →
      HoleSavingOnTorus ℓ cE t Finset.univ Finset.univ 0 V W Wl b
end YangMills.Construction.HoleOnTori
end

namespace YangMills.Construction.RenormalizationStepParameters
open HoleBounds HoleOnTori
def HoleSavingAtFixedParameters : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∀ y : ℝ, HoleSavingBounds (T.stepParameters y) T.cE
end YangMills.Construction.RenormalizationStepParameters
