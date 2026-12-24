import YangMills.Response.Bounds.ExponentBetweenBoundsProof
import YangMills.Polymers.Defects.EnergyInTheChart
import YangMills.Polymers.Bounds.RimMomentsOfALaw
namespace YangMills.Construction.CellCounting
open BlockAverages
variable {F : BlockFrame}
theorem enclosingCell_cellCentre_add (hL : Odd F.blockSide) (z : F.Cell) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) :
    enclosingCell (cellCentre F.depth z + siteOfCoords F.depth h : F.Site F.depth) = z := by apply _root_.YangMills.Construction.BlockAverages.ChartOverTop.enclosingCell_blockPoint <;> assumption
theorem sitesPerCellLePow_holds : SitesPerCellLePow := fun F S hL _ z => by
  simpa using taggedSitesPerCell (F := F) hL (fun y : ↥(sitesOfCells S F.depth) => (y.1, ()))
    (fun _ _ h => Subtype.ext (congrArg Prod.fst h)) z
end YangMills.Construction.CellCounting

namespace YangMills.Construction.Estimates
open BlockAverages ColdStepAtMirrorFrames
theorem cellBondsCard : cellBondsCardStatement := fun F hL _ z => by
  rw [Nat.mul_comm 4]
  exact CellCounting.bondsAtCell (F := F) hL (fun b : FrameChordBond F => b.1) Subtype.val_injective z
end YangMills.Construction.Estimates
namespace YangMills.Construction.Estimates
open BlockAverages
theorem cellOffsetStatement_holds : cellOffsetStatement := fun F hodd _ => by
  refine ⟨fun Y h o k ho => CellCounting.enclosingCell_cellCentre_add hodd _ o ho,
    fun Y z => (PatchPoints.eq_add_siteOfCoords_cellDisplacement Y z).symm,
    fun Y z i => PatchPoints.natAbs_valMinAbs_le_cellSupDist z Y i, @fun q hq Y a b ha hb => ?_⟩
  have small : ∀ i, F.extent i = 0 ∨ 2 * q + 2 < F.extent i := fun i => Or.inr (hq i)
  constructor
  · funext i; rw [Estimates.cellOffset, add_sub_cancel_left]
    exact valMinAbs_of_small_top_offset small i (A := a i) (by have := ha i; omega)
  · unfold cellSupDist; refine Finset.sup_congr rfl fun i _ => congrArg Int.natAbs ?_
    have e : (Y + siteOfCoords F.top a : F.Cell) i - (Y + siteOfCoords F.top b : F.Cell) i =
        ((a i - b i : ℤ) : ZMod (F.period F.top i)) := by simp [siteOfCoords]
    rw [e]
    exact valMinAbs_of_small_top_offset small i (A := a i - b i) (by linarith [ha i, hb i, abs_sub (a i) (b i)])
end YangMills.Construction.Estimates
noncomputable section
namespace YangMills.Construction.TorusComparison
open BlockAverages ColdStepAtMirrorFrames
namespace BondsNearCells
variable {F : BlockFrame}
def bondOffsets (L q : ℕ) : Set ((Fin 4 → ℤ) × (Fin 4 → ℤ) × Fin 4) :=
  {i | (∀ l, 2 * |i.1 l| ≤ q) ∧ i.2.1 ∈ centredCube L ∧
    ¬ (i.2.1 i.2.2 ≠ ((L : ℤ) - 1) / 2 ∧ ∀ l, i.2.2 < l → i.2.1 l = 0)}
def chordBondAtOffsets (hB : BlocksCoverLowerLevel) (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i)
    (Y : F.Cell) (q : ℕ) (i : ↥(bondOffsets F.blockSide q)) : ↥(chordBonds (finiteCells F)) :=
  ⟨fineBondAt Y i.1.1 i.1.2.1 i.1.2.2, (hB.mem_chordBonds_iff hL (F.extent_ge_of_lower hs (by decide)) _).2 (by
    have hi := i.2
    unfold fineBondAt; rw [TopLevelSites.isAxialTreeBond_iff hL hs _ _ hi.2.1]
    exact hi.2.2)⟩
open ColdStepAtMirrorFrames.BlockOffsets (cellOffset_offset) in
theorem chordBondAtOffsets_injective (hB : BlocksCoverLowerLevel) (hL : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (q : ℕ) (hq : ∀ i, 2 * q + 2 < F.extent i) :
    Function.Injective (chordBondAtOffsets hB hL hs Y q) := by
  rintro ⟨⟨h, o, k⟩, hi⟩ ⟨⟨h', o', k'⟩, hi'⟩ heq
  have e0 : fineBondAt Y h o k = fineBondAt Y h' o' k' := congrArg Subtype.val heq
  have ek : k = k' := congrArg Prod.snd e0
  have es : (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o : F.Site F.depth) =
      cellCentre F.depth (Y + siteOfCoords F.top h') + siteOfCoords F.depth o' := congrArg Prod.fst e0
  have ec := congrArg enclosingCell es
  rw [CellCounting.enclosingCell_cellCentre_add hL _ _ hi.2.1, CellCounting.enclosingCell_cellCentre_add hL _ _ hi'.2.1] at ec
  have eo := congrArg cellOffset es
  rw [cellOffset_offset hL hs _ _ hi.2.1, cellOffset_offset hL hs _ _ hi'.2.1] at eo
  have off := (Estimates.cellOffsetStatement_holds F hL hs).2.2.2 q hq Y
  have eh : h = h' := by rw [← (off h h hi.1 hi.1).1, ec, (off h' h' hi'.1 hi'.1).1]
  subst ek; subst eh
  subst eo; rfl
theorem chordBondAtOffsets_mem_bondsNearCell (hB : BlocksCoverLowerLevel) (hL : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (q : ℕ) (hq : ∀ i, 2 * q + 2 < F.extent i)
    (i : ↥(bondOffsets F.blockSide q)) : chordBondAtOffsets hB hL hs Y q i ∈ bondsNearCell Y q := by
  have hi := i.2
  unfold bondsNearCell; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  show 2 * cellSupDist (enclosingCell (fineBondAt Y i.1.1 i.1.2.1 i.1.2.2).1) Y ≤ q; unfold fineBondAt
  simp only; rw [CellCounting.enclosingCell_cellCentre_add hL _ _ hi.2.1]
  suffices cellSupDist (Y + siteOfCoords F.top i.1.1) Y ≤ q / 2 by omega
  apply BlockWeights.cellSupDist_add_siteOfCoords_le; intro l
  have := hi.1 l; omega
theorem exists_chordBondAtOffsets_eq (hB : BlocksCoverLowerLevel) (hL : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell) (q : ℕ) (b : ↥(chordBonds (finiteCells F))) (hb : b ∈ bondsNearCell Y q) :
    ∃ i, chordBondAtOffsets hB hL hs Y q i = b := by
  have hs0 : ∀ i, 0 < F.extent i := fun l => by have := hs l; omega
  obtain ⟨z, -, hxz⟩ := Finset.mem_biUnion.1 (hB F hL hs0 b.1.1)
  obtain ⟨o, ho, hzo⟩ := Finset.mem_image.1 hxz; rw [F.top_sub_depth, pow_one] at ho
  have hcell : enclosingCell b.1.1 = z := by
    simpa only [← hzo] using! CellCounting.enclosingCell_cellCentre_add hL z o ho
  have hnear : 2 * cellSupDist z Y ≤ q := by
    have := (Finset.mem_filter.1 hb).2; rwa [hcell] at this
  let h := Estimates.cellOffset Y z
  obtain ⟨_, offset, bound, _⟩ := Estimates.cellOffsetStatement_holds F hL hs
  have hzh : Y + siteOfCoords F.top h = z := offset Y z
  have hbd (l) : 2 * |h l| ≤ q := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (Nat.mul_le_mul_left 2 (bound Y z l)).trans hnear
  have hnt : ¬ IsAxialTreeBond b.1 := by
    classical
    exact (Finset.mem_filter.mp b.2).2
  have hbe : b.1 = (cellCentre F.depth z + siteOfCoords F.depth o, b.1.2) := by rw [hzo]
  have ht : ¬ (o b.1.2 ≠ ((F.blockSide : ℤ) - 1) / 2 ∧ ∀ l, b.1.2 < l → o l = 0) := by
    change ¬ TopLevelSites.IsTreeOffset F.blockSide (o, b.1.2)
    rwa [← TopLevelSites.isAxialTreeBond_iff hL hs z o ho b.1.2, ← hbe]
  refine ⟨⟨(h, o, b.1.2), ⟨hbd, ho, ht⟩⟩, Subtype.ext (show fineBondAt Y h o b.1.2 = b.1 from ?_)⟩
  unfold fineBondAt; rw [hzh, hbe]
end BondsNearCells
open BondsNearCells in
theorem bondsNearCellsPairStatement_of_blocksCover (hB : BlocksCoverLowerLevel) :
    bondsNearCellsPairStatement := fun F F' Y Y' q hL hL' hq hq' => by
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by have := hq i; omega
  have hs' : ∀ i, 2 ≤ F'.extent i := fun i => by have := hq' i; omega
  have hLo : Odd F'.blockSide := by rw [hL']; exact hL
  have e (i : ↥(bondOffsets F.blockSide q)) : i.1 ∈ bondOffsets F'.blockSide q := by rw [hL']; exact i.2
  let j := chordBondAtOffsets hB hL hs Y q
  let j' : ↥(bondOffsets F.blockSide q) → ↥(chordBonds (finiteCells F')) :=
    fun i => chordBondAtOffsets hB hLo hs' Y' q ⟨i.1, e i⟩
  classical
  have hj := chordBondAtOffsets_injective hB hL hs Y q hq
  refine ⟨↥(bondOffsets F.blockSide q), Fintype.ofInjective j hj, inferInstance, j, j',
    ⟨⟨hj, ?_, ?_, ?_⟩, fun i => ⟨i.1.1, i.1.2.1, i.1.2.2, i.2.1, i.2.2.1, rfl, rfl⟩⟩⟩
  · intro a b hab; have := chordBondAtOffsets_injective hB hLo hs' Y' q hq' hab
    exact Subtype.ext (congrArg (fun c : ↥(bondOffsets F'.blockSide q) => c.1) this)
  · refine fun b => ⟨exists_chordBondAtOffsets_eq hB hL hs Y q b, ?_⟩
    · rintro ⟨i, rfl⟩; exact chordBondAtOffsets_mem_bondsNearCell hB hL hs Y q hq i
  · refine fun b => ⟨fun hb => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_chordBondAtOffsets_eq hB hLo hs' Y' q b hb
      exact ⟨⟨i.1, by rw [← hL']; exact i.2⟩, hi⟩
    · rintro ⟨i, rfl⟩; exact chordBondAtOffsets_mem_bondsNearCell hB hLo hs' Y' q hq' _
end YangMills.Construction.TorusComparison
end
