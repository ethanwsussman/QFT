import YangMills.Minimizers.Defects.TreeGaugeOfAField
import YangMills.Minimizers.AxialLadder

noncomputable section
namespace YangMills.Construction.BlockAverages.ChartFloor
open GaugeFixing
variable {F : BlockFrame}

abbrev basisOffset (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
theorem basisOffset_apply (i k : Fin 4) : basisOffset i k = if k = i then 1 else 0 := by
  simp [basisOffset, Pi.single_apply]
theorem add_basisOffset_mem {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide) {i : Fin 4}
    (hi : a i < halfSide F.blockSide) : a + basisOffset i ∈ centredCube F.blockSide := by
  exact (mem_centredCube_step_iff ha i).2 hi

variable {S : Finset F.Cell}
abbrev axialSite (y : F.Cell) (u : Fin 4 → ℤ) : F.Site F.depth := cellCentre F.depth y + siteOfCoords F.depth u

/-- Apply the axial ladder bound in the centred cube of a block. The same
argument controls a link relative to one and its variation relative to zero. -/
theorem norm_le_of_tree_steps {α E : Type} [NormedAddCommGroup E] (X : F.Site F.depth → Fin 4 → α) (f : α → E) (w : α)
    {R : ℝ} (hR0 : 0 ≤ R) (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S)
    (tree : ∀ {a i}, a ∈ centredCube F.blockSide → a + basisOffset i ∈ centredCube F.blockSide →
      (∀ l, i < l → a l = 0) → X (axialSite y a) i = w)
    (step : ∀ x i l, (x, i, l) ∈ innerPlaquettes S F.depth → enclosingCell x = y →
      X x l = w → X (x + unitStep F.depth i) l = w → ‖f (X x i) - f (X (x + unitStep F.depth l) i)‖ ≤ R)
    (a : Fin 4 → ℤ) (i : Fin 4) (ha : a ∈ centredCube F.blockSide) (ha' : a + basisOffset i ∈ centredCube F.blockSide) :
    ‖f (X (axialSite y a) i) - f w‖ ≤ 2 * F.blockSide * R := by
  let r := F.blockSide / 2
  have hside := blockSide_eq_two_mul_halfSide_add_one hodd
  have box (b) : b ∈ centredCube F.blockSide ↔ TorusFields.OffsetInBox r b := by
    rw [mem_centredCube_iff_abs_le, show halfSide F.blockSide = (r : ℤ) by unfold r; omega]
    rfl
  have loc {b} (hb : TorusFields.OffsetInBox r b) :
      axialSite y b ∈ sitesOfCells S F.depth ∧ enclosingCell (axialSite y b) = y := by
    have hb' : b ∈ centredCube (F.blockSide ^ (F.top - F.depth)) := by
      simpa only [top_sub_depth, pow_one] using (box _).2 hb
    exact ⟨mem_sitesOfCells.2 ⟨y, hy, b, hb', rfl⟩, BlockLines.enclosingCell_cellCentre_add hodd y b hb'⟩
  have shift b j : axialSite y b + unitStep F.depth j = axialSite y (b + basisOffset j) :=
    cellCentre_add_siteOfCoords_add_unitStep y b j
  refine (TorusFields.AxialLadder.norm_sub_le (fun b j => f (X (axialSite y b) j)) (f w) hR0
    (fun b i hb hb' hz => congrArg f (tree ((box _).2 hb) ((box _).2 hb') hz))
    ?_ a i ((box _).1 ha) ((box _).1 ha')).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 * r ≤ 2 * F.blockSide by unfold r; omega)) hR0)
  intro b j l hj h1 h2 h3 h4 hz; rw [← shift]
  refine step _ _ _ (mem_innerPlaquettes_of_corners hj (loc h1).1 (by rw [shift]; exact (loc h2).1)
    (by rw [shift]; exact (loc h3).1) (by rw [shift, shift]; exact (loc h4).1))
    (loc h1).2 (tree ((box _).2 h1) ((box _).2 h3) hz) ?_
  rw [shift]
  exact tree ((box _).2 h2) ((box _).2 h4) fun k hk => by simp [Pi.single_eq_of_ne (hj.trans hk).ne', hz k hk]

end YangMills.Construction.BlockAverages.ChartFloor
