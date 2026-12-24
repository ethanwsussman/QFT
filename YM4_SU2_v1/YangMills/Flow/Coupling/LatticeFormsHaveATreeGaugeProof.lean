import YangMills.Minimizers.Defects.TreeGaugeOfAField
namespace YangMills.Construction.FlatLinearization
open YangMills.Construction.BlockAverages YangMills.Construction.FlatPairing YangMills.Construction.LatticeFractionalIntegration
section Tree
variable {E : Type*} [AddCommGroup E]
open StaircaseHomotopy
/-- Every strip after an axial tree edge has length zero. Earlier strips have zero offset. -/
private theorem staircase_tree_step (w : Lattice4 → Fin 4 → E) (o : Lattice4) (i : Fin 4)
    (ho : ∀ j, i < j → o j = 0) : staircaseSum w 0 (o + basisVector i) - staircaseSum w 0 o = w o i := by
  have h := staircaseSum_strip w 0 1 (Or.inl rfl) (Or.inr rfl) i 0 o
  simp only [zero_smul, one_smul, zero_add, add_zero, Pi.zero_apply, sub_zero] at h
  apply sub_eq_zero.mp; rw [h]
  refine Finset.sum_eq_zero fun j _ => ?_; rcases le_or_gt j i with hj | hj
  · simp [stageOffset, (hj : j.val ≤ i.val)]
  · simp [ho j hj, lineSum_zero]

/-- Prescribe the value at every cell centre and the difference along each axial tree edge. -/
theorem exists_of_treeDifferences {F : BlockFrame} (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (c : F.Cell → E)
    (ζ : F.Site F.depth × Fin 4 → E) : ∃ g : F.Site F.depth → E, (∀ z, g (cellCentre F.depth z) = c z) ∧
    ∀ b, IsAxialTreeBond b → g (b.1 + unitStep F.depth b.2) - g b.1 = ζ b := by
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  let ξ (z : F.Cell) (o : Lattice4) (i : Fin 4) := ζ (cellCentre F.depth z + siteOfCoords F.depth o, i)
  let g (x : F.Site F.depth) := c (enclosingCell x) + staircaseSum (ξ (enclosingCell x)) 0 (cellOffset x)
  have value (z : F.Cell) (o) (ho : o ∈ centredCube F.blockSide) :
      g (cellCentre F.depth z + siteOfCoords F.depth o) = c z + staircaseSum (ξ z) 0 o := by
    unfold g
    rw [GaugeFixing.enclosingCell_cellCentre_add hs' hL z o ho, GaugeFixing.cellOffset_cellCentre_add hs' hL z o ho]
  refine ⟨g, fun z => ?_, ?_⟩
  · simpa [siteOfCoords_zero, staircaseSum, lineSum_zero] using value z 0 (GaugeFixing.zero_mem_centredCube hL)
  · rintro ⟨x, i⟩ ht; obtain ⟨ho, hx⟩ := GaugeFixing.cellOffset_mem_and_eq hs' hL x
    have ho' := (GaugeFixing.mem_centredCube_step_iff ho i).mpr
      (GaugeFixing.cellOffset_lt_of_not_isCrossingBond hs hL x i ht.1)
    have step := staircase_tree_step (ξ (enclosingCell x)) (cellOffset x) i ht.2; unfold basisVector at step
    change g (x + unitStep F.depth i) - g x = ζ (x, i)
    conv_lhs => rw [← hx, GaugeFixing.cellCentre_add_siteOfCoords_add_unitStep]
    rw [value _ _ ho', value _ _ ho, add_sub_add_left_eq_sub, step]; exact congrArg (fun y => ζ (y, i)) hx
end Tree

end YangMills.Construction.FlatLinearization
