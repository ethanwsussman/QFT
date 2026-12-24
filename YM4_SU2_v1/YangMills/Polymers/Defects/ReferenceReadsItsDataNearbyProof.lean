import YangMills.Polymers.Chains.SizesAtAGoodCellProof
import YangMills.Polymers.Chains.CurlOfTheTopAverageProof
open scoped Quaternion Classical
namespace YangMills.Construction.CellTerms.ReferenceLocality
open BlockAverages LumpContours
variable {F : BlockFrame}
theorem cellSupDist_add_siteOfCoords_le (y : F.Cell) (a : Fin 4 → ℤ) (r : ℕ) (ha : ∀ i, |a i| ≤ r) :
    cellSupDist y (y + siteOfCoords F.top a) ≤ r :=
  (BlockLines.cellSupDist_comm _ _).trans_le (BlockWeights.cellSupDist_add_siteOfCoords_le y a ha)
theorem sum_eq_sum_of_support_iff {M : Type} [AddCommMonoid M] {S S' : Finset F.Cell} (g : F.Cell → M)
    (h : ∀ y, g y ≠ 0 → (y ∈ S ↔ y ∈ S')) : ∑ y ∈ S, g y = ∑ y ∈ S', g y := by
  exact Finset.sum_congr_of_eq_on_inter (fun y hy hy' => Classical.byContradiction fun hn => hy' ((h y hn).mp hy))
    (fun y hy' hy => Classical.byContradiction fun hn => hy ((h y hn).mpr hy')) (fun _ _ _ => rfl)
section Agreement
variable {S S' : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem cellPartition_eq_zero_of_cellCutoff_eq_zero {T : Finset F.Cell} {x : F.Site 0} {y : F.Cell}
    (h : cellCutoff x y = 0) : cellPartition T x y = 0 := by simp [cellPartition, h]
theorem cellPartition_eq_of_agreeNear (hL : Odd F.blockSide) (h : AgreeNear 100 S S' z) {x : F.Site 0}
    (hx : enclosingCell x = z) (y : F.Cell) : cellPartition S x y = cellPartition S' x y := by
  unfold cellPartition; congr 1
  refine sum_eq_sum_of_support_iff _ fun w hw => ?_
  have hb : cellCutoff x w ≠ 0 := fun h0 => hw (by simp [h0])
  have := PatchPoints.cellSupDist_le_one_of_cellCutoff hL hb
  rw [hx] at this; exact h w (by omega)
theorem cellParallelTransport_eq_of_agreeNear (h : AgreeNear 100 S S' z) {y : F.Cell}
    (hy : cellSupDist z y ≤ 1) (y' : F.Cell) : cellParallelTransport S V y y' = cellParallelTransport S' V y y' := by
  have hS (e) (he : WithinRadius 100 e) := h _ (cellSupDist_add_siteOfCoords_le z e 100 he)
  have hd (i) : |cellDisplacement z y i| + 64 ≤ ((100 : ℕ) : ℤ) := by
    have hu := PatchLocality.abs_cellDisplacement_le (z := z) (y := y) i
    rw [BlockLines.cellSupDist_comm] at hu; omega
  have he := PatchLocality.closedOrthant_eq_of_agree hS hd
  rw [← PatchPoints.eq_add_siteOfCoords_cellDisplacement] at he; simp only [cellParallelTransport, he]
theorem leadingFrame_eq_of_agreeNear (hL : Odd F.blockSide) (h : AgreeNear 100 S S' z)
    {x : F.Site 0} (hx : enclosingCell x = z) (y : F.Cell) : leadingFrame S V x y = leadingFrame S' V x y := by
  have near (w) (hw : cellCutoff x w ≠ 0) : cellSupDist z w ≤ 1 := by
    simpa only [← hx] using PatchPoints.cellSupDist_le_one_of_cellCutoff hL hw
  have hp := cellPartition_eq_of_agreeNear hL h hx
  have ht (n) : ∀ w, cellSupDist z w ≤ 1 → frameIterate S V x n w = frameIterate S' V x n w := by
    induction n with
    | zero =>
      intro w hw; simp only [frameIterate, hx, cellParallelTransport_eq_of_agreeNear (V := V) h hw]
    | succ n ih =>
      have ha (w) (hw : cellSupDist z w ≤ 1) :
          frameAverage S V x (frameIterate S V x n) w = frameAverage S' V x (frameIterate S' V x n) w := by
        unfold frameAverage; rw [sum_eq_sum_of_support_iff (S := S) (S' := S')]
        · refine Finset.sum_congr rfl fun k _ => ?_; rw [hp]
          by_cases hk : cellCutoff x k = 0
          · simp [cellPartition_eq_zero_of_cellCutoff_eq_zero (T := S') hk]
          rw [cellParallelTransport_eq_of_agreeNear (V := V) h hw k, ih k (near k hk)]
        · intro k hk
          have h0 : cellCutoff x k ≠ 0 := fun he => hk (by
            simp [cellPartition_eq_zero_of_cellCutoff_eq_zero (T := S) he])
          exact h k (by have := near k h0; omega)
      intro w hw
      simp only [frameIterate, ih w hw, hx, ha w hw, ha z (by rw [BlockLines.cellSupDist_self]; omega)]
  by_cases hy : cellCutoff x y = 0
  · rw [LocalPartition.leadingFrame_zero hy, LocalPartition.leadingFrame_zero hy]
  rw [leadingFrame, leadingFrame, hp, show (fun n => frameIterate S V x n y) =
    (fun n => frameIterate S' V x n y) from funext fun n => ht n y (near y hy)]
theorem quaternionPairing_leadingFrame_eq_of_agreeNear (hL : Odd F.blockSide) {z' : F.Cell} (h : AgreeNear 100 S S' z)
    (h' : AgreeNear 100 S S' z') {x x' : F.Site 0} (hx : enclosingCell x = z) (hx' : enclosingCell x' = z') :
    quaternionPairing S' (leadingFrame S' V x) (leadingFrame S' V x') =
      quaternionPairing S (leadingFrame S V x) (leadingFrame S V x') := by
  symm; unfold quaternionPairing; rw [sum_eq_sum_of_support_iff (S := S) (S' := S')]
  · exact Finset.sum_congr rfl fun y _ => by
      rw [leadingFrame_eq_of_agreeNear (V := V) hL h hx y, leadingFrame_eq_of_agreeNear (V := V) hL h' hx' y]
  · intro y hy
    have hb : cellCutoff x y ≠ 0 := fun e => hy (by
      rw [LocalPartition.leadingFrame_zero e, star_zero, zero_mul])
    have := PatchPoints.cellSupDist_le_one_of_cellCutoff hL hb
    rw [hx] at this; exact h y (by omega)
end Agreement
theorem sameReference_of_agreeNear {S S' C : Finset F.Cell} (V : F.GaugeField F.top) (hL : Odd F.blockSide)
    (hsame : ∀ z ∈ C, AgreeNear 100 S S' z) : SameReference C (referenceFieldChain S V) (referenceFieldChain S' V) := by
  intro j hj x i hx hx'
  have refAt (A : Finset F.Cell) : referenceFieldChain A V j = referenceGaugeField A V j := by
    exact Function.update_of_ne hj.ne _ _
  rw [refAt S, refAt S']; unfold referenceGaugeField
  have atSite (y : F.Site j) (hy : y ∈ sitesOfCells C j) := hsame _ (BlockLines.enclosingCell_mem hL hy)
  rw [quaternionPairing_leadingFrame_eq_of_agreeNear (V := V) hL (atSite x hx) (atSite _ hx')
    (GaugeChangeDensity.enclosingCell_baseSite hL hj.le x) (GaugeChangeDensity.enclosingCell_baseSite hL hj.le _)]
end YangMills.Construction.CellTerms.ReferenceLocality
