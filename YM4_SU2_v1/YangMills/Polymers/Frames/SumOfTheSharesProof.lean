import YangMills.Minimizers.Chains.LeastValuesOfAChainProof
import YangMills.Minimizers.Chains.LinesOfTheBlocksOfABond
import YangMills.Polymers.Frames.SitesOfABlock
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
namespace CellShares
theorem mem_finiteCells (hs : ∀ i, 2 ≤ F.extent i) (z : F.Cell) : z ∈ finiteCells F :=
  mem_finiteCells_of_pos_extent (F.extent_ge_of_lower (m := 1) hs (by omega)) z
theorem exists_minimizing_chain_below (a : ℝ) (S : Finset F.Cell) (W : F.GaugeField F.depth) :
    ∃ X, IsMinimizingChainBelow a S W X := by
  obtain ⟨X, hX, he⟩ := MinimalChain.exists_chain_partialChainAction_eq a S F.depth W
  refine ⟨X, hX, fun Y hY => he.trans_le ?_⟩
  rw [← hY]; exact MinimalChain.minimalAction_le_partialChainAction a S Y F.depth
theorem exists_chain_realizing_shares (a : ℝ) (W : F.GaugeField F.depth) : ∃ X : F.FieldChain, X F.depth = W ∧
      chainActionBelow a (finiteCells F) X = minimalAction a (finiteCells F) F.depth W ∧
      ∀ y, minimalSiteShare a y W = chainSiteShare a (finiteCells F) y X := by
  have hex := exists_minimizing_chain_below a (finiteCells F) W
  exact ⟨hex.choose, hex.choose_spec.1,
    MinimalChain.cost_eq_of_minimizing (a := a) (S := finiteCells F) (X := hex.choose)
      hex.choose_spec.1 hex.choose_spec.2, fun _ => by rw [minimalSiteShare, dif_pos hex]⟩
end CellShares
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ClusterExpansionOfAStep.LevelShare
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
-- Minimal
variable {F : BlockFrame}
open Classical in
theorem chainSiteShare_congr (a : ℝ) (S : Finset F.Cell) (y : F.Site F.depth) (X X' : F.FieldChain)
    (h : ∀ j, j ≤ F.depth → X j = X' j) : chainSiteShare a S y X = chainSiteShare a S y X' := by
  have h0 : X 0 = X' 0 := h 0 (by omega)
  refine congrArg₂ (· + ·) ?_ (congrArg (a * ·) ?_)
  · exact Finset.sum_congr rfl fun p _ => by rw [h0]
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c _ => ?_
    have hlt := Finset.mem_range.mp hj
    rw [h j hlt.le, h (j + 1) hlt]
theorem update_top_of_le_depth (Z : F.FieldChain) (V : F.GaugeField F.top) {j : ℕ} (hj : j ≤ F.depth) :
    Function.update Z F.top V j = Z j :=
  Function.update_of_ne (by show j ≠ F.depth + 1; omega) _ _
end YangMills.Construction.ClusterExpansionOfAStep.LevelShare
