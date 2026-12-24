import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
namespace YangMills.Construction.CellWindows
open TorusFields TorusLumps StepSettings WeightedResponses
theorem thickening_subset {n : ℕ} [NeZero n] (m : ℕ) {X X' : Finset (TorusSite n)} (h : X ⊆ X') :
    thickening m X ⊆ thickening m X' := Finset.monotone_filter_right _ fun _ _ ⟨x, hx, hd⟩ => ⟨x, h hx, hd⟩
theorem coreBlocks_mono {n L : ℕ} [NeZero n] [NeZero L] (r : ℕ) {θ θ' : Finset (TorusSite (n * L))}
    (h : θ ⊆ θ') : coreBlocks L r θ ⊆ coreBlocks L r θ' := Finset.monotone_filter_right _ fun _ _ =>
    Finset.Nonempty.mono (Finset.inter_subset_inter_left (thickening_subset _ h))
end YangMills.Construction.CellWindows
