import YangMills.Gibbs.Chessboard.ChessboardEstimate
import YangMills.Gibbs.Chessboard.TransferPicture
import YangMills.Gibbs.Chessboard.ExpectationOnTheSideGroup
import YangMills.Gibbs.Fields.TorusCover
open Set MeasureTheory
namespace YangMills.Construction.ChessboardTori
open YangMills.Construction.InfiniteLattice (AmbientSpace)
namespace ChessboardEstimateAndSubadditivity
section CellObservables
variable {D : ChessboardSetup}
theorem one_mem_cellObservables (S : Set AmbientSpace) : (fun _ => 1) ∈ ReflectionGrid.cellObservables (D := D) S :=
  ⟨fun _ => 1, measurable_const, ⟨1, by simp⟩, rfl⟩
theorem isBoundedObservable_of_mem_cellObservables {S : Set AmbientSpace} {F : D.GaugeField → ℂ}
    (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) : InfiniteLattice.IsBoundedObservable F :=
  (ReflectionGrid.cellObservables_mem hF).1
theorem isBoundedObservable_finset_prod {a : ℝ} {ι : Type*} (s : Finset ι)
    (A : ι → InfiniteLattice.GaugeField a → ℂ) (h : ∀ i ∈ s, InfiniteLattice.IsBoundedObservable (A i)) :
    InfiniteLattice.IsBoundedObservable fun U => ∏ i ∈ s, A i U := by
  refine ⟨Finset.measurable_prod _ fun i hi => (h i hi).1, ?_⟩
  choose! C hC using fun i hi => (h i hi).2
  refine ⟨∏ i ∈ s, C i, fun U => ?_⟩
  rw [norm_prod]; exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i hi => hC i hi U
end CellObservables
end ChessboardEstimateAndSubadditivity
end YangMills.Construction.ChessboardTori
