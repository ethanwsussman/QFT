import YangMills.Continuum.Geometry.TimeSlicesAndOpenSets
open scoped ContDiff ENNReal
namespace YangMills.Construction.ConfigSpace
variable {n : ℕ}
theorem isOpen_distinctArgs : IsOpen (distinctArgs n) := by
  rw [← isClosed_compl_iff, compl_distinctArgs, diagonalSet]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)
theorem isOpen_posTimeSet : IsOpen (posTimeSet n) := by
  rw [posTimeSet, Set.ofPred_and, Set.ofPred_forall]
  refine isOpen_distinctArgs.inter (isOpen_iInter_of_finite fun i => ?_)
  exact isOpen_lt continuous_const ((continuous_apply (3 : Fin 4)).comp (continuous_apply i))
theorem isOpen_negTimeSet : IsOpen (negTimeSet n) := by
  rw [negTimeSet, Set.ofPred_and, Set.ofPred_forall]
  refine isOpen_distinctArgs.inter (isOpen_iInter_of_finite fun i => ?_)
  have hc : Continuous fun x : Config n => argTime x i := (continuous_apply (3 : Fin 4)).comp (continuous_apply i)
  exact isOpen_lt continuous_const hc.neg
end YangMills.Construction.ConfigSpace
