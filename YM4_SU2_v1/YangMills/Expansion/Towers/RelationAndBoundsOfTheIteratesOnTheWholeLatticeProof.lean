import YangMills.Polymers.CovariantAveragesAtTheTrivialConfigurationProof
import YangMills.Lattice.GaugeGroup.LocalExpLogBounds
import YangMills.Expansion.Towers.BlocksStraightPathsContoursAndPivotBondsOfATowerProof
namespace YangMills.Construction.Tower.ComplexCoarsening
open Set
open scoped Matrix.Norms.L2Operator
open YangMills.Construction.Matrices
section RealSubspace
variable (W : Submodule ℝ ComplexMatrix2)
theorem ofReal_smul_mem (w : ℝ) {X : ComplexMatrix2} (hX : X ∈ W) : (w : ℂ) • X ∈ W := by
  simpa only [Complex.coe_smul] using! W.smul_mem w hX
theorem list_map_sum_mem {β : Type*} (A : β → ComplexMatrix2) (h : ∀ b, A b ∈ W)
    (Γ : List β) : (Γ.map A).sum ∈ W := list_sum_mem fun x hx => by
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; exact h b
end RealSubspace
section Coarsening
variable {L n k : ℕ}
noncomputable abbrev tracelessReal : Submodule ℝ ComplexMatrix2 := ComplexMatrix2.traceless.restrictScalars ℝ
theorem bondForm_apply_mem (W : Submodule ℝ ComplexMatrix2) {j : ℕ} {B : Edge L n k j → ComplexMatrix2}
    (hB : PeriodicLattice.IsBondForm (W : Set ComplexMatrix2) B) (b : Edge L n k j) : B b ∈ W := by
  by_cases hb : b.IsPositivelyOriented
  · exact hB.1 b hb
  · simpa only [hB.2 b, neg_neg] using! W.neg_mem (hB.1 _ (PeriodicLattice.Bond.opposite_isPositivelyOriented hb))
theorem contourFormAverage_mem (W : Submodule ℝ ComplexMatrix2) {i j : ℕ} {B : Edge L n k j → ComplexMatrix2}
    (hB : PeriodicLattice.IsBondForm (W : Set ComplexMatrix2) B) (y : Vertex L n k i)
    (x : Vertex L n k j) : PeriodicLattice.contourFormAverage B y x ∈ W :=
  ofReal_smul_mem W _ (W.sum_mem fun _ _ => list_map_sum_mem W B (bondForm_apply_mem W hB) _)
variable (W : Submodule ℝ ComplexMatrix2) {j : ℕ} {B : Edge L n k j → ComplexMatrix2}
variable (hB : PeriodicLattice.IsBondForm (W : Set ComplexMatrix2) B)
include W j B hB
theorem linearSmoothing_apply_mem (c : Edge L n k (j + 1)) : linearSmoothing L n k j B c ∈ W := by
  show PeriodicLattice.inverseFourthPowerWeight L • PeriodicLattice.linearBlockSum B c ∈ W
  unfold PeriodicLattice.linearBlockSum; refine ofReal_smul_mem W ((L : ℝ) ^ (-4 : ℤ)) ?_
  refine finsum_mem_induction (· ∈ W) W.zero_mem (fun _ _ => W.add_mem) ?_
  exact @fun x _ => W.sub_mem (W.add_mem (contourFormAverage_mem W hB _ _)
      (list_map_sum_mem W B (bondForm_apply_mem W hB) _)) (contourFormAverage_mem W hB _ _)
end Coarsening
end YangMills.Construction.Tower.ComplexCoarsening
