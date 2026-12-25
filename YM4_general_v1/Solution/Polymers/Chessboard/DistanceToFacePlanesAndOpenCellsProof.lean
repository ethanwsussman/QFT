import Solution.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof  import Solution.Polymers.States.DominationOnTheLeastTorusProof  import Solution.Polymers.Observables.WilsonResponses  import Solution.Polymers.Observables.ChainStatesAndDensities  set_option autoImplicit false
namespace YangMills.Construction.StateLaws  open InfiniteLattice TorusMetric
lemma abs_apply_le_euclid (v : AmbientSpace) (μ : Fin 4) : |v μ| ≤ euclidNormVec v := by apply Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec
end YangMills.Construction.StateLaws  section  open Set  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace WallDistance
theorem euclidNormVec_sub_update (x : AmbientSpace) (i : Fin 4) (c : ℝ) : TorusMetric.euclidNormVec (x - Function.update x i c) = |x i - c| := by rw [TorusMetric.euclidNormVec, Fintype.sum_eq_single i]; · { simp [Real.sqrt_sq_eq_abs] }; · { intro j hj; simp [Function.update_of_ne hj] }
variable {D : ChessboardSetup} (G : ReflectionGrid D)  open ReflectionPeriodicWeightsAsCellFunctions (mem_interior_cell_iff)
theorem convex_subset_interior_cell {C : Set AmbientSpace} (hC : Convex ℝ C) (hd : Disjoint C G.walls) : ∃ S ∈ G.cellSet, C ⊆ interior S := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨_, mem_range_self 0, empty_subset _⟩
  let n := fun i => ⌊(x i - G.origin i) / G.cellSide⌋; have hi := (mem_interior_cell_iff G n x).mp (ReflectionPeriodicWeightsAsCellFunctions.mem_interior_cell_floor G (disjoint_left.mp hd hx)); refine ⟨G.cell n, mem_range_self _, fun z hz => (mem_interior_cell_iff G n z).mpr (fun i => ?_)⟩
  have avoid (k : ℤ) {a b : AmbientSpace} (ha : a ∈ C) (hb : b ∈ C)
      (lo : a i ≤ G.origin i + k * G.cellSide) (up : G.origin i + k * G.cellSide ≤ b i) : False := by
    obtain ⟨u, hu, he⟩ := hC.isPreconnected.intermediate_value ha hb (f := fun v : AmbientSpace => v i) (continuous_apply i).continuousOn ⟨lo, up⟩; exact disjoint_left.mp hd hu (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨k, he⟩⟩)
  constructor; · { by_contra! h; exact avoid (n i) hz hx (by nlinarith) (by nlinarith [(hi i).1]) }; · { by_contra! h; exact avoid (n i + 1) hx hz (by push_cast; nlinarith [(hi i).2]) (by push_cast; nlinarith) }
