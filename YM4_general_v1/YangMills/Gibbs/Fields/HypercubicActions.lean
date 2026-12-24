import YangMills.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof  import YangMills.Lattice.Coordinates.TwistedMapsAndHessiansUnderIsometriesProof
open MeasureTheory Set  open scoped ComplexConjugate  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}  open Matrix
theorem orthogonal_norm_mulVec (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (y : AmbientSpace) : TorusMetric.euclidNormVec (Q.1.mulVec y) = TorusMetric.euclidNormVec y := by have hQQ : Q.1ᵀ * Q.1 = 1 := (by simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 Q.2); have hdot : (Q.1.mulVec y) ⬝ᵥ (Q.1.mulVec y) = y ⬝ᵥ y := (by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]); simp only [TorusMetric.euclidNormVec, (show ∑ μ, (Q.1.mulVec y) μ ^ 2 = ∑ μ, y μ ^ 2 by simpa [dotProduct, sq] using hdot)]
theorem intUnit_mul_self (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
open PeriodicLattice.SignedFrame (toMatrix)
theorem signedPermMatrix_mem (w : PeriodicLattice.SignedFrame) : w.toMatrix ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by rw [Matrix.mem_orthogonalGroup_iff]; ext μ κ; rcases (open Classical in Decidable.em (μ = κ)) with rfl | h; · { simp [toMatrix, Matrix.mul_apply, intUnit_mul_self] }; · { simp [toMatrix, Matrix.mul_apply, h, (show w.1 κ ≠ w.1 μ from fun e => h (w.1.injective e).symm)] }
noncomputable def signedPermOrth (w : PeriodicLattice.SignedFrame) : Matrix.orthogonalGroup (Fin 4) ℝ := ⟨w.toMatrix, signedPermMatrix_mem w⟩
end YangMills.Construction.InfiniteLattice  namespace YangMills.Construction.InfiniteLattice  variable {a : ℝ}
noncomputable def abovePlane (s : ℝ) : Set AmbientSpace := {x | s < x timeAxis}
