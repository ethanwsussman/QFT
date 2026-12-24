import YangMills.Lattice.Coordinates.AxialGauges
open Matrix
namespace YangMills.Construction.PeriodicLattice
noncomputable def SignedFrame.toMatrix (r : SignedFrame) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => if ν = r.1 μ then ((r.2 μ : ℤ) : ℝ) else 0
theorem SignedFrame.toMatrix_mulVec (r : SignedFrame) (x : Fin 4 → ℝ) :
    r.toMatrix *ᵥ x = r.actOnVector x := funext fun μ => by
  simp [SignedFrame.toMatrix, SignedFrame.actOnVector, Matrix.mulVec, dotProduct]
end YangMills.Construction.PeriodicLattice
