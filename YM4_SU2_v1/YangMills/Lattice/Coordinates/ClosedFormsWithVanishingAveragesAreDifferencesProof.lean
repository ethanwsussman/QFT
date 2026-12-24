import YangMills.Lattice.Coordinates.AveragesAndWeightsProof
namespace YangMills.Construction.PeriodicLattice
namespace VanishingAverageGradients
noncomputable def cubeBox (a : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(a : ℤ)) a
theorem card_cubeBox (a : ℕ) : (cubeBox a).card = (2 * a + 1) ^ 4 := TorusMetric.card_symmetricIntegerBox a
end VanishingAverageGradients
end YangMills.Construction.PeriodicLattice
