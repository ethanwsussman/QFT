import Solution.Lattice.Coordinates.SchemesOfTheOneStepToolbox  import Solution.Lattice.Coordinates.WilsonGibbsMeasure  set_option autoImplicit false
namespace YangMills.Construction.SeparatedSequences.BaseParameters  open Set PeriodicLattice
theorem site_finite {L : ℕ} (hL : 0 < L) (m : ℕ) (j : ℤ) : Finite (Site L m j) := by
  -- Enlarge to a nonnegative level, where every coordinate is torsion of bounded order.
  let k := j.natAbs; let N := 2 * L ^ (m + k); have hN : 0 < N := (by unfold N; positivity); have hper : torusSide L m = (N : ℝ) * meshSize L k := by rw [AxialReversal.torusSide_eq_mul_meshSize hL (k : ℤ), ← Nat.cast_add, zpow_natCast]; simp only [N, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  have hfinite := Set.Finite.pi' (κ := fun _ : Fin 4 => AddCircle (torusSide L m))
    fun _ => AddCircle.finite_torsion (torusSide L m) hN
  refine Set.Finite.to_subtype (hfinite.subset (t := (sublattice L m j : Set (FourTorus L m))) ?_); intro x hx μ; obtain ⟨n, hn⟩ := sublattice_mono hL m (show j ≤ (k : ℤ) by unfold k; omega) hx; change N • x μ = 0; rw [hn μ, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]; exact ⟨n μ, by rw [zsmul_eq_mul, hper, mul_left_comm]⟩
end YangMills.Construction.SeparatedSequences.BaseParameters  section  open MeasureTheory Set  namespace YangMills.Construction.PeriodicLattice
abbrev SignedFrame : Type := Equiv.Perm (Fin 4) × (Fin 4 → ℤˣ)
namespace SignedFrame
noncomputable def actOnVector (r : SignedFrame) (v : Fin 4 → ℝ) : Fin 4 → ℝ := fun μ => ((r.2 μ : ℤ) : ℝ) * v (r.1 μ)
end SignedFrame  end YangMills.Construction.PeriodicLattice  end  namespace YangMills.Construction.PeriodicLattice.ElementaryStepFacts
theorem sinc_mul_self_eq_sin (r : ℝ) : Real.sinc r * r = Real.sin r := by rw [mul_comm, Real.sinc_eq_dslope]; simpa only [Real.sin_zero, sub_zero, smul_eq_mul] using sub_smul_dslope Real.sin 0 r
end YangMills.Construction.PeriodicLattice.ElementaryStepFacts  namespace YangMills.Construction.Matrices.ComplexMatrix2
theorem sinc_pos_of_lt_pi {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < Real.pi) : 0 < Real.sinc θ := Real.sinc_pos (by rwa [abs_of_nonneg h₀])
