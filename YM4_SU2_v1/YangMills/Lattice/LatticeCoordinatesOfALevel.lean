import YangMills.Foundations.TorusMetric

open Set
noncomputable section
namespace YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint
abbrev IntegerTorus (n : ℕ) : Type := Fin 4 → ZMod n
section Differences
variable {A R : Type*} [Ring A] [AddCommGroup R]
def unitVector (μ : Fin 4) : Fin 4 → A := Pi.single μ 1
def forwardDiff (μ : Fin 4) (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := fun z => f (z + unitVector μ) - f z
def backwardDiff (μ : Fin 4) (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := fun z => f z - f (z - unitVector μ)
def discreteLaplacian (f : (Fin 4 → A) → R) : (Fin 4 → A) → R := -∑ μ, backwardDiff μ (forwardDiff μ f)
def discreteLaplacianLinear (K : Type*) [Semiring K] [Module K R] :
    ((Fin 4 → A) → R) →ₗ[K] (Fin 4 → A) → R where
  toFun := discreteLaplacian
  map_add' f g := by
    funext z
    simp only [discreteLaplacian, backwardDiff, forwardDiff, Pi.neg_apply,
      Finset.sum_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← neg_add]
    congr 1; exact Finset.sum_congr rfl fun μ _ => by abel
  map_smul' c f := by
    funext z
    simp only [discreteLaplacian, backwardDiff, forwardDiff, Pi.neg_apply,
      Finset.sum_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_neg, smul_sub]
end Differences
def laplacianSymbol (k : Fin 4 → ℝ) : ℝ := ∑ μ, 4 * Real.sin (k μ / 2) ^ 2
def wavePairing (k : Fin 4 → ℝ) (z : Fin 4 → ℤ) : ℝ := ∑ μ, k μ * (z μ : ℝ)
def expWave (k : Fin 4 → ℝ) (z : Fin 4 → ℤ) : ℂ := Complex.exp (Complex.I * (wavePairing k z : ℝ))
def momentumSet (n : ℕ) : Set (Fin 4 → ℝ) :=
  {k | (∃ N : Fin 4 → ℤ, ∀ μ, k μ = 2 * Real.pi / n * (N μ : ℝ)) ∧ ∀ μ, k μ ∈ Ioc (-Real.pi) Real.pi}
def residueLift {n : ℕ} (z : IntegerTorus n) : Fin 4 → ℤ := fun μ => ((z μ).val : ℤ)
def zmodClass (n : ℕ) (N : Fin 4 → ℤ) : IntegerTorus n := fun μ => (N μ : ZMod n)
theorem zmodClass_residueLift {n : ℕ} [NeZero n] (z : IntegerTorus n) : zmodClass n (residueLift z) = z :=
  funext fun μ => by simp [zmodClass, residueLift]
def expWaveOnTorus {n : ℕ} (k : Fin 4 → ℝ) (z : IntegerTorus n) : ℂ := expWave k (residueLift z)
def latticeGreenFunction (n : ℕ) (z : IntegerTorus n) : ℂ :=
  (1 / (n : ℂ) ^ 4) * ∑ᶠ k ∈ momentumSet n \ {0}, expWaveOnTorus k z / (laplacianSymbol k : ℂ)
section Facts
def momentumRange (n : ℕ) : Finset ℤ := Finset.Ioc ((n : ℤ) / 2 - n) ((n : ℤ) / 2)
theorem mem_momentumRange {n : ℕ} {N : ℤ} : N ∈ momentumRange n ↔ -(n : ℤ) < 2 * N ∧ 2 * N ≤ n := by
  simp only [momentumRange, Finset.mem_Ioc]; omega
def momentumVec (n : ℕ) (N : Fin 4 → ℤ) : Fin 4 → ℝ := fun μ => 2 * Real.pi / n * (N μ : ℝ)
theorem momentumSet_eq_image {n : ℕ} (hn : n ≠ 0) : momentumSet n = momentumVec n ''
      (Fintype.piFinset fun _ : Fin 4 => momentumRange n : Finset (Fin 4 → ℤ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have key (N : ℤ) : 2 * Real.pi / n * (N : ℝ) ∈ Ioc (-Real.pi) Real.pi ↔ N ∈ momentumRange n := by
    rw [mem_momentumRange, mem_Ioc, show 2 * Real.pi / n * (N : ℝ) = Real.pi * (2 * N / n) by field_simp]
    have h1 : -Real.pi < Real.pi * (2 * N / n) ↔ -1 < (2 : ℝ) * N / n := by
      simpa only [mul_neg_one] using (mul_lt_mul_iff_right₀ Real.pi_pos : Real.pi * (-1) < Real.pi * (2 * N / n) ↔ _)
    have h2 : Real.pi * (2 * N / n) ≤ Real.pi ↔ (2 : ℝ) * N / n ≤ 1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ Real.pi_pos : Real.pi * (2 * N / n) ≤ Real.pi * 1 ↔ _)
    rw [h1,h2,lt_div_iff₀ hn',div_le_iff₀ hn',neg_one_mul,one_mul]; norm_cast
  ext k; simp only [momentumSet, Set.mem_ofPred_eq, mem_image, Finset.mem_coe, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨N, hN⟩, hk⟩; refine ⟨N, fun μ => ?_, funext fun μ => (hN μ).symm⟩
    rw [← key, ← hN μ]; exact hk μ
  · rintro ⟨N, hN, rfl⟩; exact ⟨⟨N, fun μ => rfl⟩, fun μ => (key (N μ)).2 (hN μ)⟩
theorem momentumVec_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (momentumVec n) := fun ⦃N⦄ ⦃N'⦄ h => by
  funext μ; have h' := congrFun h μ
  simpa [momentumVec, (show 2 * Real.pi / n ≠ 0 by positivity)] using h'
theorem momentumSet_finite {n : ℕ} (hn : n ≠ 0) : (momentumSet n).Finite :=
  (momentumSet_eq_image hn).symm ▸ (Finset.finite_toSet _).image _
theorem expWaveOnTorus_zmodClass {n : ℕ} [NeZero n] {k : Fin 4 → ℝ} (hk : k ∈ momentumSet n)
    (N : Fin 4 → ℤ) : expWaveOnTorus k (zmodClass n N) = expWave k N := by
  obtain ⟨⟨M, hM⟩, -⟩ := hk
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hres (μ) : residueLift (zmodClass n N) μ = N μ - n * (N μ / n) := by
    simp only [residueLift, zmodClass, ZMod.val_intCast]; exact Int.emod_def _ _
  have hpair : wavePairing k (residueLift (zmodClass n N)) =
      wavePairing k N - 2 * Real.pi * ((∑ μ, M μ * (N μ / n) : ℤ) : ℝ) := by
    simp only [wavePairing, hres, hM]; push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun μ _ => by field_simp
  simp only [expWaveOnTorus, expWave, hpair]; push_cast; rw [mul_sub, Complex.exp_sub]
  have hone : Complex.exp (Complex.I * (2 * Real.pi * ∑ μ, (M μ : ℂ) * ((N μ / n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]; refine ⟨∑ μ, M μ * (N μ / n), ?_⟩
    push_cast; ring
  rw [hone, div_one]
theorem laplacianSymbol_pos {n : ℕ} {k : Fin 4 → ℝ} (hk : k ∈ momentumSet n \ {0}) : 0 < laplacianSymbol k := by
  obtain ⟨⟨-, hI⟩, h0⟩ := hk
  obtain ⟨μ, hμ⟩ : ∃ μ, k μ ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  refine Finset.sum_pos' (fun ν _ => by positivity) ⟨μ, Finset.mem_univ _, ?_⟩
  have hpi := Real.pi_pos
  suffices hs : Real.sin (k μ / 2) ≠ 0 by positivity
  · intro h; have h1 := (hI μ).1; have h2 := (hI μ).2
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    exact hμ (by linarith)
end Facts
end YangMills.Construction.PeriodicLattice.ShortDistanceTwoPoint
end
