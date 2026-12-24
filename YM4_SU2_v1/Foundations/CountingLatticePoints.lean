import Mathlib

namespace YangMills.Construction

/-- Count objects labelled injectively by lattice sites in a translated box. -/
theorem finite_ncard_le_of_lattice_box {ι : Type*} {A : Set ι} (e : ι → Fin 4 → ℤ)
    (hinj : Set.InjOn e A) {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) (c : Fin 4 → ℝ)
    (hbox : ∀ p ∈ A, ∀ μ, |a * (e p μ : ℝ) - c μ| ≤ R) : A.Finite ∧ (A.ncard : ℝ) ≤ (2 * R / a + 1) ^ 4 := by
  let I := fun μ => Finset.Icc ⌈(c μ - R) / a⌉ ⌊(c μ + R) / a⌋
  let Y := Fintype.piFinset I
  have hmap : Set.MapsTo e A (Y : Set (Fin 4 → ℤ)) := @fun p hp => Fintype.mem_piFinset.mpr fun μ => by
    obtain ⟨hl, hu⟩ := abs_le.mp (hbox p hp μ)
    unfold I; rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ ha, le_div_iff₀ ha]
    constructor <;> linarith
  refine ⟨Set.Finite.of_injOn hmap hinj Y.finite_toSet, ?_⟩
  have hn := Set.ncard_le_ncard_of_injOn e (fun _ h => hmap h) hinj Y.finite_toSet
  rw [Set.ncard_coe_finset] at hn
  have hI (μ) : ((I μ).card : ℝ) ≤ 2 * R / a + 1 := by
    unfold I; rw [Int.card_Icc]
    have hnat (z : ℤ) : (z.toNat : ℝ) = max (z : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max z
    rw [hnat, max_le_iff]; push_cast
    have hwidth : (c μ + R) / a - (c μ - R) / a = 2 * R / a := by ring
    exact ⟨by linarith [Int.le_ceil ((c μ - R) / a), Int.floor_le ((c μ + R) / a)], by positivity⟩
  refine (Nat.cast_le.mpr hn : (A.ncard : ℝ) ≤ Y.card).trans ?_
  unfold Y; rw [Fintype.card_piFinset, Nat.cast_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun μ => ((I μ).card : ℝ))
    (g := fun _ => 2 * R / a + 1) (fun _ _ => Nat.cast_nonneg _) (fun μ _ => hI μ)

end YangMills.Construction
