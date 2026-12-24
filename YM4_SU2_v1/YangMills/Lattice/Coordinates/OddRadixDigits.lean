import Mathlib

namespace YangMills.Construction.OddRadixDigits

theorem quotient_residual_bound {M : ℕ} (hM : Odd M) (a : ℤ) :
    |a - (M : ℤ) * ((a + ((M : ℤ) - 1) / 2) / M)| ≤ ((M : ℤ) - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hM
  have hm : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = m := by push_cast; omega
  rw [hm]; have hp : (0 : ℤ) < ((2 * m + 1 : ℕ) : ℤ) := by positivity
  have h₀ := Int.emod_nonneg (a + m) hp.ne'; have h₁ := Int.emod_lt_of_pos (a + m) hp
  have he := Int.emod_add_mul_ediv (a + m) ((2 * m + 1 : ℕ) : ℤ)
  rw [abs_le]; push_cast at h₀ h₁ he ⊢
  constructor <;> omega

theorem divide {D : ℕ} (hD : Odd D) (a : ℤ) : ∃ q r : ℤ, a = (D : ℤ) * q + r ∧ 2 * |r| ≤ (D : ℤ) - 1 := by
  let q := (a + ((D : ℤ) - 1) / 2) / D
  have h : |a - (D : ℤ) * q| ≤ ((D : ℤ) - 1) / 2 := quotient_residual_bound hD a
  exact ⟨q, a - (D : ℤ) * q, by abel, by omega⟩
theorem split {A B p : ℤ} (hA : Odd A) (hB : Odd B) (hB0 : 0 < B) (hp : 2 * |p| ≤ A * B - 1) :
    ∃ q r : ℤ, p = B * q + r ∧ 2 * |q| ≤ A - 1 ∧ 2 * |r| ≤ B - 1 := by
  have hB' : Odd B.toNat := (Int.odd_natCast _).mp (by rwa [Int.toNat_of_nonneg hB0.le])
  obtain ⟨q, r, he, hr⟩ := divide hB' p; rw [Int.toNat_of_nonneg hB0.le] at he hr
  refine ⟨q, r, he, ?_, hr⟩; obtain ⟨g, rfl⟩ := hA
  by_contra hq; have hq' : g + 1 ≤ |q| := by omega
  have h := abs_sub p r; rw [show p - r = B * q by rw [he, add_sub_cancel_right], abs_mul, abs_of_pos hB0] at h
  nlinarith [mul_le_mul_of_nonneg_left hq' hB0.le]
theorem combine {A B q r : ℤ} (hB0 : 0 < B) (hq : 2 * |q| ≤ A - 1)
    (hr : 2 * |r| ≤ B - 1) : 2 * |B * q + r| ≤ A * B - 1 := by
  have e1 := abs_add_le (B * q) r; rw [abs_mul, abs_of_pos hB0] at e1
  have e2 : B * (2 * |q|) ≤ B * (A - 1) := mul_le_mul_of_nonneg_left hq hB0.le; nlinarith
theorem uniqueQuotient {B q q' r r' : ℤ} (hB0 : 0 < B) (hr : 2 * |r| ≤ B - 1)
    (hr' : 2 * |r'| ≤ B - 1) (h : B * q + r = B * q' + r') : q = q' := by
  have hd : B ∣ r' - r := ⟨q - q', by linear_combination -h⟩
  have hb : |r' - r| < B := by linarith [abs_sub r' r]
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hb
  have h1 : B * (q - q') = 0 := by linear_combination h + h0
  have h2 := (mul_eq_zero.1 h1).resolve_left hB0.ne'; omega

theorem split_abs {A B : ℕ} (hA : Odd A) (hB : Odd B) {x : ℤ} (hx : |x| ≤ (((A * B : ℕ) : ℤ) - 1) / 2) :
    ∃ q r : ℤ, x = (A : ℤ) * q + r ∧ |q| ≤ ((B : ℤ) - 1) / 2 ∧ |r| ≤ ((A : ℤ) - 1) / 2 := by
  have h : 2 * |x| ≤ (B : ℤ) * (A : ℤ) - 1 := by
    rw [mul_comm (B : ℤ) (A : ℤ)]; push_cast at hx; omega
  obtain ⟨q, r, he, hq, hr⟩ := split (by exact_mod_cast hB : Odd (B : ℤ))
    (by exact_mod_cast hA : Odd (A : ℤ)) (by exact_mod_cast hA.pos) h
  exact ⟨q, r, he, by omega, by omega⟩

end YangMills.Construction.OddRadixDigits
