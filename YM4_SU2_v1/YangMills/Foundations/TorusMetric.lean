import Mathlib
open Set MeasureTheory
noncomputable section
namespace YangMills.Construction.TorusMetric
theorem card_symmetricIntegerBox {n : ℕ} (r : ℕ) :
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(r : ℤ)) (r : ℤ)).card = (2 * r + 1) ^ n := by
  have h : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  simp only [Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

abbrev Torus4 (S : ℝ) : Type := Fin 4 → AddCircle S
def torusProj (S : ℝ) (v : Fin 4 → ℝ) : Torus4 S := fun μ => (v μ : AddCircle S)
theorem coe_eq_iff_period {S x y : ℝ} : (x : AddCircle S) = (y : AddCircle S) ↔ ∃ m : ℤ, x - y = m * S := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact exists_congr fun m => by rw [zsmul_eq_mul, eq_comm]
theorem torusProj_eq_iff_periods (S : ℝ) (x y : Fin 4 → ℝ) :
    torusProj S x = torusProj S y ↔ ∃ n : Fin 4 → ℤ, ∀ μ, x μ - y μ = (n μ : ℝ) * S := by
  rw [funext_iff, ← Classical.skolem (p := fun μ (m : ℤ) => x μ - y μ = (m : ℝ) * S)]
  exact forall_congr' fun _ => coe_eq_iff_period
theorem gridCast_eq_iff_modEq {S a : ℝ} {N : ℤ} (ha : a ≠ 0) (hS : S = (N : ℝ) * a) (p q : ℤ) :
    (((p : ℝ) * a : ℝ) : AddCircle S) = (((q : ℝ) * a : ℝ) : AddCircle S) ↔ p ≡ q [ZMOD N] := by
  rw [eq_comm, coe_eq_iff_period, Int.modEq_iff_dvd, hS]; refine exists_congr fun m => ?_
  rw [← sub_mul, ← mul_assoc, mul_left_inj' ha, mul_comm (m : ℝ)]; norm_cast
theorem gridCast_eq_zero_iff {S a : ℝ} {N : ℤ} (ha : a ≠ 0) (hS : S = (N : ℝ) * a) (p : ℤ) :
    (((p : ℝ) * a : ℝ) : AddCircle S) = 0 ↔ N ∣ p := by
  simpa using (gridCast_eq_iff_modEq ha hS p 0).trans Int.modEq_zero_iff_dvd
theorem gridCast_eq_iff_zmod {S a : ℝ} {N : ℕ} (ha : a ≠ 0) (hS : S = (N : ℝ) * a) (p q : ℤ) :
    (((p : ℝ) * a : ℝ) : AddCircle S) = (((q : ℝ) * a : ℝ) : AddCircle S) ↔ (p : ZMod N) = (q : ZMod N) :=
  (gridCast_eq_iff_modEq (N := (N : ℤ)) ha (by simpa using hS) p q).trans
    (Int.modEq_iff_dvd.trans (ZMod.intCast_eq_intCast_iff_dvd_sub p q N).symm)
def euclidNormVec (v : Fin 4 → ℝ) : ℝ := Real.sqrt (∑ μ, v μ ^ 2)

theorem le_abs_intCast_mul_of_ne_zero (c : ℝ) {k : ℤ} (hk : k ≠ 0) : c ≤ |(k : ℝ) * c| := by
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  rw [abs_mul]; exact (le_abs_self c).trans (le_mul_of_one_le_left (abs_nonneg c) hk')

theorem periodCoefficients_ne_zero {ι : Type*} {c : ℝ} {v : ι → ℝ} {k : ι → ℤ}
    (h : ∀ i, v i = (k i : ℝ) * c) (hv : v ≠ 0) : k ≠ 0 := fun hk =>
  hv (funext fun i => by simp [h i, congrFun hk i])

theorem le_norm_of_intPeriod {ι : Type*} [Fintype ι] {c : ℝ} {v : ι → ℝ} {k : ι → ℤ}
    (h : ∀ i, v i = (k i : ℝ) * c) (hk : k ≠ 0) : c ≤ ‖v‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hcoord : c ≤ |v i| := (h i).symm ▸ le_abs_intCast_mul_of_ne_zero c (by simpa using hi)
  exact hcoord.trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i)

variable {S : ℝ}
def torusEuclidNorm (x : Torus4 S) : ℝ := sInf (euclidNormVec '' (torusProj S ⁻¹' {x}))
theorem addCircle_norm_coe_le_abs (v : ℝ) : ‖(v : AddCircle S)‖ ≤ |v| := by
  simpa using QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples S) (m := v)
end YangMills.Construction.TorusMetric
