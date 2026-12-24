import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

namespace YangMills.Construction

theorem abs_min_max_sub_le (a b x y : ℝ) : |min b (max a x) - min b (max a y)| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem abs_max_min_sub_le (a b x y : ℝ) : |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

theorem exists_bounded_lipschitz_extension {P ι : Type} (D : P → P → ℝ) (hD0 : ∀ p, D p p = 0)
    (hDs : ∀ p p', D p p' = D p' p) (hDt : ∀ p p' p'', D p p'' ≤ D p p' + D p' p'') (Q : Finset ι) (P' : ι → P)
    (v : ι → ℝ) {S Λ : ℝ} (hS : 0 ≤ S) (hΛ : 0 ≤ Λ) (hv : ∀ q ∈ Q, |v q| ≤ S)
    (hL : ∀ q ∈ Q, ∀ q₂ ∈ Q, v q ≤ v q₂ + Λ * D (P' q) (P' q₂)) :
    ∃ f : P → ℝ, (∀ q ∈ Q, f (P' q) = v q) ∧ (∀ p, |f p| ≤ S) ∧ ∀ p p', |f p - f p'| ≤ Λ * D p p' := by
  by_cases hQ : Q.Nonempty
  · let g (p : P) := Q.inf' hQ fun q => v q + Λ * D p (P' q)
    have bound (p : P) (q : ι) (hq : q ∈ Q) : g p ≤ v q + Λ * D p (P' q) :=
      Finset.inf'_le (fun i => v i + Λ * D p (P' i)) hq
    have step (p p' : P) : g p - Λ * D p p' ≤ g p' := by
      refine Finset.le_inf' hQ (fun i => v i + Λ * D p' (P' i)) fun q hq => ?_
      have ht := mul_le_mul_of_nonneg_left (hDt p p' (P' q)) hΛ
      rw [mul_add] at ht; linarith only [bound p q hq, ht]
    refine ⟨fun p => max (-S) (min S (g p)), @fun q hq => ?_, ?_, @fun p p' => ?_⟩
    · have he : g (P' q) = v q := le_antisymm (by simpa only [hD0, mul_zero, add_zero] using bound (P' q) q hq)
        (Finset.le_inf' hQ (fun i => v i + Λ * D (P' q) (P' i)) (hL q hq))
      obtain ⟨lo, hi⟩ := abs_le.mp (hv q hq)
      change max (-S) (min S (g (P' q))) = v q; rw [he, min_eq_right hi, max_eq_right lo]
    · exact fun p => abs_le.mpr ⟨le_max_left _ _, max_le (by linarith only [hS]) (min_le_left _ _)⟩
    · have hr := step p' p; rw [hDs p' p] at hr
      refine (abs_max_min_sub_le (-S) S _ _).trans (abs_le.mpr ?_)
      constructor <;> linarith only [step p p', hr]
  · refine ⟨fun _ => 0, fun q hq => absurd ⟨q, hq⟩ hQ, fun _ => by simpa using hS, fun p p' => ?_⟩
    suffices h0 : 0 ≤ D p p' by simpa using mul_nonneg hΛ h0
    have h1 := hDt p p' p; rw [hD0, hDs p' p] at h1; linarith only [h1]

end YangMills.Construction
