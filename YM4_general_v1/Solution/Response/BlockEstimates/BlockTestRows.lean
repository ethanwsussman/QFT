import Solution.Response.BlockEstimates.BlockTestTransfer  import Mathlib.Analysis.Normed.Group.Basic
/-! Position each direction at its own site. Several top coordinates may describe the same bond, and the list can be empty. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.ResponseStage  variable {Z I E : Type} [DecidableEq I] [NormedAddCommGroup E] {k j : ℕ}
theorem test_rows (D : Z → Z → ℕ) (h₀ : ∀ z, D z z = 0) (hc : ∀ y z, D y z = D z y) (ht : ∀ y z x, D y x ≤ D y z + D z x) {r : ℝ} (hr : 0 < r) (Y : Z) (c : Fin k → Z) (site : I → Z) (i : I) (u : E) (hu : ‖u‖ = 1) (l : Fin j → Fin k) (s : ℝ) (hs : s ≤ 2 * ∑ a, (D Y (c (l a)):ℝ)) : let p : Fin (j+1) → Z := Fin.cons (site i) (fun a => c (l a)); let v : Fin (j+1) → (Fin k → ℝ) × (I → E) := Fin.cons (0,Pi.single i u) (fun a => (Pi.single (l a) 1,0)); let w := fun z a => Real.exp (-(16*r*D z (p a)))
    (∀ z a, 0 ≤ w z a) ∧ (∀ z z' a, w z' a ≤ Real.exp (16*r*D z z') * w z a) ∧ (∀ a b, |(v a).1 b| ≤ w (c b) a) ∧ (∀ a b, ‖(v a).2 b‖ ≤ w (site b) a) ∧ (∏ a, w Y a) ≤ Real.exp (-(r / 8 * s)) * Real.exp (-(2 * r * D (site i) Y)) := by
  intro p v w; have hw (z a) : 0 ≤ w z a := (Real.exp_pos _).le; refine ⟨hw,(by intro z z' a; unfold w; rw [← Real.exp_add,Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left (show (D z (p a):ℝ) ≤ (D z z':ℝ) + (D z' (p a):ℝ) by exact_mod_cast ht z z' (p a)) hr.le]),?_,?_,?_⟩
  · simp only [Fin.forall_fin_succ, v, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, abs_zero]
    exact ⟨fun b => hw (c b) 0, fun a b => (by by_cases hba : b = l a <;> simp [w,p,h₀,hba] <;> positivity)⟩
  · simp only [Fin.forall_fin_succ, v, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, norm_zero]
    exact ⟨fun b => (by by_cases hbi : b = i <;> simp [w,p,h₀,hu,hbi] <;> positivity), fun a b => hw (site b) a.succ⟩
  rw [Fin.prod_univ_succ]; simp only [w,p,Fin.cons_zero,Fin.cons_succ,hc Y (site i)]; exact test_row_bound hr (Nat.cast_nonneg _) (fun a => (D Y (c (l a)):ℝ)) (fun _ => Nat.cast_nonneg _) hs
