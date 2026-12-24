import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
open Matrix
namespace YangMills.Construction.EuclideanAnalysis.GivensGeneration
variable {n : ℕ}
noncomputable def givensMatrix (i k : Fin n) (a b : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (a - 1) • (single i i (1 : ℝ) + single k k 1) + b • (single i k (1 : ℝ) - single k i 1)
theorem single_one_mul_apply (i j p q : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    (single i j (1 : ℝ) * M) p q = if p = i then M j q else 0 := by
  rcases (open Classical in Decidable.em (p = i)) with rfl | h
  · simp [Matrix.single_mul_apply_same]
  · simp [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, h]
theorem givensMatrix_mul_apply (i k : Fin n) (a b : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    (givensMatrix i k a b * M) p q =
      M p q + (a - 1) * ((if p = i then M i q else 0) + (if p = k then M k q else 0)) +
        b * ((if p = i then M k q else 0) - (if p = k then M i q else 0)) := by
  simp only [givensMatrix, add_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, single_one_mul_apply, smul_eq_mul]

/-- Once a column is supported on the diagonal, so is its row. -/
private theorem diagonal_column (M : orthogonalGroup (Fin n) ℝ) (j : Fin n) (h : ∀ i, i ≠ j → M.1 i j = 0) :
    M.1 j j ^ 2 = 1 ∧ ∀ k, j ≠ k → M.1 j k = 0 := by
  have he (k) : M.1 j j * M.1 j k = (1 : Matrix (Fin n) (Fin n) ℝ) j k := by
    have he := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin n) ℝ).1 M.2) j) k
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at he
    · exact he
    · intro i _ hi; rw [Matrix.transpose_apply, h i hi, zero_mul]
    · simp
  have hsq : M.1 j j ^ 2 = 1 := by rw [sq, he, Matrix.one_apply_eq]
  refine ⟨hsq, fun k hk => ?_⟩
  exact (mul_eq_zero.mp ((he k).trans (Matrix.one_apply_ne hk))).resolve_left
    (fun hz => by simp [hz] at hsq)

/-- Clear each column by plane rotations. A diagonal orthogonal matrix has
only signs on its diagonal, so the same induction covers both orientations. -/
theorem orthogonal_induction (P : orthogonalGroup (Fin n) ℝ → Prop)
    (diag : ∀ M : orthogonalGroup (Fin n) ℝ, (∀ j : Fin n, ∀ i, i ≠ j → M.1 i j = 0) → (∀ j, M.1 j j ^ 2 = 1) → P M)
    (turn : ∀ i j : Fin n, i ≠ j → ∀ t : ℝ, ∃ G : orthogonalGroup (Fin n) ℝ, G.1 =
    givensMatrix i j (Real.cos t) (Real.sin t) ∧ ∀ M, P (G * M) → P M) (Q : orthogonalGroup (Fin n) ℝ) : P Q := by
  let D (k : ℕ) (M : orthogonalGroup (Fin n) ℝ) := ∀ j : Fin n, k ≤ j.val → ∀ i, i ≠ j → M.1 i j = 0
  suffices ∀ k ≤ n, ∀ M, D k M → P M from this n le_rfl Q (fun j hj => absurd j.isLt (by omega))
  intro k
  induction k with
  | zero =>
    intro _ M hM
    exact diag M (fun j => hM j (Nat.zero_le _)) (fun j => (diagonal_column M j (hM j (Nat.zero_le _))).1)
  | succ k ih =>
    intro hk; let K : Fin n := ⟨k,hk⟩; have hKval : K.val = k := rfl
    have clearRows (r : ℕ) (hr : r ≤ k) : ∀ M, D (k+1) M →
        (∀ p : Fin n, r ≤ p.val → p.val < k → M.1 p K = 0) → P M := by
      induction r with
      | zero =>
        refine @fun M hM hz => ih (by omega) M (fun j hj i hi => ?_)
        by_cases h : j = K
        · subst j; rcases lt_or_gt_of_ne (show i.val ≠ k from fun he => hi (Fin.ext he)) with h | h
          · exact hz i (Nat.zero_le _) h
          · exact (diagonal_column M i (hM i h)).2 K hi
        · exact hM j (by have : j.val ≠ k := fun he => h (Fin.ext he); omega) i hi
      | succ r prev =>
        intro M hM hz; let i : Fin n := ⟨r,by omega⟩
        have hival : i.val = r := rfl; have hi : i ≠ K := by omega
        let z : ℂ := ⟨M.1 K K, M.1 i K⟩; obtain ⟨G,hG,back⟩ := turn i K hi (-z.arg)
        have he : (G * M).1 = givensMatrix i K (Real.cos (-z.arg)) (Real.sin (-z.arg)) * M.1 := congrArg (· * M.1) hG
        refine back M (prev (by omega) (G*M) ?_ ?_)
        · intro j hj p hp
          rw [he, givensMatrix_mul_apply, hM j hj p hp, hM j hj i (by omega), hM j hj K (by omega)]; simp
        · intro p hp hp'; rw [he, givensMatrix_mul_apply]
          by_cases h : p = i
          · subst p; have hc : M.1 K K = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
            have hs : M.1 i K = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
            simp only [if_true, if_neg hi, Real.cos_neg, Real.sin_neg, hc, hs]; ring
          · have hK : p ≠ K := by omega
            simp [h, hK, hz p (by omega) hp']
    exact fun M hM => clearRows k le_rfl M hM (fun _ h h' => absurd h' (not_lt.mpr h))
end YangMills.Construction.EuclideanAnalysis.GivensGeneration
