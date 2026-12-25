import Mathlib.Algebra.QuadraticDiscriminant  import Solution.Minimizers.Chains.BoundedDifferences  import Solution.Minimizers.Chains.MeansOfAPotential  import Solution.Polymers.Frames.CalculusOfLocalTerms  set_option autoImplicit false
namespace YangMills.Construction.Cumulants  open MeasureTheory Finset
variable {ι : Type} [Fintype ι] {M : ℕ} in
theorem bondDoubleSum_le_of_gap (κ ell W uf ug : ℝ) (hκ : 0 < κ) (huf : 0 ≤ uf) (hug : 0 ≤ ug) (hW : 0 ≤ W) (d : ι → ι → ℝ) (dz : Fin M → ι → ℝ) (U V : Finset (Fin M)) (Nf Ng : ι → ℝ) (hNf0 : ∀ b, 0 ≤ Nf b) (hNg0 : ∀ b, 0 ≤ Ng b) (hNf : ∀ b, Nf b ≤ uf * ∑ i ∈ U, Real.exp (-(2 * κ * dz i b))) (hNg : ∀ b, Ng b ≤ ug * ∑ j ∈ V, Real.exp (-(2 * κ * dz j b))) (hgap : ∀ i ∈ U, ∀ j ∈ V, ∀ b b', ell ≤ dz i b + d b b' + dz j b') (hsum : ∀ i, ∑ b, Real.exp (-(κ * dz i b)) ≤ W) : ∑ b, ∑ b', Nf b * Real.exp (-(κ * d b b')) * Ng b' ≤ uf * ug * ((U.card : ℝ) * W) * ((V.card : ℝ) * W) * Real.exp (-(κ * ell)) := by
  set c := Real.exp (-(κ * ell)) with hc; have hc0 : 0 ≤ c := (Real.exp_pos _).le; let A (S : Finset (Fin M)) (b : ι) := ∑ i ∈ S, Real.exp (-(κ * dz i b)); have mass (S : Finset (Fin M)) : ∑ b, A S b ≤ (S.card : ℝ) * W := (by unfold A; rw [sum_comm]; simpa [nsmul_eq_mul] using sum_le_card_nsmul S (fun i => ∑ b, Real.exp (-(κ * dz i b))) W (fun i _ => hsum i)); have hterm (b b') : Nf b * Real.exp (-(κ * d b b')) * Ng b' ≤ uf * ug * c * (A U b * A V b') := by
    have he := (Real.exp_pos (-(κ * d b b'))).le; refine (mul_le_mul (mul_le_mul_of_nonneg_right (hNf b) he) (hNg b') (hNg0 b') (mul_nonneg ((hNf0 b).trans (hNf b)) he)).trans ?_
    calc
      _ = uf * ug * ((∑ i ∈ U, Real.exp (-(2 * κ * dz i b))) * Real.exp (-(κ * d b b')) * (∑ j ∈ V, Real.exp (-(2 * κ * dz j b')))) := by ring
      _ ≤ _ := by rw [mul_assoc (uf * ug) c]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg huf hug); unfold A; rw [sum_mul, sum_mul_sum, sum_mul_sum, mul_sum]; refine sum_le_sum fun i hi => ?_; rw [mul_sum]; refine sum_le_sum fun j hj => ?_; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hc, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hgap i hi j hj b b') hκ.le])
  have hV : 0 ≤ ∑ b, A V b := sum_nonneg fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine (sum_le_sum fun b _ => sum_le_sum fun b' _ => hterm b b').trans ?_
  simp only [← mul_sum]; rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mass U) (mass V) hV (mul_nonneg (Nat.cast_nonneg _) hW)) (mul_nonneg (mul_nonneg huf hug) hc0)).trans_eq (by ring)
-- Bound
end YangMills.Construction.Cumulants  set_option linter.unusedSectionVars false  open MeasureTheory YangMills.Construction.Cumulants
