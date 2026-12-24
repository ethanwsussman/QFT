import Mathlib
namespace YangMills.Construction.MatrixCycleExpansion
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
private noncomputable def pathThrough {k : ℕ} (a : ι) (P : Fin k → ι) (b : ι) : Fin (k + 2) → ι :=
  Fin.snoc (α := fun _ => ι) (Fin.cons (α := fun _ => ι) a P) b
private lemma pathThrough_zero {k : ℕ} (a : ι) (P : Fin k → ι) (b : ι) : pathThrough a P b 0 = a := by
  change pathThrough a P b (Fin.castSucc (0 : Fin (k + 1))) = a
  rw [pathThrough, Fin.snoc_castSucc, Fin.cons_zero]
private lemma pathThrough_cons {k : ℕ} (a d : ι) (P : Fin k → ι) (b : ι) :
    pathThrough a (Fin.cons (α := fun _ => ι) d P) b = Fin.cons (α := fun _ => ι) a (pathThrough d P b) := by
  unfold pathThrough; rw [Fin.cons_snoc_eq_snoc_cons]
private lemma list_prod_entry : ∀ (k : ℕ) (M : Fin (k + 1) → Matrix ι ι R) (a b : ι),
    (List.ofFn M).prod a b =
      ∑ P : Fin k → ι, ∏ i : Fin (k + 1), M i (pathThrough a P b i.castSucc) (pathThrough a P b i.succ) := fun k => by
  induction k with
  | zero =>
    intro M a b
    have h : pathThrough a (Fin.elim0 : Fin 0 → ι) b 1 = b := by
      change pathThrough a Fin.elim0 b (Fin.last 1) = b; rw [pathThrough, Fin.snoc_last]
    simp [List.ofFn_succ, Fintype.sum_unique]
    rw [(show ∀ P : Fin 0 → ι, P = Fin.elim0 from fun P => Subsingleton.elim _ _) default, pathThrough_zero, h]
  | succ k ih =>
    intro M a b; rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ih, Finset.mul_sum]; refine Finset.sum_congr rfl fun P _ => ?_
    change _ = ∏ i : Fin (k + 2), M i (pathThrough a (Fin.cons (α := fun _ => ι) d P) b i.castSucc)
      (pathThrough a (Fin.cons (α := fun _ => ι) d P) b i.succ)
    rw [pathThrough_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, pathThrough_zero]; congr 1
theorem trace_list_prod_eq (k : ℕ) (M : Fin (k + 1) → Matrix ι ι R) :
    Matrix.trace (List.ofFn M).prod = ∑ Q : Fin (k + 1) → ι, ∏ j, M j (Q j) (Q (finRotate (k + 1) j)) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [list_prod_entry]; refine Finset.sum_congr rfl fun P _ => ?_
  change _ = ∏ j, M j (Fin.cons (α := fun _ => ι) a P j) (Fin.cons (α := fun _ => ι) a P (finRotate (k + 1) j))
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : pathThrough a P a j.castSucc = Fin.cons (α := fun _ => ι) a P j := by
    rw [pathThrough, Fin.snoc_castSucc]
  have h2 : pathThrough a P a j.succ = Fin.cons (α := fun _ => ι) a P (finRotate (k + 1) j) := by
    induction j using Fin.lastCases with
    | last => rw [finRotate_last, Fin.succ_last, pathThrough, Fin.snoc_last, Fin.cons_zero]
    | cast i =>
      suffices e : finRotate (k + 1) i.castSucc = i.succ by rw [e, Fin.succ_castSucc, pathThrough, Fin.snoc_castSucc]
      · rw [finRotate_apply]; exact Fin.coeSucc_eq_succ
  rw [h1, h2]
end YangMills.Construction.MatrixCycleExpansion
