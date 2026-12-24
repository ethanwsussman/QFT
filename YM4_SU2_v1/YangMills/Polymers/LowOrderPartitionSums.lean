import YangMills.Polymers.RemovingAFinitePartitionBlock

noncomputable section
open Finset
namespace YangMills.Construction.Cumulants
section
variable {α M : Type*} [DecidableEq α] [AddCommMonoid M]
private def partSum (s : Finset α) (F : Finset (Finset α) → M) : M := ∑ π : Finpartition s, F π.parts

/-- Split off the block containing the distinguished element. -/
private theorem partSum_insert {i : α} {s : Finset α} (hi : i ∉ s) (F : Finset (Finset α) → M) :
    partSum (insert i s) F = ∑ B ∈ s.powerset, partSum (s \ B) (fun P => F (insert (insert i B) P)) := by
  unfold partSum
  rw [SetPartition.sum_by_root_block _ i (mem_insert_self _ _), sum_filter, sum_powerset_insert hi]
  rw [sum_eq_zero (fun B hB => if_neg (fun h => hi (mem_powerset.1 hB h))), zero_add]
  refine sum_congr rfl fun B _ => ?_
  rw [if_pos (mem_insert_self _ _), insert_sdiff_insert, sdiff_insert_of_notMem hi]

private theorem partSum_empty (F : Finset (Finset α) → M) : partSum ∅ F = F ∅ := by
  let π : Finpartition (∅ : Finset α) := ⊥
  have e (ρ : Finpartition (∅ : Finset α)) : ρ.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr rfl
  exact (Fintype.sum_eq_single π (fun ρ h => absurd
    (Finpartition.ext ((e ρ).trans (e π).symm)) h)).trans (congrArg F (e π))

private theorem partSum_singleton (i : α) (F : Finset (Finset α) → M) : partSum {i} F = F {{i}} := by
  rw [← insert_empty_eq i, partSum_insert (notMem_empty i)]; simp [partSum_empty]

private theorem sum_powerset_one (i : α) (f : Finset α → M) : ∑ B ∈ ({i} : Finset α).powerset, f B = f ∅ + f {i} := by
  rw [← insert_empty_eq i, sum_powerset_insert (notMem_empty i)]; simp

theorem sum_finpartition_pair {i j : α} (hij : i ≠ j) (F : Finset (Finset α) → M) :
    ∑ π : Finpartition ({i, j} : Finset α), F π.parts = F {{i, j}} + F {{i}, {j}} := by
  change partSum {i,j} F = _; rw [partSum_insert (by simpa using hij), sum_powerset_one]
  simp [partSum_empty, partSum_singleton, add_comm]
end
def partitionWeight {p : ℕ} (m : Finset (Fin p) → ℝ) (P : Finset (Finset (Fin p))) : ℝ :=
  (-1 : ℝ) ^ (P.card - 1) * ((P.card - 1).factorial : ℝ) * ∏ J ∈ P, m J
theorem mobiusMomentPolynomialTwo (m : Finset (Fin 2) → ℝ) :
    ∑ π : Finpartition (univ : Finset (Fin 2)), partitionWeight m π.parts = m {0, 1} - m {0} * m {1} := by
  rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, sum_finpartition_pair (by decide)]
  norm_num [partitionWeight, Nat.factorial]; ring
theorem mobiusMomentPolynomialThree (m : Finset (Fin 3) → ℝ) :
    ∑ π : Finpartition (univ : Finset (Fin 3)), partitionWeight m π.parts =
    m {0, 1, 2} - m {0, 1} * m {2} - m {0, 2} * m {1} - m {1, 2} * m {0} + 2 * (m {0} * m {1} * m {2}) := by
  change partSum univ (partitionWeight m) = _; rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp (disch := decide +kernel) only [partSum_insert, partSum_singleton, partSum_empty,
    sum_powerset_insert, sum_powerset_one, insert_empty_eq, sdiff_empty,
    sdiff_singleton_eq_erase, sdiff_insert, erase_insert, erase_singleton, erase_insert_of_ne,
    partitionWeight, card_insert_of_notMem, card_singleton, prod_insert, prod_singleton]
  norm_num [Nat.factorial]; ring
end YangMills.Construction.Cumulants
end
