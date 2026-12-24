import YangMills.Continuum.Schwinger.CentredFunctionalOnComplexTuples
namespace YangMills.Construction.EuclideanFunctionals.TensorCompRules
theorem freeMul_toFree {A B : FnList} (hA : A ∈ sepAll) (hB : B ∈ sepAll) :
    freeMul (toFree A) (toFree B) = toFree (listAppend A B) := by
  have hmul : freeMul (toFree A) = liftLin fun B : sepAll => toFree (listAppend A B.1) := liftLin_toFree _ ⟨A, hA⟩
  exact hmul.symm ▸ liftLin_toFree _ ⟨B, hB⟩
end YangMills.Construction.EuclideanFunctionals.TensorCompRules

namespace YangMills.Construction.EuclideanFunctionals
open ReflectionPositivity.AxisMirror
namespace TupleRules
theorem toFree_of_not_mem {X : FnList} (hX : X ∉ sepAll) : toFree X = 0 := by simp [toFree, hX]
theorem mem_sepAll_iff {X : FnList} : X ∈ sepAll ↔ Ambient.IsSeparatedList X := Iff.rfl
theorem mem_sepAll_of_listAppend {T U : FnList} (hTU : listAppend T U ∈ sepAll) : T ∈ sepAll ∧ U ∈ sepAll := by
  have h' := isSeparatedList_of_mem_sepAll hTU; have hp := List.pairwise_append.1 h'.2
  exact ⟨mem_sepAll_iff.2 ⟨fun f hf => h'.1 f (List.mem_append_left _ hf), hp.1⟩,
    mem_sepAll_iff.2 ⟨fun f hf => h'.1 f (List.mem_append_right _ hf), hp.2.1⟩⟩
theorem freeMul_toFree (T U : FnList) : freeMul (toFree T) (toFree U) = toFree (listAppend T U) := by
  by_cases hT : T ∈ sepAll
  · by_cases hU : U ∈ sepAll
    · exact TensorCompRules.freeMul_toFree hT hU
    · rw [toFree_of_not_mem hU, map_zero, toFree_of_not_mem fun hTU => hU (mem_sepAll_of_listAppend hTU).2]
  · rw [toFree_of_not_mem hT, map_zero, LinearMap.zero_apply,
      toFree_of_not_mem fun hTU => hT (mem_sepAll_of_listAppend hTU).1]
end TupleRules
namespace TupleConcat
section Append
variable {n n' : ℕ}
theorem sum_admissibleSigns_append {V : Type*} [AddCommMonoid V] (h : Fin n → R4 → ℂ)
    (h' : Fin n' → R4 → ℂ) (F : (Fin (n + n') → Fin 2) → V) : ∑ ε ∈ admissibleSigns (Fin.append h h'), F ε =
      ∑ ε ∈ admissibleSigns h, ∑ ε' ∈ admissibleSigns h', F (Fin.append ε ε') := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_equiv (Fin.appendEquiv (α := Fin 2) n n') ?_ (fun _ _ => rfl); rintro ⟨ε, ε'⟩
  simp only [Finset.mem_product, admissibleSigns, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.appendEquiv, Equiv.coe_fn_mk, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
theorem freeMul_complexTuple (h : Fin n → R4 → ℂ) (h' : Fin n' → R4 → ℂ) :
    freeMul (complexTuple h) (complexTuple h') = complexTuple (Fin.append h h') := by
  unfold complexTuple; rw [sum_admissibleSigns_append, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun ε' _ => ?_
  rw [map_smul, TupleRules.freeMul_toFree, smul_smul, Fin.sum_univ_add, pow_add]
  unfold reImList; rw [List.ofFn_add]
  have e : ∀ i : Fin n, Fin.castLE (Nat.le_add_right n n') i = Fin.castAdd n' i := fun _ => rfl
  simp only [e, Fin.append_left, Fin.append_right]
end Append

/-- Tuple values depend only on their ordered entries, even with different arity expressions. -/
theorem complexTuple_congr {p q : ℕ} {a : Fin p → R4 → ℂ} {b : Fin q → R4 → ℂ}
    (he : List.ofFn a = List.ofFn b) : complexTuple a = complexTuple b := by
  have e : p = q := by simpa using congrArg List.length he
  subst q; rw [List.ofFn_injective he]
end TupleConcat
end YangMills.Construction.EuclideanFunctionals
