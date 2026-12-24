import Mathlib

namespace YangMills.Construction.SetPartition

/-- Deleting a whole block partitions its complement, with the remaining parts given by erasure. -/
noncomputable def eraseBlock {α : Type*} [DecidableEq α] {S B : Finset α} (P : Finpartition S)
    (hB : B ∈ P.parts) : Finpartition (S \ B) :=
  P.ofSubset (Finset.erase_subset B P.parts) (by
    have hd := Finset.supIndep_iff_disjoint_erase.1 P.supIndep B hB
    have hs : id B ⊔ (P.parts.erase B).sup id = S := by
      rw [← Finset.sup_insert, Finset.insert_erase hB, P.sup_parts]
    exact hd.sup_sdiff_cancel_left.symm.trans (congrArg (· \ B) hs))

variable {α R : Type*} [DecidableEq α] [AddCommMonoid R]

/-- Mark one block, then sum over its complement. The predicate selects the allowed marks. -/
theorem sum_marked_blocks (A : Finset α) (select : Finset α → Prop) [DecidablePred select]
    (Φ : Finset α → Finset (Finset α) → R) : ∑ π : Finpartition A, ∑ D ∈ π.parts.filter select, Φ D (π.parts.erase D) =
      ∑ D ∈ A.powerset.filter (fun D => D.Nonempty ∧ select D), ∑ ρ : Finpartition (A \ D), Φ D ρ.parts := by
  rw [Finset.sum_comm' (t' := A.powerset.filter (fun D => D.Nonempty ∧ select D))
    (s' := fun D => Finset.univ.filter fun π : Finpartition A => D ∈ π.parts)]
  · refine Finset.sum_congr rfl fun D hD => ?_
    obtain ⟨hDA, hDne, _⟩ := Finset.mem_filter.1 hD
    refine Finset.sum_bij' (fun π hπ => eraseBlock π (Finset.mem_filter.1 hπ).2)
      (fun π' _ => π'.extend hDne.ne_empty Finset.sdiff_disjoint (Finset.sdiff_union_of_subset (Finset.mem_powerset.1 hDA)))
      (fun _ _ => Finset.mem_univ _) (fun π' _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun π hπ => Finpartition.ext (Finset.insert_erase (Finset.mem_filter.1 hπ).2))
      (fun π' _ => Finpartition.ext (Finset.erase_insert fun h => ?_)) (fun _ _ => rfl)
    exact match hDne with | ⟨x, hx⟩ => (Finset.mem_sdiff.1 (π'.le h hx)).2 hx
  · intro π D; simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨h, hs⟩ => ⟨h, π.le h, π.nonempty_of_mem_parts h, hs⟩, fun h => ⟨h.1, h.2.2.2⟩⟩

/-- A distinguished element determines exactly one marked block. -/
theorem sum_by_root_block (A : Finset α) (i : α) (hi : i ∈ A) (F : Finset (Finset α) → R) : ∑ π : Finpartition A,
    F π.parts = ∑ B ∈ A.powerset.filter (i ∈ ·), ∑ ρ : Finpartition (A \ B), F (insert B ρ.parts) := by
  have hroot (π : Finpartition A) : (∑ B ∈ π.parts.filter (i ∈ ·), F (insert B (π.parts.erase B))) = F π.parts := by
    obtain ⟨D, ⟨hD, hiD⟩, huniq⟩ := π.existsUnique_mem hi
    suffices h : π.parts.filter (i ∈ ·) = {D} by rw [h, Finset.sum_singleton, Finset.insert_erase hD]
    ext B; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hB => huniq B hB, fun hB => hB.symm ▸ ⟨hD, hiD⟩⟩
  have hmem (B : Finset α) : (B.Nonempty ∧ i ∈ B) ↔ i ∈ B := ⟨And.right, fun h => ⟨⟨i, h⟩, h⟩⟩
  simpa only [hmem, hroot] using
    sum_marked_blocks A (fun B => i ∈ B) (fun B P => F (insert B P))

/-- If a k-block weight is k times the weight of a marked partition, summing over
the marked block gives a recursion. Natural and signed factorials are two choices. -/
theorem sum_weighted_partitions {K : Type*} [CommSemiring K] {A : Finset α} (hA : A.Nonempty)
    (w z : ℕ → K) (M : Finset α → K) (hw : ∀ k, w (k + 1) = (k + 1) • z k) :
    ∑ π : Finpartition A, w π.parts.card * ∏ B ∈ π.parts, M B = ∑ D ∈ A.powerset.filter Finset.Nonempty, M D *
        ∑ ρ : Finpartition (A \ D), z ρ.parts.card * ∏ B ∈ ρ.parts, M B := by
  calc
    _ = ∑ π : Finpartition A, ∑ D ∈ π.parts, M D * (z (π.parts.erase D).card * ∏ B ∈ π.parts.erase D, M B) := by
      refine Finset.sum_congr rfl fun π _ => ?_
      have hc := Finset.card_pos.2 (π.parts_nonempty hA.ne_empty)
      obtain ⟨k, hk⟩ : ∃ k, π.parts.card = k + 1 := ⟨π.parts.card - 1, by omega⟩
      have hterm (D) (hD : D ∈ π.parts) :
          M D * (z (π.parts.erase D).card * ∏ B ∈ π.parts.erase D, M B) = z k * ∏ B ∈ π.parts, M B := by
        rw [Finset.card_erase_of_mem hD, hk, Nat.add_sub_cancel, ← Finset.mul_prod_erase π.parts M hD]
        ac_rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hk, hw]; simp only [nsmul_eq_mul]
      ac_rfl
    _ = _ := by
      simpa [Finset.mul_sum] using sum_marked_blocks A (fun _ => True) (fun D P => M D * (z P.card * ∏ B ∈ P, M B))
end YangMills.Construction.SetPartition
