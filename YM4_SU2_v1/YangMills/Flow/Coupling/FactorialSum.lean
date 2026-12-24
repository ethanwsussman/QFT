import YangMills.Flow.FactorialSumOverThePartitions

namespace YangMills.Construction.CouplingFlow
def FactorialSumBound : Prop := ∀ n : ℕ, 1 ≤ n → SetPartition.blockFactorialSum n ≤ n.factorial * 2 ^ (n - 1)

open SetPartition Finset
variable {n : ℕ}
private def block (π : PartitionsFin n) (i : Fin n) : π.parts := ⟨π.part i, π.part_mem.mpr (mem_univ i)⟩
private theorem onto (π : PartitionsFin n) : Function.Surjective (block π) := fun J => by
  obtain ⟨i, _, hi⟩ := π.part_surjOn J.property; exact ⟨i, Subtype.ext hi⟩

/-- The fibres of any injective labelling of the blocks determine the partition. -/
private theorem recover {π ρ : PartitionsFin n} {f : π.parts → ℕ} {g : ρ.parts → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i, f (block π i) = g (block ρ i)) : π = ρ := by
  have e (i : Fin n) : π.part i = ρ.part i := by
    ext j
    simpa only [hf.eq_iff, hg.eq_iff, block, Subtype.mk.injEq,
      ← Finpartition.mem_part_iff_part_eq_part _ (mem_univ j) (mem_univ i)] using
        (show f (block π j) = f (block π i) ↔ g (block ρ j) = g (block ρ i) by rw [h, h])
  apply Finpartition.ext
  rw [← Finset.coe_inj, ← π.part_surjOn.image_eq_of_mapsTo (fun _ h => π.part_mem.mpr h),
    ← ρ.part_surjOn.image_eq_of_mapsTo (fun _ h => ρ.part_mem.mpr h), funext e]

/-- An ordered partition is obtained by permuting the points and cutting the
resulting list into nonempty consecutive intervals. -/
private theorem encode (π : PartitionsFin n) (f : π.parts ≃ Fin π.parts.card) :
    ∃ p : Equiv.Perm (Fin n) × Composition n, ∀ i : Fin n, (p.2.index (p.1 i)).val = (f (block π i)).val := by
  let b (i : Fin π.parts.card) := (f.symm i).val.card
  let c : Composition n := ⟨List.ofFn b, by
      rw [List.forall_mem_ofFn_iff]
      exact fun i => card_pos.mpr (π.nonempty_of_mem_parts (f.symm i).property), by
      rw [List.sum_ofFn, ← f.sum_comp]; simp only [b, Equiv.symm_apply_apply]
      rw [Finset.sum_coe_sort, π.sum_card_parts, card_univ, Fintype.card_fin]⟩
  let e := f.trans (finCongr (show π.parts.card = c.length from List.length_ofFn.symm))
  have ec (J : π.parts) : J.val.card = c.blocksFun (e J) := by simp [Composition.blocksFun, c, e, b]
  let σ : Fin n ≃ (Σ J : π.parts, J.val) :=
    (Equiv.subtypeUnivEquiv (mem_univ (α := Fin n))).symm.trans π.equivSigmaParts
  let τ : (Σ J : π.parts, J.val) ≃ (Σ j, Fin (c.blocksFun j)) :=
    e.sigmaCongr fun J => J.val.equivFin.trans (finCongr (ec J))
  refine ⟨⟨σ.trans (τ.trans c.blocksFinEquiv), c⟩, fun i => ?_⟩
  exact congrArg Fin.val (c.index_embedding (τ (σ i)).1 (τ (σ i)).2)

theorem factorialSumBound_holds : FactorialSumBound := by
  intro n _; let W := Σ π : PartitionsFin n, π.parts ≃ Fin π.parts.card
  choose F hF using fun w : W => encode w.1 w.2
  have hi : Function.Injective F := by
    rintro ⟨π, f⟩ ⟨ρ, g⟩ h
    have he (i : Fin n) : (f (block π i)).val = (g (block ρ i)).val := by rw [← hF ⟨π, f⟩ i, ← hF ⟨ρ, g⟩ i, h]
    obtain rfl := recover (Fin.val_injective.comp f.injective) (Fin.val_injective.comp g.injective) he
    have e : f = g := Equiv.ext fun J => by
      obtain ⟨i, rfl⟩ := onto π J; exact Fin.ext (he i)
    rw [e]
  have h := Fintype.card_le_of_injective F hi
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, composition_card] at h; refine le_trans ?_ h
  unfold W; rw [Fintype.card_sigma]; refine Finset.sum_le_sum fun π _ => ?_
  rw [Fintype.card_equiv π.parts.equivFin, Fintype.card_coe]; exact Nat.factorial_le (Nat.sub_le _ _)

end YangMills.Construction.CouplingFlow
