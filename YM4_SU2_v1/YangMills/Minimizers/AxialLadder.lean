import YangMills.Minimizers.FieldsOnATorus


namespace YangMills.Construction.TorusFields.AxialLadder

def tailLength (i : Fin 4) (o : Fin 4 → ℤ) : ℕ := ∑ l ∈ Finset.univ.filter (i < ·), (o l).natAbs
theorem tailLength_add_single (a : Fin 4 → ℤ) (i l : Fin 4) (hil : i < l) (d : ℤ)
    (h : ((a l + d).natAbs) + 1 = (a l).natAbs) : tailLength i (a + Pi.single l d) + 1 = tailLength i a := by
  unfold tailLength; apply TorusFields.sum_natAbs_of_coordinate_step _ (i := l) (by simp [hil])
  · simpa only [Pi.add_apply, Pi.single_eq_same] using h
  · exact fun j _ hj => by simp [Pi.single_eq_of_ne hj]
theorem withinRadius_add_single {r : ℕ} (a : Fin 4 → ℤ) (l : Fin 4) (d : ℤ) (h : OffsetInBox r a)
    (h' : |a l + d| ≤ (r : ℤ)) : OffsetInBox r (a + Pi.single l d) := fun m => by
  by_cases hm : m = l
  · subst hm; simpa using h'
  · simpa [Pi.single_eq_of_ne hm] using h m
theorem tailLength_le {r : ℕ} (o : Fin 4 → ℤ) (i : Fin 4) (h : OffsetInBox r o) : tailLength i o ≤ 3 * r := by
  have hc : ∀ i : Fin 4, (Finset.univ.filter (fun l : Fin 4 => i < l)).card ≤ 3 := by decide
  refine (Finset.sum_le_card_nsmul _ _ r (fun l _ => ?_)).trans ?_
  · have := abs_le.mp (h l); omega
  · simpa only [smul_eq_mul] using Nat.mul_le_mul_right r (hc i)

/-- The distance from the root value is bounded by the cost of eliminating the later coordinates. -/
theorem norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {r : ℕ} {s : ℝ}
    (X : (Fin 4 → ℤ) → Fin 4 → E) (w : E) (hs : 0 ≤ s)
    (htree : ∀ o i, OffsetInBox r o → OffsetInBox r (o + Pi.single i 1) → (∀ l, i < l → o l = 0) → X o i = w)
    (hplaq : ∀ o i l, i < l → OffsetInBox r o → OffsetInBox r (o + Pi.single i 1) →
      OffsetInBox r (o + Pi.single l 1) → OffsetInBox r (o + Pi.single i 1 + Pi.single l 1) →
      (∀ m, l < m → o m = 0) → ‖X o i - X (o + Pi.single l 1) i‖ ≤ s)
    (o : Fin 4 → ℤ) (i : Fin 4) (ho : OffsetInBox r o) (ho' : OffsetInBox r (o + Pi.single i 1)) :
    ‖X o i - w‖ ≤ 3 * r * s := by
  classical
  have main : ∀ (n : ℕ) (o : Fin 4 → ℤ) (i : Fin 4), tailLength i o = n → OffsetInBox r o →
      OffsetInBox r (o + Pi.single i 1) → ‖X o i - w‖ ≤ n * s := fun n => by
    induction n with
    | zero =>
      intro o i hd h1 h2
      have hz : ∀ l, i < l → o l = 0 := fun l hl => by
        have := (Finset.sum_eq_zero_iff.mp hd) l (by simp [hl]); omega
      rw [htree o i h1 h2 hz]; simp
    | succ n ih =>
      intro o i hd h1 h2
      have hne : (Finset.univ.filter fun l : Fin 4 => i < l ∧ o l ≠ 0).Nonempty := by
        obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show tailLength i o ≠ 0 by omega)
        exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2, by simpa using hne⟩⟩
      let l := (Finset.univ.filter fun l : Fin 4 => i < l ∧ o l ≠ 0).max' hne
      obtain ⟨hil, hol⟩ : i < l ∧ o l ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hmax : ∀ m, l < m → o m = 0 := fun m hm => by
        by_contra h0
        exact hm.not_ge (Finset.le_max' _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil.trans hm, h0⟩))
      let d : ℤ := if o l < 0 then 1 else -1
      have hd' : tailLength i (o + Pi.single l d) = n :=
        Nat.succ.inj ((tailLength_add_single o i l hil d (by unfold d; split <;> omega)).trans hd)
      have hb : |o l + d| ≤ (r : ℤ) := by
        have := abs_le.mp (h1 l)
        apply abs_le.mpr; unfold d
        split <;> omega
      have b1 := withinRadius_add_single o l d h1 hb
      have b2 := withinRadius_add_single _ l d h2 (by simpa [Pi.single_eq_of_ne hil.ne'] using hb)
      have b3 : OffsetInBox r (o + Pi.single l d + Pi.single i 1) := by rwa [add_right_comm]
      have step : ‖X o i - X (o + Pi.single l d) i‖ ≤ s := by
        by_cases hneg : o l < 0
        · rw [show d = 1 from if_pos hneg] at b1 b2 ⊢; exact hplaq o i l hil h1 h2 b1 b2 hmax
        · have hc : o + Pi.single l d + Pi.single l 1 = o := by simp [d, hneg, add_assoc, ← Pi.single_add]
          have hmax' : ∀ m, l < m → (o + Pi.single l d : Fin 4 → ℤ) m = 0 := fun m hm => by
            simp [Pi.single_eq_of_ne hm.ne', hmax m hm]
          have hp := hplaq _ i l hil b1 b3 (by rwa [hc]) (by rwa [add_right_comm, hc]) hmax'
          rwa [hc, norm_sub_rev] at hp
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add step (ih _ i hd' b1 b3)).trans ?_)
      push_cast; exact le_of_eq (by ring)
  have hn : (tailLength i o : ℝ) ≤ 3 * r := by exact_mod_cast tailLength_le o i ho
  exact (main _ o i rfl ho ho').trans (mul_le_mul_of_nonneg_right hn hs)

end YangMills.Construction.TorusFields.AxialLadder
