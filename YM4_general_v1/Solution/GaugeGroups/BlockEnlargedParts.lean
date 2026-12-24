import Mathlib.Order.Partition.Finpartition
/-! Isolate the one partition in which an exponent derivative of order three occurs. Every other phase slot has order at most two. -/  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation
theorem phase_partition_cases {k : ℕ} (hk : k ≤ 3) (I : Finset (Fin k)) (π : Finpartition (Finset.univ \ I)) : (∀ J ∈ π.parts, J.card ≤ 2) ∨ (k = 3 ∧ I = ∅ ∧ π.parts = {Finset.univ}) := by
  open Classical in refine if h : ∀ J ∈ π.parts, J.card ≤ 2 then Or.inl h else ?_
  push Not at h; obtain ⟨J,hJ,hsize⟩ := h; have hle := Finset.card_le_univ J; rw [Fintype.card_fin] at hle; have hj : J = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_fin]; omega); subst J; refine Or.inr ⟨by rw [Finset.card_fin] at hsize; omega,?_,?_⟩
  · exact Finset.eq_empty_of_forall_notMem fun i => (Finset.mem_sdiff.mp ((show (Finset.univ : Finset (Fin k)) ⊆ Finset.univ \ I from π.le hJ) (Finset.mem_univ i))).2
  ext K; rw [Finset.mem_singleton]; refine ⟨fun hK => ?_,fun e => e.symm ▸ hJ⟩; obtain ⟨i,hi⟩ := π.nonempty_of_mem_parts hK; exact π.eq_of_mem_parts hK hJ hi (Finset.mem_univ _)
