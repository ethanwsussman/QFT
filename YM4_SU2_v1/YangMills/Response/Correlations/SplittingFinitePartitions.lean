import Mathlib
namespace YangMills.Construction.SetPartition.BlockFamilies
variable {α : Type*} [DecidableEq α]
noncomputable def partsFamily (S : Finset α) : Finset (Finset (Finset α)) :=
  (Finset.univ : Finset (Finpartition S)).image Finpartition.parts
theorem sum_finpartition_eq {K : Type*} [AddCommMonoid K] (S : Finset α) (F : Finset (Finset α) → K) :
    ∑ π : Finpartition S, F π.parts = ∑ P ∈ partsFamily S, F P := by
  rw [partsFamily, Finset.sum_image]; exact @fun π _ π' _ h => Finpartition.ext h
theorem partsFamily_empty : partsFamily (∅ : Finset α) = {∅} := by
  ext P; rw [Finset.mem_singleton]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 h; exact Finpartition.parts_eq_empty_iff.mpr rfl
  · rintro rfl; exact Finset.mem_image.2 ⟨Finpartition.empty (Finset α), Finset.mem_univ _, rfl⟩

theorem sum_partitionProducts_empty (C : Finset α → ℝ) :
    (∑ π : Finpartition (∅ : Finset α), ∏ B ∈ π.parts, C B) = 1 := by
  rw [sum_finpartition_eq ∅ (fun P => ∏ B ∈ P, C B), partsFamily_empty, Finset.sum_singleton, Finset.prod_empty]

/-- A choice of blocks splits a partition into two partitions of complementary sets.
Supremum independence gives both the disjointness and the converse gluing. -/
theorem sum_partition_split {K : Type*} [AddCommMonoid K] (Y : Finset α) (F : Finset (Finset α) → Finset (Finset α) → K) :
    ∑ P ∈ partsFamily Y, ∑ A ∈ P.powerset, F A (P \ A) =
      ∑ W ∈ Y.powerset, ∑ A ∈ partsFamily W, ∑ R ∈ partsFamily (Y \ W), F A R := by
  have e1 := Finset.sum_sigma' (partsFamily Y) (fun P => P.powerset) (fun P A => F A (P \ A))
  have e2 := Finset.sum_sigma' Y.powerset (fun W => partsFamily W ×ˢ partsFamily (Y \ W)) (fun _ x => F x.1 x.2)
  rw [e1]
  have e3 : ∑ W ∈ Y.powerset, ∑ A ∈ partsFamily W, ∑ R ∈ partsFamily (Y \ W), F A R =
      ∑ W ∈ Y.powerset, ∑ x ∈ partsFamily W ×ˢ partsFamily (Y \ W), F x.1 x.2 :=
    Finset.sum_congr rfl fun W _ => (Finset.sum_product (partsFamily W) (partsFamily (Y \ W)) (fun x => F x.1 x.2)).symm
  rw [e3, e2]
  refine Finset.sum_nbij' (fun x => ⟨x.2.sup id, (x.2, x.1 \ x.2)⟩) (fun y => ⟨y.2.1 ∪ y.2.2, y.2.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P, A⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h ⊢
    obtain ⟨hP, hA⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hP
    have hR : π.parts \ A ⊆ π.parts := Finset.sdiff_subset
    have hd := π.supIndep.disjoint_sup_sup hA hR Finset.disjoint_sdiff
    have hs : A.sup id ⊔ (π.parts \ A).sup id = Y := by
      rw [← Finset.sup_union, Finset.union_sdiff_of_subset hA, π.sup_parts]
    have hc : (π.parts \ A).sup id = Y \ A.sup id := hd.sup_sdiff_cancel_left.symm.trans (congrArg (· \ A.sup id) hs)
    exact ⟨(Finset.sup_mono (f := id) hA).trans_eq π.sup_parts, Finset.mem_image.2
      ⟨π.ofSubset hA rfl, Finset.mem_univ _, rfl⟩, Finset.mem_image.2 ⟨π.ofSubset hR hc, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨W, A, R⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h ⊢
    obtain ⟨hW, hA, hR⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hR
    have hd : Disjoint (π.parts.sup id) (ρ.parts.sup id) := by
      rw [π.sup_parts, ρ.sup_parts]; exact Finset.disjoint_sdiff
    have hs : (π.parts ∪ ρ.parts).sup id = Y := by
      rw [Finset.sup_union, π.sup_parts, ρ.sup_parts]; exact Finset.union_sdiff_of_subset hW
    let P : Finpartition Y := ⟨π.parts ∪ ρ.parts, π.supIndep.union ρ.supIndep hd, hs,
      fun h => (Finset.mem_union.1 h).elim π.bot_notMem ρ.bot_notMem⟩
    exact ⟨Finset.mem_image.2 ⟨P, Finset.mem_univ _, rfl⟩, Finset.subset_union_left⟩
  · rintro ⟨P, A⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powerset] at h; simp [Finset.union_sdiff_of_subset h.2]
  · rintro ⟨W, A, R⟩ h; simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product] at h
    obtain ⟨-, hA, hR⟩ := h; obtain ⟨π, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 hR
    have hd : Disjoint π.parts ρ.parts := Finset.disjoint_left.mpr fun B hB hB' =>
      π.ne_bot hB (disjoint_self.mp (Finset.disjoint_sdiff.mono (π.le hB) (ρ.le hB')))
    simp [Finset.union_sdiff_cancel_left hd, π.sup_parts]
  · rintro ⟨P, A⟩ _; rfl

end YangMills.Construction.SetPartition.BlockFamilies
