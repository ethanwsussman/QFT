import YangMills.Gibbs.Chessboard.CellsBoxesAndParitiesProof
import YangMills.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof
import YangMills.Gibbs.Chessboard.MirrorGroupAndPeriodicWeights
open Set
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ReflectionGroupCoordinatesProof
variable {D : ChessboardSetup} (g : ReflectionGrid D)
alias reflect_apply_self := _root_.YangMills.Construction.ChessboardTori.ReflectionGroupAndTransport.reflect_apply_self
alias reflect_apply_of_ne := _root_.YangMills.Construction.ChessboardTori.ReflectionGroupAndTransport.reflect_apply_of_ne
theorem isProductOfCoordMaps_of_mem {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup) :
    g.IsProductOfCoordMaps r := by
  -- Each generator is an involution. Left multiplication therefore only
  -- changes the chosen coordinate, whether the generator is inverted or not.
  have step (μ : Fin 4) (k : ℤ) (s : Equiv.Perm AmbientSpace) (hs : g.IsProductOfCoordMaps s) :
      g.IsProductOfCoordMaps (g.reflectPerm μ k * s : Equiv.Perm AmbientSpace) := fun ν => by
    by_cases h : ν = μ
    · subst ν
      rcases hs μ with ⟨t, ht⟩ | ⟨t, ht⟩ <;> [right; left]
      all_goals
        refine ⟨k - t, fun x => ?_⟩
        show g.reflect μ k (s x) μ - _ = _; rw [reflect_apply_self]
        simp only [ReflectionGrid.ActsOnCoord, ReflectionGrid.coordReflect, Int.cast_sub, ReflectionGrid.coordShift] at ht ⊢
        linarith only [ht x]
    · change (∃ t, g.ActsOnCoord (fun x => g.reflect μ k (s x)) ν (g.coordShift t)) ∨
        g.ReflectsCoord (fun x => g.reflect μ k (s x)) ν
      simpa only [ReflectionGrid.ReflectsCoord, ReflectionGrid.ActsOnCoord, reflect_apply_of_ne g h] using hs ν
  refine Subgroup.closure_induction_left
    (p := fun (r : Equiv.Perm AmbientSpace) _ => g.IsProductOfCoordMaps r) ?_ ?_ ?_ hr
  · exact fun _ => Or.inl ⟨0, fun x => by simp [ReflectionGrid.coordShift]⟩
  · rintro _ ⟨⟨μ, k⟩, rfl⟩ s _ hs; exact step μ k s hs
  · rintro _ ⟨⟨μ, k⟩, rfl⟩ s _ hs; exact step μ k s hs
theorem reflectPerm_mem (μ : Fin 4) (k : ℤ) : g.reflectPerm μ k ∈ g.reflectionGroup :=
  Subgroup.subset_closure ⟨(μ, k), rfl⟩
theorem exists_mem_actsOnCoord_single {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (μ : Fin 4) :
    ∃ a ∈ g.reflectionGroup, ∃ f : ℝ → ℝ, g.ActsOnCoord a μ f ∧ g.ActsOnCoord r μ f ∧
      ∀ ν, ν ≠ μ → ∀ x, a x ν = x ν := by
  rcases hr μ with ⟨t, ht⟩ | ⟨k, hk⟩
  · refine ⟨g.reflectPerm μ t * g.reflectPerm μ 0, g.reflectionGroup.mul_mem (reflectPerm_mem g μ t)
      (reflectPerm_mem g μ 0), g.coordShift t, fun x => ?_, ht, fun ν h x => ?_⟩
    · show g.reflect μ t (g.reflect μ 0 x) μ - _ = _
      rw [reflect_apply_self, reflect_apply_self]; simp only [ReflectionGrid.coordShift]
      push_cast; ring
    · show g.reflect μ t (g.reflect μ 0 x) ν = _; rw [reflect_apply_of_ne g h, reflect_apply_of_ne g h]
  · refine ⟨g.reflectPerm μ k, reflectPerm_mem g μ k, g.coordReflect k, fun x => ?_,
      hk, fun ν h x => reflect_apply_of_ne g h k x⟩
    show g.reflect μ k x μ - _ = _; rw [reflect_apply_self]
    simp only [ReflectionGrid.coordReflect]; ring
theorem exists_mem_agree_on {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (A : Finset (Fin 4)) :
    ∃ s ∈ g.reflectionGroup, (∀ μ ∈ A, ∀ x, s x μ = r x μ) ∧ ∀ μ, μ ∉ A → ∀ x, s x μ = x μ := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, g.reflectionGroup.one_mem, by simp, by simp⟩
  | insert μ A hμ ih =>
    obtain ⟨s, hs, hA, hB⟩ := ih
    obtain ⟨a, ha, f, haf, hrf, hother⟩ := exists_mem_actsOnCoord_single g hr μ
    refine ⟨a * s, g.reflectionGroup.mul_mem ha hs, fun ν hν x => ?_, fun ν hν x => ?_⟩
    · rw [Equiv.Perm.mul_apply]; rcases (open Classical in Decidable.em (ν = μ)) with rfl | h
      · have h1 := haf (s x); have h2 := hrf x
        rw [hB ν hμ x] at h1; linarith
      · simpa only [hother ν h] using! hA ν (Finset.mem_of_mem_insert_of_ne hν h) x
    · rw [Equiv.Perm.mul_apply, hother ν (fun h => hν (h ▸ Finset.mem_insert_self _ _))]
      exact hB ν (fun h => hν (Finset.mem_insert_of_mem h)) x
theorem exists_mem_eq_of_isProductOfCoordMaps {r : AmbientSpace → AmbientSpace}
    (hr : g.IsProductOfCoordMaps r) : ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = r := by
  obtain ⟨s, hs, hA, -⟩ := exists_mem_agree_on g hr Finset.univ
  exact ⟨s, hs, funext fun x => funext fun μ => hA μ (Finset.mem_univ μ) x⟩
theorem orientationSign_comp {r s : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r)
    (hs : g.IsProductOfCoordMaps s) : orientationSign (r ∘ s) = orientationSign r * orientationSign s := by
  have hv := apply_eq_diagonal g hr; have hw := apply_eq_diagonal g hs
  rw [orientationSign_eq_prod_of_diagonal (diagEntry g r) (r 0) hv, orientationSign_eq_prod_of_diagonal
    (diagEntry g s) (s 0) hw, orientationSign_eq_prod_of_diagonal (fun μ => diagEntry g r μ * diagEntry g s μ)
    (fun μ => ((diagEntry g r μ : ℤ) : ℝ) * s 0 μ + r 0 μ) (fun x μ => ?_), Finset.prod_mul_distrib]
  simp only [Function.comp, hv (s x) μ, hw x μ, Units.val_mul, Int.cast_mul]; ring
theorem exists_cell_image_index {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r) (k : Fin 4 → ℤ) :
    ∃ k' : Fin 4 → ℤ, (∀ x, x ∈ g.cell k ↔ r x ∈ g.cell k') ∧ ∀ μ, k' μ = k μ → ∀ x, r x μ = x μ := by
  have h (μ) : ∃ j : ℤ, (∀ x, (x μ - g.origin μ) - g.cellSide * k μ ∈ Icc 0 g.cellSide ↔
      (r x μ - g.origin μ) - g.cellSide * j ∈ Icc 0 g.cellSide) ∧ (j = k μ → ∀ x, r x μ = x μ) := by
    rcases hr μ with ⟨t, ht⟩ | ⟨m, hm⟩
    · refine ⟨k μ + 2 * t, fun x => ?_, fun hj x => ?_⟩
      · rw [ht x]; simp only [ReflectionGrid.coordShift]
        push_cast; ring_nf
      · simpa [ReflectionGrid.coordShift, show t = 0 by omega] using ht x
    · refine ⟨2 * m - 1 - k μ, fun x => ?_, fun hj => by omega⟩
      rw [hm x]; simp only [ReflectionGrid.coordReflect, mem_Icc]
      push_cast; ring_nf
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  choose k' hk' hid using h
  refine ⟨k', fun x => ?_, hid⟩
  simp only [ReflectionGrid.cell, mem_ofPred_eq, ← sub_sub]; exact forall_congr' fun μ => hk' μ x
theorem existsUnique_image_cell (k k' : Fin 4 → ℤ) : ∃! r : g.reflectionGroup, r.1 '' g.cell k = g.cell k' := by
  obtain ⟨s, hs, hf⟩ := exists_mem_eq_of_isProductOfCoordMaps g
    (CellsBlocksAndSigns.transportMap_isProductOfCoordMaps g k k')
  let r : g.reflectionGroup := ⟨s, hs⟩
  have hr : r.1 '' g.cell k = g.cell k' := CellsBlocksAndSigns.image_transportMap g hf
  refine ⟨r, hr, fun s hs => ?_⟩
  have h : (r.1⁻¹ * s.1) '' g.cell k = g.cell k := by
    rw [Equiv.Perm.coe_mul, image_comp, hs, ← hr, ← image_comp]; simp
  have hmem := g.reflectionGroup.mul_mem (g.reflectionGroup.inv_mem r.2) s.2
  obtain ⟨j, hj, hid⟩ := exists_cell_image_index g (isProductOfCoordMaps_of_mem g hmem) k
  have hjk := g.cell_injective ((CellsBlocksAndSigns.image_cell_eq g (r := r.1⁻¹ * s.1) hj).symm.trans h)
  have he : r.1⁻¹ * s.1 = 1 := Equiv.ext fun x => funext fun μ => hid μ (congrFun hjk μ) x
  exact Subtype.ext (inv_mul_eq_one.mp he).symm
theorem statement_holds : ReflectionGroupCoordinates.Statement := fun D g => by
  refine ⟨fun r hr => isProductOfCoordMaps_of_mem g hr, fun r hr => exists_mem_eq_of_isProductOfCoordMaps g hr,
    fun r hr s hs => ?_, ?_, ?_, fun t => ?_⟩
  · exact orientationSign_comp g (isProductOfCoordMaps_of_mem g hr) (isProductOfCoordMaps_of_mem g hs)
  · rintro r hr _ ⟨k, rfl⟩
    obtain ⟨k', hk', -⟩ := exists_cell_image_index g (isProductOfCoordMaps_of_mem g hr) k
    exact ⟨k', (CellsBlocksAndSigns.image_cell_eq g hk').symm⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact existsUnique_image_cell g k k'
  · have hshift : g.IsProductOfCoordMaps (translate fun μ => 2 * g.cellSide * t μ) :=
      fun μ => Or.inl ⟨t μ, fun x => by
        simp only [translate, Pi.add_apply, ReflectionGrid.coordShift]
        ring⟩
    obtain ⟨s, hs, hst⟩ := exists_mem_eq_of_isProductOfCoordMaps g hshift; refine ⟨s, hs, hst, ?_⟩
    rw [hst, orientationSign_eq_prod_of_diagonal (fun _ => 1) (fun μ => 2 * g.cellSide * t μ)
      (fun x μ => ?_)]
    · simp
    · simp [translate]
end ReflectionGroupCoordinatesProof

open ReflectionGroupCoordinatesProof CellsBlocksAndSigns in
theorem CellsBlocksAndSigns.orientationSign_eq_negOnePow {D : ChessboardSetup} (g : ReflectionGrid D)
    (cf : g.ReflectionGroupCoordForm) {k k' : Fin 4 → ℤ} {r : Equiv.Perm AmbientSpace} (hr : r ∈ g.reflectionGroup)
    (h : r '' g.cell k = g.cell k') : orientationSign r = (∑ μ, (k' μ - k μ)).negOnePow := by
  rw [coe_eq_transportMap g cf hr h]
  refine (orientationSign_eq_prod_of_diagonal (r := transportMap g k k')
    (fun μ => (k' μ - k μ).negOnePow) (transportMap g k k' 0) ?_).trans ?_
  · intro x μ; by_cases he : Even (k' μ - k μ)
    · simp [transportMap, he, Int.negOnePow_even _ he]
    · simp only [transportMap, if_neg he, Pi.zero_apply, Int.negOnePow_odd _ (Int.not_even_iff_odd.mp he)]
      push_cast; ring
  · simp only [Fin.prod_univ_four, Fin.sum_univ_four, Int.negOnePow_add]
end YangMills.Construction.ChessboardTori
