import Mathlib
open MeasureTheory Set Filter Topology WeakDual
open scoped ComplexOrder NNReal InnerProductSpace
namespace YangMills.Construction.DirectSpectrum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped IsMulCommutative in
/-- Simultaneous coordinates for commuting normal operators. Positivity can be tested
on characters, including for polynomial combinations of the given operators. -/
theorem calculus {J : Type} (A : J → H →L[ℂ] H) (hn : ∀ j, IsStarNormal (A j)) (hc : ∀ j k, Commute (A j) (A k)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (Φ : C(X, ℂ) →⋆ₐ[ℂ] H →L[ℂ] H)
    (f : J → C(X, ℂ)), (∀ i, Φ (f i) = A i) ∧ Function.Injective Φ ∧ ∀ g, ∀ x : X, g x ∈ spectrum ℂ (Φ g) := by
  let S := StarAlgebra.adjoin ℂ (range A); let M := S.topologicalClosure
  have hM : IsClosed (M : Set (H →L[ℂ] H)) := S.isClosed_topologicalClosure
  have : IsMulCommutative S := StarAlgebra.isMulCommutative_adjoin ℂ (s := range A) (by rintro _ ⟨i, rfl⟩; exact hn i)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hc i j)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact (hn j).commute_star_right (hc i j))
  have : IsMulCommutative M := S.isMulCommutative_topologicalClosure
  let _ : CommCStarAlgebra M := {}
  let B (i : J) : M := ⟨A i, S.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ _ (mem_range_self i))⟩
  let G := gelfandStarTransform M
  let Φ := M.subtype.comp G.symm.toStarAlgHom
  refine ⟨characterSpace ℂ M, inferInstance, inferInstance, inferInstance, Φ,
    fun i => G (B i), fun i => ?_, fun g h e => ?_, fun g x => ?_⟩
  · change M.subtype (G.symm (G (B i))) = A i; rw [G.symm_apply_apply]; rfl
  · exact G.symm.injective (Subtype.ext e)
  · have hs := AlgHom.apply_mem_spectrum x (G.symm g); change G (G.symm g) x ∈ spectrum ℂ _ at hs
    rwa [G.apply_symm_apply, StarSubalgebra.spectrum_eq (hS := hM)] at hs

end YangMills.Construction.DirectSpectrum
