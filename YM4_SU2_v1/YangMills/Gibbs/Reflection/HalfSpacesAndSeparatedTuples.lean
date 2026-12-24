import YangMills.Lattice.Coordinates.AxialGauges
import YangMills.Gibbs.Reflection.AxisMirrorData
import YangMills.Gibbs.Coordinates.EuclideanIsometries
import YangMills.Gibbs.Reflection.LatticeRepresentatives
noncomputable section
open Set

namespace YangMills.Construction.ReflectionPositivity.AxisMirror
namespace Ambient
abbrev FnList := List SeparatedTuples.RealValued
abbrev IsSeparatedList := SeparatedTuples.IsDisjointlySupported
def separatedN (n : ℕ) : Set FnList := {X | X.length = n ∧ IsSeparatedList X}
abbrev separatedAll : Set FnList := {X | IsSeparatedList X}
def separatedWithin (O : Set InfiniteLattice.AmbientSpace) : Set FnList :=
  {X | X ∈ separatedAll ∧ ∀ f ∈ X, tsupport f ⊆ O}
theorem separatedN_subset_separatedAll (n : ℕ) : separatedN n ⊆ separatedAll := fun _ h => h.2
theorem nil_mem_separatedWithin (O : Set InfiniteLattice.AmbientSpace) : [] ∈ separatedWithin O :=
  ⟨SeparatedTuples.SepTuple.nil.2, by simp⟩
def emptyList : separatedAll := SeparatedTuples.SepTuple.nil
def evalOrZero {A : Set FnList} (φ : A → ℝ) (X : FnList) : ℝ :=
  open Classical in if hX : X ∈ A then φ ⟨X, hX⟩ else 0
def subList {α : Type*} (xs : List α) (J : Finset (Fin xs.length)) : List α :=
  List.ofFn fun k : Fin J.card => xs.get (J.orderEmbOfFin rfl k)
theorem subList_mem_separatedN {xs : FnList} (hxs : IsSeparatedList xs)
    (J : Finset (Fin xs.length)) : subList xs J ∈ separatedN J.card := by
  refine ⟨List.length_ofFn, @fun g hg => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hg; exact hxs.1 _ (List.get_mem _ _)
  · rw [subList, List.pairwise_ofFn]
    exact @fun i j hij => List.pairwise_iff_get.1 hxs.2 _ _ ((J.orderEmbOfFin rfl).strictMono hij)
end Ambient
end YangMills.Construction.ReflectionPositivity.AxisMirror
