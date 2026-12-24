import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Continuum.Tests.ConnectedFunctionInversion
import YangMills.Continuum.Tests.TheRecursionOfTheConnectedFunctionsIsTriangular
namespace YangMills.Construction
open ReflectionPositivity.AxisMirror
namespace TestSpaces
open SetPartition
namespace TupleIdentities
variable {k n : ℕ}
theorem centredOfCumulants_pair (S : (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ)
    (X : SepTupleOfCard 2) : centredOfCumulants S ⟨2, X⟩ = S 2 le_rfl X := by
  simp only [centredOfCumulants, nonSingletonPartitions_two, Finset.sum_singleton,
    Finpartition.indiscrete_parts, Finset.prod_singleton]
  let eval (Y : SepTuple) := if h : 2 ≤ Y.1 then S Y.1 h Y.2 else 0
  change eval ⟨_, sepRestrict X Finset.univ⟩ = _
  rw [sepRestrict_univ]; simp only [eval, dif_pos (le_refl 2)]
theorem centredOfConnFamily_eq (S : EuclideanFunctionals.ConnFamily) (Y : SepTuple) :
    centredOfConnFamily S Y = centredOfCumulants (connFamilyOnTuples S) Y := by
  have key : ∀ (k : ℕ) (Y : Ambient.separatedN k), centredOfConnFamily S ⟨k, (sepTupleListEquiv k).symm Y⟩ =
        centredOfCumulants (connFamilyOnTuples S) ⟨k, (sepTupleListEquiv k).symm Y⟩ := by
    rintro k ⟨L, rfl, hL⟩; simp only [centredOfConnFamily, Equiv.apply_symm_apply]
    change ∑ π ∈ nonSingletonPartitions L.length, ∏ J ∈ π.parts,
      Ambient.ConnectedFamily.evalAt S J.card (Ambient.subList L J) = _
    unfold centredOfCumulants; refine Finset.sum_congr rfl fun π hπ => Finset.prod_congr rfl fun J hJ => ?_
    have h := (Finset.mem_filter.mp hπ).2 J hJ
    rw [Ambient.ConnectedFamily.evalAt_of_mem S h (Ambient.subList_mem_separatedN hL J), dif_pos h]
    exact congrArg _ (Subtype.ext rfl)
  obtain ⟨k, X⟩ := Y
  have h := key k (sepTupleListEquiv k X); rwa [Equiv.symm_apply_apply] at h
theorem evalOrZero_onAmbientLists (Φ : SepTupleOfCard n → ℝ) (X : SepTupleOfCard n) :
    Ambient.evalOrZero (onAmbientLists Φ) (List.ofFn X.1 : Ambient.FnList) = Φ X := by
  rw [Ambient.evalOrZero, dif_pos (ofFn_mem_ambientSeparatedN X)]
  exact congrArg Φ ((sepTupleListEquiv n).left_inv X)
theorem connectedTupleLaws : ConnectedTupleLaws where
  centred := centredOfConnFamily_eq
  pair S X := (centredOfConnFamily_eq S ⟨2, X⟩).trans (centredOfCumulants_pair _ X)
end TupleIdentities
end TestSpaces
end YangMills.Construction
