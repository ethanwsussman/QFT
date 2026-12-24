import YangMills.Continuum.Tests.SeparatedTuplesAsListsAndAsMaps
import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Continuum.Schwinger.TuplesIsometriesFreeSpaceAndMirrorOfFourSpace
import YangMills.Gibbs.NumberOfBlocksAndImagesOfPartitions
import YangMills.Gibbs.Reflection.SeparatedTuples
open YangMills.Construction.ReflectionPositivity.AxisMirror
noncomputable section
namespace YangMills.Construction.TestSpaces
variable {n : ℕ}
theorem ofFn_mem_ambientSeparatedN (X : SepTupleOfCard n) : (List.ofFn X.1 : Ambient.FnList) ∈ Ambient.separatedN n :=
  ⟨List.length_ofFn, TupleLists.isDisjointlySupported_ofFn X⟩
def sepTupleListEquiv (n : ℕ) :
    SepTupleOfCard n ≃ Ambient.separatedN n where
  toFun X := ⟨List.ofFn X.1, ofFn_mem_ambientSeparatedN X⟩
  invFun Y := ⟨fun i => Y.1.get (Fin.cast Y.2.1.symm i), by
    rcases Y with ⟨l, hl, h⟩; subst n
    exact TupleLists.get_mem_disjointSupportTuples ⟨l, h⟩⟩
  left_inv X := Subtype.ext (funext fun i =>
    (List.get_ofFn X.1 _).trans (congrArg X.1 (Fin.ext rfl)))
  right_inv Y := Subtype.ext (List.ext_get (by simpa using Y.2.1.symm) fun i h₁ h₂ => by simp)
def onAmbientLists (Φ : SepTupleOfCard n → ℝ) : Ambient.separatedN n → ℝ := fun Y => Φ ((sepTupleListEquiv n).symm Y)
def connFamilyOnTuples (S : EuclideanFunctionals.ConnFamily) : (m : ℕ) → 2 ≤ m → SepTupleOfCard m → ℝ :=
  fun m hm X => S.fn m hm (sepTupleListEquiv m X)
def centredOfConnFamily (S : EuclideanFunctionals.ConnFamily) (X : SepTuple) : ℝ := EuclideanFunctionals.centeredFn S
    ⟨(sepTupleListEquiv X.1 X.2).1, Ambient.separatedN_subset_separatedAll X.1 (sepTupleListEquiv X.1 X.2).2⟩
structure ConnectedTupleLaws : Prop where
  centred : ∀ (S : EuclideanFunctionals.ConnFamily) (Y : SepTuple),
    centredOfConnFamily S Y = centredOfCumulants (connFamilyOnTuples S) Y
  pair : ∀ (S : EuclideanFunctionals.ConnFamily) (X : SepTupleOfCard 2),
    centredOfConnFamily S ⟨2, X⟩ = connFamilyOnTuples S 2 le_rfl X
end YangMills.Construction.TestSpaces
