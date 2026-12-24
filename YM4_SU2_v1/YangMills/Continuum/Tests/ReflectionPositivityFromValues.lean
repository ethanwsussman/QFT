import YangMills.Continuum.Tests.AxiomsOfOsterwalderAndSchrader
import YangMills.Continuum.Tests.TransferToSchwartzTests
import YangMills.Gibbs.Reflection.LatticeScalarProducts
open scoped ComplexConjugate Classical

namespace YangMills.Construction.ReflectionPositivityFromValues
def IsFormPositive (σ : TestSpaces.SepTuple → ℝ) : Prop := ∀ F : ReflectionPositivity.TupleForm.PositiveSpan,
    (WightmanReconstruction.linearExtension σ
        (SeparatedTuples.formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1)).im = 0 ∧
      0 ≤ (WightmanReconstruction.linearExtension σ
        (SeparatedTuples.formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1)).re
def Statement : Prop := ∀ (σ : TestSpaces.SepTuple → ℝ) (S : ConfigSpace.FlatSequence),
    TestSpaces.IsSepFunctional σ → TestSpaces.IsSchwingerFamily σ S → IsFormPositive σ → ConfigSpace.IsOSPositive S
end YangMills.Construction.ReflectionPositivityFromValues

namespace YangMills.Construction.AdmissibleForm
open ConfigSpace
open SeparatedTuples (pushList)
theorem pushList_timeReflection {q : ℕ} (X : Fin q → (Fin 4 → ℝ) → ℝ) :
    pushList TimeAxis.timeReflection (List.ofFn X) = List.ofFn (Motions.reflectTuple X) := by
  rw [pushList, List.map_ofFn, ReflectionPositivity.LatticeScalarProduct.invMap_timeReflection]
  congr 1; funext i; simp only [Function.comp_apply, Motions.reflectTuple]
  rw [Motions.reflectFun_eq]; rfl
end YangMills.Construction.AdmissibleForm
namespace YangMills.Construction.WightmanReconstruction
open TestSpaces Motions
open TupleLists (ofList toList ofList_toList)
open SeparatedTuples (push pushList)
abbrev Tuple (n : ℕ) := Fin n → (Fin 4 → ℝ) → ℝ
variable {p q : ℕ} {X : Tuple p} {Y : Tuple q}
def Good {p : ℕ} (x : Tuple p) := x ∈ disjointSupportTuples upperHalfSpace p ∧ HasSmoothComponents upperHalfSpace x
def Good.list (hX : Good X) : SeparatedTuples.SepTuple :=
  toList ⟨p, X, fun i => ⟨(hX.1.1 i).1,(hX.1.1 i).2.1,Set.subset_univ _⟩, hX.1.2⟩

theorem Good.supported (hX : Good X) : hX.list ∈ smoothSupportedIn upperHalfSpace := by
  constructor <;> intro f hf <;> obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hf
  · exact (hX.2 i).2.2
  · exact hX.2 i

theorem Good.join (hX : Good X) (hY : Good Y) (Z : SepTupleOfCard (p+q)) (hZ : Z.1 = concatTuple (reflectTuple X) Y) :
    ofList (SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection hX.list) hY.list) = ⟨_,Z⟩ := by
  have hl : (toList ⟨_, Z⟩).1 = List.ofFn (reflectTuple X) ++ hY.list.1 :=
    (congrArg List.ofFn hZ).trans (List.ofFn_fin_append (reflectTuple X) Y)
  have h₂ := (toList ⟨_,Z⟩).2; rw [hl] at h₂
  have he : (push TimeAxis.timeReflection hX.list).1 = List.ofFn (reflectTuple X) := by
    have e : pushList TimeAxis.timeReflection hX.list.1 = List.ofFn (reflectTuple X) :=
      AdmissibleForm.pushList_timeReflection X
    have hd : SeparatedTuples.IsDisjointlySupported (pushList TimeAxis.timeReflection hX.list.1) :=
      e.symm ▸ ⟨fun f hf => h₂.1 f (List.mem_append_left _ hf), (List.pairwise_append.1 h₂.2).1⟩
    rwa [push,dif_pos hd]
  have hc : SeparatedTuples.SepTuple.Composable (push TimeAxis.timeReflection hX.list) hY.list :=
    fun f hf g hg => (List.pairwise_append.1 h₂.2).2.2 f (he ▸ hf) g hg
  have e : SeparatedTuples.SepTuple.juxt (push TimeAxis.timeReflection hX.list) hY.list =
      toList ⟨_,Z⟩ := Subtype.ext (by rw [SeparatedTuples.SepTuple.juxt_val hc, he, hl])
  rw [e,ofList_toList]

end YangMills.Construction.WightmanReconstruction
namespace YangMills.Construction.ReflectionPositivityFromValues
open ConfigSpace (FlatSequence zeroOfDegree)
open SeparatedTuples (SepTuple push pushSpan pushList formalMul basisVec supportedIn)
theorem evalAt_zero_fn {σ : TestSpaces.SepTuple → ℝ} {S : FlatSequence}
    (hS : TestSpaces.IsSchwingerFamily σ S) {n : ℕ} : S.evalAt (zeroOfDegree n) = 0 := by
  have hz : zeroOfDegree n ∈ TestSpaces.flatSchwartzSet n := (TestSpaces.Elementary.flatSubmodule n).zero_mem
  rw [S.evalAt_of_mem hz]
  cases n with
  | zero => exact hS.2 _
  | succ m => exact map_zero (hS.1 (m+1) (Nat.succ_pos _)).1.toLinearMap
-- Form
theorem sepTupleReflectionPositive_of_isFormPositive {σ : TestSpaces.SepTuple → ℝ}
    (h : IsFormPositive σ) : TestSpaces.SepTupleReflectionPositive σ := by
  intro I _ c X Z hX hZ; have hg (i) : WightmanReconstruction.Good (X i).2.1 := ⟨(X i).2.2,hX i⟩
  let L : I → SepTuple := fun i => (hg i).list
  have hL : ∀ i, L i ∈ supportedIn TimeAxis.upperHalfSpace := fun i => (hg i).supported.1
  let F : ReflectionPositivity.TupleForm.PositiveSpan := ⟨∑ ι, c ι • basisVec (L ι),
    Submodule.sum_mem _ fun ι _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨L ι, hL ι⟩, rfl⟩)⟩
  have hjuxt (i j : I) : TupleLists.ofList (SeparatedTuples.SepTuple.juxt
    (push TimeAxis.timeReflection (L i)) (L j)) = ⟨_, Z i j⟩ := (hg i).join (hg j) _ (hZ i j)
  suffices hF : WightmanReconstruction.linearExtension σ
      (formalMul (ReflectionPositivity.TupleForm.reflectConj F) F.1) =
      ∑ ι, ∑ ι', conj (c ι) * c ι' * (σ ⟨_, Z ι ι'⟩ : ℂ) by simpa only [hF] using h F
  have hr : ReflectionPositivity.TupleForm.reflectConj F =
      ∑ ι, conj (c ι) • basisVec (push TimeAxis.timeReflection (L ι)) := by
    change pushSpan TimeAxis.timeReflection (SeparatedTuples.conjugation (∑ ι, c ι • basisVec (L ι))) = _
    rw [SeparatedTuples.conjugation_sum, map_sum]; refine Finset.sum_congr rfl fun ι _ => ?_
    rw [map_smul, pushSpan, SeparatedTuples.linearExtend_basisVec]
  rw [hr]; change WightmanReconstruction.linearExtension σ (formalMul _ (∑ ι, c ι • basisVec (L ι))) = _
  rw [SeparatedTuples.formalMul_sum, map_sum]; refine Finset.sum_congr rfl fun ι _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun ι' _ => ?_
  rw [map_smul, WightmanReconstruction.linearExtension, SeparatedTuples.linearExtend_basisVec, hjuxt, smul_eq_mul]
open ConfigSpace
/-- The OS pairing only sees degrees in the two supports, also after translating
the right test. Both positivity and clustering use this finite sum. -/
theorem pairing_eq_sum {σ : TestSpaces.SepTuple → ℝ} {S : FlatSequence} (hSch : TestSpaces.IsSchwingerFamily σ S)
    {Φ Ψ : PosTimeSeq} (hΦ : Φ.IsFinitelySupported) (hΨ : Ψ.IsFinitelySupported) (g : (q : ℕ) → Config q → ℂ)
    (hg : ∀ q, (Ψ q).1 = zeroOfDegree q → g q = zeroOfDegree q) : S.reflectionPairing (fun i => (Φ i).1) g =
    ∑ i ∈ hΦ.toFinset, ∑ j ∈ hΨ.toFinset, S.evalAt (TestSpaces.tensorFun (Motions.reflectConj (Φ i).1) (g j)) := by
  rw [← Finset.sum_product', FlatSequence.reflectionPairing]
  refine finsum_eq_sum_of_support_subset _ ?_; rintro ⟨i,j⟩ h
  exact Finset.mem_product.mpr ⟨hΦ.mem_toFinset.mpr fun hi => h (by
    simp only [hi,ConditionDomains.flipConj_zeroOfDegree,ConditionDomains.tensorFn_zero_left,evalAt_zero_fn hSch]),
    hΨ.mem_toFinset.mpr fun hj => h (by
    simp only [hg j hj,ConditionDomains.tensorFn_zero_right,evalAt_zero_fn hSch])⟩

theorem statement_holds (hD : TestSpaces.TestSpaceFacts.Statement) : Statement := by
  intro σ S hσ hSch hF Φ hΦ; obtain ⟨k, c, hb⟩ := TestSpaces.bounds_of_schwinger_family hσ hSch
  have h := TestSpaces.SchwartzPassage.finite_positive hD hb (sepTupleReflectionPositive_of_isFormPositive hF)
    (fun q : ↥hΦ.toFinset => q.val) (fun q => (Φ q).1) (fun q => (Φ q).2)
  rw [pairing_eq_sum hSch hΦ hΦ _ (fun _ h => h)]; simpa only [← Finset.sum_coe_sort hΦ.toFinset] using! h
end YangMills.Construction.ReflectionPositivityFromValues
