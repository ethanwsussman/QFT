import Mathlib.Analysis.Calculus.ContDiff.Convolution
import YangMills.Response.Schwinger.IsometriesAndTupleOperations
open Filter Topology MeasureTheory
open scoped ComplexConjugate Pointwise ENNReal
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.InsertionForm
open MotionMulRules (shiftFree shiftFn)
open Moments (momentAt)
open TensorComponents (IsComplexMultilinear)
theorem supp_eq_tsupport {𝕜 : Type*} [RCLike 𝕜] (f : R4 → 𝕜) : supp f = tsupport f := rfl
alias mem_C1c_iff := _root_.YangMills.Construction.EuclideanFunctionals.Moments.mem_C1c_iff_contDiff
def insertIdx (X Y : FnList) : Fin ((X.map timeFlip.actFn).length + 1 + Y.length) :=
  Fin.castAdd Y.length (Fin.natAdd (X.map timeFlip.actFn).length (0 : Fin 1))
theorem componentFn_insertIdx (X Y : FnList) (h : R4 → ℂ) : entryFn X Y h (insertIdx X Y) = h := by
  rw [entryFn, insertIdx, Fin.append_left, Fin.append_right]
theorem componentFn_of_ne (X Y : FnList) (h h' : R4 → ℂ) {l : Fin ((X.map timeFlip.actFn).length + 1 + Y.length)}
    (hl : l ≠ insertIdx X Y) : entryFn X Y h l = entryFn X Y h' l := by
  unfold entryFn
  induction l using Fin.addCases with
  | right j => simp only [Fin.append_right]
  | left i =>
    rw [Fin.append_left, Fin.append_left]
    induction i using Fin.addCases with
    | left k => simp only [Fin.append_left]
    | right k => exact False.elim (hl (by fin_cases k; rfl))
theorem componentFn_eq_update (X Y : FnList) (h h' : R4 → ℂ) :
    entryFn X Y h = Function.update (entryFn X Y h') (insertIdx X Y) h := funext fun l => by
  if hl : l = insertIdx X Y then ?pos else rw [Function.update_of_ne hl, componentFn_of_ne X Y h h' hl]
  · subst hl; simp [componentFn_insertIdx]
theorem disjoint_lowerHalf_timeSlab {c : ℝ} : Disjoint (lowerHalf (-c)) (timeSlab c) :=
  Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show x 3 < -c from h1) (abs_lt.mp (show |x 3| < c from h2)).1
theorem disjoint_timeSlab_upperHalf {c : ℝ} : Disjoint (timeSlab c) (upperOpenHalf c) :=
  Set.disjoint_left.2 fun x h1 h2 => lt_asymm (show c < x 3 from h2) (abs_lt.mp (show |x 3| < c from h1)).2
theorem disjoint_lowerHalf_upperHalf {c : ℝ} (hc : 0 < c) : Disjoint (lowerHalf (-c)) (upperOpenHalf c) :=
  Set.disjoint_left.2 fun x h1 h2 =>
    (not_lt_of_ge ((neg_nonpos.mpr hc.le).trans hc.le)) (lt_trans (show c < x 3 from h2) h1)
structure PairSpec (c : ℝ) (X Y : FnList) : Prop where
  flip_mem : X.map timeFlip.actFn ∈ sepIn (lowerHalf (-c))
  right_mem : Y ∈ sepIn (upperOpenHalf c)
open OrthogonalInvariance in
theorem complexFamily_componentFn {c : ℝ} {X Y : FnList} {h : R4 → ℂ}
    (hc : 0 < c) (t : PairSpec c X Y) (hh : IsSlabInsert c h) : ComplexComponents (entryFn X Y h) := by
  have suppIn {Z : FnList} {O : Set R4} (hz : Z ∈ sepIn O) (i) : supp (complexify Z i) ⊆ O :=
    (RealTuples.supp_ofReal _).subset.trans (hz.2 _ (List.get_mem Z i))
  have hs : (fun _ : Fin 1 => h) ∈ disjointComplexTuples 1 :=
    ⟨fun _ => hh.1, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine (mem_disjointComplexTuples_iff (h := entryFn X Y h) (by omega)).mp ?_
  refine append_mem_disjointComplexTuples (append_mem_disjointComplexTuples (complexify_mem t.flip_mem.1) hs
      (fun i _ => disjoint_lowerHalf_timeSlab.mono (suppIn t.flip_mem i) hh.2))
    (complexify_mem t.right_mem.1) (fun i j => ?_)
  induction i using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    exact (disjoint_lowerHalf_upperHalf hc).mono (suppIn t.flip_mem k) (suppIn t.right_mem j)
  | right k => rw [Fin.append_right]; exact disjoint_timeSlab_upperHalf.mono hh.2 (suppIn t.right_mem j)
theorem singleton_mem_sepIn {f : R4 → ℝ} (hf : f ∈ C1c ℝ) {O : Set R4} (hO : supp f ⊆ O) : [f] ∈ sepIn O := by
  refine ⟨⟨?_, List.pairwise_singleton _ _⟩, ?_⟩
  · simpa only [List.mem_singleton, forall_eq] using! hf
  · simpa only [List.mem_singleton, forall_eq] using hO
theorem pairSpec_of {c : ℝ} {X Y : FnList} (hX : X ∈ sepIn (upperOpenHalf c)) (hY : Y ∈ sepIn (upperOpenHalf c)) :
    PairSpec c X Y := by
  refine ⟨?_, hY⟩
  simpa only [upperOpenHalf, MotionProofs.timeFlip_image_above] using! MotionProofs.actList_mem_sepIn timeFlip hX
theorem flipConj_eval (F : FreeSep) : flipConj F = ∑ X ∈ F.support, conj (F X) • toFree (X.1.map timeFlip.actFn) := by
  conv_lhs => rw [← sum_toFree F]
  simp only [flipConj, MotionProofs.freeConj_sum, freeConj_smul, MotionProofs.freeConj_toFree,
    map_sum, map_smul, TupleRules.actFree_toFree, EuclidMotion.actList]
theorem singleComponent_ofRealFn (f : R4 → ℝ) : singleComponent (ofRealFn f) = toFree [f] := by
  have hr : ∀ _ : Fin 1, IsRealValued (ofRealFn f) := fun _ x => by simp [ofRealFn]
  rw [singleComponent, complexTuple_of_real _ hr]; simp [ofRealFn]
section Term
variable {c : ℝ} {X Y : FnList}
theorem momentAt_componentFn_linComb (hc : 0 < c) (t : PairSpec c X Y) {S : ConnFamily}
    (hlin : IsComplexMultilinear S) {h h' : R4 → ℂ} (hh : IsSlabInsert c h) (hh' : IsSlabInsert c h') (z z' : ℂ) :
    momentAt S (entryFn X Y (z • h + z' • h')) = z * momentAt S (entryFn X Y h) + z' * momentAt S (entryFn X Y h') := by
  have A2 : ComplexComponents (Function.update (entryFn X Y h) (insertIdx X Y) h') := by
    exact (componentFn_eq_update X Y h' h) ▸ complexFamily_componentFn hc t hh'
  have key := (hlin _ (insertIdx X Y) z z' (entryFn X Y h) h' (complexFamily_componentFn hc t hh) A2).2
  rwa [componentFn_insertIdx, ← componentFn_eq_update, ← componentFn_eq_update] at key

/-- Inserting a test between two real words is concatenation in the free space.
This identity is independent of the slab and of the functional. -/
theorem freeMul3_singleEntry (X Y : FnList) (h : R4 → ℂ) :
    freeMul3 (toFree (X.map timeFlip.actFn)) (singleComponent h) (toFree Y) = complexTuple (entryFn X Y h) := by
  rw [freeMul3, singleComponent, ← complexTuple_complexify (X.map timeFlip.actFn),
    ← complexTuple_complexify Y, TupleConcat.freeMul_complexTuple, TupleConcat.freeMul_complexTuple]
  rfl
end Term
section Expansion
variable {c : ℝ} {S : ConnFamily}
theorem insertion_eq_sum (F A : FreeSep) (h : R4 → ℂ) :
    insertion S F h A = ∑ X ∈ F.support, ∑ Y ∈ A.support, conj (F X) * A Y * termMoment S X.1 Y.1 h := by
  conv_lhs => rw [insertion, flipConj_eval F, ← sum_toFree A]
  simp only [freeMul3, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun κ _ => ?_
  rw [termMoment, momentAt, ← freeMul3_singleEntry, freeMul3]; ring
theorem linearInInsert (hlin : IsComplexMultilinear S) (hc : 0 < c) {F A : FreeSep}
    (hF : F ∈ finCombIn (upperOpenHalf c)) (hA : A ∈ finCombIn (upperOpenHalf c)) : LinearInInsert S c F A := by
  intro z z' h h' hh hh'; simp only [insertion_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X hX => Finset.sum_congr rfl fun Y hY => ?_
  have hp := pairSpec_of (mem_finCombIn_iff.mp hF X hX) (mem_finCombIn_iff.mp hA Y hY)
  rw [termMoment, termMoment, termMoment, momentAt_componentFn_linComb hc hp hlin hh hh' z z']; ring
end Expansion
theorem timeFlip_neg (x : R4) : timeFlip (-x) = -timeFlip x := by
  rw [timeFlip_apply, timeFlip_apply]; funext μ
  simp; ring
theorem shiftFn_neg_shiftFn (x : R4) (k : R4 → ℂ) :
    shiftFn (-x) (shiftFn x k) = k := funext fun y => by simp [shiftFn, EuclidMotion.actFn_transl]
open MotionMulRules (shiftFree_mem_above finCombIn_mono shiftFree_flipConj)
theorem translationCovariance {S : ConnFamily} (hinv : MomentSymmetry.MotionInvariant S) {c : ℝ}
    {F A : FreeSep} (hF : F ∈ finCombIn (upperOpenHalf c))
    (hA : A ∈ finCombIn (upperOpenHalf c)) : TranslationCovariance S c F A := by
  intro x d hle
  have up {G : FreeSep} (hg : G ∈ finCombIn (upperOpenHalf c))
      (y : R4) (hy : |y 3| = |x 3|) : shiftFree (-y) G ∈ finCombIn (upperOpenHalf d) := by
    refine finCombIn_mono (fun z hz => ?_) (shiftFree_mem_above (-y) c hg)
    change d < z 3; change c + (-y) 3 < z 3 at hz
    rw [Pi.neg_apply] at hz; linarith [le_abs_self (y 3)]
  refine ⟨up hF _ (by rw [(spatialProj_timeFlip x).2,abs_neg]), up hA x rfl, fun k => ?_⟩
  rw [insertion, freeMul3, ← (hinv _).1 (-x), TupleRules.actFree_freeMul,
    TupleRules.actFree_freeMul, shiftFree_flipConj, timeFlip_neg, singleComponent, TupleRules.actFree_complexTuple]
  simp only [shiftFn_neg_shiftFn]; rfl
/-- A single smooth test in the slab supplies a common support bound at the
insertion slot. The other slots stay fixed. -/
theorem coveringTest {Q : Set R4} {c : ℝ} (hQ : IsCompact Q) (hc : Q ⊆ timeSlab c) :
    ∃ f, IsSlabInsert c f ∧ Q ⊆ supp f := by
  have hopen : IsOpen (timeSlab c) := isOpen_lt (continuous_apply 3).abs continuous_const
  obtain ⟨K, hK, hQK, hKc⟩ := exists_compact_between hQ hopen hc
  obtain ⟨g, hg, hd, -⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := 1)
  have sub : tsupport g ⊆ K := closure_minimal (hg.subset.trans interior_subset) hK.isClosed
  have hm : g ∈ C1c ℝ := (mem_C1c_iff _).2 ⟨hd, hK.of_isClosed_subset (isClosed_tsupport _) sub⟩
  refine ⟨fun x => (g x : ℂ), ⟨RealTuples.ofReal_mem_C1c hm, ?_⟩, ?_⟩
  · rw [RealTuples.supp_ofReal, supp_eq_tsupport]; exact sub.trans hKc
  · rw [RealTuples.supp_ofReal, supp_eq_tsupport]; exact hQK.trans (hg.symm.subset.trans (subset_tsupport g))
end YangMills.Construction.EuclideanFunctionals.InsertionForm
