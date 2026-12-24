import YangMills.Continuum.Symmetry.ApertureTimeGapsAndComplexAnalysisInThePlane
import YangMills.Foundations.Analysis.EuclideanNormsConesAndSummableFamilies

namespace YangMills.Construction.EuclideanFunctionals.RealTuples
theorem supp_ofReal (f : R4 → ℝ) : supp (fun x => (f x : ℂ)) = supp f := by
  unfold supp tsupport; congr 1
  ext x; simp [Function.mem_support]
theorem ofReal_mem_C1c {f : R4 → ℝ} (hf : f ∈ C1c ℝ) : (fun x => (f x : ℂ)) ∈ C1c ℂ := by
  exact ⟨Complex.ofRealCLM.contDiff.comp hf.1, hf.2.comp_left Complex.ofReal_zero⟩
end YangMills.Construction.EuclideanFunctionals.RealTuples

namespace YangMills.Construction.EuclideanFunctionals
noncomputable def disjointComplexTuples (n : ℕ) : Set (Fin n → R4 → ℂ) :=
  {h | (∀ l, h l ∈ C1c ℂ) ∧ Pairwise fun k l => Disjoint (supp (h k)) (supp (h l))}
theorem mem_disjointComplexTuples_iff {n : ℕ} (hn : 1 ≤ n) (h : Fin n → R4 → ℂ) :
    h ∈ disjointComplexTuples n ↔ ComplexComponents h := ⟨fun hh => ⟨hn, hh.1, hh.2⟩, fun hh => ⟨hh.mem, hh.disjoint⟩⟩
noncomputable def complexify (X : FnList) : Fin X.length → R4 → ℂ := fun l x => (X.get l x : ℂ)
theorem complexify_mem {X : FnList} (hX : X ∈ sepAll) : complexify X ∈ disjointComplexTuples X.length := by
  have hs := isSeparatedList_of_mem_sepAll hX
  refine ⟨fun l => RealTuples.ofReal_mem_C1c (hs.1 _ (List.get_mem X l)), fun k l hkl => ?_⟩
  have e (i) : supp (complexify X i) = supp (X.get i) := RealTuples.supp_ofReal _
  show Disjoint (supp (complexify X k)) (supp (complexify X l)); rw [e, e]
  exact (lt_or_gt_of_ne hkl).elim (fun h => List.pairwise_iff_get.1 hs.2 k l h)
    (fun h => (List.pairwise_iff_get.1 hs.2 l k h).symm)
theorem complexTuple_complexify (X : FnList) : complexTuple (complexify X) = toFree X := by
  have hreal : ∀ l, IsRealValued (complexify X l) := fun l x => by simp [complexify]
  rw [complexTuple_of_real _ hreal]; congr 1
  refine List.ext_get (by simp) fun i h₁ h₂ => ?_; funext x; simp [complexify]
namespace OrthogonalInvariance
theorem append_mem_disjointComplexTuples {n n' : ℕ} {h : Fin n → R4 → ℂ} {h' : Fin n' → R4 → ℂ}
    (hh : h ∈ disjointComplexTuples n) (hh' : h' ∈ disjointComplexTuples n')
    (hd : ∀ l k, Disjoint (supp (h l)) (supp (h' k))) : Fin.append h h' ∈ disjointComplexTuples (n + n') := by
  refine ⟨fun i => ?_, TestSpaces.Elementary.disjoint_append (f := h) (g := h') supp hh.2 hh'.2 hd⟩
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hh.1 l
  | right k => rw [Fin.append_right]; exact hh'.1 k
end OrthogonalInvariance
end YangMills.Construction.EuclideanFunctionals
