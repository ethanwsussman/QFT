import YangMills.Response.Schwinger.TuplesSpansAndActionsProof
import YangMills.Response.Correlations.MultilinearityShiftsAndMomentsOfJointCumulantsProof
import YangMills.Continuum.SpaceLengthAndBallsAtEveryRadius
open scoped Classical

open YangMills.Construction.ReflectionPositivity.AxisMirror
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals
namespace TensorComponents
open InvarianceComparison (blockTerm nonSingletonSum_congr centeredAt_eq_nonSingletonSum)

section Basics
variable {𝕜 : Type*} [RCLike 𝕜]
def SepFamily {n : ℕ} (f : Fin n → R4 → 𝕜) : Prop := (∀ i, ContDiff ℝ 1 (f i) ∧ HasCompactSupport (f i)) ∧
    Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))
theorem SepFamily.update_smul_add_smul {n : ℕ} {f : Fin n → R4 → 𝕜} {i : Fin n} {g : R4 → 𝕜} (hf : SepFamily f)
    (hg : SepFamily (Function.update f i g)) (a b : 𝕜) : SepFamily (Function.update f i (a • f i + b • g)) := by
  have hg' := hg.1 i; rw [Function.update_self] at hg'
  have sub : tsupport (a • f i + b • g) ⊆ tsupport (f i) ∪ tsupport g :=
    tsupport_binop_subset (fun x y => a • x + b • y) (by simp) (f i) g
  have disj (j) (hj : j ≠ i) : Disjoint (tsupport (a • f i + b • g)) (tsupport (f j)) := by
    have h := hg.2 hj.symm; simp only [Function.update_self, Function.update_of_ne hj] at h
    exact (Set.disjoint_union_left.2 ⟨hf.2 hj.symm, h⟩).mono_left sub
  refine ⟨fun j => ?_, @fun j k hjk => ?_⟩
  · by_cases hj : j = i
    · rw [hj, Function.update_self]
      exact ⟨((hf.1 i).1.const_smul a).add (hg'.1.const_smul b),
        ((hf.1 i).2.isCompact.union hg'.2).of_isClosed_subset (isClosed_tsupport _) sub⟩
    · rw [Function.update_of_ne hj]; exact hf.1 j
  · by_cases hj : j = i
    · subst j; simpa [hjk.symm] using disj k hjk.symm
    by_cases hk : k = i
    · subst k; simpa [hj] using (disj j hj).symm
    simpa [hj, hk] using hf.2 hjk
end Basics
theorem complexFamily_iff {n : ℕ} (h : Fin n → R4 → ℂ) : ComplexComponents h ↔ 1 ≤ n ∧ SepFamily h := by
  exact ⟨fun H => ⟨H.one_le, H.mem, H.disjoint⟩, fun H => ⟨H.1, H.2.1, H.2.2⟩⟩
theorem ofFn_mem_sepAll_iff {n : ℕ} (f : Fin n → R4 → ℝ) : List.ofFn f ∈ sepAll ↔ SepFamily f := by
  refine ⟨fun ⟨hmem, hpair⟩ => ?_, fun ⟨hmem, hpair⟩ => ?_⟩
  · refine ⟨fun i => hmem _ (List.mem_ofFn.2 ⟨i, rfl⟩), fun i j hij => ?_⟩
    have h := List.pairwise_ofFn.1 hpair
    exact (lt_or_gt_of_ne hij).elim (fun hlt => h hlt) (fun hgt => (h hgt).symm)
  · refine ⟨?_, List.pairwise_ofFn.2 fun i j hij => hpair hij.ne⟩; rintro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg; exact hmem i

theorem centeredAt_ofFn (S : ConnFamily) {n : ℕ} (f : Fin n → R4 → ℝ) (hf : SepFamily f) :
    centeredAt S (List.ofFn f) = ∑ π ∈ SetPartition.nonSingletonPartitions n, ∏ J ∈ π.parts, blockTerm S f J := by
  rw [centeredAt_eq_nonSingletonSum S ((ofFn_mem_sepAll_iff f).2 hf)]
  exact nonSingletonSum_congr S List.length_ofFn (List.ofFn f).get f (List.get_ofFn f)

theorem centeredAt_update_smul_add_smul (S : ConnFamily) {n : ℕ} {f : Fin n → R4 → ℝ}
    {g : R4 → ℝ} {i : Fin n} (hf : SepFamily f) (hg : SepFamily (Function.update f i g)) (a a' : ℝ) :
    centeredAt S (List.ofFn (Function.update f i (a • f i + a' • g))) = a * centeredAt S (List.ofFn f) +
        a' * centeredAt S (List.ofFn (Function.update f i g)) := by
  rw [centeredAt_ofFn S _ (hf.update_smul_add_smul hg a a'), centeredAt_ofFn S f hf,
    centeredAt_ofFn S _ hg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π hπ => ?_
  let κ (X : TestSpaces.SepTuple) := S.evalAt X.1 (List.ofFn X.2.1)
  have hκ (J) (hJ : J ∈ π.parts) :
      TestSpaces.IsMultilinearOnSep fun X : TestSpaces.SepTupleOfCard J.card => κ ⟨J.card, X⟩ := by
    have hcard := (Finset.mem_filter.mp hπ).2 J hJ
    simp only [κ, Ambient.ConnectedFamily.evalAt, dif_pos hcard]; exact S.fn_multilinear _ hcard
  let tuple (v : Fin n → R4 → ℝ) (h : SepFamily v) : TestSpaces.SepTupleOfCard n :=
    ⟨v, fun j => ⟨(h.1 j).1, (h.1 j).2, Set.subset_univ _⟩, h.2⟩
  exact TestSpaces.CumulantInversion.isMultilinearOnSep_blockProduct κ π hκ i a a'
    (tuple _ hf) (tuple _ hg) (tuple _ (hf.update_smul_add_smul hg a a'))
    (fun j hj => (Function.update_of_ne hj _ _).symm) (by simp [tuple]) (fun j hj => Function.update_of_ne hj _ _)
section Complexification
variable {n : ℕ}
def part (h : Fin n → R4 → ℂ) (ε : Fin n → Fin 2) (k : Fin n) : R4 → ℝ := reOrImPart (ε k) (h k)
theorem part_mem {h : Fin n → R4 → ℂ} (H : ComplexComponents h) (ε : Fin n → Fin 2) : SepFamily (part h ε) :=
  (ofFn_mem_sepAll_iff _).1 (TupleRules.reImParts_mem_sepIn (S := Set.univ) H (fun _ => Set.subset_univ _) ε).1

theorem centeredFnFree_toFree (S : ConnFamily) (X : FnList) : centeredFnFree S (toFree X) = (centeredAt S X : ℂ) := by
  by_cases hX : X ∈ sepAll
  · rw [show centeredAt S X = centeredFn S ⟨X, hX⟩ from dif_pos hX]; exact liftLin_toFree _ ⟨X, hX⟩
  · rw [show centeredAt S X = 0 from dif_neg hX]; simp only [toFree, dif_neg hX, map_zero, Complex.ofReal_zero]

theorem expandsOverReImParts (S : ConnFamily) : ExpandsOverReImParts S := by
  intro n h H; rw [complexTuple, map_sum]
  simp only [map_smul, smul_eq_mul]; refine Finset.sum_subset (Finset.filter_subset _ _) fun ε _ he => ?_
  have hm : ¬ ∀ l, IsRealValued (h l) → ε l = 0 := fun hε => he (Finset.mem_filter.2 ⟨Finset.mem_univ _, hε⟩)
  push Not at hm; obtain ⟨i, hi, hi'⟩ := hm
  have hz : part h ε i = 0 := by simp [part, reOrImPart, hi']; exact funext hi
  have hf := part_mem H ε
  have hu : Function.update (part h ε) i 0 = part h ε := hz ▸ Function.update_eq_self i _
  have hl := centeredAt_update_smul_add_smul S hf (g := 0) (i := i) (hu.symm ▸ hf) 0 0
  simp only [zero_smul, add_zero, hu, zero_mul] at hl
  change _ * centeredFnFree S (toFree (List.ofFn (part h ε))) = _
  rw [centeredFnFree_toFree, hl, Complex.ofReal_zero, mul_zero]

def atSlot (S : ConnFamily) (i : Fin n) (f : Fin n → R4 → ℝ) (u : R4 → ℝ) :=
  centeredAt S (List.ofFn (Function.update f i u))
theorem atSlot_lin (S : ConnFamily) (i : Fin n) (f : Fin n → R4 → ℝ) {u v : R4 → ℝ} (hu : SepFamily
    (Function.update f i u)) (hv : SepFamily (Function.update f i v)) (a b : ℝ) : SepFamily (Function.update f i
    (a • u + b • v)) ∧ atSlot S i f (a • u + b • v) = a * atSlot S i f u + b * atSlot S i f v := by
  have hv' : SepFamily (Function.update (Function.update f i u) i v) := by simpa
  simpa only [atSlot, Function.update_self, Function.update_idem] using
    And.intro (hu.update_smul_add_smul hv' a b) (centeredAt_update_smul_add_smul S hu hv' a b)

def pairValue (S : ConnFamily) (i : Fin n) (f : Fin n → R4 → ℝ) (u : R4 → ℂ) : ℂ :=
  atSlot S i f (fun x => (u x).re) + Complex.I * atSlot S i f (fun x => (u x).im)
def SlotOk (i : Fin n) (f : Fin n → R4 → ℝ) (u : R4 → ℂ) : Prop :=
  SepFamily (Function.update f i (fun x => (u x).re)) ∧ SepFamily (Function.update f i (fun x => (u x).im))
theorem pairValue_smul (S : ConnFamily) (i : Fin n) (f : Fin n → R4 → ℝ) {u : R4 → ℂ} (hu : SlotOk i f u) (a : ℂ) :
    SlotOk i f (a • u) ∧ pairValue S i f (a • u) = a * pairValue S i f u := by
  obtain ⟨hr, er⟩ := atSlot_lin S i f hu.1 hu.2 a.re (-a.im)
  obtain ⟨hi, ei⟩ := atSlot_lin S i f hu.2 hu.1 a.re a.im
  have e : (fun x => ((a • u) x).re) = a.re • (fun x => (u x).re) + (-a.im) • (fun x => (u x).im) := by
    ext x; simp [Complex.mul_re, sub_eq_add_neg]
  have e' : (fun x => ((a • u) x).im) = a.re • (fun x => (u x).im) + a.im • (fun x => (u x).re) := by
    ext x; simp [Complex.mul_im]
  unfold SlotOk pairValue; rw [e, e', er, ei]; refine ⟨⟨hr, hi⟩, ?_⟩
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem pairValue_lin (S : ConnFamily) (i : Fin n) (f : Fin n → R4 → ℝ)
    {u v : R4 → ℂ} (hu : SlotOk i f u) (hv : SlotOk i f v) (a b : ℂ) :
    pairValue S i f (a • u + b • v) = a * pairValue S i f u + b * pairValue S i f v := by
  obtain ⟨ha, ea⟩ := pairValue_smul S i f hu a
  obtain ⟨hb, eb⟩ := pairValue_smul S i f hv b
  have er := (atSlot_lin S i f ha.1 hb.1 1 1).2
  have ei := (atSlot_lin S i f ha.2 hb.2 1 1).2; simp only [one_smul, one_mul] at er ei
  rw [← ea, ← eb]
  simp only [pairValue, Pi.add_apply, Complex.add_re, Complex.add_im, ← Pi.add_def, er, ei, Complex.ofReal_add]
  ring

/-- Pair the two choices of sign at the varying entry. Each pair is the
ordinary complexification of a real linear function. -/
theorem isComplexMultilinear (S : ConnFamily) : IsComplexMultilinear S := by
  intro n i a b h g H Hg; have hh := (complexFamily_iff h).1 H
  have Hc : ComplexComponents (Function.update h i (a • h i + b • g)) :=
    (complexFamily_iff _).2 ⟨hh.1, hh.2.update_smul_add_smul ((complexFamily_iff _).1 Hg).2 a b⟩
  refine ⟨Hc.disjoint, ?_⟩
  let E := Equiv.funSplitAt i (Fin 2); let D := {j : Fin n // j ≠ i} → Fin 2
  let F (δ : D) := part h (E.symm (0,δ))
  let q (δ : D) := Complex.I ^ ∑ j ∈ Finset.univ.erase i, (E.symm (0,δ) j : ℕ)
  have split (u : R4 → ℂ) (Hu : ComplexComponents (Function.update h i u)) : (∀ δ : D, SlotOk i (F δ) u) ∧
      centeredFnFree S (complexTuple (Function.update h i u)) = ∑ δ : D, q δ * pairValue S i (F δ) u := by
    have he (δ : D) (c : Fin 2) : part (Function.update h i u) (E.symm (c,δ)) =
        Function.update (F δ) i (reOrImPart c u) := funext fun j => by
      by_cases hj : j = i
      · subst j; simp [part, E]
      · simp [part, F, E, hj]
    have hm (δ : D) (c : Fin 2) := he δ c ▸ part_mem Hu (E.symm (c,δ)); refine ⟨fun δ => ⟨hm δ 0, hm δ 1⟩, ?_⟩
    rw [expandsOverReImParts S _ _ Hu, ← Equiv.sum_comp E.symm, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have hterm (c : Fin 2) : (Complex.I ^ ∑ j, (E.symm (c,δ) j : ℕ)) *
          centeredFnFree S (toFree (List.ofFn (part (Function.update h i u) (E.symm (c,δ))))) =
        q δ * Complex.I ^ (c : ℕ) * (atSlot S i (F δ) (reOrImPart c u) : ℂ) := by
      have heq : ∑ j ∈ Finset.univ.erase i, (E.symm (c,δ) j : ℕ) = ∑ j ∈ Finset.univ.erase i, (E.symm (0,δ) j : ℕ) :=
        Finset.sum_congr rfl fun j hj => by simp [E, Finset.ne_of_mem_erase hj]
      rw [he, centeredFnFree_toFree, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), heq,
        show E.symm (c,δ) i = c by simp [E], add_comm, pow_add]
      rfl
    rw [Fin.sum_univ_two]
    exact (congrArg₂ (· + ·) (hterm 0) (hterm 1)).trans (by
      simp [pairValue, reOrImPart, mul_add, mul_assoc])
  have ho : ComplexComponents (Function.update h i (h i)) := by simpa
  obtain ⟨h₁, e₁⟩ := split _ ho; obtain ⟨h₂, e₂⟩ := split _ Hg
  rw [Function.update_eq_self] at e₁
  rw [(split _ Hc).2, e₁, e₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_; rw [pairValue_lin S i (F δ) (h₁ δ) (h₂ δ)]; ring
end Complexification
theorem momentMultilinearity : MomentMultilinearity := fun S => ⟨isComplexMultilinear S, expandsOverReImParts S⟩
end TensorComponents

namespace MomentSymmetry
open RealPlane TensorComponents
theorem reductionHolds (hC : TensorComponents.MomentMultilinearity) : ReductionHolds := by
  refine @fun m S σ => ⟨?_, σ.invariant⟩; intro n _ ς h hh
  have hE := (hC S).2
  have hh' : ComplexComponents (h ∘ ς) :=
    ⟨hh.one_le, fun l => hh.mem _, fun k l hkl => hh.disjoint (ς.injective.ne hkl)⟩
  rw [hE n _ hh', hE n h hh]; refine Fintype.sum_equiv (Equiv.arrowCongr ς (Equiv.refl _)) _ _ fun ε' => ?_
  have hsum : ∑ l, (Equiv.arrowCongr ς (Equiv.refl (Fin 2)) ε' l : ℕ) = ∑ l, (ε' l : ℕ) := by
    simpa [Equiv.arrowCongr] using Equiv.sum_comp ς.symm fun l => (ε' l : ℕ)
  have hparts : (fun l => reOrImPart (ε' l) ((h ∘ ς) l)) =
      (fun k => reOrImPart (Equiv.arrowCongr ς (Equiv.refl (Fin 2)) ε' k) (h k)) ∘ ς := funext fun l => by
    simp [Equiv.arrowCongr]
  rw [hsum, hparts, centeredFnFree_toFree, centeredFnFree_toFree]
  let ε := Equiv.arrowCongr ς (Equiv.refl (Fin 2)) ε'
  exact congrArg (fun z : ℝ => Complex.I ^ (∑ l, (ε' l : ℕ)) * (z : ℂ))
    (σ.symm n _ ((ofFn_mem_sepAll_iff _).2 (part_mem hh ε)) ς)
end MomentSymmetry
end YangMills.Construction.EuclideanFunctionals
end
