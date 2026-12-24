import YangMills.Continuum.Tests.TensorBoundsAndDensity
import YangMills.Gibbs.DerivativesAlongAListProof
noncomputable section
open scoped ContDiff ENNReal
open scoped Topology

namespace YangMills.Construction.ConfigSpace.SchwartzOps
variable {n : ℕ}
def unitVec (a : Fin n × Fin 4) : Config n := Pi.single a.1 (Pi.single a.2 1)
def indexList (α : MultiIndex n) : List (Fin n × Fin 4) :=
  (List.finRange n).flatMap fun i => (List.finRange 4).flatMap fun μ => List.replicate (α i μ) (i, μ)
theorem foldr_flatMap {A B C : Type*} (f : B → C → C) (l : List A) (t : A → List B) (c : C) :
    (l.flatMap t).foldr f c = l.foldr (fun a h => (t a).foldr f h) c := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.foldr_append, ih]
theorem foldr_replicate_iterate {B C : Type*} (f : B → C → C) (k : ℕ) (b : B) (c : C) :
    (List.replicate k b).foldr f c = (f b)^[k] c := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, Function.iterate_succ_apply', ih]
/-- Expand a multi-index once. The same list describes scalar and vector-valued tests. -/
theorem multiDeriv_eq_foldr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : MultiIndex n) (g : Config n → F) :
    TestSpaces.multiDeriv α g = (indexList α).foldr (fun a => TestSpaces.coordDeriv a.1 a.2) g := by
  simp only [indexList, foldr_flatMap, foldr_replicate_iterate]; rfl
theorem sum_map_finRange {m : ℕ} (f : Fin m → ℕ) : ((List.finRange m).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm
theorem length_indexList (α : MultiIndex n) : (indexList α).length = α.order := by
  simp only [indexList, List.length_flatMap, List.length_replicate, sum_map_finRange, MultiIndex.order]
theorem count_indexList (α : MultiIndex n) (a : Fin n × Fin 4) : (indexList α).count a = α a.1 a.2 := by
  obtain ⟨i, μ⟩ := a
  simp only [indexList, List.count_flatMap, Function.comp_def, sum_map_finRange, List.count_replicate]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ)]
  · simp
  · intro ν _ hν; simp [hν]
  · intro j _ hj; simp [hj]
theorem pi_single_eq_sum_unitVec (i : Fin n) (u : Fin 4 → ℝ) :
    (Pi.single i u : Config n) = ∑ ν, u ν • unitVec (i, ν) := funext fun j => funext fun μ => by
  if hj : j = i then ?pos else simp [unitVec, Finset.sum_apply, hj]
  · subst hj; simp [unitVec, Finset.sum_apply, Pi.single_apply]
theorem sum_coord_smul_unitVec (y : Config n) : ∑ b : Fin n × Fin 4, y b.1 b.2 • unitVec b = y := by
  rw [Fintype.sum_prod_type]; refine Eq.trans ?_ (Finset.univ_sum_single y)
  exact Finset.sum_congr rfl fun i _ => (pi_single_eq_sum_unitVec i (y i)).symm
end YangMills.Construction.ConfigSpace.SchwartzOps

namespace YangMills.Construction.TestSpaces.Elementary
theorem finite_setOf_idxOrder_le (n p : ℕ) : {α : MultiIdx4 n | idxOrder α ≤ p}.Finite := by
  refine (Set.finite_Iic (fun _ _ => p : MultiIdx4 n)).subset fun α hα i μ => ?_
  have h := List.count_le_length (l := ConfigSpace.SchwartzOps.indexList α) (a := (i, μ))
  rw [ConfigSpace.SchwartzOps.count_indexList, ConfigSpace.SchwartzOps.length_indexList] at h; exact h.trans hα
section Iterated
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def iterDeriv (L : List E) (g : E → F) : E → F := L.foldr (fun v h => fun x => lineDeriv ℝ h x v) g
end Iterated
section Coordinates
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
open ConfigSpace.SchwartzOps
def dirList (α : MultiIdx4 n) : List (PointTuple n) := (indexList α).map unitVec
theorem multiDeriv_eq_iterDeriv (α : MultiIdx4 n) (g : PointTuple n → F) :
    multiDeriv α g = iterDeriv (dirList α) g := by
  rw [multiDeriv_eq_foldr,iterDeriv,dirList,List.foldr_map]; rfl
theorem length_dirList (α : MultiIdx4 n) : (dirList α).length = idxOrder α :=
  (List.length_map ..).trans (length_indexList _)
end Coordinates
variable {n : ℕ}
section Derivatives
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
theorem multiDeriv_induction (R : (PointTuple n → F) → (PointTuple n → G) → Prop)
    (step : ∀ i μ h h', R h h' → R (coordDeriv i μ h) (coordDeriv i μ h')) (α : MultiIdx4 n)
    {g : PointTuple n → F} {g' : PointTuple n → G} (hg : R g g') : R (multiDeriv α g) (multiDeriv α g') := by
  rw [ConfigSpace.SchwartzOps.multiDeriv_eq_foldr, ConfigSpace.SchwartzOps.multiDeriv_eq_foldr]
  induction ConfigSpace.SchwartzOps.indexList α with
  | nil => exact hg
  | cons a l ih => exact step a.1 a.2 _ _ ih
theorem contDiff_coordDeriv (i : Fin n) (μ : Fin 4) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞
    (coordDeriv i μ g) := (IteratedDerivative.smooth_foldr_lineDeriv hg [ConfigSpace.SchwartzOps.unitVec (i, μ)]).1
theorem contDiff_multiDeriv (α : MultiIdx4 n) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (multiDeriv α g) := multiDeriv_induction (G := F) (fun h _ => ContDiff ℝ ∞ h)
    (fun i μ _ _ r => contDiff_coordDeriv i μ r) α (g' := g) hg
theorem multiDeriv_clm_comp (L : F →L[ℝ] G) {g : PointTuple n → F} (hg : ContDiff ℝ ∞ g)
    (α : MultiIdx4 n) : multiDeriv α (fun x => L (g x)) = fun x => L (multiDeriv α g x) := by
  refine (multiDeriv_induction (fun h h' => ContDiff ℝ ∞ h ∧ h' = fun x => L (h x)) ?_ α
    (g := g) (g' := fun x => L (g x)) ⟨hg, rfl⟩).2
  rintro i μ h _ ⟨hh, rfl⟩; refine ⟨contDiff_coordDeriv i μ hh, funext fun x => ?_⟩
  have hd := hh.differentiable (by simp) x
  unfold coordDeriv; rw [hd.lineDeriv_eq_fderiv]
  exact ((L.hasFDerivAt.comp x hd.hasFDerivAt).hasLineDerivAt _).lineDeriv
end Derivatives
theorem multiDeriv_linComb (c c' : ℂ) {φ φ' : PointTuple n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : ContDiff ℝ ∞ φ') (α : MultiIdx4 n) :
    multiDeriv α (linComb c φ c' φ') = fun x => c * multiDeriv α φ x + c' * multiDeriv α φ' x := by
  have hg : ContDiff ℝ ∞ (fun x => (φ x, φ' x)) := hφ.prodMk hφ'
  have h := multiDeriv_clm_comp (c • ContinuousLinearMap.fst ℝ ℂ ℂ + c' • ContinuousLinearMap.snd ℝ ℂ ℂ) hg α
  have h₁ : multiDeriv α φ = _ := multiDeriv_clm_comp (ContinuousLinearMap.fst ℝ ℂ ℂ) hg α
  have h₂ : multiDeriv α φ' = _ := multiDeriv_clm_comp (ContinuousLinearMap.snd ℝ ℂ ℂ) hg α; rw [h₁, h₂]
  change multiDeriv α (fun x => c * φ x + c' * φ' x) = _; simpa using h
end YangMills.Construction.TestSpaces.Elementary

namespace YangMills.Construction.ConfigSpace
namespace PartialCalculus
variable {n : ℕ}
def coordDir (c : Fin n × Fin 4) : Config n := Pi.single c.1 (Pi.single c.2 1)
def partialIn (c : Fin n × Fin 4) (g : Config n → ℂ) : Config n → ℂ := coordPartial c.1 c.2 g
theorem contDiff_partialIn {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g) (c : Fin n × Fin 4) :
    ContDiff ℝ ∞ (partialIn c g) := TestSpaces.Elementary.contDiff_coordDeriv c.1 c.2 hg
theorem partialIn_mul {f g : Config n → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : Fin n × Fin 4) :
    partialIn c (fun y => f y * g y) = (fun y => partialIn c f y * g y) + fun y => f y * partialIn c g y := by
  funext x; have h := hf.differentiable (by simp) x; have k := hg.differentiable (by simp) x
  change lineDeriv ℝ (f * g) x (coordDir c) = lineDeriv ℝ f x (coordDir c) * g x + f x * lineDeriv ℝ g x (coordDir c)
  rw [h.lineDeriv_eq_fderiv, k.lineDeriv_eq_fderiv, (h.mul k).lineDeriv_eq_fderiv, fderiv_mul h k]
  simp; ring
def derivAlong (l : List (Fin n × Fin 4)) (g : Config n → ℂ) : Config n → ℂ := l.foldr partialIn g
theorem derivAlong_cons (c : Fin n × Fin 4) (l : List (Fin n × Fin 4)) (g : Config n → ℂ) :
    derivAlong (c :: l) g = partialIn c (derivAlong l g) := rfl
theorem derivAlong_append (l l' : List (Fin n × Fin 4)) (g : Config n → ℂ) :
    derivAlong (l ++ l') g = derivAlong l (derivAlong l' g) := by simp [derivAlong, List.foldr_append]
theorem derivAlong_perm {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g) {l l' : List (Fin n × Fin 4)}
    (h : l.Perm l') : derivAlong l g = derivAlong l' g := by
  have e := IteratedDerivative.foldr_lineDeriv_perm hg (h.map coordDir)
  rwa [List.foldr_map,List.foldr_map] at e
abbrev coordList := @SchwartzOps.indexList n
theorem iteratedPartial_eq_derivAlong (α : MultiIndex n) (g : Config n → ℂ) :
    iteratedPartial α g = derivAlong (coordList α) g := SchwartzOps.multiDeriv_eq_foldr α g
def countIndex (l : List (Fin n × Fin 4)) : MultiIndex n := fun i μ => l.count (i, μ)
theorem length_coordList (α : MultiIndex n) : (coordList α).length = α.order := by apply SchwartzOps.length_indexList
theorem perm_coordList_countIndex (l : List (Fin n × Fin 4)) : l.Perm (coordList (countIndex l)) :=
  List.perm_iff_count.2 fun a => by rw [SchwartzOps.count_indexList, countIndex]
theorem order_countIndex (l : List (Fin n × Fin 4)) : (countIndex l).order = l.length := by
  rw [← length_coordList, (perm_coordList_countIndex l).length_eq]
theorem derivAlong_eq_iteratedPartial {g : Config n → ℂ} (hg : ContDiff ℝ ∞ g)
    (l : List (Fin n × Fin 4)) : derivAlong l g = iteratedPartial (countIndex l) g :=
  Eq.trans (derivAlong_perm hg (perm_coordList_countIndex l)) (iteratedPartial_eq_derivAlong _ _).symm
theorem derivAlong_add {g h : Config n → ℂ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (l : List (Fin n × Fin 4)) : derivAlong l (g + h) = derivAlong l g + derivAlong l h := by
  rw [derivAlong_eq_iteratedPartial (g := g + h) (hg.add hh),derivAlong_eq_iteratedPartial hg,derivAlong_eq_iteratedPartial hh]
  have e : g + h = TestSpaces.Elementary.linComb 1 g 1 h := funext fun x => by simp [TestSpaces.Elementary.linComb]
  rw [e]; simpa using! TestSpaces.Elementary.multiDeriv_linComb 1 1 hg hh (countIndex l)
theorem norm_derivAlong_mul_weighted_le {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a)
    (x : Config n) (L : List (Fin n × Fin 4)) : ∀ {f g : Config n → ℂ} (e₁ e₂ : ℕ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ l : List (Fin n × Fin 4), l.Sublist L → s ^ (l.length + e₁) * ‖derivAlong l f x‖ ≤ a) →
      (∀ l : List (Fin n × Fin 4), l.Sublist L → s ^ (l.length + e₂) * ‖derivAlong l g x‖ ≤ b) →
      s ^ (L.length + e₁ + e₂) * ‖derivAlong L (fun y => f y * g y) x‖ ≤ 2 ^ L.length * a * b := by
  induction L using List.reverseRecOn with
  | nil =>
    intro f g e₁ e₂ _ _ bf bg
    have h₁ := bf [] (List.Sublist.refl _); have h₂ := bg [] (List.Sublist.refl _)
    simp only [derivAlong, List.foldr_nil, List.length_nil, zero_add, norm_mul, pow_zero, one_mul] at h₁ h₂ ⊢
    rw [pow_add]
    calc s ^ e₁ * s ^ e₂ * (‖f x‖ * ‖g x‖) = (s ^ e₁ * ‖f x‖) * (s ^ e₂ * ‖g x‖) := by ring
      _ ≤ a * b := mul_le_mul h₁ h₂ (by positivity) ha
  | append_singleton L c ih =>
    intro f g e₁ e₂ hf hg bf bg
    have hf' := contDiff_partialIn hf c; have hg' := contDiff_partialIn hg c
    have hlen (l : List (Fin n × Fin 4)) : (l ++ [c]).length = l.length + 1 := by simp
    have shift (u : Config n → ℂ) (l : List (Fin n × Fin 4)) :
        derivAlong l (partialIn c u) = derivAlong (l ++ [c]) u := by
      rw [derivAlong_append]; rfl
    have b₁ := ih (e₁ + 1) e₂ hf' hg
      (fun l hl => by
        rw [shift, show l.length + (e₁ + 1) = (l ++ [c]).length + e₁ by rw [hlen]; omega]
        exact bf _ (hl.append_right _))
      (fun l hl => bg l (List.sublist_append_of_sublist_left hl))
    have b₂ := ih e₁ (e₂ + 1) hf hg' (fun l hl => bf l (List.sublist_append_of_sublist_left hl))
      (fun l hl => by
        rw [shift, show l.length + (e₂ + 1) = (l ++ [c]).length + e₂ by rw [hlen]; omega]
        exact bg _ (hl.append_right _))
    have hsplit : derivAlong (L ++ [c]) (fun y => f y * g y) = derivAlong L (fun y => partialIn c f y * g y) +
          derivAlong L (fun y => f y * partialIn c g y) := by
      rw [← shift, partialIn_mul hf hg, derivAlong_add (hf'.mul hg) (hf.mul hg')]
    rw [show L.length + (e₁ + 1) + e₂ = L.length + 1 + e₁ + e₂ by omega] at b₁
    rw [show L.length + e₁ + (e₂ + 1) = L.length + 1 + e₁ + e₂ by omega] at b₂
    rw [hsplit, hlen, Pi.add_apply, pow_succ]
    calc _ ≤ s ^ (L.length + 1 + e₁ + e₂) * (‖derivAlong L (fun y => partialIn c f y * g y) x‖ +
          ‖derivAlong L (fun y => f y * partialIn c g y) x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hs _)
      _ ≤ 2 ^ L.length * a * b + 2 ^ L.length * a * b := by simpa only [mul_add] using! add_le_add b₁ b₂
      _ = _ := by ring
end PartialCalculus
open PartialCalculus
variable {n : ℕ}
theorem iteratedPartial_add (α : MultiIndex n) (g h : Config n → ℂ) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    iteratedPartial α (g + h) = iteratedPartial α g + iteratedPartial α h := by
  simp only [iteratedPartial_eq_derivAlong]; exact derivAlong_add hg hh _
theorem iteratedPartial_smul (α : MultiIndex n) (c : ℂ) (g : Config n → ℂ)
    (hg : ContDiff ℝ ∞ g) : iteratedPartial α (c • g) = c • iteratedPartial α g := by
  have e : c • g = TestSpaces.Elementary.linComb c g 0 g := funext fun x => by simp [TestSpaces.Elementary.linComb]
  rw [e]; simpa using! TestSpaces.Elementary.multiDeriv_linComb c 0 hg hg α
theorem norm_iteratedPartial_mul_le : ∀ (l : ℕ) (A B : ℝ) (u v : Config n → ℂ) (x : Config n),
    ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → (∀ γ : MultiIndex n, γ.order ≤ l → ‖iteratedPartial γ u x‖ ≤ A) →
    (∀ γ : MultiIndex n, γ.order ≤ l → ‖iteratedPartial γ v x‖ ≤ B) → ∀ α : MultiIndex n, α.order ≤ l →
    ‖iteratedPartial α (fun y => u y * v y) x‖ ≤ 2 ^ l * A * B := by
  intro l a b χ φ x hχ hφ bχ bφ α hα
  have ha : 0 ≤ a := (norm_nonneg _).trans (bχ 0 (by simp [MultiIndex.order]))
  have hb : 0 ≤ b := (norm_nonneg _).trans (bφ 0 (by simp [MultiIndex.order]))
  have hL : (coordList α).length ≤ l := by rw [length_coordList]; exact hα
  have key := norm_derivAlong_mul_weighted_le (b := b) zero_le_one ha x (coordList α) 0 0 hχ hφ
    (fun s hs => by
      rw [one_pow, one_mul, derivAlong_eq_iteratedPartial hχ]
      exact bχ _ ((order_countIndex s).le.trans (hs.length_le.trans hL)))
    (fun s hs => by
      rw [one_pow, one_mul, derivAlong_eq_iteratedPartial hφ]
      exact bφ _ ((order_countIndex s).le.trans (hs.length_le.trans hL)))
  rw [one_pow, one_mul] at key; rw [iteratedPartial_eq_derivAlong]; refine key.trans ?_
  have hp : (2 : ℝ) ^ (coordList α).length ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hL
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp ha) hb
end YangMills.Construction.ConfigSpace
