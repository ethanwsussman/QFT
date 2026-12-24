import Mathlib

open scoped Classical

namespace YangMills.Construction.PlaquetteIncidence

theorem sum_comp_le_card_mul_sum {α β ι : Type} [Fintype ι] (P : Finset α) (B : Finset β) (f : α → β) (g : β → ℝ)
    (hg : ∀ b, 0 ≤ g b) (hm : ∀ p ∈ P, f p ∈ B) (r : α → ι)
    (hr : ∀ p ∈ P, ∀ q ∈ P, f p = f q → r p = r q → p = q) : ∑ p ∈ P, g (f p) ≤ Fintype.card ι * ∑ b ∈ B, g b := by
  let pair (p : α) := (f p, r p)
  have hi : Set.InjOn pair P := fun p hp q hq e => hr p hp q hq (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hm' : P.image pair ⊆ B ×ˢ Finset.univ := by
    rintro _ hz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_product.2 ⟨hm p hp, Finset.mem_univ _⟩
  calc
    _ = ∑ z ∈ P.image pair, g z.1 := (Finset.sum_image (f := fun z : β × ι => g z.1) hi).symm
    _ ≤ ∑ z ∈ B ×ˢ (Finset.univ : Finset ι), g z.1 := Finset.sum_le_sum_of_subset_of_nonneg hm' fun z _ _ => hg z.1
    _ = _ := by simp [Finset.sum_product, Finset.mul_sum]

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
variable (step : ι → X) (Q : Finset (X × ι × ι)) (B : Finset (X × ι))

def edgeSum (g : X × ι → ℝ) (p : X × ι × ι) : ℝ :=
  g (p.1, p.2.1) + g (p.1 + step p.2.1, p.2.2) + g (p.1 + step p.2.2, p.2.1) + g (p.1, p.2.2)

def edgesIn (p : X × ι × ι) : Prop :=
  (p.1, p.2.1) ∈ B ∧ (p.1 + step p.2.1, p.2.2) ∈ B ∧ (p.1 + step p.2.2, p.2.1) ∈ B ∧ (p.1, p.2.2) ∈ B

/-- At either end of the plaquette, each bond occurs at most once per transverse direction. -/
theorem sum_ordered_side_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b)
    (hord : ∀ p ∈ Q, p.2.1 < p.2.2) (hmem : ∀ p ∈ Q, edgesIn step B p) (far : Bool) :
    ∑ p ∈ Q, (g (if far then p.1 + step p.2.2 else p.1, p.2.1) +
      g (if far then p.1 + step p.2.1 else p.1, p.2.2)) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
  let P := (Q) ×ˢ (Finset.univ : Finset Bool)
  let T := ((B) ×ˢ (Finset.univ : Finset (ι))).filter fun z => z.1.2 ≠ z.2
  let inc (far : Bool) (s : (X × ι × ι) × Bool) : (X × ι) × ι :=
    let d := if s.2 then s.1.2.1 else s.1.2.2
    let t := if s.2 then s.1.2.2 else s.1.2.1
    ((if far then s.1.1 + step t else s.1.1, d), t)
  have hcount : ∑ z ∈ T, g z.1 = ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
    rw [Finset.mul_sum]; simp only [T, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun t : ι => b.2 ≠ t) = Finset.univ.erase b.2 := by ext t; simp [ne_comm]
    simp [hfilter]
  have hside (far : Bool) : ∑ s ∈ P, g (inc far s).1 ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
    let decode (z : (X × ι) × ι) : (X × ι × ι) × Bool :=
      ((if far then z.1.1 - step z.2 else z.1.1, min z.1.2 z.2, max z.1.2 z.2), decide (z.1.2 < z.2))
    have hleft : ∀ s ∈ P, decode (inc far s) = s := by
      rintro ⟨⟨x, μ, ν⟩, k⟩ hs; have h : μ < ν := hord _ (Finset.mem_product.1 hs).1
      cases far <;> cases k <;> simp [inc, decode, h, h.not_gt, min_eq_left h.le, min_eq_right h.le,
        max_eq_left h.le, max_eq_right h.le]
    have hi : Set.InjOn (inc far) P := fun s hs t ht he =>
      (hleft s hs).symm.trans ((congrArg decode he).trans (hleft t ht))
    rw [← hcount, ← Finset.sum_image (f := fun z : (X × ι) × ι => g z.1) hi]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hg z.1
    rintro z hz; obtain ⟨⟨⟨x, μ, ν⟩, k⟩, hs, rfl⟩ := Finset.mem_image.1 hz
    have hq := (Finset.mem_product.1 hs).1; have h : μ < ν := hord _ hq
    obtain ⟨e₁,e₂,e₃,e₄⟩ := hmem _ hq
    cases far <;> cases k <;> simp [T, inc, h.ne, h.ne', e₁,e₂,e₃,e₄]
  simpa only [P, Finset.sum_product, Fintype.sum_bool, inc, Bool.false_eq_true, if_false, if_true] using hside far

/-- With one orientation per coordinate plane, a bond has two incident plaquettes per transverse direction. -/
theorem sum_ordered_edges_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b) (hord : ∀ p ∈ Q, p.2.1 < p.2.2) (hmem : ∀ p ∈ Q,
    edgesIn step B p) : ∑ p ∈ Q, edgeSum step g p ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
  have hside := sum_ordered_side_le step Q B g hg hord hmem
  have h := add_le_add (hside false) (hside true); simp only [Bool.false_eq_true, if_false, if_true] at h
  simp only [edgeSum, Finset.sum_add_distrib] at h ⊢; linarith

/-- Including both orientations counts each geometric plaquette twice. -/
theorem sum_oriented_edges_le (g : X × ι → ℝ) (hg : ∀ b, 0 ≤ g b) (hdist : ∀ p ∈ Q, p.2.1 ≠ p.2.2) (hmem : ∀ p ∈ Q,
    edgesIn step B p) : ∑ p ∈ Q, edgeSum step g p ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b := by
  let asc (p : X × ι × ι) := p.2.1 < p.2.2
  have hf := sum_ordered_edges_le step (Q.filter asc) B g hg
    (fun _ h => (Finset.mem_filter.1 h).2) (fun p h => hmem p (Finset.mem_filter.1 h).1)
  have hdesc (p : X × ι × ι) (hp : p ∈ Q.filter (fun p => ¬asc p)) : p.2.2 < p.2.1 :=
    lt_of_le_of_ne (le_of_not_gt (Finset.mem_filter.1 hp).2) (hdist p (Finset.mem_filter.1 hp).1).symm
  have hr := sum_ordered_edges_le (ι := OrderDual ι) step (Q.filter (fun p => ¬asc p)) B g hg hdesc
    (fun p h => hmem p (Finset.mem_filter.1 h).1)
  change (∑ p ∈ Q.filter (fun p => ¬asc p), edgeSum step g p) ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * ∑ b ∈ B, g b at hr
  rw [← Finset.sum_filter_add_sum_filter_not Q asc]; linarith

end YangMills.Construction.PlaquetteIncidence
