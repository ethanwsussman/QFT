import YangMills.Minimizers.Defects.TreeGaugeOfAField

noncomputable section
open scoped Quaternion
namespace YangMills.Construction.BlockAverages.SignedPlaquette

variable {F : BlockFrame} {j : ℕ}

def loop (s t : PathStep) : List PathStep := [s, t, (s.1, !s.2), (t.1, !t.2)]

def offset (j : ℕ) (s : PathStep) : F.Site j := if s.2 then 0 else -unitStep j s.1

def ordered (x : F.Site j) (s t : PathStep) : F.Site j × Fin 4 × Fin 4 :=
  (x + offset j s + offset j t, min s.1 t.1, max s.1 t.1)

/-- Any quantity invariant under reversal and rotation of a square can be
evaluated at the lower corner, with both directions positive and sorted. -/
private theorem canonical {α : Type} (f : F.Site j → PathStep → PathStep → α) (swap : ∀ x s t, f x s t = f x t s)
    (turn : ∀ x s t, f x s t = f (x + stepDisplacement j s) t (s.1, !s.2)) (x : F.Site j) (s t : PathStep) :
    f x s t = f (ordered x s t).1 ((ordered x s t).2.1, true) ((ordered x s t).2.2, true) := by
  have first (x : F.Site j) (s t : PathStep) : f x s t = f (x + offset j s) (s.1, true) t := by
    obtain ⟨i, b⟩ := s
    cases b
    · exact (turn x (i, false) t).trans (swap _ _ _)
    · simp [offset]
  rw [first x s t, swap, first _ t, swap]
  unfold ordered; rcases le_total s.1 t.1 with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, swap]

private theorem opposite (s : PathStep) : stepDisplacement (F := F) j (s.1, !s.2) = -stepDisplacement j s := by
  rcases s with ⟨i, _ | _⟩ <;> simp [stepDisplacement]

theorem corners (x : F.Site j) (s t : PathStep) : plaquetteCorners (ordered x s t) =
    {x, x + stepDisplacement j s, x + stepDisplacement j t, x + stepDisplacement j s + stepDisplacement j t} := by
  symm
  apply canonical (fun x s t => ({x, x + stepDisplacement j s, x + stepDisplacement j t,
    x + stepDisplacement j s + stepDisplacement j t} : Finset (F.Site j)))
  · intro y a b; rw [add_right_comm y (stepDisplacement j a)]; ext
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro y a b
    rw [opposite, add_neg_cancel_right, add_right_comm _ (stepDisplacement j b) (-stepDisplacement j a),
      add_neg_cancel_right]
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

variable (X : F.GaugeField j) (x : F.Site j) (s t : PathStep)
theorem holonomy : pathHolonomy X x (loop s t) = linkValue X x s * linkValue X (x + stepDisplacement j s) t *
      (linkValue X (x + stepDisplacement j t) s)⁻¹ * (linkValue X x t)⁻¹ := by
  simp only [loop, pathHolonomy, mul_one, opposite]
  rw [add_right_comm x (stepDisplacement j s), add_neg_cancel_right,
    GaugeFixing.linkValue_reverse, GaugeFixing.linkValue_reverse]
  simp only [mul_assoc]

theorem defect : ‖(pathHolonomy X x (loop s t) : ℍ[ℝ]) - 1‖ = plaquetteDefect X (ordered x s t) := by
  apply canonical (fun x s t => ‖(pathHolonomy X x (loop s t) : ℍ[ℝ]) - 1‖)
  · intro y a b
    rw [show pathHolonomy X y (loop a b) = (pathHolonomy X y (loop b a))⁻¹ by
      rw [holonomy, holonomy]; group, norm_coe_inv_sub_one]
  · intro y a b; let u := linkValue X y a
    have h : pathHolonomy X y (loop a b) =
        u * pathHolonomy X (y + stepDisplacement j a) (loop b (a.1, !a.2)) * u⁻¹ := by
      rw [holonomy, holonomy, opposite, add_neg_cancel_right, add_right_comm y (stepDisplacement j a),
        GaugeFixing.linkValue_reverse, GaugeFixing.linkValue_reverse]
      unfold u; group
    rw [h, norm_coe_conj_sub_one]

end YangMills.Construction.BlockAverages.SignedPlaquette
end
