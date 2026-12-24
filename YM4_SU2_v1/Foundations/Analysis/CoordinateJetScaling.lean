import Mathlib

namespace YangMills.Construction.CoordinateJetScaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k m : ℕ}

/-- An ordered coordinate jet. Different slots may test the same coordinate. -/
noncomputable def jet (f : (Fin k → ℝ) → E) (w : Fin m → Fin k) : E :=
  iteratedFDeriv ℝ m f 0 (fun j => Pi.single (w j) 1)

private theorem jet_diag_invertible (f : (Fin k → ℝ) → E) (w : Fin m → Fin k) (s : Fin k → ℝ)
    (hs : ∀ i, s i ≠ 0) : jet (fun t => f fun i => s i * t i) w = (∏ j, s (w j)) • jet f w := by
  let D : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.smulLeft (Units.mk0 (s i) (hs i))
  have hD (t i) : D t i = s i * t i := rfl
  have eq : (fun t => f fun i => s i * t i) = f ∘ D := funext fun t => congrArg f (funext fun i => (hD t i).symm)
  have hd : (fun j => D (Pi.single (w j) (1 : ℝ))) = fun j => s (w j) • (Pi.single (w j) (1 : ℝ) : Fin k → ℝ) := by
    funext j i; rw [hD]
    by_cases h : i = w j <;> simp [h]
  have hc := D.iteratedFDerivWithin_comp_right f (s := Set.univ) uniqueDiffOn_univ (x := 0) (Set.mem_univ _) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero] at hc
  unfold jet; rw [eq, hc]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
  rw [hd, ContinuousMultilinearMap.map_smul_univ]

/-- Doubling an ignored coordinate fixes the function but strictly rescales a jet
that tests it, even when several slots test the same coordinate. -/
theorem jet_eq_zero_of_update {f : (Fin k → ℝ) → E} (w : Fin m → Fin k) (a : Fin m)
    (h : ∀ t, f (Function.update t (w a) 0) = f t) : jet f w = 0 := by
  let r (i : Fin k) : ℝ := if i = w a then 2 else 1
  have hr (i) : 1 ≤ r i := by unfold r; split <;> norm_num
  have e : (fun t => f fun i => r i * t i) = f := funext fun t => by
    rw [← h (fun i => r i * t i), ← h t]; congr 1; funext i
    by_cases hi : i = w a <;> simp [r, hi]
  have he := jet_diag_invertible f w r fun i => ne_of_gt (zero_lt_one.trans_le (hr i)); rw [e] at he
  have hp : 1 < ∏ j, r (w j) := by
    simpa using Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun _ : Fin m => (1 : ℝ))
      (g := fun j => r (w j)) (fun _ _ => zero_lt_one) (fun j _ => hr _) ⟨a, Finset.mem_univ a, by norm_num [r]⟩
  by_contra hn; exact hp.ne (smul_left_injective ℝ hn ((one_smul ℝ _).trans he))

theorem fullJet_diag (f : (Fin k → ℝ) → E) (s : Fin k → ℝ) :
    jet (fun t => f fun i => s i * t i) id = (∏ i, s i) • jet f id := by
  by_cases hs : ∀ i, s i ≠ 0
  · exact jet_diag_invertible f id s hs
  push_neg at hs
  obtain ⟨i, hi⟩ := hs; rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_smul]
  refine jet_eq_zero_of_update (f := fun t => f fun j => s j * t j) id i fun t => ?_
  refine congrArg f (funext fun j => ?_)
  by_cases hj : j = i <;> simp [hj, hi]

/-- A full mixed derivative vanishes if the function ignores one coordinate. -/
theorem fullJet_eq_zero_of_update {f : (Fin k → ℝ) → E} (l : Fin k) (h : ∀ t, f (Function.update t l 0) = f t) :
    iteratedFDeriv ℝ k f 0 (fun i => Pi.single i 1) = 0 := jet_eq_zero_of_update id l h

theorem norm_apply_basis_le (D : (Fin k → ℝ) [×k]→L[ℝ] E) : ‖D (fun i => Pi.single i 1)‖ ≤ ‖D‖ := by
  simpa [Pi.norm_single] using D.le_opNorm (fun i => Pi.single i (1 : ℝ))

end YangMills.Construction.CoordinateJetScaling
