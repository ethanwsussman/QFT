import Mathlib
namespace YangMills.Construction.ColdStepAtMirrorFrames.SymmetricSystemGreenDecay
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem isUnit_det_of_coercive (M : Matrix ι ι ℝ) {lam : ℝ} (hl : 0 < lam)
    (hc : ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ ∑ i, x i * M.mulVec x i) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0; obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hc v; simp only [hMv, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  have hs : ∑ i, v i ^ 2 ≤ 0 := by by_contra hcon; linarith [(mul_pos hl (not_le.mp hcon) : 0 < lam * ∑ i, v i ^ 2)]
  apply hv; funext i
  suffices h2 : v i ^ 2 ≤ ∑ j, v j ^ 2 by simpa using (le_antisymm (h2.trans hs) (sq_nonneg _) : v i ^ 2 = 0)
  · exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
theorem abs_dotProduct_inv_mulVec_le (H : Matrix ι ι ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hfloor : ∀ v : ι → ℝ, lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ H.mulVec v) (l l' : ι → ℝ) :
    |l ⬝ᵥ H⁻¹.mulVec l'| ≤ lam⁻¹ * (∑ b, |l b|) * ∑ b, |l' b| := by
  obtain ⟨w, hw⟩ : ∃ w, w = H⁻¹.mulVec l' := ⟨_, rfl⟩; rw [← hw]
  have hHw : H.mulVec w = l' := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_of_coercive H hlam hfloor), Matrix.one_mulVec]
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (∑ b, w b ^ 2) := ⟨_, rfl⟩; have hS0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
  have hSS : S ^ 2 = ∑ b, w b ^ 2 := hS.symm ▸ Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hwS (b) : |w b| ≤ S := by
    rw [hS]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun b => w b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b))
  have hdot (m : ι → ℝ) : |m ⬝ᵥ w| ≤ (∑ b, |m b|) * S := by
    unfold dotProduct
    calc |∑ b, m b * w b| ≤ ∑ b, |m b * w b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, |m b| * S := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hwS b) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_mul]
  have hfl := hHw ▸ hfloor w; have hA : 0 ≤ ∑ b, |l' b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : lam * S ^ 2 ≤ (∑ b, |l' b|) * S := by
    rw [hSS]
    calc lam * ∑ b, w b ^ 2 ≤ w ⬝ᵥ l' := hfl
      _ = l' ⬝ᵥ w := dotProduct_comm _ _
      _ ≤ |l' ⬝ᵥ w| := le_abs_self _
      _ ≤ _ := hdot l'
  have h2 : lam * S ≤ ∑ b, |l' b| := by
    rcases hS0.eq_or_lt with h | h
    · rwa [← h, mul_zero]
    · exact le_of_mul_le_mul_right (show (lam * S) * S ≤ (∑ b, |l' b|) * S by nlinarith) h
  have h3 : S ≤ lam⁻¹ * ∑ b, |l' b| := by rw [inv_mul_eq_div, le_div_iff₀ hlam]; linarith
  calc |l ⬝ᵥ w| ≤ (∑ b, |l b|) * S := hdot l
    _ ≤ (∑ b, |l b|) * (lam⁻¹ * ∑ b, |l' b|) :=
      mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ = _ := by ring
end YangMills.Construction.ColdStepAtMirrorFrames.SymmetricSystemGreenDecay
