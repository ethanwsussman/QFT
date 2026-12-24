import YangMills.Continuum.Geometry.IteratedPartialCalculus
open scoped ContDiff ENNReal
noncomputable section
namespace YangMills.Construction.TestSpaces.TensorProductBounds
open ConfigSpace
variable {q q' : ℕ}
private theorem disjoint_indices (i : Fin q) (j : Fin q') : Fin.castAdd q' i ≠ Fin.natAdd q j := fun e =>
  absurd (congrArg Fin.val e) (by simp; omega)
theorem coordPartial_castAdd_tensorFun (i : Fin q) (μ : Fin 4) (f : Config q → ℂ) (f' : Config q' → ℂ) :
    coordPartial (Fin.castAdd q' i) μ (tensorFun f f') = tensorFun (coordPartial i μ f) f' := funext fun z => by
  have h (j : Fin q') := (disjoint_indices i j).symm
  unfold coordPartial lineDeriv tensorFun leftPart rightPart
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Fin.castAdd_inj, h, ite_false, smul_zero, add_zero]
  simp only [← Pi.single_apply]; exact deriv_mul_const_field _
theorem coordPartial_natAdd_tensorFun (i : Fin q') (μ : Fin 4) (f : Config q → ℂ) (f' : Config q' → ℂ) :
    coordPartial (Fin.natAdd q i) μ (tensorFun f f') = tensorFun f (coordPartial i μ f') := funext fun z => by
  unfold coordPartial lineDeriv tensorFun leftPart rightPart
  simp only [Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, Fin.natAdd_inj, disjoint_indices, ite_false, smul_zero, add_zero]
  simp only [← Pi.single_apply]; exact deriv_const_mul_field _
theorem finRange_add_eq_append (q q' : ℕ) :
    List.finRange (q + q') = (List.finRange q).map (Fin.castAdd q') ++ (List.finRange q').map (Fin.natAdd q) := by
  simp only [List.finRange, List.ofFn_add, List.map_ofFn]; rfl
theorem weight_le_mul (k : ℕ) (z : Config (q + q')) : (1 + euclidNorm z ^ 2) ^ ((k : ℝ) / 2) ≤
    (1 + euclidNorm (leftPart z) ^ 2) ^ ((k : ℝ) / 2) * (1 + euclidNorm (rightPart z) ^ 2) ^ ((k : ℝ) / 2) := by
  have hx : 0 ≤ euclidNorm (leftPart z) ^ 2 := sq_nonneg _
  have hy : 0 ≤ euclidNorm (rightPart z) ^ 2 := sq_nonneg _
  have he : euclidNorm z ^ 2 = euclidNorm (leftPart z) ^ 2 + euclidNorm (rightPart z) ^ 2 := by
    simp only [euclidNorm_sq_eq_sum_sq, Fin.sum_univ_add, leftPart, rightPart]
  rw [← Real.mul_rpow (by positivity) (by positivity), he]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [mul_nonneg hx hy]) (by positivity)
theorem contDiff_tensorFun {φ : Config q → ℂ} {ψ : Config q' → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (tensorFun φ ψ) := by
  have h1 : ContDiff ℝ ∞ (leftPart : Config (q + q') → Config q) :=
    contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) (Fin.castAdd q' i)
  suffices h2 : ContDiff ℝ ∞ (rightPart : Config (q + q') → Config q') from (hφ.comp h1).mul (hψ.comp h2)
  · exact contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => (Fin 4 → ℝ)) (Fin.natAdd q i)
def leftIdx (γ : MultiIdx4 (q + q')) : MultiIdx4 q := fun i => γ (Fin.castAdd q' i)
def rightIdx (γ : MultiIdx4 (q + q')) : MultiIdx4 q' := fun j => γ (Fin.natAdd q j)
/-- Lifting one factor commutes with any list of derivatives in its own slots. -/
theorem derivative_in_slots {m n : ℕ} (e : Fin m → Fin n)
    (A : (PointTuple m → ℂ) → (PointTuple n → ℂ)) (h : ∀ i μ f, coordDeriv (e i) μ (A f) = A (coordDeriv i μ f))
    (γ : MultiIdx4 n) (f : PointTuple m → ℂ) : ((List.finRange m).map e).foldr (fun i u => (List.finRange 4).foldr
      (fun μ v => (coordDeriv i μ)^[γ i μ] v) u) (A f) = A (multiDeriv (γ ∘ e) f) := by
  rw [List.foldr_map, multiDeriv]; apply List.foldr_hom A; intro i u
  apply List.foldr_hom A; intro μ v
  have hs : Function.Semiconj A (coordDeriv i μ) (coordDeriv (e i) μ) := fun w => (h i μ w).symm
  exact (hs.iterate_right (γ (e i) μ) v).symm
theorem multiDeriv_tensorFun (γ : MultiIdx4 (q + q')) (f : PointTuple q → ℂ) (g : PointTuple q' → ℂ) :
    multiDeriv γ (tensorFun f g) = tensorFun (multiDeriv (leftIdx γ) f) (multiDeriv (rightIdx γ) g) := by
  have right := derivative_in_slots (Fin.natAdd q) (tensorFun f)
    (fun i μ u => coordPartial_natAdd_tensorFun i μ f u) γ g
  rw [multiDeriv, finRange_add_eq_append, List.foldr_append, right]
  exact derivative_in_slots (Fin.castAdd q') (fun u => tensorFun u (multiDeriv (rightIdx γ) g))
    (fun i μ u => coordPartial_castAdd_tensorFun i μ u (multiDeriv (rightIdx γ) g)) γ f
theorem weightedSeminorm_tensorFun_le (k : ℕ) (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ) :
    weightedSeminorm k (tensorFun φ ψ) ≤ weightedSeminorm k φ * weightedSeminorm k ψ := by
  refine iSup_le fun z => iSup_le fun γ => iSup_le fun h => ?_
  have ho : idxOrder γ = idxOrder (leftIdx γ) + idxOrder (rightIdx γ) := by
    simp only [idxOrder, leftIdx, rightIdx, Fin.sum_univ_add]
  rw [ho] at h
  refine le_trans ?_ (mul_le_mul' (Elementary.weightedTerm_le_seminorm k φ (leftPart z) (leftIdx γ) (by omega))
    (Elementary.weightedTerm_le_seminorm k ψ (rightPart z) (rightIdx γ) (by omega)))
  rw [multiDeriv_tensorFun, tensorFun, norm_mul, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_mul_mul_comm]; exact mul_le_mul_of_nonneg_right (weight_le_mul k z) (by positivity)
theorem tensorSeminormBounds_holds : TestSpaceFacts.TensorProductBound ∧ TestSpaceFacts.FlatTensorProduct := by
  refine ⟨fun q q' k => weightedSeminorm_tensorFun_le k, @fun q q' φ hφ ψ hψ hf hg => ?_⟩
  refine ⟨⟨contDiff_tensorFun hφ.1 hψ.1, fun k hk =>
    lt_of_le_of_lt (weightedSeminorm_tensorFun_le k φ ψ) (ENNReal.mul_lt_top (hφ.2 k hk) (hψ.2 k hk))⟩,
    fun α z hz => ?_⟩
  rw [multiDeriv_tensorFun, tensorFun, mul_eq_zero]
  by_cases hx : leftPart z ∈ negativeTimeLocus q
  · by_cases hy : rightPart z ∈ positiveTimeLocus q'
    · exfalso; refine hz (show Function.Injective z from ?_)
      rw [← Fin.append_castAdd_natAdd (m := q) (n := q') (f := z)]
      refine Fin.append_injective_iff.2 ⟨hx.1, hy.1, fun i j e => ?_⟩
      exact ((neg_pos.mp (hx.2 i)).trans (hy.2 j)).ne (congrFun e 3)
    · exact Or.inr ((hg.2.2 _ hy).2.2 (rightIdx α))
  · exact Or.inl ((hf.2.2 _ hx).2.2 (leftIdx α))
end YangMills.Construction.TestSpaces.TensorProductBounds
end
