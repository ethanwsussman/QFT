import YangMills.Continuum.Tests.OperationsOnTestFunctionsProof
import YangMills.Continuum.Tests.TensorBumps
open scoped ContDiff ENNReal
namespace YangMills.Construction.TestSpaces.SchwartzTruncation
variable {n : ℕ}
noncomputable def toEuclidean (x : PointTuple n) : EuclideanSpace ℝ (Fin n × Fin 4) := WithLp.toLp 2 fun p => x p.1 p.2
theorem norm_toEuclidean (x : PointTuple n) : ‖toEuclidean x‖ = tupleNorm x := by
  simp [toEuclidean, EuclideanSpace.norm_eq, tupleNorm, Fintype.sum_prod_type]
theorem tupleNorm_add_le (x y : PointTuple n) : tupleNorm (x + y) ≤ tupleNorm x + tupleNorm y := by
  rw [← norm_toEuclidean, ← norm_toEuclidean, ← norm_toEuclidean]
  exact norm_add_le (toEuclidean x) (toEuclidean y)
theorem continuous_tupleNorm : Continuous (tupleNorm : PointTuple n → ℝ) := by unfold tupleNorm; fun_prop
end YangMills.Construction.TestSpaces.SchwartzTruncation

namespace YangMills.Construction.ConfigSpace
variable {n : ℕ}
noncomputable def segmentSet (y x : Config n) : Set (Config n) :=
  {w | ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ w = y + s • (x - y)}
end YangMills.Construction.ConfigSpace
namespace YangMills.Construction.ConfigSpace.TaylorNearDiagonal
variable {n : ℕ}
open PartialCalculus
theorem derivAlong_iteratedPartial {f : Config n → ℂ} (hf : ContDiff ℝ ∞ f) (β : MultiIndex n)
    (l : List (Fin n × Fin 4)) : derivAlong l (iteratedPartial β f) = iteratedPartial (β + countIndex l) f := by
  rw [iteratedPartial_eq_derivAlong, iteratedPartial_eq_derivAlong, ← derivAlong_append]
  refine derivAlong_perm hf (List.perm_iff_count.2 fun c => ?_); unfold coordList
  rw [List.count_append, SchwartzOps.count_indexList, SchwartzOps.count_indexList]; simp [countIndex, add_comm]
theorem zero_le_euclidNorm (x : Config n) : 0 ≤ euclidNorm x := Real.sqrt_nonneg _
theorem order_add_eq (β γ : MultiIndex n) : (β + γ).order = β.order + γ.order := by
  simp [MultiIndex.order, Finset.sum_add_distrib]
theorem norm_iteratedPartial_le {f : Config n → ℂ} (hf : ContDiff ℝ ∞ f) {y : Config n}
    (hflat : ∀ α : MultiIndex n, iteratedPartial α f y = 0) (β : MultiIndex n) (x : Config n) (r : ℕ) {C : ℝ}
    (hC : ∀ w ∈ segmentSet y x, ∀ γ : MultiIndex n, γ.order = r → ‖iteratedPartial (β + γ) f w‖ ≤ C) :
    ‖iteratedPartial β f x‖ ≤ (4 * (n : ℝ)) ^ r / (r.factorial : ℝ) * euclidNorm (x - y) ^ r * C := by
  let v := x - y
  let R := 4 * (n : ℝ) * euclidNorm v
  -- Integrate each first partial along the same segment. Keeping the segment
  -- parameter in the bound supplies the factorial at each step.
  suffices ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedPartial β f (y + t • v)‖ ≤
      R ^ r * C * t ^ r / (r.factorial : ℝ) by
    have h := this 1 ⟨zero_le_one, le_rfl⟩; rw [show y + (1 : ℝ) • v = x by simp [v], one_pow, mul_one] at h
    exact h.trans_eq (by unfold R v; rw [mul_pow]; ring)
  induction r generalizing β with
  | zero =>
    intro t ht; simpa using hC (y + t • v) ⟨t, ht.1, ht.2, rfl⟩ 0 (by simp [MultiIndex.order])
  | succ r ih =>
    let ψ := iteratedPartial β f
    have hψ : Differentiable ℝ ψ := (TestSpaces.Elementary.contDiff_multiDeriv β hf).differentiable (by simp)
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ψ (y + t • v)) (fderiv ℝ ψ (y + t • v) v) t := by
      have hpath : HasDerivAt (fun t : ℝ => y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      exact (hψ (y + t • v)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => y + s • v) t hpath
    have hB (t : ℝ) : HasDerivAt (fun t => R ^ (r+1) * C * t ^ (r+1) / ((r+1).factorial : ℝ))
        (R ^ (r+1) * C * t ^ r / (r.factorial : ℝ)) t := by
      convert! ((hasDerivAt_pow (r+1) t).const_mul (R ^ (r+1) * C)).div_const ((r+1).factorial : ℝ) using 1
      simp only [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
    intro t ht
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (f := fun s => ψ (y + s • v))
      (f' := fun s => fderiv ℝ ψ (y + s • v) v) (B' := fun s => R ^ (r+1) * C * s ^ r / (r.factorial : ℝ))
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt) ?_ hB ?_ ht
    · simp [ψ, hflat]
    intro s hs
    have row (j : Fin n × Fin 4) :
        ‖fderiv ℝ ψ (y + s • v) (SchwartzOps.unitVec j)‖ ≤ R ^ r * C * s ^ r / (r.factorial : ℝ) := by
      rw [← (hψ _).lineDeriv_eq_fderiv]
      change ‖derivAlong [j] (iteratedPartial β f) (y + s • v)‖ ≤ _; rw [derivAlong_iteratedPartial hf]
      refine ih (β + countIndex [j]) (fun w hw γ hγ => ?_) s ⟨hs.1, hs.2.le⟩; rw [add_assoc]
      exact hC w hw (countIndex [j] + γ) (by rw [order_add_eq, order_countIndex, hγ]; simp [Nat.add_comm])
    rw [← (congrArg (fderiv ℝ ψ (y + s • v)) (SchwartzOps.sum_coord_smul_unitVec v)), map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (euclidNorm v * (R ^ r * C * s ^ r / (r.factorial : ℝ))) (fun j _ => ?_)).trans_eq ?_)
    · rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (TestSpaces.BumpApprox.abs_apply_le_tupleNorm v j.1 j.2) (row j)
        (norm_nonneg _) (zero_le_euclidNorm v)
    · simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      unfold R; rw [pow_succ]; ring
end YangMills.Construction.ConfigSpace.TaylorNearDiagonal
