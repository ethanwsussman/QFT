import Mathlib
open Topology Set Filter
namespace YangMills.Construction.ScaleDerivatives
section
variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- One positive constant controls all the derivatives through a fixed order on a compact set. -/
theorem exists_uniform_derivative_bound {n : ℕ} {K : Set E} (hK : IsCompact K) {F : E → G}
    (hf : ∀ x ∈ K, ContDiffAt ℝ n F x) : ∃ M : ℝ, 0 < M ∧ ∀ j, j ≤ n → ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ M := by
  have hb (j : ℕ) (hj : j ≤ n) : ∃ c : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j F x‖ ≤ c :=
    hK.exists_bound_of_continuousOn fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hj)).continuousWithinAt
  choose! c hc using hb
  refine ⟨(∑ j ∈ Finset.range (n + 1), |c j|) + 1, by positivity, fun j hj x hx => ?_⟩
  exact ((hc j hj x hx).trans (le_abs_self _)).trans
    ((Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_right zero_le_one))
theorem iteratedFDeriv_comp_continuousAffineMap {n : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E) {x : G}
    (hf : ContDiffAt ℝ n f (A x)) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv ℝ i (f ∘ A) x = (iteratedFDeriv ℝ i f (A x)).compContinuousLinearMap fun _ => A.contLinear := by
  obtain ⟨u, hu, hc⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨U, hUu, hUo, hxU⟩ := mem_nhds_iff.1 hu
  have ht := ((hc.mono hUu).ftaylorSeriesWithin hUo.uniqueDiffOn).comp_continuousAffineMap A
  have hopen : IsOpen (A ⁻¹' U) := hUo.preimage A.continuous
  have h1 := ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hi) hopen.uniqueDiffOn
    (show x ∈ A ⁻¹' U from hxU)
  rw [iteratedFDerivWithin_of_isOpen i hopen (show x ∈ A ⁻¹' U from hxU)] at h1
  rw [← h1]; simp only [ftaylorSeriesWithin]; rw [iteratedFDerivWithin_of_isOpen i hUo hxU]

/-- Each slot of the derivative pays one factor of the linear part's norm. -/
theorem norm_iteratedFDeriv_affine_le_mul {n j : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E)
    {x : G} {R : ℝ} (hA : ‖A.contLinear‖ ≤ R) (hf : ContDiffAt ℝ n f (A x)) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j f (A x)‖ * R ^ j := by
  rw [iteratedFDeriv_comp_continuousAffineMap A hf hj]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA j) (norm_nonneg _)

/-- Restricting to a contractive affine slice can only decrease the derivative norm.
At order zero the product over slots is empty. -/
theorem norm_iteratedFDeriv_affine_le {n j : ℕ} {f : E → H} (A : G →ᴬ[ℝ] E) {x : G} (hA : ‖A.contLinear‖ ≤ 1)
    (hf : ContDiffAt ℝ n f (A x)) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j f (A x)‖ := by
  simpa only [one_pow, mul_one] using norm_iteratedFDeriv_affine_le_mul A hA hf hj
theorem exists_bound_on_affine_slices {n : ℕ} {K : Set E} (hK : IsCompact K)
    {f : E → H} (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) : ∃ M : ℝ, 0 < M ∧ ∀ (A : G →ᴬ[ℝ] E) (x : G), A x ∈
    K → ‖A.contLinear‖ ≤ 1 → ∀ j, j ≤ n → ‖iteratedFDeriv ℝ j (f ∘ A) x‖ ≤ M := by
  obtain ⟨M, hM, h⟩ := exists_uniform_derivative_bound hK hf
  exact ⟨M, hM, fun A x hx hA j hj =>
    (norm_iteratedFDeriv_affine_le A hA (hf _ hx) hj).trans (h j hj _ hx)⟩
end

/-- A compact family of scalar slices has a uniform bound at each derivative order. -/
theorem exists_bound_scalarSlice {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (P × ℝ)} (hK : IsCompact K) (F : P × ℝ → ℝ) (k : ℕ) (hf : ∀ z ∈ K, ContDiffAt ℝ k F z) :
    ∃ C : ℝ, ∀ z ∈ K, |iteratedDeriv k (fun t => F (z.1, t)) z.2| ≤ C := by
  obtain ⟨C, _, h⟩ := exists_bound_on_affine_slices (G := ℝ) hK hf; refine ⟨C, fun z hz => ?_⟩
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h ((ContinuousAffineMap.const ℝ ℝ z.1).prod (ContinuousAffineMap.id ℝ ℝ))
    z.2 hz (ContinuousLinearMap.norm_inr_le_one ℝ _ _) k le_rfl

theorem exists_uniform_jet_bound {n : ℕ} {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Q] [NormedSpace ℝ Q] (G : E × Q → ℝ)
    (x : E) (K : Set Q) (hK : IsCompact K) (hG : ∀ η ∈ K, ContDiffAt ℝ n G (x, η)) : ∃ r M : ℝ, 0 < r ∧
    (∀ τ ∈ Metric.ball x r, ContinuousOn (fun η => G (τ, η)) K) ∧ ∀ η ∈ K, ContDiffOn ℝ n (fun τ => G (τ, η))
    (Metric.ball x r) ∧ ∀ j, j ≤ n → ∀ τ ∈ Metric.ball x r, ‖iteratedFDeriv ℝ j (fun τ => G (τ, η)) τ‖ ≤ M := by
  have hall : ∀ᶠ τ in 𝓝 x, ∀ η ∈ K, ContDiffAt ℝ n G (τ, η) :=
    hK.eventually_forall_of_forall_eventually fun η hη => (hG η hη).eventually (by simp)
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hall
  obtain ⟨M, _, hM⟩ := exists_bound_on_affine_slices (G := E) (n := n) (f := G)
    ((isCompact_closedBall x r).prod hK) fun z hz => hs hz.1 z.2 hz.2
  have sm (η) (hη : η ∈ K) (τ) (hτ : τ ∈ Metric.ball x r) :
      ContDiffAt ℝ n G (τ, η) := hs (Metric.ball_subset_closedBall hτ) η hη
  refine ⟨r, M, hr, fun τ hτ η hη => ?_, fun η hη => ?_⟩
  · exact ((sm η hη τ hτ).continuousAt.comp (f := fun η' : Q => (τ, η')) (by fun_prop)).continuousWithinAt
  refine ⟨?_, @fun j hj τ hτ => ?_⟩
  · exact fun τ hτ => ((sm η hη τ hτ).comp τ (contDiff_prodMk_left η).contDiffAt).contDiffWithinAt
  · exact hM ((ContinuousAffineMap.id ℝ _).prod (ContinuousAffineMap.const ℝ _ η))
      τ ⟨Metric.ball_subset_closedBall hτ, hη⟩ (ContinuousLinearMap.norm_inl_le_one ℝ _ _) j hj
end YangMills.Construction.ScaleDerivatives
