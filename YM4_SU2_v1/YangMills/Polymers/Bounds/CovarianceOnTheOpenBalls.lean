import YangMills.Polymers.Bounds.SumOfTheWeightsAboutACell
import YangMills.Polymers.Bounds.MeanAlongASegmentOfLawsProof
import YangMills.Polymers.Frames.CalculusOfLocalTerms
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ColdStepAtMirrorFrames.FreezingBound
open LocalCalculus MeasureTheory
variable {ι P : Type} [Fintype ι] [DecidableEq ι] [Fintype P] {ρ r c x : ℝ} {pos : ι → P}
  {D : P → P → ℝ} {z : P} {θ : BondField ι → ℝ}
noncomputable def restrictedFn (Λ : Finset ι) (θ : BondField ι → ℝ) (η : BondField ι) : ℝ := θ (restrictToBonds Λ η)
theorem restrictedFn_eq_comp (Λ : Finset ι) (θ : BondField ι → ℝ) :
    restrictedFn Λ θ = fun ζ => θ (restrictToBondsCLM Λ ζ) := funext fun ζ => by
  simp [restrictedFn, restrictToBondsCLM_apply]
theorem contDiffOn_restrictedFn (hρ : 0 < ρ) (Λ : Finset ι) {n : WithTop ℕ∞}
    (hθ : ContDiffOn ℝ n θ (openPolyball ι ρ)) : ContDiffOn ℝ n (restrictedFn Λ θ) (openPolyball ι ρ) := by
  rw [restrictedFn_eq_comp]
  exact hθ.comp (restrictToBondsCLM Λ).contDiff.contDiffOn (fun η hη => by
    rw [restrictToBondsCLM_apply]
    exact restrictToBonds_mem_openPolyball hρ Λ hη)
noncomputable def restrictionDefect (Λ : Finset ι) (θ : BondField ι → ℝ) (η : BondField ι) : ℝ :=
  θ η - restrictedFn Λ θ η
theorem bondGradNorm_restrictionDefect_le_of_not_mem (hρ : 0 < ρ) (hθ : ContDiffOn ℝ 1 θ (openPolyball ι ρ))
    (Λ : Finset ι) {η : BondField ι} (hη : η ∈ openPolyball ι ρ) {b : ι} (hb : b ∉ Λ) :
    bondGradNorm (restrictionDefect Λ θ) b η ≤ bondGradNorm θ b η := by
  refine (bondGradNorm_sub_le hρ hθ (contDiffOn_restrictedFn hρ Λ hθ) hη b).trans ?_
  rw [add_le_iff_nonpos_right, restrictedFn_eq_comp]
  refine bondGradNorm_le_of_forall le_rfl fun v => ?_
  rw [fderiv_comp_clm_apply hρ hθ (restrictToBondsCLM Λ) (ξ := η)
    (by rw [restrictToBondsCLM_apply]; exact restrictToBonds_mem_openPolyball hρ Λ hη),
    restrictToBondsCLM_apply Λ (bondVariation b v), restrictToBonds_bondVariation_of_not_mem Λ hb]
  simp
theorem bondGradNorm_restrictionDefect_le_of_mem (hρ : 0 < ρ) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hT : IsLocalTermAt ρ r c x pos D z θ)
    (Λ : Finset ι) {η : BondField ι} (hη : η ∈ openPolyball ι ρ) {b : ι} (hb : b ∈ Λ) :
    bondGradNorm (restrictionDefect Λ θ) b η ≤ ∑ b', (if b' ∈ Λ then 0 else
      c * x * Real.exp (-(2 ^ 5 * r * max (D (pos b) z) (D (pos b') z)))) * ‖η b'‖ := by
  have hθ1 := contDiffOn_one_of_two hT.smooth
  have hcm := restrictToBonds_mem_openPolyball hρ Λ hη
  refine bondGradNorm_le_of_forall ?_ fun e => ?_
  · refine Finset.sum_nonneg fun b' _ => mul_nonneg ?_ (norm_nonneg _)
    split_ifs <;> positivity
  have hO := isOpen_openPolyball (ι := ι) ρ
  have d1 := (hθ1.contDiffAt (hO.mem_nhds hη)).differentiableAt one_ne_zero
  have d2 := ((contDiffOn_restrictedFn hρ Λ hθ1).contDiffAt (hO.mem_nhds hη)).differentiableAt one_ne_zero
  unfold restrictionDefect
  rw [fderiv_fun_sub d1 d2, _root_.sub_apply, restrictedFn_eq_comp,
    fderiv_comp_clm_apply hρ hθ1 (restrictToBondsCLM Λ) (by rw [restrictToBondsCLM_apply]; exact hcm),
    restrictToBondsCLM_apply, restrictToBondsCLM_apply, restrictToBonds_bondVariation_of_mem Λ hb]
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) := (convex_openPolyball (ι := ι) hρ).add_smul_sub_mem hcm hη ht
  have key := abs_bondPartialDeriv_sub_le_hessian_sum (A := θ) (restrictToBonds Λ η) η b e
    (fun b' => c * x * Real.exp (-(2 ^ 5 * r * max (D (pos b) z) (D (pos b') z))))
    (fun t ht => hT.smooth.contDiffAt (hO.mem_nhds (hseg t ht))) (fun t ht b' e' => hT.second _ (hseg t ht) b b' e e')
  unfold bondPartialDeriv at key; refine key.trans ?_; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b' _ => ?_
  if hb' : b' ∈ Λ then simp [restrictToBonds, hb'] else ?neg
  · simp only [hb', if_false, restrictToBonds, sub_zero]; exact le_of_eq (by ring)

private theorem norm_weighted_le (r : ℝ) (pos : ι → P) (D : P → P → ℝ) (z : P) (η : BondField ι) (b : ι) :
    Real.exp (-(16 * r * D (pos b) z)) * ‖η b‖ ≤ Real.sqrt (weightedSqNormNear r pos D z η) := by
  apply Real.le_sqrt_of_sq_le; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => Real.exp (-(2 ^ 5 * r * D (pos b) z)) * ‖η b‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ b))
  rw [show -(16 * r * D (pos b) z) + -(16 * r * D (pos b) z) = -(2 ^ 5 * r * D (pos b) z) by ring]

/-- Charge each quadratic term of the frozen potential to the cell containing its bond. -/
noncomputable def localDefect [DecidableEq P] (pos : ι → P) (z : P) (Λ : Finset ι) (μ : ℝ) (θ : BondField ι → ℝ)
    (η : BondField ι) := restrictionDefect Λ θ η - halfSqNormOn μ ((Λᶜ).filter fun b => pos b = z) η

theorem localDefect_bounds [DecidableEq P] {S lam R : ℝ} {Λ : Finset ι}
    (hρ : 0 < ρ) (hr : 0 < r) (hc : 0 ≤ c) (hx : 0 ≤ x) (hlam : 0 ≤ lam)
    (hSn : 0 ≤ S) (hD : IsPseudoMetricOnBonds D) (hS : ∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S)
    (hT : IsLocalTermAt ρ r c x pos D z θ) (hoff : ∀ b, b ∉ Λ → R / 4 ≤ D (pos b) z) :
    ContDiffOn ℝ 1 (localDefect pos z Λ (x * lam) θ) (openPolyball ι ρ) ∧
    ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm (localDefect pos z Λ (x * lam) θ) b η ≤
      (c * (S + 1) + lam) * Real.exp (-(r * R / 16)) *
        (x * Real.sqrt (weightedSqNormNear r pos D z η) + 1) * Real.exp (-(2 * r * D (pos b) z)) := by
  have h1 := contDiffOn_one_of_two hT.smooth
  have hd : ContDiffOn ℝ 1 (restrictionDefect Λ θ) (openPolyball ι ρ) := h1.sub (contDiffOn_restrictedFn hρ Λ h1)
  let J := (Λᶜ).filter fun b => pos b = z
  have hq : ContDiffOn ℝ 1 (halfSqNormOn (x * lam) J) (openPolyball ι ρ) :=
    ((contDiff_halfSqNormOn _ _).of_le (by norm_num)).contDiffOn
  refine ⟨hd.sub hq, fun η hη b => (bondGradNorm_sub_le hρ hd hq hη b).trans ?_⟩; rw [add_mul, add_mul, add_mul]
  have hu := pseudoMetric_nonneg hD (pos b) z; apply add_le_add
  · by_cases hb : b ∈ Λ
    · refine (bondGradNorm_restrictionDefect_le_of_mem hρ hc hx hT Λ hη hb).trans ?_
      let U := Real.exp (-(r * R / 16)); let V := Real.exp (-(2 * r * D (pos b) z))
      let N := Real.sqrt (weightedSqNormNear r pos D z η)
      have hU : 0 ≤ U := (Real.exp_pos _).le; have hV : 0 ≤ V := (Real.exp_pos _).le
      have term (b') (hb' : b' ∉ Λ) : Real.exp (-(2 ^ 5 * r * max (D (pos b) z) (D (pos b') z))) ≤
            U * V * Real.exp (-(r / 4 * D (pos b') z)) * Real.exp (-(16 * r * D (pos b') z)) := by
        unfold U V; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left (hoff b' hb') hr.le, mul_nonneg hr.le hu,
          mul_le_mul_of_nonneg_left (le_max_left (D (pos b) z) (D (pos b') z)) hr.le,
          mul_le_mul_of_nonneg_left (le_max_right (D (pos b) z) (D (pos b') z)) hr.le]
      refine le_trans (b := c * U * (x * N) * V * ∑ b', Real.exp (-(r / 4 * D (pos b') z))) ?_ ?_
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b' _ => ?_
        by_cases hb' : b' ∈ Λ
        · simp only [hb', if_true, zero_mul]; positivity
        rw [if_neg hb']
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (term b' hb') (by positivity))
          (norm_nonneg _)).trans ?_
        rw [mul_assoc (c * x), mul_assoc (U * V * Real.exp (-(r / 4 * D (pos b') z)))]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_weighted_le r pos D z η b') (by positivity)) (by positivity)).trans_eq ?_
        unfold N; ring
      · rw [mul_right_comm, mul_right_comm _ (x * N), mul_right_comm c U]; apply mul_le_mul_of_nonneg_right _ hV
        refine mul_le_mul ?_ (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hS z).trans (le_add_of_nonneg_right zero_le_one)) hc) hU
    · refine (bondGradNorm_restrictionDefect_le_of_not_mem hρ h1 Λ hη hb).trans ((hT.slope η hη b).trans ?_)
      have he : Real.exp (-(2 ^ 5 * r * D (pos b) z)) ≤ Real.exp (-(r * R / 16)) *
          Real.exp (-(2 * r * D (pos b) z)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [mul_nonneg hr.le hu, mul_le_mul_of_nonneg_left (hoff b hb) hr.le]
      refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
      rw [← mul_assoc, mul_right_comm c]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc (le_add_of_nonneg_left hSn)) (Real.exp_pos _).le
  · refine (bondGradNorm_halfSqNormOn_le (mul_nonneg hx hlam) J η b).trans ?_
    split_ifs with hb
    · obtain ⟨hbc, he⟩ := Finset.mem_filter.mp hb; have hbo := hoff b (Finset.mem_compl.mp hbc)
      have hn := norm_weighted_le r pos D z η b; rw [he, hD.self] at hbo hn ⊢
      simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at hn ⊢
      have hw : 1 ≤ Real.exp (-(r * R / 16)) :=
        Real.one_le_exp_iff.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos hr.le (show R ≤ 0 by linarith)])
      rw [mul_comm x lam, mul_assoc]
      exact mul_le_mul (le_mul_of_one_le_right hlam hw)
        ((mul_le_mul_of_nonneg_left hn hx).trans (le_add_of_nonneg_right zero_le_one)) (by positivity) (by positivity)
    · positivity

theorem potential_sub_frozenPotential_eq_sum [DecidableEq P] (pos : ι → P) {μ : ℝ} {Λ : Finset ι} {Ψ : BondField ι →
    ℝ} {Q : P → BondField ι → ℝ} (hρ : 0 < ρ) (hsum : ∀ η ∈ openPolyball ι ρ, Ψ η = ∑ z, Q z η) {η : BondField ι}
    (hη : η ∈ openPolyball ι ρ) : Ψ η - frozenPotential Λ μ Ψ η = ∑ z, localDefect pos z Λ μ (Q z) η := by
  simp only [localDefect, restrictionDefect, restrictedFn, Finset.sum_sub_distrib,
    frozenPotential, hsum _ hη, hsum _ (restrictToBonds_mem_openPolyball hρ Λ hη), sub_add_eq_sub_sub]
  congr 1; unfold halfSqNormOn
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; simp
end YangMills.Construction.ColdStepAtMirrorFrames.FreezingBound
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ConvexObservables
open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.ConvexObservables
def covarianceOpenBallsStatement : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    ∀ f g : BondField ι → ℝ, ContDiffOn ℝ 1 f {η | ∀ b, ‖η b‖ < ρ} → ContDiffOn ℝ 1 g {η | ∀ b, ‖η b‖ < ρ} →
      Integrable (fun η => f η ^ 2) (normalizedBallLaw (cutoffFactor ρ p) Ψ) →
      Integrable (fun η => g η ^ 2) (normalizedBallLaw (cutoffFactor ρ p) Ψ) →
      (∀ b, Integrable (fun η => bondGradNorm f b η ^ 2) (normalizedBallLaw (cutoffFactor ρ p) Ψ)) →
      (∀ b, Integrable (fun η => bondGradNorm g b η ^ 2) (normalizedBallLaw (cutoffFactor ρ p) Ψ)) →
      |ballCovariance (cutoffFactor ρ p) Ψ f g| ≤ m⁻¹ * ∑ b, ∑ b',
        ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm f b) * Real.exp (-(κ * d b b')) *
          ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm g b')
end YangMills.Construction.ConvexObservables

noncomputable section
namespace YangMills.Construction.Freezing
open MeasureTheory ColdStepAtMirrorFrames
def freezeGradientConstant (lam S : ℝ) : ℝ := 4 * S ^ 3 / lam * (S + 2 + lam) * Real.sqrt (64 * S ^ 2 / lam + 2)
structure HasFrozenGradientBound {ι P : Type} [Fintype ι] [DecidableEq ι] (ρ r A : ℝ) (p : ℝ → ℝ)
    (pos : ι → P) (D : P → P → ℝ) (Y : P) (T H : BondField ι → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 H (openPolyball ι ρ)
  sq_integrable : Integrable fun η => H η ^ 2 * ballDensity (cutoffFactor ρ p) T η
  grad_sq_integrable : ∀ b, Integrable fun η => bondGradNorm H b η ^ 2 * ballDensity (cutoffFactor ρ p) T η
  grad_norm_le : ∀ b, ballL2Norm (cutoffFactor ρ p) T (bondGradNorm H b) ≤ A * Real.exp (-(2 * r * D (pos b) Y))
def frozenExpectationDifferenceBound : Prop :=
  ∀ (ι P : Type) [Fintype ι] [DecidableEq ι] [Fintype P] (ρ r S lam x c R A B : ℝ) (p : ℝ → ℝ)
    (pos : ι → P) (D : P → P → ℝ) (Ψ H : BondField ι → ℝ) (θ : P → BondField ι → ℝ) (Y : P)
    (Λ : Finset ι), 0 < ρ → 0 < r → 0 < lam → 1 ≤ x → 1 ≤ c → 0 ≤ R → 0 ≤ A → IsCutoff ρ p →
    IsPseudoMetricOnBonds D → IsAdmissiblePotential ρ (x * lam / 4) r (fun b b' => D (pos b) (pos b')) Ψ →
    (∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) → (∀ z, ∑ z', Real.exp (-(r / 4 * D z' z)) ≤ S) →
    (∀ z, IsLocalTermAt ρ r c x pos D z (θ z)) → (∀ η ∈ openPolyball ι ρ, Ψ η = ∑ z, θ z η) →
    (∀ b, b ∈ Λ ↔ D (pos b) Y ≤ R / 2) → (∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      HasFrozenGradientBound ρ r A p pos D Y (segmentInterpolant (frozenPotential Λ (x * lam) Ψ) Ψ v) H ∧
      HasFrozenGradientBound ρ r A p pos D Y (segmentInterpolant (frozenPotential Λ (x * lam) Ψ) Ψ v)
        (fun η => H (restrictToBonds Λ η)) ∧
      |ballExpectation (cutoffFactor ρ p) (segmentInterpolant (frozenPotential Λ (x * lam) Ψ) Ψ v)
        (fun η => H η - H (restrictToBonds Λ η))| ≤ B) →
    |ballExpectation (cutoffFactor ρ p) Ψ H -
      ballExpectation (cutoffFactor ρ p) (frozenPotential Λ (x * lam) Ψ) (fun η => H (restrictToBonds Λ η))| ≤
      B + A * (Real.sqrt x)⁻¹ * c * freezeGradientConstant lam S * Real.exp (-(r * R / 16))

def expectationComparisonBound : Prop :=
  ∀ (ι ι' κ P P' : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    [DecidableEq κ] [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] (ρ r S lam x c ε R A B : ℝ) (p : ℝ → ℝ)
    (pos : ι → P) (D : P → P → ℝ) (Ψ : BondField ι → ℝ) (θ : P → BondField ι → ℝ) (Y : P)
    (pos' : ι' → P') (D' : P' → P' → ℝ) (Ψ' : BondField ι' → ℝ)
    (θ' : P' → BondField ι' → ℝ) (Y' : P') (j : κ → ι) (j' : κ → ι')
    (M : Finset P) (M' : Finset P') (φ : {z // z ∈ M} ≃ {z // z ∈ M'}) (F F' : BondField κ → ℝ),
    0 < ρ → 0 < r → 0 < lam → 1 ≤ x → 1 ≤ c → 0 ≤ ε → 0 ≤ R → 0 ≤ A → IsCutoff ρ p →
    IsPseudoMetricOnBonds D → IsPseudoMetricOnBonds D' →
    IsAdmissiblePotential ρ (x * lam / 4) r (fun b b' => D (pos b) (pos b')) Ψ →
    IsAdmissiblePotential ρ (x * lam / 4) r (fun b b' => D' (pos' b) (pos' b')) Ψ' →
    (∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) → (∀ z, ∑ z', Real.exp (-(r / 4 * D z' z)) ≤ S) →
    (∀ z, ∑ b, Real.exp (-(r / 4 * D' (pos' b) z)) ≤ S) → (∀ z, ∑ z', Real.exp (-(r / 4 * D' z' z)) ≤ S) →
    (∀ z, IsLocalTermAt ρ r c x pos D z (θ z)) → (∀ η ∈ openPolyball ι ρ, Ψ η = ∑ z, θ z η) →
    (∀ z, IsLocalTermAt ρ r c x pos' D' z (θ' z)) → (∀ η ∈ openPolyball ι' ρ, Ψ' η = ∑ z, θ' z η) →
    Function.Injective j → Function.Injective j' →
    (∀ k k', D (pos (j k)) (pos (j k')) = D' (pos' (j' k)) (pos' (j' k'))) →
    (∀ k, D (pos (j k)) Y = D' (pos' (j' k)) Y') → (∀ z, z ∉ M → R / 8 ≤ D z Y) → (∀ z, z ∉ M' → R / 8 ≤ D' z Y') →
    (∀ (z : {z // z ∈ M}), ∀ ξ ∈ openPolyball κ ρ, ∀ k,
      bondGradNorm (fun ζ => θ' (φ z).1 (pushforwardField j' ζ) - θ z.1 (pushforwardField j ζ)) k ξ ≤
        c * ε * (x * Real.sqrt (weightedSqNormNear r (fun k => pos (j k)) D z.1 ξ) + 1) *
          Real.exp (-(2 * r * D (pos (j k)) z.1))) →
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 → HasFrozenGradientBound ρ r A p (fun k => pos (j k)) D Y
        (segmentInterpolant (fun ξ => Ψ (pushforwardField j ξ)) (fun ξ => Ψ' (pushforwardField j' ξ)) v) F ∧
      HasFrozenGradientBound ρ r A p (fun k => pos (j k)) D Y
        (segmentInterpolant (fun ξ => Ψ (pushforwardField j ξ)) (fun ξ => Ψ' (pushforwardField j' ξ)) v) F' ∧
      |ballExpectation (cutoffFactor ρ p)
        (segmentInterpolant (fun ξ => Ψ (pushforwardField j ξ)) (fun ξ => Ψ' (pushforwardField j' ξ)) v)
        (fun ξ => F' ξ - F ξ)| ≤ B) →
    |ballExpectation (cutoffFactor ρ p) (fun ξ => Ψ' (pushforwardField j' ξ)) F' -
      ballExpectation (cutoffFactor ρ p) (fun ξ => Ψ (pushforwardField j ξ)) F| ≤
      B + A * (Real.sqrt x)⁻¹ * c * freezeGradientConstant lam S * (ε + Real.exp (-(r * R / 32)))

open ColdStepAtMirrorFrames.LocalCalculus ConvexObservables DensityMeans
namespace ExpectationComparison
variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P]
  {ρ r c x : ℝ} {pos : ι → P} {D : P → P → ℝ} {z : P} {θ : BondField ι → ℝ}
section CutoffLaw
variable {m S : ℝ} {p : ℝ → ℝ} {T : BondField ι → ℝ}
open WeightedResponses.SumBounds (BallLawFacts aestronglyMeasurable_of_continuousOn)
theorem integrable_of_isBoundedContinuousOn (hρ : 0 < ρ) (hl : BallLawFacts ρ p T) {f : BondField ι → ℝ}
    (hf : IsBoundedContinuousOn ι ρ f) : Integrable f (normalizedBallLaw (cutoffFactor ρ p) T) := by
  haveI := hl.isProbability
  obtain ⟨c₀, M, hM⟩ := hf
  exact Integrable.of_bound (aestronglyMeasurable_of_continuousOn_ae_open (isOpen_openPolyball hρ)
    hl.ae_mem_ball c₀) M (hl.ae_mem_ball.mono fun η hη => (Real.norm_eq_abs _).trans_le (hM η hη))
theorem integrable_sq_of_isBoundedContinuousOn (hρ : 0 < ρ) (hl : BallLawFacts ρ p T) {f : BondField ι → ℝ}
    (hf : IsBoundedContinuousOn ι ρ f) : Integrable (fun η => f η ^ 2) (normalizedBallLaw (cutoffFactor ρ p) T) := by
  simpa only [sq] using integrable_of_isBoundedContinuousOn hρ hl (hf.mul hf)
theorem integrable_of_frozen (hl : BallLawFacts ρ p T) {A : ℝ} {f : BondField ι → ℝ}
    (hf : HasFrozenGradientBound ρ r A p pos D z T f) : Integrable f (normalizedBallLaw (cutoffFactor ρ p) T) := by
  haveI := hl.isProbability
  have hm := aestronglyMeasurable_of_continuousOn hl hf.smooth.continuousOn
  exact ((memLp_two_iff_integrable_sq hm).2 ((hl.integrable_iff _).2 hf.sq_integrable)).integrable (by norm_num)
theorem integrable_mul_of_isBoundedContinuousOn (hl : BallLawFacts ρ p T)
    {f g : BondField ι → ℝ} (hf : Integrable f (normalizedBallLaw (cutoffFactor ρ p) T))
    (hg : IsBoundedContinuousOn ι ρ g) : Integrable (fun η => f η * g η) (normalizedBallLaw (cutoffFactor ρ p) T) := by
  obtain ⟨c₀, M, hM⟩ := hg; refine hf.mul_bdd (c := M) (aestronglyMeasurable_of_continuousOn hl c₀) ?_
  exact hl.ae_mem_ball.mono fun η hη => (Real.norm_eq_abs _).trans_le (hM η hη)
theorem ballCovariance_sum_right {α : Type} (hρ : 0 < ρ) (hl : BallLawFacts ρ p T)
    {f : BondField ι → ℝ} (hf : Integrable f (normalizedBallLaw (cutoffFactor ρ p) T))
    (s : Finset α) (g : α → BondField ι → ℝ) (hg : ∀ a ∈ s, IsBoundedContinuousOn ι ρ (g a)) : ballCovariance
    (cutoffFactor ρ p) T f (fun η => ∑ a ∈ s, g a η) = ∑ a ∈ s, ballCovariance (cutoffFactor ρ p) T f (g a) := by
  unfold ballCovariance
  simp only [← hl.integral_eq, Finset.mul_sum, Finset.sum_sub_distrib,
    integral_finsetSum s (fun a ha => integrable_mul_of_isBoundedContinuousOn hl hf (hg a ha)),
    integral_finsetSum s (fun a ha => integrable_of_isBoundedContinuousOn hρ hl (hg a ha))]
theorem ballCovariance_sub_right (hρ : 0 < ρ) (hl : BallLawFacts ρ p T) {f g h : BondField ι → ℝ}
    (hf : Integrable f (normalizedBallLaw (cutoffFactor ρ p) T)) (hg : IsBoundedContinuousOn ι ρ g)
    (hh : IsBoundedContinuousOn ι ρ h) : ballCovariance (cutoffFactor ρ p) T f (fun η => g η - h η) =
    ballCovariance (cutoffFactor ρ p) T f g - ballCovariance (cutoffFactor ρ p) T f h := by
  unfold ballCovariance
  simp only [← hl.integral_eq, mul_sub,
    integral_sub (integrable_mul_of_isBoundedContinuousOn hl hf hg) (integrable_mul_of_isBoundedContinuousOn hl hf hh),
    integral_sub (integrable_of_isBoundedContinuousOn hρ hl hg) (integrable_of_isBoundedContinuousOn hρ hl hh)]
  ring
/-- Pair a frozen observable with a sum of local terms. Their amplitudes may grow
with distance to the anchor, provided the covariance decay absorbs that growth. -/
theorem covariance_sum_le {J : Type} (hρ : 0 < ρ) (hr : 0 < r) (hD : IsPseudoMetricOnBonds D)
    (hm : 0 < m) (hS : ∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) (hcov : covarianceOpenBallsStatement)
    (hK : ∃ K, IsUniformlyConvexDecaying ρ m r (fun b b' => D (pos b) (pos b')) T K) (hp : IsCutoff ρ p)
    (hl : BallLawFacts ρ p T) {A U : ℝ} {f : BondField ι → ℝ}
    (hx : 0 ≤ x) (hMass : 0 < ∫ η, ballDensity (cutoffFactor ρ p) T η)
    (Sz : AdmissibleMomentBounds ρ m r S p pos D T) (hA : 0 ≤ A) (hf : HasFrozenGradientBound ρ r A p pos D z T f)
    (s : Finset J) (y : J → P) (g : J → BondField ι → ℝ) (B : J → ℝ) (hB : ∀ i, 0 ≤ B i) (hU : 0 ≤ U)
    (hweight : ∀ i ∈ s, B i * Real.exp (-(r / 2 * D (y i) z)) ≤ U * Real.exp (-(r / 4 * D (y i) z)))
    (hy : ∑ i ∈ s, Real.exp (-(r / 4 * D (y i) z)) ≤ S)
    (hg : ∀ i, ContDiffOn ℝ 1 (g i) (openPolyball ι ρ) ∧ ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm (g i) b η ≤
        B i * (x * Real.sqrt (weightedSqNormNear r pos D (y i) η) + 1) * Real.exp (-(2 * r * D (pos b) (y i)))) :
    IsBoundedContinuousOn ι ρ (fun η => ∑ i ∈ s, g i η) ∧
    |ballCovariance (cutoffFactor ρ p) T f (fun η => ∑ i ∈ s, g i η)| ≤
      m⁻¹ * A * S * (U * Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / m) + 2) * S * S) := by
  classical
  obtain ⟨K, hKc⟩ := hK
  set G := Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / m) + 2)
  have hSn : 0 ≤ S := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hS z)
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have term (i) (hi : i ∈ s) : IsBoundedContinuousOn ι ρ (g i) ∧ |ballCovariance (cutoffFactor ρ p) T f (g i)| ≤
        m⁻¹ * A * S * (U * G * S * Real.exp (-(r / 4 * D (y i) z))) := by
    obtain ⟨hd, hgrad⟩ := hg i
    obtain ⟨M, hM0, hM⟩ := exists_bondGradNorm_bound_of_decay (z := y i) hρ hr.le (hB i) hx hD hgrad
    have hb := hB i
    have hc := isBoundedContinuousOn_of_bondGradNorm_le hρ hd hM0 hM; refine ⟨hc, ?_⟩
    have hL (b) : ballL2Norm (cutoffFactor ρ p) T (bondGradNorm (g i) b) ≤
        B i * G * Real.exp (-(2 * r * D (pos b) (y i))) := by
      rw [mul_right_comm]
      refine ballL2Norm_le_of_near_majorant hρ hMass Sz (isBoundedContinuousOn_bondGradNorm hρ hd hM b)
        (mul_nonneg hb (Real.exp_pos _).le) hx (y i) (fun η hη => ?_)
      rw [abs_of_nonneg (bondGradNorm_nonneg (g i) b η), mul_right_comm (B i)]; exact hgrad η hη b
    have h := hcov ι ρ m r (fun b b' => D (pos b) (pos b')) T K p hρ hm hr.le hp (hD.comp pos)
      hKc f (g i) hf.smooth hd ((hl.integrable_iff _).2 hf.sq_integrable)
      (integrable_sq_of_isBoundedContinuousOn hρ hl hc) (fun b => (hl.integrable_iff _).2 (hf.grad_sq_integrable b))
      (fun b => integrable_sq_of_isBoundedContinuousOn hρ hl (isBoundedContinuousOn_bondGradNorm hρ hd hM b))
    refine h.trans ?_; rw [mul_assoc m⁻¹ A S, mul_assoc m⁻¹ (A * S)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sum_centered_covariance_weights_le hr hD hS z (y i) hA (mul_nonneg hb hG)
      (fun _ => Real.sqrt_nonneg _) hf.grad_norm_le hL).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (hweight i hi) (show 0 ≤ G * S by positivity)]
  have hb := fun i hi => (term i hi).1; refine ⟨IsBoundedContinuousOn.sum s g hb, ?_⟩
  rw [ballCovariance_sum_right hρ hl (integrable_of_frozen hl hf) s g hb]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => (term i hi).2).trans ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)
end CutoffLaw

theorem constants_le_freezeGradientConstant {lam S x c A e U : ℝ} (hlam : 0 < lam) (hS : 0 ≤ S)
    (hx : 1 ≤ x) (hc : 1 ≤ c) (hA : 0 ≤ A) (he : 0 ≤ e) (hU : 0 ≤ U) (hu : U ≤ c * (S + 2 + lam) * e) :
    (x * lam / 4)⁻¹ * A * S * (U * Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / (x * lam / 4)) + 2) * S * S) ≤
      A * (Real.sqrt x)⁻¹ * c * freezeGradientConstant lam S * e := by
  have hx0 : 0 < x := by linarith
  set s := Real.sqrt x
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hss : s ^ 2 = x := Real.sq_sqrt hx0.le
  calc
    _ ≤ (x * lam / 4)⁻¹ * A * S * (c * (S + 2 + lam) * e * (s * Real.sqrt (64 * S ^ 2 / lam + 2)) * S * S) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [mul_assoc _ S S]; apply mul_le_mul_of_nonneg_right _ (mul_nonneg hS hS)
      exact mul_le_mul hu (BlockComparison.sqrt_moment_le hx hlam) (by positivity) (by positivity)
    _ = _ := by
      unfold freezeGradientConstant; rw [← hss]; field_simp
theorem ballExpectation_sub_le_of_covariance_bounds {p : ℝ → ℝ} (hlaw : normalizedBallLawIsProbabilityStatement)
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) {A Bf Hb Hb' : BondField κ → ℝ} {B K : ℝ} (cA : Continuous A) (cB : Continuous Bf)
    (hstep : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      let T := segmentInterpolant A Bf v
      Integrable Hb (normalizedBallLaw (cutoffFactor ρ p) T) ∧ Integrable Hb' (normalizedBallLaw (cutoffFactor ρ p) T) ∧
      |ballExpectation (cutoffFactor ρ p) T (fun η => Hb' η - Hb η)| ≤ B ∧
      |ballCovariance (cutoffFactor ρ p) T Hb' (fun η => Bf η - A η)| ≤ K) :
    |ballExpectation (cutoffFactor ρ p) Bf Hb' - ballExpectation (cutoffFactor ρ p) A Hb| ≤ B + K := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : BondField κ) ρ).exists_bound_of_continuousOn (cA.sub cB).continuousOn
  have hbound (η) (hη : η ∈ openPolyball κ ρ) : |(A - Bf) η| ≤ M := by
    rw [openPolyball_eq_ball hρ] at hη
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hM η (Metric.ball_subset_closedBall hη)
  obtain ⟨-, a₂, a₃, -, -, -, hwi, -, -, hwne, -⟩ := hlaw κ ρ p A hρ hp cA
  obtain ⟨h₀, h₁, hval, -⟩ := hstep 0 le_rfl zero_le_one
  rw [show segmentInterpolant A Bf 0 = A by funext η; simp [segmentInterpolant]] at h₀ h₁ hval
  have hobs : |ballExpectation (cutoffFactor ρ p) A Hb' - ballExpectation (cutoffFactor ρ p) A Hb| ≤ B := by
    rwa [← a₂ Hb', ← a₂ Hb, ← integral_sub h₁ h₀, a₂]
  have hpot : |ballExpectation (cutoffFactor ρ p) Bf Hb' - ballExpectation (cutoffFactor ρ p) A Hb'| ≤ K := by
    refine weightedMean_diff_le_of_deriv_bound (BondField κ) volume (openPolyball κ ρ)
      (radialWeightProd (cutoffFactor ρ p)) A Bf Hb' M K (fun η hη => ?_) hwi (cA.sub cB).aestronglyMeasurable
      ((ae_restrict_iff' (isOpen_openPolyball (ι := κ) hρ).measurableSet).mpr (Filter.Eventually.of_forall hbound))
      ((a₃ _).1 h₁) ?_ (fun v hv0 hv1 => (hstep v hv0 hv1).2.2.2)
    · exact not_ne_iff.mp fun h => hη ((hwne η).1 (mul_ne_zero h (Real.exp_pos (-A η)).ne'))
    intro v
    have cT : Continuous (segmentInterpolant A Bf v) := (continuous_const.mul cB).add (continuous_const.mul cA)
    obtain ⟨-, -, -, -, -, -, -, hz, -⟩ := hlaw κ ρ p _ hρ hp cT
    exact hz
  exact (abs_sub_le _ (ballExpectation (cutoffFactor ρ p) A Hb') _).trans
    ((add_le_add hpot hobs).trans_eq (add_comm K B))
end ExpectationComparison
open ExpectationComparison BlockComparison in
theorem expectationComparisonBound_holds
    (hgood : AdmissiblePotentialStability) (hsz : AdmissibleMomentBoundsHold) (hcov : covarianceOpenBallsStatement)
    (hlaw : normalizedBallLawIsProbabilityStatement) : expectationComparisonBound := by
  intro ι ι' κ P P' _ _ _ _ _ _ _ _ _ _ ρ r S lam x c ε R Aₐ B p pos D Ψ θ Y pos' D' Ψ' θ' Y' j j' M M' φ
    Hb Hb' hρ hr hlam hx hc hε hR hA0 hp hD hD' hΨ hΨ' hS hSp hS2 hSp2 hθ hsum hθ' hsum' hj hj' hdist hY
    hfar hfar' hcomp hstep
  have hx0 : 0 < x := one_pos.trans_le hx; have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hm0 : 0 < x * lam / 4 := by positivity
  have h2m : 2 * (x * lam / 4) ≤ x * lam := by nlinarith [mul_pos hx0 hlam]
  have hSn : 0 ≤ S := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hS Y)
  obtain ⟨cA, cB, hsegm⟩ := hgood.restrict_segment hρ hm0 hr.le h2m (hD.comp pos) (hD'.comp pos')
    hj hj' hdist hΨ hΨ'
  set A := fun ξ => Ψ (pushforwardField j ξ) with hA
  set Bf := fun ξ => Ψ' (pushforwardField j' ξ) with hB
  have hSk (z) : ∑ k, Real.exp (-(r / 4 * D (pos (j k)) z)) ≤ S := (sum_comp_le_sum_of_injective j hj
    (fun b => Real.exp (-(r / 4 * D (pos b) z))) fun b => (Real.exp_pos _).le).trans (hS z)
  have hSk' (z) : ∑ k, Real.exp (-(r / 4 * D' (pos' (j' k)) z)) ≤ S := (sum_comp_le_sum_of_injective j' hj'
    (fun b => Real.exp (-(r / 4 * D' (pos' b) z))) fun b => (Real.exp_pos _).le).trans (hS2 z)
  apply ballExpectation_sub_le_of_covariance_bounds hlaw hρ hp cA cB
  intro v hv0 hv1; set T := segmentInterpolant A Bf v with hT
  obtain ⟨gT, gT'⟩ := hsegm v hv0 hv1
  have Sz := hsz κ P ρ (x * lam / 4) r S p (fun k => pos (j k)) D T hρ hm0 hr hp hD gT hSk
  have Sz' := hsz κ P' ρ (x * lam / 4) r S p (fun k => pos' (j' k)) D' T hρ hm0 hr hp hD' gT' hSk'
  obtain ⟨l1, l2, l3, l4, -, -, -, F, -⟩ := hlaw κ ρ p T hρ hp gT.continuous
  have hl : WeightedResponses.SumBounds.BallLawFacts ρ p T := ⟨l1, l2, l3, l4⟩
  obtain ⟨gH, gH', hBv⟩ := hstep v hv0 hv1
  set G := Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / (x * lam / 4)) + 2) with hGd
  set e := Real.exp (-(r * R / 32)) with hed; have he : 0 < e := Real.exp_pos _
  set Δ : {z // z ∈ M} → BondField κ → ℝ := fun z ζ =>
    θ' (φ z).1 (pushforwardField j' ζ) - θ z.1 (pushforwardField j ζ) with hΔ
  have hsplit (ξ) (hξ : ξ ∈ openPolyball κ ρ) : Bf ξ - A ξ =
      ((∑ z, Δ z ξ) + ∑ z ∈ M'ᶜ, restrictToBlock j' (θ' z) ξ) - ∑ z ∈ Mᶜ, restrictToBlock j (θ z) ξ := by
    have h1 := hsum _ (pushforwardField_mem_openPolyball hρ j hj hξ)
    have h2 := hsum' _ (pushforwardField_mem_openPolyball hρ j' hj' hξ)
    simp only [hA, hB, h1, h2, hΔ, restrictToBlock, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp φ (fun z : {z // z ∈ M'} => θ' z.1 (pushforwardField j' ξ)), Finset.sum_coe_sort M'
      (fun z => θ' z (pushforwardField j' ξ)), Finset.sum_coe_sort M (fun z => θ z (pushforwardField j ξ)),
      ← Finset.sum_add_sum_compl M (fun z => θ z (pushforwardField j ξ)),
      ← Finset.sum_add_sum_compl M' (fun z => θ' z (pushforwardField j' ξ))]
    ring
  have far {d : ℝ} (hd : R / 8 ≤ d) : Real.exp (-(r / 2 * d)) ≤ Real.exp (-(r / 4 * d)) * e := by
    rw [hed, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [(mul_le_mul_of_nonneg_right hd hr.le : (R / 8) * r ≤ d * r)]
  have gH₂ : HasFrozenGradientBound ρ r Aₐ p (fun k => pos' (j' k)) D' Y' T Hb' :=
    ⟨gH'.smooth, gH'.sq_integrable, gH'.grad_sq_integrable, fun k => by
      rw [← hY k]
      exact gH'.grad_norm_le k⟩
  have near := covariance_sum_le (pos := fun k => pos (j k)) (U := c * ε)
    hρ hr hD hm0 hSk hcov gT.exists_kernel hp hl hx0.le F Sz hA0 gH' Finset.univ Subtype.val Δ
    (fun _ => c * ε) (fun _ => by positivity) (by positivity)
    (fun z _ => mul_le_mul_of_nonneg_left
      (exp_neg_mul_le_of_le (by linarith : r / 4 ≤ r / 2) (pseudoMetric_nonneg hD z.1 Y)) (by positivity))
    ((sum_comp_le_sum_of_injective (Subtype.val : {z // z ∈ M} → P) Subtype.val_injective
      (fun z => Real.exp (-(r / 4 * D z Y))) (fun _ => (Real.exp_pos _).le)).trans (hSp Y))
    (fun z => ⟨(contDiffOn_restrictToBlock hρ j' hj' (contDiffOn_one_of_two (hθ' (φ z).1).smooth)).sub
      (contDiffOn_restrictToBlock hρ j hj (contDiffOn_one_of_two (hθ z.1).smooth)), hcomp z⟩)
  have farSum {ι₀ P₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [Fintype P₀] [DecidableEq P₀]
      {pos₀ : ι₀ → P₀} {D₀ : P₀ → P₀ → ℝ} {Y₀ : P₀} {M₀ : Finset P₀}
      (j₀ : κ → ι₀) (hj₀ : Function.Injective j₀) (θ₀ : P₀ → BondField ι₀ → ℝ)
      (hD₀ : IsPseudoMetricOnBonds D₀) (hθ₀ : ∀ z, IsLocalTermAt ρ r c x pos₀ D₀ z (θ₀ z))
      (hS₀ : ∀ z, ∑ k, Real.exp (-(r / 4 * D₀ (pos₀ (j₀ k)) z)) ≤ S) (hSY₀ : ∑ z, Real.exp (-(r / 4 * D₀ z Y₀)) ≤ S)
      (hK₀ : ∃ K, IsUniformlyConvexDecaying ρ (x * lam / 4) r (fun k k' => D₀ (pos₀ (j₀ k)) (pos₀ (j₀ k'))) T K)
      (S₀ : AdmissibleMomentBounds ρ (x * lam / 4) r S p (fun k => pos₀ (j₀ k)) D₀ T)
      (hfar₀ : ∀ z, z ∉ M₀ → R / 8 ≤ D₀ z Y₀)
      (hf₀ : HasFrozenGradientBound ρ r Aₐ p (fun k => pos₀ (j₀ k)) D₀ Y₀ T Hb') :
      IsBoundedContinuousOn κ ρ (fun ξ => ∑ z ∈ M₀ᶜ, restrictToBlock j₀ (θ₀ z) ξ) ∧
      |ballCovariance (cutoffFactor ρ p) T Hb' (fun ξ => ∑ z ∈ M₀ᶜ, restrictToBlock j₀ (θ₀ z) ξ)| ≤
        (x * lam / 4)⁻¹ * Aₐ * S * (c * e * G * S * S) := by
    refine covariance_sum_le (pos := fun k => pos₀ (j₀ k)) (U := c * e)
      hρ hr hD₀ hm0 hS₀ hcov hK₀ hp hl hx0.le F S₀ hA0 hf₀ M₀ᶜ id
      (fun z => restrictToBlock j₀ (θ₀ z)) (fun _ => c) (fun _ => hc0) (by positivity)
      (fun z hz => ?_) ?_ (fun z => ⟨contDiffOn_restrictToBlock hρ j₀ hj₀
        (contDiffOn_one_of_two (hθ₀ z).smooth), fun ξ hξ k => ?_⟩)
    · rw [mul_assoc, mul_comm e]; exact mul_le_mul_of_nonneg_left (far (hfar₀ z (Finset.mem_compl.mp hz))) hc0
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M₀ᶜ) fun z _ _ => (Real.exp_pos _).le).trans hSY₀
    · have hgrad := (hθ₀ z).slope _ (pushforwardField_mem_openPolyball hρ j₀ hj₀ hξ) (j₀ k)
      rw [weightedSqNormNear_pushforwardField j₀ hj₀] at hgrad
      refine (bondGradNorm_restrictToBlock_le hρ j₀ hj₀ (contDiffOn_one_of_two (hθ₀ z).smooth) hξ k).trans ?_
      exact hgrad.trans (mul_le_mul_of_nonneg_left (exp_neg_mul_le_of_le (by linarith : 2 * r ≤ 2 ^ 5 * r)
          (pseudoMetric_nonneg hD₀ (pos₀ (j₀ k)) z)) (by positivity))
  have left := farSum j hj θ hD hθ hSk (hSp Y) gT.exists_kernel Sz hfar gH'
  have right := farSum j' hj' θ' hD' hθ' hSk' (hSp2 Y') gT'.exists_kernel Sz' hfar' gH₂
  have hf := integrable_of_frozen hl gH'; refine ⟨integrable_of_frozen hl gH, hf, hBv, ?_⟩
  have hadd := ballCovariance_sub_right hρ hl hf (near.1.add right.1) right.1
  simp only [add_sub_cancel_right] at hadd
  rw [ballCovariance_congr (fun _ _ => rfl) hsplit,
    ballCovariance_sub_right hρ hl hf (near.1.add right.1) left.1, eq_add_of_sub_eq hadd.symm]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add near.2 right.2)) left.2).trans ?_)
  have hU : c * ε + c * e + c * e ≤ c * (S + 2 + lam) * (ε + e) := by
    linarith only [mul_nonneg hc0 hε, mul_nonneg (mul_nonneg hc0 (add_nonneg hSn hlam.le)) (add_nonneg hε he.le)]
  refine le_trans ?_ (constants_le_freezeGradientConstant (A := Aₐ) hlam hSn hx hc hA0
    (add_nonneg hε he.le) (by positivity) hU)
  exact le_of_eq (by ring)

open ExpectationComparison
theorem frozenExpectationDifferenceBound_holds
    (hgood : AdmissiblePotentialStability) (hsz : AdmissibleMomentBoundsHold) (hcov : covarianceOpenBallsStatement)
    (hlaw : normalizedBallLawIsProbabilityStatement) : frozenExpectationDifferenceBound := by
  intro ι P _ _ _ ρ r S lam x c R A B p pos D Ψ H θ Y Λ hρ hr hlam hx hc hR hA hp hD hΨ hS hSp hθ hsum hΛ
    hstep
  letI : DecidableEq P := Classical.decEq P
  have hx0 : 0 < x := one_pos.trans_le hx; have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hm0 : 0 < x * lam / 4 := by positivity
  have h2m : 2 * (x * lam / 4) ≤ x * lam := by nlinarith [mul_pos hx0 hlam]
  have hSn : 0 ≤ S := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hS Y)
  obtain ⟨hsg, -, hfrz, -⟩ := hgood ι ρ (x * lam / 4) r (x * lam) _ hρ hm0 hr.le (hD.comp pos) h2m
  have gA := hfrz Ψ Λ hΨ
  set Af := frozenPotential Λ (x * lam) Ψ with hAf
  apply ExpectationComparison.ballExpectation_sub_le_of_covariance_bounds hlaw hρ hp gA.continuous hΨ.continuous
  intro v hv0 hv1; set T := segmentInterpolant Af Ψ v with hT
  have gT := hsg Af Ψ v gA hΨ hv0 hv1; have Sz := hsz ι P ρ (x * lam / 4) r S p pos D T hρ hm0 hr hp hD gT hS
  obtain ⟨l1, l2, l3, l4, -, -, -, F, -⟩ := hlaw ι ρ p T hρ hp gT.continuous
  have hl : WeightedResponses.SumBounds.BallLawFacts ρ p T := ⟨l1, l2, l3, l4⟩
  obtain ⟨gH, gC, hB⟩ := hstep v hv0 hv1
  have hoff : ∀ b, b ∉ Λ → R / 2 ≤ D (pos b) Y := fun b hb => le_of_lt (lt_of_not_ge fun h => hb ((hΛ b).mpr h))
  refine ⟨integrable_of_frozen hl gC, integrable_of_frozen hl gH, hB, ?_⟩
  let C := c * (S + 1) + lam; let Rz (z) := R - 4 * D z Y
  have hoffz (z) (b) (hb : b ∉ Λ) : Rz z / 4 ≤ D (pos b) z := by
    unfold Rz; linarith only [hD.triangle (pos b) z Y, hoff b hb, hR]
  have hu : C * Real.exp (-(r * R / 16)) ≤ c * (S + 2 + lam) * Real.exp (-(r * R / 16)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold C; linarith [mul_le_mul_of_nonneg_right hc hlam.le]
  have hsumCov := covariance_sum_le (pos := pos) (U := C * Real.exp (-(r * R / 16)))
    hρ hr hD hm0 hS hcov gT.exists_kernel hp hl hx0.le F Sz hA gH Finset.univ id
    (fun z => FreezingBound.localDefect pos z Λ (x * lam) (θ z))
    (fun z => C * Real.exp (-(r * Rz z / 16))) (fun _ => by unfold C; positivity) (by unfold C; positivity)
    (fun z _ => by
      rw [mul_assoc C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by unfold C; positivity)
      apply Real.exp_le_exp.mpr; simp only [Rz, id_eq]
      exact le_of_eq (by ring))
    (hSp Y) (fun z => FreezingBound.localDefect_bounds hρ hr hc0 hx0.le hlam.le hSn hD hS (hθ z) (hoffz z))
  rw [ballCovariance_congr (g := fun η => Ψ η - Af η) (fun _ _ => rfl)
    (fun η hη => FreezingBound.potential_sub_frozenPotential_eq_sum (μ := x * lam) (Λ := Λ) pos hρ hsum hη)]
  exact hsumCov.2.trans (constants_le_freezeGradientConstant hlam hSn hx hc hA
    (Real.exp_pos _).le (by unfold C; positivity) hu)
end YangMills.Construction.Freezing
end
