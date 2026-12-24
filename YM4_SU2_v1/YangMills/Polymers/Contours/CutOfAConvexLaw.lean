import YangMills.Polymers.Bounds.CovarianceOnTheOpenBalls
import YangMills.Polymers.Contours.LawsOnProductsOfBalls
open MeasureTheory
namespace YangMills.Construction.ClusterExpansionOfAStep
open ColdStepAtMirrorFrames
def SharedMarginalMeanBound : Prop :=
  ∀ (ι ι' ι₀ : Type) [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι₀] [DecidableEq ι₀]
    (ρ m κ A O c C₁ : ℝ) (d : ι → ι → ℝ) (d' : ι' → ι' → ℝ)
    (Ψ : BondField ι → ℝ) (Ψ' : BondField ι' → ℝ) (K : ι → ι → ℝ) (K' : ι' → ι' → ℝ) (p : ℝ → ℝ)
    (j : ι₀ → ι) (j' : ι₀ → ι'),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsPseudoMetricOnBonds d' →
    Function.Injective j → Function.Injective j' → (∀ a b, d (j a) (j b) = d' (j' a) (j' b)) →
    IsUniformlyConvexDecaying ρ m κ d Ψ K → IsUniformlyConvexDecaying ρ m κ d' Ψ' K' →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ A * m) →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K' b b' * Real.exp (κ * d' b b') ≤ A * m) → 2 * m ≤ c →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ b η ≤ C₁) →
    (∀ η : BondField ι', (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ' b η ≤ C₁) →
    ∀ (Z : Finset ι₀) (F : BondField ι₀ → ℝ) (B : ι₀ → ℝ), Measurable F →
      (∀ ξ ξ' : BondField ι₀, (∀ a ∈ Z, ξ a = ξ' a) → F ξ = F ξ') →
      (∀ ξ ξ' : BondField ι₀, (∀ a, ‖ξ a‖ < ρ) → (∀ a, ‖ξ' a‖ < ρ) → |F ξ - F ξ'| ≤ O) →
      (∀ ξ : BondField ι₀, (∀ a, ‖ξ a‖ < ρ) → ∀ a,
        bondGradNorm (fun ζ => Ψ' (LocalCalculus.pushforwardFieldCLM j' ζ) - Ψ (LocalCalculus.pushforwardFieldCLM j ζ)) a ξ ≤ B a) →
      |ballExpectation (cutoffFactor ρ p) Ψ (fun η => F fun a => η (j a)) -
          ballExpectation (cutoffFactor ρ p) Ψ' (fun η => F fun a => η (j' a))| ≤
        4 * ρ * (1 + A) * O *
          (∑ a ∈ Z, ∑ b, restrictedGradBound ρ c C₁ (Finset.univ.image j) K b * Real.exp (-(κ * d (j a) b)) +
            ∑ a ∈ Z, ∑ b, restrictedGradBound ρ c C₁ (Finset.univ.image j') K' b * Real.exp (-(κ * d' (j' a) b)) +
            ∑ a ∈ Z, ∑ a', B a' * Real.exp (-(κ * d (j a) (j a'))))

open BallLaws
namespace SharedMarginal
set_option linter.unusedSectionVars false
variable {ι ι₀ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀] {ρ m κ A : ℝ}
theorem kernel_exp_sum_comp_le {d : ι → ι → ℝ} {d₀ : ι₀ → ι₀ → ℝ} {Ψ : BondField ι → ℝ}
    {K : ι → ι → ℝ} {j : ι₀ → ι} (hρ : 0 < ρ) (hj : Function.Injective j) (hd₀ : ∀ a b, d₀ a b = d (j a) (j b))
    (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (hA : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp
    (κ * d b b') ≤ A * m) (a : ι₀) : ∑ a' ∈ Finset.univ.erase a, K (j a) (j a') * Real.exp (κ * d₀ a a') ≤ A * m := by
  refine le_trans ?_ (hA (j a)); simp only [hd₀]
  refine FinitePowerEstimates.sum_comp_le_of_injOn (g := fun b => K (j a) b * Real.exp (κ * d (j a) b)) hj.injOn ?_
    (fun b _ => mul_nonneg (kernel_nonneg hρ H _ _) (Real.exp_pos _).le)
  exact fun a' ha' => Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp ha').1 (hj e), Finset.mem_univ _⟩
end SharedMarginal
namespace RestrictedLaw
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ m κ : ℝ}
theorem fderiv_restriction_difference_le {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ} (hρ : 0 < ρ)
    (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (X : Finset ι) {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ) (b : ι)
    (e : BondVector) : |fderiv ℝ Ψ η (bondVariation b e) - fderiv ℝ Ψ (restrictCLM X η) (bondVariation b e)| ≤
      ρ * (∑ b' ∈ Finset.univ \ X, K b b') * ‖e‖ := by
  have hX := restrictCLM_mem (X := X) hρ hη
  refine (LocalCalculus.abs_bondPartialDeriv_sub_le_hessian_sum (A := Ψ)
    (restrictCLM X η) η b e (K b) (fun _ _ => (H.smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt)
    (fun t ht b' e' => H.kernel _
      ((LocalCalculus.convex_openPolyball (ι := ι) hρ).add_smul_sub_mem hX hη ht) b b' e e')).trans ?_
  rw [← Finset.sum_sdiff (Finset.subset_univ X), Finset.mul_sum, Finset.sum_mul]
  have hzero : ∑ x ∈ X, K b x * ‖e‖ * ‖η x - restrictCLM X η x‖ = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [restrictCLM_apply, restrictToSet, hx]
  rw [hzero, add_zero]; refine Finset.sum_le_sum fun x hx => ?_
  rw [restrictCLM_apply, restrictToSet, if_neg (Finset.mem_sdiff.mp hx).2, sub_zero]
  have hK := kernel_nonneg hρ H b x
  calc
    _ ≤ K b x * ‖e‖ * ρ := mul_le_mul_of_nonneg_left (hη x).le (by positivity)
    _ = _ := by ring
end RestrictedLaw
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.ConvexMeasures
open ColdStepAtMirrorFrames
open ClusterExpansionOfAStep.BallLaws (fderiv_comp_affine restrictCLM_apply isUniformlyConvexDecaying_convexComb)
open LocalCovariance in
theorem covarianceLocalMeasurableBound_holds (hI : covarianceSupNormBound) (hrim : CutoffFactorIsRadialCutoff)
    (hlaw : ConvexObservables.normalizedBallLawIsProbabilityStatement) : covarianceLocalMeasurableBound := by
  intro ι _ _ ρ m κ A O d Ψ K p hρ hm hκ hp hd hC hA X F G B hF hread hosc hG hB; have hr := hrim ρ p hρ hp
  have h0 (b) : ‖(0 : BondField ι) b‖ < ρ := by simpa using hρ
  have hB0 (b) : 0 ≤ B b := (norm_nonneg _).trans (hB 0 h0 b)
  have hO0 : 0 ≤ O := (abs_nonneg _).trans (hosc 0 0 h0 h0)
  have hΨ : Continuous Ψ := hC.smooth.continuous; have hGc : Continuous G := hG.continuous
  have hon0 : SupportedInBalls X ρ (0 : BondField ι) := ⟨fun _ _ => rfl, fun b _ => h0 b⟩
  set c := conditionalExpectation X ρ p Ψ G 0 with hc; set φ := F 0 with hφ
  set S := ∑ b ∈ X, B b * ρ + m⁻¹ * ∑ b' : LocalCovariance.Complement X,
      ∑ b'' : LocalCovariance.Complement X, B b' * Real.exp (-(κ * d b' b'')) * ∑ b ∈ X, K b'' b * ρ with hS
  -- Interpolate between the two conditional laws, changing the test along
  -- with the potential. The same comparison applies as for frozen fields.
  have hQ (ξ) (hξ : SupportedInBalls X ρ ξ) : |conditionalExpectation X ρ p Ψ G ξ - c| ≤ S := by
    have hd' := hd.comp (fun b : LocalCovariance.Complement X => b.val)
    have H₀ := restrict_complement hρ hκ hd hC hon0
    have H₁ := restrict_complement hρ hκ hd hC hξ
    have shift (w : BondField ι) : ContDiff ℝ 1 fun z => G (w + extendByZero X z) :=
      hG.comp (contDiff_const.add (extendByZero X).contDiff)
    unfold S c conditionalExpectation
    apply Freezing.ExpectationComparison.ballExpectation_sub_le_of_covariance_bounds
      hlaw hρ hp H₀.smooth.continuous H₁.smooth.continuous
    intro v hv₀ hv₁; have H := isUniformlyConvexDecaying_convexComb hv₀ hv₁ H₀ H₁
    have hcT := H.smooth.continuous; obtain ⟨_, _, hi, _⟩ := hlaw _ ρ p _ hρ hp hcT
    have he (a b : BondField (LocalCovariance.Complement X) → ℝ) :
        segmentInterpolant a b v = fun z => (1 - v) * a z + v * b z := funext fun _ => add_comm _ _
    simp only [he]
    refine ⟨(hi _).mpr (integrable_mul_ballDensity hρ hr hcT (shift 0).continuous),
      (hi _).mpr (integrable_mul_ballDensity hρ hr hcT (shift ξ).continuous), ?_, ?_⟩
    · refine CutoffExpectation.abs_le (Finset.sum_nonneg fun b _ => mul_nonneg (hB0 b) (by positivity)) (fun z hz => ?_)
      have h₀ := shift_norm_lt hon0 hz; have h₁ := shift_norm_lt hξ hz
      refine (LocalCalculus.abs_sub_le_sum_bondGradNorm hρ hG.contDiffOn h₁ h₀ B
        (fun _ ht => hB _ ((LocalCalculus.convex_openPolyball (ι := ι) hρ).add_smul_sub_mem h₀ h₁ ht))).trans ?_
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, add_sub_cancel_right]
      rw [← Finset.sum_subset (f := fun b => B b * ‖ξ b‖) (Finset.subset_univ X)
        (fun b _ hb => by simp [hξ.vanishes b hb])]
      exact Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hξ.norm_lt b hb).le (hB0 b)
    · refine hI _ ρ m κ _ _ _ p hρ hm hκ hp hd' H _ _ (fun b => B b) (fun b' => ∑ b ∈ X, K b' b * ρ) (shift ξ)
        ((H₁.smooth.sub H₀.smooth).of_le (by norm_num)) ?_ ?_
      · intro z hz b; rw [bondGradNorm_comp_shift (hG.differentiable (by norm_num))]
        exact hB _ (shift_norm_lt hξ hz) b
      · intro z hz b
        have hz₀ : ClusterExpansionOfAStep.BallLaws.restrictCLM Xᶜ (ξ + extendByZero X z) =
            0 + extendByZero X z := funext fun u => by
          rw [restrictCLM_apply]; by_cases hu : u ∈ X
          · simp [ClusterExpansionOfAStep.restrictToSet, hu, extendByZero_apply_mem X hu]
          · simp [ClusterExpansionOfAStep.restrictToSet, hu, hξ.vanishes u hu]
        refine LocalCalculus.bondGradNorm_le_of_forall
          (Finset.sum_nonneg fun i _ => mul_nonneg (kernel_nonneg hρ hC _ _) hρ.le) fun e => ?_
        rw [fderiv_fun_sub (H₁.smooth.differentiable (by norm_num) z)
          (H₀.smooth.differentiable (by norm_num) z), _root_.sub_apply,
          fderiv_comp_affine (hC.smooth.differentiable (by norm_num)),
          fderiv_comp_affine (hC.smooth.differentiable (by norm_num)),
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          show extendByZero X (bondVariation b e) = bondVariation b.val e from extendByZero_single X b e]
        have h := ClusterExpansionOfAStep.RestrictedLaw.fderiv_restriction_difference_le hρ hC Xᶜ
          (shift_norm_lt hξ hz) b e
        rwa [hz₀, ← Finset.compl_eq_univ_sdiff, compl_compl, mul_comm ρ, Finset.sum_mul] at h
  have hSle := oscillation_sum_le (X := X) hρ hm hκ hd (kernel_nonneg hρ hC) hC.symm hB0 hA
  set ϱ := ballDensity (cutoffFactor ρ p) Ψ with hϱd
  have hZ : 0 < ∫ η, ϱ η := integral_ballDensity_pos hρ hr hΨ
  set Z := ∫ η, ϱ η with hZd
  have hϱi : Integrable ϱ :=
    (continuous_ballDensity hr hΨ).integrable_of_hasCompactSupport (hasCompactSupport_ballDensity hρ Ψ)
  have hF1 : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |F η - φ| ≤ O := fun η hη => hosc η 0 hη h0
  have hF2 (η : BondField ι) (hη : ∀ b, ‖η b‖ < ρ) : |F η| ≤ |φ| + O := by
    linarith [hF1 η hη, abs_sub_abs_le_abs_sub (F η) φ]
  have iFG : Integrable fun η => F η * G η * ϱ η := integrable_mul_mul_ballDensity hρ hr hΨ hF hF2 hGc
  have iF : Integrable fun η => F η * ϱ η := by
    simpa using integrable_mul_mul_ballDensity (h := fun _ => (1 : ℝ)) hρ hr hΨ hF hF2 continuous_const
  have iG : Integrable fun η => G η * ϱ η := integrable_mul_ballDensity hρ hr hΨ hGc
  let μ := ballExpectation (cutoffFactor ρ p) Ψ F; have hμ : μ * Z = ∫ η, F η * ϱ η := div_mul_cancel₀ _ hZ.ne'
  have hcenter (η) (hη : ∀ b, ‖η b‖ < ρ) : |F η - μ| ≤ O := by
    have hb := CutoffExpectation.abs_le (p := p) (Ψ := Ψ) (f := fun ζ => F η - F ζ) hO0 (fun ζ hζ => hosc η ζ hη hζ)
    unfold ballExpectation at hb; simp only [sub_mul] at hb
    rwa [integral_sub (hϱi.const_mul _) iF, integral_const_mul, sub_div, mul_div_cancel_right₀ _ hZ.ne'] at hb
  have hbound := abs_integral_mul_sub_le (X := X) (T := fun η => F η - μ)
    (c := c) (S := S) hρ hr hΨ hGc (hF.sub measurable_const) (fun η η' h => by simp only [hread η η' h]) hcenter hQ
  have hcov : ballCovariance (cutoffFactor ρ p) Ψ F G = (∫ η, (F η - μ) * (G η - c) * ϱ η) / Z := by
    have hi : Integrable fun η => (F η - μ) * G η * ϱ η := by
      simpa only [sub_mul, mul_assoc μ] using! iFG.sub (iG.const_mul μ)
    have hj : Integrable fun η => (F η - μ) * ϱ η := by simpa only [sub_mul] using! iF.sub (hϱi.const_mul μ)
    have hzero : ∫ η, (F η - μ) * ϱ η = 0 := by
      simp only [sub_mul]; rw [integral_sub iF (hϱi.const_mul _), integral_const_mul, ← hμ, sub_self]
    have hprod (η) : (F η - μ) * (G η - c) * ϱ η = (F η - μ) * G η * ϱ η - c * ((F η - μ) * ϱ η) := by ring
    simp only [hprod]; rw [integral_sub hi (hj.const_mul _), integral_const_mul, hzero, mul_zero, sub_zero]
    simp only [sub_mul, mul_assoc μ]
    rw [integral_sub iFG (iG.const_mul _), integral_const_mul, sub_div, mul_div_assoc]; rfl
  rw [hcov, abs_div, abs_of_pos hZ]; refine ((div_le_iff₀ hZ).mpr hbound).trans ?_
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hQ 0 hon0)
  calc O * S ≤ 4 * O * S := by nlinarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSle (by positivity : 0 ≤ 4 * O)).trans_eq (by ring)
end YangMills.Construction.ConvexMeasures

namespace YangMills.Construction.ClusterExpansionOfAStep.ConvexLawSegment
open ColdStepAtMirrorFrames
set_option linter.unusedSectionVars false
open BallLaws in
theorem convexLawSegmentBound_of_covariance (hlaw : ConvexObservables.normalizedBallLawIsProbabilityStatement)
    (hcov : ConvexMeasures.covarianceLocalMeasurableBound) : ConvexLawSegmentBound := by
  intro ι _ _ ρ m κ A O d Ψ₀ Ψ₁ K₀ K₁ p hρ hm hκ hp hd H₀ H₁ hA₀ hA₁ Z F B hF hFZ hFO hB
  refine le_trans (Freezing.ExpectationComparison.ballExpectation_sub_le_of_covariance_bounds
    (B := 0) hlaw hρ hp H₀.smooth.continuous H₁.smooth.continuous (@fun v hv0 hv1 => ?_)) (zero_add _).le
  have hmix := isUniformlyConvexDecaying_convexComb hv0 hv1 H₀ H₁
  rw [show (fun ζ => (1 - v) * Ψ₀ ζ + v * Ψ₁ ζ) = segmentInterpolant Ψ₀ Ψ₁ v from
    funext fun ζ => add_comm _ _] at hmix
  obtain ⟨hpr, _, _, hae, _⟩ := hlaw ι ρ p _ hρ hp hmix.smooth.continuous
  have hi : Integrable F (ConvexObservables.normalizedBallLaw (cutoffFactor ρ p) (segmentInterpolant Ψ₀ Ψ₁ v)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable (|F 0| + O) (hae.mono fun η hη => ?_)
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (F η) (F 0), hFO η 0 hη (LocalCalculus.zero_mem_openPolyball hρ)]
  refine ⟨hi, hi, by simp [ballExpectation], hcov ι ρ m κ A O d _ _ p hρ hm hκ hp hd hmix ?_ Z F _ B
    hF hFZ hFO ((H₁.smooth.sub H₀.smooth).of_le (by norm_num)) hB⟩
  intro b; simp only [add_mul, mul_assoc (1 - v), mul_assoc v, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hA₀ b) (sub_nonneg.mpr hv1))
    (mul_le_mul_of_nonneg_left (hA₁ b) hv0)).trans_eq (by ring)
end YangMills.Construction.ClusterExpansionOfAStep.ConvexLawSegment

namespace YangMills.Construction.ConvexDecoupling
open ClusterExpansionOfAStep ColdStepAtMirrorFrames ClusterExpansionOfAStep.BallLaws
set_option linter.unusedSectionVars false
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] {ρ m κ : ℝ}
theorem sum_kernel_with_diagonal_le {d K : ι → ι → ℝ} {c Bd : ℝ}
    (hA : ∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ Bd) (b : ι) :
    ∑ b' ∈ Finset.univ.erase b, (K b b' + if b = b' then c else 0) * Real.exp (κ * d b b') ≤ Bd := by
  refine le_trans (Finset.sum_le_sum fun b' hb' => ?_) (hA b)
  have h : b ≠ b' := fun e => (Finset.mem_erase.mp hb').1 e.symm; simp [h]
theorem fderiv_sub_splitPotential {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (c : ℝ) (I : Finset α)
    (Lam : α → Finset ι) (η a : BondField ι) : fderiv ℝ (fun ζ => Ψ ζ - splitPotential c I Lam Ψ ζ) η a =
      fderiv ℝ Ψ η a - ∑ i ∈ I, fderiv ℝ Ψ (restrictCLM (Lam i) η) (restrictCLM (Lam i) a) -
        c * ∑ x ∈ Finset.univ \ I.biUnion Lam, inner ℝ (η x) (a x) := by
  rw [fderiv_fun_sub (h.differentiable (by norm_num) η)
    ((contDiff_splitPotential h c I Lam).differentiable (by norm_num) η),
    _root_.sub_apply, fderiv_splitPotential h, gaussianOn_fderiv]
  simp_rw [fderiv_comp_clm h]; ring
theorem bondGradNorm_sub_splitPotential_le {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ} {c C₁ : ℝ}
    (hρ : 0 < ρ) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (hc : 0 ≤ c)
    (hf : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ b η ≤ C₁) {I : Finset α}
    {Lam : α → Finset ι} (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Lam i) (Lam j)) {B : ι → ℝ}
    (hB1 : ∀ i ∈ I, ∀ b ∈ Lam i, ρ * ∑ b' ∈ Finset.univ \ Lam i, K b b' ≤ B b)
    (hB2 : ∀ b, (∀ i ∈ I, b ∉ Lam i) → C₁ + c * ρ ≤ B b) {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ) (b : ι) :
    bondGradNorm (fun ζ => Ψ ζ - splitPotential c I Lam Ψ ζ) b η ≤ B b := by
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hf η hη b)
  open Classical in rcases Decidable.em (∃ i ∈ I, b ∈ Lam i) with ⟨i, hi, hbi⟩ | hb
  · have hS : 0 ≤ ∑ b' ∈ Finset.univ \ Lam i, K b b' := Finset.sum_nonneg fun b' _ => kernel_nonneg hρ H b b'
    refine le_trans (LocalCalculus.bondGradNorm_le_of_forall (mul_nonneg hρ.le hS) fun e => ?_) (hB1 i hi b hbi)
    rw [fderiv_sub_splitPotential H.smooth, sum_inner_bondVariation]
    have hoff : b ∉ Finset.univ \ I.biUnion Lam := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]; exact Finset.mem_biUnion.mpr ⟨i, hi, hbi⟩
    rw [if_neg hoff, mul_zero, sub_zero]
    have hone : ∑ j ∈ I, fderiv ℝ Ψ (restrictCLM (Lam j) η) (restrictCLM (Lam j) (bondVariation b e)) =
        fderiv ℝ Ψ (restrictCLM (Lam i) η) (bondVariation b e) := by
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [restrictCLM_bondVariation, if_pos hbi]
      · intro j hj hji; have : b ∉ Lam j := fun h => Finset.disjoint_left.mp (hdis j hj i hi hji) h hbi
        rw [restrictCLM_bondVariation, if_neg this, map_zero]
    exact hone.symm ▸ RestrictedLaw.fderiv_restriction_difference_le hρ H (Lam i) hη b e
  · have hb' : ∀ i ∈ I, b ∉ Lam i := fun i hi h => hb ⟨i, hi, h⟩
    have hbS : b ∈ Finset.univ \ I.biUnion Lam := by
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists, not_and] using! hb'
    refine le_trans (LocalCalculus.bondGradNorm_le_of_forall (by positivity) fun e => ?_) (hB2 b hb')
    rw [fderiv_sub_splitPotential H.smooth, sum_inner_bondVariation, if_pos hbS]
    have hz : ∑ j ∈ I, fderiv ℝ Ψ (restrictCLM (Lam j) η) (restrictCLM (Lam j) (bondVariation b e)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [restrictCLM_bondVariation, if_neg (hb' j hj), map_zero]
    rw [hz, sub_zero]; have h1 := LocalCalculus.abs_fderiv_bondVariation_le Ψ b η e
    have h2 : |inner ℝ (η b) e| ≤ ρ * ‖e‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_; gcongr
      exact (hη b).le
    calc |fderiv ℝ Ψ η (bondVariation b e) - c * inner ℝ (η b) e|
        ≤ |fderiv ℝ Ψ η (bondVariation b e)| + |c * inner ℝ (η b) e| := abs_sub _ _
      _ ≤ C₁ * ‖e‖ + c * (ρ * ‖e‖) := by
          rw [abs_mul, abs_of_nonneg hc]; gcongr
          exact h1.trans (by gcongr; exact hf η hη b)
      _ = (C₁ + c * ρ) * ‖e‖ := by ring
end YangMills.Construction.ConvexDecoupling

namespace YangMills.Construction.ClusterExpansionOfAStep
open ColdStepAtMirrorFrames
namespace RestrictedLaw
open BallLaws ConvexDecoupling
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ m κ : ℝ}
theorem bondGradNorm_sub_restrictedPotential_le {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    {c C₁ : ℝ} (hρ : 0 < ρ) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (hc : 0 ≤ c) (hf : ∀ η : BondField ι,
    (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm Ψ b η ≤ C₁) (X : Finset ι) {η : BondField ι} (hη : ∀ b, ‖η b‖ < ρ)
    (b : ι) : bondGradNorm (fun ζ => Ψ ζ - restrictedPotential c X Ψ ζ) b η ≤ restrictedGradBound ρ c C₁ X K b := by
  -- A restriction is the split with just one retained set.
  rw [restrictedPotential_eq_split]
  refine bondGradNorm_sub_splitPotential_le (I := {()}) (Lam := fun _ => X)
    (B := restrictedGradBound ρ c C₁ X K) hρ H hc hf ?_ ?_ ?_ hη b
  · exact fun i _ j _ h => False.elim (h (Subsingleton.elim i j))
  · intro _ _ b hb; simp [restrictedGradBound, hb]
  · intro b hb; simp [restrictedGradBound, hb () (Finset.mem_singleton_self _)]
end RestrictedLaw
open BallLaws SharedMarginal ConvexDecoupling
theorem sharedMarginalMeanBound (hseg : ConvexLawSegmentBound) : SharedMarginalMeanBound := by
  intro ι ι' ι₀ _ _ _ _ _ _ ρ m κ A O c C₁ d d' Ψ Ψ' K K' p j j' hρ hm hκ hp hd hd' hj hj' h₀' H H' hA hA' hc
    hf hf' Z F B hF hFZ hFO hB
  -- Both comparison legs use the same cut, with the Gaussian complement
  -- integrated out to give a law on the common coordinates.
  have cut {J : Type} [Fintype J] [DecidableEq J] {D : J → J → ℝ} {P : BondField J → ℝ}
      {M : J → J → ℝ} {i : ι₀ → J} (hD : IsPseudoMetricOnBonds D) (hi : Function.Injective i)
      (hP : IsUniformlyConvexDecaying ρ m κ D P M)
      (hM : ∀ b, ∑ b' ∈ Finset.univ.erase b, M b b' * Real.exp (κ * D b b') ≤ A * m)
      (hG : ∀ η, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm P b η ≤ C₁) :
      |ballExpectation (cutoffFactor ρ p) P (fun η => F fun a => η (i a)) -
        ballExpectation (cutoffFactor ρ p) (fun ξ => P (LocalCalculus.pushforwardFieldCLM i ξ)) F| ≤
        4 * ρ * (1 + A) * O *
          ∑ a ∈ Z, ∑ b, restrictedGradBound ρ c C₁ (Finset.univ.image i) M b * Real.exp (-(κ * D (i a) b)) := by
    set X := Finset.univ.image i with hX
    have hcut := hseg J ρ m κ A O D (restrictedPotential c X P) P _ M p hρ hm hκ hp hD
      (isUniformlyConvexDecaying_restrictedPotential hρ hm hD hP hc X) hP (sum_kernel_with_diagonal_le hM) hM
      (Z.image i) (fun η => F fun a => η (i a)) (restrictedGradBound ρ c C₁ X M)
      (hF.comp (Measurable.of_eval fun a => measurable_pi_apply (i a)))
      (fun η η' h => hFZ _ _ fun a ha => h _ (Finset.mem_image_of_mem i ha))
      (fun η η' h h' => hFO _ _ (fun a => h _) fun a => h' _)
      (fun η hη b => RestrictedLaw.bondGradNorm_sub_restrictedPotential_le hρ hP (by linarith) hG X hη b)
    rw [Finset.sum_image fun _ _ _ _ e => hi e] at hcut; refine le_trans (le_of_eq ?_) hcut
    apply congrArg (fun t => |ballExpectation (cutoffFactor ρ p) P (fun η => F fun a => η (i a)) - t|)
    symm; have memX (a) : i a ∈ X := Finset.mem_image_of_mem i (Finset.mem_univ a)
    let g : ι₀ ≃ {b // b ∈ X} :=
      Equiv.ofBijective (fun a => ⟨i a, memX a⟩) ⟨fun a a' h => hi (Subtype.ext_iff.mp h), by
        rintro ⟨b, hb⟩; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨a, rfl⟩⟩
    have hfr : restrictedPotential c X P = frozenPotential X c P := funext fun η => by
      rw [frozenPotential, halfSqNormOn, restrictedPotential, Finset.compl_eq_univ_sdiff, Finset.mul_sum]; rfl
    rw [hfr]; refine FrozenPotentialFactorization.expectation_frozenPotential X g c (cutoffFactor ρ p) P F ?_
    exact (ConvexMeasures.LocalCovariance.integral_ballDensity_pos hρ (cutoffFactor_isRadialCutoff ρ p hρ hp)
      (Ψ := fun ζ : BondField {b // b ∉ X} => ∑ b, c / 2 * ‖ζ b‖ ^ 2) (by fun_prop)).ne'
  have mid := hseg ι₀ ρ m κ A O (fun a b => d (j a) (j b))
    (fun ξ => Ψ (LocalCalculus.pushforwardFieldCLM j ξ)) (fun ξ => Ψ' (LocalCalculus.pushforwardFieldCLM j' ξ))
    _ _ p hρ hm hκ hp (hd.comp j)
    (isUniformlyConvexDecaying_comp_injection hρ hκ (LocalCalculus.pseudoMetric_nonneg hd) hj (fun _ _ => rfl) H)
    (isUniformlyConvexDecaying_comp_injection hρ hκ (LocalCalculus.pseudoMetric_nonneg hd') hj' h₀' H')
    (kernel_exp_sum_comp_le hρ hj (fun _ _ => rfl) H hA) (kernel_exp_sum_comp_le hρ hj' h₀' H' hA') Z F B hF hFZ hFO hB
  rw [abs_sub_comm] at mid
  have right := cut hd' hj' H' hA' hf'; rw [abs_sub_comm] at right
  refine (abs_sub_le _ _ _).trans ((add_le_add (cut hd hj H hA hf)
    ((abs_sub_le _ _ _).trans (add_le_add mid right))).trans_eq ?_)
  ring
end YangMills.Construction.ClusterExpansionOfAStep
