import YangMills.Polymers.Frames.CalculusOfLocalTerms
namespace YangMills.Construction.ClusterExpansionOfAStep
open ColdStepAtMirrorFrames
def ConvexLawSegmentBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ A O : ℝ) (d : ι → ι → ℝ)
    (Ψ₀ Ψ₁ : BondField ι → ℝ) (K₀ K₁ : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d →
    IsUniformlyConvexDecaying ρ m κ d Ψ₀ K₀ → IsUniformlyConvexDecaying ρ m κ d Ψ₁ K₁ →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K₀ b b' * Real.exp (κ * d b b') ≤ A * m) →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K₁ b b' * Real.exp (κ * d b b') ≤ A * m) →
    ∀ (Z : Finset ι) (F : BondField ι → ℝ) (B : ι → ℝ), Measurable F →
      (∀ η η' : BondField ι, (∀ b ∈ Z, η b = η' b) → F η = F η') →
      (∀ η η' : BondField ι, (∀ b, ‖η b‖ < ρ) → (∀ b, ‖η' b‖ < ρ) → |F η - F η'| ≤ O) →
      (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm (fun ζ => Ψ₁ ζ - Ψ₀ ζ) b η ≤ B b) →
      |ballExpectation (cutoffFactor ρ p) Ψ₁ F - ballExpectation (cutoffFactor ρ p) Ψ₀ F| ≤
        4 * ρ * (1 + A) * O * ∑ b ∈ Z, ∑ b', B b' * Real.exp (-(κ * d b b'))
end YangMills.Construction.ClusterExpansionOfAStep

namespace YangMills.Construction.ConvexMeasures
open ColdStepAtMirrorFrames
def covarianceSupNormBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    ∀ (f g : BondField ι → ℝ) (Bf Bg : ι → ℝ), ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm f b η ≤ Bf b) →
      (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm g b η ≤ Bg b) →
      |ballCovariance (cutoffFactor ρ p) Ψ f g| ≤ m⁻¹ * ∑ b, ∑ b', Bf b * Real.exp (-(κ * d b b')) * Bg b'

def covarianceLocalMeasurableBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ A O : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    (∀ b, ∑ b' ∈ Finset.univ.erase b, K b b' * Real.exp (κ * d b b') ≤ A * m) →
    ∀ (X : Finset ι) (F G : BondField ι → ℝ) (B : ι → ℝ), Measurable F →
      (∀ η η' : BondField ι, (∀ b ∈ X, η b = η' b) → F η = F η') →
      (∀ η η' : BondField ι, (∀ b, ‖η b‖ < ρ) → (∀ b, ‖η' b‖ < ρ) → |F η - F η'| ≤ O) →
      ContDiff ℝ 1 G → (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ b, bondGradNorm G b η ≤ B b) →
      |ballCovariance (cutoffFactor ρ p) Ψ F G| ≤ 4 * ρ * (1 + A) * O * ∑ b ∈ X, ∑ b', B b' * Real.exp (-(κ * d b b'))
end YangMills.Construction.ConvexMeasures

namespace YangMills.Construction.ConvexBallLaws
open ColdStepAtMirrorFrames
def SecondMomentBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ W : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ), 0 < ρ → 0 < m → 0 ≤ κ →
    IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) → ∀ b₀ : ι, ballExpectation (cutoffFactor ρ p) Ψ
    (fun η => ‖η b₀‖ ^ 2) ≤ 6 * W / m + (m ^ 2)⁻¹ * ∑ b, Real.exp (-(2 * κ * d b b₀)) * bondGradNorm Ψ b 0 ^ 2
end YangMills.Construction.ConvexBallLaws

namespace YangMills.Construction
open YangMills.Construction.ColdStepAtMirrorFrames
namespace ConvexMeasures.LocalCovariance
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ}
theorem kernel_nonneg {m κ : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    (hρ : 0 < ρ) (hC : IsUniformlyConvexDecaying ρ m κ d Ψ K) (b b' : ι) : 0 ≤ K b b' := by
  have h0 (c) : ‖(0 : BondField ι) c‖ < ρ := by simpa using hρ
  have e : ‖(EuclideanSpace.single 0 1 : BondVector)‖ = 1 := by simp
  have := hC.kernel 0 h0 b b' (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
  rw [e, mul_one, mul_one] at this; exact (abs_nonneg _).trans this
end ConvexMeasures.LocalCovariance
namespace ClusterExpansionOfAStep
namespace BallLaws
variable {ι : Type} [Fintype ι]
theorem differentiable_fderiv_apply {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (u : BondField ι) :
    Differentiable ℝ fun ζ => fderiv ℝ Ψ ζ u :=
  ((h.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const).differentiable (by norm_num)
theorem fderiv_comp_clm {ι₀ : Type} [Fintype ι₀] {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ)
    (T : BondField ι₀ →L[ℝ] BondField ι) (ζ u : BondField ι₀) :
    fderiv ℝ (fun η => Ψ (T η)) ζ u = fderiv ℝ Ψ (T ζ) (T u) := by
  exact congrArg (fun D : BondField ι₀ →L[ℝ] ℝ => D u)
    (((h.differentiable (by norm_num) (T ζ)).hasFDerivAt.comp ζ T.hasFDerivAt).fderiv)
theorem fderiv_comp_affine {ι₀ : Type} [Fintype ι₀] {Φ : BondField ι → ℝ} (hΦ : Differentiable ℝ Φ)
    (T : BondField ι₀ →L[ℝ] BondField ι) (w : BondField ι) (z : BondField ι₀) : fderiv ℝ (fun z => Φ (w + T z)) z =
    (fderiv ℝ Φ (w + T z)).comp T := ((hΦ _).hasFDerivAt.comp z (T.hasFDerivAt.const_add w)).fderiv
theorem secondDerivAlong_comp_affine {ι₀ : Type} [Fintype ι₀] {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ)
    (T : BondField ι₀ →L[ℝ] BondField ι) (w : BondField ι) (z u v : BondField ι₀) :
    secondDerivAlong (fun z => Ψ (w + T z)) z u v = secondDerivAlong Ψ (w + T z) (T u) (T v) := by
  unfold secondDerivAlong
  simp_rw [fderiv_comp_affine (h.differentiable (by norm_num)) T w, ContinuousLinearMap.comp_apply]
  rw [fderiv_comp_affine (differentiable_fderiv_apply h (T u)) T w]; rfl
end BallLaws
namespace SharedMarginal
open BallLaws LocalCalculus
variable {ι ι₀ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀] {ρ m κ : ℝ}
theorem sum_norm_sq_pushforwardField {j : ι₀ → ι} (hj : Function.Injective j) (ξ : BondField ι₀) :
    ∑ b, ‖pushforwardField j ξ b‖ ^ 2 = ∑ a, ‖ξ a‖ ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hj h)]; simp only [pushforwardField_apply_image j hj]
  · intro b _ hb; have : ∀ a, j a ≠ b := fun a e => hb (by simp [← e])
    simp [pushforwardField_apply_of_not_mem_range j ξ b this]
theorem isUniformlyConvexDecaying_comp_affine {d : ι → ι → ℝ} {d₀ : ι₀ → ι₀ → ℝ} {Ψ : BondField ι → ℝ}
    {K : ι → ι → ℝ} {j : ι₀ → ι} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hd : ∀ b b', 0 ≤ d b b') (hj : Function.Injective j)
    (hd₀ : ∀ a b, d₀ a b = d (j a) (j b)) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) (w : BondField ι)
    (hw : ∀ ξ : BondField ι₀, (∀ a, ‖ξ a‖ < ρ) → ∀ b, ‖(w + pushforwardFieldCLM j ξ) b‖ < ρ) :
    IsUniformlyConvexDecaying ρ m κ d₀ (fun ξ => Ψ (w + pushforwardFieldCLM j ξ)) fun a a' => K (j a) (j a') := by
  refine ⟨H.smooth.comp (contDiff_const.add (pushforwardFieldCLM j).contDiff), ?_, ?_, ?_, ?_⟩
  · intro ξ hξ u; rw [secondDerivAlong_comp_affine H.smooth]
    have h := H.floor _ (hw ξ hξ) (pushforwardFieldCLM j u)
    simpa only [pushforwardFieldCLM_apply, sum_norm_sq_pushforwardField hj] using h
  · intro ξ hξ a a' e e'; rw [secondDerivAlong_comp_affine H.smooth]
    simp only [pushforwardFieldCLM_apply, pushforwardField_bondVariation j hj]
    exact H.kernel _ (hw ξ hξ) _ _ e e'
  · exact fun a a' => H.symm _ _
  · intro a; simp only [hd₀]
    refine (BlockComparison.sum_comp_le_sum_of_injective j hj
      (fun b => K (j a) b * (Real.exp (2 * κ * d (j a) b) - 1)) ?_).trans (H.standingConstraints (j a))
    exact fun b => mul_nonneg (ConvexMeasures.LocalCovariance.kernel_nonneg hρ H _ _)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by positivity) (hd _ _))))
theorem isUniformlyConvexDecaying_comp_injection {d : ι → ι → ℝ} {d₀ : ι₀ → ι₀ → ℝ} {Ψ : BondField ι → ℝ}
    {K : ι → ι → ℝ} {j : ι₀ → ι} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hd : ∀ b b', 0 ≤ d b b') (hj : Function.Injective j)
    (hd₀ : ∀ a b, d₀ a b = d (j a) (j b)) (H : IsUniformlyConvexDecaying ρ m κ d Ψ K) :
    IsUniformlyConvexDecaying ρ m κ d₀ (fun ξ => Ψ (pushforwardFieldCLM j ξ)) fun a a' => K (j a) (j a') := by
  simpa only [zero_add] using
    isUniformlyConvexDecaying_comp_affine hρ hκ hd hj hd₀ H 0 (fun ξ hξ => by
      rw [zero_add, pushforwardFieldCLM_apply]
      exact pushforwardField_mem_openPolyball hρ j hj hξ)
theorem bondPartialDeriv_comp_extendByZero {j : ι₀ → ι} (hj : Function.Injective j)
    {Ψ : BondField ι → ℝ} (h : ContDiff ℝ 3 Ψ) (a : ι₀) (v : BondVector) :
    bondPartialDeriv (fun ξ => Ψ (pushforwardFieldCLM j ξ)) a 0 v = bondPartialDeriv Ψ (j a) 0 v := by
  unfold bondPartialDeriv
  rw [fderiv_comp_clm h, map_zero, pushforwardFieldCLM_apply, pushforwardField_bondVariation j hj]
end SharedMarginal
end ClusterExpansionOfAStep
end YangMills.Construction
