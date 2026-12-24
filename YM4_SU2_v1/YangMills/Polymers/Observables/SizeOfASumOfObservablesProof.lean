import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Polymers.Contours.LawsOnProductsOfBalls
namespace YangMills.Construction.WeightedResponses
def FiniteSumSizeBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (J : Type) (S : Finset J) (ρ x κ B : ℝ) (p : ℝ → ℝ)
    (Ψ : ColdStepAtMirrorFrames.BondField ι → ℝ) (C : ℕ → ℝ)
    (H : J → ColdStepAtMirrorFrames.BondField ι → ℝ) (w : J → ℝ)
    (d : J → ι → ℝ) (d₀ : ι → ℝ), 0 < ρ → ColdStepAtMirrorFrames.IsCutoff ρ p → Continuous Ψ → 0 < x →
    (∀ q, 0 < C q) → (∀ j, 0 < w j) → (∀ j, ContDiffOn ℝ 1 (H j) {η | ∀ b, ‖η b‖ < ρ}) →
    (∀ j ∈ S, Interpolation.HasLocalSize ρ (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ C x κ (w j) (d j) (H j)) →
    ∑ j ∈ S, w j ≤ B → (∀ b, ∑ j ∈ S, w j * Real.exp (-(2 * κ * d j b)) ≤ B * Real.exp (-(2 * κ * d₀ b))) →
    Interpolation.HasLocalSize ρ (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ C x κ B d₀
      fun η => ∑ j ∈ S, H j η

open BlockAverages ColdStepAtMirrorFrames
def TwoGaugedResponseSumBound : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ ε Ca : ℝ, 0 < ε ∧ 0 < Ca ∧ ∃ L₀ : ℕ, ∀ (F : BlockFrame) (δ : ℝ) (Y : F.Cell)
    (c : Fin 2 → F.Site F.top × Fin 4) (B : Fin 2 → FormChain F) (A : Fin 2 → LevelForm F F.depth), Odd F.blockSide →
    L₀ ≤ F.blockSide → IsLargeCubicTorus F → 0 < δ → δ ≤ ε / 64 → (∀ i, IsFlatChain a (c i) (B i)) →
    (∀ i, IsAxialResponse (c i) (B i) (A i)) → ∑ y ∈ blockFineSites Y, ∑ b₁ ∈ fineBonds F, ∑ b₂ ∈ fineBonds F,
      (torusDecayFactor F.blockSide δ (bondSpan y ![b₁, b₂]))⁻¹ *
        |localAxialGauge (Real.sqrt F.blockSide) y (A 0) b₁.1 b₁.2| *
        |localAxialGauge (Real.sqrt F.blockSide) y (A 1) b₂.1 b₂.2| ≤
      Ca * (F.blockSide : ℝ) ^ (50 / 640 : ℝ) / torusDecayFactor F.blockSide δ (bondSpan Y c)
end YangMills.Construction.WeightedResponses
open MeasureTheory YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation YangMills.Construction.ConvexObservables
namespace YangMills.Construction.WeightedResponses
namespace SumBounds
variable {ι : Type} [Fintype ι] [DecidableEq ι]
alias continuousOn_bondGradNorm := _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondGradNorm_continuousOn_of_isOpen
variable {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ}
theorem momentBound_mono (hL : BallLawFacts ρ p Ψ) {f g : BondField ι → ℝ} {q : ℕ} {C C' : ℝ}
    (hf : ContinuousOn f (openBondBall ι ρ)) (hle : ∀ η ∈ openBondBall ι ρ, |f η| ≤ |g η|)
    (hC : 0 ≤ C) (hCC : C ≤ C') (hg : MomentBound (cutoffFactor ρ p) Ψ g q C) :
    MomentBound (cutoffFactor ρ p) Ψ f q C' := by
  refine MomentBound.of_ae_le hL.integral_eq hL.integrable_iff (aestronglyMeasurable_of_continuousOn hL hf)
    ((hL.integrable_iff _).2 hg.1) (hL.ae_mem_ball.mono fun η hη => pow_le_pow_left₀ (abs_nonneg _) (hle η hη) q) ?_
  exact hg.2.trans (pow_le_pow_left₀ hC hCC q)
theorem momentBound_finset_sum (hL : BallLawFacts ρ p Ψ) {J : Type} (S : Finset J) (f : J → BondField ι → ℝ)
    (C : J → ℝ) (hC : ∀ j, 0 < C j) (q : ℕ) (hq : 1 ≤ q) (hc : ∀ j, ContinuousOn (f j) (openBondBall ι ρ))
    (hm : ∀ j ∈ S, MomentBound (cutoffFactor ρ p) Ψ (f j) q (C j)) :
    MomentBound (cutoffFactor ρ p) Ψ (fun η => ∑ j ∈ S, f j η) q (∑ j ∈ S, C j) := by
  have h := FiniteProductMoments.integrable_abs_pow_finsetSum_le
    (normalizedBallLaw (cutoffFactor ρ p) Ψ) S hq f C (fun j _ => (hC j).le)
    (fun j _ => aestronglyMeasurable_of_continuousOn hL (hc j)) (fun j hj => by
      refine ⟨(hL.integrable_iff _).2 (hm j hj).1, ?_⟩; rw [hL.integral_eq]
      exact (hm j hj).2)
  exact ⟨(hL.integrable_iff _).1 h.1, (hL.integral_eq _) ▸ h.2⟩
theorem bondGradNorm_sum_le {J : Type} (S : Finset J) (H : J → BondField ι → ℝ) (b : ι) (η : BondField ι)
    (hd : ∀ j ∈ S, DifferentiableAt ℝ (H j) η) :
    bondGradNorm (fun ζ => ∑ j ∈ S, H j ζ) b η ≤ ∑ j ∈ S, bondGradNorm (H j) b η := by
  classical
  unfold bondGradNorm; rw [fderiv_fun_sum hd, ContinuousLinearMap.finsetSum_comp]
  exact norm_sum_le _ _
end SumBounds
open SumBounds in
theorem finiteSumSizeBound_holds (h₁ : normalizedBallLawIsProbabilityStatement) : FiniteSumSizeBound := by
  intro ι _ _ J S ρ x κ B p Ψ Cq H h dZ dZ₀ hρ hcut hΨ hx hCq hh hc hs hsum hdecay
  classical
  obtain ⟨hprob, hmean, hint, hball, -⟩ := h₁ ι ρ p Ψ hρ hcut hΨ
  have hL : BallLawFacts ρ p Ψ := ⟨hprob, hmean, hint, hball⟩
  have hO := isOpen_openBondBall (ι := ι) ρ
  choose! H₀ hH₀ using fun j hj => (hs j hj).2
  refine ⟨fun η hη => ?_, ∑ j ∈ S, H₀ j, fun q hq => ⟨?_, fun b => ?_⟩⟩
  · exact DifferentiableAt.fun_sum fun j hj => (hs j hj).1 η hη
  · simp_rw [← Finset.sum_sub_distrib]
    have hm := momentBound_finset_sum hL S (fun j η => H j η - H₀ j) (fun j => Cq q * h j) (fun j => mul_pos
      (hCq q) (hh j)) q hq (fun j => ((hc j).continuousOn).sub continuousOn_const) (fun j hj => (hH₀ j hj q hq).1)
    rw [← Finset.mul_sum] at hm
    exact ⟨hm.1, hm.2.trans (pow_le_pow_left₀ (mul_nonneg (hCq q).le (Finset.sum_nonneg fun j _ => (hh j).le))
      (mul_le_mul_of_nonneg_left hsum (hCq q).le) q)⟩
  · have hx' : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hm := momentBound_finset_sum hL S (fun j => bondGradNorm (H j) b) (fun j => Cq q * Real.sqrt x * h j *
      Real.exp (-(2 * κ * dZ j b))) (fun j => mul_pos (mul_pos (mul_pos (hCq q) hx') (hh j)) (Real.exp_pos _)) q hq
      (fun j => continuousOn_bondGradNorm hO (hc j) b) (fun j hj => (hH₀ j hj q hq).2 b)
    have hsumB := mul_le_mul_of_nonneg_left (hdecay b) (mul_pos (hCq q) hx').le
    rw [Finset.mul_sum] at hsumB; simp only [← mul_assoc] at hsumB
    exact momentBound_mono hL (continuousOn_bondGradNorm hO (ContDiffOn.sum fun j _ => hc j) b)
      (fun η hη => abs_le_abs_of_nonneg (norm_nonneg _) (bondGradNorm_sum_le S H b η fun j hj => (hs j hj).1 η hη))
      (Finset.sum_nonneg fun j _ => (mul_pos (mul_pos (mul_pos (hCq q) hx') (hh j)) (Real.exp_pos _)).le) hsumB hm
theorem KernelSlots.hasLocalSize_add {ι : Type} [Fintype ι] [DecidableEq ι]
    (hS2 : FiniteSumSizeBound) {ρ x κ h₁ h₂ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    {Cq : ℕ → ℝ} {dZ : ι → ℝ} {H₁ H₂ : BondField ι → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : Continuous Ψ)
    (hx : 0 < x) (hCq : ∀ q, 0 < Cq q) (h1 : 0 < h₁) (h2 : 0 < h₂) (c1 : ContDiffOn ℝ 1 H₁ {η | ∀ b, ‖η b‖ < ρ})
    (c2 : ContDiffOn ℝ 1 H₂ {η | ∀ b, ‖η b‖ < ρ}) (s1 : HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ h₁ dZ H₁)
    (s2 : HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ h₂ dZ H₂) :
    HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ (h₁ + h₂) dZ fun η => H₁ η + H₂ η := by
  have := hS2 ι Bool Finset.univ ρ x κ (h₁ + h₂) p Ψ Cq (fun j => if j then H₁ else H₂) (fun j => if j then h₁ else h₂)
    (fun _ => dZ) dZ hρ hp hΨ hx hCq (fun j => by cases j <;> simpa) (fun j => by cases j <;> simpa)
    (fun j _ => by cases j <;> simpa) (by simp [add_comm]) (fun b => by
      simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      rw [add_mul, add_comm])
  simpa [Fintype.sum_bool, add_comm] using this
end YangMills.Construction.WeightedResponses
