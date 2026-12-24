import YangMills.Polymers.Frames.ConvexLawsOnBalls
import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Polymers.Contours.StepAtFixedParameters
namespace YangMills.Construction.BallExtensions
open YangMills.Construction.ColdStepAtMirrorFrames MeasureTheory
theorem contDiffExtensionNearBalls_holds (ι : Type) [Fintype ι] (ρ : ℝ) (k : ℕ)
    (g : BondField ι → ℝ) (U : Set (BondField ι)) (hρ : 0 < ρ) (hU : IsOpen U)
    (hb : ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → η ∈ U) (hg : ContDiffOn ℝ k g U) :
    ∃ g' : BondField ι → ℝ, ContDiff ℝ k g' ∧ ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → g' =ᶠ[nhds η] g := by
  have hKU : Metric.closedBall (0 : BondField ι) ρ ⊆ U := fun η hη =>
    hb η ((pi_norm_le_iff_of_nonneg hρ.le).mp (mem_closedBall_zero_iff.mp hη))
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : BondField ι) ρ).exists_cthickening_subset_open hU hKU
  rw [cthickening_closedBall hδ.le hρ.le, add_comm δ ρ] at hδU
  let f : ContDiffBump (0 : BondField ι) := ⟨ρ + δ / 2, ρ + δ, by linarith, by linarith⟩
  refine ⟨fun η => f η * g η, ?_, @fun η hη => ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro η
    by_cases hη : η ∈ U
    · exact f.contDiff.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hη))
    · have hout : η ∉ tsupport f := fun h => hη (hδU (f.tsupport_eq ▸ h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with ζ hζ using by simp [hζ])
  · have hin : η ∈ Metric.ball 0 f.rIn := mem_ball_zero_iff.mpr
      (lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ.le).mpr hη) (lt_add_of_pos_right _ (half_pos hδ)))
    filter_upwards [f.eventuallyEq_one_of_mem_ball hin] with ζ hζ using by simp [hζ]
end YangMills.Construction.BallExtensions
open MeasureTheory
namespace YangMills.Construction
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps RenormalizationStepParameters StepSettings StepCosts
namespace StepSettings.ChartSetting
variable {R : StepSetup} {n : ℕ} [NeZero n]
-- The action and the full potential have the same derivative bounds with
-- different convexity constants, weighted row budgets and entry bounds.
structure DecayBounds (s : ChartSetting R n) (u : FreeCoords s.free → ℝ) (μ row C : ℝ) : Prop where
  smooth : ∀ η, s.InBalls η → ContDiffAt ℝ 3 u η
  hessian_ge : ∀ η, s.InBalls η → ∀ v : FreeCoords s.free, μ * ∑ b, ‖v b‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) η v v
  decay : ∃ M : s.free → s.free → ℝ, (∀ η, s.InBalls η → ∀ b b' X X', ‖X‖ = 1 → ‖X'‖ = 1 →
      |fderiv ℝ (fderiv ℝ u) η (Pi.single b X) (Pi.single b' X')| ≤ M b b') ∧
    (∀ b b', M b b' ≤ C) ∧
    ∀ b, ∑ b', M b b' * (Real.exp (2 * R.params.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) - 1) ≤ row
  first : ∀ η, s.InBalls η → ∀ b X, ‖X‖ = 1 → |fderiv ℝ u η (Pi.single b X)| ≤ C
abbrev HasFullDecay (s : ChartSetting R n) (u : FreeCoords s.free → ℝ) (lam C : ℝ) :=
  s.DecayBounds u (R.coupling * lam / 4) (R.coupling * lam / 8) (C * R.coupling)
variable {s : ChartSetting R n} {u : FreeCoords s.free → ℝ} {μ row C : ℝ}
theorem DecayBounds.contDiffOn_nhds (h : s.DecayBounds u μ row C) :
    ∃ U : Set (FreeCoords s.free), IsOpen U ∧ (∀ η, s.InBalls η → η ∈ U) ∧ ContDiffOn ℝ 3 u U :=
  ⟨{η | ContDiffAt ℝ 3 u η}, isOpen_iff_mem_nhds.mpr fun _ hη => ContDiffAt.eventually hη (by simp),
    h.smooth, fun _ hη => ContDiffAt.contDiffWithinAt hη⟩
end StepSettings.ChartSetting
-- Normalize both endpoints at the same value at zero. The Gaussian
-- endpoint is then the potential restricted to the empty set.
open Classical in
noncomputable def StepSettings.ChartSetting.cutGaussianMixPotential {R : StepSetup} {n : ℕ} [NeZero n] (s : ChartSetting R n)
    (lam τ : ℝ) (X : Finset s.free) (η : FreeCoords s.free) : ℝ :=
  τ * (s.partPotential 0 (s.restrictTo X η) + R.coupling * lam / 2 * ∑ b ∈ Finset.univ \ X, ‖η b‖ ^ 2) +
    (1 - τ) * (s.partPotential 0 0 + R.coupling * lam / 2 * ∑ b, ‖η b‖ ^ 2)
def ClusterExpansionOfAStep.SettingsUniformlyConvex : Prop := AtSmallStepRate fun T => ∃ C y₀ : ℝ, 0 <
    C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ s : ChartSetting R n, s.IsAdmissible → s.HasFullDecay s.potential T.lam C ∧
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 → s.HasFullDecay (s.partPotential ν) T.lam C
end YangMills.Construction
