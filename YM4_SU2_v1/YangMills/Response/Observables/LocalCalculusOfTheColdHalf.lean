import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Bounds.PropertiesOfIntermediateFrames
open scoped Topology
namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation
namespace ResponseInTheExpansion
variable {F : BlockFrame}
theorem hasLocalSize_congr_density {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h : ℝ} {r : ℝ → ℝ}
    {Ψ Ψ' : BondField ι → ℝ} {Cq : ℕ → ℝ} {dZ : ι → ℝ} {H : BondField ι → ℝ}
    (hd : ballDensity r Ψ = ballDensity r Ψ') (hs : HasLocalSize ρ r Ψ Cq x κ h dZ H) :
    HasLocalSize ρ r Ψ' Cq x κ h dZ H := by simpa only [HasLocalSize, MomentBound, ballExpectation, hd] using hs
theorem momentBound_congr_of_eqOn_balls {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {r : ℝ → ℝ}
    {Ψ G G' : BondField ι → ℝ} {q : ℕ} {B : ℝ} (hz : ∀ η : BondField ι, ¬ (∀ b, ‖η b‖ < ρ) → ballDensity r Ψ η = 0)
    (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → G η = G' η) (hm : MomentBound r Ψ G q B) : MomentBound r Ψ G' q B := by
  have e : (fun η => |G' η| ^ q * ballDensity r Ψ η) = fun η => |G η| ^ q * ballDensity r Ψ η := funext fun η => by
    by_cases hη : ∀ b, ‖η b‖ < ρ
    · rw [he η hη]
    · simp [hz η hη]
  unfold MomentBound ballExpectation at *
  exact e.symm ▸ hm
theorem hasLocalSize_congr_of_eqOn_balls {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h : ℝ} {r : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {Cq : ℕ → ℝ} {dZ : ι → ℝ} {H H' : BondField ι → ℝ}
    (hO : IsOpen {η : BondField ι | ∀ b, ‖η b‖ < ρ})
    (hz : ∀ η : BondField ι, ¬ (∀ b, ‖η b‖ < ρ) → ballDensity r Ψ η = 0)
    (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → H η = H' η)
    (hs : HasLocalSize ρ r Ψ Cq x κ h dZ H) : HasLocalSize ρ r Ψ Cq x κ h dZ H' := by
  have hev : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → H =ᶠ[𝓝 η] H' := fun η hη =>
    Filter.eventually_of_mem (hO.mem_nhds hη) fun ζ hζ => he ζ hζ
  obtain ⟨h1, H₀, h2⟩ := hs
  refine ⟨fun η hη => (h1 η hη).congr_of_eventuallyEq (hev η hη).symm, H₀, fun q hq => ⟨?_, fun b => ?_⟩⟩
  · exact momentBound_congr_of_eqOn_balls hz (fun η hη => congrArg (fun u => u - H₀) (he η hη)) (h2 q hq).1
  · refine momentBound_congr_of_eqOn_balls hz (fun η hη => ?_) ((h2 q hq).2 b)
    unfold bondGradNorm; rw [(hev η hη).fderiv_eq]
theorem hasLocalSize_neg {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h : ℝ} {r : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {Cq : ℕ → ℝ} {dZ : ι → ℝ} {H : BondField ι → ℝ}
    (hs : HasLocalSize ρ r Ψ Cq x κ h dZ H) : HasLocalSize ρ r Ψ Cq x κ h dZ fun η => - H η := by
  obtain ⟨h1, H₀, h2⟩ := hs; refine ⟨fun η hη => (h1 η hη).fun_neg, -H₀, fun q hq => ⟨?_, fun b => ?_⟩⟩
  · have e (η) : |- H η - -H₀| = |H η - H₀| := by rw [show - H η - -H₀ = -(H η - H₀) by ring, abs_neg]
    have := (h2 q hq).1; unfold MomentBound at this ⊢; simpa only [e] using! this
  · have e : bondGradNorm (fun η => - H η) b = bondGradNorm H b := funext fun η => by
      unfold bondGradNorm
      rw [(fderiv_fun_neg : fderiv ℝ (fun η => - H η) η = - fderiv ℝ H η), ContinuousLinearMap.neg_comp, norm_neg]
    exact e.symm ▸ (h2 q hq).2 b
theorem iteratedFDeriv_finsetSum_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type}
    (S : Finset J) (k : ℕ) (g : J → E → ℝ) (x : E) (hs : ∀ j ∈ S, ContDiffAt ℝ k (g j) x) (v : Fin k → E) :
    iteratedFDeriv ℝ k (fun τ => ∑ j ∈ S, g j τ) x v = ∑ j ∈ S, iteratedFDeriv ℝ k (g j) x v := by
  rw [iteratedFDeriv_fun_sum_apply hs, _root_.sum_apply]
noncomputable def lawAtTop (V : F.GaugeField F.top) (Ψ : StepVariable (finiteCells F) → ℝ) :
    LawOnBondVariables ↥(chordBonds (finiteCells F)) := ⟨F, V, id, Finset.univ, Ψ⟩
end ResponseInTheExpansion
end YangMills.Construction
