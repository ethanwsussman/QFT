import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
import YangMills.Expansion.Correlations.FormIsCarriedProof
import YangMills.Expansion.Coupling.CompositionKeepsTheCoefficientProof
open scoped Quaternion Topology
namespace YangMills.Construction.MomentLaw.InvariantFunctionForm
open BlockAverages hiding adjointAction unitStep
open TorusFields ColdStepAtMirrorFrames
open SlopeCoefficient.Pullback (abelianHessian abelianHessian_symm hessianAtTrivial_eq_abelianHessian
  abelianHessian_latticeGradient_of_gaugeFunctionNear)
variable {n : ℕ} [NeZero n]
theorem of_cold_gauge {n : ℕ} [NeZero n] {ψ : TorusField n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ W : TorusField n, IsCold ε W → ∀ g : TorusSite n → UnitQuaternion, ψ (gaugeTransform g W) = ψ W)
    (hs : ContDiffThreeAt ψ (trivialField n)) : HasQuadraticFormAtIdentity ψ := by
  let H : SlopeCoefficient.GaugeTotal := fun m V =>
    if e : m = n then ψ (cast (congrArg TorusField e) V) else 0
  have hH : H n = ψ := funext fun V => by simp [H]
  have hCold : ∀ᶠ W : TorusField n in 𝓝 (trivialField n), IsCold ε W :=
    (TorusFields.eventually_bond_norm_sub_one_lt (Site := TorusSite n)
      (div_pos hε (by norm_num : (0 : ℝ) < 4))).mono fun _ => TorusFields.isCold_of_bond_norm_sub_one_lt
  have hnear : SlopeCoefficient.IsGaugeFunctionNear H n := by
    refine ⟨fun k c X => ?_, ?_⟩
    · exact hH.symm ▸ (hs k c X).of_le (by norm_num)
    · have ht := continuous_snd.tendsto ((1 : TorusSite n → UnitQuaternion), trivialField n)
      exact (ht.eventually hCold).mono fun p hp => by simpa only [hH] using hg p.2 hp p.1
  let q := hessianAtIdentity ψ
  have hq (b b' : TorusBond n) : q b b' =
      abelianHessian H n WeightedResponses.unitGenerator (Pi.single b 1) (Pi.single b' 1) := by
    simpa only [q, hessianAtIdentity, SlopeCoefficient.hessianAtTrivial, hH] using
      hessianAtTrivial_eq_abelianHessian WeightedResponses.unitGenerator hnear.contDiffAt_perturb b b'
  have hsym (b b') : q b b' = q b' b := by
    rw [hq, hq b' b]; exact abelianHessian_symm _ hnear.contDiffAt_perturb _ _
  have hrow (φ : TorusSite n → ℝ) (b : TorusBond n) : ∑ b', q b b' * latticeGradient φ b' = 0 := by
    classical
    have hsum : ∑ b' : TorusBond n, latticeGradient φ b' • Pi.single b' (1 : ℝ) =
        SlopeCoefficient.Pullback.latticeGradient φ := funext fun c => by
      simp [Finset.sum_apply, Pi.single_apply, latticeGradient, SlopeCoefficient.Pullback.latticeGradient]
    have h := abelianHessian_latticeGradient_of_gaugeFunctionNear WeightedResponses.unitGenerator hnear φ
      (Pi.single b (1 : ℝ))
    rw [← hsum, map_sum] at h; simpa only [map_smul, smul_eq_mul, ← hq, mul_comm] using h
  refine ⟨fun b X => FlatBondVariation.mixedDeriv_one_zero_of_cold_gauge hε (fun g W hW => hg W hW g) b X, hsym, ?_, ?_⟩
  · change AnnihilatesGradients q; intro φ A
    have hr : bilinearEval q A (latticeGradient φ) = 0 := by
      unfold bilinearEval; refine Finset.sum_eq_zero fun b _ => ?_
      have h : ∑ b', A b * q b b' * latticeGradient φ b' = A b * ∑ b', q b b' * latticeGradient φ b' := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b' _ => mul_assoc _ _ _
      rw [h, hrow, mul_zero]
    refine ⟨?_, hr⟩
    suffices hswap : bilinearEval q (latticeGradient φ) A = bilinearEval q A (latticeGradient φ) by rw [hswap, hr]
    unfold bilinearEval; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [hsym b' b]; ring
  · intro b b' X X'
    have hginv (g : UnitQuaternion) : ∀ᶠ V in 𝓝 (trivialField n), H n (gaugeTransform (fun _ => g) V) = H n V :=
      hCold.mono fun V hV => by simpa only [hH] using hg V hV fun _ => g
    have h := RunningCouplingSlope.LocalDensityCoefficient.hessianAtTrivial_eq_inner_mul_of_constantGauge
      hnear.contDiffAt_perturb hginv b b' X X'
    simpa only [SlopeCoefficient.hessianAtTrivial, hH, q, hessianAtIdentity,
      AdjointInvariantForms.inner_eq_sum_imaginaryComponent,
      show TorusLumps.quaternionI = WeightedResponses.unitGenerator from rfl] using h
end YangMills.Construction.MomentLaw.InvariantFunctionForm
