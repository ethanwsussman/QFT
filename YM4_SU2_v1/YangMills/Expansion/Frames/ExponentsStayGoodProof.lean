import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Response.Contours.SecondMomentOfAConvexLawProof
import YangMills.Expansion.Bounds.LawOfACutIsAProbabilityProof
set_option linter.unusedSectionVars false
open scoped InnerProductSpace
namespace YangMills.Construction.ColdStepAtMirrorFrames
theorem admissiblePotentialStability_holds : AdmissiblePotentialStability := by
  intro ι _ _ ρ m r μ d hρ hm hr hd hμ; refine ⟨?_, ?_, @fun V Λ hV => ?_, ?_⟩
  · intro F G t hF hG ht0 ht1
    have eseg : segmentInterpolant F G t = fun y => (1 - t) * F y + t * G y := funext fun y => add_comm _ _
    rw [eseg]; exact ClusterExpansionOfAStep.BallLaws.isAdmissiblePotential_convexComb ht0 ht1 hF hG
  · have eh : halfSqNormOn μ (Finset.univ : Finset ι) = ClusterExpansionOfAStep.BallLaws.gaussianOn μ Finset.univ :=
      funext fun y => (Finset.mul_sum _ _ _).symm
    rw [eh]; exact ClusterExpansionOfAStep.BallLaws.isAdmissiblePotential_gaussianOn hm hd hμ
  · have efr : frozenPotential Λ μ V = ClusterExpansionOfAStep.restrictedPotential μ Λ V := funext fun y => by
      rw [frozenPotential, halfSqNormOn, ClusterExpansionOfAStep.restrictedPotential,
        Finset.compl_eq_univ_sdiff, Finset.mul_sum]
      rfl
    rw [efr]; exact ClusterExpansionOfAStep.BallLaws.isAdmissiblePotential_restrictedPotential hρ hm hd hμ Λ hV
  · intro κ _ _ j V hj ⟨K, hK, sK⟩
    refine ⟨_, ClusterExpansionOfAStep.SharedMarginal.isUniformlyConvexDecaying_comp_injection
      hρ hr (LocalCalculus.pseudoMetric_nonneg hd) hj (fun _ _ => rfl) hK, @fun k e => ?_⟩
    have h := ClusterExpansionOfAStep.SharedMarginal.bondPartialDeriv_comp_extendByZero hj hK.smooth k e
    exact (congrArg abs h).trans_le (sK (j k) e)
open BallMoments in
theorem gaussianMomentBound_proof : GaussianMomentBound := by
  intro ι _ _ ρ m κ W d Ψ K r hρ hm hκ hr hd hC hW hs q b₀
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hW b₀)
  suffices ballExpectation r Ψ (fun η => ‖η b₀‖ ^ (2 * q)) ≤
      (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 2 * (4 * W))) / m ^ q by
    simpa only [show 2 * (4 * W) = 8 * W by ring] using this
  refine bond_evenMoment_le_of_force_bound hρ hm hκ hr hd hC hW b₀ q (4 * W) (by positivity) ?_
  have hg (b) : bondGradNorm Ψ b 0 ≤ Real.sqrt m := LocalCalculus.bondGradNorm_le_of_forall (Real.sqrt_nonneg _) (hs b)
  let w := fun b => Real.exp (-(2 * κ * d b b₀))
  have hsum : ∑ b, w b * bondGradNorm Ψ b 0 ^ 2 ≤ m * W := by
    calc _ ≤ ∑ b, w b * m := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (norm_nonneg _) (hg b) 2).trans_eq (Real.sq_sqrt hm.le)) (Real.exp_pos _).le
      _ = (∑ b, w b) * m := (Finset.sum_mul _ _ _).symm
      _ ≤ m * W := by rw [mul_comm m W]; exact mul_le_mul_of_nonneg_right (hW b₀) hm.le
  rw [inv_mul_le_iff₀ (by positivity)]; exact hsum.trans (by nlinarith)
end YangMills.Construction.ColdStepAtMirrorFrames
