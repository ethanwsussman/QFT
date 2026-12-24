import YangMills.Expansion.Bounds.GroupGapHasItsTailProof

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff
namespace YangMills.Construction.ColdStepAtMirrorFrames
namespace HaarGap

/-- The compactly supported Laplace transform is analytic on the real axis. -/
theorem analyticAt_haarGap (s : ℝ) : AnalyticAt ℝ haarGap s := by
  let μ := (volume.restrict (Ioc (0 : ℝ) 2)).withDensity fun v => ENNReal.ofReal (haarRealPartDensity v)
  have hc := HaarRadial.continuous_haarRealPartDensity
  have hp := ClusterExpansionOfAStep.LogJacobianSlope.haarRealPartDensity_nonneg
  have hμ : ∀ x : ℝ, x ∈ integrableExpSet id μ := fun x => by
    change Integrable (fun v : ℝ => Real.exp (x * v)) μ; unfold μ
    rw [integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have ht : Continuous fun v : ℝ => haarRealPartDensity v * Real.exp (x * v) := by fun_prop
    simpa only [IntegrableOn, smul_eq_mul, ENNReal.toReal_ofReal (hp _)] using
      (ht.integrableOn_Ioc (a := (0 : ℝ)) (b := 2))
  have he : haarLaplace = fun x => mgf id μ (-x) := funext fun x => by
    rw [haarLaplace, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), mgf]; unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun v => by
      simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal (hp _), neg_mul, mul_comm (haarRealPartDensity v)])
  have hL : AnalyticAt ℝ haarLaplace s := by
    rw [he]
    exact (analyticAt_mgf (mem_interior_iff_mem_nhds.mpr (Filter.Eventually.of_forall hμ))).comp analyticAt_id.neg
  exact analyticAt_id.sub (((analyticAt_rexp).mul hL).log (mul_pos (Real.exp_pos s) (HaarRadial.haarLaplace_pos s)))

theorem haarGap_contDiff : HaarGapContDiff := contDiff_iff_contDiffAt.mpr fun s => (analyticAt_haarGap s).contDiffAt
end HaarGap

/-- Subtracting the value at unit radius leaves a smooth function of the inverse
scale, even at inverse scale zero. Compactness then controls the whole family. -/
theorem scaledGapBounds : HaarGapScaleBounds := by
  intro E _ _ K hK ρ k hρ hp; obtain ⟨h, hh, hpos, ht⟩ := HaarGapTailRegularity.haarGapTail_smooth
  have hc : ContDiff ℝ k h := contDiff_infty.1 hh k
  let G (z : ℝ × E) := 3 / 2 * Real.log (ρ z.2) - Real.log (h (z.1 / ρ z.2)) + Real.log (h z.1)
  have hg (z : ℝ × E) (hz : z ∈ Icc (0:ℝ) 1 ×ˢ K) : ContDiffAt ℝ k G z := by
    have hr := (hρ z.2 hz.2).comp z (contDiffAt_snd (𝕜 := ℝ)); have hp' := hp z.2 hz.2
    exact ((contDiffAt_const.mul (hr.log hp'.ne')).sub ((hc.contDiffAt.comp z (contDiffAt_fst.div hr hp'.ne')).log
        (hpos _ (div_nonneg hz.1.1 hp'.le)).ne')).add
      ((hc.contDiffAt.comp z contDiffAt_fst).log (hpos _ hz.1.1).ne')
  obtain ⟨C, hC, hbound⟩ := ScaleDerivatives.exists_bound_on_affine_slices (G := E) (isCompact_Icc.prod hK) hg
  refine ⟨C, hC, fun A hA z hz j hj => ?_⟩
  have ha : 0 < A := one_pos.trans_le hA
  let L := (ContinuousAffineMap.const ℝ E (1 / A)).prod (ContinuousAffineMap.id ℝ E)
  have he : (fun w => haarGap (A * ρ w) - haarGap A) =ᶠ[𝓝 z] G ∘ L := by
    filter_upwards [(hρ z hz).continuousAt.eventually (lt_mem_nhds (hp z hz))] with w hw
    have h := ScaledVariables.haarGapLogTail_holds
    change haarGap (A * ρ w) - haarGap A = G (1 / A, w); dsimp only [G]
    rw [h _ (mul_pos ha hw), h _ ha, ht _ (by positivity), ht _ (by positivity), Real.log_mul ha.ne' hw.ne', div_div]
    ring
  rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hbound L z ⟨⟨(one_div_pos.mpr ha).le, (one_div_le_one_div_of_le one_pos hA).trans (by norm_num)⟩, hz⟩
    (ContinuousLinearMap.norm_inr_le_one ℝ _ _) j hj

end YangMills.Construction.ColdStepAtMirrorFrames
