import YangMills.Moments.Correlations.FiniteMomentComparisonProof
import YangMills.Response.Bounds.CumulantConditionsFromTheInequalityProof
import YangMills.Response.Bounds.TentsOfASmallSideProof
open MeasureTheory Filter YangMills.Construction.RenormalizationStepParameters
namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses
section
open TorusFields TorusLumps FreeEnergies TorusMetric
theorem memLp_curvature {m : ℕ} [NeZero m] {μ : Measure (TorusField m)}
    [IsFiniteMeasure μ] (h : PlaquetteWeight m) : MemLp (curvatureObservable h) 2 μ :=
  (StateLaws.continuous_curvatureObservable h).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private theorem prod_equivFin_symm {P : ℕ} (J : Finset (Fin P)) (g : Fin P → ℝ) :
    ∏ j : Fin J.card, g (J.equivFin.symm j).1 = ∏ i ∈ J, g i := by
  rw [← Finset.prod_coe_sort J g]; exact Equiv.prod_comp J.equivFin.symm fun i : {i // i ∈ J} => g i.1
end
open TorusFields TorusLumps FreeEnergies TorusMetric TransfersOffTheWalk ProbabilityTheory
/-- Apply positivity to the sum and difference of a pair of observables. -/
theorem abs_cov_le_mean_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Fin 2 → Ω → ℝ} (hF2 : ∀ i, MemLp (F i) 2 μ) :
    |cov[F 0, F 1; μ]| ≤ ((∫ u, F 0 u ^ 2 ∂μ) + ∫ u, F 1 u ^ 2 ∂μ) / 2 := by
  have hsum := variance_nonneg (F 0 + F 1) μ
  have hdiff := variance_nonneg (F 0 - F 1) μ
  rw [variance_add (hF2 0) (hF2 1)] at hsum
  rw [variance_sub (hF2 0) (hF2 1)] at hdiff
  have hs (i : Fin 2) : Var[F i; μ] ≤ ∫ u, F i u ^ 2 ∂μ :=
    variance_le_expectation_sq (hF2 i).aestronglyMeasurable
  exact abs_le.mpr ⟨by linarith [hs 0, hs 1], by linarith [hs 0, hs 1]⟩
/-- A Wilson covariance comparison uniform over separated pairs at a stopped RG level. -/
def separatedPairCovarianceAt (Tb : RenormalizationStepParameters.ParameterAssignment)
    (Kr : ResponseParameters) (y : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {T : StageTower (Tb.stepParameters y)} (S : ScoredStageTower T)
    {β : ℝ} {k m : ℕ} {n : ℝ}, S.params = Kr → S.ControlledFlow β k →
    CouplingsAboveFloor (Tb.stepParameters y) β k → IsBlockTorusSide (Tb.stepParameters y) (2 * Tb.side ^ m) →
    (1 : ℝ) ≤ clusterRange (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β k) →
    2 ^ 12 * (Tb.side : ℝ) * (clusterRange (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β k) : ℝ) ≤ n →
    ∀ {f : Fin 2 → FinePlaquetteFunction}, StoppedWeights Tb.side k m n f →
    let N := 2 * Tb.side ^ m; let g := f
    let μ := markedSampleLaw T β k N
    let F (i : Fin 2) u := fittedResponse S (g i) k N (stageState T k N u)
    let Q (i : Fin 2) u := scoreMeanOver S (g i) k N (stageState T k N u)
    Integrable (fun u => Q 0 u * Q 1 u) μ →
    |cov[curvatureObservable (fineWeight (f 0) (fineSide Tb.side k (2 * Tb.side ^ m))), curvatureObservable (fineWeight (f 1) (fineSide Tb.side k (2 * Tb.side ^ m)));
        wilsonLaw β (fineSide Tb.side k N)]| ≤
        ((∫ u, F 0 u ^ 2 ∂μ) + ∫ u, F 1 u ^ 2 ∂μ) / 2 + C * Real.exp (-(c * n)) * ∫ u, Q 0 u * Q 1 u ∂μ

theorem separatedPairCovarianceAt_of_products (hT1 : separatedMarkedMomentsStatement) (hTwo : MarkedChainFacts)
    (hcomp : completedObservablesBounded) (hM : TransfersOffTheWalk.separatedProductsStatement)
    (hFit : fittedResponseIsConditionalMeanStatement) : AtResponseParameters separatedPairCovarianceAt := by
  classical
  rw [separatedProductsStatement, atResponseParameters_iff] at hM
  rw [fittedResponseIsConditionalMeanStatement, atResponseParameters_iff] at hFit; rw [atResponseParameters_iff]
  filter_upwards [hM, hFit, responseFilter_admissible] with ⟨Tb, Kr, y⟩ hMa hFa hdata
  have hfit := hdata.1.fits y hdata.2; obtain ⟨Cp, hCp, hprodAt⟩ := hMa 2
  let d := (Tb.stepParameters y).rt / 2 ^ 9 / 2
  let bound := separationErrorConstant (Tb.stepParameters y) Kr.C₀ Cp 2
  refine ⟨|bound| + 1, d, by positivity, by dsimp [d]; have := hfit.rt_pos; positivity, ?_⟩
  intro T S β k m n hK hS hR hB hr hn f hf N g μ F Q hQI
  let ℓ := Tb.stepParameters y; let w (i : Fin 2) := fineWeight (g i) (fineSide ℓ.side k N)
  have hF (i : Fin 2) : F i =ᵐ[μ] μ[completedCentered S (g i) k N | stageSigma T k N] :=
    ((hFa β T S k hK hS hR).2 (g i) k le_rfl N hB).2
  let W := wilsonLaw β (fineSide ℓ.side k N); let A (i : Fin 2) := curvatureObservable (w i)
  let c (i : Fin 2) := centering S (g i) k N; let cent (i : Fin 2) v := A i v - c i
  let E := separationError ℓ Cp Kr.C₀ (levelGap ℓ.side k n) k N w
  obtain ⟨hprob, hle, hmap⟩ := hTwo _ hfit hfit.depth_lt T hS.isCutoff_bottom hS.marksMeasurable β S.coeffs k N
  let : IsProbabilityMeasure μ := hprob
  have hbot : Measurable (bottomField ℓ k N) := MarkedSample.measurable_bottomField ℓ k N
  let : IsProbabilityMeasure W := QuaternionWilson.wilsonLaw_isProbabilityMeasure β
  let : IsFiniteMeasure ((markedSampleLaw T β k N).trim hle) := isFiniteMeasure_trim hle
  have hA (i : Fin 2) : MemLp (A i) 2 W := memLp_curvature (w i)
  have hcent (i : Fin 2) : MemLp (cent i) 2 W := (hA i).sub (memLp_const _)
  have hF2 (i : Fin 2) : MemLp (F i) 2 μ := by
    obtain ⟨hm, B, hb⟩ := (hcomp ℓ hfit T S.coeffs k N).1 (w i)
    have hO : MemLp (completedObservable T S.coeffs k N (w i)) 2 μ :=
      MemLp.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hb)
    have hZ : MemLp (completedCentered S (g i) k N) 2 μ := hO.sub (memLp_const _)
    exact (memLp_congr_ae (hF i)).2 (hZ.condExp (m := stageSigma T k N) (by norm_num))
  have hscale : 6144 * (clusterRange (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β k) : ℝ) ≤ n := by
    have hL : (2 : ℝ) ^ 16 ≤ ((Tb.stepParameters y).side : ℝ) := by exact_mod_cast hfit.L_ge
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hr)) hn
    change 6144 ≤ (2 : ℝ) ^ 12 * (Tb.side : ℝ)
    change (2 : ℝ) ^ 16 ≤ (Tb.side : ℝ) at hL; linarith only [hL]
  have hsets (I : Finset (Fin 2)) : ∫ v, ∏ i ∈ I, cent i v ∂W = ∫ u, conditionalProduct S β g I k N u ∂μ :=
    by
      let e : Fin I.card → Fin 2 := fun j => (I.equivFin.symm j).1
      have he : Function.Injective e := fun a b h => I.equivFin.symm.injective (Subtype.ext h)
      have hap := separatedAlongTower_of_tuple hfit hS hr hscale hf e he
      have hmeas : Measurable fun v => ∏ i ∈ I, cent i v :=
        Finset.measurable_fun_prod _ fun i _ => (StateLaws.continuous_curvatureObservable _).measurable.sub measurable_const
      unfold W; rw [← hmap, integral_map hbot.aemeasurable hmeas.aestronglyMeasurable]
      unfold conditionalProduct; rw [integral_condExp hle]
      simp only [← prod_equivFin_symm I]
      exact hT1 ℓ hfit T hS.isCutoff_bottom hS.marksMeasurable I.card k N β S.coeffs (fun j => c (e j)) _ _ _ hap
  have hmean (i : Fin 2) : ∫ v, cent i v ∂W = ∫ u, F i u ∂μ := by
    simpa only [Finset.prod_singleton, conditionalProduct] using (hsets {i}).trans (by
      apply integral_congr_ae
      simpa only [conditionalProduct, Finset.prod_singleton] using (hF i).symm)
  have hsep := separatedAlongTower_of_tuple hfit hS hr hscale hf (fun i => i) Function.injective_id
  have hsize (i : Fin 2) : weightNorm ℓ.side k (w i) ≤ 1 := hf.size i
  have hprod := hprodAt T S β k N (levelGap ℓ.side k n) g hK hS hR hB hsize hsep
  have hi : Integrable (fun u => F 0 u * F 1 u) μ := (hF2 0).integrable_mul (hF2 1)
  have herr : |(∫ v, cent 0 v * cent 1 v ∂W) - ∫ u, F 0 u * F 1 u ∂μ| ≤ E * ∫ u, Q 0 u * Q 1 u ∂μ := by
    rw [show (∫ v, cent 0 v * cent 1 v ∂W) = ∫ u, conditionalProduct S β g Finset.univ k N u ∂μ by
      simpa only [Fin.prod_univ_two] using hsets Finset.univ]
    have hI : Integrable (conditionalProduct S β g Finset.univ k N) μ := integrable_condExp
    rw [← integral_sub hI hi, ← integral_const_mul, ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hQI.const_mul E)
    simpa only [Real.norm_eq_abs, Fin.prod_univ_two] using hprod
  have hcov : |cov[A 0, A 1; W] - cov[F 0, F 1; μ]| ≤ E * ∫ u, Q 0 u * Q 1 u ∂μ := by
    rw [← covariance_sub_const_left ((hA 0).integrable (by norm_num)) (c 0),
        ← covariance_sub_const_right ((hA 1).integrable (by norm_num)) (c 1),
        covariance_eq_sub (hcent 0) (hcent 1), covariance_eq_sub (hF2 0) (hF2 1)]
    change |((∫ v, cent 0 v * cent 1 v ∂W) - _ * _) - ((∫ u, F 0 u * F 1 u ∂μ) - _ * _)| ≤ _
    rwa [hmean, hmean, sub_sub_sub_cancel_right]
  have hraw := abs_cov_le_mean_sq hF2; have ha := hS.isAdmissible k le_rfl
  have hp : (S.setup k).responseParams = Kr := (hS.params_eq k).trans hK
  have hKd : Kr.Admissible (Tb.stepParameters y) := hp ▸ ha.params_admissible
  have hK0 : 0 ≤ Kr.C₀ := zero_le_one.trans (one_le_responseConstant hfit.a_ge hKd)
  have hQpos (i : Fin 2) (u) : 0 ≤ Q i u := zero_le_one.trans (one_le_meanSiteScore_of_nonneg ha.price.nonneg _ _ _)
  have hQB : 0 ≤ ∫ u, Q 0 u * Q 1 u ∂μ := integral_nonneg fun u => mul_nonneg (hQpos 0 u) (hQpos 1 u)
  have hn1 : 1 ≤ n := by linarith only [hr, hscale]
  have herror := separationError_of_tuple_le hfit Kr.C₀ Cp hK0 hCp (k:=k) hn1 hf (fun i => i)
  have he := herror.trans (mul_le_mul_of_nonneg_right (show bound ≤ |bound| + 1 by linarith [le_abs_self bound])
    (Real.exp_pos _).le)
  have h : |cov[A 0, A 1; W]| ≤ ((∫ u, F 0 u ^ 2 ∂μ) + ∫ u, F 1 u ^ 2 ∂μ) / 2 +
      E * ∫ u, Q 0 u * Q 1 u ∂μ := by
    obtain ⟨hl, hu⟩ := abs_le.mp hcov
    exact abs_le.mpr ⟨by linarith only [hl,(abs_le.mp hraw).1], by linarith only [hu,(abs_le.mp hraw).2]⟩
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hQB))

end YangMills.Construction.ResponseInTheExpansion
