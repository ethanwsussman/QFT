import Mathlib.Analysis.Convex.Combination
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Response.Frames.ChartVariationOnABond
import YangMills.Polymers.Contours.SitesOfTheTopOfAStep
import YangMills.Polymers.Bounds.RimMomentsOfALaw
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames CellCounting
theorem intermediateLawMoments_of_estimates (hConvex : mixturesOfIntermediateLawsConvex) (hMom : GaussianMomentBound)
    (hRim : Estimates.cutoffDerivMomentsStatement) (hSum : CellCounting.ExpDecaySumBounded)
    (hCut : CutoffFactorIsRadialCutoff) : intermediateLawMoments := by
  classical
  let Wt (T : StepParameters) := weightTotal hSum T.L T.κ
  set Cq : StepParameters → ℕ → ℝ := fun T q =>
    (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * Wt T)) * (4 / T.chainParams.lam) ^ q with hCq
  choose! Cr _ hCr using fun (T : StepParameters) (j q N : ℕ) hρ hcut hlam hCt hW hj hq =>
    hRim T.ballRadius T.p T.chainParams.lam T.Ct (Wt T) hρ hcut hlam hCt hW j q N hj hq
  refine ⟨Cq, Cr, ?_⟩
  have hR : EventuallyInParameters fun T => 1 ≤ T.coupling ∧ 0 ≤ T.Ct := by
    apply eventuallyInParameters_iff.mpr
    filter_upwards [stepParameters_eventually_kernel_bounds (fun _ _ _ _ => 1)] with T h
    exact ⟨le_trans (by norm_num) h.2.2.2.2.1, h.2.2.1⟩
  refine EventuallyInParameters.mono_ordered (EventuallyInParameters.and hConvex hR) ?_
  rintro T hT ⟨hP, hy, hCt0⟩ t x hx ι _ _ d n w M hw hM
  obtain ⟨Ψ, K, hag, hcv, hs0, hsl⟩ := hP t x hx ι d n w M hw hM; have hx1 : 1 ≤ x := hy.trans hx
  have hlam : 0 < T.chainParams.lam := hT.chain_admissible.positivity.2.2.1
  have hρ : 0 < T.ballRadius := div_pos hT.σ_pos (by norm_num)
  have hcut : IsCutoff T.ballRadius T.p := hT.cutoff
  have hκ := hT.κ_pos; obtain ⟨hW0, hWs⟩ := weightTotal_spec hSum hT.odd_L hκ
  have hm : 0 < x * T.chainParams.lam / 4 := by positivity
  obtain ⟨l, -, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero : ∑ i, w i ≠ 0)
  have hA := hM l; have hbd := hA.preservesCellDist.isPseudoMetric
  have hWsum (b₀ : ι) : ∑ b, Real.exp (-(2 * T.κ * d b b₀)) ≤ Wt T := by
    simp_rw [fun i => hA.preservesCellDist i b₀]
    exact hWs (M l).frame hA.isCubicTopTorus.1 ι (fun b => ((M l).embed b).1)
      (Subtype.val_injective.comp hA.embed_injective) (enclosingCell ((M l).embed b₀).1.1)
  set Φ := convexCombinationExponent T.chainParams.lam x w M with hΦ
  have hd : ballDensity (cutoffFactor T.ballRadius T.p) Φ = ballDensity (cutoffFactor T.ballRadius T.p) Ψ :=
    CutoffExpectation.density_congr (fun x hx => (hag x hx).symm)
  have hmean (f) : ballExpectation (cutoffFactor T.ballRadius T.p) Φ f =
      ballExpectation (cutoffFactor T.ballRadius T.p) Ψ f := by
    simp only [ballExpectation, hd]
  have hdensr : ballDensity (fun u => cutoffFactor T.ballRadius T.p (max u 0)) Ψ =
      ballDensity (cutoffFactor T.ballRadius T.p) Ψ := funext fun η => by
    simp [ballDensity, radialWeightProd, norm_nonneg]
  refine ⟨fun q b => ?_, fun j q N b hj hq => ?_⟩
  · rw [hmean]
    have h1 := hMom ι T.ballRadius (x * T.chainParams.lam / 4) T.κ (Wt T) d Ψ K _ hρ hm hκ.le
      (hCut T.ballRadius T.p hρ hcut) hbd hcv hWsum hs0 q b
    simp only [ballExpectation, hdensr] at h1; refine h1.trans (le_of_eq ?_)
    show _ = (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * Wt T)) * (4 / T.chainParams.lam) ^ q * (x ^ q)⁻¹
    rw [show x * T.chainParams.lam / 4 = x * (T.chainParams.lam / 4) by ring, mul_pow, div_pow, div_pow]
    field_simp
  · rw [hd, hmean]
    exact hCr (momentParameters T) j q N hρ hcut hlam hCt0 hW0 hj hq ι x T.κ d Ψ K hx1 hκ.le hbd hcv hWsum hs0 hsl b
end YangMills.Construction.Interpolation
open scoped Topology Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.FamilyNorms
namespace YangMills.Construction.Interpolation
section Calculus
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Convex interpolation preserves the extension and its slope estimate together. -/
private theorem convex_laws (hgood : AdmissiblePotentialStability) {ρ lam x κ : ℝ} (C : ℝ)
    {d : ι → ι → ℝ} (hd : IsPseudoMetricOnBonds d) (hρ : 0 < ρ) (hm : 0 < x * lam / 4) (hκ : 0 ≤ κ) :
    Convex ℝ {P | HasUniformlyConvexLaw ρ lam x κ C d P} := by
  rintro P ⟨A, K, hae, ha, ha0, hsa⟩ Q ⟨B, L, hbe, hb, hb0, hbs⟩ u v hu hv huv
  obtain rfl : v = 1 - u := by linarith
  obtain ⟨M, hc, hc0⟩ := (hgood ι ρ _ κ (x * lam) d hρ hm hκ hd (by linarith)).1
    B A u ⟨L, hb, hb0⟩ ⟨K, ha, ha0⟩ hu (by linarith)
  refine ⟨segmentInterpolant B A u, M, fun η hη => ?_, hc, hc0, fun η hη b e => ?_⟩
  · change u * A η + (1 - u) * B η = u * P η + (1 - u) * Q η; rw [hae η hη, hbe η hη]
  · have hder := (((ha.smooth.differentiable (by norm_num)) η).hasFDerivAt.const_mul u).add
      (((hb.smooth.differentiable (by norm_num)) η).hasFDerivAt.const_mul (1 - u))
    have he : bondPartialDeriv (segmentInterpolant B A u) b η e = u * bondPartialDeriv A b η e +
      (1 - u) * bondPartialDeriv B b η e := DFunLike.congr_fun hder.fderiv (bondVariation b e)
    refine he.symm ▸ (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hsa η hη b e) hu)
      (mul_le_mul_of_nonneg_left (hbs η hη b e) hv)).trans_eq (by ring)
private theorem abs_bondPartialDeriv_halfSqNormOn_le (S : Finset ι) {μ ρ C : ℝ} (hμ : 0 ≤ μ)
    (hC : μ * ρ ≤ C) (ζ : BondField ι) (hζ : ∀ i, ‖ζ i‖ < ρ) (b : ι) (e : BondVector) :
    |bondPartialDeriv (halfSqNormOn μ S) b ζ e| ≤ C * ‖e‖ := by
  have h := (mul_le_mul_of_nonneg_left (hζ b).le hμ).trans hC
  refine (LocalCalculus.abs_fderiv_bondVariation_le (halfSqNormOn μ S) b ζ e).trans
    (mul_le_mul_of_nonneg_right ((LocalCalculus.bondGradNorm_halfSqNormOn_le hμ S ζ b).trans ?_) (norm_nonneg _))
  split_ifs
  · exact h
  · exact (mul_nonneg hμ (norm_nonneg _)).trans h
end Calculus
section EvaluationMaps
variable {F : BlockFrame} {ι : Type} [Fintype ι] [DecidableEq ι]
private abbrev ChordBond (F : BlockFrame) : Type := ↥(chordBonds (finiteCells F))
open CoordinateExtension (extendByZeroCLM extendByZeroCLM_apply)
private theorem abs_bondPartialDeriv_frozenExponent_le {lam x ρ C : ℝ} {j : ι → ChordBond F}
    (hj : Function.Injective j) (Λ : Finset ι) {Ψ : StepVariable (finiteCells F) → ℝ} (hρ : 0 < ρ)
    (hc : 0 ≤ x * lam) (hC : x * lam * ρ ≤ C)
    (hd : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → DifferentiableAt ℝ Ψ η)
    (hs : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) → ∀ (b : ChordBond F) (e : BondVector),
      |bondPartialDeriv Ψ b η e| ≤ C * ‖e‖) {ζ : BondField ι} (hζ : ∀ i, ‖ζ i‖ < ρ) (i : ι)
    (e : BondVector) : |bondPartialDeriv (frozenExponent lam x j Λ Ψ) i ζ e| ≤ C * ‖e‖ := by
  have hb := CoordinateExtension.norm_extendByZero_lt j Λ hj hρ ζ hζ
  have hf : HasFDerivAt Ψ (fderiv ℝ Ψ (extendByZero j Λ ζ)) (extendByZeroCLM j Λ ζ) := by
    rw [extendByZeroCLM_apply]; exact (hd _ hb).hasFDerivAt
  have hsum := (hf.comp ζ (extendByZeroCLM j Λ).hasFDerivAt).add
    ((LocalCalculus.contDiff_halfSqNormOn (x * lam) (Finset.univ \ Λ)).differentiable (by norm_num) ζ).hasFDerivAt
  have he : frozenExponent lam x j Λ Ψ = (Ψ ∘ extendByZeroCLM j Λ) + halfSqNormOn (x * lam) (Finset.univ \ Λ) := by
    ext η; simp only [Pi.add_apply, Function.comp_apply, extendByZeroCLM_apply, frozenExponent, halfSqNormOn]
  rw [he, bondPartialDeriv, hsum.fderiv, _root_.add_apply,
    ContinuousLinearMap.comp_apply, extendByZeroCLM_apply, bondVariation, CoordinateExtension.extendByZero_single]
  by_cases hi : i ∈ Λ
  · have hz : fderiv ℝ (halfSqNormOn (x * lam) (Finset.univ \ Λ)) ζ (Pi.single i e) = 0 := by
      simpa only [bondVariation, if_neg (show i ∉ Finset.univ \ Λ by simpa using hi)] using!
        BondSumCalculus.fderiv_weightedNormSq_bondVariation (Finset.univ \ Λ) (fun _ => x * lam / 2) ζ i e
    rw [if_pos hi, hz, add_zero]; exact hs _ hb _ _
  · rw [if_neg hi, map_zero, zero_add]; exact abs_bondPartialDeriv_halfSqNormOn_le _ hc hC ζ hζ i e
private theorem frozenExponent_law (hgood : AdmissiblePotentialStability) {lam x ρ κ C : ℝ}
    {d : ι → ι → ℝ} {j : ι → ChordBond F} {P : StepVariable (finiteCells F) → ℝ} (hj : Function.Injective j)
    (Λ : Finset ι) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hm : 0 < x * lam / 4) (hC : x * lam * ρ ≤ C * x)
    (hdist : PreservesCellDist j d) (hP : HasUniformlyConvexLaw ρ lam x κ C (chordBondDist F) P) :
    HasUniformlyConvexLaw ρ lam x κ C d (frozenExponent lam x j Λ P) := by
  obtain ⟨A, K, he, ha, ha0, hs⟩ := hP
  have hμ : 2 * (x * lam / 4) ≤ x * lam := by linarith
  have hA := (hgood (ChordBond F) ρ _ κ (x * lam) (chordBondDist F)
    hρ hm hκ frameChord_pseudoMetric hμ).2.2.2 ι j A hj ⟨K, ha, ha0⟩
  have hd : d = fun i i' => chordBondDist F (j i) (j i') := funext fun i => funext (hdist i)
  rw [← hd] at hA; have hf := (hgood ι ρ _ κ (x * lam) d hρ hm hκ hdist.isPseudoMetric hμ).2.2.1 _ Λ hA
  have hrest (ζ : BondField ι) : pushforwardField j (restrictToBonds Λ ζ) = extendByZero j Λ ζ := funext fun b => by
    unfold pushforwardField extendByZero restrictToBonds
    conv_rhs => rw [← Finset.univ_inter Λ, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ Λ <;> simp [hi]
  have eq : frozenPotential Λ (x * lam) (fun ξ => A (pushforwardField j ξ)) = frozenExponent lam x j Λ A := by
    funext ζ; rw [frozenPotential, hrest, halfSqNormOn, Finset.compl_eq_univ_sdiff, frozenExponent]
  rw [eq] at hf; obtain ⟨M, hc, hc0⟩ := hf
  refine ⟨frozenExponent lam x j Λ A, M, fun ζ hζ => ?_, hc, hc0, fun ζ hζ i e => ?_⟩
  · rw [frozenExponent, frozenExponent, he _ (CoordinateExtension.norm_extendByZero_lt j Λ hj hρ ζ hζ)]
  · exact abs_bondPartialDeriv_frozenExponent_le hj Λ hρ (by linarith) hC
      (fun η _ => (ha.smooth.differentiable (by norm_num)) η) hs hζ i e
end EvaluationMaps
section Frames
variable {F : BlockFrame}
private structure SlopeBounds (T : StepParameters) : Prop where
  lam_pos : 0 < T.chainParams.lam
  Ct_ge : 2 * (T.chainParams.lam + 1) ≤ T.Ct
  σ_le_one : T.σ ≤ 1
  size_bound : T.Ct * T.σ + T.σ / 64 ≤ 1 / (64 * (T.L : ℝ))
  contour_bound : T.Ct * T.σ + 5 * (T.L : ℝ) * (T.σ / 64) ≤ 1 / 2
  one_le_coupling : 1 ≤ T.coupling
private theorem slopeBounds_eventually : EventuallyInParameters SlopeBounds := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp eventually_comparisonFloors,
    stepParameters_eventually_chart_room, stepParameters_eventually_ordered,
    stepParameters_eventually_scaled_width (fun _ _ _ _ => 1) one_pos,
    stepParameters_eventually_scaled_width (fun _ L _ Ct => Ct + 5 * (L : ℝ) / 64)
      (by norm_num : (0 : ℝ) < 1 / 2)] with T hFl hroom hT hσ hcont
  refine ⟨hT.chain_admissible.positivity.2.2.1, hFl.slope, by simpa using hσ, hroom.1, ?_,
    one_le_two.trans hFl.coupling⟩
  linarith only [hcont]
variable {T : StepParameters}
private theorem interpolatedFrame_isChartBasePoint (hf : SlopeBounds T) {t : ℕ} {m : ℕ} {s : ℝ}
    {V : F.GaugeField F.top} (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hsm : InterpolatedFrameSmall s T.a T.chainParams.ρA T.Ct T.σ m V) :
    IsChartBasePoint T (fun z i => interpolatedFrame s T.a T.chainParams.ρA m (z, i) V) V := by
  have hρ : T.ballRadius = T.σ / 64 := rfl
  refine ⟨fun b hb => hsm.norm_add_le b hb, fun b hb => ?_, ?_, fun c h π hh => ?_⟩
  · rw [hρ]; linarith [hsm.norm_le b hb, hf.size_bound]
  · have h1 := hsm.small_curvature
    have e : interpolatedCoords s T.a T.chainParams.ρA m V 0 =
        fun z i => interpolatedFrame s T.a T.chainParams.ρA m (z, i) V := funext fun z => funext fun i => by
      unfold interpolatedCoords
      rw [show stepCoordinates (0 : StepVariable (finiteCells F)) z i = 0 from
        (stepCoordinateMap (finiteCells F) z i).map_zero, add_zero]
    unfold interpolatedField at h1; rwa [e] at h1
  · rw [hρ]; linarith [hsm.contour_near_one c h π (hF.1 ▸ hh), hf.contour_bound]
private noncomputable def zeroFamily : LocalFamily := fun _ _ _ => 0
end Frames
theorem mixturesOfIntermediateLawsConvex_proof (hA : ConvexAboveChartPoint)
    (hN : interpolatedFramesControlled) (hS : interpolatedSlopeSmallOnTorus)
    (hgood : AdmissiblePotentialStability) : mixturesOfIntermediateLawsConvex := by
  refine EventuallyInParameters.mono_ordered ((EventuallyInParameters.and hA hN).and
    (EventuallyInParameters.and hS slopeBounds_eventually)) ?_
  rintro T hT ⟨⟨hAt, hNt⟩, hSt, hf⟩ t x hx ι _ _ d n w M hw hM
  have hlam := hf.lam_pos; have hx1 : 1 ≤ x := hf.one_le_coupling.trans hx
  have hx0 : 0 < x := by linarith
  have hρ0 := StepParameters.ballRadius_pos_of hT.σ_pos
  have hρ1 : T.ballRadius ≤ 1 / 64 := div_le_div_of_nonneg_right hf.σ_le_one (by norm_num : (0 : ℝ) ≤ 64)
  have hCt : 0 ≤ T.Ct := by linarith [hf.Ct_ge]
  have hm : 0 < x * T.chainParams.lam / 4 := by positivity
  have hκ : 0 ≤ T.κ := hT.κ_pos.le
  obtain ⟨i, -, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.2.trans_ne one_ne_zero : ∑ i, w i ≠ 0)
  have hbd := (hM i).preservesCellDist.isPseudoMetric
  have he : convexCombinationExponent T.chainParams.lam x w M = ∑ l, w l • ((M l).exponent T.chainParams.lam x) := by
    ext η; simp [convexCombinationExponent, Finset.sum_apply]
  rw [he]
  refine (convex_laws hgood T.Ct hbd hρ0 hm hκ).sum_mem
    (z := fun l => (M l).exponent T.chainParams.lam x) (fun l _ => hw.1 l) hw.2 (fun l _ => ?_)
  have hC : x * T.chainParams.lam * T.ballRadius ≤ T.Ct * x := by
    have h4 : T.chainParams.lam * T.ballRadius ≤ T.Ct := by nlinarith [hf.Ct_ge]
    linarith only [mul_le_mul_of_nonneg_left h4 hx0.le]
  refine frozenExponent_law hgood (P := (M l).potential) (hM l).embed_injective (M l).active hρ0 hκ hm hC
    (hM l).preservesCellDist ?_
  let F := (M l).frame; let V := (M l).topField
  have hF := (hM l).isCubicTopTorus; have hV := (hM l).isSmallCurvature
  have hD : T.Ct * T.ballRadius + T.chainParams.lam + 1 ≤ T.Ct := by nlinarith [hf.Ct_ge]
  have above (s : ℝ) (f : LocalFamily) (ν : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
      (hfam : HasDecayingDerivs T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
      HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct (chordBondDist F)
        (exponentInChart T.a x (fun z i => interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) (z, i) V) f ν V) := by
    have hpt := interpolatedFrame_isChartBasePoint hf hF ((hNt t x hx).single F V s hF hV hs0 hs1).2
    obtain ⟨⟨A, K, he, hcv, ha0⟩, h2⟩ := hAt t x f F V _ ν hx hfam hF hV hpt
      (ExponentConvexity.mul_abs_bondPartialDeriv_le_one fun b hb e he =>
        (mul_le_mul_of_nonneg_right (show x ≤ x ^ 2 by nlinarith only [hx1]) (abs_nonneg _)).trans
          ((hSt t x hx F V s hF hV hs0 hs1).norm_sq_le b hb e he)) hν0 hν1
    refine ⟨A, K, he, hcv, ha0, fun η hη b e => ?_⟩
    have hag : A =ᶠ[𝓝 η] exponentInChart T.a x (fun z i => interpolatedFrame s T.a T.chainParams.ρA
      (frameRadius x) (z, i) V) f ν V := Filter.eventually_of_mem
      ((LocalCalculus.isOpen_openPolyball (ι := ChordBond F) hρ0).mem_nhds hη) fun ζ hζ => he ζ hζ
    rw [bondPartialDeriv, hag.fderiv_eq]
    exact (h2 η hη b e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hx0.le) (norm_nonneg e))
  have hl := (hM l).isIntermediateLaw; generalize (M l).potential = Ψ at hl ⊢
  rcases hl with ⟨s, φ, hs0, hs1, hφ⟩ | ⟨s, τ, hs0, hs1, hτ0, hτ1⟩
  · have hP := above s φ 1 hs0 hs1 ⟨hφ.smooth, hφ.decay⟩ zero_le_one le_rfl; unfold exponentInChart at hP
    simp only [one_mul] at hP; exact hP
  · have hE : (0 : ℝ) ≤ T.E := by linarith [hT.one_le_E]
    have hE₃ : 0 ≤ T.energyRatio := div_nonneg hE hT.η₃_pos.le
    have hz : HasDecayingDerivs T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio zeroFamily := by
      refine ⟨fun _ _ _ _ _ _ _ _ => contDiffAt_const, ?_⟩
      intro G _ y W k c X _ _ _ _; erw [ZeroFamilyRegular.bondDeriv_zero W c X, abs_zero]
      exact div_nonneg (by split_ifs <;> assumption) (ZeroFamilyRegular.torusDecayWeight_nonneg _ _ _)
    have hP := above s zeroFamily 0 hs0 hs1 hz le_rfl zero_le_one; unfold exponentInChart at hP
    simp only [zero_mul, sub_zero] at hP
    obtain ⟨K, hk, hk0⟩ := (hgood (ChordBond F) T.ballRadius _ T.κ (x * T.chainParams.lam)
      (chordBondDist F) hρ0 hm hT.κ_pos.le frameChord_pseudoMetric (by linarith)).2.1
    have hQ : HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct (chordBondDist F)
        (totalQuadratic T.chainParams.lam x) := by
      refine ⟨halfSqNormOn (x * T.chainParams.lam) Finset.univ, K, fun _ _ => rfl, hk, hk0, fun η hη b e => ?_⟩
      exact abs_bondPartialDeriv_halfSqNormOn_le Finset.univ (by positivity : 0 ≤ x * T.chainParams.lam) hC η hη b e
    have hconv := convex_laws hgood T.Ct (frameChord_pseudoMetric (F := F)) hρ0 hm hT.κ_pos.le
    exact hconv hP hQ hτ0 (sub_nonneg.mpr hτ1) (by ring)
end YangMills.Construction.Interpolation
