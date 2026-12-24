import YangMills.Polymers.Contours.FiniteProductMeasures
import YangMills.Gibbs.FiniteGaussianProjections

noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentMethod
section StandardGaussian
variable {J : Type} [Fintype J] [DecidableEq J]
private theorem pi_gaussianReal_eq_withDensity : Measure.pi (fun _ : J => gaussianReal 0 1) =
      (volume : Measure (J → ℝ)).withDensity fun x => ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (x j)) := by
  have h := gaussianReal_of_var_ne_zero 0 (v := 1) one_ne_zero
  haveI : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 1)) := by rw [← h]; infer_instance
  rw [h, volume_pi, FiniteProductMeasures.pi_withDensity_eq (X := fun _ : J => ℝ)
    (fun _ => volume) (fun _ => gaussianPDF 0 1) (fun _ => measurable_gaussianPDF 0 1)]
  congr 1
  exact funext fun x => (ENNReal.ofReal_prod_of_nonneg (fun j _ => gaussianPDFReal_nonneg 0 1 (x j))).symm
private def standardDensity (x : EuclideanSpace ℝ J) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)
private theorem standardDensity_nonneg (x : EuclideanSpace ℝ J) : 0 ≤ standardDensity x := by
  unfold standardDensity; positivity
private theorem hasFDerivAt_standardDensity (x : EuclideanSpace ℝ J) :
    HasFDerivAt standardDensity ((-standardDensity x) • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hd := ((hn.const_mul (-(1 / 2 : ℝ))).exp).const_mul ((Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J)
  suffices hmul : (-standardDensity x) • innerSL ℝ x =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J •
        Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) • (-(1 / 2 : ℝ)) • (2 • innerSL ℝ x) by rwa [hmul]
  rw [← ofNat_smul_eq_nsmul ℝ 2 (innerSL ℝ x)]; simp only [standardDensity, smul_smul]
  congr 1; ring
private theorem measurable_ofReal_standardDensity :
    Measurable fun x : EuclideanSpace ℝ J => ENNReal.ofReal (standardDensity x) := by
  unfold standardDensity; fun_prop
private theorem stdGaussian_eq_withDensity : stdGaussian (EuclideanSpace ℝ J) =
    (volume : Measure (EuclideanSpace ℝ J)).withDensity (fun x => ENNReal.ofReal (standardDensity x)) := by
  let hvol : MeasurePreserving (@WithLp.toLp 2 (J → ℝ)) := PiLp.volume_preserving_toLp J
  have h (t : ℝ) : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]; congr 2; ring
  have hp (x : J → ℝ) : standardDensity (WithLp.toLp 2 x) = ∏ j, gaussianPDFReal 0 1 (x j) := by
    simp only [standardDensity, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, h,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, Finset.mul_sum]
  ext U hU
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity, Measure.map_apply hvol.measurable hU,
    withDensity_apply _ (hvol.measurable hU), withDensity_apply _ hU]
  simp_rw [← hp]; exact hvol.setLIntegral_comp_preimage hU measurable_ofReal_standardDensity
private theorem integral_stdGaussian_eq (h : EuclideanSpace ℝ J → ℝ) :
    ∫ w, h w ∂stdGaussian (EuclideanSpace ℝ J) = ∫ w, standardDensity w * h w := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul measurable_ofReal_standardDensity
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (standardDensity_nonneg _), smul_eq_mul]
private theorem integrable_standardDensity_mul {h : EuclideanSpace ℝ J → ℝ}
    (hi : Integrable h (stdGaussian (EuclideanSpace ℝ J))) : Integrable (fun w => standardDensity w * h w) volume := by
  rw [stdGaussian_eq_withDensity, integrable_withDensity_iff_integrable_smul' measurable_ofReal_standardDensity
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  simpa only [ENNReal.toReal_ofReal (standardDensity_nonneg _), smul_eq_mul] using hi
end StandardGaussian
section PolynomialMoments
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompleteSpace H]
theorem integrable_one_add_norm_pow (ν : Measure H) [IsGaussian ν] (m : ℕ) : Integrable (fun w => (1 + ‖w‖) ^ m) ν := by
  have h : MemLp (fun w : H => 1 + ‖w‖) m ν := (memLp_const (1 : ℝ)).add (IsGaussian.memLp_id ν m (by simp)).norm
  simpa only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))]
    using h.integrable_norm_pow'
theorem integrable_temperate (ν : Measure H) [IsGaussian ν] {h : H → ℝ}
    (hh : Function.HasTemperateGrowth h) : Integrable h ν := by
  obtain ⟨k, C, hC⟩ := hh.2 0
  refine ((integrable_one_add_norm_pow ν k).const_mul C).mono' hh.1.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  simpa only [norm_iteratedFDeriv_zero] using hC w

theorem temperate_fderiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Function.HasTemperateGrowth f) :
    Function.HasTemperateGrowth (fderiv ℝ f) := by
  refine ⟨(contDiff_infty_iff_fderiv.mp hf.1).2, fun n => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using hf.2 (n + 1)
end PolynomialMoments
section SteinIdentity
variable {J : Type} [Fintype J] [DecidableEq J]
private theorem stein_stdGaussian (f : EuclideanSpace ℝ J → ℝ) (hf : Differentiable ℝ f)
    (a : EuclideanSpace ℝ J) (i₀ : Integrable f (stdGaussian (EuclideanSpace ℝ J)))
    (i₁ : Integrable (fun w => inner ℝ w a * f w) (stdGaussian (EuclideanSpace ℝ J)))
    (i₂ : Integrable (fun w => fderiv ℝ f w a) (stdGaussian (EuclideanSpace ℝ J))) :
    ∫ w, inner ℝ w a * f w ∂stdGaussian (EuclideanSpace ℝ J) = ∫ w, fderiv ℝ f w a ∂stdGaussian (EuclideanSpace ℝ J) := by
  have hleft (x : EuclideanSpace ℝ J) : f x * fderiv ℝ standardDensity x a =
      -(standardDensity x * (inner ℝ x a * f x)) := by
    rw [(hasFDerivAt_standardDensity x).fderiv]
    simp [innerSL_apply_apply] <;> ring
  have hbp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := standardDensity)
    (v := a) ?_ ?_ ?_ (fun x _ => hf x) (fun x _ => (hasFDerivAt_standardDensity x).differentiableAt)
  · rw [integral_stdGaussian_eq, integral_stdGaussian_eq]
    simp only [hleft, mul_comm (fderiv ℝ f _ a) (standardDensity _), integral_neg] at hbp; linarith only [hbp]
  · simpa only [mul_comm (fderiv ℝ f _ a) (standardDensity _)] using integrable_standardDensity_mul i₂
  · simp only [hleft]; exact (integrable_standardDensity_mul i₁).neg
  · simpa only [mul_comm (f _) (standardDensity _)] using (integrable_standardDensity_mul i₀)
open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem stein_multivariateGaussian (G : Matrix J J ℝ) (hG : G.PosSemidef) (Φ : EuclideanSpace ℝ J → ℝ)
    (ht : Function.HasTemperateGrowth Φ) (j : J) : ∫ ζ, ζ j * Φ ζ ∂multivariateGaussian 0 G =
      ∫ ζ, fderiv ℝ Φ ζ (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) ∂multivariateGaussian 0 G := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt G) with hT
  have hself : IsSelfAdjoint T := (CFC.sqrt_nonneg G).isSelfAdjoint.map _
  have hTT : T (T (EuclideanSpace.single j 1)) = Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1) := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hT, ← map_mul, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
  let ν := multivariateGaussian 0 G
  let v := Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)
  have hmap : MeasurePreserving T (stdGaussian (EuclideanSpace ℝ J)) ν :=
    ⟨T.continuous.measurable, by simp only [ν, multivariateGaussian, zero_add, hT]⟩
  have hΦ := (contDiff_infty_iff_fderiv.mp ht.1).1
  have i₁ : Integrable (fun ζ => ζ j * Φ ζ) ν :=
    integrable_temperate ν ((EuclideanSpace.proj j : EuclideanSpace ℝ J →L[ℝ] ℝ).hasTemperateGrowth.mul ht)
  have i₂ : Integrable (fun ζ => fderiv ℝ Φ ζ v) ν :=
    integrable_temperate ν ((ContinuousLinearMap.apply ℝ ℝ v).hasTemperateGrowth.comp (temperate_fderiv ht))
  have e1 (w : EuclideanSpace ℝ J) : inner ℝ w (T (EuclideanSpace.single j 1)) = (T w) j := by
    rw [real_inner_comm, ← hself.adjoint_eq, ContinuousLinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_single_left, hself.adjoint_eq]
  have e2 (w) : fderiv ℝ (Φ ∘ T) w (T (EuclideanSpace.single j 1)) = fderiv ℝ Φ (T w) v := by
    rw [((hΦ (T w)).hasFDerivAt.comp w T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hTT]
  have hs := stein_stdGaussian (Φ ∘ T) (hΦ.comp T.differentiable) (T (EuclideanSpace.single j 1))
    (hmap.integrable_comp_of_integrable (integrable_temperate ν ht))
    (by simp_rw [e1]; exact hmap.integrable_comp_of_integrable i₁)
    (by simp_rw [e2]; exact hmap.integrable_comp_of_integrable i₂)
  simp_rw [e1, e2] at hs; change (∫ ζ, ζ j * Φ ζ ∂ν) = ∫ ζ, fderiv ℝ Φ ζ v ∂ν
  rw [← hmap.map_eq, integral_map hmap.aemeasurable (hmap.map_eq.symm ▸ i₁.aestronglyMeasurable),
    integral_map hmap.aemeasurable (hmap.map_eq.symm ▸ i₂.aestronglyMeasurable)]
  exact hs
end SteinIdentity

section PolynomialStein
open MvPolynomial Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private abbrev evalEuclidean (P : MvPolynomial ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ := eval x.ofLp P

private theorem eval_temperate (P : MvPolynomial ι ℝ) : Function.HasTemperateGrowth (evalEuclidean P) := by
  change Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ ι => eval x.ofLp P)
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact Function.HasTemperateGrowth.const c
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (EuclideanSpace.proj j : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasTemperateGrowth

private theorem fderiv_evalEuclidean (P : MvPolynomial ι ℝ) (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (evalEuclidean P) x v = ∑ i, eval x.ofLp (pderiv i P) * v i := by
  have diff (Q : MvPolynomial ι ℝ) : Differentiable ℝ (evalEuclidean Q) := (eval_temperate Q).1.differentiable (by simp)
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [show evalEuclidean (C c) = fun _ : EuclideanSpace ℝ ι => c by ext; simp [evalEuclidean]]
    simp
  | add p q hp hq =>
    rw [show evalEuclidean (p+q) = fun y => evalEuclidean p y + evalEuclidean q y by ext; simp [evalEuclidean],
      fderiv_fun_add (diff p x) (diff q x)]
    simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj j
    rw [show evalEuclidean (p * X j) = fun y => evalEuclidean p y * L y by ext; simp [evalEuclidean, L],
      fderiv_fun_mul (diff p x) (L.differentiable x), L.fderiv]
    simp [hp, Derivation.leibniz, pderiv_X, Pi.single_apply, mul_assoc, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, smul_eq_mul, L, mul_left_comm, mul_comm, evalEuclidean]
    simp [apply_ite, mul_add, Finset.sum_add_distrib, mul_ite, mul_left_comm]

theorem integrable_and_stein_eval_multivariateGaussian (G : Matrix ι ι ℝ) (hG : G.PosSemidef) :
    (∀ P : MvPolynomial ι ℝ, Integrable (fun x : EuclideanSpace ℝ ι => eval (fun i => x i) P)
    (multivariateGaussian 0 G)) ∧ ∀ (j : ι) (P : MvPolynomial ι ℝ), ∫ x : EuclideanSpace ℝ ι,
    eval (fun i => x i) (X j * P) ∂(multivariateGaussian 0 G) = ∑ k, G j k *
    ∫ x : EuclideanSpace ℝ ι, eval (fun i => x i) (pderiv k P) ∂(multivariateGaussian 0 G) := by
  let ν := multivariateGaussian 0 G
  have hGsymm : G.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hG.isHermitian
  have hi (P : MvPolynomial ι ℝ) := integrable_temperate ν (eval_temperate P); refine ⟨hi, fun j P => ?_⟩
  have hst := stein_multivariateGaussian G hG (evalEuclidean P) (eval_temperate P) j
  have col (i : ι) : (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) i = G j i := by
    change (G *ᵥ Pi.single j 1) i = _; rw [Matrix.mulVec_single_one]; exact hGsymm.apply j i
  simp_rw [fderiv_evalEuclidean, col] at hst; simp only [map_mul, eval_X]
  change (∫ x, x j * evalEuclidean P x ∂ν) = _
  rw [hst, integral_finsetSum _ fun k _ => (hi (pderiv k P)).mul_const _]
  simp_rw [integral_mul_const]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem integrable_and_stein_of_centeredGaussian {C : ι → ι → ℝ} {μ : Measure (ι → ℝ)}
    (h : WickMoments.IsCenteredGaussian C μ) (hs : ∀ i j, C i j = C j i)
    (hp : ∀ t : ι → ℝ, 0 ≤ ∑ i, ∑ j, t i * C i j * t j) : (∀ P : MvPolynomial ι ℝ, Integrable (fun ξ => eval ξ P) μ) ∧
    ∀ (j : ι) (P : MvPolynomial ι ℝ), ∫ ξ, eval ξ (X j * P) ∂μ = ∑ k, C j k * ∫ ξ, eval ξ (pderiv k P) ∂μ := by
  haveI := h.1
  have hC := WickMoments.posSemidef_of_covariance hs hp
  let ν := multivariateGaussian 0 (Matrix.of C)
  have hmap : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) μ ν :=
    ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, h.map_toLp hC⟩
  obtain ⟨hi, hstein⟩ := integrable_and_stein_eval_multivariateGaussian (Matrix.of C) hC
  have transfer (P : MvPolynomial ι ℝ) : ∫ x, evalEuclidean P x ∂ν = ∫ ξ, eval ξ P ∂μ :=
    (hmap.integral_comp' (evalEuclidean P)).symm
  refine ⟨fun P => hmap.integrable_comp_of_integrable (hi P), fun j P => ?_⟩
  have hν : (∫ x, evalEuclidean (X j * P) x ∂ν) = ∑ k, C j k * ∫ x, evalEuclidean (pderiv k P) x ∂ν := hstein j P
  simpa only [transfer] using hν

end PolynomialStein
end YangMills.Construction.MomentMethod
