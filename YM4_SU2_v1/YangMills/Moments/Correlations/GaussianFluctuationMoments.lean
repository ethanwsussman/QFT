import YangMills.Moments.Correlations.MeanScoresInALimitFieldProof
import Mathlib.Analysis.Matrix.Order
section
noncomputable section
namespace YangMills.Construction.MomentMethod
open MeasureTheory ProbabilityTheory
def sumAlong {X ι : Type} (e : ι → X → ℝ) (l : List ι) (x : X) : ℝ := (l.map fun c => e c x).sum
/-- The integral formula for the finite moment is meaningful even for a nonmeasurable function. -/
def momentBoundStatement : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (k : ℕ) (C x : ℝ), 1 ≤ k → 0 < x → (∀ y, 0 ≤ f y) →
    ∫⁻ y, ENNReal.ofReal (f y ^ (2 * k)) ∂μ ≤ ENNReal.ofReal (C * (x ^ k)⁻¹) →
    eLpNorm' f ((2 * k : ℕ) : ℝ) μ ≤ ENNReal.ofReal ((|C| + 1) * x ^ (-(1 / 2) : ℝ))
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def unitVariation (j : Fin 3 × ι) : ColdStepAtMirrorFrames.BondField ι :=
  ColdStepAtMirrorFrames.bondVariation j.2 (EuclideanSpace.single j.1 1)
def fieldOfCoordinates (ζ : EuclideanSpace ℝ (Fin 3 × ι)) : ColdStepAtMirrorFrames.BondField ι :=
  fun b => WithLp.toLp 2 fun e => ζ (e, b)
def gradientCoord (p : ℝ → ℝ) (Ψ : ColdStepAtMirrorFrames.BondField ι → ℝ) (η : ColdStepAtMirrorFrames.BondField ι)
    (j : Fin 3 × ι) : ℝ :=
  fderiv ℝ Ψ η (unitVariation j) + WeightedResponses.cutoffRadialDeriv p (η j.2) (EuclideanSpace.single j.1 1)
def driftCoord (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (p : ℝ → ℝ) (Ψ : ColdStepAtMirrorFrames.BondField ι → ℝ)
    (η : ColdStepAtMirrorFrames.BondField ι) (j : Fin 3 × ι) : ℝ := ∑ i, G j i * gradientCoord p Ψ η i - η j.2 j.1
def driftField (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (p : ℝ → ℝ) (Ψ : ColdStepAtMirrorFrames.BondField ι → ℝ)
    (η : ColdStepAtMirrorFrames.BondField ι) : ColdStepAtMirrorFrames.BondField ι :=
  fun b => WithLp.toLp 2 fun e => driftCoord G p Ψ η (e, b)
open ColdStepAtMirrorFrames WeightedResponses in
private theorem measurable_cutoffRadialDeriv (p : ℝ → ℝ) (b : ι) (v : BondVector) :
    Measurable fun η : BondField ι => cutoffRadialDeriv p (η b) v := by
  have hn := (continuous_apply b : Continuous fun η : BondField ι => η b).norm.measurable
  exact ((measurable_deriv p).comp hn).mul (((continuous_apply b).inner continuous_const).measurable.div hn)
open ColdStepAtMirrorFrames WeightedResponses in
theorem measurable_driftCoord (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ)
    (hΨ : ContDiff ℝ 1 Ψ) (j : Fin 3 × ι) : Measurable fun η => driftCoord G p Ψ η j := by
  refine Measurable.sub (Finset.measurable_sum _ fun i _ => Measurable.const_mul ?_ _) ?_
  · exact (((hΨ.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable).add
      (measurable_cutoffRadialDeriv p _ _)
  · exact (show Continuous fun η : BondField ι => (η j.2) j.1 by fun_prop).measurable
def rotationComparisonStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : ℝ) (p : ℝ → ℝ) (Ψ Φ : ColdStepAtMirrorFrames.BondField ι → ℝ)
    (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (A : ℝ),
    0 < ρ → ColdStepAtMirrorFrames.IsCutoff ρ p → ContDiff ℝ 1 Ψ → G.PosSemidef → Function.HasTemperateGrowth Φ → 0 ≤ A →
    (∀ j, MemLp (fun η => driftCoord G p Ψ η j) 2
      (ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ)) →
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → ∫⁻ z : ColdStepAtMirrorFrames.BondField ι × EuclideanSpace ℝ (Fin 3 × ι),
        ‖fderiv ℝ Φ (Real.cos θ • z.1 + Real.sin θ • fieldOfCoordinates z.2) (driftField G p Ψ z.1)‖ₑ
          ∂((ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ).prod
            (multivariateGaussian 0 G)) ≤ ENNReal.ofReal A) →
    |(∫ η, Φ η ∂ConvexObservables.normalizedBallLaw (ColdStepAtMirrorFrames.cutoffFactor ρ p) Ψ) -
      ∫ ζ, Φ (fieldOfCoordinates ζ) ∂multivariateGaussian 0 G| ≤ A
end

section
variable {X ι : Type} [MeasurableSpace X] {μ : Measure X}
open FiniteProductMoments
theorem sumAlong_bound {k : ℕ} {e : ι → X → ℝ} {b : ℝ} (hk : 1 ≤ k) (h : ∀ c, HasLpBound μ k (e c) b) (l : List ι) :
    HasLpBound μ k (sumAlong e l) (l.length * b) := by
  induction l with
  | nil =>
    rw [show sumAlong e [] = (fun _ => 0) from funext fun x => by simp [sumAlong]]
    simpa using HasLpBound.zero (μ := μ) (k := k)
  | cons c l ih =>
    refine ((h c).add hk ih).congr_le (fun x => by simp [sumAlong]) ?_; simp [add_mul, add_comm]

theorem momentBound : momentBoundStatement := by
  intro X _ μ f k C x hk hx hf hm; have hk2 : 0 < 2 * k := by omega
  have hp : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk2
  have hnorm := (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ := μ) (f := f) hp).symm
  simp only [ENNReal.rpow_natCast, Real.enorm_of_nonneg (hf _), ← ENNReal.ofReal_pow (hf _)] at hnorm
  rw [← ENNReal.rpow_le_rpow_iff hp, ENNReal.rpow_natCast, ENNReal.rpow_natCast, hnorm,
    ← ENNReal.ofReal_pow (by positivity)]
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  have e2 : (x ^ (-(1 / 2) : ℝ)) ^ (2 * k) = (x ^ k)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      show -(1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) = -(k : ℝ) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [mul_pow, e2]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hC1 : (1 : ℝ) ≤ |C| + 1 := le_add_of_nonneg_left (abs_nonneg C)
  exact (le_abs_self C).trans ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hC1 hk2.ne'))
end

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open ColdStepAtMirrorFrames ConvexObservables WeightedResponses
section BondFields
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private def fieldOfCoordinatesCLM : EuclideanSpace ℝ (Fin 3 × ι) →L[ℝ] BondField ι := LinearMap.toContinuousLinearMap
    { toFun := fieldOfCoordinates
      map_add' := fun a b => funext fun c => by ext e; simp [fieldOfCoordinates]
      map_smul' := fun r a => funext fun c => by
        ext e
        simp [fieldOfCoordinates] }
private theorem fieldOfCoordinatesCLM_apply (ζ : EuclideanSpace ℝ (Fin 3 × ι)) :
    fieldOfCoordinatesCLM ζ = fieldOfCoordinates ζ := rfl
private theorem clm_apply_eq_sum (l : BondField ι →L[ℝ] ℝ) (κ : BondField ι) :
    l κ = ∑ j : Fin 3 × ι, κ j.2 j.1 * l (unitVariation j) := by
  conv_lhs => rw [eq_sum_bondBasisVector κ]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (Equiv.prodComm ι (Fin 3)).sum_comp (fun j => κ j.2 j.1 * l (unitVariation j))
private theorem fderiv_add_cutoff_eq_sum_gradientCoord (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) (η κ : BondField ι) :
    fderiv ℝ Ψ η κ + ∑ b, cutoffRadialDeriv p (η b) (κ b) = ∑ i : Fin 3 × ι, κ i.2 i.1 * gradientCoord p Ψ η i := by
  simp only [gradientCoord, mul_add, Finset.sum_add_distrib]; rw [← clm_apply_eq_sum]; congr 1
  rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun b _ => ?_
  simp only [cutoffRadialDeriv, EuclideanSpace.inner_single_right]
  rw [PiLp.inner_apply, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
private def rotatedPoint (θ : ℝ) (η : BondField ι) (ζ : EuclideanSpace ℝ (Fin 3 × ι)) : BondField ι :=
  Real.cos θ • η + Real.sin θ • fieldOfCoordinatesCLM ζ
variable (F : BondField ι → ℝ) (hF : Function.HasTemperateGrowth F)
-- For either variable of the rotation, the chain rule evaluates the same Hessian.
include hF in
private theorem fderiv_gradient_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → BondField ι}
    {x : E} {D : E →L[ℝ] BondField ι} {a : ℝ} (h : HasFDerivAt φ (a • D) x) (j : Fin 3 × ι) (v : E) : fderiv ℝ
    (fun y => fderiv ℝ F (φ y) (unitVariation j)) x v = a * fderiv ℝ (fderiv ℝ F) (φ x) (D v) (unitVariation j) := by
  have hd := (contDiff_infty_iff_fderiv.mp (temperate_fderiv hF).1).1
  have hc := (ContinuousLinearMap.apply ℝ ℝ (unitVariation j)).hasFDerivAt.comp x ((hd (φ x)).hasFDerivAt.comp x h)
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hc.fderiv v
include hF in
private theorem stein_along_rotation (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (hG : G.PosSemidef) (θ : ℝ) (η : BondField ι)
    (j : Fin 3 × ι) : ∫ ζ, ζ j * fderiv ℝ F (rotatedPoint θ η ζ) (unitVariation j) ∂multivariateGaussian 0 G =
      Real.sin θ * ∫ ζ, fderiv ℝ (fderiv ℝ F) (rotatedPoint θ η ζ)
        (fieldOfCoordinatesCLM (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1))) (unitVariation j)
        ∂multivariateGaussian 0 G := by
  let E := ContinuousLinearMap.apply ℝ ℝ (unitVariation j)
  have hrot : Function.HasTemperateGrowth (rotatedPoint θ η) := (Function.HasTemperateGrowth.const (Real.cos θ • η)).add
      (Real.sin θ • fieldOfCoordinatesCLM : EuclideanSpace ℝ (Fin 3 × ι) →L[ℝ] BondField ι).hasTemperateGrowth
  have hg : Function.HasTemperateGrowth (fun ζ => fderiv ℝ F (rotatedPoint θ η ζ) (unitVariation j)) :=
    E.hasTemperateGrowth.comp ((temperate_fderiv hF).comp hrot)
  have hpt (ζ) : HasFDerivAt (rotatedPoint θ η) (Real.sin θ • fieldOfCoordinatesCLM) ζ := by
    exact (fieldOfCoordinatesCLM.hasFDerivAt.const_smul (Real.sin θ)).const_add _
  rw [stein_multivariateGaussian G hG _ hg j, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => fderiv_gradient_component F hF (hpt ζ) j _)
include hF in
private theorem byParts_along_rotation (hB : cutoffIntegrationByPartsStatement) (ρ : ℝ) (p : ℝ → ℝ)
    (Ψ : BondField ι → ℝ) (hρ : 0 < ρ) (hcut : IsCutoff ρ p) (hΨ : ContDiff ℝ 1 Ψ) (θ : ℝ)
    (ζ : EuclideanSpace ℝ (Fin 3 × ι)) (u : BondField ι) (j : Fin 3 × ι) :
    Real.cos θ * ∫ η, fderiv ℝ (fderiv ℝ F) (rotatedPoint θ η ζ) u (unitVariation j) ∂normalizedBallLaw (cutoffFactor ρ p) Ψ =
      ∫ η, fderiv ℝ F (rotatedPoint θ η ζ) (unitVariation j) * (fderiv ℝ Ψ η u + ∑ b, cutoffRadialDeriv p (η b) (u b))
        ∂normalizedBallLaw (cutoffFactor ρ p) Ψ := by
  obtain ⟨-, hmean, -⟩ := ConvexObservables.normalizedBallLaw_isProbability ι ρ p Ψ hρ hcut hΨ.continuous
  have hc : ContDiff ℝ 1 (fderiv ℝ F) := (temperate_fderiv hF).1.of_le (by simp)
  have hptc (η) : HasFDerivAt (fun η => rotatedPoint θ η ζ)
      (Real.cos θ • ContinuousLinearMap.id ℝ (BondField ι)) η := by
    exact ((hasFDerivAt_id η).const_smul (Real.cos θ)).add_const _
  have hg : ContDiff ℝ 1 (fun η => fderiv ℝ F (rotatedPoint θ η ζ) (unitVariation j)) := by
    have c1 : ContDiff ℝ 1 (fun η : BondField ι => rotatedPoint θ η ζ) := (contDiff_const_smul _).add contDiff_const
    exact (hc.comp c1).clm_apply contDiff_const
  have hfg (η) := fderiv_gradient_component F hF (hptc η) j u
  have hbp := hB ι ρ p Ψ (fun η => fderiv ℝ F (rotatedPoint θ η ζ) (unitVariation j)) u hρ hcut (hΨ) hg
  rw [hmean, hmean]; unfold ballExpectation
  rw [← mul_div_assoc]; congr 1
  rw [← hbp, ← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [hfg, ContinuousLinearMap.id_apply]; ring
section ProductMeasure
variable (μ : Measure (BondField ι)) [IsProbabilityMeasure μ] (R : ℝ) (hμ : ∀ᵐ η ∂μ, ‖η‖ ≤ R)
  (γ : Measure (EuclideanSpace ℝ (Fin 3 × ι))) [IsGaussian γ]
/-- A common bound for the whole circular path and its velocity. -/
private def envelope (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) := 1 + ‖z.1‖ + ‖fieldOfCoordinatesCLM z.2‖

private theorem envelope_bound (θ : ℝ) (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) :
    1 + ‖rotatedPoint θ z.1 z.2‖ ≤ envelope z := by
  rw [envelope, add_assoc]
  refine add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add ?_ ?_)) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)

include hμ in
private theorem integrable_envelope (k : ℕ) : Integrable (fun z => envelope z ^ k) (μ.prod γ) := by
  have h₁ : MemLp id k μ := MemLp.of_bound continuous_id.aestronglyMeasurable R hμ
  have h₂ := fieldOfCoordinatesCLM.comp_memLp' (IsGaussian.memLp_id γ k (by simp))
  have h : MemLp envelope k (μ.prod γ) := ((memLp_const (1 : ℝ)).add
    (h₁.comp_measurePreserving measurePreserving_fst).norm).add (h₂.comp_measurePreserving measurePreserving_snd).norm
  simpa only [Real.norm_eq_abs, envelope, abs_of_nonneg
    (add_nonneg (add_nonneg zero_le_one (norm_nonneg _)) (norm_nonneg _))] using h.integrable_norm_pow'

private def rotationDirection (θ : ℝ) (η : BondField ι) (ζ : EuclideanSpace ℝ (Fin 3 × ι)) : BondField ι :=
  (-Real.sin θ) • η + Real.cos θ • fieldOfCoordinatesCLM ζ
private theorem rotationDirection_eq_rotatedPoint (θ : ℝ) (η : BondField ι)
    (ζ : EuclideanSpace ℝ (Fin 3 × ι)) : rotationDirection θ η ζ = rotatedPoint (θ + Real.pi / 2) η ζ := by
  simp only [rotatedPoint, rotationDirection, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
private theorem continuous_rotatedPoint (θ : ℝ) :
    Continuous fun z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι) => rotatedPoint θ z.1 z.2 :=
  (continuous_fst.const_smul (Real.cos θ)).add ((fieldOfCoordinatesCLM.continuous.comp continuous_snd).const_smul (Real.sin θ))
include hμ in
private theorem memLp_two_rotated {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : BondField ι → E}
    (hg : Function.HasTemperateGrowth g) (θ : ℝ) : MemLp (fun z => g (rotatedPoint θ z.1 z.2)) 2 (μ.prod γ) := by
  obtain ⟨k,C,hC,hg'⟩ := hg.norm_iteratedFDeriv_le_uniform 0
  have hc := hg.1.continuous.comp (continuous_rotatedPoint θ)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine ((integrable_envelope μ R hμ γ (k * 2)).const_mul (C ^ 2)).mono'
    (hc.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_mul, ← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h := hg' 0 le_rfl (rotatedPoint θ z.1 z.2); rw [norm_iteratedFDeriv_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (envelope_bound θ z) k) hC)

include hF hμ in
private theorem hasDerivAt_integral_rotatedPoint (θ₀ : ℝ) :
    HasDerivAt (fun θ => ∫ z, F (rotatedPoint θ z.1 z.2) ∂(μ.prod γ))
      (∫ z, fderiv ℝ F (rotatedPoint θ₀ z.1 z.2) (rotationDirection θ₀ z.1 z.2) ∂(μ.prod γ)) θ₀ := by
  obtain ⟨k,C,hC,hg⟩ := (temperate_fderiv hF).norm_iteratedFDeriv_le_uniform 0
  have hFd := (contDiff_infty_iff_fderiv.mp hF.1).1
  have hc1 := (temperate_fderiv hF).1.continuous
  have hb (θ : ℝ) (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) :
      ‖fderiv ℝ F (rotatedPoint θ z.1 z.2) (rotationDirection θ z.1 z.2)‖ ≤ C * envelope z ^ (k+1) := by
    rw [pow_succ, ← mul_assoc, rotationDirection_eq_rotatedPoint]
    have h := hg 0 le_rfl (rotatedPoint θ z.1 z.2); rw [norm_iteratedFDeriv_zero] at h
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h.trans ?_) ?_ (norm_nonneg _) ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (envelope_bound θ z) k) hC
    · exact (le_add_of_nonneg_left zero_le_one).trans (envelope_bound _ _)
    · unfold envelope; positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun θ (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) => F (rotatedPoint θ z.1 z.2))
    (F' := fun θ (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) =>
      fderiv ℝ F (rotatedPoint θ z.1 z.2) (rotationDirection θ z.1 z.2))
    (bound := fun z => C * envelope z ^ (k+1))
    (s := Set.univ) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun θ => (hF.1.continuous.comp (continuous_rotatedPoint θ)).aestronglyMeasurable
  · exact (memLp_two_rotated μ R hμ γ hF θ₀).integrable (by norm_num)
  · simp only [rotationDirection_eq_rotatedPoint]
    exact ((hc1.comp (continuous_rotatedPoint θ₀)).clm_apply
      (continuous_rotatedPoint (θ₀ + Real.pi / 2))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z θ _ => hb θ z
  · exact (integrable_envelope μ R hμ γ (k + 1)).const_mul _
  · refine Filter.Eventually.of_forall fun z θ _ => ?_
    have h1 : HasDerivAt (fun θ => rotatedPoint θ z.1 z.2) (rotationDirection θ z.1 z.2) θ := by
      exact ((Real.hasDerivAt_cos θ).smul_const z.1).add ((Real.hasDerivAt_sin θ).smul_const (fieldOfCoordinatesCLM z.2))
    exact ((hFd _).hasFDerivAt.comp_hasDerivAt θ h1)
include hF hμ in
private theorem deriv_integral_rotatedPoint_eq (hB : cutoffIntegrationByPartsStatement)
    (ρ : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) (hρ : 0 < ρ) (hcut : IsCutoff ρ p) (hΨ : ContDiff ℝ 1 Ψ)
    (hμe : μ = normalizedBallLaw (cutoffFactor ρ p) Ψ)
    (G : Matrix (Fin 3 × ι) (Fin 3 × ι) ℝ) (hG : G.PosSemidef) (hγ : γ = multivariateGaussian 0 G) (θ : ℝ)
    (hd : ∀ j, MemLp (fun η => driftCoord G p Ψ η j) 2 μ) :
    ∫ z, fderiv ℝ F (rotatedPoint θ z.1 z.2) (rotationDirection θ z.1 z.2) ∂(μ.prod γ) =
      Real.sin θ * ∫ z, fderiv ℝ F (rotatedPoint θ z.1 z.2) (driftField G p Ψ z.1) ∂(μ.prod γ) := by
  subst hμe hγ; have grad := memLp_two_rotated _ R hμ (multivariateGaussian 0 G) (temperate_fderiv hF) θ
  have hess := memLp_two_rotated _ R hμ (multivariateGaussian 0 G) (temperate_fderiv (temperate_fderiv hF)) θ
  have hgL (j : Fin 3 × ι) := (ContinuousLinearMap.apply ℝ ℝ (unitVariation j)).comp_memLp' grad
  have I4 (j : Fin 3 × ι) : Integrable (fun z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι) =>
      fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * driftCoord G p Ψ z.1 j)
      ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) :=
    (hgL j).integrable_mul ((hd j).comp_measurePreserving measurePreserving_fst)
  have I2 (j : Fin 3 × ι) : Integrable (fun z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι) =>
      fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * z.1 j.2 j.1)
      ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) := by
    have hx : MemLp (fun η : BondField ι => η j.2 j.1) 2 (normalizedBallLaw (cutoffFactor ρ p) Ψ) := by
      have hc : Continuous fun η : BondField ι => η j.2 j.1 := by fun_prop
      refine MemLp.of_bound hc.aestronglyMeasurable R ?_
      exact hμ.mono fun η hη => (PiLp.norm_apply_le (η j.2) j.1).trans ((norm_le_pi_norm η j.2).trans hη)
    exact (hgL j).integrable_mul (hx.comp_measurePreserving measurePreserving_fst)
  have I1 (j : Fin 3 × ι) : Integrable (fun z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι) =>
      z.2 j * fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j))
      ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) := by
    have hz := IsGaussian.memLp_dual (multivariateGaussian 0 G) (EuclideanSpace.proj j) 2 (by simp)
    exact (hz.comp_measurePreserving measurePreserving_snd).integrable_mul (hgL j)
  set u : Fin 3 × ι → BondField ι := fun j =>
    fieldOfCoordinatesCLM (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) with hu
  have I3 (j : Fin 3 × ι) : Integrable (fun z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι) =>
      fderiv ℝ (fderiv ℝ F) (rotatedPoint θ z.1 z.2) (u j) (unitVariation j))
      ((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) := by
    have hj := (ContinuousLinearMap.apply ℝ (BondField ι →L[ℝ] ℝ) (u j)).comp_memLp' hess
    exact ((ContinuousLinearMap.apply ℝ ℝ (unitVariation j)).comp_memLp' hj).integrable (by norm_num)
  have hT (j : Fin 3 × ι) (η : BondField ι) :
      fderiv ℝ Ψ η (u j) + ∑ b, cutoffRadialDeriv p (η b) (u j b) = driftCoord G p Ψ η j + η j.2 j.1 := by
    rw [fderiv_add_cutoff_eq_sum_gradientCoord]
    have hco (i : Fin 3 × ι) : (u j) i.2 i.1 = G j i := by
      rw [← show G i j = G j i by simpa using (hG.isHermitian.apply i j).symm]
      simp only [hu, fieldOfCoordinatesCLM_apply, fieldOfCoordinates]
      show (Matrix.toEuclideanCLM (𝕜 := ℝ) G (EuclideanSpace.single j 1)) i = G i j
      rw [Matrix.ofLp_toEuclideanCLM]; simp
    simp only [driftCoord, hco]; ring
  have step1 (j : Fin 3 × ι) : ∫ z, z.2 j * fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j)
      ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) =
      Real.sin θ * ∫ z, fderiv ℝ (fderiv ℝ F) (rotatedPoint θ z.1 z.2) (u j) (unitVariation j)
        ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) := by
    rw [integral_prod _ (I1 j), integral_prod _ (I3 j), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => stein_along_rotation F hF G hG θ η j)
  have step2 : ∀ j : Fin 3 × ι, Real.cos θ * ∫ z, fderiv ℝ (fderiv ℝ F) (rotatedPoint θ z.1 z.2) (u j) (unitVariation j)
      ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) =
      (∫ z, fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * driftCoord G p Ψ z.1 j
        ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G))) +
        ∫ z, fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * z.1 j.2 j.1
          ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G)) := fun j => by
    erw [← integral_add (I4 j) (I2 j), integral_prod_symm _ (I3 j),
      integral_prod_symm _ ((I4 j).add (I2 j)), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simpa only [Pi.add_apply, hT, mul_add] using byParts_along_rotation F hF hB ρ p Ψ hρ hcut hΨ θ ζ (u j) j
  have hexp (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) :
      fderiv ℝ F (rotatedPoint θ z.1 z.2) (rotationDirection θ z.1 z.2) =
      ∑ j : Fin 3 × ι, ((-Real.sin θ) * (fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * z.1 j.2 j.1) +
        Real.cos θ * (z.2 j * fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j))) := by
    rw [clm_apply_eq_sum (fderiv ℝ F _) (rotationDirection θ z.1 z.2)]; refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : (rotationDirection θ z.1 z.2) j.2 j.1 = (-Real.sin θ) * z.1 j.2 j.1 + Real.cos θ * z.2 j := by
      simp [rotationDirection, fieldOfCoordinatesCLM_apply, fieldOfCoordinates]
    exact e1.symm ▸ (by ring)
  have drift (z : BondField ι × EuclideanSpace ℝ (Fin 3 × ι)) : fderiv ℝ F (rotatedPoint θ z.1 z.2)
    (driftField G p Ψ z.1) = ∑ j, fderiv ℝ F (rotatedPoint θ z.1 z.2) (unitVariation j) * driftCoord G p Ψ z.1 j := by
    rw [clm_apply_eq_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hexp, drift]; rw [integral_finsetSum _ (fun j _ => I4 j)]
  erw [integral_finsetSum _ (fun j _ => ((I2 j).const_mul (-Real.sin θ)).add ((I1 j).const_mul (Real.cos θ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [integral_add ((I2 j).const_mul _) ((I1 j).const_mul _), integral_const_mul, integral_const_mul, step1 j]
  linear_combination Real.sin θ * (step2 j)
end ProductMeasure
end BondFields
theorem gaussianComparison (hB : cutoffIntegrationByPartsStatement) : rotationComparisonStatement := by
  intro ι _ _ ρ p Ψ F G A hρ hcut hΨ hG hF hA hdrift hθ
  obtain ⟨hprob, -, -, hballs, -⟩ := ConvexObservables.normalizedBallLaw_isProbability ι ρ p Ψ hρ hcut hΨ.continuous
  haveI := hprob
  have hμR : ∀ᵐ η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ, ‖η‖ ≤ ρ :=
    hballs.mono fun η h => (pi_norm_le_iff_of_nonneg hρ.le).2 fun b => (h b).le
  have hD := hasDerivAt_integral_rotatedPoint F hF (normalizedBallLaw (cutoffFactor ρ p) Ψ) ρ hμR
    (multivariateGaussian 0 G)
  have hform := fun θ => deriv_integral_rotatedPoint_eq F hF (normalizedBallLaw (cutoffFactor ρ p) Ψ) ρ hμR
    (multivariateGaussian 0 G) hB ρ p Ψ hρ hcut hΨ rfl G hG rfl θ hdrift
  have hS : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 → |∫ z, fderiv ℝ F (rotatedPoint θ z.1 z.2) (driftField G p Ψ z.1)
        ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G))| ≤ A := fun θ h0 h1 => by
    rw [← ENNReal.ofReal_le_ofReal_iff hA, ← Real.enorm_eq_ofReal_abs]
    exact (enorm_integral_le_lintegral_enorm _).trans (hθ θ h0 h1)
  let mean := fun θ => ∫ z, F (rotatedPoint θ z.1 z.2)
    ∂((normalizedBallLaw (cutoffFactor ρ p) Ψ).prod (multivariateGaussian 0 G))
  have hbound : ‖mean (Real.pi / 2) - mean 0‖ ≤ A * (1 - Real.cos (Real.pi / 2)) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun θ => mean θ - mean 0) (a := 0) (b := Real.pi / 2)
      (B := fun θ => A * (1 - Real.cos θ)) (fun θ _ => ((hD θ).sub_const _).continuousAt.continuousWithinAt)
      (fun θ _ => ((hD θ).sub_const _).hasDerivWithinAt) (by simp)
      (fun θ => ((Real.hasDerivAt_cos θ).const_sub 1).const_mul A) (fun θ h => ?_) (Set.right_mem_Icc.2 (by positivity))
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos])
    rw [hform θ, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, neg_neg, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hS θ h.1 h.2.le) hs
  simp only [mean, rotatedPoint, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
    zero_smul, one_smul, zero_add, add_zero, fieldOfCoordinatesCLM_apply, sub_zero, mul_one] at hbound
  rw [integral_fun_fst (f := F), integral_fun_snd (f := fun ζ => F (fieldOfCoordinates ζ)),
    Real.norm_eq_abs, abs_sub_comm] at hbound
  simpa using hbound
end YangMills.Construction.MomentMethod
end
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw.CurvatureMoments
open TorusFields WeightedResponses
variable {n : ℕ}

theorem proj_measurable (e : Fin 3) (b : TorusBond n) : Measurable (fun X : ColourForm n => X e b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply e)
theorem curl_measurable (e : Fin 3) (p : TorusPlaquette n) : Measurable (fun X : ColourForm n => curl (X e) p) := by
  simp only [curl]
  exact (((proj_measurable e _).add (proj_measurable e _)).sub (proj_measurable e _)).sub (proj_measurable e _)
theorem curl_sq_le_curlNorm_sq {m : ℕ} [NeZero m] (X : ColourForm m) (e : Fin 3) (p : TorusPlaquette m) :
    curl (X e) p ^ 2 ≤ curlNorm X p ^ 2 := by
  rw [curlNorm_sq]
  exact Finset.single_le_sum (f := fun e => curl (X e) p ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)
theorem curlNorm_measurable (p : TorusPlaquette n) : Measurable (fun X : ColourForm n => curlNorm X p) := by
  simp only [curlNorm]; exact (Finset.measurable_sum _ fun e _ => (curl_measurable e p).pow_const 2).sqrt
theorem curlNorm_nonneg (X : ColourForm n) (p : TorusPlaquette n) : 0 ≤ curlNorm X p := Real.sqrt_nonneg _
noncomputable def curlVector (p : TorusPlaquette n) : ColourForm n →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun e => (curlAtLinear p).comp (LinearMap.proj e))
theorem curlVector_apply (p : TorusPlaquette n) (X : ColourForm n) (e : Fin 3) : curlVector p X e = curl (X e) p := rfl
theorem curlNorm_eq (X : ColourForm n) (p : TorusPlaquette n) : curlNorm X p = ‖curlVector p X‖ :=
  by
    rw [EuclideanSpace.norm_eq]; simp [curlNorm, curlVector_apply]
theorem curlNorm_const_mul (c : ℝ) (X : ColourForm n) (p : TorusPlaquette n) :
    curlNorm (fun e b => c * X e b) p = |c| * curlNorm X p := by
  change curlNorm (c • X) p = _; simp only [curlNorm_eq, map_smul, norm_smul, Real.norm_eq_abs]
theorem curlNorm_sub_le (X Y : ColourForm n) (p : TorusPlaquette n) :
    curlNorm (fun e b => X e b - Y e b) p ≤ curlNorm X p + curlNorm Y p := by
  change curlNorm (X - Y) p ≤ _; simp only [curlNorm_eq, map_sub]; exact norm_sub_le _ _

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
theorem curlVector_measurable (p : TorusPlaquette n) : Measurable (curlVector p) :=
  (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun e => curl_measurable e p)

theorem eLpNorm_curlNorm {μ : Measure Ω} {q : ENNReal} {X : Ω → ColourForm n} (hX : Measurable X)
    (p : TorusPlaquette n) : eLpNorm (fun w => curlNorm (X w) p) q μ = eLpNorm (fun w => curlVector p (X w)) q μ := by
  simp only [curlNorm_eq]; exact eLpNorm_norm _ ((curlVector_measurable p).comp hX).aestronglyMeasurable

theorem curl_weight_le (μ : Measure Ω) (ω : TorusPlaquette n → ℝ) (q : ENNReal)
    (X : Ω → ColourForm n) (p : OrientedPlaquette n) :
    ENNReal.ofReal (ω p.1) * eLpNorm (fun w => curlNorm (X w) p.1) q μ ≤ weightedCurvatureNorm μ ω q X :=
  le_iSup (fun p : OrientedPlaquette n => ENNReal.ofReal (ω p.1) * eLpNorm (fun w => curlNorm (X w) p.1) q μ) p

theorem curvNorm_add_le (μ : Measure Ω) (ω : TorusPlaquette n → ℝ) {q : ENNReal} (hq : 1 ≤ q)
    {X Y : Ω → ColourForm n} (hX : Measurable X) (hY : Measurable Y) : weightedCurvatureNorm μ ω q
    (fun w e b => X w e b + Y w e b) ≤ weightedCurvatureNorm μ ω q X + weightedCurvatureNorm μ ω q Y := by
  refine iSup_le fun p => ?_
  have ht := add_le_add (curl_weight_le μ ω q X p) (curl_weight_le μ ω q Y p); rw [← mul_add] at ht
  refine (mul_le_mul' le_rfl ?_).trans ht; change eLpNorm (fun w => curlNorm ((X + Y) w) p.1) q μ ≤ _
  rw [eLpNorm_curlNorm (hX.add hY), eLpNorm_curlNorm hX, eLpNorm_curlNorm hY]; simp only [Pi.add_apply, map_add]
  exact eLpNorm_add_le (f := fun w => curlVector p.1 (X w)) (g := fun w => curlVector p.1 (Y w)) hq
theorem curvNorm_const_mul_le (μ : Measure Ω) (ω : TorusPlaquette n → ℝ) (q : ENNReal) (c : ℝ) (X : Ω → ColourForm n) :
    weightedCurvatureNorm μ ω q (fun w e b => c * X w e b) ≤ ENNReal.ofReal |c| * weightedCurvatureNorm μ ω q X := by
  refine iSup_le fun p => ?_
  have e : (fun w => curlNorm (fun e b => c * X w e b) p.1) = |c| • fun w => curlNorm (X w) p.1 :=
    funext fun w => curlNorm_const_mul c (X w) p.1
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_abs, mul_left_comm]
  exact mul_le_mul_right (curl_weight_le μ ω q X p) _
theorem curvNorm_exponent_mono (μ : Measure Ω) [IsProbabilityMeasure μ] (ω : TorusPlaquette n → ℝ)
    {q q' : ENNReal} (h : q ≤ q') (X : Ω → ColourForm n) : weightedCurvatureNorm μ ω q X ≤
    weightedCurvatureNorm μ ω q' X := iSup_mono fun _ => mul_le_mul' le_rfl (eLpNorm_le_eLpNorm_of_exponent_le h)
theorem curvNorm_weight_mono (μ : Measure Ω) {ω ω' : TorusPlaquette n → ℝ} (h : ∀ p, ω p ≤ ω' p)
    (q : ENNReal) (X : Ω → ColourForm n) : weightedCurvatureNorm μ ω q X ≤ weightedCurvatureNorm μ ω' q X :=
  iSup_mono fun p => mul_le_mul' (ENNReal.ofReal_le_ofReal (h p.1)) le_rfl
theorem curvNorm_comp (μ : Measure Ω) (μ' : Measure Ω') {f : Ω' → Ω} (hf : MeasurePreserving f μ' μ)
    (ω : TorusPlaquette n → ℝ) (q : ENNReal) {X : Ω → ColourForm n} (hX : Measurable X) :
    weightedCurvatureNorm μ' ω q (fun w => X (f w)) = weightedCurvatureNorm μ ω q X := by
  exact iSup_congr fun p : OrientedPlaquette n => congrArg (ENNReal.ofReal (ω p.1) * ·)
    (eLpNorm_comp_measurePreserving ((curlNorm_measurable p.1).comp hX).aestronglyMeasurable hf)

theorem prod_add_smul_le {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (μ : Measure Ω) (ν : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ω : TorusPlaquette n → ℝ) {q : ENNReal} (hq : 1 ≤ q)
    {X : Ω → ColourForm n} {Y : D → ColourForm n} (hX : Measurable X) (hY : Measurable Y) (c : ℝ) :
    weightedCurvatureNorm (μ.prod ν) ω q (fun z => X z.1 + c • Y z.2) ≤
      weightedCurvatureNorm μ ω q X + ENNReal.ofReal |c| * weightedCurvatureNorm ν ω q Y := by
  refine (curvNorm_add_le (μ.prod ν) ω hq (hX.comp measurable_fst) ((hY.const_smul c).comp measurable_snd)).trans ?_
  simp only [Function.comp_def]
  rw [curvNorm_comp μ _ measurePreserving_fst ω q hX, curvNorm_comp ν _ measurePreserving_snd ω q (hY.const_smul c)]
  exact add_le_add (le_refl _) (curvNorm_const_mul_le ν ω q c Y)


/-- Iterate one curvature estimate for a family of level-dependent weights. -/
theorem curvNorm_descend_le {a ρA θ : ℝ} {L : ℕ} [NeZero L]
    (ω : (u n : ℕ) → [NeZero n] → TorusPlaquette n → ℝ) (t : ℕ) {q : ENNReal} (μ : Measure Ω)
    (step : ∀ (u n : ℕ) [NeZero n], 64 ≤ n → ∀ X : Ω → ColourForm n, Measurable X →
      weightedCurvatureNorm μ (ω u (n * L)) q (fun b => pushColours a ρA L u (X b)) ≤
        ENNReal.ofReal θ * weightedCurvatureNorm μ (ω (u + 1) n) q X) :
    ∀ (d n : ℕ) [NeZero n], 64 ≤ n → ∀ X : Ω → ColourForm n, Measurable X →
      weightedCurvatureNorm μ (ω t (fineSide L d n)) q (fun b => descend a ρA t d n (X b)) ≤
        ENNReal.ofReal θ ^ d * weightedCurvatureNorm μ (ω (t + d) n) q X
  | 0, n, _, _, X, _ => by rw [pow_zero, one_mul]; exact le_rfl
  | d + 1, n, _, hn, X, hX => by
    have hp := (pushColoursLinear (n := n) a ρA L (t + d)).continuous_of_finiteDimensional.measurable.comp hX
    refine (curvNorm_descend_le ω t μ step d (n * L)
      (hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos L))) _ hp).trans ?_
    rw [pow_succ, mul_assoc]; exact mul_le_mul_right (step (t + d) n hn X hX) _

-- Bond Bounds
variable [NeZero n]
theorem curlNorm_le_sum_abs (X : ColourForm n) (p : TorusPlaquette n) : curlNorm X p ≤ ∑ e, |curl (X e) p| := by
  apply Real.sqrt_le_iff.mpr; refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun e => |curl (X e) p|) (fun _ _ => abs_nonneg _)
theorem weightedCurvatureNorm_le_of_curl {μ : Measure Ω} {q : ENNReal} {ω : TorusPlaquette n → ℝ}
    (hq : 1 ≤ q) {X : Ω → ColourForm n} {V : ENNReal}
    (hm : ∀ (e : Fin 3) (p : OrientedPlaquette n), AEStronglyMeasurable (fun w => curl (X w e) p.1) μ)
    (hb : ∀ (e : Fin 3) (p : OrientedPlaquette n),
      ENNReal.ofReal (ω p.1) * eLpNorm (fun w => curl (X w e) p.1) q μ ≤ V) :
    weightedCurvatureNorm μ ω q X ≤ 3 * V := iSup_le fun p => by
  have hs := eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun e : Fin 3 => fun w => |curl (X w e) p.1|) hq
  have hmeas : AEStronglyMeasurable (fun w => curlNorm (X w) p.1) μ := Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun e _ => (hm e p).pow 2)
  refine (mul_le_mul_right ((eLpNorm_mono_real hmeas fun w => ?_).trans hs) (ENNReal.ofReal (ω p.1))).trans ?_
  · rw [Real.norm_of_nonneg (curlNorm_nonneg _ _), Finset.sum_apply]; exact curlNorm_le_sum_abs (X w) p.1
  rw [Finset.mul_sum]; refine le_trans ?_ (show (∑ _e : Fin 3, V) ≤ 3 * V by simp [nsmul_eq_mul])
  exact Finset.sum_le_sum fun e _ => (mul_le_mul' le_rfl (eLpNorm_norm (p := q) _ (hm e p)).le).trans (hb e p)
theorem weightedCurvatureNorm_le_of_bonds {μ : Measure Ω} {q : ENNReal} (hq : 1 ≤ q) {X : Ω → ColourForm n}
    (ω : TorusPlaquette n → ℝ) {V : ℝ} (hm : ∀ e c, AEStronglyMeasurable (fun w => X w e c) μ)
    (hb : ∀ e (c : TorusBond n) (p : TorusPlaquette n), TorusFields.supDist c.1 p.1 ≤ 1 → ENNReal.ofReal (ω p) *
    eLpNorm (fun w => X w e c) q μ ≤ ENNReal.ofReal V) : weightedCurvatureNorm μ ω q X ≤ ENNReal.ofReal (12 * V) := by
  refine (weightedCurvatureNorm_le_of_curl (ω := ω) (μ := μ) (X := X) (V := 4 * ENNReal.ofReal V) hq ?_ ?_).trans_eq ?_
  · intro e p; simp only [curl]; exact (((hm e _).add (hm e _)).sub (hm e _)).sub (hm e _)
  · intro e p
    have hs (i) : TorusFields.supDist (p.1.1 + TorusFields.unitStep n i) p.1.1 ≤ 1 := by
      simpa using TorusContours.supDist_sub_unitStep_le (p.1.1 + TorusFields.unitStep n i) i
    let f (b : TorusBond n) := fun w => X w e b
    have h₁ := eLpNorm_add_le (μ := μ) (f := f (p.1.1, p.1.2.1))
      (g := f (p.1.1 + TorusFields.unitStep n p.1.2.1, p.1.2.2)) hq
    have h₂ := (eLpNorm_sub_le (g := f (p.1.1 + TorusFields.unitStep n p.1.2.2, p.1.2.1)) hq).trans (add_le_add h₁ le_rfl)
    have h₃ := (eLpNorm_sub_le (g := f (p.1.1, p.1.2.2)) hq).trans (add_le_add h₂ le_rfl)
    refine (mul_le_mul_right h₃ (ENNReal.ofReal (ω p.1))).trans ?_; rw [mul_add, mul_add, mul_add]
    have h0 : TorusFields.supDist p.1.1 p.1.1 ≤ 1 := by simp [TorusFields.supDist_self]
    have hb' (i j) := hb e (p.1.1 + TorusFields.unitStep n i, j) p.1 (hs i)
    exact (add_le_add (add_le_add (add_le_add (hb e (p.1.1, p.1.2.1) p.1 h0) (hb' p.1.2.1 p.1.2.2))
      (hb' p.1.2.2 p.1.2.1)) (hb e (p.1.1, p.1.2.2) p.1 h0)).trans_eq (by ring)
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
end YangMills.Construction.MomentLaw.CurvatureMoments

namespace YangMills.Construction.MomentLaw
open TorusFields WeightedResponses
namespace StepGradients
noncomputable def stdGaussianNorm (k : ℕ) : ℝ := (eLpNorm id k (gaussianReal 0 1)).toReal
theorem stdGaussianNorm_nonneg (k : ℕ) : 0 ≤ stdGaussianNorm k := ENNReal.toReal_nonneg
open FiniteProductMoments
theorem gaussianLp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → ℝ} {v : NNReal}
    (k : ℕ) (hlaw : HasLaw G (gaussianReal 0 v) μ) : HasLpBound μ k G (Real.sqrt v * stdGaussianNorm k) := by
  have hs : MemLp id (k : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal k
  refine (HasLpBound.map_iff (g := id) measurable_id.aestronglyMeasurable hlaw.aemeasurable).mp ?_
  rw [hlaw.map_eq]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (stdGaussianNorm_nonneg _), memLp_id_gaussianReal k, ?_⟩
  rw [eLpNorm_id_gaussianReal_zero_scale, ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    stdGaussianNorm, ENNReal.ofReal_toReal hs.eLpNorm_ne_top]
variable {V : Type} [AddCommGroup V] [Module ℝ V] [MeasurableSpace V]
theorem moment_le_of_energy_bound {E : V → ℝ} {μ : Measure V} (hμ : IsCanonicalGaussian E μ) (f : V →ₗ[ℝ] ℝ)
    (hf : AEMeasurable f μ) {A : ℝ} (hA : 0 ≤ A) (h : ∀ x, 0 ≤ E x → |f x| ≤ A * Real.sqrt (E x)) (k : ℕ) :
    HasLpBound μ k f (A * stdGaussianNorm k) := by
  have h₀ (x) (he : E x = 0) : f x = 0 := by apply abs_nonpos_iff.mp; simpa [he] using h x he.ge
  have h₁ (x) (he : 0 < E x) : f x ^ 2 ≤ A ^ 2 * E x := by
    simpa only [sq_abs, mul_pow, Real.sq_sqrt he.le] using pow_le_pow_left₀ (abs_nonneg _) (h x he.le) 2
  obtain ⟨v, hτ, hlaw⟩ := hμ.exists_scalar_marginal_of_sq_le f (sq_nonneg A) h₀ h₁
  exact (gaussianLp k ⟨hf, hlaw⟩).congr_le (fun _ => rfl)
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨hA, hτ⟩) (stdGaussianNorm_nonneg k))
end StepGradients
open CurvatureMoments
theorem curvNorm_of_field {m : ℕ} [NeZero m] {Ω : Type} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) (Xu : Ω →ₗ[ℝ] ColourForm m) (hXu : Measurable Xu) (ω : TorusPlaquette m → ℝ)
    (hω : ∀ p, ω p ≤ 1) {E : Ω → ℝ} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂) (hC₁ : C₁ ≤ C₂) (hK : ∀ X (p : OrientedPlaquette m),
    curlNorm (Xu X) p.1 ^ 2 ≤ C₁ * E X) (hν : IsCanonicalGaussian E μ) {k : ℕ} (hk : 1 ≤ k) :
    weightedCurvatureNorm μ ω k Xu ≤ ENNReal.ofReal (3 * (Real.sqrt C₂ * StepGradients.stdGaussianNorm k)) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  refine weightedCurvatureNorm_le_of_curl (by exact_mod_cast hk)
    (fun e p => ((curl_measurable e p.1).comp hXu).aestronglyMeasurable) (fun e p => ?_)
  refine le_trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (hω p.1))) ?_
  let f := (curlAtLinear p.1).comp ((LinearMap.proj e).comp Xu)
  refine (StepGradients.moment_le_of_energy_bound hν f
    ((curl_measurable e p.1).comp hXu).aemeasurable (Real.sqrt_nonneg C₂) ?_ k).2.2
  refine @fun X hX => abs_le_of_sq_le_sq ?_ (by positivity); rw [mul_pow, Real.sq_sqrt hC₂, Real.sq_sqrt hX]
  exact (curl_sq_le_curlNorm_sq (Xu X) e p.1).trans ((hK X p).trans (mul_le_mul_of_nonneg_right hC₁ hX))
variable {n : ℕ} [NeZero n]
omit [NeZero n] in
private theorem eLpNorm_kernel_term_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X X' : Ω → ColourForm n) (hX : Measurable X) (hX' : Measurable X') (q : ENNReal)
    (p p' : TorusPlaquette n) (c : ℝ) : eLpNorm (fun w => c * ∑ e : Fin 3, curl (X w e) p * curl (X' w e) p') q μ ≤
      ENNReal.ofReal |c| * (eLpNorm (fun w => curlNorm (X w) p) (2 * q) μ *
        eLpNorm (fun w => curlNorm (X' w) p') (2 * q) μ) := by
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := by
    refine ⟨?_⟩
    rw [ENNReal.mul_inv (a := 2) (Or.inl (by norm_num)) (Or.inl (by simp)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  -- Use Hölder for the inner product of the two three-component curls.
  let U w := curlVector p (X w); let V w := curlVector p' (X' w)
  have hu : Measurable U := (curlVector_measurable p).comp hX
  have hv : Measurable V := (curlVector_measurable p').comp hX'
  have pair (w) : ∑ e : Fin 3, curl (X w e) p * curl (X' w e) p' = inner ℝ (U w) (V w) := by
    simp [PiLp.inner_apply, U, V, curlVector_apply, mul_comm]
  simp only [pair, eLpNorm_curlNorm hX, eLpNorm_curlNorm hX']
  change eLpNorm (c • fun w => inner ℝ (U w) (V w)) q μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]; refine mul_le_mul_right ?_ _
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm (μ := μ) (f := U) (g := V) (p := 2 * q) (q := 2 * q) (r := q)
      (inner ℝ) 1 (continuous_inner (𝕜 := ℝ)) hu.aestronglyMeasurable hv.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [one_mul]; exact nnNorm_inner_le_nnNorm (𝕜 := ℝ) (U w) (V w))
theorem eLpNorm_colourEval_le_of_kernel (Qf : BondBilinear n)
    (κ : TorusPlaquette n → TorusPlaquette n → ℝ) (ω : TorusPlaquette n → ℝ) (hω : ∀ p, 0 < ω p) (B : ℝ)
    (hkid : ∀ X X' : TorusBond n → ℝ, bilinearEval Qf X X' = ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)),
        ∑ p' ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), κ p p' * curl X p * curl X' p')
    (hB : ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)),
      ∑ p' ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)),
        |κ p p'| * (ω p)⁻¹ * (ω p')⁻¹ ≤ B)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X X' : Ω → ColourForm n) {q : ENNReal} (hq : 1 ≤ q)
    (hX : Measurable X) (hX' : Measurable X') :
    eLpNorm (fun w => colourEval Qf (X w) (X' w)) q μ ≤ ENNReal.ofReal B * weightedCurvatureNorm μ ω (2 * q) X *
        weightedCurvatureNorm μ ω (2 * q) X' := by
  have hpt (Y : Ω → ColourForm n) (p : TorusPlaquette n) (hp : p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n))) :
      eLpNorm (fun w => curlNorm (Y w) p) (2 * q) μ ≤ ENNReal.ofReal (ω p)⁻¹ * weightedCurvatureNorm μ ω (2 * q) Y := by
    rw [ENNReal.ofReal_inv_of_pos (hω p), ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hω p)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact curl_weight_le μ ω (2 * q) Y ⟨p, (Finset.mem_filter.1 hp).2.1⟩
  have hsum : (fun w => colourEval Qf (X w) (X' w)) = ∑ pp ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)) ×ˢ
          plaquettesIn (Finset.univ : Finset (TorusSite n)),
        fun w => κ pp.1 pp.2 * ∑ e : Fin 3, curl (X w e) pp.1 * curl (X' w e) pp.2 := funext fun w => by
    rw [colourEval, Finset.sum_apply, Finset.sum_product]
    simp_rw [hkid]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]; simp only [Finset.mul_sum, mul_assoc]
  refine hsum.symm ▸ (eLpNorm_sum_le hq).trans ?_
  · have hnn (pp : TorusPlaquette n × TorusPlaquette n) : 0 ≤ |κ pp.1 pp.2| * (ω pp.1)⁻¹ * (ω pp.2)⁻¹ :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.2 (hω _).le)) (inv_nonneg.2 (hω _).le)
    refine le_trans ?_ (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl) le_rfl)
    rw [← Finset.sum_product', ENNReal.ofReal_sum_of_nonneg fun pp _ => hnn pp, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun pp hpp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hpp
    refine (eLpNorm_kernel_term_le μ X X' hX hX' q pp.1 pp.2 _).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' (hpt X pp.1 h1) (hpt X' pp.2 h2))).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (inv_nonneg.2 (hω _).le)), ENNReal.ofReal_mul (abs_nonneg _)]
    ring
end YangMills.Construction.MomentLaw
end
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Kronecker
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw.GoodStateColdLaw
open TorusFields TorusLumps StepCosts TopLevelSites BlockAverages ColdStepAtMirrorFrames
  WeightedResponses MomentMethod CurvatureMoments
open scoped Classical
-- Gauss
private theorem eLpNorm_coord_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι] {Sg : Matrix ι ι ℝ}
    (hp : Sg.PosSemidef) (i : ι) (q : ENNReal) : eLpNorm (fun η : EuclideanSpace ℝ ι => η i) q
    (multivariateGaussian 0 Sg) = ENNReal.ofReal (Real.sqrt (Sg i i)) * eLpNorm id q (gaussianReal 0 1) := by
  have scale := eLpNorm_id_gaussianReal_zero_scale (Sg i i).toNNReal q
  rw [Real.coe_toNNReal _ hp.diag_nonneg] at scale
  exact (eLpNorm_comp_measurePreserving (p := q) (g := (id : ℝ → ℝ)) measurable_id.aestronglyMeasurable
    (measurePreserving_eval_multivariateGaussian (μ := 0) hp (i := i))).trans scale
variable {a : ℝ} {L : ℕ} [NeZero L]
theorem fluctuationCov_posSemidef {u n : ℕ} (hH : (trivialHessian a L u n).PosDef) :
    (fluctuationCov a L 1 u n).PosSemidef := by
  have he : fluctuationCov a L 1 u n = (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (trivialHessian a L u n)⁻¹ := by
    ext ⟨e, b⟩ ⟨e', b'⟩
    by_cases h : e = e' <;> simp [fluctuationCov, Matrix.kronecker_apply, Matrix.one_apply, h]
  rw [he]; exact Matrix.PosSemidef.one.kronecker hH.posSemidef.inv
variable {u m : ℕ} [NeZero m]
private theorem eLpNorm_fluctuation_coord_le {lam : ℝ} {q : ENNReal} (hq : q ≠ ⊤) (hH : (trivialHessian a L u m).PosDef)
    (hb : ∀ b, (trivialHessian a L u m)⁻¹ b b ≤ 2 / lam) (i : Fin 3 × ChartBondIndex L u m) :
    eLpNorm (fun η : StepFluctuation L u m => η i) q (fluctuationGaussian a L 1 u m) ≤
      ENNReal.ofReal (Real.sqrt (2 / lam) * (eLpNorm id q (gaussianReal 0 1)).toReal) := by
  have hp := fluctuationCov_posSemidef (a := a) (L := L) (u := u) (n := m) hH
  have hfin : eLpNorm id q (gaussianReal 0 1) ≠ ⊤ := (memLp_id_gaussianReal' q hq).eLpNorm_ne_top
  unfold fluctuationGaussian
  rw [eLpNorm_coord_multivariateGaussian hp, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_toReal hfin]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)) _
  obtain ⟨e, b⟩ := i; simpa [fluctuationCov] using hb b
theorem weightedCurvatureNorm_extendChart_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {q : ENNReal}
    (hq : 1 ≤ q) {V : ℝ} {ω : TorusPlaquette (m * L) → ℝ} (Z : Ω → Fin 3 → ChartBondIndex L u m → ℝ) (hm : ∀ e b,
    AEStronglyMeasurable (fun x => Z x e b) μ) (h : ∀ e (b : ChartBondIndex L u m) (p : TorusPlaquette (m * L)),
    TorusFields.supDist (toTorusSite (m * L) b.1.1) p.1 ≤ 1 → ENNReal.ofReal (ω p) * eLpNorm (fun x => Z x e b) q μ ≤
    ENNReal.ofReal V) : weightedCurvatureNorm μ ω q (fun x e => extendChart (Z x e)) ≤ ENNReal.ofReal (12 * V) := by
  have hcoord (e : Fin 3) (c : TorusBond (m * L)) : AEStronglyMeasurable (fun x => extendChart (Z x e) c) μ ∧
      ∀ p : TorusPlaquette (m * L), TorusFields.supDist c.1 p.1 ≤ 1 →
        ENNReal.ofReal (ω p) * eLpNorm (fun x => extendChart (Z x e) c) q μ ≤ ENNReal.ofReal V := by
    rcases extendChart_read_cases (L := L) (u := u) c with h0 | ⟨b, he, hb⟩
    · simp only [h0]; exact ⟨aestronglyMeasurable_const, by simp⟩
    have he' : toTorusSite (m * L) b.1.1 = c.1 := by
      simpa only [he] using congrArg Prod.fst (ResponseInTheExpansion.MaxwellStepProof.toTorus_frameBond L u m c)
    simp only [hb]; exact ⟨hm e b, fun p hc => h e b p (he'.symm ▸ hc)⟩
  exact weightedCurvatureNorm_le_of_bonds hq ω (fun e c => (hcoord e c).1) (fun e c => (hcoord e c).2)
theorem weightedCurvatureNorm_fluctuation_le {lam : ℝ} {q : ENNReal} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤)
    (hH : (trivialHessian a L u m).PosDef) (hb : ∀ b, (trivialHessian a L u m)⁻¹ b b ≤ 2 / lam) :
    weightedCurvatureNorm (fluctuationGaussian a L 1 u m) (fun _ => 1) q extendFluctuation ≤
      ENNReal.ofReal (12 * (Real.sqrt (2 / lam) * (eLpNorm id q (gaussianReal 0 1)).toReal)) := by
  exact weightedCurvatureNorm_extendChart_le (u := u) (L := L) (m := m) (ω := fun _ => 1) (fluctuationGaussian a L 1 u m)
    hq1 (fun η e b => η (e, b))
    (fun e b => (EuclideanSpace.proj (𝕜 := ℝ) (e, b)).continuous.aestronglyMeasurable)
    (fun e b _ _ => by simpa only [ENNReal.ofReal_one, one_mul] using eLpNorm_fluctuation_coord_le hqt hH hb (e, b))
end YangMills.Construction.MomentLaw.GoodStateColdLaw
