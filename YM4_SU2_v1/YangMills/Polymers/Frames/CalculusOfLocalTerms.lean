import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Polymers.Frames.SitesOfABlock
namespace YangMills.Construction.ColdStepAtMirrorFrames
def AdmissiblePotentialStability : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m r μ : ℝ) (d : ι → ι → ℝ), 0 < ρ → 0 < m → 0 ≤ r →
    IsPseudoMetricOnBonds d → 2 * m ≤ μ →
    (∀ (U W : BondField ι → ℝ) (t : ℝ), IsAdmissiblePotential ρ m r d U → IsAdmissiblePotential ρ m r d W →
      0 ≤ t → t ≤ 1 → IsAdmissiblePotential ρ m r d (segmentInterpolant U W t)) ∧
    (IsAdmissiblePotential ρ m r d (halfSqNormOn μ Finset.univ)) ∧
    (∀ (Φ : BondField ι → ℝ) (S : Finset ι), IsAdmissiblePotential ρ m r d Φ →
      IsAdmissiblePotential ρ m r d (frozenPotential S μ Φ)) ∧
    (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (i : κ → ι) (Φ : BondField ι → ℝ),
      Function.Injective i → IsAdmissiblePotential ρ m r d Φ →
      IsAdmissiblePotential ρ m r (fun k k' => d (i k) (i k')) (fun ξ => Φ (pushforwardField i ξ)))
theorem AdmissiblePotentialStability.restrict_segment {ι ι' κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
    (h : AdmissiblePotentialStability) {ρ m r μ : ℝ} (hρ : 0 < ρ) (hm : 0 < m)
    (hr : 0 ≤ r) (hμ : 2 * m ≤ μ) {d : ι → ι → ℝ} {d' : ι' → ι' → ℝ}
    (hd : IsPseudoMetricOnBonds d) (hd' : IsPseudoMetricOnBonds d')
    {j : κ → ι} {j' : κ → ι'} (hj : Function.Injective j) (hj' : Function.Injective j')
    (hdist : ∀ k k', d (j k) (j k') = d' (j' k) (j' k')) {Ψ : BondField ι → ℝ} {Ψ' : BondField ι' → ℝ}
    (hΨ : IsAdmissiblePotential ρ m r d Ψ) (hΨ' : IsAdmissiblePotential ρ m r d' Ψ') :
    let A := fun ξ => Ψ (pushforwardField j ξ)
    let B := fun ξ => Ψ' (pushforwardField j' ξ)
    Continuous A ∧ Continuous B ∧ ∀ v, 0 ≤ v → v ≤ 1 →
      let T := segmentInterpolant A B v
      IsAdmissiblePotential ρ m r (fun k k' => d (j k) (j k')) T ∧
      IsAdmissiblePotential ρ m r (fun k k' => d' (j' k) (j' k')) T := by
  have he : (fun k k' => d (j k) (j k')) = fun k k' => d' (j' k) (j' k') := funext fun k => funext (hdist k)
  have hA := (h ι ρ m r μ d hρ hm hr hd hμ).2.2.2 κ j Ψ hj hΨ
  have hB := (h ι' ρ m r μ d' hρ hm hr hd' hμ).2.2.2 κ j' Ψ' hj' hΨ'; rw [← he] at hB
  refine ⟨hA.continuous, hB.continuous, fun v hv0 hv1 => ?_⟩
  have gT := (h κ ρ m r μ _ hρ hm hr (hd.comp j) hμ).1 _ _ v hA hB hv0 hv1; exact ⟨gT, he ▸ gT⟩
end YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ColdStepAtMirrorFrames.LocalCalculus
variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P] {ρ : ℝ}
theorem openPolyball_eq_ball (hρ : 0 < ρ) : openPolyball ι ρ = Metric.ball (0 : BondField ι) ρ := by
  ext η
  simp only [openPolyball, Set.mem_ofPred_eq, mem_ball_zero_iff]; exact (pi_norm_lt_iff hρ).symm
theorem isOpen_openPolyball (hρ : 0 < ρ) : IsOpen (openPolyball ι ρ) := by
  rw [openPolyball_eq_ball hρ]; exact Metric.isOpen_ball
theorem convex_openPolyball (hρ : 0 < ρ) : Convex ℝ (openPolyball ι ρ) := by
  rw [openPolyball_eq_ball hρ]; exact convex_ball _ _
theorem zero_mem_openPolyball (hρ : 0 < ρ) : (0 : BondField ι) ∈ openPolyball ι ρ := fun b => by simpa using hρ
theorem abs_fderiv_bondVariation_le (f : BondField ι → ℝ) (b : ι) (η : BondField ι) (v : BondVector) :
    |fderiv ℝ f η (bondVariation b v)| ≤ bondGradNorm f b η * ‖v‖ := by
  exact ((fderiv ℝ f η).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b)).le_opNorm v
theorem bondGradNorm_le_of_forall {f : BondField ι → ℝ} {b : ι} {η : BondField ι} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, |fderiv ℝ f η (bondVariation b v)| ≤ C * ‖v‖) : bondGradNorm f b η ≤ C := by
  exact ContinuousLinearMap.opNorm_le_bound _ hC h
theorem bondGradNorm_nonneg (f : BondField ι → ℝ) (b : ι) (η : BondField ι) : 0 ≤ bondGradNorm f b η := norm_nonneg _
theorem abs_sub_le_sum_bondGradNorm (hρ : 0 < ρ) {G : BondField ι → ℝ} (hG : ContDiffOn ℝ 1 G (openPolyball ι ρ))
    {η ζ : BondField ι} (hη : η ∈ openPolyball ι ρ) (hζ : ζ ∈ openPolyball ι ρ) (C : ι → ℝ)
    (hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b, bondGradNorm G b (ζ + s • (η - ζ)) ≤ C b) :
    |G η - G ζ| ≤ ∑ b, C b * ‖η b - ζ b‖ := by
  have hseg {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) := (convex_openPolyball (ι := ι) hρ).add_smul_sub_mem hζ hη hs
  have hb (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : ι) (e : BondVector) :
      ‖fderiv ℝ G (ζ + s • (η - ζ)) (Pi.single b e)‖ ≤ C b * ‖e‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_fderiv_bondVariation_le G b _ e).trans (mul_le_mul_of_nonneg_right (hC s hs b) (norm_nonneg _))
  simpa only [Real.norm_eq_abs] using IteratedDerivative.norm_sub_le_sum_of_single_fderiv G ζ η C
    (fun s hs => ((hG.contDiffAt ((isOpen_openPolyball hρ).mem_nhds (hseg hs))).differentiableAt (by norm_num))) hb
theorem abs_bondPartialDeriv_sub_le_hessian_sum {A : BondField ι → ℝ}
    (ζ η : BondField ι) (b : ι) (e : BondVector) (K : ι → ℝ)
    (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 A (ζ + t • (η - ζ))) (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b' e',
      |secondDerivAlong A (ζ + t • (η - ζ)) (bondVariation b e) (bondVariation b' e')| ≤ K b' * ‖e‖ * ‖e'‖) :
    |bondPartialDeriv A b η e - bondPartialDeriv A b ζ e| ≤ ∑ b', K b' * ‖e‖ * ‖η b' - ζ b'‖ := by
  simpa only [Real.norm_eq_abs] using IteratedDerivative.norm_sub_le_sum_of_single_fderiv
      (fun k => bondPartialDeriv A b k e) ζ η (fun b' => K b' * ‖e‖)
      (fun t ht => by
        have hD : ContDiffAt ℝ 1 (fderiv ℝ A) (ζ + t • (η - ζ)) := (hA t ht).fderiv_right (by norm_num)
        exact (hD.differentiableAt (by norm_num)).clm_apply (differentiableAt_const (bondVariation b e)))
      (fun t ht b' e' => by
        simpa only [Real.norm_eq_abs, secondDerivAlong, bondPartialDeriv, bondVariation] using hK t ht b' e')

noncomputable def restrictToBondsCLM (Λ : Finset ι) : BondField ι →L[ℝ] BondField ι :=
  ContinuousLinearMap.pi fun b => if b ∈ Λ then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) b else 0
theorem restrictToBondsCLM_apply (Λ : Finset ι) (η : BondField ι) : restrictToBondsCLM Λ η = restrictToBonds Λ η := funext fun b => by
  by_cases h : b ∈ Λ <;> simp [restrictToBondsCLM, restrictToBonds, h]
theorem pushforwardField_mem_openPolyball (hρ : 0 < ρ) (j : κ → ι) (hj : Function.Injective j) {ξ : BondField κ}
    (h : ξ ∈ openPolyball κ ρ) : pushforwardField j ξ ∈ openPolyball ι ρ := fun b => by
  by_cases hb : ∃ k, j k = b
  · obtain ⟨k, rfl⟩ := hb; simpa only [pushforwardField_apply_image j hj] using h k
  · push Not at hb; rw [pushforwardField_apply_of_not_mem_range j _ b hb]; simpa using hρ
theorem restrictToBonds_mem_openPolyball (hρ : 0 < ρ) (Λ : Finset ι) {η : BondField ι} (h : η ∈ openPolyball ι ρ) :
    restrictToBonds Λ η ∈ openPolyball ι ρ := fun b => by
  by_cases hb : b ∈ Λ
  · simpa [restrictToBonds, hb] using h b
  · simpa [restrictToBonds, hb] using hρ
theorem restrictToBonds_bondVariation_of_mem (Λ : Finset ι) {b : ι} (hb : b ∈ Λ) (v : BondVector) :
    restrictToBonds Λ (bondVariation b v) = bondVariation b v := funext fun c => by
  by_cases h : c = b <;> simp [restrictToBonds, bondVariation, h, hb]
theorem restrictToBonds_bondVariation_of_not_mem (Λ : Finset ι) {b : ι} (hb : b ∉ Λ) (v : BondVector) :
    restrictToBonds Λ (bondVariation b v) = 0 := funext fun c => by
  by_cases h : c = b <;> simp [restrictToBonds, bondVariation, h, hb]
theorem fderiv_comp_clm_apply (hρ : 0 < ρ) {θ : BondField ι → ℝ} (hθ : ContDiffOn ℝ 1 θ (openPolyball ι ρ))
    (L : BondField κ →L[ℝ] BondField ι) {ξ : BondField κ} (h : L ξ ∈ openPolyball ι ρ)
    (u : BondField κ) : fderiv ℝ (fun ζ => θ (L ζ)) ξ u = fderiv ℝ θ (L ξ) (L u) := by
  have h1 : HasFDerivAt θ (fderiv ℝ θ (L ξ)) (L ξ) :=
    ((hθ.contDiffAt ((isOpen_openPolyball hρ).mem_nhds h)).differentiableAt (by norm_num)).hasFDerivAt
  exact congrArg (fun D : BondField κ →L[ℝ] ℝ => D u) (h1.comp ξ L.hasFDerivAt).fderiv
theorem bondGradNorm_linear_combination_le (hρ : 0 < ρ) {f g : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f (openPolyball ι ρ))
    (hg : ContDiffOn ℝ 1 g (openPolyball ι ρ)) (a c : ℝ) {η : BondField ι} (hη : η ∈ openPolyball ι ρ) (b : ι) :
    bondGradNorm (fun ζ => a * f ζ + c * g ζ) b η ≤ |a| * bondGradNorm f b η + |c| * bondGradNorm g b η := by
  have deriv {u : BondField ι → ℝ} (hu : ContDiffOn ℝ 1 u (openPolyball ι ρ)) :=
    ((hu.contDiffAt ((isOpen_openPolyball hρ).mem_nhds hη)).differentiableAt (by norm_num)).hasFDerivAt
  have h3 : HasFDerivAt (fun ζ => a * f ζ + c * g ζ) (a • fderiv ℝ f η + c • fderiv ℝ g η) η :=
    ((deriv hf).const_mul a).add ((deriv hg).const_mul c)
  unfold bondGradNorm
  rw [h3.fderiv, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_comp]
  refine (norm_add_le _ _).trans_eq ?_; rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
theorem bondGradNorm_sub_le (hρ : 0 < ρ) {f g : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f (openPolyball ι ρ))
    (hg : ContDiffOn ℝ 1 g (openPolyball ι ρ)) {ξ : BondField ι} (hξ : ξ ∈ openPolyball ι ρ) (b : ι) :
    bondGradNorm (fun ζ => f ζ - g ζ) b ξ ≤ bondGradNorm f b ξ + bondGradNorm g b ξ := by
  simpa only [one_mul, neg_one_mul, abs_neg, abs_one, ← sub_eq_add_neg] using
    bondGradNorm_linear_combination_le hρ hf hg 1 (-1) hξ b
theorem boundedContinuous_weightedSq (hρ : 0 < ρ) (w : ι → ℝ) : IsBoundedContinuousOn ι ρ
    (fun η => ∑ b, w b * ‖η b‖ ^ 2) := IsBoundedContinuousOn.sum _ _ fun b _ =>
    (IsBoundedContinuousOn.const _).mul (IsBoundedContinuousOn.norm_sq_apply hρ b)
section NearSquare
variable {r : ℝ} {pos : ι → P} {D : P → P → ℝ}
theorem isBoundedContinuousOn_weightedSqNormNear (hρ : 0 < ρ) (z : P) : IsBoundedContinuousOn ι ρ
    (weightedSqNormNear r pos D z) := boundedContinuous_weightedSq hρ (fun b => Real.exp (-(2 ^ 5 * r * D (pos b) z)))
end NearSquare
section Expectations
open MeasureTheory
variable {m r S : ℝ} {p : ℝ → ℝ} {pos : ι → P} {D : P → P → ℝ} {Ψ : BondField ι → ℝ}
theorem integrable_cutoff_mul (hMass : 0 < ∫ η, ballDensity (cutoffFactor ρ p) Ψ η) {f : BondField ι → ℝ}
    (hf : IsBoundedContinuousOn ι ρ f) : Integrable fun η => f η * ballDensity (cutoffFactor ρ p) Ψ η := by
  obtain ⟨hc, M, hM⟩ := hf
  have hball : MeasurableSet (openPolyball ι ρ) := (YangMills.isOpen_coordinateNorm_lt ρ).measurableSet
  exact integrable_bounded_mul_supported hball (Integrable.of_integral_ne_zero hMass.ne')
    (fun _ h => CutoffExpectation.density_eq_zero_off h) (hc.aestronglyMeasurable hball) hM
theorem expectation_weightedSq_le {Φ : BondField ι → ℝ} (hρ : 0 < ρ)
    (hMass : 0 < ∫ η, ballDensity (cutoffFactor ρ p) Φ η) {m : ℝ}
    (hm : ∀ b, ballExpectation (cutoffFactor ρ p) Φ (fun η => ‖η b‖ ^ 2) ≤ m) (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ballExpectation (cutoffFactor ρ p) Φ (fun η => ∑ b, w b * ‖η b‖ ^ 2) ≤ (∑ b, w b) * m := by
  rw [BallExpectation.finsetSum Finset.univ (f := fun b η => w b * ‖η b‖ ^ 2)
    (fun b _ => integrable_cutoff_mul hMass
      ((IsBoundedContinuousOn.const (w b)).mul (IsBoundedContinuousOn.norm_sq_apply hρ b))), Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [BallExpectation.const_mul]; exact mul_le_mul_of_nonneg_left (hm b) (hw b)
theorem ballL2Norm_le_of_near_majorant (hρ : 0 < ρ) (hMass : 0 < ∫ η, ballDensity (cutoffFactor ρ p) Ψ η)
    (Sz : AdmissibleMomentBounds ρ m r S p pos D Ψ) {h : BondField ι → ℝ} (hn : IsBoundedContinuousOn ι ρ h)
    {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (z : P)
    (hh : ∀ η ∈ openPolyball ι ρ, |h η| ≤ a * (x * Real.sqrt (weightedSqNormNear r pos D z η) + 1)) :
    ballL2Norm (cutoffFactor ρ p) Ψ h ≤ a * Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / m) + 2) := by
  have hq := isBoundedContinuousOn_weightedSqNormNear (r := r) (pos := pos) (D := D) (ι := ι) hρ z
  have hnear := Sz z
  have hsq : IsBoundedContinuousOn ι ρ (fun η => h η ^ 2) := by simpa only [sq] using hn.mul hn
  have hmaj : IsBoundedContinuousOn ι ρ (fun η => a ^ 2 * (2 * x ^ 2 * weightedSqNormNear r pos D z η + 2)) :=
    (IsBoundedContinuousOn.const _).mul (((IsBoundedContinuousOn.const _).mul hq).add (IsBoundedContinuousOn.const _))
  have hle := BallExpectation.mono_of_density_ne_zero (CutoffExpectation.density_nonneg _ _ _)
    (integrable_cutoff_mul hMass hsq) (integrable_cutoff_mul hMass hmaj) (fun η hη => by
      rw [← sq_abs (h η)]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hh η (CutoffExpectation.norm_lt_of_density_ne_zero hη)) 2).trans ?_
      rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine add_sq_le.trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ weightedSqNormNear r pos D z η from
        Finset.sum_nonneg fun b _ => mul_nonneg (Real.exp_pos _).le (by positivity))]
      ring)
  rw [BallExpectation.const_mul,
    BallExpectation.add (integrable_cutoff_mul hMass ((IsBoundedContinuousOn.const (2 * x ^ 2)).mul hq))
      (integrable_cutoff_mul hMass (IsBoundedContinuousOn.const 2)),
    BallExpectation.const_mul, BallExpectation.const hMass] at hle
  refine (Real.sqrt_le_sqrt hle).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]; gcongr
theorem ballCovariance_congr {f f' g g' : BondField ι → ℝ}
    (hf : ∀ η ∈ openPolyball ι ρ, f η = f' η) (hg : ∀ η ∈ openPolyball ι ρ, g η = g' η) :
    ballCovariance (cutoffFactor ρ p) Ψ f g = ballCovariance (cutoffFactor ρ p) Ψ f' g' := by
  unfold ballCovariance
  rw [CutoffExpectation.ballExpectation_congr_on_ball hf, CutoffExpectation.ballExpectation_congr_on_ball hg,
    CutoffExpectation.ballExpectation_congr_on_ball (g' := fun η => f' η * g' η)
      (g := fun η => f η * g η) (fun η hη => by rw [hf η hη, hg η hη])]
theorem pseudoMetric_nonneg (hD : IsPseudoMetricOnBonds D) (y w : P) : 0 ≤ D y w := by
  have h1 := hD.triangle y w y; rw [hD.self, hD.symm w y] at h1; linarith
theorem sum_centered_exponential_weights_le_of_rate {s : ℝ} (hs : r / 2 ≤ s) (hr : 0 < r) (hD : IsPseudoMetricOnBonds D)
    (hS : ∀ z, ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) {B : ℝ} (hB : 0 ≤ B) (z z' : P) :
    ∑ b, B * Real.exp (-(2 * r * D (pos b) z')) * Real.exp (-(s * D (pos b) z)) ≤
      B * S * Real.exp (-(r / 2 * D z' z)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS z') hB) (Real.exp_pos _).le)
  rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_assoc B, mul_assoc B]; apply mul_le_mul_of_nonneg_left _ hB
  rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
  have ht := hD.triangle z' (pos b) z; rw [hD.symm z' (pos b)] at ht
  linarith only [mul_le_mul_of_nonneg_left ht hr.le, mul_nonneg hr.le (pseudoMetric_nonneg hD (pos b) z'),
    mul_le_mul_of_nonneg_right hs (pseudoMetric_nonneg hD (pos b) z)]
theorem sum_centered_covariance_weights_le {A B : ℝ} (hr : 0 < r) (hD : IsPseudoMetricOnBonds D) (hS : ∀ z,
    ∑ b, Real.exp (-(r / 4 * D (pos b) z)) ≤ S) (z y : P) {F H : ι → ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH0 : ∀ b, 0 ≤ H b)
    (hF : ∀ b, F b ≤ A * Real.exp (-(2 * r * D (pos b) z))) (hH : ∀ b, H b ≤ B * Real.exp (-(2 * r * D (pos b) y))) :
    ∑ b, ∑ b', F b * Real.exp (-(r * D (pos b) (pos b'))) * H b' ≤ A * S * (B * S * Real.exp (-(r / 2 * D y z))) := by
  have hSn : 0 ≤ S := (Finset.sum_nonneg fun b _ => (Real.exp_pos _).le).trans (hS z)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_centered_exponential_weights_le_of_rate le_rfl hr hD hS hB z y) (mul_nonneg hA hSn))
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun b' _ => ?_
  have hc := sum_centered_exponential_weights_le_of_rate (s := r) (by linarith) hr hD hS hA (pos b') z
  rw [hD.symm z (pos b')] at hc; rw [mul_left_comm, mul_comm (B * _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity)); rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hF b) (Real.exp_pos _).le) (hH b') (hH0 _) (by positivity)
end Expectations
section LocalTermBounds
variable {r c x : ℝ} {pos : ι → P} {D : P → P → ℝ} {z : P} {θ : BondField ι → ℝ}
theorem exists_bondGradNorm_bound_of_decay (hρ : 0 < ρ) (hr : 0 ≤ r) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hD : IsPseudoMetricOnBonds D) (hslope : ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm θ b η ≤
      c * (x * Real.sqrt (weightedSqNormNear r pos D z η) + 1) * Real.exp (-(2 * r * D (pos b) z))) :
    ∃ M, 0 ≤ M ∧ ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm θ b η ≤ M := by
  obtain ⟨-, Q, hQ⟩ := isBoundedContinuousOn_weightedSqNormNear (r := r) (pos := pos) (D := D) (ι := ι) hρ z
  refine ⟨c * (x * Real.sqrt Q + 1), by positivity, fun η hη b => ?_⟩
  refine (hslope η hη b).trans ((mul_le_of_le_one_right (by positivity) ?_).trans ?_)
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (pseudoMetric_nonneg hD _ _)))
  · gcongr
    exact (le_abs_self _).trans (hQ η hη)
theorem contDiffOn_one_of_two (hθ : ContDiffOn ℝ 2 θ (openPolyball ι ρ)) : ContDiffOn ℝ 1 θ (openPolyball ι ρ) :=
  hθ.of_le (by norm_num)
theorem isBoundedContinuousOn_of_bondGradNorm_le (hρ : 0 < ρ) {G : BondField ι → ℝ}
    (hG : ContDiffOn ℝ 1 G (openPolyball ι ρ)) {M : ℝ}
    (hMn : 0 ≤ M) (hM : ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm G b η ≤ M) : IsBoundedContinuousOn ι ρ G := by
  refine ⟨hG.continuousOn, |G 0| + ∑ _b : ι, M * ρ, fun η hη => ?_⟩
  have h0 := zero_mem_openPolyball (ι := ι) hρ
  have h1 := abs_sub_le_sum_bondGradNorm hρ hG hη h0 (fun _ => M) (fun s hs =>
    hM _ ((convex_openPolyball (ι := ι) hρ).add_smul_sub_mem h0 hη hs))
  have h2 : ∑ b, M * ‖η b - (0 : BondField ι) b‖ ≤ ∑ _b : ι, M * ρ :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (by simpa using (hη b).le) hMn
  linarith [abs_sub_abs_le_abs_sub (G η) (G 0)]
theorem continuousOn_bondGradNorm (hρ : 0 < ρ) {f : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f (openPolyball ι ρ))
    (b : ι) : ContinuousOn (bondGradNorm f b) (openPolyball ι ρ) :=
  bondGradNorm_continuousOn_of_isOpen (isOpen_openPolyball hρ) hf b
theorem isBoundedContinuousOn_bondGradNorm (hρ : 0 < ρ) {f : BondField ι → ℝ}
    (hf : ContDiffOn ℝ 1 f (openPolyball ι ρ)) {M : ℝ}
    (hM : ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm f b η ≤ M) (b : ι) : IsBoundedContinuousOn ι ρ (bondGradNorm f b) :=
  ⟨continuousOn_bondGradNorm hρ hf b, M, fun η hη => by
    rw [abs_of_nonneg (bondGradNorm_nonneg f b η)]
    exact hM η hη b⟩
end LocalTermBounds
theorem contDiff_halfSqNormOn (μ : ℝ) (Λ : Finset ι) : ContDiff ℝ 3 (halfSqNormOn (ι := ι) μ Λ) := by
  unfold halfSqNormOn; apply ContDiff.sum
  exact @fun b _ => contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ => BondVector) b))
theorem fderiv_halfSqNormOn_apply (μ : ℝ) (Λ : Finset ι) (ζ u : BondField ι) :
    fderiv ℝ (halfSqNormOn μ Λ) ζ u = ∑ b ∈ Λ, μ * inner ℝ (ζ b) (u b) := by
  have h : HasFDerivAt (halfSqNormOn μ Λ) _ ζ := BondSumCalculus.hasFDerivAt_sum
    (S := Λ) (η := ζ) (fun b _ => BondSumCalculus.hasFDerivAt_mul_norm_sq (μ / 2) (ζ b))
  rw [h.fderiv]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.smul_apply,
    smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.proj_apply, mul_div_cancel₀ μ two_ne_zero]
theorem bondGradNorm_halfSqNormOn_le {μ : ℝ} (hμ : 0 ≤ μ) (Λ : Finset ι) (η : BondField ι) (b : ι) :
    bondGradNorm (halfSqNormOn μ Λ) b η ≤ if b ∈ Λ then μ * ‖η b‖ else 0 := by
  apply bondGradNorm_le_of_forall (by split_ifs <;> positivity)
  intro v; unfold halfSqNormOn
  rw [BondSumCalculus.fderiv_weightedNormSq_bondVariation Λ (fun _ => μ / 2), mul_div_cancel₀ μ two_ne_zero]
  split_ifs
  · rw [abs_mul, abs_of_nonneg hμ, mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hμ
  · simp
end YangMills.Construction.ColdStepAtMirrorFrames.LocalCalculus

namespace YangMills.Construction.ColdStepAtMirrorFrames.BlockComparison
open LocalCalculus MeasureTheory
variable {ι κ P : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype P]
  {ρ r c x : ℝ} {pos : ι → P} {D : P → P → ℝ} {z : P} {θ : BondField ι → ℝ}
theorem weightedSqNormNear_pushforwardField (j : κ → ι) (hj : Function.Injective j) (ξ : BondField κ) :
    weightedSqNormNear r pos D z (pushforwardField j ξ) = weightedSqNormNear r (fun k => pos (j k)) D z ξ := by
  unfold weightedSqNormNear; symm
  refine Fintype.sum_of_injective j hj _ _ (fun b hb => ?_) (fun i => ?_)
  · simp [pushforwardField_apply_of_not_mem_range j ξ b (fun k hk => hb ⟨k, hk⟩)]
  · rw [pushforwardField_apply_image j hj]
theorem sum_comp_le_sum_of_injective (j : κ → ι) (hj : Function.Injective j) (w : ι → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ k, w (j k) ≤ ∑ b, w b := by
  rw [← Finset.sum_image (s := Finset.univ) (g := j) (f := w) (fun a _ b _ h => hj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hw b
noncomputable def restrictToBlock (j : κ → ι) (θ : BondField ι → ℝ) (ξ : BondField κ) : ℝ := θ (pushforwardField j ξ)
theorem contDiffOn_restrictToBlock (hρ : 0 < ρ) (j : κ → ι) (hj : Function.Injective j) {n : WithTop ℕ∞}
    (hθ : ContDiffOn ℝ n θ (openPolyball ι ρ)) : ContDiffOn ℝ n (restrictToBlock j θ) (openPolyball κ ρ) :=
  hθ.comp (pushforwardFieldCLM j).contDiff.contDiffOn (fun _ hξ => pushforwardField_mem_openPolyball hρ j hj hξ)
theorem bondGradNorm_restrictToBlock_le (hρ : 0 < ρ) (j : κ → ι) (hj : Function.Injective j)
    (hθ : ContDiffOn ℝ 1 θ (openPolyball ι ρ)) {ξ : BondField κ} (hξ : ξ ∈ openPolyball κ ρ) (k : κ) :
    bondGradNorm (restrictToBlock j θ) k ξ ≤ bondGradNorm θ (j k) (pushforwardField j ξ) := by
    refine bondGradNorm_le_of_forall (bondGradNorm_nonneg _ _ _) fun v => ?_
    change |fderiv ℝ (fun ζ => θ (pushforwardFieldCLM j ζ)) ξ (bondVariation k v)| ≤ _
    rw [fderiv_comp_clm_apply hρ hθ (pushforwardFieldCLM j) (ξ := ξ) (pushforwardField_mem_openPolyball hρ j hj hξ),
      pushforwardFieldCLM_apply, pushforwardFieldCLM_apply, pushforwardField_bondVariation j hj]
    exact abs_fderiv_bondVariation_le _ _ _ _
theorem exp_neg_mul_le_of_le {a b d : ℝ} (hab : a ≤ b) (hd : 0 ≤ d) : Real.exp (-(b * d)) ≤ Real.exp (-(a * d)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab hd))

theorem sqrt_moment_le {x lam S : ℝ} (hx : 1 ≤ x) (hlam : 0 < lam) :
    Real.sqrt (2 * x ^ 2 * (8 * S ^ 2 / (x * lam / 4)) + 2) ≤ Real.sqrt x * Real.sqrt (64 * S ^ 2 / lam + 2) := by
  rw [← Real.sqrt_mul (zero_lt_one.trans_le hx).le]
  refine Real.sqrt_le_sqrt ?_; rw [mul_add x]
  refine add_le_add (le_of_eq ?_) (le_mul_of_one_le_left zero_le_two hx); field_simp; ring
end YangMills.Construction.ColdStepAtMirrorFrames.BlockComparison
