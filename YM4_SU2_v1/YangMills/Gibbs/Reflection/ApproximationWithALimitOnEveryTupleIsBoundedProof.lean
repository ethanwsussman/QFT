import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Gibbs.Limits.SpaceAsAMetricSpaceTestFunctionsTranslationsReflectionsProof
import YangMills.Gibbs.Reflection.SpaceOfConfigurationsAndPlaquetteEnergiesAtOneCutoff
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentatives
open Filter MeasureTheory Topology
namespace YangMills.Construction.ReflectionPositivity.ApproximatingSequences.BoundedOfLimits
open SeparatedTuples (IsC1c IsDisjointlySupported RealValued SepTuple)
open TestFunctions (c1NormR4 euclidDistR4 lipConstR4 partialDerivR4 sharpNormR4 uniformNorm)
open TorusMetric (euclidNormVec)
section Norms
variable {f : RealValued}
open LimitSpaces.AmbientMetric (partialDerivR4_eq_fderiv)
theorem uniformNorm_nonneg (g : RealValued) : 0 ≤ uniformNorm g := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_uniformNorm {g : RealValued} (hc : Continuous g) (hs : HasCompactSupport g)
    (x : Fin 4 → ℝ) : ‖g x‖ ≤ uniformNorm g := le_ciSup (hc.norm.bddAbove_range_of_hasCompactSupport hs.norm) x
theorem uniformNorm_le_c1NormR4 (g : RealValued) : uniformNorm g ≤ c1NormR4 g := le_max_left _ _
theorem c1NormR4_nonneg (g : RealValued) : 0 ≤ c1NormR4 g := (uniformNorm_nonneg g).trans (uniformNorm_le_c1NormR4 g)
theorem norm_partialDerivR4_le_c1NormR4 (hf : IsC1c f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    ‖partialDerivR4 μ f x‖ ≤ c1NormR4 f := by
  refine le_trans ?_ (le_max_of_le_right (Finite.le_ciSup (fun i => uniformNorm (partialDerivR4 i f)) μ))
  rw [funext (partialDerivR4_eq_fderiv hf.1 μ)]
  exact norm_le_uniformNorm (((show ContDiff ℝ 1 f from hf.1).continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (hf.2.fderiv_apply (𝕜 := ℝ) (Pi.single μ 1)) x
theorem sum_abs_le_two_mul_euclidNormVec (v : Fin 4 → ℝ) : ∑ μ, |v μ| ≤ 2 * euclidNormVec v := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun μ => |v μ|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs, Nat.cast_ofNat] at h
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (Real.le_sqrt_of_sq_le (by nlinarith))
theorem norm_sub_le_two_mul_of_fderiv_coord_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (Fin 4 → ℝ) → E} (hF : Differentiable ℝ F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ z μ,
    ‖fderiv ℝ F z (Pi.single μ (1 : ℝ))‖ ≤ B) (x y : Fin 4 → ℝ) : ‖F x - F y‖ ≤ 2 * B * euclidDistR4 x y := by
  rw [mul_comm 2 B, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_le_two_mul_euclidNormVec (x - y)) hB)
  rw [Finset.mul_sum]
  refine IteratedDerivative.norm_sub_le_sum_of_single_fderiv F y x (fun _ => B) (fun _ _ => hF _) fun _ _ μ e => ?_
  rw [show (Pi.single μ e : Fin 4 → ℝ) = e • Pi.single μ 1 by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, norm_smul, mul_comm ‖e‖]
  exact mul_le_mul_of_nonneg_right (h _ μ) (norm_nonneg _)
theorem norm_sub_le_two_mul_c1NormR4 (hf : IsC1c f) (x y : Fin 4 → ℝ) :
    ‖f x - f y‖ ≤ 2 * c1NormR4 f * euclidDistR4 x y :=
  norm_sub_le_two_mul_of_fderiv_coord_bound (hf.1.differentiable one_ne_zero) (c1NormR4_nonneg f)
    (fun z μ => by rw [← partialDerivR4_eq_fderiv hf.1]; exact norm_partialDerivR4_le_c1NormR4 hf μ z) x y
theorem two_mul_c1NormR4_mem_lipSet (hf : IsC1c f) :
    2 * c1NormR4 f ∈ {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖f x - f y‖ ≤ C * euclidDistR4 x y} :=
  ⟨by linarith [c1NormR4_nonneg f], norm_sub_le_two_mul_c1NormR4 hf⟩
theorem lipConstR4_le_two_mul_c1NormR4 (hf : IsC1c f) : lipConstR4 f ≤ 2 * c1NormR4 f :=
  csInf_le ⟨0, fun _ hC => hC.1⟩ (two_mul_c1NormR4_mem_lipSet hf)
theorem lipConstR4_nonneg (g : RealValued) : 0 ≤ lipConstR4 g := Real.sInf_nonneg fun _ hC => hC.1
theorem sharpNormR4_le_c1NormR4 {M : ℝ} (hM : 1 ≤ M) (hf : IsC1c f) : sharpNormR4 M f ≤ 80 * M * c1NormR4 f := by
  refine max_le (by nlinarith [uniformNorm_le_c1NormR4 f, c1NormR4_nonneg f]) ?_
  · nlinarith [lipConstR4_le_two_mul_c1NormR4 hf, c1NormR4_nonneg f]
end Norms
end YangMills.Construction.ReflectionPositivity.ApproximatingSequences.BoundedOfLimits
