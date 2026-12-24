import Mathlib.Probability.Moments.Variance
import YangMills.Gibbs.Reflection.ReflectionFormsAndContraction
import YangMills.Continuum.Limits.BoundsAndRotationAtFixedConstants

open Filter MeasureTheory Topology
open scoped ENNReal ComplexOrder
namespace YangMills.Construction.AxialTransfer

open SeparatedTuples LimitTheorem ReflectionPositivity FormProperties TupleForm
noncomputable abbrev Half := supportedIn TimeAxis.upperHalfSpace
noncomputable def cross (X Y : Half) := SepTuple.juxt (push TimeAxis.timeReflection X.1) Y.1

variable {σ : TupleFunctional} {A : DecompositionData}

theorem squared_le (h : TupleSymmetries σ) (X Y : Half) : σ (cross X Y) ^ 2 ≤ σ (cross X X) * σ (cross Y Y) := by
  simpa only [cross, reflectionForm_spanBasisIn, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    h.positive.norm_sq_le_diagonal (spanBasisIn TimeAxis.upperHalfSpace X) (spanBasisIn TimeAxis.upperHalfSpace Y)

theorem vacuum_le (h : TupleSymmetries σ) (X : Half) : σ X.1 ^ 2 ≤ σ (cross X X) := by
  simpa only [cross, push_nil, nil_juxt, σ.map_nil, one_mul] using squared_le h ⟨SepTuple.nil, nil_mem_supportedIn _⟩ X

theorem nonnegative (h : TupleSymmetries σ) (X : Half) : 0 ≤ σ (cross X X) := (sq_nonneg _).trans (vacuum_le h X)

theorem barycenter (hA : A.IsMixtureOf σ) (X : SepTuple) : (∫ ξ, A.comp ξ X ∂A.law) = σ X := hA.integral_comp X

theorem variance (hA : A.IsMixtureOf σ) (hp : ∀ ξ, TupleSymmetries (A.comp ξ)) (X : Half) :
    (∫ ξ, (A.comp ξ X.1 - σ X.1)^2 ∂A.law) ≤ σ (cross X X) - (σ X.1)^2 := by
  let := hA.compact
  let := hA.isProb
  have hX : MemLp (fun ξ => A.comp ξ X.1) 2 A.law :=
    (hA.continuous_comp _).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ProbabilityTheory.variance_eq_sub hX
  rw [ProbabilityTheory.variance_eq_integral hX.aemeasurable, barycenter hA] at h
  rw [h, ← barycenter hA (cross X X)]
  exact sub_le_sub (integral_mono hX.integrable_sq
      ((hA.continuous_comp _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun ξ => vacuum_le (hp ξ) X) le_rfl

/-- A summable sequence of nonnegative means gives almost sure decay. -/
theorem decay_of_summable_integrals {Ξ : Type} [MeasurableSpace Ξ] {μ : Measure Ξ}
    (q : ℕ → Ξ → ℝ) (hi : ∀ i, Integrable (q i) μ) (hp : ∀ i ξ, 0 ≤ q i ξ) (hs : Summable fun i => ∫ ξ, q i ξ ∂μ) :
    ∀ᵐ ξ ∂μ, Tendsto (fun i => q i ξ) atTop (𝓝 0) := by
  have ht : ∑' i, eLpNorm (q i) 1 μ ≠ ∞ := by
    have he (i) : eLpNorm (q i) 1 μ = ENNReal.ofReal (∫ ξ, q i ξ ∂μ) := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hi i).aestronglyMeasurable, ofReal_integral_eq_lintegral_ofReal (hi i)
        (Eventually.of_forall (hp i))]
      exact lintegral_congr fun ξ => Real.enorm_eq_ofReal (hp i ξ)
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hp i)) hs]; exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl ht] with ξ h
  exact h.of_norm.tendsto_atTop_zero

/-- Summable *mixture* pair values suffice for component decay. -/
theorem decay_ae (hA : A.IsMixtureOf σ) (hp : ∀ ξ, TupleSymmetries (A.comp ξ)) (g : ℕ → Half) (hg : Summable fun n =>
    σ (cross (g n) (g n))) : ∀ᵐ ξ ∂A.law, Tendsto (fun n => A.comp ξ (cross (g n) (g n))) atTop (𝓝 0) := by
  let := hA.compact
  let := hA.isProb
  exact decay_of_summable_integrals (fun n ξ => A.comp ξ (cross (g n) (g n)))
    (fun _ => (hA.continuous_comp _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun n ξ => nonnegative (hp ξ) (g n)) (by simp only [barycenter hA]; exact hg)

theorem dyadic_summable {v : ℕ → ℝ} {a l : ℝ} (ha : 0 < a)
    (hv : Tendsto (fun n => (a * Real.log ((2 : ℝ)^n))^2 * v n) atTop (𝓝 l)) : Summable v := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hv).exists_norm_le
  have hsum := (Real.summable_nat_pow_inv.2 (by norm_num : 1 < (2 : ℕ))).mul_left (C / (a * Real.log 2)^2)
  apply Summable.of_norm_bounded_eventually_nat hsum
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := hC _ ⟨n, rfl⟩; dsimp only at h
  rw [Real.log_pow, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact le_trans (b := (a * (n * Real.log 2)) ^ 2 * ‖v n‖) (le_of_eq (by ring)) h

/-- The rotation identity, unlike a decay assertion, is closed on the component space. -/
theorem rotations (hA : A.IsMixtureOf σ) (h : ∀ᵐ ξ ∂A.law, IsO4InvariantFunctional (A.comp ξ)) :
    ∀ ξ, IsO4InvariantFunctional (A.comp ξ) := by
  have : A.law.IsOpenPosMeasure := hA.fullSupport
  exact @fun ξ R X => congrFun (Measure.eq_of_ae_eq (h.mono fun ζ hz => hz R X)
    (hA.continuous_comp (push (orthogonalMap R) X)) (hA.continuous_comp X)) ξ

end YangMills.Construction.AxialTransfer
