import YangMills.Continuum.Geometry.IteratedPartialCalculus
import YangMills.Foundations.Analysis.HaarDilation
import YangMills.Foundations.Analysis.NormalizedBump
import YangMills.Foundations.Analysis.ConvolutionBounds
import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
noncomputable section
open MeasureTheory
open scoped ContDiff ENNReal
open scoped Convolution Topology

namespace YangMills.Construction.TestSpaces.BumpApprox
def IsStandardBump {n : ℕ} (j : PointTuple n → ℝ) : Prop :=
  j ∈ smoothCompactSupp Set.univ ∧ (∀ x, 0 ≤ j x) ∧ (∀ x, 1 ≤ tupleNorm x → j x = 0) ∧ ∫ x, j x = 1
def IsStandardBumpR4 (j₁ : (Fin 4 → ℝ) → ℝ) : Prop := IsStandardBump (n := 1) fun x => j₁ (x 0)
def mollifierKernel {n : ℕ} (j : PointTuple n → ℝ) (ε : ℝ) (x z : PointTuple n) : ℝ :=
  (ε ^ (4 * n))⁻¹ * j (ε⁻¹ • (x - z))
def regularizedIndicator {n : ℕ} (j : PointTuple n → ℝ) (Z : Set (PointTuple n)) (ε : ℝ)
    (x : PointTuple n) : ℝ := ∫ z in Z, mollifierKernel j ε x z
def derivL1Mass {n : ℕ} (j : PointTuple n → ℝ) (γ : MultiIdx4 n) : ℝ :=
  ∫ x, |multiDeriv γ j x|
def rescaledBump (j₁ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) (v u : Fin 4 → ℝ) : ℝ := (ε ^ 4)⁻¹ * j₁ (ε⁻¹ • (u - v))
def tensorSum {n m : ℕ} (j₁ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) (z : Fin m → PointTuple n)
    (c : Fin m → ℂ) (x : PointTuple n) : ℂ := ∑ i, c i * ((tensorProd (fun l => rescaledBump j₁ ε (z i l)) x : ℝ) : ℂ)
def RegularizedIndicatorProps {n : ℕ} (j : PointTuple n → ℝ) (Z : Set (PointTuple n)) (ε : ℝ) : Prop :=
  (∀ x, IntegrableOn (mollifierKernel j ε x) Z) ∧ ContDiff ℝ ∞ (regularizedIndicator j Z ε) ∧
  (∀ x, 0 ≤ regularizedIndicator j Z ε x ∧ regularizedIndicator j Z ε x ≤ 1) ∧
  (∀ x, {z | tupleNorm (z - x) < ε} ⊆ Z → regularizedIndicator j Z ε x = 1) ∧
  (∀ x, {z | tupleNorm (z - x) < ε} ∩ Z = ∅ → regularizedIndicator j Z ε x = 0) ∧
  ∀ γ : MultiIdx4 n, Integrable (fun x => |multiDeriv γ j x|) ∧
    ∀ x, |multiDeriv γ (regularizedIndicator j Z ε) x| ≤ derivL1Mass j γ * (ε ^ idxOrder γ)⁻¹
def TensorBumpApproximation (n : ℕ) : Prop := ∀ φ : PointTuple n → ℂ, φ ∈ smoothCompactSupp Set.univ →
    ∀ (p : ℕ) (ϵ : ℝ), 0 < ϵ → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ j₁ : (Fin 4 → ℝ) → ℝ, IsStandardBumpR4 j₁ → ∀ ε : ℝ,
    0 < ε → ε ≤ ε₁ → ∃ (m : ℕ) (z : Fin m → PointTuple n) (c : Fin m → ℂ), (∀ i, z i ∈ tsupport φ) ∧
    derivSupNorm p (φ - tensorSum j₁ ε z c) ≤ ENNReal.ofReal ϵ
section Iterated
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
open Elementary (iterDeriv)
private theorem lineDeriv_eq_fderiv_of_smooth {g : E → F} (hg : ContDiff ℝ ∞ g) (x v : E) :
    lineDeriv ℝ g x v = fderiv ℝ g x v :=
  ((hg.differentiable (by simp)) x).lineDeriv_eq_fderiv
private theorem smooth_iterDeriv (L : List E) {g : E → F} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (iterDeriv L g) :=
  (IteratedDerivative.smooth_foldr_lineDeriv hg L).1

private theorem iterDeriv_apply (L : List E) {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E) :
    iterDeriv L g x = iteratedFDeriv ℝ L.length g x L.get := by
  rw [iterDeriv, (IteratedDerivative.smooth_foldr_lineDeriv hg L).2]
  apply IteratedDerivative.derivAlong_eq_apply; exact hg.contDiffAt.of_le (by simp)

private theorem compactSupport_iterDeriv (L : List E) {g : E → F} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : HasCompactSupport (iterDeriv L g) := by
  simp_rw [funext (iterDeriv_apply L hg)]
  exact (hc.iteratedFDeriv (𝕜 := ℝ) L.length).comp_left (g := fun T => T L.get) rfl
private theorem iterDeriv_sub (L : List E) {g g' : E → F} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') : iterDeriv L (g - g') = iterDeriv L g - iterDeriv L g' := funext fun x => by
  rw [Pi.sub_apply, iterDeriv_apply L (show ContDiff ℝ ∞ (g - g') from hg.sub hg'), iterDeriv_apply L hg, iterDeriv_apply L hg',
    iteratedFDeriv_sub (hg.of_le (by simp)) (hg'.of_le (by simp))]
  rfl
private theorem iterDeriv_sum {ι : Type*} (S : Finset ι) (L : List E) {g : ι → E → F} (hg : ∀ s, ContDiff ℝ ∞ (g s)) :
    iterDeriv L (fun x => ∑ s ∈ S, g s x) = fun x => ∑ s ∈ S, iterDeriv L (g s) x := funext fun x => by
  rw [iterDeriv_apply L (ContDiff.sum fun i _ => hg i), iteratedFDeriv_sum (fun i _ => (hg i).of_le (by simp))]
  simp only [Finset.sum_apply, _root_.sum_apply, fun i => iterDeriv_apply L (hg i)]
private theorem iterDeriv_const_smul {R : Type*} [Semiring R] [Module R F] [SMulCommClass ℝ R F]
    [ContinuousConstSMul R F] (L : List E) (c : R) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    iterDeriv L (fun x => c • g x) = fun x => c • iterDeriv L g x := funext fun x => by
  rw [iterDeriv_apply L (hg.const_smul c), iterDeriv_apply L hg,
    iteratedFDeriv_const_smul_apply' (hg.contDiffAt.of_le (by simp))]
  rfl
private theorem iterDeriv_comp_smul (L : List E) (c : ℝ) {g : E → F} (hg : ContDiff ℝ ∞ g) :
    iterDeriv L (fun y => g (c • y)) = fun y => (c ^ L.length) • iterDeriv L g (c • y) := funext fun x => by
  rw [iterDeriv_apply L (show ContDiff ℝ ∞ (fun y => g (c • y)) from
    hg.comp (contDiff_const.smul contDiff_id)), iterDeriv_apply L hg,
    iteratedFDeriv_comp_const_smul c (hg.of_le (by simp))]
  rfl
end Iterated
open Elementary (iterDeriv dirList multiDeriv_eq_iterDeriv length_dirList)
section Convolve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {𝕂 : Type*} [RCLike 𝕂] (μ : Measure E) [μ.IsAddHaarMeasure]
private def convolveAt (f k : E → 𝕂) : E → 𝕂 := fun x => ∫ t, f t * k (x - t) ∂μ
private theorem smooth_convolveAt {f k : E → 𝕂} (hf : LocallyIntegrable f μ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) : ContDiff ℝ ∞ (convolveAt μ f k) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ 𝕂) hf hk
private theorem lineDeriv_convolveAt {f k : E → 𝕂} (hf : LocallyIntegrable f μ)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (v x : E) :
    lineDeriv ℝ (convolveAt μ f k) x v = convolveAt μ f (fun y => lineDeriv ℝ k y v) x := by
  rw [lineDeriv_eq_fderiv_of_smooth (smooth_convolveAt μ hf hk hc)]; simp_rw [lineDeriv_eq_fderiv_of_smooth hk]
  exact ConvolutionBounds.fderiv_apply (ContinuousLinearMap.mul ℝ 𝕂) hf (hk.of_le (by simp)) hc x v
private theorem iterDeriv_convolveAt (L : List E) {f k : E → 𝕂} (hf : LocallyIntegrable f μ) (hk : ContDiff ℝ ∞ k)
    (hc : HasCompactSupport k) : iterDeriv L (convolveAt μ f k) = convolveAt μ f (iterDeriv L k) := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    funext x; change lineDeriv ℝ (iterDeriv L (convolveAt μ f k)) x v = _
    rw [ih]; exact lineDeriv_convolveAt μ hf (smooth_iterDeriv L hk) (compactSupport_iterDeriv L hk hc) v x
end Convolve
section Norms
variable {n : ℕ}
theorem SharedEstimates.norm_le_tupleNorm (x : PointTuple n) : ‖x‖ ≤ tupleNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (SeparatedTuplesR4.norm_le_euclidNormVec _).trans (Real.sqrt_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i' => ∑ μ, x i' μ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
theorem abs_apply_le_tupleNorm (x : PointTuple n) (i : Fin n) (μ : Fin 4) : |x i μ| ≤ tupleNorm x :=
  (norm_le_pi_norm (x i) μ).trans ((norm_le_pi_norm x i).trans (SharedEstimates.norm_le_tupleNorm x))
theorem tupleNorm_smul (c : ℝ) (x : PointTuple n) : tupleNorm (c • x) = |c| * tupleNorm x := by
  simp only [tupleNorm, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem tupleNorm_sub_comm (x y : PointTuple n) :
    tupleNorm (x - y) = tupleNorm (y - x) := by simpa using tupleNorm_smul (-1) (y - x)
private theorem tupleNorm_single (u : Fin 4 → ℝ) : tupleNorm (n := 1) (fun _ => u) = TorusMetric.euclidNormVec u := by
  simp [tupleNorm, TorusMetric.euclidNormVec]
private theorem euclidNormVec_smul (c : ℝ) (u : Fin 4 → ℝ) :
    TorusMetric.euclidNormVec (c • u) = |c| * TorusMetric.euclidNormVec u := by
  rw [← tupleNorm_single, ← tupleNorm_single, ← tupleNorm_smul]; rfl
end Norms
section Bump
variable {n : ℕ}
theorem exists_standardBump (n : ℕ) : ∃ j : PointTuple n → ℝ, IsStandardBump j := by
  have hc : Continuous (tupleNorm : PointTuple n → ℝ) := by unfold tupleNorm; fun_prop
  have hU : {x : PointTuple n | tupleNorm x < 1} ∈ 𝓝 0 :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp [tupleNorm])
  obtain ⟨j, hj, hcpt, hs, hnn, hm⟩ := exists_normalized_bump_in_nhds volume hU
  refine ⟨j, ⟨hj, hcpt, Set.subset_univ _⟩, hnn, fun x hx => ?_, hm⟩
  by_contra h; exact (not_lt_of_ge hx) (hs (subset_tsupport j h))
end Bump
private theorem finrank_pointTuple (n : ℕ) : Module.finrank ℝ (PointTuple n) = 4 * n := by
  show Module.finrank ℝ (Fin n → Fin 4 → ℝ) = _
  rw [Module.finrank_pi_fintype]; simp [mul_comm]
section Smoothed
variable {n : ℕ}
private def moll (j : PointTuple n → ℝ) (ε : ℝ) (y : PointTuple n) : ℝ := (ε ^ (4 * n))⁻¹ * j (ε⁻¹ • y)
private theorem mollifierKernel_eq_moll (j : PointTuple n → ℝ) (ε : ℝ) (x z : PointTuple n) :
    mollifierKernel j ε x z = moll j ε (x - z) := rfl
private theorem integral_moll_sub {g : PointTuple n → ℝ} {ε : ℝ} (hε : 0 < ε) (x : PointTuple n) :
    ∫ z, moll g ε (x - z) = ∫ u, g u := by
  rw [integral_sub_left_eq_self (moll g ε) volume x]
  have := HaarDilation.integral_rescale (volume : Measure (PointTuple n)) g hε; rwa [finrank_pointTuple] at this
private theorem moll_eq_zero {j : PointTuple n → ℝ} (hj : IsStandardBump j) {ε : ℝ} (hε : 0 < ε)
    {x z : PointTuple n} (h : ε ≤ tupleNorm (z - x)) : moll j ε (x - z) = 0 := by
  suffices h1 : 1 ≤ tupleNorm (ε⁻¹ • (x - z)) by simp [moll, hj.2.2.1 _ h1]
  · rwa [tupleNorm_smul, abs_of_pos (inv_pos.2 hε), tupleNorm_sub_comm x z, inv_mul_eq_div, one_le_div hε]
private theorem moll_nonneg {j : PointTuple n → ℝ} (hj : IsStandardBump j) {ε : ℝ} (hε : 0 < ε)
    (y : PointTuple n) : 0 ≤ moll j ε y := mul_nonneg (inv_nonneg.2 (pow_pos hε _).le) (hj.2.1 _)
private theorem regularizedIndicator_eq_convolveAt (j : PointTuple n → ℝ) {Z : Set (PointTuple n)}
    (hZ : MeasurableSet Z) (ε : ℝ) :
    regularizedIndicator j Z ε = convolveAt volume (Z.indicator fun _ => (1 : ℝ)) (moll j ε) := funext fun x => by
  unfold regularizedIndicator convolveAt; rw [← integral_indicator hZ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ Z <;> simp [hz, mollifierKernel_eq_moll]
private theorem iterDeriv_moll (L : List (PointTuple n)) {j : PointTuple n → ℝ} (hj : ContDiff ℝ ∞ j)
    (ε : ℝ) : iterDeriv L (moll j ε) = fun y => (ε⁻¹ ^ L.length) * moll (iterDeriv L j) ε y := by
  have h2 : ContDiff ℝ ∞ fun y : PointTuple n => j (ε⁻¹ • y) := hj.comp (contDiff_id.const_smul _)
  have h1 : moll j ε = fun y => (ε ^ (4 * n))⁻¹ • j (ε⁻¹ • y) := rfl
  rw [h1, iterDeriv_const_smul L _ h2, iterDeriv_comp_smul L _ hj]; funext y
  simp only [moll, smul_eq_mul]; ring
theorem regularizedIndicator_props {j : PointTuple n → ℝ} (hj : IsStandardBump j)
    {Z : Set (PointTuple n)} (hZ : MeasurableSet Z) {ε : ℝ} (hε : 0 < ε) : RegularizedIndicatorProps j Z ε := by
  have hsm := hj.1.1; have hcs := hj.1.2.1
  have hk : ContDiff ℝ ∞ (moll j ε) := contDiff_const.mul (hsm.comp (contDiff_id.const_smul _))
  have hkc : HasCompactSupport (moll j ε) :=
    (hcs.comp_homeomorph (Homeomorph.smulOfNeZero ε⁻¹ (inv_pos.2 hε).ne')).mul_left
  have hki : Integrable (moll j ε) := hk.continuous.integrable_of_hasCompactSupport hkc
  have hint (L) : Integrable (iterDeriv L j) :=
    (smooth_iterDeriv L hsm).continuous.integrable_of_hasCompactSupport (compactSupport_iterDeriv L hsm hcs)
  have hsub (x) : Integrable fun z => moll j ε (x - z) := hki.comp_sub_left x
  have hone (x) : ∫ z, moll j ε (x - z) = 1 := by rw [integral_moll_sub hε, hj.2.2.2]
  have hloc : LocallyIntegrable (Z.indicator fun _ => (1 : ℝ)) (volume : Measure (PointTuple n)) :=
    (locallyIntegrable_const (1 : ℝ)).indicator hZ
  have hconv := regularizedIndicator_eq_convolveAt j hZ ε
  refine ⟨fun x => (hsub x).integrableOn, ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_, fun x hx => ?_,
    fun γ => ⟨?_, fun x => ?_⟩⟩
  · exact hconv.symm ▸ smooth_convolveAt volume hloc hk hkc
  · exact setIntegral_nonneg hZ fun z _ => moll_nonneg hj hε _
  · have := setIntegral_le_integral (s := Z) (hsub x) (Filter.Eventually.of_forall fun z => moll_nonneg hj hε (x - z))
    rwa [hone x] at this
  · simp only [regularizedIndicator, mollifierKernel_eq_moll]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hone x]; intro z hz
    refine moll_eq_zero hj hε (not_lt.1 fun h => hz (hx h))
  · simp only [regularizedIndicator, mollifierKernel_eq_moll]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => moll_eq_zero hj hε (not_lt.1 fun h => ?_)
    have : z ∈ {z | tupleNorm (z - x) < ε} ∩ Z := ⟨h, hz⟩
    rwa [hx] at this
  · rw [multiDeriv_eq_iterDeriv]; exact (hint _).abs
  · rw [multiDeriv_eq_iterDeriv, hconv, iterDeriv_convolveAt volume _ hloc hk hkc, iterDeriv_moll _ hsm, length_dirList]
    set D := iterDeriv (dirList γ) j with hD
    have hmass : derivL1Mass j γ = ∫ u, |D u| := by rw [derivL1Mass, multiDeriv_eq_iterDeriv]
    have habs : Integrable fun u => |D u| := (hint (dirList γ)).abs
    have hc : Integrable (moll (fun u => |D u|) ε) := by
      suffices Integrable fun y : PointTuple n => (ε ^ (4 * n))⁻¹ * |D (ε⁻¹ • y)| from this
      · exact (habs.comp_smul (inv_pos.2 hε).ne').const_mul _
    have hbound (t) : ‖(Z.indicator (fun _ => (1 : ℝ)) t) * ((ε⁻¹ ^ idxOrder γ) * moll D ε (x - t))‖ ≤
        (ε⁻¹ ^ idxOrder γ) * moll (fun u => |D u|) ε (x - t) := by
      have hp : 0 < (ε ^ (4 * n))⁻¹ := inv_pos.2 (pow_pos hε _)
      have hq : 0 < ε⁻¹ ^ idxOrder γ := pow_pos (inv_pos.2 hε) _
      have h1 : ‖(ε⁻¹ ^ idxOrder γ) * moll D ε (x - t)‖ = (ε⁻¹ ^ idxOrder γ) * moll (fun u => |D u|) ε (x - t) := by
        simp only [moll, norm_mul, Real.norm_eq_abs, abs_of_pos hq, abs_of_pos hp]
      if ht : t ∈ Z then simpa [ht] using h1.le else ?neg
      · simp only [ht, not_false_eq_true, Set.indicator_of_notMem, zero_mul, norm_zero]
        exact mul_nonneg hq.le (mul_nonneg hp.le (abs_nonneg _))
    have h3 := norm_integral_le_of_norm_le
      ((hc.comp_sub_left x).const_mul (ε⁻¹ ^ idxOrder γ)) (Filter.Eventually.of_forall hbound)
    rw [integral_const_mul, integral_moll_sub hε, ← hmass, inv_pow, mul_comm] at h3
    simpa [convolveAt, Real.norm_eq_abs, inv_pow] using h3
end Smoothed
section Scaled
private structure BumpR4Data (j₁ : (Fin 4 → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ j₁
  nonneg : ∀ u, 0 ≤ j₁ u
  zero : ∀ u, 1 ≤ TorusMetric.euclidNormVec u → j₁ u = 0
  mass : ∫ u, j₁ u = 1
private theorem bumpR4Data_of {j₁ : (Fin 4 → ℝ) → ℝ} (hj : IsStandardBumpR4 j₁) : BumpR4Data j₁ := by
  obtain ⟨⟨h1, -, -⟩, h2, h3, h4⟩ := hj
  have hzero : ∀ u, 1 ≤ TorusMetric.euclidNormVec u → j₁ u = 0 := fun u hu =>
    h3 (fun _ => u) (by rwa [tupleNorm_single])
  refine ⟨?_, fun u => h2 fun _ => u, hzero, ?_⟩
  · exact h1.comp (contDiff_pi.2 fun _ => contDiff_id)
  · have := (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)).integral_comp' j₁; rwa [← this]
variable {j₁ : (Fin 4 → ℝ) → ℝ}
private theorem smooth_rescaledBump (hj : BumpR4Data j₁) (ε : ℝ) (v : Fin 4 → ℝ) : ContDiff ℝ ∞ (rescaledBump j₁ ε v) :=
  contDiff_const.mul (hj.smooth.comp ((contDiff_id.sub contDiff_const).const_smul _))
variable (hj : BumpR4Data j₁) {ε : ℝ} (hε : 0 < ε)
include hj hε
private theorem rescaledBump_eq_zero {v u : Fin 4 → ℝ} (h : ε ≤ TorusMetric.euclidNormVec (u - v)) :
    rescaledBump j₁ ε v u = 0 := by
  suffices h1 : 1 ≤ TorusMetric.euclidNormVec (ε⁻¹ • (u - v)) by simp [rescaledBump, hj.zero _ h1]
  · rwa [euclidNormVec_smul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, one_le_div hε]
private theorem compactSupport_rescaledBump (v : Fin 4 → ℝ) : HasCompactSupport (rescaledBump j₁ ε v) := by
  refine HasCompactSupport.intro (isCompact_closedBall v ε) fun u hu => rescaledBump_eq_zero hj hε ?_
  exact (show ε < ‖u - v‖ by simpa [dist_eq_norm] using hu).le.trans (SeparatedTuplesR4.norm_le_euclidNormVec _)
private theorem tsupport_rescaledBump_subset (v : Fin 4 → ℝ) :
    tsupport (rescaledBump j₁ ε v) ⊆ {u | TorusMetric.euclidNormVec (u - v) ≤ ε} := by
  refine closure_minimal (fun u hu => ?_)
    (isClosed_le (SeparatedTuples.continuous_euclidNormVec.comp (continuous_id.sub continuous_const)) continuous_const)
  exact Decidable.byContradiction fun h => hu (rescaledBump_eq_zero hj hε (not_le.1 h).le)
private theorem integral_rescaledBump : ∫ u, rescaledBump j₁ ε 0 u = 1 := by
  have := HaarDilation.integral_rescale (volume : Measure (Fin 4 → ℝ)) j₁ hε
  rw [show Module.finrank ℝ (Fin 4 → ℝ) = 4 by simp, hj.mass] at this; simpa [rescaledBump] using this
end Scaled
/-- Keep the integral of the test function on each cell as its coefficient.
Only the translated kernel needs a Lipschitz estimate. -/
private theorem finite_quadrature {n : ℕ} {φ : PointTuple n → ℂ} (hφ : Continuous φ) (hs : IsCompact (tsupport φ))
    {K h : ℝ} (hK : 0 ≤ K) (hh : 0 < h) : ∃ (m : ℕ) (z : Fin m → PointTuple n) (c : Fin m → ℂ),
    (∀ i, z i ∈ tsupport φ) ∧ ∀ g : PointTuple n → ℂ, Continuous g → (∀ a b, ‖g a - g b‖ ≤ K * ‖a - b‖) →
    ∀ x, ‖convolveAt volume φ g x - ∑ i, c i * g (x - z i)‖ ≤ K * h * ∫ a in tsupport φ, ‖φ a‖ := by
  let s := tsupport φ
  obtain ⟨t, ht, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hs.totallyBounded h hh
  let := hfin.fintype
  let e := (Fintype.equivFin t).symm
  let z := fun i => (e i).val
  let U := fun i => s ∩ Metric.ball (z i) h
  have hU (i) : MeasurableSet (U i) := hs.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hmeas (i) : MeasurableSet (disjointed U i) := by
    rw [disjointed_eq_inter_compl]
    exact (hU i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hU j).compl)
  have hsub (i) : disjointed U i ⊆ s := (disjointed_subset U i).trans Set.inter_subset_left
  have heq : ⋃ i, disjointed U i = s := by
    refine Set.Subset.antisymm (Set.iUnion_subset hsub) ?_; rw [iUnion_disjointed]; intro a ha
    obtain ⟨b, hb, hdist⟩ := Set.mem_iUnion₂.mp (hcover ha)
    obtain ⟨i, rfl'⟩ := e.surjective ⟨b, hb⟩; exact Set.mem_iUnion.mpr ⟨i, ha, by simpa [z, rfl'] using hdist⟩
  refine ⟨_, z, fun i => ∫ a in disjointed U i, φ a, fun i => ht (e i).property, @fun g hg hL x => ?_⟩
  have hi {F : PointTuple n → ℂ} (hf : Continuous F) (i) : IntegrableOn F (disjointed U i) :=
    (hf.continuousOn.integrableOn_compact hs).mono_set (hsub i)
  have hf := hi (F := fun a => φ a * g (x - a)) (hφ.mul (hg.comp (continuous_const (y := x) |>.sub continuous_id)))
  have hout (a) (ha : a ∉ tsupport φ) : φ a * g (x - a) = 0 := by simp [image_eq_zero_of_notMem_tsupport ha]
  unfold s at heq; unfold convolveAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← heq,
    integral_iUnion_fintype hmeas (disjoint_disjointed U) hf, integral_iUnion_fintype hmeas
    (disjoint_disjointed U) (fun i => (hi hφ i).norm), ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_mul_const, ← integral_sub (hf i) ((hi hφ i).mul_const _), ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi hφ i).norm.const_mul _)
  filter_upwards [ae_restrict_mem (hmeas i)] with a ha
  rw [← mul_sub, norm_mul, mul_comm (K * h)]
  refine mul_le_mul_of_nonneg_left ((hL _ _).trans ?_) (norm_nonneg _); rw [← dist_eq_norm, dist_sub_left]
  exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (disjointed_subset U i ha).2).le hK
section Tensors
variable {n : ℕ} {j₁ : (Fin 4 → ℝ) → ℝ}
private def prodBump (j₁ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) : PointTuple n → ℝ := fun w => ∏ i, rescaledBump j₁ ε 0 (w i)
private def prodBumpC (j₁ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) : PointTuple n → ℂ := fun w => ((prodBump j₁ ε w : ℝ) : ℂ)
private theorem tensorProd_rescaledBump (j₁ : (Fin 4 → ℝ) → ℝ) (ε : ℝ) (z x : PointTuple n) :
    tensorProd (fun i => rescaledBump j₁ ε (z i)) x = prodBump j₁ ε (x - z) := by
  simp [tensorProd, prodBump, rescaledBump]
private theorem smooth_prodBump (hj : BumpR4Data j₁) (ε : ℝ) : ContDiff ℝ ∞ (prodBump (n := n) j₁ ε) :=
  contDiff_prod fun i _ => (smooth_rescaledBump hj ε 0).comp (contDiff_apply ℝ _ i)
private theorem prodBump_nonneg (hj : BumpR4Data j₁) {ε : ℝ} (hε : 0 < ε) (w : PointTuple n) : 0 ≤ prodBump j₁ ε w :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (inv_nonneg.2 (pow_pos hε _).le) (hj.nonneg _)
private theorem support_prodBump (hj : BumpR4Data j₁) {ε : ℝ} (hε : 0 < ε) :
    Function.support (prodBump (n := n) j₁ ε) ⊆ Metric.ball 0 ε := by
  refine @fun w hw => mem_ball_zero_iff.mpr ((pi_norm_lt_iff hε).2 fun i => lt_of_not_ge fun hi => hw ?_)
  refine Finset.prod_eq_zero (Finset.mem_univ i) (rescaledBump_eq_zero hj hε ?_)
  rw [sub_zero]; exact hi.trans (SeparatedTuplesR4.norm_le_euclidNormVec _)
private theorem compactSupport_prodBump (hj : BumpR4Data j₁) {ε : ℝ} (hε : 0 < ε) : HasCompactSupport
    (prodBump (n := n) j₁ ε) := HasCompactSupport.intro (isCompact_closedBall (0 : PointTuple n) ε) fun _ hw =>
    not_ne_iff.mp fun h => hw (Metric.ball_subset_closedBall (support_prodBump hj hε h))
private theorem integral_prodBump (hj : BumpR4Data j₁) {ε : ℝ} (hε : 0 < ε) : ∫ w, prodBump (n := n) j₁ ε w = 1 := by
  unfold prodBump; rw [integral_fintype_prod_volume_eq_prod (fun _ => rescaledBump j₁ ε 0)]
  simp [integral_rescaledBump hj hε]
end Tensors
section Bounds
variable {n : ℕ}
private theorem uniform_deriv_bounds {g : PointTuple n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ α : MultiIdx4 n, idxOrder α ≤ p →
      ∀ a b, ‖iterDeriv (dirList α) g a - iterDeriv (dirList α) g b‖ ≤ C * ‖a - b‖ := by
  choose C hC using fun α : MultiIdx4 n =>
    ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
      (compactSupport_iterDeriv (dirList α) hg hc) (smooth_iterDeriv (dirList α) hg) (by simp)
  obtain ⟨M, hM⟩ := ((Elementary.finite_setOf_idxOrder_le n p).image (fun α => (C α : ℝ))).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun α hα a b => ?_⟩; rw [← dist_eq_norm, ← dist_eq_norm]
  exact ((hC α).dist_le_mul a b).trans (mul_le_mul_of_nonneg_right
    ((hM ⟨α, hα, rfl⟩).trans (le_max_left _ _)) dist_nonneg)
open Filter Topology Metric in
private theorem norm_convolveAt_sub_le {J : PointTuple n → ℝ} {D : PointTuple n → ℂ} {C ε : ℝ}
    (hε : 0 < ε) (hJ0 : ∀ w, 0 ≤ J w) (hJ1 : ∫ w, J w = 1) (hsupp : Function.support J ⊆ ball 0 ε)
    (hC : 0 ≤ C) (hDc : Continuous D) (hD : ∀ a b, ‖D a - D b‖ ≤ C * ‖a - b‖) (x : PointTuple n) :
    ‖convolveAt volume (fun w => (J w : ℂ)) D x - D x‖ ≤ C * ε := by
  have hconv : convolveAt volume (fun t => (J t : ℂ)) D x =
      (J ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D) x := by simp [convolveAt, convolution_def, Complex.real_smul]
  rw [hconv, ← dist_eq_norm]
  apply dist_convolution_le (mul_nonneg hC hε.le) hsupp hJ0 hJ1 hDc.aestronglyMeasurable
  intro y hy; rw [dist_eq_norm]
  exact (hD y x).trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hy).le) hC)
end Bounds
theorem tensorBumpApproximation_holds (n : ℕ) : TensorBumpApproximation n := fun φ hφ p ϵ hϵ => by
  obtain ⟨hsm, hcs, -⟩ := hφ; obtain ⟨C, hC0, hC⟩ := uniform_deriv_bounds hsm hcs p
  refine ⟨ϵ / (2 * (C + 1)), by positivity, fun j₁ hj₁ ε hε hε₁ => ?_⟩
  have hj := bumpR4Data_of hj₁
  have hJsm : ContDiff ℝ ∞ (prodBumpC (n := n) j₁ ε) := Complex.ofRealCLM.contDiff.comp (smooth_prodBump hj ε)
  have hJcs : HasCompactSupport (prodBumpC (n := n) j₁ ε) :=
    (compactSupport_prodBump hj hε).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  obtain ⟨K, hK0, hK⟩ := uniform_deriv_bounds hJsm hJcs p; let V := ∫ a in tsupport φ, ‖φ a‖
  have hV0 : 0 ≤ V := integral_nonneg fun _ => norm_nonneg _; let h := ϵ / (2 * (K * V + 1))
  have hh0 : 0 < h := by unfold h; positivity
  obtain ⟨m, z, c, hz, hquad⟩ := finite_quadrature hsm.continuous hcs.isCompact hK0 hh0
  refine ⟨m, z, c, hz, ?_⟩
  have hsumeq : tensorSum j₁ ε z c = fun x => ∑ i, c i • prodBumpC j₁ ε (x - z i) := funext fun x => by
    simp [tensorSum, prodBumpC, tensorProd_rescaledBump]
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_
  set L := dirList α with hL
  have hshift (i) : ContDiff ℝ ∞ fun x => prodBumpC j₁ ε (x - z i) := hJsm.comp (contDiff_id.sub contDiff_const)
  have hterms (i) : ContDiff ℝ ∞ fun x => c i • prodBumpC j₁ ε (x - z i) := (hshift i).const_smul _
  have hRsm : ContDiff ℝ ∞ (tensorSum j₁ ε z c) := hsumeq.symm ▸ ContDiff.sum fun i _ => hterms i
  set D := iterDeriv L (prodBumpC (n := n) j₁ ε) with hD
  have hDsm : ContDiff ℝ ∞ D := smooth_iterDeriv L hJsm
  have hR : iterDeriv L (tensorSum j₁ ε z c) x = ∑ i, c i * D (x - z i) := by
    rw [hsumeq, iterDeriv_sum Finset.univ L hterms]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterDeriv_const_smul L _ (hshift i)]; change c i • iterDeriv L (fun x => prodBumpC j₁ ε (x - z i)) x = _
    rw [iterDeriv_apply L (hshift i), iteratedFDeriv_comp_sub, hD, iterDeriv_apply L hJsm]; rfl
  rw [multiDeriv_eq_iterDeriv, ← hL, iterDeriv_sub L hsm hRsm, Pi.sub_apply, hR]
  have hlocφ : LocallyIntegrable φ (volume : Measure (PointTuple n)) := hsm.continuous.locallyIntegrable
  have hlocJ : LocallyIntegrable (prodBumpC (n := n) j₁ ε) (volume : Measure (PointTuple n)) :=
    hJsm.continuous.locallyIntegrable
  have hcomm : convolveAt volume φ (prodBumpC j₁ ε) = convolveAt volume (prodBumpC j₁ ε) φ :=
    convolution_symm (μ := volume) (f := φ) (f' := prodBumpC j₁ ε) (ContinuousLinearMap.mul ℝ ℂ)
      (ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => mul_comm b a)
  have hB : convolveAt volume (prodBumpC j₁ ε) (iterDeriv L φ) = convolveAt volume φ D := by
    rw [hD, ← iterDeriv_convolveAt volume L hlocJ hsm hcs, ← hcomm, iterDeriv_convolveAt volume L hlocφ hJsm hJcs]
  have hfirst : ‖convolveAt volume (prodBumpC j₁ ε) (iterDeriv L φ) x - iterDeriv L φ x‖ ≤ C * ε :=
    norm_convolveAt_sub_le (J := prodBump j₁ ε) hε (prodBump_nonneg hj hε)
      (integral_prodBump hj hε) (support_prodBump hj hε) hC0 (smooth_iterDeriv L hsm).continuous (hC α hα) x
  have hsecond := hquad D hDsm.continuous (hK α hα) x
  have hεC : C * ε ≤ ϵ / 2 := by nlinarith [(le_div_iff₀ (by positivity)).1 hε₁]
  have hhK : K * h * V ≤ ϵ / 2 := by
    have hh2 : h ≤ ϵ / (2 * (K * V + 1)) := le_rfl
    nlinarith [(le_div_iff₀ (by positivity)).1 hh2, mul_nonneg hK0 hV0]
  rw [hB, norm_sub_rev] at hfirst
  exact (norm_sub_le_norm_sub_add_norm_sub _ (convolveAt volume φ D x) _).trans
    ((add_le_add (hfirst.trans hεC) (hsecond.trans hhK)).trans_eq (add_halves ϵ))
theorem rescaledBump_props {j₁ : (Fin 4 → ℝ) → ℝ} (hj₁ : IsStandardBumpR4 j₁)
    {ε : ℝ} (hε : 0 < ε) (v : Fin 4 → ℝ) : rescaledBump j₁ ε v ∈ smoothCompactSupp Set.univ ∧
    tsupport (rescaledBump j₁ ε v) ⊆ {u | TorusMetric.euclidNormVec (u - v) ≤ ε} := by
  have hj := bumpR4Data_of hj₁
  exact ⟨⟨smooth_rescaledBump hj ε v, compactSupport_rescaledBump hj hε v, Set.subset_univ _⟩,
    tsupport_rescaledBump_subset hj hε v⟩
end YangMills.Construction.TestSpaces.BumpApprox
