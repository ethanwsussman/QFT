import YangMills.Lattice.Analysis.FiniteProductEstimates
import YangMills.Foundations.Analysis.ExponentialCompositionBounds
import YangMills.Foundations.Analysis.RealAEBounds
import YangMills.Foundations.Analysis.CoordinateNormBalls
import YangMills.Polymers.Frames.ConvexLawsOnBalls
section
open MeasureTheory
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι]
theorem integrable_bounded_mul_supported {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (hS : MeasurableSet S) {w g : Ω → ℝ} (hw : Integrable w μ)
    (h0 : ∀ x ∉ S, w x = 0) (hg : AEStronglyMeasurable g (μ.restrict S))
    {D : ℝ} (hb : ∀ x ∈ S, |g x| ≤ D) : Integrable (fun x => g x * w x) μ := by
  have hr : IntegrableOn (fun x => g x * w x) S μ :=
    hw.integrableOn.bdd_mul hg (ae_restrict_of_forall_mem hS fun x hx => by
      simpa only [Real.norm_eq_abs] using hb x hx)
  exact hr.integrable_of_forall_notMem_eq_zero fun x hx => by rw [h0 x hx, mul_zero]

end YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ}
def gibbsMean (μ : Measure Ω) (A H : Ω → ℝ) : ℝ := (∫ ω, H ω * Real.exp (- A ω) ∂μ) / ∫ ω, Real.exp (- A ω) ∂μ
structure IsDominatedSmoothFamily (μ : Measure Ω) (n : ℕ) (B : Set (Fin k → ℝ)) (K : ℝ)
    (G : (Fin k → ℝ) → Ω → ℝ) : Prop where
  aestronglyMeasurable : ∀ τ ∈ B, AEStronglyMeasurable (G τ) μ
  contDiffOn : ∀ᵐ ω ∂μ, ContDiffOn ℝ n (fun τ => G τ ω) B
  norm_iteratedFDeriv_le : ∀ᵐ ω ∂μ, ∀ j, j ≤ n → ∀ τ ∈ B, ‖iteratedFDeriv ℝ j (fun τ => G τ ω) τ‖ ≤ K
def paramIteratedDeriv {j : ℕ} (G : (Fin k → ℝ) → Ω → ℝ) (v : Fin j → Fin k → ℝ) : (Fin k → ℝ) → Ω → ℝ :=
  fun τ ω => iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v

theorem abs_intervalIntegral_sub_le (M M' : ℝ → ℝ) (B : ℝ) (hM : IntervalIntegrable M volume 0 1)
    (hM' : IntervalIntegrable M' volume 0 1) (h : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → |M θ - M' θ| ≤ B) :
    |(∫ θ in (0 : ℝ)..1, M θ) - ∫ θ in (0 : ℝ)..1, M' θ| ≤ B := by
  rw [← intervalIntegral.integral_sub hM hM']
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := fun θ => M θ - M' θ) (fun θ hθ => by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      exact h θ hθ.1.le hθ.2)
  simpa using this
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.TiltedMeans
variable {Ω : Type} [MeasurableSpace Ω]
def tiltedMean (ν μ : Measure Ω) (A f : Ω → ℝ) : ℝ := (∫ ω, f ω * Real.exp (- A ω) ∂ν) / ∫ ω, Real.exp (- A ω) ∂μ
end YangMills.Construction.TiltedMeans
end
end
open MeasureTheory Filter Topology Set
namespace YangMills.Construction.ColdStepAtMirrorFrames.GibbsMeanDerivatives
variable {Ω : Type} [MeasurableSpace Ω] {k : ℕ}
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem aestronglyMeasurable_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure Ω) {B : Set E}
    (hB : IsOpen B) (G : E → Ω → F) (hm : ∀ τ ∈ B, AEStronglyMeasurable (G τ) μ) {τ : E} (hτ : τ ∈ B) (hd : ∀ᵐ ω ∂μ,
    DifferentiableAt ℝ (fun τ' => G τ' ω) τ) : AEStronglyMeasurable (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ) μ := by
  have dir (e : E) : AEStronglyMeasurable (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ e) μ := by
    classical
    have ht : Tendsto (fun t : ℝ => τ + t • e) (𝓝[≠] 0) (𝓝 τ) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h.smul_const e).const_add τ
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℝ))
      (f := fun t ω => if τ + t • e ∈ B then t⁻¹ • (G (τ + t • e) ω - G τ ω) else 0) ?_ ?_
    · intro t; by_cases h : τ + t • e ∈ B
      · simp only [if_pos h]; exact ((hm _ h).sub (hm τ hτ)).const_smul _
      · simp only [if_neg h]; exact aestronglyMeasurable_const
    · filter_upwards [hd] with ω hω
      refine (hω.hasFDerivAt.hasLineDerivAt e).tendsto_slope_zero.congr' ?_
      filter_upwards [ht.eventually (hB.mem_nhds hτ)] with t h using (if_pos h).symm
  let b := Module.finBasis ℝ E
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  have rep (L : E →L[ℝ] F) : L = ∑ i, (c i).smulRight (L (b i)) := by
    ext x
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [_root_.sum_apply]; exact Finset.sum_congr rfl fun i _ => map_smul L (b.repr x i) (b i)
  rw [show (fun ω => fderiv ℝ (fun τ' => G τ' ω) τ) =
      fun ω => ∑ i, (c i).smulRight (fderiv ℝ (fun τ' => G τ' ω) τ (b i)) from funext fun _ => rep _]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (c i)).continuous.comp_aestronglyMeasurable (dir (b i))
theorem contDiffOn_integral_of_integrable_bound (μ : Measure Ω)
    {B : Set E} (hB : IsOpen B) (K : Ω → ℝ) (hK : Integrable K μ) (n : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : E → Ω → F),
      (∀ τ ∈ B, AEStronglyMeasurable (G τ) μ) → (∀ᵐ ω ∂μ, ContDiffOn ℝ n (fun τ => G τ ω) B) →
      (∀ᵐ ω ∂μ, ∀ j, j ≤ n → ∀ τ ∈ B, ‖iteratedFDeriv ℝ j (fun τ => G τ ω) τ‖ ≤ K ω) →
      ContDiffOn ℝ n (fun τ => ∫ ω, G τ ω ∂μ) B ∧
      ∀ τ ∈ B, ∀ j, j ≤ n → ∀ v : Fin j → E, Integrable (fun ω => iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v) μ ∧
        iteratedFDeriv ℝ j (fun τ => ∫ ω, G τ ω ∂μ) τ v = ∫ ω, iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ v ∂μ := by
  intro F _ _ _ G hm hs hb; let p := fun τ ω => ftaylorSeries ℝ (fun τ' => G τ' ω) τ
  have ht : ∀ᵐ ω ∂μ, HasFTaylorSeriesUpToOn n (G · ω) (p · ω) B := by
    filter_upwards [hs] with ω hω
    exact (hω.ftaylorSeriesWithin hB.uniqueDiffOn).congr_series fun j _ τ hτ => iteratedFDerivWithin_of_isOpen j hB hτ
  -- Only measurability needs induction. Mathlib integrates all Taylor
  -- coefficients at once, with the same bound at every order.
  have hmeas (j : ℕ) (hj : j ≤ n) (τ) (hτ : τ ∈ B) : AEStronglyMeasurable (p τ · j) μ := by
    induction j generalizing τ with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable (hm τ hτ)
    | succ j ih =>
      have hd := aestronglyMeasurable_fderiv μ hB (fun x ω => p x ω j) (ih (by omega)) hτ (by
        filter_upwards [ht] with ω hω
        exact ((hω.fderivWithin j (by exact_mod_cast Nat.lt_of_succ_le hj) τ hτ).hasFDerivAt
          (hB.mem_nhds hτ)).differentiableAt)
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.continuous.comp_aestronglyMeasurable hd
  have hi := hasFTaylorSeriesUpToOn_integral_of_le_bound (p := p) (F := G) (bound := fun _ => K) hB
    (fun τ hτ j hj => hmeas j (by exact_mod_cast hj) τ hτ)
    (hb.mono fun ω hω τ hτ j hj => hω j (by exact_mod_cast hj) τ hτ) (fun _ _ => hK) ht
  refine ⟨by simpa using (hi.of_le (show ((n : ℕ∞) : WithTop ℕ∞) ≤ n by simp)).contDiffOn, @fun τ hτ j hj v => ?_⟩
  have hint : Integrable (p τ · j) μ := hK.mono' (hmeas j hj τ hτ) (hb.mono fun ω hω => hω j hj τ hτ)
  refine ⟨(ContinuousMultilinearMap.apply ℝ _ F v).integrable_comp hint, ?_⟩
  have he := hi.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by exact_mod_cast hj) hB.uniqueDiffOn hτ
  rw [iteratedFDerivWithin_of_isOpen j hB hτ] at he
  rw [← he]; exact ContinuousMultilinearMap.integral_apply hint v
end
variable {μ : Measure Ω} {B : Set (Fin k → ℝ)}
-- Dominated
theorem dominated_mul (hB : IsOpen B) {G₁ G₂ : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K₁ K₂ : ℝ}
    (hK₁ : IsDominatedSmoothFamily μ n B K₁ G₁) (hK₂ : IsDominatedSmoothFamily μ n B K₂ G₂) :
    ∃ K, IsDominatedSmoothFamily μ n B K (fun τ ω => G₁ τ ω * G₂ τ ω) := by
  refine ⟨(2 : ℝ) ^ n * (|K₁| * |K₂|),
    fun τ hτ => (hK₁.aestronglyMeasurable τ hτ).mul (hK₂.aestronglyMeasurable τ hτ), ?_, ?_⟩
  · filter_upwards [hK₁.contDiffOn, hK₂.contDiffOn] with ω a b using a.mul b
  · filter_upwards [hK₁.contDiffOn, hK₂.contDiffOn, hK₁.norm_iteratedFDeriv_le,
      hK₂.norm_iteratedFDeriv_le] with ω a b c d j hj τ hτ
    have h := FiniteProductEstimates.iteratedFDerivWithin_mul_le_pow_add a b hB.uniqueDiffOn hτ
      (n := j) (by exact_mod_cast hj) (p := 1) (q := 1) (F := |K₁|) (G := |K₂|)
      (fun i hi => by simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen i hB hτ] using
        (c i (hi.trans hj) τ hτ).trans (le_abs_self K₁))
      (fun i hi => by simpa only [one_pow, one_mul, iteratedFDerivWithin_of_isOpen i hB hτ] using
        (d i (hi.trans hj) τ hτ).trans (le_abs_self K₂))
    rw [iteratedFDerivWithin_of_isOpen j hB hτ, one_add_one_eq_two] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
theorem dominated_exp_neg (hB : IsOpen B) {A : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K : ℝ}
    (hK : IsDominatedSmoothFamily μ n B K A) :
    ∃ M, IsDominatedSmoothFamily μ n B M (fun τ ω => Real.exp (- A τ ω)) := by
  set D : ℝ := max 1 K with hD
  refine ⟨(n.factorial : ℝ) * Real.exp K * D ^ n + ∑ j ∈ Finset.range (n + 1),
      (j.factorial : ℝ) * Real.exp K * D ^ j, ?_, ?_, ?_⟩
  · exact @fun τ hτ => Real.continuous_exp.comp_aestronglyMeasurable (hK.aestronglyMeasurable τ hτ).neg
  · exact Filter.Eventually.mono hK.contDiffOn fun ω a => a.neg.exp
  · filter_upwards [hK.contDiffOn, hK.norm_iteratedFDeriv_le] with ω a b j hj τ hτ
    have h0 : |A τ ω| ≤ K := by simpa [norm_iteratedFDeriv_zero] using b 0 (by omega) τ hτ
    have hDeriv (i) (hi : 1 ≤ i) (hij : i ≤ j) : ‖iteratedFDeriv ℝ i (fun t => - A t ω) τ‖ ≤ D ^ i := by
      have he : iteratedFDeriv ℝ i (fun t => - A t ω) τ = - iteratedFDeriv ℝ i (fun t => A t ω) τ :=
        iteratedFDeriv_neg_apply (𝕜 := ℝ) (f := fun t => A t ω)
      rw [he, norm_neg]
      exact ((b i (hij.trans hj) τ hτ).trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left 1 K) (by omega))
    have hle := ExponentialCompositionBounds.norm_iteratedFDeriv_exp_comp_le hB a.neg
      (by exact_mod_cast hj) hτ (Real.exp_le_exp.2 ((neg_le_abs _).trans h0)) hDeriv
    have hnn (i) : 0 ≤ (i.factorial : ℝ) * Real.exp K * D ^ i := by positivity
    refine hle.trans (le_trans ?_ (le_add_of_nonneg_left (hnn n)))
    exact Finset.single_le_sum (f := fun j => (j.factorial : ℝ) * Real.exp K * D ^ j) (a := j)
      (fun i _ => hnn i) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
-- Means
theorem memLp_top_paramIteratedDeriv [IsFiniteMeasure μ] (hB : IsOpen B) {G : (Fin k → ℝ) → Ω → ℝ} {n : ℕ} {K : ℝ}
    (hG : IsDominatedSmoothFamily μ n B K G) {τ : Fin k → ℝ} (hτ : τ ∈ B) {j : ℕ} (hj : j ≤ n)
    (v : Fin j → Fin k → ℝ) : MemLp (paramIteratedDeriv G v τ) ⊤ μ := by
  obtain ⟨_, f⟩ := contDiffOn_integral_of_integrable_bound μ hB (fun _ => K) (integrable_const K) n ℝ G
    hG.aestronglyMeasurable hG.contDiffOn hG.norm_iteratedFDeriv_le
  refine memLp_top_of_bound (f τ hτ j hj v).1.aestronglyMeasurable (K * ∏ l, ‖v l‖) ?_
  filter_upwards [hG.norm_iteratedFDeriv_le] with ω a
  refine ((iteratedFDeriv ℝ j (fun τ' => G τ' ω) τ).le_opNorm v).trans ?_
  exact mul_le_mul_of_nonneg_right (a j hj τ hτ) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
end YangMills.Construction.ColdStepAtMirrorFrames.GibbsMeanDerivatives
