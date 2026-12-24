import YangMills.Response.Observables.ResponseOfAStepIsBorelProof
open MeasureTheory
namespace YangMills.Construction.TorusLumps
open BlockAverages LumpContours TorusFields
namespace KernelImageDensity
variable {n : ℕ} [NeZero n]
theorem kernelImage_eq_integral (ℓ : StepParameters) (x : ℝ) (D : TorusFunctional) (V : TorusField n) :
    kernelImage ℓ x D n V = ∫ W : TorusField (n * ℓ.side), D (n * ℓ.side) W *
      averagedKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
        (readAtLevel (stepBlockFrame ℓ.side n) 1 V) ∂(fieldHaar (n * ℓ.side)) := by simp [kernelImage, NeZero.ne n]
theorem kernelImage_eq_of_carried (ℓ : StepParameters) (x : ℝ) (D : TorusFunctional) (hD : Measurable (D (n * ℓ.side)))
    (hB : Measurable fun p : TorusField (n * ℓ.side) × TorusField n =>
      averagedKernel ℓ x (fineLevelField ℓ n p.1) (coarseLevelField ℓ n p.2))
    (Ψ : TorusField (n * ℓ.side) → TorusField (n * ℓ.side))
    (hΨ : MeasurePreserving Ψ (fieldHaar (n * ℓ.side)) (fieldHaar (n * ℓ.side)))
    (hinv : ∀ W, D (n * ℓ.side) (Ψ W) = D (n * ℓ.side) W) (V V' : TorusField n)
    (hk : ∀ W, averagedKernel ℓ x (fineLevelField ℓ n (Ψ W)) (coarseLevelField ℓ n V') =
      averagedKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V)) :
    kernelImage ℓ x D n V' = kernelImage ℓ x D n V := by
  rw [kernelImage_eq_integral, kernelImage_eq_integral]
  have he := integral_map (μ := fieldHaar (n * ℓ.side)) hΨ.measurable.aemeasurable
    (f := fun W => D (n * ℓ.side) W * averagedKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V'))
    (hD.mul (hB.comp (measurable_prodMk_right (y := V')))).aestronglyMeasurable
  rw [hΨ.map_eq] at he
  exact he.trans (integral_congr_ae (Filter.Eventually.of_forall fun W => (congrArg₂ (· * ·) (hinv W) (hk W))))
end KernelImageDensity
open KernelImageDensity in
theorem kernelImageIsDensity_holds (hB : BondKernelBorel)
    (hT : ExpansionBasicBounds) (hH : FieldHaar.HaarInvariantUnderSymmetries)
    (hG : KernelGaugeInvariance) (hI : IsometriesPreserveAveragedKernel) : KernelImageIsDensity := by
  intro ℓ hadm t x D hx hr hrow n _ hn; have hLpos : 0 < ℓ.side := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨hD, f, hc, Λ, Dq, Φ, φ, hh⟩ := hrow
  obtain ⟨hDm, hDn, hDg, hDi⟩ := hD (n * ℓ.side) (hn.trans (Nat.le_mul_of_pos_right _ hLpos))
  have hBk := hB.average ℓ x n; have hjoint := (hDm.comp measurable_fst).mul hBk
  obtain ⟨C, hC⟩ := (WeightedResponses.stepTransitionDensityBounds_of_bondKernel hB ℓ x n).2
  have hkernel (W : TorusField (n * ℓ.side)) (V : TorusField n) :
      let K := averagedKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
        (readAtLevel (stepBlockFrame ℓ.side n) 1 V)
      0 ≤ K ∧ K ≤ ∑ _ : StepCosts.BaseChoice ℓ.side n, C := by
    dsimp only; rw [WeightedResponses.averagedKernel_eq_sum_transition]
    exact ⟨Finset.sum_nonneg fun b _ => (hC W b V).1, Finset.sum_le_sum fun b _ => (hC W b V).2⟩
  have hbound := (hT ℓ t x D f Λ Dq Φ φ hadm hadm.E_ge hx hr hc hh).2.2 (n * ℓ.side)
    ⟨Dvd.intro_left _ rfl, by rw [mul_comm]; exact Nat.mul_le_mul_right _ hn⟩
  refine ⟨fun V => ?_, ?_, fun V => ?_, fun g V => ?_, fun g V V' hV => ?_⟩
  · refine Integrable.of_bound
      (f := fun W => D (n * ℓ.side) W * averagedKernel ℓ x (fineLevelField ℓ n W) (coarseLevelField ℓ n V))
      (hjoint.comp (measurable_prodMk_right (y := V))).aestronglyMeasurable
      ((D (n * ℓ.side) (trivialField (n * ℓ.side)) * 2 ^ Fintype.card (TorusSite (n * ℓ.side)) *
        Real.exp (2 * ℓ.E * Fintype.card (TorusSite (n * ℓ.side)))) * (∑ _ : StepCosts.BaseChoice ℓ.side n, C))
      (Filter.Eventually.of_forall fun W => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hDn W) (hkernel W V).1)]
    exact mul_le_mul (hbound W) (hkernel W V).2 (hkernel W V).1 ((hDn W).trans (hbound W))
  · rw [funext (kernelImage_eq_integral (n := n) ℓ x D)]
    exact (hjoint.stronglyMeasurable.integral_prod_left' (μ := fieldHaar (n * ℓ.side))).measurable
  · rw [kernelImage_eq_integral]; exact integral_nonneg fun W => mul_nonneg (hDn W) (hkernel W V).1
  · let γ := blockConstantGauge ℓ.side g
    exact kernelImage_eq_of_carried ℓ x D hDm hBk (TorusFields.gaugeTransform γ)
      ((hH (n * ℓ.side)).1 γ) (hDg γ) V (TorusFields.gaugeTransform g V) (fun W => ((hG ℓ hadm n g W V).2.2 x).2)
  · obtain ⟨Ψ, hΨ, hc'⟩ := (hH (n * ℓ.side)).2 (g.scaledLift ℓ.side)
    exact kernelImage_eq_of_carried ℓ x D hDm hBk Ψ hΨ (fun W => hDi _ W _ (hc' W)) V V'
      (fun W => hI ℓ hadm x n hn g W (Ψ W) V V' (hc' W) hV)
end YangMills.Construction.TorusLumps
