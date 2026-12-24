import Mathlib

open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.ConditionalLawAfterADraw

variable {A D : Type*} {mA : MeasurableSpace A} {mD : MeasurableSpace D} {μ : Measure A} {ρ : Measure D} [SFinite ρ]

theorem measurePreserving_fst {w : A × D → ℝ} (hw : Measurable w) (hn : ∀ a, ∫⁻ d, ENNReal.ofReal (w (a, d)) ∂ρ = 1) :
    MeasurePreserving (Prod.fst : A × D → A) ((μ.prod ρ).withDensity fun u => ENNReal.ofReal (w u)) μ := by
  refine ⟨measurable_fst, ?_⟩; ext B hB
  have hm : MeasurableSet ((Prod.fst : A × D → A) ⁻¹' B) := measurable_fst hB
  have h (a : A) : (∫⁻ d, ((Prod.fst : A × D → A) ⁻¹' B).indicator
      (fun u => ENNReal.ofReal (w u)) (a, d) ∂ρ) = B.indicator 1 a := by
    by_cases ha : a ∈ B <;> simp [Set.indicator, Set.mem_preimage, ha, hn]
  rw [Measure.map_apply measurable_fst hB, withDensity_apply _ hm, ← lintegral_indicator hm,
    lintegral_prod _ (hw.ennreal_ofReal.indicator hm).aemeasurable]
  simp_rw [h]; exact lintegral_indicator_one hB

private theorem weighted_integral_prod {μ₀ : Measure A} [SFinite μ₀] {ρ₀ : Measure D} [SFinite ρ₀]
    {w : A × D → ℝ} (hw : Measurable w) (hnn : ∀ u, 0 ≤ w u) {g : A × D → ℝ}
    (hg : Integrable g ((μ₀.prod ρ₀).withDensity fun u => ENNReal.ofReal (w u))) :
    Integrable (fun a => ∫ d, w (a, d) * g (a, d) ∂ρ₀) μ₀ ∧
    ∫ u, g u ∂((μ₀.prod ρ₀).withDensity fun u => ENNReal.ofReal (w u)) = ∫ a, ∫ d, w (a, d) * g (a, d) ∂ρ₀ ∂μ₀ := by
  have ht : ∀ᵐ u ∂μ₀.prod ρ₀, ENNReal.ofReal (w u) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal ht] at hg
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal ht]
  simp only [ENNReal.toReal_ofReal (hnn _), smul_eq_mul] at hg ⊢
  exact ⟨hg.integral_prod_left, MeasureTheory.integral_prod _ hg⟩

theorem integral_prod {μ₀ : Measure A} [SFinite μ₀] {ρ₀ : Measure D} [SFinite ρ₀]
    {w : A × D → ℝ} (hw : Measurable w) (hnn : ∀ u, 0 ≤ w u) {g : A × D → ℝ} (hg : Integrable g
    ((μ₀.prod ρ₀).withDensity fun u => ENNReal.ofReal (w u))) : ∫ u, g u ∂((μ₀.prod ρ₀).withDensity fun u =>
    ENNReal.ofReal (w u)) = ∫ a, ∫ d, w (a, d) * g (a, d) ∂ρ₀ ∂μ₀ := (weighted_integral_prod hw hnn hg).2

/-- Under a coarser observation one may replace the old observable by its conditional mean given the state, even in a product with a bounded function of the state and the draw. -/
theorem condExp_mul_observation {Q Q' : Type*} [MeasurableSpace Q] [MeasurableSpace Q']
    [IsProbabilityMeasure μ] (τ : A → Q) (hτ : Measurable τ) {w : Q × D → ℝ} (hw : Measurable w)
    (h0 : ∀ p, 0 ≤ w p) (h1 : ∀ q, ∫⁻ d, ENNReal.ofReal (w (q, d)) ∂ρ = 1) {Ξ : Q × D → Q'} (hΞ : Measurable Ξ)
    {f : A → ℝ} (hfi : Integrable f μ) {g : Q × D → ℝ} (hg : Measurable g) {C : ℝ} (hgC : ∀ p, |g p| ≤ C) :
    ((μ.prod ρ).withDensity fun u => ENNReal.ofReal (w (τ u.1, u.2)))[fun u : A × D => f u.1 * g (τ u.1, u.2) |
        MeasurableSpace.comap (fun u : A × D => Ξ (τ u.1, u.2)) inferInstance] =ᵐ[(μ.prod ρ).withDensity fun u => ENNReal.ofReal (w (τ u.1, u.2))]
      ((μ.prod ρ).withDensity fun u => ENNReal.ofReal (w (τ u.1, u.2)))[fun u : A × D => (μ[f | MeasurableSpace.comap τ inferInstance]) u.1 * g (τ u.1, u.2) |
        MeasurableSpace.comap (fun u : A × D => Ξ (τ u.1, u.2)) inferInstance] := by
  let P := (μ.prod ρ).withDensity (fun u : A × D => ENNReal.ofReal (w (τ u.1, u.2)))
  let π := fun u : A × D => (τ u.1, u.2)
  have hπ : Measurable π := (hτ.comp measurable_fst).prodMk measurable_snd
  have hW : Measurable (w ∘ π) := hw.comp hπ
  have hn (a : A) : ∫⁻ d, ENNReal.ofReal (w (π (a, d))) ∂ρ = 1 := h1 (τ a)
  have hfst := measurePreserving_fst (μ := μ) hW hn
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hfst.aemeasurable).mp
    (hfst.map_eq.symm ▸ inferInstanceAs (IsProbabilityMeasure μ))
  have hint {F : A → ℝ} (hF : Integrable F μ) : Integrable (fun u : A × D => F u.1 * g (π u)) P :=
    (hfst.integrable_comp_of_integrable hF).mul_bdd (hg.comp hπ).aestronglyMeasurable (.of_forall fun u => hgC (π u))
  let M := MeasurableSpace.comap τ inferInstance
  have hcond : Integrable (μ[f | M]) μ := integrable_condExp
  have hM := (hΞ.comp hπ).comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hM (hint hcond)
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  rintro S ⟨B, hB, rfl⟩ _; refine (setIntegral_condExp hM (hint hfi) ⟨B, hB, rfl⟩).trans ?_
  -- Average the indicated observation over the draw before conditioning on the state.
  let k := fun q : Q => ∫ d, w (q, d) * (Ξ ⁻¹' B).indicator g (q, d) ∂ρ
  have hk : StronglyMeasurable[M] (k ∘ τ) :=
    (hw.mul (hg.indicator (hΞ hB))).stronglyMeasurable.integral_prod_right'.comp_measurable (comap_measurable τ)
  have he {F : A → ℝ} (hF : Integrable F μ) : Integrable (F * (k ∘ τ)) μ ∧
      (∫ u in (Ξ ∘ π) ⁻¹' B, F u.1 * g (π u) ∂P) = ∫ a, (F * (k ∘ τ)) a ∂μ := by
    have hs := (hΞ.comp hπ) hB
    have hwgt := weighted_integral_prod hW (fun u => h0 (π u)) ((hint hF).indicator hs)
    rw [← integral_indicator hs]
    have hfun (a : A) (d : D) : (w ∘ π) (a, d) * ((Ξ ∘ π) ⁻¹' B).indicator (fun u => F u.1 * g (π u)) (a, d) =
        F a * (w (τ a, d) * (Ξ ⁻¹' B).indicator g (τ a, d)) := by
      rw [Set.indicator_mul_right, mul_left_comm]; rfl
    simp_rw [hfun, integral_const_mul] at hwgt; exact hwgt
  obtain ⟨hi, heq⟩ := he hfi; refine heq.trans (Eq.trans ?_ (he hcond).2.symm)
  rw [← integral_condExp hτ.comap_le (f := f * (k ∘ τ))]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hk hi hfi)

end YangMills.Construction.ConditionalLawAfterADraw
