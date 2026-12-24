import YangMills.Polymers.Contours.DobrushinComparisonProof
namespace YangMills.Construction.Dobrushin
open MeasureTheory ProbabilityTheory
def PairConstraint.HasSmallExcess {I : Type} [Fintype I] [DecidableEq I] {S : I → Type} [∀ i, MeasurableSpace (S i)]
    (A : PairConstraint S) (m : ∀ i, Measure (S i)) (G : (∀ i, S i) → ℝ) (g : ∀ i, S i → ℝ) (e : I → ℝ) :
    Prop := ∀ i σ, A.IsAdmissible σ → ∫⁻ s in {A.vacant i}ᶜ, ENNReal.ofReal (g i s - 1) * A.weightDensity G
    (Function.update σ i s) ∂m i ≤ ENNReal.ofReal (e i) * A.weightDensity G (Function.update σ i (A.vacant i))
def MeanOfProductStatement : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → Type) [∀ i, MeasurableSpace
    (S i)] (A : PairConstraint S) (m : ∀ i, Measure (S i)) [∀ i, SigmaFinite (m i)] (G : (∀ i, S i) → ℝ)
    (z : I → ℝ) (_ : A.IsActivityBounded m G z) (g : ∀ i, S i → ℝ) (e : I → ℝ), (∀ i, Measurable (g i)) →
    (∀ i s, 1 ≤ g i s) → (∀ i, g i (A.vacant i) = 1) → (∀ i, 0 ≤ e i) → A.HasSmallExcess m G g e →
    ∫⁻ σ, ∏ i, ENNReal.ofReal (g i (σ i)) ∂(A.gibbsLaw m G) ≤ ENNReal.ofReal (∏ i, (1 + e i))

theorem meanOfProduct_holds : MeanOfProductStatement := by
  intro I _ _ S _ A m _ G z h g e hg hg1 hga he hs
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => add_nonneg zero_le_one (he i)]
  refine gibbs_product_spin_bound h (fun i v => ENNReal.ofReal (g i v)) (fun i => (hg i).ennreal_ofReal)
    (fun i => ENNReal.ofReal (1 + e i)) ?_ Finset.univ
  intro i σ hσ
  have hv := single_site_occupied_bound h i hσ (fun v => ENNReal.ofReal (g i v - 1))
    ((hg i).sub measurable_const).ennreal_ofReal (by simp [hga]) _ (hs i σ hσ)
  have heq (v) : ENNReal.ofReal (g i v) = 1 + ENNReal.ofReal (g i v - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr (hg1 i v)), ← add_sub_assoc, add_sub_cancel_left]
  have := isProbabilityMeasure_singleSiteLaw h i σ; simp_rw [heq]
  rw [lintegral_add_left measurable_const, ENNReal.ofReal_add zero_le_one (he i), ENNReal.ofReal_one]
  simpa only [lintegral_const, measure_univ, mul_one] using add_le_add_right hv 1
end YangMills.Construction.Dobrushin
