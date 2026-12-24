import YangMills.Response.Bounds.SeparatedMomentBounds
import YangMills.Response.Bounds.SizeOfAnObservableOnABall
open MeasureTheory YangMills.Construction.TestFunctions
namespace YangMills.Construction.SeparatedMoments
open YangMills.Construction.InfiniteLattice (AmbientSpace smearedEnergy)
private theorem abs_integral_centredProduct_le {Ω ι : Type*} [MeasurableSpace Ω] (μ ρ : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (J : Finset ι) (X : ι → Ω → ℝ) (B : ι → ℝ)
    (hB : ∀ i ∈ J, ∀ U, |X i U| ≤ B i) : |∫ U, ∏ i ∈ J, (X i U - ∫ V, X i V ∂ρ) ∂μ| ≤ ∏ i ∈ J, 2 * B i := by
  have hmean (i) (hi : i ∈ J) : |∫ V, X i V ∂ρ| ≤ B i := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ρ) (f := X i) (C := B i) (ae_of_all _ (hB i hi))
  have hprod : ∀ᵐ U ∂μ, ‖∏ i ∈ J, (X i U - ∫ V, X i V ∂ρ)‖ ≤ ∏ i ∈ J, 2 * B i := by
    refine Filter.Eventually.of_forall fun U => ?_; rw [Real.norm_eq_abs, Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_
    rw [two_mul]; exact (abs_sub _ _).trans (add_le_add (hB i hi U) (hmean i hi))
  simpa [Real.norm_eq_abs] using (norm_integral_le_of_norm_le_const hprod)
private theorem two_mul_observableSize_le_coarseConstant (L : ℕ) (hL : 1 ≤ L) (a R d l : ℝ) (n : ℕ)
    (ha : 0 < a) (hR : 0 < R) (hd : 0 < d) (hd1 : d ≤ 1) (hn : 1 ≤ n) (hl : IsMaximalScalePower L d l)
    (hla : l / a < max (2 ^ 6 * (n : ℝ)) ((L : ℝ) ^ 2)) (s : ℝ) (hs : 0 ≤ s) :
    2 * (12 * (2 * R / a + 1) ^ 4 * s) ≤ coarseConstant L R n d * s := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLsq : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hLcu : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have h1 : l / a < 2 ^ 6 * (n : ℝ) * (L : ℝ) ^ 2 := lt_of_lt_of_le hla (max_le (by nlinarith) (by nlinarith))
  have h3 := mul_lt_mul_of_pos_left ((div_lt_iff₀ ha).mp h1) (zero_lt_one.trans_le hL1)
  set t : ℝ := (n : ℝ) / d with ht
  have ht1 : 1 ≤ t := (one_le_div hd).mpr (hd1.trans hn2)
  have h5 : 1 / a ≤ 2 ^ 9 * (L : ℝ) ^ 3 * t := by
    rw [ht, div_le_iff₀ ha, ← mul_div_assoc, div_mul_eq_mul_div, one_le_div hd]; linarith only [hl.2.2, h3]
  set w : ℝ := 2 ^ 10 * (L : ℝ) ^ 3 * t with hw
  have hw1 : 1 ≤ w := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hLcu) ht1
  have h6 : 2 * R / a + 1 ≤ w * (1 + R) := by
    rw [show 2 * R / a = 2 * R * (1 / a) by ring, mul_add, mul_one, add_comm w]
    exact add_le_add ((mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * R)).trans_eq (by rw [hw]; ring)) hw1
  have h8 := pow_le_pow_left₀ (by positivity) h6 4
  have e3 : coarseConstant L R n d = 24 * (w * (1 + R)) ^ 4 := by rw [coarseConstant, hw, ← ht]; ring
  exact e3.symm ▸ (by nlinarith [mul_le_mul_of_nonneg_right h8 hs])
theorem coarseCaseMomentBound_of_smearedBound
    (hsize : AdmissibleConstants.SmearedObservableBound) : CoarseCaseMomentBound := by
  intro D M R d l n _ hR hd hd1 hn hl hla; have hL13 : 13 ≤ D.L := D.isAdmissible.2
  have hLpos : (0 : ℝ) < D.L := by exact_mod_cast (by omega : 0 < D.L)
  have ha : 0 < D.mesh := zpow_pos hLpos _
  have hnum := two_mul_observableSize_le_coarseConstant D.L (by omega) D.mesh R d l n ha hR hd hd1 hn hl hla
  have hsizeNonneg : (0 : ℝ) ≤ 12 * (2 * R / D.mesh + 1) ^ 4 := by positivity
  refine ⟨?_⟩
  · intro ν hν ρ hρ f hlip hball _ J _; have : IsProbabilityMeasure ν := hν.1.1
    have : IsProbabilityMeasure ρ := hρ.1.1
    refine le_trans (abs_integral_centredProduct_le ν ρ J (fun i U => smearedEnergy (f i) U)
      (fun i => 12 * (2 * R / D.mesh + 1) ^ 4 * uniformNorm (f i)) fun i _ => ?_) ?_
    · obtain ⟨x, hx⟩ := hball i
      exact hsize D.mesh R ha hR (f i)
        (AdmissibleConstants.isBoundedBorelCompactlySupported_of_lipschitz (hlip i) hR hx).2.1 (hball i)
    · refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · exact mul_nonneg (by norm_num) (mul_nonneg hsizeNonneg (TestFunctions.Seminorm.uniformNorm_nonneg _))
      · exact (hnum _ (TestFunctions.Seminorm.uniformNorm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold coarseConstant; positivity))
end YangMills.Construction.SeparatedMoments
