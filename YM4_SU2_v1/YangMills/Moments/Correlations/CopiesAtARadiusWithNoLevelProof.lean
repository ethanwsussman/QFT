import YangMills.Foundations.CountingLatticePoints
import YangMills.Polymers.Contours.TopFrameOfATorus
import YangMills.Moments.Correlations.CopiesAboutASiteProof
open scoped Quaternion Classical
open MeasureTheory
namespace YangMills.Construction.SmallTorusCopies
variable {m : ℕ}
open WeightedResponses.DoubledSites (doubledBarycentre_injective)
private noncomputable def reflectedBarycentre (M : ℕ) (k : Fin 4 → ℕ) (p : TorusFields.TorusPlaquette m) : Fin 4 → ℤ := fun μ =>
  ((-1 : ZMod (2 * m)) ^ k μ *
    (WeightedResponses.doubledBarycentre p μ - 2 * (M : ZMod (2 * m)) * (k μ : ZMod (2 * m)))).valMinAbs
private theorem card_support_le [NeZero m] {a₀ ρ : ℝ} (ha : 0 < a₀) (hρ : 0 < ρ) (M : ℕ) (k : Fin 4 → ℕ)
    (h : TestFunctions.EuclideanFourSpace → ℝ) (c : TestFunctions.EuclideanFourSpace)
    (hc : ∀ x, h x ≠ 0 → dist x c ≤ ρ) :
    ((((TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite m))).filter
        fun p => h (reflectedPoint a₀ M k p) ≠ 0).card : ℕ) : ℝ) ≤
      (4 * ρ / a₀ + 1) ^ 4 := by
  set S := (TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite m))).filter
    fun p => h (reflectedPoint a₀ M k p) ≠ 0 with hS
  have hinj : Set.InjOn (reflectedBarycentre M k) (S : Set (TorusFields.TorusPlaquette m)) := fun ⦃p⦄ hp ⦃q⦄ hq hpq => by
    have o : p.2.1 < p.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have o' : q.2.1 < q.2.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    refine doubledBarycentre_injective o o' (funext fun μ => ?_)
    have he := congrArg (fun z : ℤ => (z : ZMod (2 * m))) (congrFun hpq μ)
    simp only [reflectedBarycentre, ZMod.coe_valMinAbs] at he
    exact sub_left_inj.mp ((isUnit_neg_one.pow (k μ)).mul_left_cancel he)
  have hcard := (finite_ncard_le_of_lattice_box _ hinj (show 0 < a₀ / 2 by positivity) hρ.le
    (fun μ => c μ) (fun p hp μ => by
      have hd := hc _ (Finset.mem_filter.mp hp).2
      simpa only [Real.dist_eq] using! (PiLp.dist_apply_le (reflectedPoint a₀ M k p) c μ).trans hd)).2
  rwa [Set.ncard_coe_finset, show 2 * ρ / (a₀ / 2) = 4 * ρ / a₀ by ring] at hcard
private theorem abs_curvatureObservable_le [NeZero m] {H : ℝ} (hH : 0 ≤ H) (w : WeightedResponses.PlaquetteWeight m)
    (hw : ∀ p, |w p| ≤ H) (W : TorusFields.TorusField m) : |WeightedResponses.curvatureObservable w W| ≤
      (((TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite m))).filter
        fun p => w p ≠ 0).card : ℝ) * (2 * H) := by
  rw [WeightedResponses.curvatureObservable, ← Finset.sum_filter_of_ne
    (f := fun p => w p * WeightedResponses.plaquetteEnergyOf W p) (p := fun p => w p ≠ 0)
    (fun _ _ => left_ne_zero_of_mul), ← nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun p _ => ?_)
  have e0 : 0 ≤ WeightedResponses.plaquetteEnergyOf W p := TorusFields.plaquetteEnergy_nonneg _ _ _ _
  rw [abs_mul, abs_of_nonneg e0, mul_comm 2]
  exact mul_le_mul (hw p) (TorusFrame.plaquetteEnergy_le_two W p.1 p.2.1 p.2.2) e0 hH
theorem reflectedMeanWithoutLevel_holds : reflectedMeanWithoutLevelStatement := by
  intro β a₀ M _ l ρ H Λ h ha₀ hρ hs z; have hH : 0 ≤ H := (abs_nonneg _).trans (hs.abs_le 0)
  obtain ⟨c, hcb⟩ := hs.exists_ball; refine abs_reflectedProductMean_zero_le z fun k W => ?_
  have hcount := card_support_le (m := 2 * M) ha₀ hρ M (fun μ => (k μ : ℕ)) h c hcb
  have hobs := abs_curvatureObservable_le hH
    (reflectedWeight a₀ M (fun μ => (k μ : ℕ)) h : WeightedResponses.PlaquetteWeight (2 * M)) (fun p => hs.abs_le _) W
  have hq : (4 * ρ / a₀ + 1) ^ 4 ≤ 5 ^ 4 * (1 + (ρ / a₀) ^ 4) := by
    rw [mul_div_assoc]; rcases le_total (ρ / a₀) 1 with hq | hq
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 4 * (ρ / a₀) + 1 ≤ 5) 4).trans ?_
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · refine (pow_le_pow_left₀ (by positivity) (by linarith : 4 * (ρ / a₀) + 1 ≤ 5 * (ρ / a₀)) 4).trans ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine hobs.trans ((mul_le_mul_of_nonneg_right (hcount.trans hq) (by positivity : 0 ≤ 2 * H)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show H ≤ sourceNorm ρ H Λ from le_max_left _ _) (by positivity))
  exact le_of_eq (by ring)
end YangMills.Construction.SmallTorusCopies
