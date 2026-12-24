import Mathlib

open MeasureTheory Set
namespace YangMills.Construction.FiniteCellQuadrature

theorem round_eq_iff {a : ℝ} (ha : 0 < a) (u : ℝ) (n : ℤ) :
    ⌊u / a + 1 / 2⌋ = n ↔ u ∈ Ico ((n : ℝ) * a - a / 2) ((n : ℝ) * a + a / 2) := by
  rw [Int.floor_eq_iff, mem_Ico, ← sub_le_iff_le_add, ← lt_sub_iff_add_lt, le_div_iff₀ ha, div_lt_iff₀ ha]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Sum the error of constant approximations on disjoint cells of equal mass
covering the support of an integrable function. -/
theorem abs_sum_sub_integral_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ} (hF : Integrable F μ) (s : Finset ι) (cell : ι → Set X) (g : ι → ℝ)
    {m δ : ℝ} (hm : 0 ≤ m) (hcell : ∀ i, MeasurableSet (cell i)) (hvol : ∀ i, μ (cell i) = ENNReal.ofReal m)
    (hd : Set.Pairwise (s : Set ι) (Function.onFun Disjoint cell)) (hs : ∀ x, F x ≠ 0 → x ∈ ⋃ i ∈ s, cell i)
    (hg : ∀ i ∈ s, ∀ x ∈ cell i, |g i - F x| ≤ δ) : |m * ∑ i ∈ s, g i - ∫ x, F x ∂μ| ≤ δ * m * s.card := by
  have hI : ∫ x, F x ∂μ = ∑ i ∈ s, ∫ x in cell i, F x ∂μ := by
    rw [← integral_biUnion_finset s (fun i _ => hcell i) hd fun _ _ => hF.integrableOn]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Classical.byContradiction fun h => hx (hs x h)).symm
  rw [hI, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_comm _ (s.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hv : μ.real (cell i) = m := by rw [Measure.real, hvol, ENNReal.toReal_ofReal hm]
  have hfin : μ (cell i) < ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  have hc : IntegrableOn (fun _ => g i) (cell i) μ := integrableOn_const hfin.ne
  rw [← hv, ← smul_eq_mul, ← setIntegral_const, ← integral_sub hc hF.integrableOn, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hfin fun x hx => by simpa only [Real.norm_eq_abs] using hg i hi x hx

end YangMills.Construction.FiniteCellQuadrature
