import YangMills.Moments.Correlations.FarLevelNearTheScale
import YangMills.Moments.Correlations.CenteredTestsOnToriProof
import YangMills.Response.Model.TopStatementDefs
open MeasureTheory
namespace YangMills.Construction.CyclicFormula
open Filter Topology TestFunctions
variable {n : ℕ} [NeZero n]
private noncomputable abbrev E := EuclideanFourSpace

private theorem crossing (v : Fin n → E) (σ : Equiv.Perm (Fin n)) (h : ∃ i j, v i ≠ v j) :
    ∃ a, v (σ a) ≠ v (σ (a + 1)) := by
  obtain ⟨i,j,hij⟩ := h
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_contra! heq
    have hc (k : Fin (n + 1)) : v (σ k) = v (σ 0) := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih => rw [← Fin.coeSucc_eq_succ, ← heq, ih]
    exact hij (by simpa using (hc (σ.symm i)).trans (hc (σ.symm j)).symm)

private theorem integral_shift (v : Fin n → E) (φ : Fin n → E → ℝ) (σ : Equiv.Perm (Fin n)) : (∫ x : Fin n → E,
    (∏ i, φ i (x i - v i)) * cycleKernel σ x) = ∫ x : Fin n → E, (∏ i, φ i (x i)) * cycleKernel σ (x + v) := by
  rw [← integral_add_right_eq_self _ v]; simp only [Pi.add_apply, add_sub_cancel_right]

private theorem single_cycle_decay (hn : 2 ≤ n) (X : TestSpaces.SepTupleOfCard n)
    (v : Fin n → E) (h : ∃ i j, v i ≠ v j) (σ : Equiv.Perm (Fin n)) : Tendsto (fun t : ℕ => ∫ x : Fin n → E,
      (∏ i, X.1 i (WithLp.ofLp (x i))) * cycleKernel σ (x + (t : ℝ) • v)) atTop (𝓝 0) := by
  obtain ⟨c, R, d, hc, hR, hd, hφ⟩ := LevelTestFunctions.exists_scaling_constants X (L := 1) le_rfl
  have ht := MomentLaw.supTestFamilyIsTestFamily _ _ _ _ (hφ 1 (by simp) le_rfl)
  let φ (i : Fin n) (x : E) := X.1 i (WithLp.ofLp x)
  have hi (i) : Integrable (φ i) := by
    have hcont : Continuous (φ i) := (X.2.1 i).1.continuous.comp (PiLp.continuous_ofLp 2 _)
    exact hcont.integrable_of_hasCompactSupport
      ((X.2.1 i).2.1.comp_homeomorph (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph)
  let C := ((Real.pi ^ 2 * d ^ 4)⁻¹) ^ (n-1) * ∑ _p : OrderedDirectionPair, (2 : ℝ)
  let F (x : Fin n → E) := |∏ i, φ i (x i)| * C
  have hF : Integrable F := (Integrable.fintype_prod (μ := fun _ => volume) hi).abs.mul_const C
  obtain ⟨a,ha⟩ := crossing v σ h
  let D (i j : Fin n) (t : ℕ) := (t : ℝ) * ‖v i - v j‖ - 4 * R
  have hdInf (i j) (hij : v i ≠ v j) : Tendsto (D i j) atTop atTop :=
    tendsto_atTop_add_const_right _ (-(4*R)) (tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr (sub_ne_zero.mpr hij)))
  let A := D (σ a) (σ (a+1))
  have hA : Tendsto A atTop atTop := hdInf _ _ ha
  have hW : Tendsto (fun t => (Real.pi ^ 2 * A t ^ 4)⁻¹ * ∫ x, F x) atTop (𝓝 0) := by
    have hD := (((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp hA).const_mul_atTop
      (by positivity : 0 < Real.pi ^ 2)).inv_tendsto_atTop
    simpa only [Function.comp_def, Pi.inv_apply, zero_mul] using hD.mul_const (∫ x, F x)
  have hlarge : ∀ᶠ t in atTop, ∀ i j, v i ≠ v j → d ≤ D i j t := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : v i = v j
    · simp [hij]
    exact (hdInf i j hij).eventually_ge_atTop d |>.mono fun t ht _ => ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hW)
  filter_upwards [hlarge] with t ht'
  have hA0 : 0 < A t := hd.trans_le (ht' _ _ ha); let w := (Real.pi ^ 2 * A t ^ 4)⁻¹
  rw [← integral_const_mul]; apply norm_integral_le_of_norm_le (hF.const_mul w)
  refine Eventually.of_forall fun x => ?_; by_cases hz : (∏ i, X.1 i (WithLp.ofLp (x i))) = 0
  · simp [F, φ, hz]
  have hx (i) := Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ _)
  have hxs i : x i ∈ tsupport (LevelTestFunctions.scaledFamily c 1 X.1 i) := by
    apply subset_tsupport; change c * X.1 i ((1 : ℝ) • WithLp.ofLp (x i)) ≠ 0
    rw [one_smul]; exact mul_ne_zero hc.ne' (hx _)
  have hnorm i : ‖x i‖ ≤ 2 * R := by simpa using Metric.mem_closedBall.mp (ht.tsupport_subset_closedBall i (hxs i))
  let y := x + (t : ℝ) • v
  have hy (i j) : D i j t ≤ ‖y i - y j‖ := by
    have heq : y i - y j = (x i - x j) + (t : ℝ) • (v i - v j) := by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_sub]; abel
    rw [heq]; have H := norm_sub_le ((x i - x j) + (t:ℝ) • (v i - v j)) (x i - x j)
    rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at H
    dsimp [D]; linarith only [H, norm_sub_le (x i) (x j), hnorm i, hnorm j]
  have hd' (i j) (hij : i ≠ j) : d ≤ ‖y i - y j‖ := by
    by_cases e : v i = v j
    · have hdis := ht.le_dist_of_ne i j hij _ (hxs i) _ (hxs j)
      simpa only [y, Pi.add_apply, Pi.smul_apply, e, add_sub_add_right_eq_sub, dist_eq_norm] using hdis
    exact (ht' _ _ e).trans (hy _ _)
  have hker := abs_cycleKernel_le inversionMatrix_properties σ a y hd hA0
    (fun k => hd' _ _ fun e => MomentLaw.SharedEstimates.fin_ne_add_one hn k (σ.injective e)) (hy _ _)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left hker (abs_nonneg _)).trans_eq (mul_left_comm _ w C)

theorem shift_limit (hn : 2 ≤ n) (X : TestSpaces.SepTupleOfCard n) (v : Fin n → E) :
    ∃ C : ℝ, Tendsto (fun t : ℕ => TotalDensities.shortDistanceLimit
      (fun i x => X.1 i (x - WithLp.ofLp ((t:ℝ) • v i)))) atTop (𝓝 C) ∧ ((∃ i j, v i ≠ v j) → C = 0) := by
  let φ (i : Fin n) (x : E) := X.1 i (WithLp.ofLp x)
  have H (t : ℕ) : TotalDensities.shortDistanceLimit
      (fun i x => X.1 i (x - WithLp.ofLp ((t:ℝ) • v i))) =
      3 * (if n = 2 then 1 / 2 else 1) * ∑ σ ∈ unorientedCyclicOrders n,
        ∫ x : Fin n → E, (∏ i, φ i (x i)) * cycleKernel σ (x + (t:ℝ) • v) := by
    refine congrArg (fun z : ℝ => 3 * (if n = 2 then 1 / 2 else 1) * z) ?_
    exact Finset.sum_congr rfl fun σ _ => integral_shift ((t:ℝ) • v) φ σ
  simp only [H]; by_cases h : ∃ i j, v i ≠ v j
  · refine ⟨0, ?_, fun _ => rfl⟩
    have ht := tendsto_finsetSum (unorientedCyclicOrders n) (fun σ _ => single_cycle_decay hn X v h σ)
    simpa only [Finset.sum_const_zero, mul_zero] using ht.const_mul (3 * (if n = 2 then 1 / 2 else 1))
  push Not at h
  refine ⟨TotalDensities.shortDistanceLimit X.1, tendsto_const_nhds.congr (fun t => ?_), ?_⟩
  · refine congrArg (fun z : ℝ => 3 * (if n = 2 then 1 / 2 else 1) * z) ?_
    refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cycleKernel, Pi.add_apply, Pi.smul_apply, fun i => h i 0, add_sub_add_right_eq_sub]; rfl
  exact fun ⟨i,j,hij⟩ => (hij (h _ _)).elim
end YangMills.Construction.CyclicFormula
