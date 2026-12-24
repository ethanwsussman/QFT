import YangMills.Foundations.CountingLatticePoints
import YangMills.Lattice.Analysis.FiniteProductEstimates
import YangMills.Response.Bounds.TentsOfASmallSide
import YangMills.Gibbs.Geometry.SeparatedTuplesAndIsometries
namespace YangMills.Construction.SystemOfAdmissibleConstants
open YangMills.Construction.TestFunctions YangMills.Construction.TorusMetric
private theorem hatFactor_mem_unitInterval {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : 0 ≤ max 0 (1 - r / ε) ∧
    max 0 (1 - r / ε) ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg hr hε.le))⟩
section Cutoff
variable {X : Type*}
private theorem mul_cutoff_estimates [Nonempty X] (d : X → X → ℝ)
    {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) (h2 : 2 * ε ≤ 1) {χ : X → ℝ}
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hL : ∀ x z, |χ x - χ z| ≤ 2 / ε * d x z)
    {f : X → ℝ} (hb : IsBoundedFun f) (hl : IsLipschitzFor d f) : IsLipschitzFor d (fun x => χ x * f x) ∧
      max (uniformNorm fun x => χ x * f x)
          (2 * ε * bestLipschitzConstant d fun x => χ x * f x) ≤
        5 * max (uniformNorm f) (40 * M * bestLipschitzConstant d f) := by
  have hχ1 (x) : |χ x| ≤ 1 := (abs_of_nonneg (hχ x).1).symm ▸ (hχ x).2
  obtain ⟨hLip, hUnif, hBest⟩ := TestFunctions.Seminorm.cutoff_bounds (by positivity) hχ1 hL hb hl
  simp only [smul_eq_mul] at hLip hUnif hBest
  have hS0 := TestFunctions.Seminorm.uniformNorm_nonneg f
  have hLip0 := TestFunctions.Seminorm.bestLip_nonneg (d := d) f
  have hN1 : uniformNorm f ≤ max (uniformNorm f) (40 * M * bestLipschitzConstant d f) := le_max_left _ _
  have hN2 : 40 * M * bestLipschitzConstant d f ≤ max (uniformNorm f) (40 * M * bestLipschitzConstant d f) := le_max_right _ _
  have h6 : 2 * ε * bestLipschitzConstant d f ≤ 40 * M * bestLipschitzConstant d f :=
    mul_le_mul_of_nonneg_right (by linarith) hLip0
  have hBest' := mul_le_mul_of_nonneg_left hBest (show 0 ≤ 2 * ε from by positivity)
  have he : 2 * ε * (bestLipschitzConstant d f + 2 / ε * uniformNorm f) =
      2 * ε * bestLipschitzConstant d f + 4 * uniformNorm f := by field_simp; ring
  rw [he] at hBest'; exact ⟨hLip, max_le (by linarith) (by linarith)⟩
end Cutoff
private theorem floor_neighbours_hat_sum {s ε : ℝ} (hε : 0 < ε) : max 0 (1 - |s - ε * ((⌊s / ε⌋ : ℤ) : ℝ)| / ε) +
        max 0 (1 - |s - ε * ((⌊s / ε⌋ + 1 : ℤ) : ℝ)| / ε) = 1 := by
  have hl := (le_div_iff₀' hε).mp (Int.floor_le (s / ε))
  have hu := (div_lt_iff₀' hε).mp (Int.lt_floor_add_one (s / ε))
  generalize ⌊s / ε⌋ = n at *
  push_cast; rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_nonpos (sub_nonpos.mpr hu.le), neg_sub]
  have hr0 : (s - ε * n) / ε ≤ 1 := (div_le_one hε).mpr (by nlinarith)
  have hr1 : (ε * ((n : ℝ) + 1) - s) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
  rw [max_eq_right (sub_nonneg.mpr hr0), max_eq_right (sub_nonneg.mpr hr1)]; field_simp; ring
private noncomputable def intLatticePoint (ε : ℝ) (k : Fin 4 → ℤ) : Fin 4 → ℝ := fun μ => ε * (k μ : ℝ)
private theorem intLatticePoint_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (intLatticePoint ε) := fun ⦃k⦄ ⦃k'⦄ h => by
  funext μ; exact_mod_cast mul_left_cancel₀ hε.ne' (congrFun h μ : ε * (k μ : ℝ) = ε * (k' μ : ℝ))
private theorem scaledIntLattice_eq_range (ε : ℝ) : scaledIntLattice ε = Set.range (intLatticePoint ε) := by
  ext α; refine ⟨fun h => ?_, ?_⟩
  · choose k hk using h
    exact ⟨k, funext fun μ => (hk μ).symm⟩
  · rintro ⟨k, rfl⟩ μ; exact ⟨k μ, rfl⟩
private theorem hatFunction_mem_unitInterval {ε : ℝ} (hε : 0 < ε) (α x : Fin 4 → ℝ) : 0 ≤ hatFunction ε α x ∧
    hatFunction ε α x ≤ 1 := ⟨Finset.prod_nonneg fun _ _ => le_max_left _ _, Finset.prod_le_one₀
    (fun _ _ => le_max_left _ _) (fun μ _ => (hatFactor_mem_unitInterval (abs_nonneg (x μ - α μ)) hε).2)⟩
private theorem abs_sub_lt_of_hatFunction_ne_zero {ε : ℝ} (hε : 0 < ε) {α x : Fin 4 → ℝ}
    (h : hatFunction ε α x ≠ 0) (μ : Fin 4) : |x μ - α μ| < ε := by
  unfold hatFunction at h
  exact lt_of_not_ge fun hc => (Finset.prod_ne_zero_iff.mp h) μ (Finset.mem_univ μ)
    (max_eq_left (sub_nonpos.mpr ((one_le_div hε).mpr hc)))
private theorem mem_piFinset_of_hatFunction_ne_zero {ε : ℝ} (hε : 0 < ε) {x : Fin 4 → ℝ}
    {k : Fin 4 → ℤ} (h : hatFunction ε (intLatticePoint ε k) x ≠ 0) :
    k ∈ Fintype.piFinset fun μ => ({⌊x μ / ε⌋, ⌊x μ / ε⌋ + 1} : Finset ℤ) := by
  refine Fintype.mem_piFinset.mpr fun μ => ?_
  have hd : |x μ - ε * (k μ : ℝ)| < ε := abs_sub_lt_of_hatFunction_ne_zero hε h μ
  have hl : k μ - 1 ≤ ⌊x μ / ε⌋ := by
    rw [Int.le_floor, le_div_iff₀' hε, Int.cast_sub, Int.cast_one]; linarith [(abs_lt.mp hd).1]
  have hu : ⌊x μ / ε⌋ < k μ + 1 := by
    rw [Int.floor_lt, div_lt_iff₀' hε, Int.cast_add, Int.cast_one]; linarith [(abs_lt.mp hd).2]
  rw [Finset.mem_insert, Finset.mem_singleton]; omega
private theorem hatFunction_finsum_eq_one {ε : ℝ} (hε : 0 < ε) (x : Fin 4 → ℝ) :
    ∑ᶠ α : scaledIntLattice ε, hatFunction ε α x = 1 := by
  classical
  rw [finsum_set_coe_eq_finsum_mem (f := fun α => hatFunction ε α x) (scaledIntLattice ε), scaledIntLattice_eq_range,
    finsum_mem_range (f := fun α => hatFunction ε α x) (intLatticePoint_injective hε)]
  rw [finsum_eq_sum_of_support_subset
    (s := Fintype.piFinset fun μ => ({⌊x μ / ε⌋, ⌊x μ / ε⌋ + 1} : Finset ℤ))]
  · simp only [hatFunction, intLatticePoint]
    rw [← Finset.prod_univ_sum (fun μ => ({⌊x μ / ε⌋, ⌊x μ / ε⌋ + 1} : Finset ℤ))
      (fun μ j => max 0 (1 - |x μ - ε * (j : ℝ)| / ε))]
    refine Finset.prod_eq_one fun μ _ => ?_
    rw [Finset.sum_pair (by omega)]; exact floor_neighbours_hat_sum hε
  · exact fun _ hk => mem_piFinset_of_hatFunction_ne_zero hε hk
private theorem abs_hatFunction_sub_le {ε : ℝ} (hε : 0 < ε) (α x z : Fin 4 → ℝ) :
    |hatFunction ε α x - hatFunction ε α z| ≤ 2 / ε * euclidDistR4 x z := by
  let a (u : Fin 4 → ℝ) (i : Fin 4) := max 0 (1 - |u i - α i| / ε)
  have ha (u : Fin 4 → ℝ) (i : Fin 4) : ‖a u i‖ ≤ 1 := by
    obtain ⟨h0, h1⟩ := hatFactor_mem_unitInterval (abs_nonneg (u i - α i)) hε
    simpa only [a, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hd (i : Fin 4) : ‖a x i - a z i‖ ≤ |(x - z) i| / ε := by
    unfold a; rw [Real.norm_eq_abs, max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs (1 - |x i - α i| / ε) (1 - |z i - α i| / ε) 0).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hε, abs_sub_comm]
    exact div_le_div_of_nonneg_right (by simpa using abs_norm_sub_norm_le (x i - α i) (z i - α i)) hε.le
  refine (FiniteProductEstimates.norm_prod_sub_le_unit Finset.univ (a x) (a z)
    (fun i _ => ha x i) (fun i _ => ha z i)).trans ((Finset.sum_le_sum fun i _ => hd i).trans ?_)
  rw [← Finset.sum_div, div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ hε.le
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |(x - z) i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs, Nat.cast_ofNat] at h
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp (Real.le_sqrt_of_sq_le (by nlinarith))
private theorem abs_sub_le_of_mem_closedBallR4 {x y : Fin 4 → ℝ} {R : ℝ}
    (h : x ∈ closedBallR4 y R) (μ : Fin 4) : |x μ - y μ| ≤ R := by
  refine le_trans ?_ (show euclidNormVec (x - y) ≤ R from h)
  rw [AmbientPoints.euclidNormVec_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin 4)) μ
private theorem hatFunction_count_le {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    {f : (Fin 4 → ℝ) → ℝ} (hf : ∃ y, tsupport f ⊆ closedBallR4 y R) :
    {α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.Finite ∧
      ({α | α ∈ scaledIntLattice ε ∧ ∃ x, hatFunction ε α x * f x ≠ 0}.ncard : ℝ) ≤ (2 * R / ε + 3) ^ 4 := by
  classical
  obtain ⟨y, hy⟩ := hf
  let coord := fun (α : Fin 4 → ℝ) μ => ⌊α μ / ε⌋
  have recover {α : Fin 4 → ℝ} (hα : α ∈ scaledIntLattice ε) (μ : Fin 4) : ε * (coord α μ : ℝ) = α μ := by
    obtain ⟨k, hk⟩ := hα μ; simp [coord, hk, mul_div_cancel_left₀ _ hε.ne']
  rw [show 2 * R / ε + 3 = 2 * (R + ε) / ε + 1 by field_simp; ring]
  refine finite_ncard_le_of_lattice_box coord ?_ hε (by positivity) y ?_
  · rintro α ⟨hα, -⟩ β ⟨hβ, -⟩ h; exact funext fun μ => (recover hα μ).symm.trans (h.symm ▸ recover hβ μ)
  · rintro α ⟨hα, x, hx⟩ μ; rw [recover hα, abs_sub_comm]
    have hyx := abs_sub_le_of_mem_closedBallR4 (hy (subset_tsupport f (right_ne_zero_of_mul hx))) μ
    rw [abs_sub_comm] at hyx
    exact (abs_sub_le _ (x μ) _).trans (add_le_add hyx
      (abs_sub_lt_of_hatFunction_ne_zero hε (left_ne_zero_of_mul hx) μ).le)
theorem hatPartitionOfUnity_prop_holds : hatPartitionOfUnity_prop := by
  refine fun ε hε => ⟨hatFunction_finsum_eq_one hε, fun α x h μ => abs_sub_lt_of_hatFunction_ne_zero hε h μ, ?_,
    fun R hR f hf => hatFunction_count_le hε hR hf⟩
  · exact @fun M hM h2 f hb hl α => mul_cutoff_estimates euclidDistR4 hε hM h2
      (hatFunction_mem_unitInterval hε α) (abs_hatFunction_sub_le hε α) hb hl
end YangMills.Construction.SystemOfAdmissibleConstants
