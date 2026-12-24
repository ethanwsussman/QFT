import YangMills.Response.Model.LimitsFromTheTop
namespace YangMills.Construction.TopAux.NonemptyTestClasses
open Filter Set MeasureTheory
open scoped ContDiff
open TestFunctions TorusMetric
theorem abs_le_euclidNormVec (v : Fin 4 → ℝ) (i : Fin 4) : |v i| ≤ euclidNormVec v := by apply Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec
theorem unitBump_contDiff : ContDiff ℝ ∞ unitBump := by
  unfold unitBump; exact Real.smoothTransition.contDiff.comp (by fun_prop)
theorem scaledBump_contDiff (d : ℝ) (c : Fin 4 → ℝ) : ContDiff ℝ ∞ (scaledBump d c) := by
  unfold scaledBump; exact unitBump_contDiff.comp (by fun_prop)
theorem tsupport_scaledBump_subset {d : ℝ} (hd : 0 < d) (c : Fin 4 → ℝ) :
    tsupport (scaledBump d c) ⊆ closedBallR4 c (d / 16) := by
  have hc : IsClosed (closedBallR4 c (d / 16)) := by
    unfold closedBallR4 euclidNormVec; exact isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (fun x hx => ?_) hc
  have h : ∑ i, ((32 / d) • (x - c)) i ^ 2 ≤ 2 := by
    by_contra! h; exact hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h.le))
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  change Real.sqrt (∑ i, (x - c) i ^ 2) ≤ d / 16
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg d]⟩
theorem scaledBump_self (d : ℝ) (c : Fin 4 → ℝ) : scaledBump d c c = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num [sub_self, smul_zero])
theorem scaledBump_le_one (d : ℝ) (c x : Fin 4 → ℝ) : scaledBump d c x ≤ 1 := Real.smoothTransition.le_one _
theorem scaledBump_nonneg (d : ℝ) (c x : Fin 4 → ℝ) : 0 ≤ scaledBump d c x := Real.smoothTransition.nonneg _
theorem scaledBump_hasCompactSupport {d : ℝ} (hd : 0 < d) (c : Fin 4 → ℝ) : HasCompactSupport (scaledBump d c) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    ((Parametrix.UnitKernelSupport.isBounded_closedBallR4 c (by positivity : 0 ≤ d / 16)).subset
      (tsupport_scaledBump_subset hd c))
theorem lineCentre_zero (d : ℝ) (i : Fin 4) : lineCentre d i 0 = 5 / 4 * d * ((i : ℕ) : ℝ) := by simp [lineCentre]
theorem le_abs_lineCentre_sub {d : ℝ} (hd : 0 < d) {i j : Fin 4} (h : i ≠ j) :
    5 / 4 * d ≤ |lineCentre d i 0 - lineCentre d j 0| := by
  rw [lineCentre_zero, lineCentre_zero, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 5 / 4 * d)]
  suffices h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| by nlinarith
  · suffices h2 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 by exact_mod_cast Int.one_le_abs h2
    · intro h3; apply h
      ext; omega
theorem le_setDistR4_bumpQuadruple {d : ℝ} (hd : 0 < d) {i j : Fin 4} (h : i ≠ j) :
    ENNReal.ofReal d ≤ setDistR4 (tsupport (bumpQuadruple d i)) (tsupport (bumpQuadruple d j)) := by
  refine le_iInf₂ fun a ha => le_iInf₂ fun b hb => ENNReal.ofReal_le_ofReal ?_
  have h1 : euclidNormVec (a - lineCentre d i) ≤ d / 16 := tsupport_scaledBump_subset hd _ ha
  have h2 : euclidNormVec (b - lineCentre d j) ≤ d / 16 := tsupport_scaledBump_subset hd _ hb
  have gap := dist_triangle4 (lineCentre d i 0) (a 0) (b 0) (lineCentre d j 0)
  rw [dist_comm (lineCentre d i 0) (a 0)] at gap; simp only [Real.dist_eq] at gap
  have ha' := (abs_le_euclidNormVec _ 0).trans h1
  have hb' := (abs_le_euclidNormVec _ 0).trans h2; have hab := abs_le_euclidNormVec (a - b) 0
  simp only [Pi.sub_apply] at ha' hb' hab; linarith [le_abs_lineCentre_sub hd h]
theorem bumpQuadruple_comp_mem {d : ℝ} (hd : 0 < d) {n : ℕ} (φ : Fin n → Fin 4) (hφ : Function.Injective φ) :
    (fun i => bumpQuadruple d (φ i)) ∈ TestSpaces.disjointSupportTuples (Set.univ : Set (Fin 4 → ℝ)) n ∧
      TestSpaces.HasSmoothComponents univ fun i => bumpQuadruple d (φ i) := by
  refine ⟨⟨fun i => ⟨?_, scaledBump_hasCompactSupport hd _, subset_univ _⟩, fun i j hij =>
    NonGaussianLimits.disjoint_of_le_setDistR4 hd (le_setDistR4_bumpQuadruple hd fun h => hij (hφ h))⟩,
    fun i => ⟨scaledBump_contDiff _ _, scaledBump_hasCompactSupport hd _, subset_univ _⟩⟩
  exact (scaledBump_contDiff _ _).of_le (by exact_mod_cast le_top)
end YangMills.Construction.TopAux.NonemptyTestClasses
