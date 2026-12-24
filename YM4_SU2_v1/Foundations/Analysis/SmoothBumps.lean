import Mathlib
open scoped ContDiff
noncomputable section
namespace YangMills.Construction.LimitSpaces.FinePartitionOfUnity
def bump (t : ℝ) : ℝ := Real.smoothTransition (t + 1) - Real.smoothTransition t
theorem bump_smooth : ContDiff ℝ ∞ bump := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hst.comp (contDiff_id.add contDiff_const)).sub hst
theorem bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  unfold bump; rcases le_abs.1 ht with hpos | hneg
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1),
      Real.smoothTransition.one_of_one_le hpos, sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0), sub_self]
theorem abs_lt_one_of_bump_ne_zero {t : ℝ} (ht : bump t ≠ 0) : |t| < 1 := Decidable.byContradiction fun hcon => ht (bump_eq_zero (not_lt.1 hcon))
theorem sum_bump_floor_pair (t : ℝ) : ∑ j ∈ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ), bump (t - j) = 1 := by
  rw [Finset.sum_pair (by omega)]; unfold bump; push_cast
  rw [Real.smoothTransition.one_of_one_le (by linarith [Int.floor_le t] : 1 ≤ t - ⌊t⌋ + 1),
    Real.smoothTransition.zero_of_nonpos (by linarith [Int.lt_floor_add_one t] : t - (⌊t⌋ + 1) ≤ 0),
    show t - ((⌊t⌋ : ℝ) + 1) + 1 = t - ⌊t⌋ by ring]
  ring
theorem bump_sub_eq_zero_of_not_mem {t : ℝ} {j : ℤ} (hj : j ∉ ({⌊t⌋, ⌊t⌋ + 1} : Finset ℤ)) : bump (t - j) = 0 := by
  have hlow : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hup : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; apply bump_eq_zero
  rcases lt_or_gt_of_ne hj.1 with hlt | hgt
  · have : (j : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast hlt
    exact le_abs.2 (Or.inl (by linarith))
  · have htwo : ⌊t⌋ + 2 ≤ j := by omega
    have : (⌊t⌋ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast htwo
    exact le_abs.2 (Or.inr (by linarith))
end YangMills.Construction.LimitSpaces.FinePartitionOfUnity

namespace YangMills.Construction.Bumps
open Set LimitSpaces.FinePartitionOfUnity

abbrev mollifiedIndicator := bump

def lineCutoff : ContDiffBump (0 : ℝ) := ⟨3/4, 1, by norm_num, by norm_num⟩
def cubeBump (y : Fin 4 → ℝ) : ℝ := ∏ c, lineCutoff (y c)

/-- A single bound suffices for the four orders occurring on any one axis. -/
def derivativeBound : ℝ := max 1 (⨆ k : Fin 4, ⨆ t : ℝ, ‖iteratedFDeriv ℝ (k : ℕ) mollifiedIndicator t‖)

theorem cubeBump_smooth : ContDiff ℝ ∞ cubeBump :=
  contDiff_prod fun c _ => lineCutoff.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) c)

theorem cubeBump_one (y : Fin 4 → ℝ) (hy : ∀ c, y c ∈ Icc (-(3/4) : ℝ) (3/4)) : cubeBump y = 1 := by
  refine Finset.prod_eq_one fun c _ => lineCutoff.one_of_mem_closedBall ?_
  simpa [Metric.mem_closedBall, lineCutoff, Real.norm_eq_abs] using abs_le.mpr (hy c)

theorem cubeBump_support : tsupport cubeBump ⊆ Set.pi univ (fun _ : Fin 4 => Icc (-1 : ℝ) 1) := by
  refine closure_minimal (fun y hy c _ => ?_) (isCompact_univ_pi fun _ => isCompact_Icc).isClosed
  have h := (Finset.prod_ne_zero_iff.mp hy) c (Finset.mem_univ c)
  exact abs_le.mp (le_of_not_ge fun hle => h (lineCutoff.zero_of_le_dist (by
    simpa [lineCutoff, Real.norm_eq_abs] using hle)))

theorem mollifiedIndicator_support : tsupport mollifiedIndicator ⊆ Icc (-1 : ℝ) 1 :=
  closure_minimal (fun _ ht => abs_le.mp (abs_lt_one_of_bump_ne_zero ht).le) isClosed_Icc

theorem hasSum_mollifiedIndicator (t : ℝ) : HasSum (fun l : ℤ => mollifiedIndicator (t - l)) 1 :=
  (sum_bump_floor_pair t) ▸ hasSum_sum_of_ne_finset_zero (fun _ hj => bump_sub_eq_zero_of_not_mem hj)

theorem mollifiedIndicator_bound (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    |iteratedDeriv k mollifiedIndicator t| ≤ derivativeBound := by
  have hc : HasCompactSupport mollifiedIndicator :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) mollifiedIndicator_support
  have hd := bump_smooth.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
  have hb := hd.norm.bddAbove_range_of_hasCompactSupport (hc.iteratedFDeriv k).norm
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (le_ciSup hb t).trans ((le_ciSup (f := fun j : Fin 4 =>
    ⨆ u : ℝ, ‖iteratedFDeriv ℝ (j : ℕ) mollifiedIndicator u‖)
    (finite_range _).bddAbove ⟨k, by omega⟩).trans (le_max_right _ _))

end YangMills.Construction.Bumps
