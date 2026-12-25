import Solution.Minimizers.Chains.NearlyFlatPairingProof  import Solution.Polymers.Contours.ImageStateKeepsTranslationsProof  import Solution.Polymers.Contours.LabelsByShapesProof  import Solution.Polymers.Chains.SecondVariationOfTheWilsonActionProof  import Solution.Response.Frames.ColdExpansionIsAnExpansionBelowProof  set_option autoImplicit false
section  open scoped Quaternion  namespace YangMills.Construction
theorem DensityDifferences.abs_second_difference_le {a b c d e : ℝ} (h1 : |a - c| ≤ e) (h2 : |b - d| ≤ e) : |a - b - c + d| ≤ 2 * e := by rw [show a - b - c + d = (a - c) + -(b - d) by abel, two_mul]; exact (abs_add_le _ _).trans (add_le_add h1 ((abs_neg _).trans_le h2))
theorem DensityDifferences.pair_zero : (![0, 0] : Fin 2 → ℝ) = 0 := funext fun i => by fin_cases i <;> simp
end YangMills.Construction  end  section  open MeasureTheory  namespace YangMills.Construction  open BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusFields TorusLumps RenormalizationStepParameters BlockOffsets TorusBalls  namespace ClusterExpansionOfAStep  namespace SettingGradients  set_option linter.unusedSectionVars false  section Calculus  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
-- A linear functional controlled by short increments in the ball is small
-- in every direction, even at a boundary point.
theorem abs_linear_le_of_increments {L : E →L[ℝ] ℝ} {ρ M Q t : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (ht : t ∈ Set.Ioc (0 : ℝ) 1) {v : E} (hv : v ∈ Metric.closedBall (0 : E) ρ) (segment : ∀ w, v + w ∈ Metric.closedBall (0 : E) ρ → |L w| ≤ Q * t ^ 2 + M * ‖w‖ ^ 2) {X : E} (hX : ‖X‖ = 1) : |L X| ≤ (Q + 4 * M * ρ ^ 2) / ρ * t := by
  -- Use the same interpolation fraction along both segments, including at the boundary.
  have ht0 := ht.1; have bound (x : E) (hx : ‖x‖ = ρ) : |L (t • (x - v))| ≤ Q * t ^ 2 + M * (t * (ρ + ρ)) ^ 2 := by
    refine (segment _ ((convex_closedBall (0 : E) ρ).add_smul_sub_mem hv (mem_closedBall_zero_iff.mpr hx.le) ⟨ht.1.le, ht.2⟩)).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0]; have := (norm_sub_le x v).trans (add_le_add hx.le (mem_closedBall_zero_iff.mp hv)); gcongr
  have hn : ‖ρ • X‖ = ρ := (by rw [norm_smul, hX, mul_one, Real.norm_eq_abs, abs_of_pos hρ]); have ha := bound _ hn; have hb := bound (-(ρ • X)) (by rwa [norm_neg]); simp only [map_smul, map_sub, map_neg, smul_eq_mul, abs_le] at ha hb; rw [div_mul_eq_mul_div, le_div_iff₀ hρ, ← abs_of_pos hρ, ← abs_mul, abs_le, abs_of_pos hρ]
  constructor <;> apply le_of_mul_le_mul_left _ ht0 <;> linarith only [ha.1, ha.2, hb.1, hb.2]
end Calculus
private noncomputable def tailMass (c : ℝ) : ℝ := (2 / (1 - Real.exp (-(c / 16)))) ^ 4
theorem sum_error_le {k : ℕ} {E₀ c : ℝ} (hE : 0 ≤ E₀) (hc : 0 < c) (hk : 1 ≤ k / 4) : (2 * ((k / 4 + 1 : ℕ) : ℝ) + 1) ^ 4 * (2 * (E₀ * Real.exp (-(c * (k / 4 : ℕ))))) + 2 * (E₀ * Real.exp (2 * c) * Real.exp (-(3 / 4 * c * (k / 4 + 1 : ℕ))) * tailMass c) ≤ E₀ * (2 + 2 * Real.exp (2 * c) * tailMass c) * ((k : ℝ) + 1) ^ 4 * Real.exp (-(c * k / 8)) := by
  have hA : 0 ≤ tailMass c := (by unfold tailMass; positivity); set d := k / 4 with hd; have hsize : 2 * ((d + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := (by exact_mod_cast (show 2 * (d + 1) + 1 ≤ k + 1 by omega)); have hpoly : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by simp); let E := Real.exp (-(c * k / 8)); have h1 : Real.exp (-(c * d)) ≤ E := Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 8 * d by exact_mod_cast (show k ≤ 8 * d by omega)) hc.le]); have h2 : Real.exp (-(3 / 4 * c * (d + 1 : ℕ))) ≤ E := Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ 6 * (d + 1 : ℕ) by exact_mod_cast (show k ≤ 6 * (d + 1) by omega)) hc.le])
  calc
    _ ≤ ((k : ℝ) + 1) ^ 4 * (2 * (E₀ * E)) + ((k : ℝ) + 1) ^ 4 * (2 * (E₀ * Real.exp (2 * c) * E * tailMass c)) := by
      refine add_le_add ?_ (le_trans ?_ (le_mul_of_one_le_left (by positivity) hpoly)) <;> gcongr
    _ = _ := by unfold E; ring
