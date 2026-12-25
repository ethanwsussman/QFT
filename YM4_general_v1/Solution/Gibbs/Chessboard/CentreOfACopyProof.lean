import Solution.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof  import Solution.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof  import Solution.Moments.Correlations.FactsOfAReflectionProof  import Solution.Gibbs.Reflection.ReconstructionOfAFunctional  import Solution.Gibbs.Chessboard.BoundByMultipleReflectionsProof  set_option autoImplicit false
noncomputable section  open MeasureTheory  namespace YangMills.Construction.ReflectedCopies  open ChessboardTori InfiniteLattice  variable {D : ChessboardSetup}
abbrev gridPeriods (g : ReflectionGrid D) (n : EvenIndexVector) : PeriodSubgroup D := g.boxPeriods n.coord n.two_le
def cellCount (n : EvenIndexVector) : ℕ := n.indexBox.card
def cubicCounts (D : ChessboardSetup) (j : ℕ) : EvenIndexVector where
  coord _ := 2 * (D.L : ℤ) ^ j
  two_le _ := by have hL : 0 < (D.L : ℤ) := (by exact_mod_cast (lt_of_lt_of_le (by norm_num) D.isAdmissible.2 : 0 < D.L)); have h : 1 ≤ (D.L : ℤ) ^ j := Int.add_one_le_iff.mpr (pow_pos hL _); omega
  even _ := even_two_mul _
abbrev minimalCounts (D : ChessboardSetup) : EvenIndexVector := cubicCounts D 0
end YangMills.Construction.ReflectedCopies  namespace YangMills.Construction.ReflectedCopies  open ChessboardTori InfiniteLattice
def copySize (A b l ρ : ℝ) : ℝ := A * Real.exp (b * l ^ 4 + b * TorusBound.logPos (1 / ρ) ^ (1 / 20 : ℝ))
def radiusNorm (ρ : ℝ) (f : AmbientSpace → ℝ) : ℝ := max (TestFunctions.uniformNorm f) (min 1 ρ * TestFunctions.lipConstR4 f)
def copyBound (A b l ρ : ℝ) (f : AmbientSpace → ℝ) : ℝ := copySize A b l ρ * radiusNorm ρ f
variable {S : ChessboardSetup}
structure SupportedInCell (c : GridCell S) (ρ : ℝ) (f : AmbientSpace → ℝ) : Prop where
  radius_pos : 0 < ρ
  radius_le : ρ ≤ c.side / 4
  lipschitz : TestFunctions.IsLipschitzFor TestFunctions.euclidDistR4 f
  support_in_ball : ∃ y : AmbientSpace, ∀ x, f x ≠ 0 → x ∈ TestFunctions.closedBallR4 y ρ
  support_in_cell : ∀ x, f x ≠ 0 → x ∈ c.cell
  far_from_walls : ∀ x, f x ≠ 0 → ∀ z ∈ c.grid.walls, ρ ≤ TorusMetric.euclidNormVec (x - z)
end YangMills.Construction.ReflectedCopies  namespace YangMills.Construction.ReflectedCopies
def CopySizeSmallRadius.Statement : Prop := ∀ A v : ℝ, 0 ≤ A → 0 ≤ v → ∃ A' : ℝ, 0 ≤ A' ∧ ∀ l r : ℝ, 0 < l → l ≤ 1 → 0 < r → r ≤ 1 → copySize A v l r ≤ A' / r
open ChessboardTori InfiniteLattice  end YangMills.Construction.ReflectedCopies  namespace YangMills.Construction.ReflectedCopies.CopySizeSmallRadius
private theorem mul_le_mul_max_add_pow_twenty (b u : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u) : b * u ≤ b * max 1 b + u ^ 20 := by have hm : 0 ≤ b * max 1 b := mul_nonneg hb (le_trans zero_le_one (le_max_left 1 b)); rcases le_total u (max 1 b) with h | h; · { linarith [(show b * u ≤ b * max 1 b from mul_le_mul_of_nonneg_left h hb), (pow_nonneg hu 20 : 0 ≤ u ^ 20)] }; · { obtain ⟨h1, h2⟩ := (show (1 : ℝ) ≤ u from le_trans (le_max_left 1 b) h), (show b ≤ u from le_trans (le_max_right 1 b) h); have h3 : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ h1 (by norm_num); linarith [(show b * u ≤ u ^ 2 by nlinarith)] }
theorem holds : CopySizeSmallRadius.Statement := fun A b hA hb => by refine ⟨A * Real.exp (b + b * max 1 b), mul_nonneg hA (Real.exp_pos _).le, fun l ϱ hl hl1 hϱ hϱ1 => ?_⟩; have hlog : 0 ≤ Real.log (1 / ϱ) := Real.log_nonneg ((one_le_div hϱ).mpr hϱ1); obtain ⟨ht, hu⟩ := (show TorusBound.logPos (1 / ϱ) = Real.log (1 / ϱ) from max_eq_left hlog), (show 0 ≤ Real.log (1 / ϱ) ^ (1 / 20 : ℝ) from Real.rpow_nonneg hlog _); have hpow : (Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) ^ 20 = Real.log (1 / ϱ) := (by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num); have hlin := mul_le_mul_max_add_pow_twenty b (Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) hb hu; rw [hpow] at hlin; have hl4 : l ^ 4 ≤ 1 := pow_le_one₀ hl.le hl1; have hbl : b * l ^ 4 ≤ b := (by nlinarith); have hexp : Real.exp (b * l ^ 4 + b * Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) ≤ Real.exp (b + b * max 1 b) * (1 / ϱ) := (by have h1 : Real.exp (b + b * max 1 b) * (1 / ϱ) = Real.exp (b + b * max 1 b + Real.log (1 / ϱ)) := (by rw [Real.exp_add _ (Real.log (1 / ϱ)), Real.exp_log (by positivity)]); exact h1.symm ▸ Real.exp_le_exp.mpr (by linarith)); unfold copySize; rw [ht]; exact le_of_le_of_eq (b := A * (Real.exp (b + b * max 1 b) * (1 / ϱ))) (mul_le_mul_of_nonneg_left hexp hA) (by ring)
end YangMills.Construction.ReflectedCopies.CopySizeSmallRadius  end  namespace YangMills.Construction.AdmissibleConstants  open MeasureTheory ReflectedCopies
theorem copyBound_nonneg_of_nonneg {A b l ϱ : ℝ} (hA : 0 ≤ A) (h : InfiniteLattice.AmbientSpace → ℝ) : 0 ≤ copyBound A b l ϱ h := mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _))
end YangMills.Construction.AdmissibleConstants  namespace YangMills.Construction.ReflectedCopies  open ChessboardTori Filter MeasureTheory Set
theorem cellCount_ne_zero (n : EvenIndexVector) : cellCount n ≠ 0 := Finset.card_ne_zero.mpr ⟨0, by
  simp only [EvenIndexVector.indexBox, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply, le_refl, true_and]
  exact fun κ => by linarith [n.two_le κ]⟩
