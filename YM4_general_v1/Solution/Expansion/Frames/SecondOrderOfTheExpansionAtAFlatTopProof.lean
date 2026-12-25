import Solution.Expansion.Observables.CalculusOfTwoMoves  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Expansion.Coupling.DensityOfTheStepIsLocalProof  import Solution.Response.Frames.TreeResponseOfTheLeastCoordinatesProof  set_option autoImplicit false
namespace YangMills.Construction.RunningCouplingSlope  open BlockAverages ColdStepAtMirrorFrames  variable {F : BlockFrame}
theorem _root_.YangMills.SharedProofs.mem_chordBonds_iff (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (b : F.Site F.depth × Fin 4) : b ∈ chordBonds (finiteCells F) ↔ ¬ IsAxialTreeBond b := by exact blocksCoverLowerLevel.mem_chordBonds_iff hL (F.extent_ge_of_lower hs (by decide)) b
variable {S : Finset F.Cell}
theorem _root_.YangMills.SharedProofs.stepCoordinates_smul (τ : ℝ) (ξ : StepVariable S) (x : F.Site F.depth) (i : Fin 4) : stepCoordinates (τ • ξ) x i = τ • stepCoordinates ξ x i := (stepCoordinateMap S x i).map_smul τ ξ
theorem chartedField_zero_trivial : chartedField (fun _ _ => 0) (trivialBlockField F F.top) = trivialBlockField F F.depth := funext fun x => funext fun i => by unfold chartedField trivialBlockField; split_ifs <;> simp [BlockAverages.expUnit_at_zero]
end YangMills.Construction.RunningCouplingSlope  section  open scoped Classical  namespace YangMills.Construction.ColdStepAtMirrorFrames  noncomputable section  open BlockAverages  open scoped Topology  namespace AxialSecondOrder
def intSize (k : ℤ) : ℝ := max 1 |(k : ℝ)|
def inverseSquareWeight (k : ℤ) : ℝ := (intSize k ^ 2)⁻¹
def bondWeight (p : (Fin 4 → ℤ) × Fin 4) : ℝ := ∏ i, inverseSquareWeight (p.1 i)
theorem one_le_intSize (k : ℤ) : 1 ≤ intSize k := le_max_left _ _
theorem inverseSquareWeight_nonneg (k : ℤ) : 0 ≤ inverseSquareWeight k := inv_nonneg.2 (sq_nonneg _)
theorem bondWeight_nonneg (p) : 0 ≤ bondWeight p := Finset.prod_nonneg fun _ _ => inverseSquareWeight_nonneg _
theorem summable_bondWeight : Summable bondWeight := by
  have hs : Summable inverseSquareWeight := (Real.summable_one_div_int_pow.2 (by decide : 1 < 2)).congr_cofinite (by
    filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
    simp only [inverseSquareWeight, intSize, max_eq_right (show (1 : ℝ) ≤ |(k : ℝ)| by exact_mod_cast Int.one_le_abs hk), sq_abs, one_div])
  exact LatticeProductSums.summable_on_finite_fibre (LatticeProductSums.summable_coordinate_product (fun _ : Fin 4 => inverseSquareWeight) (fun _ => hs)) (fun _ => Finset.prod_nonneg fun _ _ => inverseSquareWeight_nonneg _)
-- The locality scale pays for one factor of L when summing the tail,
-- two linear potentials and two summable four-dimensional weights.
theorem weighted_decay {L : ℕ} {δ m : ℝ} (hL : 1 ≤ (L : ℝ)) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hLm : (L : ℝ) ≤ m ^ 128) : (L : ℝ) ^ 14 * m ^ 18 ≤ torusDecayFactor L δ m := by have he : 1 ≤ Real.exp (δ * m) := Real.one_le_exp (by positivity); unfold torusDecayFactor; refine le_trans (le_trans ?_ (le_max_right _ _)) (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) he); rw [div_pow, ← Real.rpow_natCast ((L : ℝ) ^ (1 / 640 : ℝ)) 16000, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num; rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]; exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg L) hLm _) (by positivity)).trans (by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hm (by norm_num))
def supNorm (h : Fin 4 → ℤ) : ℕ := Finset.univ.sup fun i => (h i).natAbs
def linearPotential (Fm : Fin 4 → Fin 4 → ℝ) (p : (Fin 4 → ℤ) × Fin 4) : ℝ := ∑ l : Fin 4, if p.2 < l then (p.1 l : ℝ) * Fm l p.2 else 0
theorem abs_linearPotential_le {Fm : Fin 4 → Fin 4 → ℝ} {D : ℝ} (hD : 0 ≤ D) (ha : ∀ i j, Fm i j = -Fm j i) (h : ∀ i j, i < j → |Fm i j| ≤ D) (p : (Fin 4 → ℤ) × Fin 4) {m : ℕ} (hm : supNorm p.1 ≤ m) : |linearPotential Fm p| ≤ m * (4 * D) := by
  unfold linearPotential; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((m : ℝ) * D) ?_).trans_eq (by simp [nsmul_eq_mul]; ring))
  intro l _; split_ifs with hl
  · rw [abs_mul, ha l p.2, abs_neg]; exact mul_le_mul ((abs_coord_le_supNorm _ _).trans (Nat.cast_le.mpr hm)) (h _ _ hl) (abs_nonneg _) (by positivity)
  · rw [abs_zero]; positivity
theorem inv_pow_eight_le_bondWeight (p : (Fin 4 → ℤ) × Fin 4) (m : ℝ) (hm : 1 ≤ m) (hh : (supNorm p.1 : ℝ) ≤ m) : (m ^ 8)⁻¹ ≤ bondWeight p := by have h1 (i) : (m ^ 2)⁻¹ ≤ inverseSquareWeight (p.1 i) := (by have hub : intSize (p.1 i) ≤ m := max_le hm ((abs_coord_le_supNorm _ _).trans hh); have hpos : 0 < intSize (p.1 i) ^ 2 := (by positivity [one_le_intSize (p.1 i)]); exact inv_anti₀ hpos (pow_le_pow_left₀ (by linarith [one_le_intSize (p.1 i)]) hub 2)); have e : (m ^ 8)⁻¹ = ∏ _i : Fin 4, (m ^ 2)⁻¹ := (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul]); exact e.symm ▸ Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => h1 i
