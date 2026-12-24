import YangMills.Polymers.Chessboard.DistanceToFacePlanesAndOpenCellsProof
import YangMills.Gibbs.Reflection.ApproximationWithALimitOnEveryTupleIsBoundedProof
import YangMills.Expansion.Correlations.TheInequalityAtEveryDatum
namespace YangMills.Construction.SmallTorusCopies
open TorusLumps TorusFields RenormalizationStepParameters WeightedResponses TestFunctions
open ChessboardTori ReflectedCopies
private theorem abs_le_uniformNorm_of_supported {f : InfiniteLattice.AmbientSpace → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : TestFunctions.IsLipschitzFor TestFunctions.euclidDistR4 f)
    (hb : ∃ y : InfiniteLattice.AmbientSpace, ∀ x, f x ≠ 0 → x ∈ TestFunctions.closedBallR4 y r)
    (x : InfiniteLattice.AmbientSpace) : |f x| ≤ TestFunctions.uniformNorm f := by
  obtain ⟨y, hy⟩ := hb
  obtain ⟨C, hC, hLip⟩ := hf; refine le_ciSup (f := fun w => ‖f w‖) ⟨C * r + ‖f y‖, ?_⟩ x
  rintro _ ⟨w, rfl⟩; by_cases hw : f w = 0
  · simp only [hw, norm_zero]; positivity
  exact (norm_le_norm_sub_add _ _).trans (add_le_add_left ((hLip w y).trans (mul_le_mul_of_nonneg_left (hy w hw) hC)) _)
variable {D : ChessboardSetup}
private theorem far_from_both_walls {c : GridCell D} {r : ℝ} {f : InfiniteLattice.AmbientSpace → ℝ}
    (hs : SupportedInCell c r f) {x : InfiniteLattice.AmbientSpace} (hx : f x ≠ 0) (μ : Fin 4) :
    |x μ - gridCellCentre c μ| + r ≤ c.side / 2 := by
  have hc := hs.support_in_cell x hx μ
  have wall (k : ℤ) : r ≤ |x μ - (c.grid.origin μ + (k : ℝ) * c.grid.cellSide)| := by
    rw [← WallDistance.euclidNormVec_sub_update]
    exact hs.far_from_walls x hx _ (Set.mem_iUnion₂.2 ⟨μ, k, by simp [ReflectionGrid.wall]⟩)
  have lo := wall (c.index μ)
  have hi := wall (c.index μ + 1); push_cast at hi
  rw [abs_of_nonneg (by linarith [hc.1])] at lo
  rw [abs_of_nonpos (by linarith [hc.2])] at hi
  change |x μ - (c.grid.origin μ + c.grid.cellSide * (c.index μ : ℝ) + c.grid.cellSide / 2)| + r ≤ c.grid.cellSide / 2
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith
private theorem mem_interior_cell {c : GridCell D} {r : ℝ} {f : InfiniteLattice.AmbientSpace → ℝ}
    (hs : SupportedInCell c r f) (x : InfiniteLattice.AmbientSpace) (hx : f x ≠ 0) : x ∈ interior c.cell := by
  refine (ReflectionPeriodicWeightsAsCellFunctions.mem_interior_cell_iff c.grid c.index x).mpr fun μ => ?_
  have e := far_from_both_walls hs hx μ; unfold gridCellCentre at e
  rw [show c.side = c.grid.cellSide from rfl, ← le_sub_iff_add_le, abs_le] at e
  constructor <;> linarith [hs.radius_pos, e.1, e.2]
private theorem dist_eq_euclidNormVec (x y : TestFunctions.EuclideanFourSpace) :
    dist x y = TorusMetric.euclidNormVec fun μ => x μ - y μ := by
  rw [EuclideanSpace.dist_eq]; simp [TorusMetric.euclidNormVec, Real.dist_eq, sq_abs]
private theorem isLocalizedSource_recentredAt {c : GridCell D} {r : ℝ} {f : InfiniteLattice.AmbientSpace → ℝ}
    (hs : SupportedInCell c r f) (Λ : NNReal) (hΛ : (Λ : ℝ) = TestFunctions.lipConstR4 f) :
    IsLocalizedSource c.side r (TestFunctions.uniformNorm f) Λ (recentredAt c f) where
  lipschitz := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, hΛ, dist_eq_euclidNormVec]
    simpa only [recentredAt, TestFunctions.lipConstR4, TestFunctions.euclidDistR4, Pi.sub_def,
      add_sub_add_left_eq_sub] using hs.lipschitz.bound
        (fun μ => gridCellCentre c μ + x μ) (fun μ => gridCellCentre c μ + y μ)
  abs_le x := abs_le_uniformNorm_of_supported hs.radius_pos hs.lipschitz hs.support_in_ball _
  exists_ball := by
    obtain ⟨y, hy⟩ := hs.support_in_ball
    refine ⟨WithLp.toLp 2 fun μ => y μ - gridCellCentre c μ, fun x hx => ?_⟩
    have e1 : TorusMetric.euclidNormVec ((fun μ => gridCellCentre c μ + x μ) - y) ≤ r := hy _ hx
    rw [dist_eq_euclidNormVec]
    convert e1 using 2
    funext μ; simp; ring
  away_from_faces x hx μ := by simpa only [add_sub_cancel_left] using far_from_both_walls hs hx μ
private theorem exists_site_eq_gridCellCentre (c : GridCell D) (κ : ℕ)
    (hside : c.side = (D.L : ℝ) ^ κ * D.mesh) (μ : Fin 4) : ∃ i : ℤ, D.mesh * (i : ℝ) = gridCellCentre c μ := by
  obtain ⟨i₀, hi⟩ := c.grid.origin_mem μ
  obtain ⟨m, hm⟩ : Odd (D.L ^ κ) := D.isAdmissible.1.pow; refine ⟨i₀ + (D.L : ℤ) ^ κ * c.index μ + m + 1, ?_⟩
  have hm' : (D.L : ℝ) ^ κ = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
  simp only [gridCellCentre, hi, hside]; push_cast; exact hm'.symm ▸ (by ring)
theorem sixteenCopyBoundForAdmissibleFlows_of_twoCellTorus (hS : reflectedMeanBoundOnTwoCellTorus)
    (hM : tiledMeanEqReflectedMeanStatement) : sixteenCopyBoundForAdmissibleFlows := by
  refine ResponseInTheExpansion.HoldsOnParameterFamiliesWith.mono hS fun T y h Ξ hΞ => ?_
  obtain ⟨A₀, hA, hsrc⟩ := h Ξ hΞ; refine ⟨A₀, hA, fun D hDL hdat c r f hs => ?_⟩
  let ℓ := T.stepParameters y; change D.L = ℓ.side at hDL
  have hall := hsrc D.β (D.K : ℕ) hdat
  -- The grid already provides the side in mesh units.
  let κ := (c.grid.q + ((D.K : ℕ) : ℤ)).toNat
  have hκ : (κ : ℤ) = c.grid.q + ((D.K : ℕ) : ℤ) := Int.toNat_of_nonneg (by linarith [c.grid.one_sub_K_le_q])
  have hcell : c.side = (D.L : ℝ) ^ κ * D.mesh := by
    simpa only [ReflectionGrid.cellRatio, Int.cast_pow, Int.cast_natCast] using! c.grid.cellSide_eq
  have hκ2 : 2 ≤ κ := by
    have h : D.mesh ≤ c.side / (D.L : ℝ) ^ 2 := c.hasAdmissibleSide.2
    rw [hcell, le_div_iff₀ (by positivity [D.one_lt_factor]), mul_comm] at h
    exact (pow_le_pow_iff_right₀ D.one_lt_factor).mp (le_of_mul_le_mul_right h D.mesh_pos)
  have ha : levelSpacing ℓ.side (D.K : ℕ) 0 = D.mesh := by
    simp [levelSpacing, ChessboardSetup.mesh, PeriodicLattice.meshSize, hDL]
  have hside : cellLength ℓ.side (D.K : ℕ) κ = c.side := by rw [hcell, cellLength, ha, hDL]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : NNReal, (Λ : ℝ) = TestFunctions.lipConstR4 f := ⟨⟨_, ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.lipConstR4_nonneg f⟩, rfl⟩
  have hsource : IsLocalizedSource (cellLength ℓ.side (D.K : ℕ) κ) r (TestFunctions.uniformNorm f) Λ
      (recentredAt c f) := hside.symm ▸ isLocalizedSource_recentredAt hs Λ hΛ
  have hr : r ≤ cellLength ℓ.side (D.K : ℕ) κ / 4 := hside.symm ▸ hs.radius_le
  obtain ⟨b, hb⟩ := hall κ hκ2 r _ Λ _ hs.radius_pos hr hsource
  choose i hi using exists_site_eq_gridCellCentre c κ hcell
  let z : TorusSite (2 * ℓ.side ^ κ) := fun μ => ((i μ : ℤ) : ZMod (2 * ℓ.side ^ κ))
  refine ⟨b, ?_⟩
  have key := hM ℓ.side D c κ 0 f b z hDL hκ (mem_interior_cell hs) fun μ => ⟨i μ, rfl, hi μ⟩
  have h1 := hb z; unfold ReflectedMeanBounded at h1
  rw [ha] at h1; show ‖tiledMean c.grid (cubicCounts D 0) c.cell _‖ ≤ _
  rw [key, Complex.norm_real, Real.norm_eq_abs]; refine h1.trans_eq ?_
  simp only [copyBound, radiusNorm, sourceNorm, hΛ]; norm_num; erw [hside]
end YangMills.Construction.SmallTorusCopies
