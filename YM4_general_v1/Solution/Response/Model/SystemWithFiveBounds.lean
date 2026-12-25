import Solution.Gibbs.Chessboard.ChessboardBoundOfAFamilyProof  import Solution.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof  import Solution.Gibbs.Reflection.ReconstructionOfAFunctional  set_option autoImplicit false
namespace YangMills.Construction  open Set  open InfiniteLattice (AmbientSpace halfSpacingTimes timeAxis)  open ChessboardTori (ReflectionGrid GridCell)  noncomputable section  namespace ReflectionsAndOneInsertion
def timeUnitVec : AmbientSpace := ChessboardTori.coordVec timeAxis
end ReflectionsAndOneInsertion  namespace ChessboardTori.GridCell  open ReflectionsAndOneInsertion  variable {D : ChessboardSetup} (c : GridCell D)
def baseTime : halfSpacingTimes D.mesh := ⟨c.bottomTime, by
    obtain ⟨i, hi⟩ := c.grid.origin_mem timeAxis
    refine ⟨2 * i + 1 + 2 * c.grid.cellRatio * c.index timeAxis, ?_⟩
    simp only [bottomTime, centre, side, ReflectionGrid.cellCentre, hi, c.grid.cellSide_eq]; push_cast
    ring⟩
def timeStep (i : ℤ) : InfiniteLattice.LatticePoint D.mesh := ⟨((i : ℝ) * c.side) • timeUnitVec, Pi.single timeAxis (i * c.grid.cellRatio), fun μ => by
    open Classical in rcases Decidable.em (μ = timeAxis) with rfl | h
    · simp [timeUnitVec, ChessboardTori.coordVec, side, c.grid.cellSide_eq]; ring
    · simp [timeUnitVec, ChessboardTori.coordVec, Pi.single_eq_of_ne h]⟩
def timeShift (i : ℤ) : D.LatticeSym := InfiniteLattice.shift (c.timeStep i)
end ChessboardTori.GridCell  end  end YangMills.Construction  section  open Filter MeasureTheory Set  noncomputable section  namespace YangMills.Construction.SystemsWithFiveBounds  open InfiniteLattice (AmbientSpace)
theorem sharpNormR4_nonneg (M : ℝ) (f : AmbientSpace → ℝ) : 0 ≤ TestFunctions.sharpNormR4 M f := le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _)
structure BoundConstants where
  aStar : ℝ
  sepExponent : ℕ
  ballConst : ℝ → ℝ
  factorialExponent : ℝ
  insertionConst : ℝ
  insertionExponent : ℝ
  insertionRadiusRatio : ℝ
structure BoundConstants.Admissible (N : BoundConstants) : Prop where
  aStar_pos : 0 < N.aStar
  ballConst_pos : ∀ R : ℝ, 0 < R → 0 < N.ballConst R
  factorialExponent_nonneg : 0 ≤ N.factorialExponent
  insertionConst_nonneg : 0 ≤ N.insertionConst
  insertionExponent_nonneg : 0 ≤ N.insertionExponent
  insertionRadiusRatio_mem : N.insertionRadiusRatio ∈ Ioc (0 : ℝ) (1 / 4)
def BoundConstants.momentBound (N : BoundConstants) (n : ℕ) (d R : ℝ) : ℝ := (N.aStar * max 1 (d ^ (-(N.sepExponent : ℤ))) * N.ballConst R) ^ n * (n.factorial : ℝ) ^ N.factorialExponent
