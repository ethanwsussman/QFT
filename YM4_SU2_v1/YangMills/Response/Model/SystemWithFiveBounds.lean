import YangMills.Response.Bounds.ConditionsOnTheAdmissibleConstants
import YangMills.Gibbs.Reflection.OneInsertionAtOneCutoff
import YangMills.Gibbs.Reflection.ReflectionsObservablesAndCellData
open Filter MeasureTheory Set
noncomputable section
namespace YangMills.Construction.SystemsWithFiveBounds
open TestFunctions (IsLipschitzFor closedBallR4 euclidDistR4 sharpNormR4)
open InfiniteLattice (AmbientSpace localObsAbove periodicGibbsSet reflectionSeminorm timeConj)
open ChessboardTori (GridCell)
open ReflectionsAndOneInsertion (complexSmeared)
theorem sharpNormR4_nonneg (M : ℝ) (f : AmbientSpace → ℝ) : 0 ≤ sharpNormR4 M f :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _)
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
def BoundConstants.momentBound (N : BoundConstants) (n : ℕ) (d R : ℝ) : ℝ :=
  (N.aStar * max 1 (d ^ (-(N.sepExponent : ℤ))) * N.ballConst R) ^ n * (n.factorial : ℝ) ^ N.factorialExponent
def asymptoticFreedomSlope : ℝ := 11 * 2 ^ 2 / (12 * Real.pi ^ 2)
structure BoundsHoldAt (F : StatedSideFamily) (N : BoundConstants) : Prop where
  admissible_constants : N.Admissible
  ball_le : ∀ (K : ℕ+) (β : ℝ), F.IsBoundedFlow K β →
    AdmissibleConstants.BallClusterBoundInStates F.L F.M K β N.momentBound
  insertion_le : ∀ (D : ChessboardTori.ChessboardSetup), D.L = F.L → F.IsBoundedFlow D.K D.β →
    ∀ (c : GridCell D) (h : AmbientSpace → ℝ), IsLipschitzFor euclidDistR4 h →
      tsupport h ⊆ closedBallR4 c.centre (N.insertionRadiusRatio * c.side) → c.side ≤ 1 →
      ∀ ρ ∈ periodicGibbsSet D.L D.K D.β, ∀ ν ∈ periodicGibbsSet D.L D.K D.β,
      ∀ P ∈ localObsAbove c.baseTime, ∀ Q ∈ localObsAbove c.baseTime,
        ‖∫ U, timeConj c.baseTime Q U * (complexSmeared D h U - ∫ V, complexSmeared D h V ∂ν) *
            (c.timeShift 1).actOn P U ∂ρ‖ ≤
          N.insertionConst * c.side ^ (-N.insertionExponent) * sharpNormR4 F.M h *
            reflectionSeminorm ρ c.baseTime Q * reflectionSeminorm ρ c.baseTime P
end YangMills.Construction.SystemsWithFiveBounds
end
