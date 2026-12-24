import YangMills.Gibbs.Chessboard.TransferPicture
import YangMills.Gibbs.Chessboard.ChessboardFunctional
import YangMills.Lattice.Coordinates.SettingOfTheTorusBound
import YangMills.Gibbs.Reflection.OneInsertionAtOneCutoff
noncomputable section
open MeasureTheory

namespace YangMills.Construction.ReflectedCopies
open ChessboardTori
open InfiniteLattice (AmbientSpace)
variable {D : ChessboardSetup}
abbrev gridPeriods (g : ReflectionGrid D) (n : EvenIndexVector) : PeriodSubgroup D := g.boxPeriods n.coord n.two_le
def tiledIntegral (g : ReflectionGrid D) (n : EvenIndexVector) (S : Set AmbientSpace) (F : D.GaugeField → ℂ) : ℂ :=
  ∫ U, (∏ k ∈ n.indexBox, g.transportTo S (g.cell k) F ((gridPeriods g n).liftGaugeField U)) *
      Complex.exp (-(D.β : ℂ) * ((gridPeriods g n).wilsonAction U : ℂ)) ∂(gridPeriods g n).haarMeasure
def torusPartition (g : ReflectionGrid D) (n : EvenIndexVector) : ℝ :=
  ∫ U, Real.exp (-D.β * (gridPeriods g n).wilsonAction U) ∂(gridPeriods g n).haarMeasure
def tiledMean (g : ReflectionGrid D) (n : EvenIndexVector) (S : Set AmbientSpace) (F : D.GaugeField → ℂ) : ℂ :=
  tiledIntegral g n S F / (torusPartition g n : ℂ)
def cellCount (n : EvenIndexVector) : ℕ := n.indexBox.card
def cubicCounts (D : ChessboardSetup) (j : ℕ) : EvenIndexVector where
  coord _ := 2 * (D.L : ℤ) ^ j
  two_le _ := by
    have hL : 0 < (D.L : ℤ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) D.isAdmissible.2 : 0 < D.L)
    have h : 1 ≤ (D.L : ℤ) ^ j := Int.add_one_le_iff.mpr (pow_pos hL _); omega
  even _ := even_two_mul _
abbrev minimalCounts (D : ChessboardSetup) : EvenIndexVector := cubicCounts D 0
def torusPartitionRatio (g : ReflectionGrid D) (j : ℕ) : ℝ := torusPartition g (minimalCounts D) ^ (1 / 16 : ℝ) /
    torusPartition g (cubicCounts D j) ^ (1 / (cellCount (cubicCounts D j) : ℝ))
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies
open ChessboardTori
def TiledIntegralFallsWithPeriods : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.HasAdmissibleSide →
    ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S, ∀ j : ℕ,
      (tiledIntegral g (cubicCounts D j) S F).im = 0 ∧ 0 ≤ (tiledIntegral g (cubicCounts D j) S F).re ∧
      (tiledIntegral g (cubicCounts D j) S F).re ≤ (tiledIntegral g (minimalCounts D) S F).re ^ (D.L ^ j) ^ 4

def TiledMeanIsPeriodicExpectation : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    g.HasAdmissibleSide → ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := D) S, ∀ (m' : ℕ+) (j : ℕ),
    PeriodicLattice.torusSide D.L m' = 2 * (D.L : ℝ) ^ j * g.cellSide → (g.withExponent m').chessboardNormOfCell S F =
    ‖tiledMean g (cubicCounts D j) S F‖ ^ (1 / (cellCount (cubicCounts D j) : ℝ))

def ChessboardNormBoundedByMinimalTorus : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    g.HasAdmissibleSide → ∀ j : ℕ, 1 ≤ torusPartitionRatio g j ∧ ∀ S ∈ g.cellSet, ∀ F ∈ ReflectionGrid.cellObservables
    (D := D) S, ‖tiledMean g (cubicCounts D j) S F‖ ^ (1 / (cellCount (cubicCounts D j) : ℝ)) ≤
    torusPartitionRatio g j * ‖tiledMean g (minimalCounts D) S F‖ ^ (1 / 16 : ℝ)

open InfiniteLattice (AmbientSpace)
def copySize (A b l ρ : ℝ) : ℝ := A * Real.exp (b * l ^ 4 + b * TorusBound.logPos (1 / ρ) ^ (1 / 20 : ℝ))
def radiusNorm (ρ : ℝ) (f : AmbientSpace → ℝ) : ℝ :=
  max (TestFunctions.uniformNorm f) (min 1 ρ * TestFunctions.lipConstR4 f)
def copyBound (A b l ρ : ℝ) (f : AmbientSpace → ℝ) : ℝ := copySize A b l ρ * radiusNorm ρ f
variable {S : ChessboardSetup}
structure SupportedInCell (c : GridCell S) (ρ : ℝ) (f : AmbientSpace → ℝ) : Prop where
  radius_pos : 0 < ρ
  radius_le : ρ ≤ c.side / 4
  lipschitz : TestFunctions.IsLipschitzFor TestFunctions.euclidDistR4 f
  support_in_ball : ∃ y : AmbientSpace, ∀ x, f x ≠ 0 → x ∈ TestFunctions.closedBallR4 y ρ
  support_in_cell : ∀ x, f x ≠ 0 → x ∈ c.cell
  far_from_walls : ∀ x, f x ≠ 0 → ∀ z ∈ c.grid.walls, ρ ≤ TorusMetric.euclidNormVec (x - z)
def centredSmeared (S : ChessboardSetup) (f : AmbientSpace → ℝ) (κ : ℝ) : S.GaugeField → ℂ :=
  fun U => ReflectionsAndOneInsertion.complexSmeared S f U - (κ : ℂ)
def CopyInequality (S : ChessboardSetup) (A b : ℝ) : Prop := ∀ (c : GridCell S) (ρ : ℝ) (f : AmbientSpace → ℝ),
    SupportedInCell c ρ f → ∃ κ : ℝ, ∀ j : ℕ, (tiledMean c.grid (cubicCounts S j) c.cell (centredSmeared S f κ)).im =
    0 ∧ 0 ≤ (tiledMean c.grid (cubicCounts S j) c.cell (centredSmeared S f κ)).re ∧ (tiledMean c.grid
    (cubicCounts S j) c.cell (centredSmeared S f κ)).re ≤ copyBound A b c.side ρ f ^ cellCount (cubicCounts S j)
def SixteenCopyBound (S : ChessboardSetup) (A₀ b₀ : ℝ) : Prop :=
  ∀ (c : GridCell S) (ρ : ℝ) (f : AmbientSpace → ℝ), SupportedInCell c ρ f →
    ∃ κ : ℝ, ‖tiledMean c.grid (minimalCounts S) c.cell (centredSmeared S f κ)‖ ≤ copyBound A₀ b₀ c.side ρ f ^ 16
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies
open ChessboardTori
def TorusRatioBound (D : ChessboardSetup) (b₁ : ℝ) : Prop := ∀ g : ReflectionGrid D, g.HasAdmissibleSide → ∀ j : ℕ,
    torusPartitionRatio g j ≤ Real.exp (b₁ * g.cellSide ^ 4 + b₁ * TorusBound.logPos (1 / g.cellSide) ^ (1 / 20 : ℝ))
def SixteenCopiesImpliesInequality : Prop := ∀ (D : ChessboardSetup) (A₀ b₀ b₁ : ℝ), 0 ≤ A₀ → 0 ≤ b₀ → 0 ≤ b₁ →
    SixteenCopyBound D A₀ b₀ → TorusRatioBound D b₁ → CopyInequality D A₀ (b₀ + b₁)
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies
def CopySizeSmallRadius.Statement : Prop :=
  ∀ A v : ℝ, 0 ≤ A → 0 ≤ v → ∃ A' : ℝ, 0 ≤ A' ∧ ∀ l r : ℝ, 0 < l → l ≤ 1 → 0 < r → r ≤ 1 → copySize A v l r ≤ A' / r

open ChessboardTori
open InfiniteLattice (AmbientSpace)
def SmearedMemCellObservables : Prop :=
  ∀ (D : ChessboardSetup) (c : GridCell D) (ϱ : ℝ) (h : AmbientSpace → ℝ), SupportedInCell c ϱ h →
    ReflectionsAndOneInsertion.complexSmeared D h ∈ ReflectionGrid.cellObservables (D := D) c.cell
end YangMills.Construction.ReflectedCopies

namespace YangMills.Construction.ReflectedCopies.CopySizeSmallRadius
private theorem mul_le_mul_max_add_pow_twenty (b u : ℝ) (hb : 0 ≤ b) (hu : 0 ≤ u) : b * u ≤ b * max 1 b + u ^ 20 := by
  have hm : 0 ≤ b * max 1 b := mul_nonneg hb (le_trans zero_le_one (le_max_left 1 b))
  rcases le_total u (max 1 b) with h | h
  · have h1 : b * u ≤ b * max 1 b := mul_le_mul_of_nonneg_left h hb
    linarith [(pow_nonneg hu 20 : 0 ≤ u ^ 20)]
  · have h1 : (1 : ℝ) ≤ u := le_trans (le_max_left 1 b) h
    have h2 : b ≤ u := le_trans (le_max_right 1 b) h
    have h3 : u ^ 2 ≤ u ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
    linarith [(show b * u ≤ u ^ 2 by nlinarith)]
theorem holds : CopySizeSmallRadius.Statement := fun A b hA hb => by
  refine ⟨A * Real.exp (b + b * max 1 b), mul_nonneg hA (Real.exp_pos _).le, fun l ϱ hl hl1 hϱ hϱ1 => ?_⟩
  have hlog : 0 ≤ Real.log (1 / ϱ) := Real.log_nonneg ((one_le_div hϱ).mpr hϱ1)
  have ht : TorusBound.logPos (1 / ϱ) = Real.log (1 / ϱ) := max_eq_left hlog
  have hu : 0 ≤ Real.log (1 / ϱ) ^ (1 / 20 : ℝ) := Real.rpow_nonneg hlog _
  have hpow : (Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) ^ 20 = Real.log (1 / ϱ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num
  have hlin := mul_le_mul_max_add_pow_twenty b (Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) hb hu; rw [hpow] at hlin
  have hl4 : l ^ 4 ≤ 1 := pow_le_one₀ hl.le hl1; have hbl : b * l ^ 4 ≤ b := by nlinarith
  have hexp : Real.exp (b * l ^ 4 + b * Real.log (1 / ϱ) ^ (1 / 20 : ℝ)) ≤ Real.exp (b + b * max 1 b) * (1 / ϱ) := by
    have h1 : Real.exp (b + b * max 1 b) * (1 / ϱ) = Real.exp (b + b * max 1 b + Real.log (1 / ϱ)) := by
      rw [Real.exp_add _ (Real.log (1 / ϱ)), Real.exp_log (by positivity)]
    exact h1.symm ▸ Real.exp_le_exp.mpr (by linarith)
  unfold copySize; rw [ht]
  calc A * Real.exp (b * l ^ 4 + b * Real.log (1 / ϱ) ^ (1 / 20 : ℝ))
      ≤ A * (Real.exp (b + b * max 1 b) * (1 / ϱ)) := mul_le_mul_of_nonneg_left hexp hA
    _ = A * Real.exp (b + b * max 1 b) / ϱ := by ring
end YangMills.Construction.ReflectedCopies.CopySizeSmallRadius
