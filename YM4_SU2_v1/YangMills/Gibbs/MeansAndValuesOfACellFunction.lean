import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori
namespace YangMills.Construction.AdmissibleConstants
open MeasureTheory ChessboardTori ReflectedCopies
open InfiniteLattice (periodicGibbsSet smearedEnergy)
def DistinctCellProductBound : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.HasAdmissibleSide →
    ∀ (n : ℕ) (k : Fin n → Fin 4 → ℤ), Function.Injective k → ∀ (F : Fin n → D.GaugeField → ℂ) (q : Fin n → ℝ),
    (∀ i, F i ∈ ReflectionGrid.cellObservables (D := D) (g.cell (k i))) → (∀ i, ∀ m' : ℕ+, 2 * g.cellSide ≤
    PeriodicLattice.torusSide D.L m' → (g.withExponent m').chessboardNormOfCell (g.cell (k i)) (F i) ≤ q i) →
    ∀ ν ∈ periodicGibbsSet D.L D.K D.β, ‖∫ U, ∏ i, F i U ∂ν‖ ≤ ∏ i, q i
theorem copyBound_nonneg_of_nonneg {A b l ϱ : ℝ} (hA : 0 ≤ A) (h : InfiniteLattice.AmbientSpace → ℝ) :
    0 ≤ copyBound A b l ϱ h :=
  mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _))
def CellFunctionMeanBounds : Prop := ∀ (D : ChessboardSetup) (A b : ℝ), 0 ≤ A → 0 ≤ b → CopyInequality D A b →
    ∀ (c : GridCell D) (ϱ : ℝ) (h : InfiniteLattice.AmbientSpace → ℝ), SupportedInCell c ϱ h →
      ∀ ν ∈ periodicGibbsSet D.L D.K D.β,
          let e := ∫ U, smearedEnergy h U ∂ν
          centredSmeared D h e ∈ ReflectionGrid.cellObservables (D := D) c.cell ∧
          ∀ m' : ℕ+, 2 * c.side ≤ PeriodicLattice.torusSide D.L m' →
            (c.grid.withExponent m').chessboardNormOfCell c.cell (centredSmeared D h e) ≤ 2 * copyBound A b c.side ϱ h
end YangMills.Construction.AdmissibleConstants
