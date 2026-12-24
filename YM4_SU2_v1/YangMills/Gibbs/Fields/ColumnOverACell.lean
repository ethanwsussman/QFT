import YangMills.Gibbs.Chessboard.GroupCoordinateByCoordinateProof
import YangMills.Gibbs.Fields.TransferOperatorWithAnInsertion
import YangMills.Foundations.Analysis.RightLimitsOfBounds
noncomputable section
namespace YangMills.Construction
open MeasureTheory ChessboardTori
open InfiniteLattice (AmbientSpace IsBoundedlyLocalizedIn upperAlgebra reflectionPairingRoot)

namespace ChessboardTori.ReflectionGrid
variable {D : ChessboardSetup} (G : ReflectionGrid D)

/-- A time column uses the same cells, transports and norms as the chessboard estimate. -/
abbrev tileObservables (k : Fin 4 → ℤ) := cellObservables (D := D) (G.cell k)
abbrev reflectedCopy (k k' : Fin 4 → ℤ) := G.transportTo (G.cell k) (G.cell k')
theorem edge_multiple : ∃ n : ℕ, 0 < n ∧ G.cellSide = (n : ℝ) * D.mesh := by
  have h := G.two_le_cellRatio; refine ⟨G.cellRatio.toNat, by omega, ?_⟩
  rw [G.cellSide_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ G.cellRatio)]
def chessboardNormAt (j : ℕ+) (k : Fin 4 → ℤ) (F : D.GaugeField → ℂ) : ℝ :=
  (G.withExponent j).chessboardNormOfCell (G.cell k) F
open Filter
open scoped ComplexConjugate
open InfiniteLattice (AmbientSpace timeAxis halfSpacingTimes timeReflect shift timeStep positiveMultiples)
variable (k : Fin 4 → ℤ)
def baseTime : ℝ := G.origin timeAxis + k timeAxis * G.cellSide
def wallTime (n : ℤ) : ℝ := G.baseTime k + n * G.cellSide
theorem wallTime_mem (n : ℤ) : ∃ i : ℤ, G.wallTime k n = D.mesh * ((i : ℝ) + 1 / 2) := by
  obtain ⟨i, hi⟩ := G.origin_mem timeAxis; obtain ⟨N, -, hN⟩ := G.edge_multiple
  change G.origin timeAxis = D.mesh * ((i : ℝ) + 1 / 2) at hi
  refine ⟨i + (k timeAxis + n) * N, ?_⟩; rw [wallTime, baseTime, hi, hN]
  push_cast; ring
def wallTimeHalf (n : ℤ) : halfSpacingTimes D.mesh :=
  ⟨G.wallTime k n, by
    obtain ⟨i, hi⟩ := G.wallTime_mem k n; refine ⟨2 * i + 1, ?_⟩
    rw [hi]; push_cast
    ring⟩
theorem wallTimeHalf_zero : (G.wallTimeHalf k 0 : ℝ) = G.baseTime k := by simp [wallTimeHalf, wallTime]
def stackReflect (n : ℤ) (B : D.GaugeField → ℂ) : D.GaugeField → ℂ :=
  fun U => conj ((timeReflect (G.wallTimeHalf k n)).actOn B U)
def edgeMultiple : positiveMultiples D.mesh := ⟨G.cellSide, G.edge_multiple⟩
def stackShift (i : ℤ) : D.LatticeSym := shift (i • timeStep G.edgeMultiple)
theorem stackShift_apply (i : ℤ) (x : AmbientSpace) : (G.stackShift i).toFun x =
      x + ((i : ℝ) * G.cellSide) • (Pi.single timeAxis 1 : AmbientSpace) := funext fun μ => by
  if h : μ = timeAxis then ?pos else simp [stackShift, shift, timeStep, edgeMultiple, Pi.single_eq_of_ne h]
  · subst h; simp [stackShift, shift, timeStep, edgeMultiple]
theorem stackShift_zero (A : D.GaugeField → ℂ) : (G.stackShift 0).actOn A = A := by
  simp only [stackShift, zero_smul, InfiniteLattice.shift_actOn_zero]
theorem stackShift_add (i i' : ℤ) (A : D.GaugeField → ℂ) :
    (G.stackShift (i + i')).actOn A = (G.stackShift i).actOn ((G.stackShift i').actOn A) := by
  simp only [stackShift, add_zsmul, InfiniteLattice.shift_actOn_add]
def stackIndex (i : ℤ) : Fin 4 → ℤ := k + (i - 1) • Pi.single timeAxis 1
theorem stackIndex_one : stackIndex k 1 = k := by simp [stackIndex]
def stackCopy (F : D.GaugeField → ℂ) (i : ℤ) : D.GaugeField → ℂ := G.reflectedCopy k (stackIndex k i) F
def stackProd (F : D.GaugeField → ℂ) (i₁ i₂ : ℤ) : D.GaugeField → ℂ :=
  fun U => ∏ i ∈ Finset.Icc i₁ i₂, G.stackCopy k F i U
theorem stackProd_empty (F : D.GaugeField → ℂ) (i₁ : ℤ) :
    G.stackProd k F i₁ (i₁ - 1) = 1 := funext fun U => by simp [stackProd]
def stackCorrelation (μ : MeasureTheory.Measure D.GaugeField) (F A : D.GaugeField → ℂ) (n : ℕ) : ℂ :=
  ∫ U, G.stackReflect k 0 A U * G.stackProd k F 1 (2 * n) U * (G.stackShift (2 * n)).actOn A U ∂μ
def stackSlab (i₁ i₂ : ℤ) : Set AmbientSpace :=
  {x | G.wallTime k (i₁ - 1) < x timeAxis ∧ x timeAxis < G.wallTime k i₂}
def StackCopiesMove (F : D.GaugeField → ℂ) : Prop := G.stackCopy k F 1 = F ∧
    (∀ n i : ℤ, G.stackReflect k n (G.stackCopy k F i) = G.stackCopy k F (2 * n + 1 - i)) ∧ (∀ m i₁ i₂ : ℤ,
    i₁ ≤ i₂ + 1 → (G.stackShift (2 * m)).actOn (G.stackProd k F i₁ i₂) = G.stackProd k F (i₁ + 2 * m) (i₂ + 2 * m)) ∧
    ∀ i₁ i₂ : ℤ, i₁ ≤ i₂ + 1 → IsBoundedlyLocalizedIn (G.stackSlab k i₁ i₂) (G.stackProd k F i₁ i₂)
end ChessboardTori.ReflectionGrid

namespace MultipleReflections
def CellObservableBetweenHalfSpaces : Prop := ∀ (D : ChessboardSetup) (μ : Measure D.GaugeField), μ ∈
    InfiniteLattice.periodicGibbsSet D.L D.K D.β → ∀ (G : ReflectionGrid D) (k : Fin 4 → ℤ), ∀ F ∈
    G.tileObservables k, ∀ A ∈ upperAlgebra (G.wallTimeHalf k 0), ∀ B ∈ upperAlgebra (G.wallTimeHalf k 0), ∀ q : ℝ,
    (∀ j : ℕ+, G.chessboardNormAt j k F ≤ q) → ‖∫ U, G.stackReflect k 0 B U * F U * (G.stackShift 1).actOn A U ∂μ‖ ≤
    q * reflectionPairingRoot μ (G.wallTimeHalf k 0) B * reflectionPairingRoot μ (G.wallTimeHalf k 0) A
end MultipleReflections
end YangMills.Construction
end
