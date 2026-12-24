import YangMills.Gibbs.Chessboard.StandingConventions
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
noncomputable section
open MeasureTheory

namespace YangMills.Construction.SeparatedMoments
open TestFunctions ChessboardTori
open InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergy)
def fineConstant (L : ℕ) (A b R : ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  10 * 2 ^ 53 * (L : ℝ) ^ 5 * A * Real.exp (b + b ^ ((20 : ℝ) / 19)) * (1 + R) ^ 4 * ((n : ℝ) / d) ^ 5
def coarseConstant (L : ℕ) (R : ℝ) (n : ℕ) (d : ℝ) : ℝ := 24 * 2 ^ 40 * (L : ℝ) ^ 12 * ((n : ℝ) / d) ^ 4 * (1 + R) ^ 4
def IsMaximalScalePower (L : ℕ) (d l : ℝ) : Prop := (∃ j : ℤ, l = (L : ℝ) ^ j) ∧ l ≤ d / 8 ∧ d / 8 < L * l
structure CentredMomentBound (D : ChessboardSetup) (M R d G : ℝ) (n : ℕ) : Prop where
  gibbs_bound : ∀ ν ∈ periodicGibbsSet D.L D.K D.β, ∀ ρ ∈ periodicGibbsSet D.L D.K D.β, ∀ f : Fin n → AmbientSpace → ℝ,
    (∀ i, IsLipschitzFor euclidDistR4 (f i)) → (∀ i, ∃ x, tsupport (f i) ⊆ closedBallR4 x R) →
    HasSeparatedSupportsR4 f d → ∀ J : Finset (Fin n), J.Nonempty →
      |∫ U, ∏ i ∈ J, (smearedEnergy (f i) U - ∫ V, smearedEnergy (f i) V ∂ρ) ∂ν| ≤ ∏ i ∈ J, G * sharpNormR4 M (f i)

def CoarseCaseMomentBound : Prop := ∀ (D : ChessboardSetup) (M R d l : ℝ) (n : ℕ), 1 ≤ M → 0 < R → 0 <
    d → d ≤ 1 → 1 ≤ n → IsMaximalScalePower D.L d l → l / D.mesh < max (2 ^ 6 * (n : ℝ)) ((D.L : ℝ) ^ 2) →
    CentredMomentBound D M R d (coarseConstant D.L R n d) n
end YangMills.Construction.SeparatedMoments
