import YangMills.Response.Bounds.TheBoundsOnEverySide
import YangMills.Gibbs.Fields.GeneratingFunctionsAndConnectedFunctionsOfAMeasureAndOfATorus
import YangMills.Response.Bounds.NumbersOfTheSystem
namespace YangMills.Construction.AdmissibleConstants
open MeasureTheory TestFunctions
open InfiniteLattice (AmbientSpace periodicGibbsSet smearedEnergyCumulant smearedEnergy)
/-- The copy estimate controls the full product for any centering state.
Only the connected estimate used for rotations needs the extra factorial. -/
def BallClusterBoundInStates (L : ℕ) (M : ℝ) (K : ℕ+) (β : ℝ) (C : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ν ∈ periodicGibbsSet L K β, ∀ n : ℕ, 1 ≤ n → ∀ R d : ℝ, 0 < R → 0 < d →
    ∀ f : Fin n → AmbientSpace → ℝ, (∀ i, IsLipschitzFor euclidDistR4 (f i)) →
      (∀ i, ∃ x, tsupport (f i) ⊆ closedBallR4 x R) → HasSeparatedSupportsR4 f d →
        (2 ≤ n → ‖smearedEnergyCumulant ν f‖ ≤ (n.factorial : ℝ) * C n d R * ∏ i, sharpNormR4 M (f i)) ∧
        ∀ ν' ∈ periodicGibbsSet L K β,
          |∫ U, ∏ i, (smearedEnergy (f i) U - ∫ V, smearedEnergy (f i) V ∂ν') ∂ν| ≤ C n d R * ∏ i, sharpNormR4 M (f i)
def ClusterConditions (L : ℕ) (M : ℝ) (IsBoundedFlow : ℕ+ → ℝ → Prop) (A b : ℝ) : Prop :=
  ∀ K β, IsBoundedFlow K β → BallClusterBoundInStates L M K β (momentBound L A b)
end YangMills.Construction.AdmissibleConstants
