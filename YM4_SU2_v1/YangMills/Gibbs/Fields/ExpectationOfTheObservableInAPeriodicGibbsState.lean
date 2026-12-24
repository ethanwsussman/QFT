import YangMills.Gibbs.Fields.HypercubicActions
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
import YangMills.Gibbs.Fields.ConnectedCorrelations
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Lattice.Coordinates.ObservablesAndTestNorms
noncomputable section
open MeasureTheory
namespace YangMills.Construction.InfiniteLattice
def basePlaquette (L K : ℕ) : LatticeCutoffPlaquette L K := ⟨0, 0, 1, by decide⟩
def meanFaceEnergy {L K : ℕ} (ν : Measure (RefinedGaugeField L K)) : ℝ := ∫ U, faceEnergy U (basePlaquette L K) ∂ν
def realRiemannSum (L K : ℕ) (F : AmbientSpace → ℝ) : ℝ :=
  (1 / 6) * ∑ μ : Fin 4, ∑ κ ∈ Finset.Ioi μ, refinedSpacing L K ^ 4 * ∑ᶠ x : LatticePoint (refinedSpacing L K),
      F ((x : AmbientSpace) + (refinedSpacing L K / 2) • (Pi.single μ 1 + Pi.single κ 1 : AmbientSpace))
def ExpectObservableEqRiemannMultiple {L K : ℕ} (ν : Measure (RefinedGaugeField L K)) (F : AmbientSpace → ℝ) : Prop :=
  (∫ U, smearedEnergy F U ∂ν) = meanFaceEnergy ν * ∑ᶠ p : LatticeCutoffPlaquette L K, F p.center ∧
    meanFaceEnergy ν * ∑ᶠ p : LatticeCutoffPlaquette L K, F p.center =
      6 * (refinedSpacing L K ^ 4)⁻¹ * meanFaceEnergy ν * realRiemannSum L K F
def PeriodicGibbsObservableExpectation : Prop :=
  (∀ (L : ℕ) (K : ℕ+) (β : ℝ), Conventions.IsAdmissibleBlockingFactor L → 0 < β →
    ∀ ν ∈ periodicGibbsSet L K β, (∀ p : LatticeCutoffPlaquette L K, ∫ U, faceEnergy U p ∂ν = meanFaceEnergy ν) ∧
      ∀ F ∈ compactTestFunctions, ExpectObservableEqRiemannMultiple ν F) ∧
  ∀ (L : ℕ), Conventions.IsAdmissibleBlockingFactor L → ∀ F : AmbientSpace → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      Filter.Tendsto (fun J : ℕ => realRiemannSum L J F) Filter.atTop (nhds (∫ x, F x))
end YangMills.Construction.InfiniteLattice
end
