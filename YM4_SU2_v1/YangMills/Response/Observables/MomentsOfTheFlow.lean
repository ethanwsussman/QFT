import YangMills.Polymers.FreeEnergyDefs
import YangMills.Response.Observables.TestFunctionsAcrossTheLevels
import YangMills.Response.Observables.TowerAtTheParameters
noncomputable section
namespace YangMills.Construction.FreeEnergies
open StepSettings RenormalizationStepParameters TorusLumps TorusFields StepGas WeightedResponses ColdStepAtMirrorFrames
def AtResponseParameters (P : ParameterAssignment → ResponseParameters → ℝ → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ T : ParameterAssignment, T.coupling = a → T.side = L → T.Admissible → T.ColdStepHolds →
      T.HoldsFrom SelectedColdRegimeAt → T.rt ≤ rt₀ T.toChainParameters → C₀ ≤ T.derivBound → ∀ K : ResponseParameters,
      ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ExpansionHolds (T.stepParameters y) → P T K y
section Tower
variable {ℓ : TorusLumps.StepParameters}
structure ScoredStageTower (T : StageTower ℓ) where
  params : ResponseParameters
  setup : (u : ℕ) → ResponseSetup (T.stage u).toStepSetup
abbrev FinePlaquetteFunction : Type := (Fin 4 → ℝ) → ℝ
def fineWeight (f : FinePlaquetteFunction) (m : ℕ) : PlaquetteWeight m :=
  fun p => f (LevelTestFunctions.barycenterCoord p)
def ScoredStageTower.coeffs {T : StageTower ℓ} (S : ScoredStageTower T) : ℕ → ℝ := fun u => (S.setup u).coeff
end Tower
end YangMills.Construction.FreeEnergies
end
