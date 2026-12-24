import YangMills.Polymers.FreeEnergyDefs  import YangMills.Response.Observables.TestFunctionsAcrossTheLevels  import YangMills.Response.Observables.TowerAtTheParameters
namespace YangMills.Construction.FreeEnergies  open WeightedResponses
noncomputable abbrev FinePlaquetteFunction : Type := (Fin 4 → ℝ) → ℝ
noncomputable def fineWeight (f : FinePlaquetteFunction) (m : ℕ) : PlaquetteWeight m := fun p => f (LevelTestFunctions.barycenterCoord p)
