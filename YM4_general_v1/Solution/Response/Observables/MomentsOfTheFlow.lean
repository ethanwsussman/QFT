import Solution.Polymers.FreeEnergyDefs  import Solution.Response.Observables.TestFunctionsAcrossTheLevels  import Solution.Response.Observables.TowerAtTheParameters  set_option autoImplicit false
namespace YangMills.Construction.FreeEnergies  open WeightedResponses
noncomputable abbrev FinePlaquetteFunction : Type := (Fin 4 → ℝ) → ℝ
noncomputable def fineWeight (f : FinePlaquetteFunction) (m : ℕ) : PlaquetteWeight m := fun p => f (LevelTestFunctions.barycenterCoord p)
