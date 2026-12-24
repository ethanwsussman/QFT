import YangMills.Response.Observables.CardinalityOfTorusBalls
import YangMills.Minimizers.Chains.PotentialsInAPatch
import YangMills.Polymers.Contours.MatchingClasses
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Gibbs.Tests.TuplesOfDisjointSupports
import YangMills.Response.Observables.PairsAtALevel
import YangMills.Response.States.BoxDefs
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.BoxGaussian
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps
open YangMills.Construction.BlockAverages hiding unitStep adjointAction
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {n : ℕ} [NeZero n]
variable (x o : TorusSite n) (i : Fin 4)
theorem supDist_add_unitStep_le_succ : supDist (x + unitStep n i) o ≤ supDist x o + 1 := by
  have h1 := supDist_triangle (x + unitStep n i) x o
  have h2 := supDist_add_unitStep_le x i; rw [supDist_comm] at h2; omega
theorem supDist_le_add_unitStep_succ : supDist x o ≤ supDist (x + unitStep n i) o + 1 := by
  have h1 := supDist_triangle x (x + unitStep n i) o
  have h2 := supDist_add_unitStep_le x i; omega
end YangMills.Construction.BoxGaussian
