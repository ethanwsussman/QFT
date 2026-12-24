import YangMills.Expansion.Observables.CalculusOfTwoMoves
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages ColdStepAtMirrorFrames ReferenceDensity RenormalizationStepParameters TorusComparison Estimates ChartResponse
  SecondOrderMoves ChartLipschitz
namespace StepDensityLocality
variable {F F' : BlockFrame} in
theorem _root_.YangMills.SharedProofs.add_siteOfCoords_zero (G : BlockFrame) (Z : G.Cell) : Z + siteOfCoords G.top (0 : Fin 4 → ℤ) = Z := funext fun i => by
  simp [siteOfCoords]
-- Parts
theorem abs_log_le_one {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : |Real.log x| ≤ 1 := by
  have := abs_log_sub_log_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1); rw [Real.log_one, sub_zero] at this
  refine this.trans ?_; rw [abs_of_nonpos (by linarith)]; linarith
end StepDensityLocality
end YangMills.Construction.RunningCouplingSlope
