import YangMills.Polymers.Contours.SharesAreACurvatureFamily
import YangMills.Polymers.Frames.FamiliesOnFramesAndTori
import YangMills.Polymers.Frames.CutoffsAtAColdStep
noncomputable section
open MeasureTheory
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames TorusLumps ShareFamilies
namespace ReferenceDensity
variable {F : BlockFrame}
def chartedEnergyAtMinimizer (a ρ : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ :=
  chartedEnergy a (coordsAboveFrame true a ρ 0 V η) V
abbrev ChartCoord (F : BlockFrame) : Type := (FrameChordBond F) × Fin 3
def chartedHessian (a ρ : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    Matrix (ChartCoord F) (ChartCoord F) ℝ := fun i j => secondDerivAlong (chartedEnergyAtMinimizer a ρ V) η
    (bondVariation i.1 (EuclideanSpace.single i.2 1)) (bondVariation j.1 (EuclideanSpace.single j.2 1))
def hessianCellShare (a ρ lam : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) (τ : ℝ) : ℝ :=
  ∑ i : ChartCoord F, if enclosingCell i.1.1.1 = Y then
    ((chartedHessian a ρ V 0 - lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ)) *
      (τ • chartedHessian a ρ V 0 + (1 - τ) • lam • (1 : Matrix (ChartCoord F) (ChartCoord F) ℝ))⁻¹) i i
    else 0
def stepDensity (a ρ lam : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) : ℝ :=
  -(1 / 2) * (∫ τ in (0 : ℝ)..1, hessianCellShare a ρ lam Y V τ) +
    3 / 2 * (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      Real.log ‖contourAverage (fieldAboveFrame true a ρ 0 V 0) c‖) +
    ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (coordsAboveFrame true a ρ 0 V 0 b.1.1 b.1.2) else 0
def stepDensityFamily (a ρ lam : ℝ) (L t : ℕ) : LocalDensity :=
  densityOfTopFamily L t fun _ Y V => stepDensity a ρ lam Y V
def oneLoopCoefficient (a ρ lam : ℝ) (L t : ℕ) : ℝ := curvatureCoefficient (stepDensityFamily a ρ lam L t)
end ReferenceDensity
end YangMills.Construction
end
