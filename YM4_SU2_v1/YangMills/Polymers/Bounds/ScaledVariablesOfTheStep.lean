import YangMills.Polymers.Bounds.ReferenceTrajectoryOfTheFlow
noncomputable section
open MeasureTheory
namespace YangMills.Construction.ScaledVariables
open BlockAverages ColdStepAtMirrorFrames ReferenceDensity TorusLumps
variable {F : BlockFrame}
def haarGapTail (u : ℝ) : ℝ :=
  -Real.log (2 / Real.pi * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) * Real.sqrt v * Real.sqrt (2 - u * v))
def haarGapShift (a l r : ℝ) : ℝ :=
  3 / 2 * Real.log r + haarGapTail (l ^ 2 / (a * Real.exp (Real.log r))) - haarGapTail (l ^ 2 / a)
def rescaledCellTerm (a ρ l : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) (ζ : StepVariable (finiteCells F)) : ℝ :=
  (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      ∫ v in (0 : ℝ)..1, (1 - v) * secondDerivAlong (chartedEnergyAtMinimizer a ρ V) ((v * l) • ζ)
        (bondVariation b (ζ b)) ζ else 0) -
    (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      haarGapShift a l ‖contourAverage (fieldAboveFrame true a ρ 0 V (l • ζ)) c‖) -
    ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (coordsAboveFrame true a ρ 0 V (l • ζ) b.1.1 b.1.2) else 0
def rescaledExponent (a ρ : ℝ) (f : LocalFamily) (ν l : ℝ) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) : ℝ := (∑ Y ∈ finiteCells F, rescaledCellTerm a ρ l Y V ζ) -
    ν * ∑ y ∈ sitesOfCells (finiteCells F) F.depth, centredExpansion true a ρ 0 f y (l • ζ) V
namespace ZeroScale
theorem integral_one_sub_mul (C : ℝ) : ∫ v in (0 : ℝ)..1, (1 - v) * C = 1 / 2 * C := by
  rw [intervalIntegral.integral_mul_const]; congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (show IntervalIntegrable (fun x : ℝ => x) volume 0 1 from continuous_id.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, integral_id]; norm_num
theorem cellTerm_sub_zero (a ρ : ℝ) (Y : F.Cell) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) : rescaledCellTerm a ρ 0 Y V ζ - rescaledCellTerm a ρ 0 Y V 0 =
      ∑ b : ↥(chordBonds (finiteCells F)), if enclosingCell b.1.1 = Y then
        1 / 2 * secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 (bondVariation b (ζ b)) ζ else 0 := by
  simp only [rescaledCellTerm, mul_zero, zero_smul, integral_one_sub_mul]
  have h0 (b : ↥(chordBonds (finiteCells F))) : secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0
      (bondVariation b ((0 : StepVariable (finiteCells F)) b)) 0 = 0 := by
    simp [secondDerivAlong]
  simp only [h0, mul_zero, ite_self, Finset.sum_const_zero]; ring
theorem sum_cellTerm_sub_zero (hfin : Finite F.Cell) (a ρ : ℝ) (V : F.GaugeField F.top)
    (hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAtMinimizer a ρ V)) 0) (ζ : StepVariable (finiteCells F)) :
    ∑ Y ∈ finiteCells F, rescaledCellTerm a ρ 0 Y V ζ - ∑ Y ∈ finiteCells F, rescaledCellTerm a ρ 0 Y V 0 =
      1 / 2 * secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 ζ ζ := by
  rw [← Finset.sum_sub_distrib]; simp only [cellTerm_sub_zero]; rw [Finset.sum_comm]
  have hs : ζ = ∑ b : FrameChordBond F, bondVariation b (ζ b) := funext fun x => by
    simp [bondVariation, Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ b : FrameChordBond F, secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 (bondVariation b (ζ b)) ζ =
      secondDerivAlong (chartedEnergyAtMinimizer a ρ V) 0 ζ ζ := by
    simp only [secondDerivAlong_of_differentiableAt _ _ _ _ hd, ← map_sum, ← hs]
  rw [← hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  have hmem (y : F.Cell) : y ∈ finiteCells F := by
    rw [ColdStepAtMirrorFrames.finiteCells, dif_pos hfin]; exact @Finset.mem_univ _ (Fintype.ofFinite _) y
  rw [Finset.sum_ite_eq, if_pos (hmem _)]
end ZeroScale

inductive StepLaw
  | tilted (ν : ℝ)
  | interpolated (τ : ℝ)
def stepLawExponent (a ρ lam x : ℝ) (f : LocalFamily) (V : F.GaugeField F.top) :
    StepLaw → StepVariable (finiteCells F) → ℝ
  | .tilted ν => stepExponent true a ρ x 0 f ν V
  | .interpolated τ => fun η => τ * stepExponent true a ρ x 0 f 0 V η + (1 - τ) * totalQuadratic lam x η
def rescaledLawExponent (a ρ lam : ℝ) (f : LocalFamily) (l : ℝ) (V : F.GaugeField F.top) :
    StepLaw → StepVariable (finiteCells F) → ℝ
  | .tilted ν => rescaledExponent a ρ f ν l V
  | .interpolated τ => fun ζ => τ * rescaledExponent a ρ f 0 l V ζ +
      (1 - τ) * (lam / 2 * ∑ b : FrameChordBond F, ‖ζ b‖ ^ 2)
def gaussianWeight (a ρ lam : ℝ) (f : LocalFamily) (V : F.GaugeField F.top) (law : StepLaw)
    (ζ : StepVariable (finiteCells F)) : ℝ :=
  Real.exp (-(rescaledLawExponent a ρ lam f 0 V law ζ - rescaledLawExponent a ρ lam f 0 V law 0))
def gaussianMean (a ρ lam : ℝ) (f : LocalFamily) (V : F.GaugeField F.top) (law : StepLaw) (H : StepVariable
    (finiteCells F) → ℝ) : ℝ := (∫ ζ, H ζ * gaussianWeight a ρ lam f V law ζ) / ∫ ζ, gaussianWeight a ρ lam f V law ζ
def rescaledCellRemainder (a ρ lam l : ℝ) (Y : F.Cell) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) : ℝ :=
  rescaledCellTerm a ρ l Y V ζ - lam / 2 * ∑ b : FrameChordBond F,
    if enclosingCell b.1.1 = Y then ‖ζ b‖ ^ 2 else 0
end YangMills.Construction.ScaledVariables
end
