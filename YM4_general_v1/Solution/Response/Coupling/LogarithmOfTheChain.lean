import Solution.Polymers.Contours.GroundsAndGas  import Solution.Polymers.Frames.CalculusOfLocalTerms  import Solution.Polymers.Bounds.ReferenceAtParameters  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction  open scoped Topology  open BlockAverages TorusFields TorusLumps ReferenceDensity  namespace SlopeCoefficient  open ColdStepAtMirrorFrames
def stepLogAmplitude {F : BlockFrame} (g r : ℝ) (A : F.GaugeField F.top) : ℝ := -(1 / 2) * Real.log (chartedHessian g r A 0).det + (∑ e : FrameChordBond F, haarLogRatio (coordsAboveFrame true g r 0 A 0 e.1.1 e.1.2)) + 3 / 2 * ∑ c ∈ innerBonds (finiteCells F) F.top, Real.log ‖contourAverage (fieldAboveFrame true g r 0 A 0) c‖
def stepGaugeTotal (g r : ℝ) (L t : ℕ) : GaugeTotal := fun n A => stepLogAmplitude (F := torusFrame L t n) g r (readAtLevel (torusFrame L t n) (torusFrame L t n).top A) - stepLogAmplitude (F := torusFrame L t n) g r (readAtLevel (torusFrame L t n) (torusFrame L t n).top (trivialField n))
def minimizerOnFinerTorus (a ρ : ℝ) (L t n : ℕ) (V : TorusField n) : TorusField (n * L) := fun z i => fieldAboveFrame (F := torusFrame L t n) true a ρ 0 (readAtLevel (torusFrame L t n) (torusFrame L t n).top V) 0 (siteOfCoords (torusFrame L t n).depth fun k => ((z k).cast : ℤ)) i
end SlopeCoefficient  namespace RunningCouplingSlope  open RenormalizationStepParameters SlopeCoefficient
def torusSideBelow (L : ℕ) : ℕ → ℕ → ℕ
  | 0, N => N
  | s + 1, N => torusSideBelow L s (N * L)
def minimizerBelow (a ρ : ℝ) (L : ℕ) : (k s N : ℕ) → TorusField N → TorusField (torusSideBelow L s N)
  | _, 0, _, V => V
  | k, s + 1, N, V => minimizerBelow a ρ L (k - 1) s (N * L) (SlopeCoefficient.minimizerOnFinerTorus a ρ L (k - 1) N V)
def IsAdmissibleParametersAt (a : ℝ) (L : ℕ) : Prop := ∃ T : RenormalizationStepParameters.ParameterAssignment, T.Admissible ∧ T.coupling = a ∧ T.side = L
/-- The near-flat analysis uses the same cold-chain constants as the density estimates. -/
class HasColdData (a : ℝ) (L : ℕ) : Prop where
  witness : IsAdmissibleParametersAt a L
end RunningCouplingSlope  open RunningCouplingSlope SlopeCoefficient
/-- Add the centered logarithm at each level of the minimizing chain. -/ def SlopeCoefficient.chainLogarithm (a ρ : ℝ) (L k : ℕ) : GaugeTotal := fun N V => ∑ j ∈ Finset.range k, stepGaugeTotal a ρ L j (torusSideBelow L (k - (j+1)) N) (minimizerBelow a ρ L k (k - (j+1)) N V)
