import YangMills.Response.Observables.CostsHaveKernelsAboveTheFrames
noncomputable section
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation
namespace WeightedResponses
variable {F : BlockFrame}
namespace ColdHalfLaw
variable (Q : ColdHalfLaw)
def sumOverBlock (Y : F.Cell) (u : (FrameChordBond F) → ℝ) : ℝ :=
  open Classical in ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then u b else 0
def cutoffTerm (Y : F.Cell) : AboveFrames F := fun η _ => sumOverBlock Y fun b => ‖η b‖ * deriv Q.cutoff ‖η b‖
/-- Group both non-Gaussian corrections by their source cell before taking
the radial derivative. The dilation now acts on the entire field. -/
def correction (Y : F.Cell) : AboveFrames F := fun η V =>
  Q.blockGapTerms Y η V + interpolatedBlockExpansion 1 Q.a Q.chartRadius Q.mirrorRadius Q.family Y η V
def correctionTerm (Y : F.Cell) : AboveFrames F := fun η V => fderiv ℝ (fun ζ => Q.correction Y ζ V) η η
open Classical in
def blockMask (Y : F.Cell) : StepVariable (finiteCells F) →L[ℝ] StepVariable (finiteCells F) :=
  ContinuousLinearMap.pi fun b => if enclosingCell b.1.1 = Y then ContinuousLinearMap.proj b else 0
/-- Remove each share's linear term and put the total force at the origin
back on its own bonds. Only the latter force is small. -/
def slopeTerm (Y : F.Cell) : AboveFrames F := fun η V =>
  Q.coupling * (fderiv ℝ (fun ζ => Q.blockCost Y ζ V) η η -
    2 * (Q.blockCost Y η V - Q.blockCost Y 0 V) + fderiv ℝ (fun ζ => Q.blockCost Y ζ V) 0 η -
    fderiv ℝ (fun ζ => Q.totalCost ζ V) 0 (blockMask Y η))
def dilationRemainder (Y : F.Cell) (V : F.GaugeField F.top) : ℝ :=
  1 / (2 * Q.coupling) * Q.expectation V fun η => - Q.cutoffTerm Y η V + Q.correctionTerm Y η V - Q.slopeTerm Y η V
end ColdHalfLaw
def dilationIdentityAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (f : LocalFamily)
    (F : BlockFrame) (V : F.GaugeField F.top), IsAdmissibleAt T t x f F V →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → x * (coldHalfLawAt T x f).expectation V
    (fun η => (coldHalfLawAt T x f).totalCost η V - (coldHalfLawAt T x f).totalCost 0 V) = 3 /
    2 * ((chordBonds (finiteCells F)).card : ℝ) + x * ∑ Y ∈ finiteCells F, (coldHalfLawAt T x f).dilationRemainder Y V
def dilationIdentity : Prop := EventuallyInParameters dilationIdentityAt
end WeightedResponses
end YangMills.Construction
end
