import YangMills.Polymers.Frames.AxialRotationsOfATop
import YangMills.Polymers.Frames.ParametersOfTheColdStep
import YangMills.Polymers.Frames.CutoffsAtAColdStep
namespace YangMills.Construction.ColdStepAtMirrorFrames
def CutoffFactorIsRadialCutoff : Prop :=
  ∀ (ρ : ℝ) (p : ℝ → ℝ), 0 < ρ → IsCutoff ρ p → IsRadialCutoff ρ fun u => cutoffFactor ρ p (max u 0)
theorem cutoff_mono {ρ : ℝ} {p : ℝ → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < ρ) :
    p a ≤ p b := by
  refine (hp.convex.le_max_of_mem_Icc (x := 0) (y := b) (z := a)
    ⟨le_rfl, hρ⟩ ⟨ha.trans hab, hb⟩ ⟨ha, hab⟩).trans (max_le ?_ le_rfl)
  rw [hp.vanish_small 0 le_rfl (by positivity)]; exact hp.nonneg_of_lt (ha.trans hab) hb

def BallCovarianceBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (p : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsCutoff ρ p → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    ∀ f g : BondField ι → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      |ballCovariance (cutoffFactor ρ p) Ψ f g| ≤ m⁻¹ * ∑ b, ∑ b',
        ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm f b) * Real.exp (-(κ * d b b')) *
          ballL2Norm (cutoffFactor ρ p) Ψ (bondGradNorm g b')
noncomputable section
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def imaginaryCoords (X : imaginaryQuaternions) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(X : Quaternion ℝ).imI, (X : Quaternion ℝ).imJ, (X : Quaternion ℝ).imK]
def adjointStepVariable (γ : F.Cell → UnitQuaternion) (η : StepVariable (finiteCells F)) : StepVariable
    (finiteCells F) := fun b => imaginaryCoords (adjointAction (γ (enclosingCell b.1.1)) (toImaginary (η b)))
def fieldOverFrameAt (w : F.Site F.depth × Fin 4 → F.GaugeField F.top → imaginaryQuaternions) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : F.GaugeField F.depth :=
  chartedField (fun x i => w (x, i) V + stepCoordinates η x i) V
def GaugeCovarianceOfFrame : Prop :=
  (∀ (F : BlockFrame) (w : F.Site F.depth × Fin 4 → F.GaugeField F.top → imaginaryQuaternions) (V : F.GaugeField F.top)
      (γ : F.Cell → UnitQuaternion) (η : StepVariable (finiteCells F)), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) →
      (∀ b ∈ chordBonds (finiteCells F), w b (gaugeTransform γ V) = adjointAction (γ (enclosingCell b.1)) (w b V)) →
      fieldOverFrameAt w (gaugeTransform γ V) (adjointStepVariable γ η) =
        gaugeTransform (fun x => γ (enclosingCell x)) (fieldOverFrameAt w V η)) ∧
  (∀ (F : BlockFrame) (j k : ℕ) (G G' : F.GaugeField j → ℝ) (V : F.GaugeField j) (γ : F.Site j → UnitQuaternion)
      (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions),
      (∀ᶠ τ in nhds (0 : Fin k → ℝ), G' (gaugeTransform γ (leftTranslate (bondSpread c X τ) V)) =
        G (leftTranslate (bondSpread c X τ) V)) →
      bondDeriv G V c X = bondDeriv G' (gaugeTransform γ V) c fun l => adjointAction (γ (c l).1) (X l)) ∧
  ∀ (F : BlockFrame) (γ : F.Cell → UnitQuaternion) (η : StepVariable (finiteCells F)) (b : FrameChordBond F),
    ‖adjointStepVariable γ η b‖ = ‖η b‖
def AdjointActionLinearIsometry : Prop := ∀ g : UnitQuaternion, ∃ A : EuclideanSpace ℝ
    (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ v, toImaginary (A v) = adjointAction g (toImaginary v)

abbrev NearUniformCellExpansionBounds (T : StepParameters) (x : ℝ) (f : LocalFamily) (F : BlockFrame)
    (V : F.GaugeField F.top) (star : Bool) (Y : F.Cell)
    (rotate : (Fin 2 → F.Site F.top × Fin 4) → (Fin 2 → imaginaryQuaternions) → Fin 2 → imaginaryQuaternions :=
      fun _ X => X) : Prop :=
  (∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
    |cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y η V| ≤
      2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate T.blockIndex) ∧
  (∀ (η : StepVariable (finiteCells F)) (c : Fin 1 → F.Site F.top × Fin 4) (X : Fin 1 → imaginaryQuaternions),
    (∀ b, ‖η b‖ ≤ T.ballRadius) → AreUnitVectors X → bondListDistance Y c ≤ T.blockIndex →
    |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y η) V c X| ≤
      2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex)) ∧
  ∀ (η : StepVariable (finiteCells F)) (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions),
    (∀ b, ‖η b‖ ≤ T.ballRadius) → AreUnitVectors X → bondListDistance Y c ≤ T.blockIndex →
    |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y η) V c X -
      bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y 0) (uniformField F F.top) c (rotate c X)| ≤
      2⁻¹ ^ 10 * T.E / torusDecayFactor T.L T.decayRate (2 * T.blockIndex)
abbrev AxialCellExpansionBounds (T : StepParameters) (x : ℝ) (f : LocalFamily) (F : BlockFrame)
    (V : F.GaugeField F.top) (star : Bool) : Prop :=
  ∀ Y, NearUniformCellExpansionBounds T x f F V star Y (axialGaugeRotated V Y)
open scoped Quaternion
def AxialGaugeBondBound : Prop :=
  ∀ (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell) (s : ℝ) (r : ℕ), (∀ i, 2 * r + 2 < F.extent i) →
    0 < s → IsSmallCurvature s V → ∀ b : (Fin 4 → ℤ) × Fin 4, BondWithinRadius r b →
      ‖((gaugeTransform (axialGaugeHolonomy V Y) V (Y + siteOfCoords F.top b.1) b.2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 3 * r * s
def blockConstantGauge (γ : F.Cell → UnitQuaternion) : F.Site F.depth → UnitQuaternion := fun x => γ (enclosingCell x)
structure ChartEquivariance (F : BlockFrame) (a : ℝ) : Prop where
  energy_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion) (W : F.GaugeField F.depth) (V : F.GaugeField F.top),
    blockEnergy a (finiteCells F) F.depth (gaugeTransform (blockConstantGauge γ) W) (gaugeTransform γ V) =
      blockEnergy a (finiteCells F) F.depth W V
  chartedField_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
    chartedField (fun x i => adjointAction (γ (enclosingCell x)) (w x i)) (gaugeTransform γ V) =
      gaugeTransform (blockConstantGauge γ) (chartedField w V)
  norm_contourAverage_gaugeTransform : ∀ (γ : F.Cell → UnitQuaternion) (W : F.GaugeField F.depth)
    (c : F.Site F.top × Fin 4),
    ‖contourAverage (gaugeTransform (blockConstantGauge γ) W) c‖ = ‖contourAverage W c‖
  energy_translate : ∀ (h : F.Cell) (W : F.GaugeField F.depth) (V : F.GaugeField F.top),
    blockEnergy a (finiteCells F) F.depth (translateField (cellCentre F.depth h) W) (translateField h V) =
      blockEnergy a (finiteCells F) F.depth W V
  chartedField_translate : ∀ (h : F.Cell) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
    chartedField (fun x i => w (x - cellCentre F.depth h) i) (translateField h V) =
      translateField (cellCentre F.depth h) (chartedField w V)
  contourAverage_translate : ∀ (h : F.Cell) (W : F.GaugeField F.depth) (c : F.Site F.top × Fin 4),
    contourAverage (translateField (cellCentre F.depth h) W) c = contourAverage W (c.1 - h, c.2)
  chordBonds_translate : ∀ (h : F.Cell) (b : F.Site F.depth × Fin 4),
    (b.1 + cellCentre F.depth h, b.2) ∈ chordBonds (finiteCells F) ↔ b ∈ chordBonds (finiteCells F)
  enclosingCell_translate : ∀ (h : F.Cell) (x : F.Site F.depth),
    enclosingCell (x + cellCentre F.depth h) = enclosingCell x + h
  depth_sites : ∀ x : F.Site F.depth, x ∈ sitesOfCells (finiteCells F) F.depth
  top_bonds : ∀ c : F.Site F.top × Fin 4, c ∈ innerBonds (finiteCells F) F.top
  mem_chordBonds_of_not_tree : ∀ b : F.Site F.depth × Fin 4, ¬ IsAxialTreeBond b → b ∈ chordBonds (finiteCells F)
theorem ChartEquivariance.gauge_on_chords {a : ℝ} (H : ChartEquivariance F a) (γ : F.Cell → UnitQuaternion)
    (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (hw : ∀ b ∈ chordBonds (finiteCells F), w' b.1 b.2 = adjointAction (γ (enclosingCell b.1)) (w b.1 b.2)) :
    chartedField w' (gaugeTransform γ V) = gaugeTransform (blockConstantGauge γ) (chartedField w V) := by
  rw [← H.chartedField_gaugeTransform]
  exact chartedField_eq_of_agree_off_tree _ fun x i ht => hw (x, i) (H.mem_chordBonds_of_not_tree _ ht)
theorem ChartEquivariance.translate_on_chords {a : ℝ} (H : ChartEquivariance F a) (h : F.Cell)
    (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (hw : ∀ b ∈ chordBonds (finiteCells F), w' (b.1 + cellCentre F.depth h) b.2 = w b.1 b.2) :
    chartedField w' (translateField h V) = translateField (cellCentre F.depth h) (chartedField w V) := by
  rw [← H.chartedField_translate]; refine chartedField_eq_of_agree_off_tree _ fun x i ht => ?_
  have hm := H.chordBonds_translate h (x - cellCentre F.depth h, i); simp only [sub_add_cancel] at hm
  simpa only [sub_add_cancel] using hw _ (hm.mp (H.mem_chordBonds_of_not_tree _ ht))
def chartEquivarianceStatement : Prop :=
  ∀ (F : BlockFrame) (a : ℝ), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → ChartEquivariance F a
open scoped Classical
def adjointMap (g : UnitQuaternion) : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions where
  toFun := adjointAction g
  map_add' u v := Subtype.ext (by simp [adjointAction, mul_add, add_mul])
  map_smul' c v := Subtype.ext (by simp [adjointAction])
def IsForwardOriented (m : ℕ) (z : (reflectedFrame F m).Cell) (i : Fin 4) : Prop :=
  reflectCoord m ((z i).valMinAbs + 1) = reflectCoord m (z i).valMinAbs + 1
def sourceOffset (m : ℕ) (z : (reflectedFrame F m).Cell) (i : Fin 4) : Fin 4 → ℤ :=
  if IsForwardOriented m z i then fun l => reflectCoord m (z l).valMinAbs
  else fun l => reflectCoord m ((z l).valMinAbs + (Pi.single i 1 : Fin 4 → ℤ) l)
def sourceBond (m : ℕ) (y : F.Cell) (z : (reflectedFrame F m).Cell) (i : Fin 4) : F.Cell × Fin 4 :=
  (y + siteOfCoords F.top (sourceOffset m z i), i)
theorem reflectedField_apply (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) (z : (reflectedFrame F m).Cell) (i : Fin 4) :
    reflectedField m y V z i = if IsForwardOriented m z i then V (y + siteOfCoords F.top (sourceOffset m z i)) i
      else (V (y + siteOfCoords F.top (sourceOffset m z i)) i)⁻¹ := by
  by_cases h : reflectCoord m ((z i).valMinAbs + 1) = reflectCoord m (z i).valMinAbs + 1 <;>
    simp only [reflectedField, sourceOffset, IsForwardOriented, Pi.single_eq_same, h, ↓reduceIte]
def reflectedDirection (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) (c : F.Cell × Fin 4) (X : imaginaryQuaternions)
    (z : (reflectedFrame F m).Cell) (i : Fin 4) : imaginaryQuaternions :=
  if sourceBond m y z i = c then
    (if IsForwardOriented m z i then X else - adjointMap (V c.1 c.2)⁻¹ X)
  else 0

def MinimizingChartGaugeCovariant : Prop :=
  ∀ (F : BlockFrame) (a ρ : ℝ) (V : F.GaugeField F.top) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (γ : F.Cell → UnitQuaternion), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → IsMinimizingChart a (finiteCells F) V ρ w →
    IsMinimizingChart a (finiteCells F) (gaugeTransform γ V) ρ fun x i => adjointMap (γ (enclosingCell x)) (w x i)

def reflectedGauge (m : ℕ) (y : F.Cell) (γ : F.Cell → UnitQuaternion) (z : (reflectedFrame F m).Cell) : UnitQuaternion :=
  γ (y + siteOfCoords F.top fun l => reflectCoord m (z l).valMinAbs)
end
end YangMills.Construction.ColdStepAtMirrorFrames
