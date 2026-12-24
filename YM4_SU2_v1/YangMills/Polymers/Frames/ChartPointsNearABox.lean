import YangMills.Polymers.Frames.IntegrandOfTheColdStep
open scoped Quaternion
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ChartLipschitz
def ChartedFieldLipschitz : Prop := (∀ u v : imaginaryQuaternions,
    ‖((expUnit u : UnitQuaternion) : ℍ[ℝ]) - ((expUnit v : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖u - v‖) ∧
  ∀ (F : BlockFrame) (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (ε : ℝ),
    (∀ z i, ‖w z i - w' z i‖ ≤ ε) → 0 ≤ ε → (∀ (x : F.Site F.depth) (l : List PathStep),
      ‖((pathHolonomy (chartedField w V) x l : UnitQuaternion) : ℍ[ℝ]) -
          ((pathHolonomy (chartedField w' V) x l : UnitQuaternion) : ℍ[ℝ])‖ ≤
        l.length * ε) ∧
    ∀ p : F.Site F.depth × Fin 4 × Fin 4,
      plaquetteDefect (chartedField w V) p ≤ plaquetteDefect (chartedField w' V) p + 4 * ε
end YangMills.Construction.ChartLipschitz

noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
def chartedContourAverage (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4) (ζ : StepVariable (finiteCells F)) : ℍ[ℝ] :=
  contourAverage (chartedField (fun x i => w x i + stepCoordinates ζ x i) V) c
def AverageDerivBound (L : ℕ) (C : ℝ) : Prop :=
  ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4) (p : StepVariable (finiteCells F)), F.blockSide = L → (∀ i, 2 ≤ F.extent i) →
    (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 + stepCoordinates p b.1 b.2‖ ≤ 1) →
    ContDiff ℝ 3 (chartedContourAverage w V c) ∧
    ∀ u v : StepVariable (finiteCells F), ‖fderiv ℝ (chartedContourAverage w V c) p u‖ ≤ C * ‖u‖ ∧
      ‖fderiv ℝ (fun z => fderiv ℝ (chartedContourAverage w V c) z u) p v‖ ≤ C * ‖u‖ * ‖v‖
variable {F' : BlockFrame}
def shiftCoordinates (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (Δ : StepVariable (finiteCells F)) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + stepCoordinates Δ x i
theorem ImaginaryCoordinates.norm_toImaginary (v : EuclideanSpace ℝ (Fin 3)) :
    ‖toImaginary v‖ = ‖v‖ := bondImaginaryIsometry.norm_map v
namespace ChartShift
theorem norm_stepCoordinates_le (η : StepVariable (finiteCells F)) {r : ℝ} (hη : ∀ b, ‖η b‖ ≤ r)
    (hr : 0 ≤ r) (x : F.Site F.depth) (i : Fin 4) : ‖stepCoordinates η x i‖ ≤ r := by
  classical
  unfold stepCoordinates; split_ifs with h
  · exact (bondImaginaryIsometry.norm_map _).le.trans (hη _)
  · simpa using hr
theorem shift_bounds (hM : ChartLipschitz.ChartedFieldLipschitz) {B τ σ σ' : ℝ}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {V : F.GaugeField F.top} {η : StepVariable (finiteCells F)}
    (hw : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ B) (hc : IsSmallCurvature σ (chartedField w V)) (hτ : 0 ≤ τ)
    (hs : σ + 4 * τ ≤ σ') (hη : ∀ b, ‖η b‖ ≤ τ) : IsSmallCurvature σ' (chartedField (shiftCoordinates w η) V) ∧
    ∀ b ∈ chordBonds (finiteCells F), ‖shiftCoordinates w η b.1 b.2‖ ≤ B + τ := by
  have h := norm_stepCoordinates_le η hη hτ
  have hm := (hM.2 F (shiftCoordinates w η) w V τ (fun z i => by
    simpa only [shiftCoordinates, add_sub_cancel_left] using h z i) hτ).2
  exact ⟨fun p hp => by linarith [hc p hp, hm p],
    fun b hb => (norm_add_le _ _).trans (add_le_add (hw b hb) (h _ _))⟩
end ChartShift
theorem shiftCoordinates_add (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (η ζ : StepVariable (finiteCells F)) : shiftCoordinates (shiftCoordinates w η) ζ = shiftCoordinates w (η + ζ) := by
  funext x i; simp only [shiftCoordinates, add_assoc]
  exact congrArg (w x i + ·) ((stepCoordinateMap (finiteCells F) x i).map_add η ζ).symm
theorem shiftCoordinates_zero (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) :
    shiftCoordinates w (0 : StepVariable (finiteCells F)) = w := by
  funext x i
  change w x i + stepCoordinateMap (finiteCells F) x i 0 = w x i; rw [map_zero, add_zero]
def CoordinatesCloseOnBall (L : ℕ) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) (θ : ℝ)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions) :
    Prop := ∀ (h o : Fin 4 → ℤ) (i : Fin 4), WithinRadius r h → o ∈ centredCube L → fineBondAt Y h o i ∈
    chordBonds (finiteCells F) → ‖(w (fineBondAt Y h o i).1 i : ℍ[ℝ]) - w' (fineBondAt Y' h o i).1 i‖ ≤ θ
abbrev HaarGapDerivativeBoundNearOne (K : ℝ) : Prop :=
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (M : P → ℍ[ℝ]) (p : P) (A : ℝ),
    2 ≤ A → ContDiffAt ℝ 3 M p → 1 / 2 ≤ ‖M p‖ → ‖M p‖ ≤ 1 →
    ContDiffAt ℝ 3 (fun ζ => haarGap (A * ‖M ζ‖) - haarGap A) p ∧ ∀ u v : P,
      |fderiv ℝ (fun ζ => haarGap (A * ‖M ζ‖) - haarGap A) p u| ≤ K * ‖fderiv ℝ M p u‖ ∧
      |fderiv ℝ (fun ζ => fderiv ℝ (fun ξ => haarGap (A * ‖M ξ‖) - haarGap A) ζ u) p v| ≤
        K * (‖fderiv ℝ M p u‖ * ‖fderiv ℝ M p v‖ + ‖fderiv ℝ (fun ζ => fderiv ℝ M ζ u) p v‖)
def HaarGapOfNormNearOne : Prop := ∃ K : ℝ, 0 < K ∧ HaarGapDerivativeBoundNearOne K
end YangMills.Construction.ColdStepAtMirrorFrames
end
