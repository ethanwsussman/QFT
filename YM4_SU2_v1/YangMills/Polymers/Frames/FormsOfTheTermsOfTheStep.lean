import YangMills.Polymers.Frames.CutoffsAtAColdStep
noncomputable section
namespace YangMills.Construction
open BlockAverages
namespace ColdStepAtMirrorFrames
variable {F : BlockFrame}
def chordBondDist (F : BlockFrame) (b b' : FrameChordBond F) : ℝ :=
  cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1)
theorem frameChord_pseudoMetric : IsPseudoMetricOnBonds (chordBondDist F) where
  self b := by simp [chordBondDist, BlockLines.cellSupDist_self]
  symm b b' := by simp only [chordBondDist]; rw [BlockLines.cellSupDist_comm]
  triangle b b' b'' := by unfold chordBondDist; exact_mod_cast BlockLines.cellSupDist_le_add _ _ _
def bondSpanWithCell {k : ℕ} (Y z : F.Cell) (c : Fin k → F.Site F.top × Fin 4) : ℕ :=
  bondSpan Y (Fin.cons (z, 0) c : Fin (k + 1) → F.Site F.top × Fin 4)
theorem bondSpan_le_of_distances {Y : F.Cell} {k : ℕ} {c : Fin k → F.Site F.top × Fin 4} {n : ℕ}
    (h : ∀ i, cellSupDist Y (c i).1 ≤ n) (hp : ∀ i j, cellSupDist (c i).1 (c j).1 ≤ n) : bondSpan Y c ≤ n :=
  max_le (Finset.sup_le fun i _ => h i) (Finset.sup_le fun i _ => Finset.sup_le fun j _ => hp i j)
/-- Adding a cell to the list preserves the old span bound and covers its distances
to the centre and every old site. -/
theorem bondSpanWithCell_bounds (Y z : F.Cell) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) :
    bondSpan Y c ≤ bondSpanWithCell Y z c ∧ cellSupDist Y z ≤ bondSpanWithCell Y z c ∧
    ∀ i, cellSupDist z (c i).1 ≤ bondSpanWithCell Y z c := by
  let c' : Fin (k + 1) → F.Site F.top × Fin 4 := Fin.cons (z, 0) c
  have h := bondSpan_ge_siteSupDist Y c'
  have hp := bondSpan_ge_pairwise_siteSupDist Y c'
  refine ⟨bondSpan_le_of_distances (fun i => ?_) (fun i j => ?_), h 0, fun i => ?_⟩
  · simpa only [c', Fin.cons_succ, bondSpanWithCell, cellSupDist, siteSupDist] using h i.succ
  · simpa only [c', Fin.cons_succ, bondSpanWithCell, cellSupDist, siteSupDist] using hp i.succ j.succ
  · simpa only [c', Fin.cons_zero, Fin.cons_succ, bondSpanWithCell, cellSupDist, siteSupDist] using hp 0 i.succ
def localSqNorm (κ : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) : ℝ := ∑ b : FrameChordBond F,
    Real.exp (-(2 ^ 6 * κ * cellSupDist (enclosingCell b.1.1) Y)) * ‖η b‖ ^ 2
def thirdDerivAlong {ι : Type} [Fintype ι] (Ψ : BondField ι → ℝ) (η u v z : BondField ι) : ℝ :=
  fderiv ℝ (fun ζ => secondDerivAlong Ψ ζ u v) η z
structure CellExponentBounds (star : Bool) (a ρA ρ x κ C : ℝ) (m : ℕ) (V : F.GaugeField F.top) :
    Prop where
  sum_eq : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
    stepExponent star a ρA x m (fun _ _ _ => 0) 0 V η = ∑ Y ∈ finiteCells F, cellExponent star a ρA x m Y V η
  smooth : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ ≤ ρ) →
    ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      cellExponent star a ρA x m Y (leftTranslate (bondSpread c X q.1) V) q.2) (0, η)
structure CentredExpansionBounds (star : Bool) (a ρA ρ κ δ E E₃ C : ℝ) (L m : ℕ) (f : LocalFamily)
    (V : F.GaugeField F.top) : Prop where
  smooth : ∀ (y : F.Site F.depth) (η : StepVariable (finiteCells F)) (k : ℕ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ ≤ ρ) →
    ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      centredExpansion star a ρA m f y q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η)
def StepExponentIsConvex (star : Bool) (a ρA ρ lam x κ : ℝ) (m : ℕ) (f : LocalFamily) (ν : ℝ)
    (V : F.GaugeField F.top) : Prop :=
  IsConvexClassMember ρ (x * lam / 4) κ (chordBondDist F) (stepExponent star a ρA x m f ν V)
def chartedEnergyAt (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ := chartedEnergy a (fun x i => w x i + stepCoordinates η x i) V
end ColdStepAtMirrorFrames
end YangMills.Construction
end
