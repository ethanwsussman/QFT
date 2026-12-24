import YangMills.Polymers.Bounds.PropertiesOfIntermediateFrames
import YangMills.Response.Observables.ExponentIsLocal
import YangMills.Response.Observables.MeansOfTheSmoothMoves
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation
variable {F : BlockFrame}
structure KernelBoundsThrough (order : ℕ) (ρ B r : ℝ) (Y : F.Cell) (G : AboveFrames F) (V : F.GaugeField F.top) : Prop where
  smooth : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)),
    (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ (order + 1 : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      G q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)
  deriv_one : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)) (b : FrameChordBond F) (u : BondVector),
    k ≤ order → (∀ b, ‖η b‖ ≤ ρ) → ‖u‖ = 1 → AreUnitVectors X → |jointMixedDeriv G η V ![b] ![u] c X| ≤
      B * Real.exp (-(r * cellSetDiameter ({Y} ∪ chordBondCells ![b] ∪ topBondCells c)))
abbrev HasDecayingKernels := KernelBoundsThrough (F := F) 3
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses
namespace WeightedResponses
open scoped Classical
variable {F : BlockFrame}
theorem cellBond_distance_le (Y : F.Cell) (i : Fin 4) (back : Bool) : cellSupDist Y (cellBond Y i back).1 ≤ 1 := by
  cases back
  · exact (BlockLines.cellSupDist_self Y).trans_le (Nat.zero_le _)
  change cellSupDist Y (Y - unitStep F.top i) ≤ 1; refine Finset.sup_le fun l _ => ?_
  have e : Y l - (Y - unitStep F.top i : F.Site F.top) l =
      (((Pi.single i 1 : Fin 4 → ℤ) l : ℤ) : ZMod (F.period F.top l)) := by
    simp [unitStep, siteOfCoords]
  rw [e]; refine (BlockWeights.natAbs_valMinAbs_intCast_le _).trans ?_
  by_cases hl : l = i <;> simp [hl]

/-- Moving the anchor to an adjacent cell enlarges the diameter by at most one. -/
theorem cellSetDiameter_changeAnchor_le {Y z : F.Cell} {P Q : Finset F.Cell} (hz : cellSupDist Y z ≤ 1)
    (hzQ : z ∈ Q) (hsub : ∀ u ∈ P, u = Y ∨ u ∈ Q) : cellSetDiameter P ≤ cellSetDiameter Q + 1 := by
  have hp : cellSetDiameter ({Y, z} : Finset F.Cell) ≤ 1 := by
    refine cellSetDiameter_le_of_pairwise fun u hu v hv => ?_
    have hzy : cellSupDist z Y ≤ 1 := by rwa [BlockLines.cellSupDist_comm]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [BlockLines.cellSupDist_self, hz, hzy]
  refine (cellSetDiameter_le_add_of_subset_union BlockLines.cellSupDist_le_add hzQ
    (show z ∈ ({Y, z} : Finset F.Cell) by simp) ?_).trans (Nat.add_le_add_left hp _)
  intro u hu; rcases hsub u hu with rfl | h
  · simp
  · exact Finset.mem_union_left _ h

namespace ColdHalfLaw
variable (Q : ColdHalfLaw)
noncomputable def weightedSiteShares (w : F.Site F.depth → ℝ) (Y : F.Cell) : AboveFrames F := fun η V =>
  ∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y),
    w y * minimalSiteShare Q.a y (interpolatedField 1 Q.a Q.chartRadius Q.mirrorRadius V η)
noncomputable def blockGapTerms (Y : F.Cell) : AboveFrames F := fun η V =>
  (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      haarGapExcess Q.a Q.coupling (interpolatedField 1 Q.a Q.chartRadius Q.mirrorRadius V η) c) +
    ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (interpolatedCoords 1 Q.a Q.chartRadius Q.mirrorRadius V η b.1.1 b.1.2) else 0
end ColdHalfLaw
end WeightedResponses
namespace ResponseInTheExpansion
structure CostJet {F : BlockFrame} (Q : ColdHalfLaw) (B : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) : Prop where
  smooth : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ Q.ballRadius) →
    ContDiffAt ℝ (5 : ℕ) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      Q.blockCost Y q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)
  third : ∀ (k : ℕ) (b : Fin 3 → FrameChordBond F) (u : Fin 3 → BondVector)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (η : StepVariable (finiteCells F)), k ≤ 2 → (∀ b, ‖η b‖ ≤ Q.ballRadius) → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
    |jointMixedDeriv (Q.blockCost Y) η V b u c X| ≤
      B * Real.exp (-(2 ^ 7 * Q.rate * cellSetDiameter ({Y} ∪ chordBondCells b ∪ topBondCells c)))

def CostKernelBoundsAt (T : StepParameters) (B : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell), IsAdmissibleAt T t x f F V →
    HasDecayingKernels T.ballRadius B (2 ^ 7 * T.κ) Y ((coldHalfLawAt T x f).blockCost Y) V ∧
    (∀ (i : Fin 4) (back : Bool),
      HasDecayingKernels T.ballRadius B (2 ^ 7 * T.κ) Y ((coldHalfLawAt T x f).scoreRemainderAt (cellBond Y i back)) V ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 →
        AreUnitVectors X → |bondDeriv ((coldHalfLawAt T x f).scoreRemainderAt (cellBond Y i back) 0) V c X| ≤
          B * Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c))) ∧
    HasDecayingKernels T.ballRadius B (2 ^ 7 * T.κ) Y ((coldHalfLawAt T x f).blockGapTerms Y) V ∧
    (∀ (l k : ℕ) (b : Fin l → FrameChordBond F) (u : Fin l → BondVector)
      (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (η : StepVariable (finiteCells F)), 1 ≤ l → l + k ≤ 3 →
      (∀ b, ‖η b‖ ≤ T.ballRadius) → (∀ i, ‖u i‖ = 1) → AreUnitVectors X →
      |jointMixedDeriv ((coldHalfLawAt T x f).blockGapTerms Y) η V b u c X| ≤
        B * Real.exp (-(2 ^ 7 * T.κ * cellSetDiameter ({Y} ∪ chordBondCells b ∪ topBondCells c)))) ∧
    CostJet (coldHalfLawAt T x f) B Y V
def costKernelBoundsStatement : Prop := ∃ B : StepParameters → ℝ, (∀ T, 0 < B T) ∧
    EventuallyInParameters fun T => CostKernelBoundsAt T (B (parametersBeforeSide T))
end ResponseInTheExpansion
end YangMills.Construction
