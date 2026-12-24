import YangMills.Foundations.Analysis.FiniteMoments
import YangMills.Foundations.Analysis.FiniteProductMoments
import YangMills.Polymers.Frames.DerivativesOfAWeightedMean
import YangMills.Polymers.Frames.FormsOfTheTermsOfTheStep
import YangMills.Polymers.Frames.ParametersOfTheColdStep
import YangMills.Polymers.Bounds.AdmittedObservables
namespace YangMills.Construction.Interpolation
noncomputable section
open BlockAverages ColdStepAtMirrorFrames FamilyNorms
variable {F : BlockFrame}
inductive IsIntermediateLaw (a ρA lam x : ℝ) (m : ℕ) (isFamily : LocalFamily → Prop)
    (V : F.GaugeField F.top) : (StepVariable (finiteCells F) → ℝ) → Prop
  | ofFamily (s : ℝ) (φ : LocalFamily) : 0 ≤ s → s ≤ 1 → isFamily φ →
      IsIntermediateLaw a ρA lam x m isFamily V (familyLawExponent s a ρA x m φ V)
  | ofWeight (s τ : ℝ) : 0 ≤ s → s ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      IsIntermediateLaw a ρA lam x m isFamily V (weightLawExponent s a ρA lam x m τ V)
structure LawOnBondVariables (ι : Type) [Fintype ι] [DecidableEq ι] where
  frame : BlockFrame
  topField : frame.GaugeField frame.top
  embed : ι → ↥(chordBonds (finiteCells frame))
  active : Finset ι
  potential : StepVariable (finiteCells frame) → ℝ
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def LawOnBondVariables.exponent (lam x : ℝ) (M : LawOnBondVariables ι) : BondField ι → ℝ :=
  frozenExponent lam x M.embed M.active M.potential
def embeddedCellDist (j : ι → (FrameChordBond F)) (Y : F.Cell) : ι → ℝ :=
  fun i => cellSupDist (enclosingCell (j i).1.1) Y
def PreservesCellDist (j : ι → (FrameChordBond F)) (d : ι → ι → ℝ) : Prop :=
  ∀ i i', d i i' = cellSupDist (enclosingCell (j i).1.1) (enclosingCell (j i').1.1)
structure LawOnBondVariables.IsAdmissible (a ρA lam x σ δ E E₃ : ℝ) (L t n₀ m : ℕ)
    (d : ι → ι → ℝ) (M : LawOnBondVariables ι) : Prop where
  isCubicTopTorus : IsCubicTopTorus L t n₀ M.frame
  isSmallCurvature : IsSmallCurvature (5 / 4 * σ) M.topField
  isIntermediateLaw :
    IsIntermediateLaw a ρA lam x m (IsNormBoundedLocalFamily L t n₀ σ δ E E₃) M.topField M.potential
  embed_injective : Function.Injective M.embed
  preservesCellDist : PreservesCellDist M.embed d
def convexCombinationExponent {n : ℕ} (lam x : ℝ) (w : Fin n → ℝ) (M : Fin n → LawOnBondVariables ι) :
    BondField ι → ℝ := fun ζ => ∑ l, w l * (M l).exponent lam x ζ
def IsConvexWeights {n : ℕ} (w : Fin n → ℝ) : Prop := (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1
end
noncomputable section
section
open scoped Quaternion
open BlockAverages ColdStepAtMirrorFrames FamilyNorms
variable {F : BlockFrame}
def frameGapBound (T : StepParameters) (m : ℕ) : ℝ := T.Ct * Real.exp (-(T.chainParams.δ₂ / 4 * m))
def InterpolatedFrameNearMinimizer (s a ρA ω : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop :=
  ∀ b ∈ chordBonds (finiteCells F), ∀ (e : F.Site F.top × Fin 4) (X : imaginaryQuaternions), ‖X‖ = 1 →
    ‖bondDeriv (interpolatedFrame s a ρA m b) V ![e] ![X] - bondDeriv (stepFrame true a ρA m b) V ![e] ![X]‖ ≤ ω
structure InterpolatedFrameSmall (s a ρA C σ : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop where
  norm_le : ∀ b ∈ chordBonds (finiteCells F), ‖interpolatedFrame s a ρA m b V‖ ≤ C * σ
  norm_add_le : ∀ b ∈ chordBonds (finiteCells F), ‖interpolatedFrame s a ρA m b V‖ + σ / 64 ≤ ρA
  contour_near_one : ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube F.blockSide →
    ‖contourHolonomyDefect (chartedField (fun z i => interpolatedFrame s a ρA m (z, i) V) V) V c h π - 1‖ ≤ C * σ
  translation_invariant : ∀ b ∈ chordBonds (finiteCells F), ∀ h : F.Cell,
    interpolatedFrame s a ρA m (b.1 + cellCentre F.depth h, b.2) (translateField h V) = interpolatedFrame s a ρA m b V
  gauge_covariant : ∀ b ∈ chordBonds (finiteCells F), ∀ γ : F.Cell → UnitQuaternion,
    (interpolatedFrame s a ρA m b (gaugeTransform γ V) : ℍ[ℝ]) =
      (γ (enclosingCell b.1) : ℍ[ℝ]) * (interpolatedFrame s a ρA m b V : ℍ[ℝ]) * ((γ (enclosingCell b.1))⁻¹ : UnitQuaternion)
  small_curvature : IsSmallCurvature (41 / 64 * σ) (interpolatedField s a ρA m V 0)
  small_curvature_nearby : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ σ / 64) →
    IsSmallCurvature (3 / 4 * σ) (interpolatedField s a ρA m V η)
structure InterpolatedFrameLocal (s a ρA δ₂ C σ : ℝ) (m : ℕ) {F' : BlockFrame} (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop where
  norm_sub_le : ∀ (h o : Fin 4 → ℤ) (i : Fin 4), IsFineBondWithinRadius Y r h o i →
    ‖interpolatedFrame s a ρA m (fineBondAt Y h o i) V - interpolatedFrame s a ρA m (fineBondAt Y' h o i) V'‖ ≤
      C * σ * Real.exp (-(δ₂ / 4 * ((r : ℝ) - cellSupDist Y (enclosingCell (fineBondAt Y h o i).1))))
structure InterpolatedSlopeSmall (s a ρA δ₂ C ω x : ℝ) (m : ℕ) (V : F.GaugeField F.top) : Prop where
  norm_sq_le : ∀ b ∈ chordBonds (finiteCells F), ∀ e : imaginaryQuaternions, ‖e‖ = 1 → x ^ 2 * |interpolatedSlope s a ρA m b e V| ≤ 1
  deriv_decay : ∀ b ∈ chordBonds (finiteCells F), ∀ e : imaginaryQuaternions, ‖e‖ = 1 →
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 3 → AreUnitVectors X →
      |bondDeriv (interpolatedSlope s a ρA m b e) V c X| ≤
        C * ω * Real.exp (-(δ₂ / 8 * bondListDistance (enclosingCell b.1) c))
abbrev ExponentParts (F : BlockFrame) : Type := F.Cell → F.GaugeField F.top → StepVariable (finiteCells F) → ℝ
structure ExponentPartsBounds (ρ x κ C : ℝ) (ψ : ExponentParts F) (V : F.GaugeField F.top) : Prop where
  deriv_top : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ < ρ) → k ≤ 3 → AreUnitVectors X →
    |bondDeriv (fun W => ψ Y W η) V c X| ≤ C * (x * localSqNorm κ Y η + 1) * Real.exp (-(2 ^ 6 * κ * bondSpan Y c))
  deriv_top_partial : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (b : FrameChordBond F)
    (e : BondVector) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), (∀ b, ‖η b‖ < ρ) →
    k ≤ 3 → AreUnitVectors X → ‖e‖ = 1 → |bondDeriv (fun W => bondPartialDeriv (ψ Y W) b η e) V c X| ≤
      C * (x * Real.sqrt (localSqNorm κ Y η) + 1) * Real.exp (-(2 ^ 6 * κ * bondSpanWithCell Y (enclosingCell b.1.1) c))
  second_deriv : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (b b' : FrameChordBond F)
    (e e' : BondVector), (∀ b, ‖η b‖ < ρ) → ‖e‖ = 1 → ‖e'‖ = 1 →
    |secondDerivAlong (ψ Y V) η (bondVariation b e) (bondVariation b' e')| ≤
      C * x * Real.exp (-(2 ^ 6 * κ * max (cellSupDist Y (enclosingCell b.1.1))
        (max (cellSupDist Y (enclosingCell b'.1.1)) (cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1)))))
abbrev InterpolatedExponentBounds (s a ρA ρ x κ C : ℝ) (m : ℕ) (V : F.GaugeField F.top) :=
  ExponentPartsBounds ρ x κ C (interpolatedBlockExponent s a ρA x m) V
def imaginaryCoords (w : imaginaryQuaternions) : BondVector := !₂[(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK]
/-- Lift the right translate of any curve through w. Its velocity gains u. -/
def IsRightTranslationDeriv (w X u : imaginaryQuaternions) : Prop := ∀ (φ : ℝ → imaginaryQuaternions)
    (Y : imaginaryQuaternions), φ 0 = w → HasDerivAt φ Y 0 → ∃ ψ : ℝ → imaginaryQuaternions, ψ 0 =
    w ∧ HasDerivAt ψ (Y + u) 0 ∧ ∀ t, expUnit (ψ t) = expUnit (φ t) * expUnit (t • X)

open Classical in
def topVariationField (Th : imaginaryQuaternions → imaginaryQuaternions → imaginaryQuaternions) (s a ρA : ℝ) (m : ℕ)
    (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions)
    (b : F.Site F.depth × Fin 4) (u : imaginaryQuaternions) (V : F.GaugeField F.top) : imaginaryQuaternions :=
  bondDeriv (interpolatedFrame s a ρA m b) V (fun _ : Fin 1 => c) (fun _ => X) +
    if IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c then Th (interpolatedFrame s a ρA m b V + u) X else 0
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def HasUniformlyConvexLaw (ρ lam x κ C : ℝ) (d : ι → ι → ℝ) (Φ : BondField ι → ℝ) : Prop :=
  ∃ (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ), (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → Ψ η = Φ η) ∧
    IsUniformlyConvexDecaying ρ (x * lam / 4) κ d Ψ K ∧
    (∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt (x * lam / 4) * ‖e‖) ∧
    ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b : ι) (e : BondVector),
      |bondPartialDeriv Ψ b η e| ≤ C * x * ‖e‖
structure LawMomentBounds (ρ x κ C : ℝ) (p : ℝ → ℝ) (Cq : ℕ → ℝ) (Cr : ℕ → ℕ → ℕ → ℝ)
    (d : ι → ι → ℝ) (Φ : BondField ι → ℝ) : Prop where
  moments : ∀ (q : ℕ) (b : ι), ballExpectation (cutoffFactor ρ p) Φ (fun η => ‖η b‖ ^ (2 * q)) ≤ Cq q * (x ^ q)⁻¹
  cutoff_deriv_moments : ∀ (j q N : ℕ) (b : ι), 1 ≤ j → 1 ≤ q →
    MeasureTheory.Integrable (fun η => |iteratedDeriv j p ‖η b‖| ^ q * ballDensity (cutoffFactor ρ p) Φ η) ∧
    ballExpectation (cutoffFactor ρ p) Φ (fun η => |iteratedDeriv j p ‖η b‖| ^ q) ≤ Cr j q N * (x ^ N)⁻¹

namespace PartsSizes
abbrev openBalls (F : BlockFrame) (ρ : ℝ) : Set (StepVariable (finiteCells F)) := {η | ∀ b, ‖η b‖ < ρ}
structure CellDerivBound (ρ x κ C : ℝ) (Y : F.Cell) (n : ℕ) (nb : (FrameChordBond F) → ℕ)
    (H : StepVariable (finiteCells F) → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 H (openBalls F ρ)
  abs_le : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < ρ) →
    |H η| ≤ C * (x * localSqNorm κ Y η + 1) * Real.exp (-(2 ^ 6 * κ * n))
  gradNorm_le : ∀ (η : StepVariable (finiteCells F)) (b : FrameChordBond F), (∀ b, ‖η b‖ < ρ) →
    bondGradNorm H b η ≤ C * (x * Real.sqrt (localSqNorm κ Y η) + 1) * Real.exp (-(2 ^ 6 * κ * nb b))
end PartsSizes

structure ObservableSizes (a ρA ρ lam x κ C δ η₃ : ℝ) (L t n₀ m : ℕ) (σ : ℝ) (p : ℝ → ℝ)
    (Cq : ℕ → ℝ) (Φ : BondField ι → ℝ) (M : LawOnBondVariables ι) : Prop where
  exponent_deriv : ∀ (s : ℝ) (Y : M.frame.Cell) (k : ℕ) (c : Fin k → M.frame.Site M.frame.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    0 ≤ s → s ≤ 1 → k ≤ 3 → AreUnitVectors X →
    HasLocalSize ρ (cutoffFactor ρ p) Φ Cq x κ (C * Real.exp (-(2 ^ 5 * κ * bondSpan Y c)))
      (embeddedCellDist M.embed Y) (fun ζ => bondDeriv (fun V' => interpolatedBlockExponent s a ρA x m Y V'
        (extendByZero M.embed M.active ζ)) M.topField c X)
  remainder_deriv : ∀ (s : ℝ) (Y : M.frame.Cell), 0 ≤ s → s ≤ 1 → PartsSizes.CellDerivBound ρ x κ (C + lam) Y 0
      (fun b => bondSpanWithCell Y (enclosingCell b.1.1) (Fin.elim0 : Fin 0 → M.frame.Site M.frame.top × Fin 4))
      (fun η => interpolatedBlockExponent s a ρA x m Y M.topField η - cellQuadratic lam x Y η)
  expansion_deriv : ∀ (s ε : ℝ) (h : LocalFamily) (y : M.frame.Site M.frame.depth) (k : ℕ)
    (c : Fin k → M.frame.Site M.frame.top × Fin 4) (X : Fin k → imaginaryQuaternions), 0 ≤ s → s ≤ 1 → 0 < ε →
    IsNormBoundedLocalFamily L t n₀ σ δ ε (ε / η₃) h → k ≤ 2 → AreUnitVectors X →
    HasLocalSize ρ (cutoffFactor ρ p) Φ Cq x κ
      (C * (if k = 2 then ε / η₃ else ε) * x ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(2 ^ 4 * κ * bondSpan (enclosingCell y) c)))
      (embeddedCellDist M.embed (enclosingCell y)) (fun ζ => bondDeriv (interpolatedExpansion s a ρA m h y
        (extendByZero M.embed M.active ζ)) M.topField c X)
end
open BlockAverages ColdStepAtMirrorFrames
theorem PreservesCellDist.isPseudoMetric {F : BlockFrame} {ι : Type} {j : ι → FrameChordBond F} {d : ι → ι → ℝ}
    (h : PreservesCellDist j d) : IsPseudoMetricOnBonds d := by
  have he : d = fun i i' => chordBondDist F (j i) (j i') := funext fun i => funext (h i)
  rw [he]; exact frameChord_pseudoMetric.comp j
def mixturesOfIntermediateLawsConvex : Prop :=
  EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (n : ℕ) (w : Fin n → ℝ) (M : Fin n → LawOnBondVariables ι), IsConvexWeights w →
    (∀ l, (M l).IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E T.energyRatio T.L t T.n₀ (frameRadius x) d) →
    HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct d (convexCombinationExponent T.chainParams.lam x w M)

structure InterpolatedFramesControlledAt (T : StepParameters) (t : ℕ) (x : ℝ) : Prop where
  single : ∀ (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ), IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 →
    InterpolatedFrameNearMinimizer s T.a T.chainParams.ρA (frameGapBound T (frameRadius x)) (frameRadius x) V ∧
    InterpolatedFrameSmall s T.a T.chainParams.ρA T.Ct T.σ (frameRadius x) V
  pair : ∀ (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell)
    (Y' : F'.Cell) (r : ℕ) (s : ℝ), IsCubicTopTorus T.L t T.n₀ F → IsCubicTopTorus T.L t T.n₀ F' →
    IsSmallCurvature (5 / 4 * T.σ) V → IsSmallCurvature (5 / 4 * T.σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → 0 ≤ s → s ≤ 1 →
    InterpolatedFrameLocal s T.a T.chainParams.ρA T.chainParams.δ₂ T.Ct T.σ (frameRadius x)
      V V' Y Y' r
def interpolatedFramesControlled : Prop :=
  EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x → InterpolatedFramesControlledAt T t x

def interpolatedSlopeSmallOnTorus : Prop := EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤
    x → ∀ (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature
    (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → InterpolatedSlopeSmall s T.a T.chainParams.ρA T.chainParams.δ₂ T.Ct
    (frameGapBound T (frameRadius x)) x (frameRadius x) V

open Classical in
/-- Only a crossing over the distinguished top bond feels the right shift. -/
noncomputable def crossingVector {F : BlockFrame} (b : F.Site F.depth × Fin 4)
    (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) : imaginaryQuaternions :=
  if IsCrossingBond b ∧ (enclosingCell b.1, b.2) = c then X else 0
def momentParameters (P : StepParameters) : StepParameters :=
  { P with Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 }
def intermediateLawMoments : Prop := ∃ (Cq : StepParameters → ℕ → ℝ) (Cr : StepParameters → ℕ → ℕ → ℕ → ℝ),
    EventuallyInParameters fun P => ∀ (t : ℕ) (x : ℝ), P.coupling ≤ x →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
        (n : ℕ) (w : Fin n → ℝ) (M : Fin n → LawOnBondVariables ι), IsConvexWeights w →
        (∀ l, (M l).IsAdmissible P.a P.chainParams.ρA P.chainParams.lam x P.σ P.decayRate P.E P.energyRatio
          P.L t P.n₀ (frameRadius x) d) →
        LawMomentBounds P.ballRadius x P.κ P.Cs P.p (Cq (momentParameters P)) (Cr (momentParameters P)) d
          (convexCombinationExponent P.chainParams.lam x w M)
def observableSizesStatement : Prop := ∃ Cq : StepParameters → ℕ → ℝ,
    EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤ x →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
      (n : ℕ) (w : Fin n → ℝ) (M : Fin n → LawOnBondVariables ι), IsConvexWeights w →
      (∀ l, (M l).IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E
        T.energyRatio T.L t T.n₀ (frameRadius x) d) →
      ∀ M₀ : LawOnBondVariables ι,
        M₀.IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E T.energyRatio
          T.L t T.n₀ (frameRadius x) d →
        ObservableSizes T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.κ T.Cs T.decayRate
          T.η₃ T.L t T.n₀ (frameRadius x) T.σ T.p (Cq (momentParameters T))
          (convexCombinationExponent T.chainParams.lam x w M) M₀
structure InterpolatedFrameBoundsOnTorus (T : StepParameters) {F : BlockFrame} (s x : ℝ) (m : ℕ)
    (V : F.GaugeField F.top) : Prop where
  small : InterpolatedFrameSmall s T.a T.chainParams.ρA T.Ct T.σ m V
  slope : InterpolatedSlopeSmall s T.a T.chainParams.ρA T.chainParams.δ₂ T.Ct (frameGapBound T m) x m V
  exponent : InterpolatedExponentBounds s T.a T.chainParams.ρA T.ballRadius x T.κ T.Cs m V
structure InterpolatedFrameBoundsAt (T : StepParameters) (Cq Cz : ℕ → ℝ) (Cr : ℕ → ℕ → ℕ → ℝ)
    (t : ℕ) (x : ℝ) : Prop where
  one_torus : ∀ (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ), IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → InterpolatedFrameBoundsOnTorus T s x (frameRadius x) V
  laws : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (n : ℕ) (w : Fin n → ℝ)
    (M : Fin n → LawOnBondVariables ι), IsConvexWeights w →
    (∀ l, (M l).IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E
      T.energyRatio T.L t T.n₀ (frameRadius x) d) →
    HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct d
        (convexCombinationExponent T.chainParams.lam x w M) ∧
      LawMomentBounds T.ballRadius x T.κ T.Cs T.p Cq Cr d (convexCombinationExponent T.chainParams.lam x w M) ∧
      ∀ M₀ : LawOnBondVariables ι,
        M₀.IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E T.energyRatio
          T.L t T.n₀ (frameRadius x) d →
        ObservableSizes T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.κ T.Cs T.decayRate
          T.η₃ T.L t T.n₀ (frameRadius x) T.σ T.p Cz
          (convexCombinationExponent T.chainParams.lam x w M) M₀
def interpolatedFramesStatement : Prop := ∃ (Cq Cz : StepParameters → ℕ → ℝ)
    (Cr : StepParameters → ℕ → ℕ → ℕ → ℝ), EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤
    x → InterpolatedFrameBoundsAt T (Cq (momentParameters T)) (Cz (momentParameters T)) (Cr (momentParameters T)) t x
/-- Take a single admissible law on all the bonds, with unit weight and no frozen variables. -/
theorem InterpolatedFrameBoundsAt.single {T : StepParameters} {Cq Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ}
    {t : ℕ} {x : ℝ} {F : BlockFrame} {V : F.GaugeField F.top} {Φ : StepVariable (finiteCells F) → ℝ}
    (fr : InterpolatedFrameBoundsAt T Cq Cz Cr t x) (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V)
    (hΦ : IsIntermediateLaw T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x)
      (FamilyNorms.IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio) V Φ) :
    HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct (chordBondDist F) Φ ∧
      LawMomentBounds T.ballRadius x T.κ T.Cs T.p Cq Cr (chordBondDist F) Φ ∧
      ObservableSizes T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.κ T.Cs T.decayRate
        T.η₃ T.L t T.n₀ (frameRadius x) T.σ T.p Cz Φ ⟨F, V, id, Finset.univ, Φ⟩ := by
  let M : LawOnBondVariables (FrameChordBond F) := ⟨F, V, id, Finset.univ, Φ⟩
  have hadm : M.IsAdmissible T.a T.chainParams.ρA T.chainParams.lam x T.σ T.decayRate T.E T.energyRatio T.L t T.n₀
    (frameRadius x) (chordBondDist F) := ⟨hF, hV, hΦ, Function.injective_id, fun _ _ => rfl⟩
  obtain ⟨hc, hm, ho⟩ := fr.laws _ (chordBondDist F) 1 (fun _ => 1) (fun _ => M)
    ⟨fun _ => zero_le_one, by simp⟩ (fun _ => hadm)
  have heq : convexCombinationExponent T.chainParams.lam x (fun _ : Fin 1 => 1) (fun _ => M) = Φ :=
    funext fun ζ => by
      simp only [convexCombinationExponent, LawOnBondVariables.exponent, frozenExponent, M,
        Fin.sum_univ_one, extendByZero_id_univ, Finset.sdiff_self, Finset.sum_empty, add_zero, one_mul]
  rw [heq] at hc hm ho; exact ⟨hc, hm, ho M hadm⟩
end
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
noncomputable def partCentredDeriv (ψ : ExponentParts F) (lam x : ℝ) (Y : F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (η : StepVariable (finiteCells F)) : ℝ :=
  bondDeriv (fun W => ψ Y W η - cellQuadratic lam x Y η) V c X
noncomputable def exponentDerivSum (ψ : ExponentParts F) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ Y ∈ finiteCells F, bondDeriv (fun W => ψ Y W η) V c X
structure ExponentPartsSizes (ρ lam x κ : ℝ) (p : ℝ → ℝ) (Cq : ℕ → ℝ) (ψ : ExponentParts F)
    (Ψ : BondField (FrameChordBond F) → ℝ) (Y : F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : Prop where
  smooth_centred : ContDiffOn ℝ 1 (partCentredDeriv ψ lam x Y V c X) {η | ∀ b, ‖η b‖ < ρ}
  smooth_sum : ContDiffOn ℝ 1 (exponentDerivSum ψ V c X) {η | ∀ b, ‖η b‖ < ρ}
  moment_centred : MomentBound (cutoffFactor ρ p) Ψ (partCentredDeriv ψ lam x Y V c X) 1
    (Cq 1 * Real.exp (-(2 ^ 5 * κ * bondSpan Y c)))
  size_centred : HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ (Real.exp (-(2 ^ 5 * κ * bondSpan Y c)))
    (fun b => (cellSupDist (enclosingCell b.1.1) Y : ℝ)) (partCentredDeriv ψ lam x Y V c X)
  size_sum : ∀ (v : ℝ) (l : Fin k), 0 ≤ v → v ≤ 1 →
    HasLocalSize ρ (cutoffFactor ρ p) Ψ Cq x κ (Real.exp (-(2 ^ 4 * κ * bondSpan (c l).1 c)))
      (fun b => (cellSupDist (enclosingCell b.1.1) (c l).1 : ℝ)) (fun η => v * exponentDerivSum ψ V c X η)
def ExponentPartsConstants (L : ℕ) (κ lam C : ℝ) (Cq : ℕ → ℝ) : Prop :=
      ∀ (F : BlockFrame) (ρ x : ℝ) (p : ℝ → ℝ) (ψ : ExponentParts F) (V : F.GaugeField F.top)
        (Ψ : BondField (FrameChordBond F) → ℝ) (K : (FrameChordBond F) → (FrameChordBond F) → ℝ) (Y : F.Cell),
        F.blockSide = L → (∀ i, 2 ≤ F.extent i) → 0 < ρ → 1 ≤ x → IsCutoff ρ p → ExponentPartsBounds ρ x κ C ψ V →
        (∀ (Y' : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
          (η : StepVariable (finiteCells F)), k ≤ 3 → (∀ b, ‖η b‖ ≤ ρ) →
          ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
            ψ Y' (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V) q.2) (0, η)) →
        IsUniformlyConvexDecaying ρ (x * lam / 4) κ (chordBondDist F) Ψ K → (∀ (b : FrameChordBond F) (e : BondVector),
          |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt (x * lam / 4) * ‖e‖) →
        ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 3 → AreUnitVectors X →
          ExponentPartsSizes ρ lam x κ p Cq ψ Ψ Y V c X
def exponentPartsSizes : Prop := ∀ (L : ℕ) (κ lam C : ℝ), Odd L → 0 < κ → 0 < lam → 0 ≤ C →
    ∃ Cq : ℕ → ℝ, (∀ q, 0 ≤ Cq q) ∧ ExponentPartsConstants L κ lam C Cq
end YangMills.Construction.Interpolation
