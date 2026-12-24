import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
import YangMills.Response.Observables.DilationOfTheColdLaw
import YangMills.Response.Bounds.SlicesOfASmoothFunctionProof
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
import YangMills.Response.Observables.MeanOfABlockRemainderNearItsValue
import YangMills.Response.Observables.MeanOfTheBlockRemainder
namespace YangMills.Construction.WeightedResponses
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.Interpolation YangMills.Construction.Estimates
variable {F : BlockFrame}
theorem card_sites_filter_le (hSites : CellCounting.SitesPerCellLePow)
    (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (Y : F.Cell)
    [dec : DecidablePred fun y : F.Site F.depth => enclosingCell y = Y] :
    (((sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y).card : ℝ) ≤ (F.blockSide : ℝ) ^ 4 := by
  classical
  have h := hSites F (finiteCells F) hL hs Y
  suffices ((sitesOfCells (finiteCells F) F.depth).filter fun y => enclosingCell y = Y).card ≤
      F.blockSide ^ 4 by exact_mod_cast this
  refine le_trans ((Finset.card_le_card (fun y hy => ?_)).trans (Finset.card_image_le (f := Subtype.val))) h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
  clear hy dec; exact Finset.mem_image.mpr ⟨⟨y, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
structure HasMixedDerivBounds (ρ κ C e e₃ : ℝ) (G : F.Site F.depth → AboveFrames F)
    (V : F.GaugeField F.top) : Prop where
  smooth : ∀ y, JointlyContDiffOnBalls ρ V (G y)
  mixed : ∀ (y : F.Site F.depth) (ζ : StepVariable (finiteCells F)) (l k : ℕ)
    (b : Fin l → FrameChordBond F) (u : Fin l → EuclideanSpace ℝ (Fin 3))
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    (∀ b, ‖ζ b‖ ≤ ρ) → (∀ i, ‖u i‖ = 1) → 1 ≤ l → l + k ≤ 3 → AreUnitVectors X →
    |jointMixedDeriv (G y) ζ V b u c X| ≤ C * (if l + k = 3 then e₃ else e) *
      Real.exp (-(2 ^ 7 * κ * cellSetDiameter (insert (enclosingCell y) (chordBondCells b ∪ topBondCells c))))
def remainderExpansionAboveFramesAt (T : StepParameters) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x e : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (r : F.Site F.depth → F.GaugeField F.depth → ℝ), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → 0 < e → IsDecayingSiteFamily T.L T.σ T.decayRate e (e / T.η₃) r →
    HasMixedDerivBounds T.ballRadius T.κ C e (e / T.η₃) ((coldHalfLawAt T x f).liftedExpansion r) V
def remainderExpansionAboveFramesStatement : Prop := ∃ C : StepParameters → ℝ, (∀ T, 0 < C T) ∧
    EventuallyInParameters fun T => remainderExpansionAboveFramesAt T (C (parametersBeforeSide T))
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.LinearResponse
open BlockAverages ColdStepAtMirrorFrames
structure IsRegularOnTorus (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) (F : BlockFrame) : Prop where
  smooth : IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth),
    IsSmallCurvature σ W → ContDiffThreeAlongBonds (f F y) W
  gauge_invariant : IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
    (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature σ W → f F y (gaugeTransform γ W) = f F y W
  decay : IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth) (k : ℕ)
    (c : Fin k → F.Site F.depth × Fin 4) (X : Fin k → imaginaryQuaternions), IsSmallCurvature σ W → 1 ≤ k → k ≤ 3 →
    AreUnitVectors X →
    |bondDeriv (f F y) W c X| ≤ (if k = 3 then E₃ else E) / torusDecayFactor L δ (bondSpan y c)
  locality : IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W W' : F.GaugeField F.depth) (r k : ℕ)
      (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y r → k ≤ 2 →
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    |bondDeriv (subtractTrivial f F y) W (bondsAt y h) X - bondDeriv (subtractTrivial f F y) W' (bondsAt y h) X| ≤
      E / torusDecayFactor L δ r
end YangMills.Construction.LinearResponse

namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
def NearUniformTopResponse (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x →
    LinearResponse.IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → ∀ sign : Bool, AxialCellExpansionBounds T x f F V sign
def nearUniformTopResponseStatement : Prop := EventuallyInParameters NearUniformTopResponse
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison
variable {F : BlockFrame}
structure IsSmoothBoundedSlot (Q : ColdHalfLaw) (Cq : ℕ → ℝ) (r : ℕ) (h : ℝ) (Y : F.Cell)
    (K : AboveFrames F) (V : F.GaugeField F.top) : Prop where
  smooth : ∀ (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions),
    (∀ b, ‖η b‖ ≤ Q.ballRadius) → ContDiffAt ℝ r (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      K q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)
  deriv_bound : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    k < r → AreUnitVectors X →
    Q.HasSize Cq V (h * Real.exp (-(2 ^ 5 * Q.rate * bondSpan Y c))) Y fun η => bondDeriv (K η) V c X
abbrev IsSlot (Q : ColdHalfLaw) (Cq : ℕ → ℝ) (h : ℝ) (Y : F.Cell) (K : AboveFrames F)
    (V : F.GaugeField F.top) : Prop := IsSmoothBoundedSlot Q Cq 3 h Y K V

def SlotMeanAtOrder (ord : ℕ) (T : StepParameters) (Cq : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ (t : ℕ) (x h : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell) (K : AboveFrames F),
    IsAdmissibleAt T t x f F V → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → 0 < h →
    IsSmoothBoundedSlot (coldHalfLawAt T x f) Cq ord h Y K V →
      (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
        ContDiffAt ℝ ord (fun τ : Fin k → ℝ =>
          (coldHalfLawAt T x f).expectationOf K (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)) 0) ∧
      ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ ord →
        AreUnitVectors X → |bondDeriv ((coldHalfLawAt T x f).expectationOf K) V c X -
            (coldHalfLawAt T x f).expectation V (fun η => bondDeriv (K η) V c X)| ≤
          B * h * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c))
def slotMeanAtOrderStatement (ord : ℕ) : Prop :=
  ∀ Cq : StepParameters → ℕ → ℝ, (∀ T q, 0 ≤ Cq T q) → ∃ B : StepParameters → ℝ, (∀ T, 0 ≤ B T) ∧
    EventuallyInParameters fun T => SlotMeanAtOrder ord T (Cq (parametersBeforeSide T)) (B (parametersBeforeSide T))
abbrev SlotExpectationDerivAt := SlotMeanAtOrder 3
def slotExpectationDerivStatement : Prop :=
  ∀ Cq : StepParameters → ℕ → ℝ, (∀ T q, 0 ≤ Cq T q) → ∃ B : StepParameters → ℝ, (∀ T, 0 ≤ B T) ∧
    EventuallyInParameters fun T => SlotExpectationDerivAt T (Cq (sizeParameters T)) (B (parametersBeforeSide T))
abbrev secondOrderSlotMeanStatement : Prop := slotMeanAtOrderStatement 2
def IsSecondOrderRemainder (T : StepParameters) (x : ℝ) (f : LocalFamily) (Cq : ℕ → ℝ) (C h : ℝ)
    (Y : F.Cell) (K : AboveFrames F) (V : F.GaugeField F.top) : Prop :=
  IsSmoothBoundedSlot (coldHalfLawAt T x f) Cq 2 h Y K V ∧ MeasureTheory.Integrable (fun η => K η V *
      ballDensity (coldHalfLawAt T x f).radialWeight ((coldHalfLawAt T x f).exponent V) η) ∧
    ∀ (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |(coldHalfLawAt T x f).expectation V (fun η => bondDeriv (K η) V c X)| ≤
        C * h * Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c))

noncomputable def ColdHalfLaw.blockExponent (Q : ColdHalfLaw) {F : BlockFrame} (Y : F.Cell) : AboveFrames F :=
  fun η V => interpolatedBlockExponent 1 Q.a Q.chartRadius Q.coupling Q.mirrorRadius Y V η

def CutoffTermExpectationAt (T : StepParameters) (B : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
    IsAdmissibleAt T t x f F V → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    MeasureTheory.Integrable (fun η => (coldHalfLawAt T x f).cutoffTerm Y η V *
      ballDensity (coldHalfLawAt T x f).radialWeight ((coldHalfLawAt T x f).exponent V) η) ∧
    (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
      ContDiffAt ℝ 2 (fun τ : Fin k → ℝ =>
        (coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).cutoffTerm Y)
          (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)) 0) ∧
    ∀ (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |bondDeriv ((coldHalfLawAt T x f).expectationOf ((coldHalfLawAt T x f).cutoffTerm Y)) V c X| ≤
        B * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c))
def cutoffTermExpectationStatement : Prop := ∃ B : StepParameters → ℝ, (∀ T, 0 ≤ B T) ∧
    EventuallyInParameters fun T => CutoffTermExpectationAt T (B (parametersBeforeSide T))

/-- The same weighted sum controls the two dilations and the cubic slope remainder. -/
noncomputable def weightedBallGrowth (κ x : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) : ℝ :=
  1 + ∑ b : FrameChordBond F, Real.exp (-(κ * (cellSupDist (enclosingCell b.1.1) Y : ℝ))) * (1 + Real.sqrt x * ‖η b‖)
theorem one_le_weightedBallGrowth (κ x : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) :
    1 ≤ weightedBallGrowth κ x Y η :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
structure HasRemainderBounds (T : StepParameters) (x A : ℝ) (Y : F.Cell) (K : AboveFrames F) (V : F.GaugeField F.top) :
    Prop where
  smooth : ∀ (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    (∀ b, ‖η b‖ ≤ T.ballRadius) → ContDiffAt ℝ 2 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      K q.2 (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X q.1) V)) (0, η)
  deriv_le : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 → AreUnitVectors X →
    ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) →
      |bondDeriv (K η) V c X| ≤ A * Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c)) *
        x ^ (-(1 / 2) : ℝ) * weightedBallGrowth T.κ x Y η ^ 3
  gradNorm_le : ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 1 →
    AreUnitVectors X → ∀ (η : StepVariable (finiteCells F)) (b₀ : FrameChordBond F), (∀ b, ‖η b‖ < T.ballRadius) →
      bondGradNorm (fun ζ => bondDeriv (K ζ) V c X) b₀ η ≤ A * Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c)) *
        Real.exp (-(2 * T.κ * (cellSupDist (enclosingCell b₀.1.1) Y : ℝ))) * weightedBallGrowth T.κ x Y η ^ 3
def RemainderOfBoundsAt (T : StepParameters) (A : ℝ) (Cq : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell) (K : AboveFrames F),
    IsAdmissibleAt T t x f F V → HasRemainderBounds T x A Y K V →
    IsSecondOrderRemainder T x f Cq C (C * x ^ (-(1 / 2) : ℝ)) Y K V
def remainderOfBoundsStatement : Prop := ∀ A : StepParameters → ℝ, (∀ T, 0 ≤ A T) → ∃ (Cq : StepParameters → ℕ → ℝ)
    (C : StepParameters → ℝ), (∀ T q, 0 ≤ Cq T q) ∧ (∀ T, 0 < C T) ∧ EventuallyInParameters fun T =>
    RemainderOfBoundsAt T (A (parametersBeforeSide T)) (Cq (parametersBeforeSide T)) (C (parametersBeforeSide T))

def slopeTermBoundsStatement : Prop := ∃ A : StepParameters → ℝ, EventuallyInParameters fun T =>
    ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
      IsAdmissibleAt T t x f F V →
      HasRemainderBounds T x (A (parametersBeforeSide T)) Y ((coldHalfLawAt T x f).slopeTerm Y) V

/-- The radial correction and the slope error fit the same slot constants. -/
def DilationSlotsAt (T : StepParameters) (Cq : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
    IsAdmissibleAt T t x f F V →
    let Q := coldHalfLawAt T x f
    let slot := fun K : AboveFrames F => IsSecondOrderRemainder T x f Cq C (C * x ^ (-(1 / 2) : ℝ)) Y K V
    slot (Q.correctionTerm Y) ∧ slot (Q.slopeTerm Y) ∧ ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
        ContDiffAt ℝ 1 (fun ζ => Q.correction Y ζ V) η
def dilationSlotsStatement : Prop :=
  ∃ (Cq : StepParameters → ℕ → ℝ) (C : StepParameters → ℝ), (∀ T q, 0 ≤ Cq T q) ∧ (∀ T, 0 < C T) ∧
    EventuallyInParameters fun T => DilationSlotsAt T (Cq (parametersBeforeSide T)) (C (parametersBeforeSide T))
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.LocalComparison
open BlockAverages ColdStepAtMirrorFrames
def DerivDiffLeOfValueDiffLe : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (σ κ A h CE : ℝ) (F F' : BlockFrame) (G : F.GaugeField F.top → ℝ)
    (G' : F'.GaugeField F'.top → ℝ) (Y : F.Cell) (Y' : F'.Cell) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (q k : ℕ) (b : Fin k → (Fin 4 → ℤ) × Fin 4)
    (X : Fin k → imaginaryQuaternions), 0 < σ → 0 < κ → 1 ≤ A → 0 < h → k ≤ 2 →
    C₀ * (A * (1 + 64 / σ + (64 / σ) ^ 2 + 1)) + A ≤ CE →
    (∀ W : F.GaugeField F.top, IsSmallCurvature (5 / 4 * σ) W → ContDiffThreeAlongBonds G W) →
    (∀ W : F'.GaugeField F'.top, IsSmallCurvature (5 / 4 * σ) W → ContDiffThreeAlongBonds G' W) →
    (∀ (W : F.GaugeField F.top) (c : Fin 3 → F.Site F.top × Fin 4) (X' : Fin 3 → imaginaryQuaternions),
      IsSmallCurvature (5 / 4 * σ) W → AreUnitVectors X' → |bondDeriv G W c X'| ≤ A * h) →
    (∀ (W : F'.GaugeField F'.top) (c : Fin 3 → F'.Site F'.top × Fin 4) (X' : Fin 3 → imaginaryQuaternions),
      IsSmallCurvature (5 / 4 * σ) W → AreUnitVectors X' → |bondDeriv G' W c X'| ≤ A * h) →
    (∀ (W : F.GaugeField F.top) (W' : F'.GaugeField F'.top), IsSmallCurvature (5 / 4 * σ) W →
      IsSmallCurvature (5 / 4 * σ) W' → AgreeOnBall (finiteCells F) W (finiteCells F') W' Y Y' q →
      |G W - G' W'| ≤ A * h * Real.exp (-(κ * q / 2 ^ 7))) →
    IsSmallCurvature (9 / 8 * σ) V → IsSmallCurvature (9 / 8 * σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → (∀ l, BondWithinRadius q (b l)) → AreUnitVectors X →
    |bondDeriv G V (bondsAt Y b) X - bondDeriv G' V' (bondsAt Y' b) X| ≤ CE * h * Real.exp (-(2 * (κ / 2 ^ 10) * q))
end YangMills.Construction.LocalComparison

namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames TorusComparison
variable {F F' : BlockFrame}
noncomputable def weightedBondNorm {ι : Type} [Fintype ι] (κ : ℝ) (Y : F.Cell) (j : ι → (FrameChordBond F))
    (ζ : BondField ι) : ℝ := ∑ i, Real.exp (-(κ * bondDistToCell Y (j i))) * ‖ζ i‖
noncomputable def weightedBondNormSq {ι : Type} [Fintype ι] (κ : ℝ) (Y : F.Cell) (j : ι → (FrameChordBond F))
    (ζ : BondField ι) : ℝ := ∑ i, Real.exp (-(2 ^ 5 * κ * bondDistToCell Y (j i))) * ‖ζ i‖ ^ 2
def SmoothIncrementsOnTwoToriAt (P : StepParameters) (C : ℝ) : Prop :=
  (∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell)
    (i : Fin 4) (back : Bool), IsAdmissibleAt P t x f F V →
    |(coldHalfLawAt P x f).scoreRemainderAt (cellBond Y i back) 0 V| ≤ C / 2) ∧
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (ζ : BondField ι),
    IsAdmissibleAt P t x f F V → IsAdmissibleAt P t x f F' V' →
    IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E P.energyRatio f →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → IsShortPairing Y Y' q j j' → P.blockIndex ≤ q →
    (∀ i, ‖ζ i‖ < P.ballRadius) → |(coldHalfLawAt P x f).blockIncrement Y (toTorus j ζ) V -
        (coldHalfLawAt P x f).blockIncrement Y' (toTorus j' ζ) V'| ≤
      Real.exp (-(4 * P.κ * q)) * (C * weightedBondNorm P.κ Y j ζ) ∧
    |(coldHalfLawAt P x f).linearBlockPart Y (toTorus j ζ) V -
        (coldHalfLawAt P x f).linearBlockPart Y' (toTorus j' ζ) V'| ≤
      Real.exp (-(4 * P.κ * q)) * (C * weightedBondNorm P.κ Y j ζ + C * (x * weightedBondNormSq P.κ Y j ζ + 1)) ∧
    ∀ (i : Fin 4) (back : Bool),
      |(coldHalfLawAt P x f).scoreRemainderAt (cellBond Y i back) (toTorus j ζ) V -
        (coldHalfLawAt P x f).scoreRemainderAt (cellBond Y' i back) (toTorus j' ζ) V'| ≤
      Real.exp (-(4 * P.κ * q)) * C
def SmoothIncrementsOnTwoTori : Prop := ∃ C : StepParameters → ℝ, (∀ P, 0 ≤ C P) ∧ EventuallyInParameters fun P =>
    SmoothIncrementsOnTwoToriAt P (C (parametersBeforeSide P))
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.ResponseInTheExpansion
open BlockAverages ColdStepAtMirrorFrames Interpolation WeightedResponses
def ExpectationBoundedAt (T : ColdStepAtMirrorFrames.StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (g : StepVariable (finiteCells F) → ℝ) (M : ℝ),
    IsAdmissibleAt T t x f F V → (∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → |g η| ≤ M) →
    |(coldHalfLawAt T x f).expectation V g| ≤ M
def expectationBoundedStatement : Prop := EventuallyInParameters ExpectationBoundedAt

open TorusComparison FamilyNorms
variable {F F' : BlockFrame}
structure IsComparablePair (T : StepParameters) (x : ℝ) (f : LocalFamily) (α : ℝ) (q : ℕ) (Y : F.Cell) (Y' : F'.Cell)
    {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
    (j' : ι → (FrameChordBond F')) (K : AboveFrames F) (K' : AboveFrames F') (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) : Prop where
  left_contDiffOn : ContDiffOn ℝ 1 (fun η => K η V) {η | ∀ b, ‖η b‖ < T.ballRadius}
  right_contDiffOn : ContDiffOn ℝ 1 (fun η => K' η V') {η | ∀ b, ‖η b‖ < T.ballRadius}
  comparison : ComparisonHypotheses T.ballRadius T.chainParams.lam x T.κ α T.p T.blockIndex q Y Y' j j'
    ((coldHalfLawAt T x f).exponent V) (fun η => K η V) ((coldHalfLawAt T x f).exponent V') (fun η => K' η V')
theorem coldHalfExpectation_sub_le_of_agreeOnBall {T : StepParameters} {t q : ℕ} {x C s A : ℝ}
    {f : LocalFamily} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {Y : F.Cell} {Y' : F'.Cell} {K : AboveFrames F} {K' : AboveFrames F'}
    (hPair : bondsNearCellsPairStatement) (hFreeze : TorusFreezing.ExpectationDecouples T)
    (hOdd : Odd T.L) (hn : 0 < T.n₀) (hx : T.coupling ≤ x)
    (hFamily : IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hF' : IsCubicTopTorus T.L t T.n₀ F')
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hV' : IsSmallCurvature (5 / 4 * T.σ) V')
    (hAgree : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hA : T.Cs * (1 + T.energyRatio) ^ 2 * C ≤ A)
    (hComparable : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j : ι → FrameChordBond F)
      (j' : ι → FrameChordBond F'), IsShortPairing Y Y' q j j' → IsComparablePair T x f (C * s) q Y Y' j j' K K' V V') :
    |(coldHalfLawAt T x f).expectationOf K V - (coldHalfLawAt T x f).expectationOf K' V'| ≤
      A * s * Real.exp (-(T.κ * q / 2 ^ 7)) := by
  have hExtent (i : Fin 4) := (hAgree.1 i).resolve_left (hF.extent_ne_zero hn i)
  have hExtent' (i : Fin 4) := (hAgree.2.1 i).resolve_left (hF'.extent_ne_zero hn i)
  obtain ⟨ι, _, _, j, j', hj⟩ := hPair F F' Y Y' q (hF.1.symm ▸ hOdd) (hF'.1.trans hF.1.symm) hExtent hExtent'
  have had := hComparable ι j j' hj
  refine (hFreeze t x 1 (StepLaw.ofFamily f) F F' V V' Y Y' q ι j j' (C * s) (fun η => K η V)
    (fun η => K' η V') hx zero_le_one le_rfl hFamily hF hF' hV hV' hAgree hj
    (mul_nonneg hC hs) had.left_contDiffOn had.right_contDiffOn had.comparison).trans ?_
  change T.Cs * (1 + T.energyRatio) ^ 2 * (C * s) * _ ≤ _
  rw [← mul_assoc (T.Cs * (1 + T.energyRatio) ^ 2) C s]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hs) (Real.exp_pos _).le
def SmoothIncrementsComparableAt (T : StepParameters) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')),
    IsAdmissibleAt T t x f F V → IsAdmissibleAt T t x f F' V' →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → IsShortPairing Y Y' q j j' →
    IsComparablePair T x f (C * x ^ (-(1 / 2) : ℝ)) q Y Y' j j' ((coldHalfLawAt T x f).blockIncrement Y)
      ((coldHalfLawAt T x f).blockIncrement Y') V V' ∧
    IsComparablePair T x f C q Y Y' j j' ((coldHalfLawAt T x f).linearBlockPart Y)
      ((coldHalfLawAt T x f).linearBlockPart Y') V V' ∧
    ∀ (i : Fin 4) (back : Bool), IsComparablePair T x f C q Y Y' j j'
      ((coldHalfLawAt T x f).scoreRemainderAt (cellBond Y i back))
      ((coldHalfLawAt T x f).scoreRemainderAt (cellBond Y' i back)) V V'
def smoothIncrementsComparableStatement : Prop := ∃ C : StepParameters → ℝ, (∀ T, 0 ≤ C T) ∧
    EventuallyInParameters fun T => SmoothIncrementsComparableAt T (C (parametersBeforeSide T))

def remainderIsSlotAt (T : ColdStepAtMirrorFrames.StepParameters) (Cq : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x e : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (Y : F.Cell),
    IsAdmissibleAt T t x f F V → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → 0 < e →
    IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r →
    let Q := coldHalfLawAt T x f; let K := Q.blockSum r Y
    IsSlot Q Cq (C * (e / T.η₃) * x ^ (-(1 / 2) : ℝ)) Y K V ∧
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 → AreUnitVectors X →
      |Q.expectation V (fun η => bondDeriv (K η) V c X) - bondDeriv (K 0) V c X| ≤
        Cq 1 * (C * (e / T.η₃)) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c))
def remainderIsComparableAt (T : ColdStepAtMirrorFrames.StepParameters) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x e : ℝ) (f : LocalFamily) (F : BlockFrame) (V V' : F.GaugeField F.top)
    (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (Y : F.Cell)
    (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : ι → (FrameChordBond F)),
    IsAdmissibleAt T t x f F V → IsAdmissibleAt T t x f F V' →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → 0 < e →
    IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r →
    AgreeOnBall (finiteCells F) V (finiteCells F) V' Y Y q → IsShortPairing Y Y q j j' →
    IsComparablePair T x f (C * (e / T.η₃)) q Y Y j j' ((coldHalfLawAt T x f).blockSum r Y)
      ((coldHalfLawAt T x f).blockSum r Y) V V'
def remaindersAreSlotsStatement : Prop := ∃ (Cq : ColdStepAtMirrorFrames.StepParameters → ℕ → ℝ)
    (C : ColdStepAtMirrorFrames.StepParameters → ℝ), (∀ T q, 0 < Cq T q) ∧ (∀ T, 0 < C T) ∧
    EventuallyInParameters fun T => remainderIsSlotAt T (Cq (sizeParameters T)) (C (parametersBeforeSide T)) ∧
    remainderIsComparableAt T (C (parametersBeforeSide T))

attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem RemainderExpectation.exp_neg_le_div_torusDecayFactor {L : ℕ} {δ Cw κ u : ℝ} (hw : torusDecayFactor L δ u ≤
    Cw * Real.exp (2 * δ * u)) (hκ : 2 * δ ≤ κ) (hu : 0 ≤ u) : Real.exp (-(κ * u)) ≤ Cw / torusDecayFactor L δ u := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (torusDecayFactor_positive L δ u), one_mul]
  have hC : 0 < Cw := pos_of_mul_pos_left ((torusDecayFactor_positive L δ u).trans_le hw) (Real.exp_pos _).le
  exact hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hu)) hC.le)

open scoped Classical
theorem blockSumExpectationBounds (hM : slotExpectationDerivStatement) (hRS : remaindersAreSlotsStatement) :
    ∃ S Cr : ColdStepAtMirrorFrames.StepParameters → ℝ, (∀ U, 0 < S U) ∧ (∀ U, 0 ≤ Cr U) ∧
    EventuallyInParameters fun T =>
      remainderIsComparableAt T (Cr (parametersBeforeSide T)) ∧
      ∀ (t : ℕ) (x e : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
        (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (Y : F.Cell),
        IsAdmissibleAt T t x f F V → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
        0 < e → IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r →
        let Q := coldHalfLawAt T x f; let K := Q.blockSum r Y
        let A := S (parametersBeforeSide T) * (e / T.η₃) * x ^ (-(1 / 2) : ℝ)
        ContDiffThreeAlongBonds (Q.expectationOf K) V ∧
        (∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
          k ≤ 2 → AreUnitVectors X → |bondDeriv (Q.expectationOf K) V c X - bondDeriv (K 0) V c X| ≤
            A * Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c))) ∧
        ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
          1 ≤ k → k ≤ 3 → AreUnitVectors X →
          |bondDeriv (Q.expectationOf K) V c X - Q.expectation V (fun η => bondDeriv (K η) V c X)| ≤
            A * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) := by
  obtain ⟨Cq, Cr, hCq, hCr0, hSl⟩ := hRS
  obtain ⟨B, hB0, hMn⟩ := hM Cq (fun U q => (hCq U q).le)
  refine ⟨fun U => (B U + Cq (sizeParameters U) 1) * Cr U, Cr,
    fun U => mul_pos (add_pos_of_nonneg_of_pos (hB0 U) (hCq _ _)) (hCr0 U), fun U => (hCr0 U).le, ?_⟩
  refine EventuallyInParameters.mono_ordered (hMn.and (hSl.and (.coupling_floor 1))) ?_
  rintro T hD ⟨hMnT, ⟨hSlT, hAdT⟩, hy1⟩; let Bv := B (parametersBeforeSide T)
  let Crv := Cr (parametersBeforeSide T); let Cv := Cq (sizeParameters T) 1
  have hBv0 : 0 ≤ Bv := hB0 _; have hCr1 : 0 < Crv := hCr0 _
  have hCv0 : 0 < Cv := hCq _ _
  refine ⟨hAdT, fun t x e f F V r Y st hrow he hr => ?_⟩; have hη : 0 < T.η₃ := hD.η₃_pos
  have hxp : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith [st.coupling_le]) _
  have hh₀ : 0 < e / T.η₃ := by positivity
  obtain ⟨hslot, hnear⟩ := hSlT t x e f F V r Y st hrow he hr
  have hpos : 0 < Crv * (e / T.η₃) * x ^ (-(1 / 2) : ℝ) := by positivity
  obtain ⟨hsm, d2⟩ := hMnT t x _ f F V Y _ st hrow hpos hslot
  let Q := coldHalfLawAt T x f; let K := Q.blockSum r Y
  refine ⟨hsm, fun k c X hk hX => ?_, fun k c X hk1 hk3 hX => ?_⟩
  · have gap : |bondDeriv (Q.expectationOf K) V c X - Q.expectation V (fun η => bondDeriv (K η) V c X)| ≤
        Bv * (Crv * (e / T.η₃) * x ^ (-(1 / 2) : ℝ)) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp only [bondDeriv_eq_of_order_zero, ColdHalfLaw.expectationOf, sub_self, abs_zero]; positivity
      · exact d2 k c X hp (by omega) hX
    have hκ := hD.κ_pos
    have decay : Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) ≤ Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c)) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ T.κ * bondSpan Y c by positivity])
    have near := (hnear k c X hk hX).trans (mul_le_mul_of_nonneg_left
      (show Real.exp (-(2 ^ 5 * T.κ * bondSpan Y c)) ≤ Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c)) from
        Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ T.κ * bondSpan Y c by positivity]))
      (mul_nonneg (mul_nonneg hCv0.le (mul_nonneg hCr1.le hh₀.le)) hxp.le))
    refine (abs_sub_le _ (Q.expectation V (fun η => bondDeriv (K η) V c X)) _).trans
      ((add_le_add (gap.trans (mul_le_mul_of_nonneg_left decay (mul_nonneg hBv0 hpos.le))) near).trans_eq ?_)
    change _ = (Bv + Cv) * Crv * (e / T.η₃) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 6 * bondSpan Y c))
    dsimp only [Bv, Crv, Cv]; ring
  · refine (d2 k c X hk1 hk3 hX).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCv0.le : Bv ≤ Bv + Cv) hpos.le)
      (Real.exp_pos _).le).trans_eq ?_
    change _ = (Bv + Cv) * Crv * (e / T.η₃) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c))
    dsimp only [Bv, Crv, Cv]; ring

theorem blockSumExpectationNearValue (hM : WeightedResponses.slotExpectationDerivStatement)
    (hRS : remaindersAreSlotsStatement) : WeightedResponses.blockSumExpectationNearValueStatement := by
  obtain ⟨S, _, _, _, hB⟩ := blockSumExpectationBounds hM hRS; refine EventuallyInParameters.mono hB ?_
  rintro T ⟨-, hMean⟩
  exact ⟨S (parametersBeforeSide T), fun t x e f F V r Y k c X st hrow he hr _ hk hX =>
    (hMean t x e f F V r Y st hrow he hr).2.1 k c X hk hX⟩

namespace BlockRemainderMean
private theorem eventually_small (f : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (h : Filter.Tendsto f Filter.atTop (nhds 0)) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → f q ≤ ε := Filter.eventually_atTop.1 ((h.eventually_lt_const hε).mono fun _ hq => hq.le)
set_option maxRecDepth 4096 in
theorem torusDecayFactor_mul_exp_le (L : ℕ) (δ ε : ℝ) (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → torusDecayFactor L δ q * Real.exp (-(2 * δ * q)) ≤ ε := by
  exact eventually_small (fun q => torusDecayFactor L δ q * Real.exp (-(2 * δ * q))) hε
    ((TransportConditions.tendsto_weight_mul_exp_neg 16000 ((L : ℝ) ^ (1 / 640 : ℝ)) hδ).comp
      tendsto_natCast_atTop_atTop)
theorem mul_rpow_neg_half_le_one {w x : ℝ} (hw : 0 ≤ w) (hx : w ^ 2 + 1 ≤ x) : w * x ^ (-(1 / 2) : ℝ) ≤ 1 := by
  have hx0 : 0 < x := by nlinarith
  have e : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]
  have hs : w ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  rwa [e, ← div_eq_mul_inv, div_le_one (Real.sqrt_pos.2 hx0 : 0 < Real.sqrt x)]
end BlockRemainderMean
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
open BlockRemainderMean in
set_option maxRecDepth 100000 in
theorem blockRemainderMeanStatement_holds (hM : slotExpectationDerivStatement) (hRS : remaindersAreSlotsStatement)
    (hAbove : blockRemainderStatement) (hMB : expectationBoundedStatement) (hFz : TorusFreezing.expectationDecouples)
    (hCV : LocalComparison.DerivDiffLeOfValueDiffLe) (hBP : TorusComparison.bondsNearCellsPairStatement)
    (hJF : ParameterAssignments.EventuallyOfJoinWithCouplingFloor) : blockRemainderMeanStatement := by
  obtain ⟨S, Cr, hS, hCr0, hB⟩ := blockSumExpectationBounds hM hRS
  obtain ⟨C₀, hC₀, hcv⟩ := hCV
  have hP := hB.and (EventuallyInParameters.and hMB (EventuallyInParameters.and hFz hAbove))
  have hR : EventuallyInParameters fun T => T.IsOrdered ∧ 1 ≤ T.coupling :=
    .of_floors (fun _ => 0) 0 1 fun _ hT _ _ hy => ⟨hT, hy⟩
  let A₂ : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ := fun U => 1 + U.Cs * (1 + U.energyRatio) ^ 2 * (Cr U) + U.L + S U
  let CV : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ := fun U => C₀ * (A₂ U * (1 + 64 / U.σ + (64 / U.σ) ^ 2 + 1)) + A₂ U
  let ε₀ : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ := fun U => 2⁻¹ ^ 5 * U.L * U.η₃ / CV U
  choose! Nr hNr using fun (U : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters)
    (hL : 0 < U.L) (hδ : 0 < U.decayRate) (hε : 0 < ε₀ U) =>
    torusDecayFactor_mul_exp_le U.L U.decayRate (ε₀ U) hL hδ hε
  let w : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters → ℝ := fun U =>
    2 * S U * torusDecayFactor U.L U.decayRate (Nr U) * 2 ^ 6 / (U.L * U.η₃)
  refine hJF _ _ _ (fun c => c) (fun U => S U + 1) (fun U => w (parametersBeforeSide U) ^ 2 + 1) hP hR ?_
  rintro T c c' hc hc' hodd hn₀ hE hη hη1 hGc hK hY ⟨⟨hAdT, hMean⟩, hMBT, hFzT, hAboveT⟩ ⟨hDr, hy1⟩
  set T' : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters := { T with Cs := c, CE := c' } with hT'
  set U : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters := parametersBeforeSide T' with hU
  set Sv := S U with hSv; have hSvP : 0 < Sv := hS U
  have hκ : 0 < T.κ := hDr.κ_pos; have hσ : 0 < T.σ := hDr.σ_pos
  have hδ : 0 < T.decayRate := show 0 < T.κ / 2 ^ 10 by
    positivity
  have hLp : 0 < T.L := hodd.pos; have hL1 : (1 : ℝ) ≤ T.L := by exact_mod_cast hLp
  have hCr1 : 0 ≤ Cr U := hCr0 U
  have hE₃ : 0 ≤ T.energyRatio := show 0 ≤ T.E / T.η₃ by
    positivity
  have hKS : Sv + 1 ≤ T.CE := hK
  set A : ℝ := 1 + c * (1 + T.energyRatio) ^ 2 * Cr U + T.L + Sv with hA'
  have hn1 : 0 ≤ c * (1 + T.energyRatio) ^ 2 * Cr U := by positivity
  have hA1 : 1 ≤ A := by rw [hA']; linarith
  have hAfz : c * (1 + T.energyRatio) ^ 2 * Cr U ≤ A := by rw [hA']; linarith
  have hAdec : (T.L : ℝ) + Sv ≤ A := by rw [hA']; linarith
  set CVv : ℝ := C₀ * (A * (1 + 64 / T.σ + (64 / T.σ) ^ 2 + 1)) + A with hCVv
  have hCVP : 0 < CVv := by positivity
  have hε₀ : 0 < 2⁻¹ ^ 5 * (T.L : ℝ) * T.η₃ / CVv := by positivity
  have hNq := hNr U hLp hδ hε₀
  set Gn := torusDecayFactor T.L T.decayRate (Nr U) with hGn
  have hGnP : 0 < Gn := torusDecayFactor_positive _ _ _
  set wv : ℝ := 2 * Sv * Gn * 2 ^ 6 / (T.L * T.η₃) with hwv; have hYw : wv ^ 2 + 1 ≤ T.coupling := hY
  intro t x e f F r Y hfl hrow hF he hrem; have hx1 : 1 ≤ x := le_trans hy1 hfl
  have hxp : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hxp1 : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hwx : wv * x ^ (-(1 / 2) : ℝ) ≤ 1 := mul_rpow_neg_half_le_one (by positivity) (hYw.trans hfl)
  have stand : ∀ (V : F.GaugeField F.top), IsSmallCurvature (5 / 4 * T.σ) V → IsAdmissibleAt T' t x f F V :=
    fun V hV => ⟨hfl, IsNormBoundedLocalFamily.of_regular hrow, hF, hV⟩
  set Kb : AboveFrames F := (coldHalfLawAt T x f).blockSum r Y with hKb
  have smooth (V : F.GaugeField F.top) (hV : IsSmallCurvature (5 / 4 * T.σ) V) : ContDiffThreeAlongBonds
    ((coldHalfLawAt T x f).expectationOf Kb) V := (hMean t x (e + 1) f F V r Y (stand V hV) hrow
    (add_pos_of_nonneg_of_pos he zero_lt_one) (hrem.of_le (le_add_of_nonneg_right zero_le_one) hη)).1
  have dec (ε : ℝ) (hε : 0 < ε) (hr : IsTorusRemainder T.L T.σ T.decayRate ε (ε / T.η₃) r)
      (V : F.GaugeField F.top) (hV : IsSmallCurvature (5 / 4 * T.σ) V) (k : ℕ)
      (c₁ : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (h1' : 1 ≤ k) (h3 : k ≤ 3) (hX : AreUnitVectors X) : |bondDeriv ((coldHalfLawAt T x f).expectationOf Kb) V c₁ X -
          (coldHalfLawAt T x f).expectation V (fun η => bondDeriv (Kb η) V c₁ X)| ≤
        Sv * (ε / T.η₃) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c₁)) ∧
      |(coldHalfLawAt T x f).expectation V (fun η => bondDeriv (Kb η) V c₁ X)| ≤
        2⁻¹ ^ 7 * ((T.L : ℝ) * (if k = 3 then ε / T.η₃ else ε)) /
          torusDecayFactor T.L T.decayRate (bondSpan Y c₁) := by
    have st := stand V hV
    have hbl := (hAboveT t x ε f F V V r hfl hF hV hV hε.le hr).1
    refine ⟨(hMean t x ε f F V r Y st hrow hε hr).2.2 k c₁ X h1' h3 hX, ?_⟩
    refine hMBT t x f F V (fun η => bondDeriv (Kb η) V c₁ X) _ st fun η hη => ?_
    have hcl : InClosedBallProduct T'.ballRadius η := fun b' => (hη b').le
    by_cases hk : k = 3
    · subst k; rw [if_pos rfl, ← mul_div_assoc]; exact hbl.third_order Y η c₁ X hcl hX
    · rw [if_neg hk]; exact hbl.low_order Y η k c₁ X hcl h1' (by omega) hX
  refine ⟨fun V hV => ⟨smooth V hV, fun k c X h1 h3 hX => ?_⟩, fun V V' q k b X hV hV' hAg hk hbox hX => ?_⟩
  · apply hrem.bound_at_scale he hη (B := fun d =>
      2⁻¹ ^ 7 * ((T.L : ℝ) * (if k = 3 then d / T.η₃ else d)) / torusDecayFactor T.L T.decayRate (bondSpan Y c) +
        T.CE * ((T.L : ℝ) * d / T.η₃) * x ^ (-(1 / 2) : ℝ) * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)))
      (by by_cases h : k = 3 <;> simp [h] <;> fun_prop)
    intro d hd hr; obtain ⟨a, b⟩ := dec d hd hr V hV k c X h1 h3 hX
    have hs : Sv * (d / T.η₃) ≤ T.CE * ((T.L : ℝ) * d / T.η₃) :=
      (mul_le_mul_of_nonneg_right (by nlinarith : Sv ≤ T.CE * T.L) (by positivity : 0 ≤ d / T.η₃)).trans_eq (by ring)
    have gap := a.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hxp.le) (Real.exp_pos _).le)
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans gap)).trans (add_le_add b le_rfl)
  · apply hrem.bound_at_scale he hη (B := fun d => 2⁻¹ ^ 5 * ((T.L : ℝ) * d) / torusDecayFactor T.L T.decayRate q)
      (by fun_prop)
    intro ε hε hr
    set h₀ : ℝ := ε / T.η₃ with hh₀d; have hh₀ : 0 < h₀ := by positivity
    have third (W : F.GaugeField F.top) (c₁ : Fin 3 → F.Site F.top × Fin 4) (X' : Fin 3 → imaginaryQuaternions)
        (hW : IsSmallCurvature (5 / 4 * T.σ) W) (hX' : AreUnitVectors X') :
        |bondDeriv ((coldHalfLawAt T x f).expectationOf Kb) W c₁ X'| ≤ A * h₀ := by
      obtain ⟨a, b⟩ := dec ε hε hr W hW 3 c₁ X' (by norm_num) le_rfl hX'; rw [if_pos rfl] at b
      have hG1 : 1 ≤ torusDecayFactor T.L T.decayRate (bondSpan Y c₁) :=
        one_le_torusDecayFactor_of_nonneg T.L hδ.le (Nat.cast_nonneg _)
      have gap := a.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))))
      have gap' := gap.trans (mul_le_of_le_one_right (by positivity) hxp1)
      have center := b.trans (div_le_self (by positivity) hG1)
      have hab := abs_sub_abs_le_abs_sub (bondDeriv ((coldHalfLawAt T x f).expectationOf Kb) W c₁ X')
        ((coldHalfLawAt T x f).expectation W (fun η => bondDeriv (Kb η) W c₁ X'))
      have hscale := mul_le_mul_of_nonneg_right hAdec hh₀.le; rw [hh₀d] at hscale ⊢
      linarith only [gap', center, hab, hscale, show 0 ≤ (T.L : ℝ) * (ε / T.η₃) by positivity]
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hGq := torusDecayFactor_positive T.L T.decayRate (q : ℝ)
    by_cases hqN : Nr U ≤ q
    · have hres := hcv T.σ T.κ A h₀ CVv F F _ _ Y Y V V' q k b X hσ hκ hA1 hh₀ hk le_rfl smooth smooth third third
        (fun W W' hW hW' hA₂ => coldHalfExpectation_sub_le_of_agreeOnBall
        (T := T') (K := Kb) (K' := Kb) (C := Cr U) (s := h₀) hBP hFzT hodd hn₀ hfl
        (IsNormBoundedLocalFamily.of_regular hrow) hF hF hW hW' hA₂ hCr1 hh₀.le hAfz fun ι _ _ j j' hnp =>
        hAdT t x ε f F W W' r Y q ι j j' (stand W hW) (stand W' hW') hrow hε hr hA₂ hnp) hV hV' hAg hbox hX
      refine hres.trans ?_; have e1 := hNq q hqN
      have e2 : Real.exp (-(2 * T.decayRate * q)) ≤
          2⁻¹ ^ 5 * (T.L : ℝ) * T.η₃ / CVv / torusDecayFactor T.L T.decayRate q := by
        rw [le_div_iff₀ hGq, mul_comm]; exact e1
      calc CVv * h₀ * Real.exp (-(2 * (T.κ / 2 ^ 10) * q))
          ≤ CVv * h₀ * (2⁻¹ ^ 5 * (T.L : ℝ) * T.η₃ / CVv / torusDecayFactor T.L T.decayRate q) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := hh₀d.symm ▸ (by field_simp)
    · have hqlt : q < Nr U := by omega
      have c1 : ∀ {W : F.GaugeField F.top}, IsSmallCurvature (9 / 8 * T.σ) W → IsSmallCurvature (5 / 4 * T.σ) W :=
        fun {W} hW p hp => (hW p hp).trans (by linarith)
      have err (W : F.GaugeField F.top) (hW : IsSmallCurvature (9 / 8 * T.σ) W) :
          |bondDeriv ((coldHalfLawAt T x f).expectationOf Kb) W (bondsAt Y b) X - bondDeriv (Kb 0) W (bondsAt Y b) X| ≤
            Sv * h₀ * x ^ (-(1 / 2) : ℝ) := by
        exact ((hMean t x ε f F W r Y (stand W (c1 hW)) hrow hε hr).2.1 k (bondsAt Y b) X hk hX).trans
          (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))))
      have hfar : |bondDeriv (Kb 0) V (bondsAt Y b) X - bondDeriv (Kb 0) V' (bondsAt Y b) X| ≤
          2⁻¹ ^ 6 * ((T.L : ℝ) * ε) / torusDecayFactor T.L T.decayRate q :=
        (hAboveT t x ε f F V V' r hfl hF (c1 hV) (c1 hV') hε.le hr).2 Y q k b X hAg hk hbox hX
      have hGle : torusDecayFactor T.L T.decayRate q ≤ Gn :=
        torusDecayFactor_mono_of_nonneg T.L hδ.le hq0 (by exact_mod_cast hqlt.le)
      have small : 2 * (Sv * h₀ * x ^ (-(1 / 2) : ℝ)) ≤
          2⁻¹ ^ 6 * ((T.L : ℝ) * ε) / torusDecayFactor T.L T.decayRate q := by
        rw [le_div_iff₀ hGq]; refine (mul_le_mul_of_nonneg_left hGle (by positivity)).trans ?_
        have h5 := mul_le_mul_of_nonneg_right hwx (by positivity : 0 ≤ 2⁻¹ ^ 6 * (T.L : ℝ) * ε)
        rw [one_mul] at h5; refine le_trans ?_ (h5.trans_eq (by ring))
        rw [hwv, hh₀d]; exact le_of_eq (by field_simp)
      have chain {a b c d u v : ℝ} (ha : |a - b| ≤ u) (hb : |b - c| ≤ v) (hc : |d - c| ≤ u) : |a - d| ≤ 2 * u + v := by
        rw [abs_sub_comm d] at hc; linarith only [ha, hb, hc, abs_sub_le a b d, abs_sub_le b c d]
      exact (chain (err V hV) hfar (err V' hV')).trans ((add_le_add small le_rfl).trans_eq (by ring))

end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
def IsSmoothSlotOfSize (P : StepParameters) (x : ℝ) (f : LocalFamily) (Cq : ℕ → ℝ) (C h : ℝ) (Y : F.Cell)
    (K : AboveFrames F) (V : F.GaugeField F.top) : Prop :=
  IsSlot (coldHalfLawAt P x f) Cq h Y K V ∧
    ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 → AreUnitVectors X →
      |(coldHalfLawAt P x f).expectation V (fun η => bondDeriv (K η) V c X)| ≤
        C * h * Real.exp (-(2 ^ 5 * P.κ * bondSpan Y c))
def SmoothIncrementsAreSlotsAt (P : StepParameters) (Cq : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (Y : F.Cell),
    IsAdmissibleAt P t x f F V → IsRegularFamily P.L t P.n₀ P.σ P.decayRate P.E P.energyRatio f →
    IsSmoothSlotOfSize P x f Cq C (C * x ^ (-(1 / 2) : ℝ)) Y ((coldHalfLawAt P x f).blockIncrement Y) V ∧
    IsSmoothSlotOfSize P x f Cq C C Y ((coldHalfLawAt P x f).linearBlockPart Y) V ∧
    (∀ (i : Fin 4) (back : Bool), IsSmoothSlotOfSize P x f Cq C C Y
      ((coldHalfLawAt P x f).scoreRemainderAt (cellBond Y i back)) V)
def SmoothIncrementsAreSlots : Prop :=
  ∃ (Cq : StepParameters → ℕ → ℝ) (C : StepParameters → ℝ), (∀ P q, 0 ≤ Cq P q) ∧ (∀ P, 0 < C P) ∧
    EventuallyInParameters fun P => SmoothIncrementsAreSlotsAt P (Cq (sizeParameters P)) (C (parametersBeforeSide P))
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames FamilyNorms TorusComparison WeightedResponses ResponseInTheExpansion
theorem smoothIncrementExpectations_of_components (hM : slotExpectationDerivStatement) (hS : SmoothIncrementsAreSlots)
    (hA : smoothIncrementsComparableStatement) (hFz : TorusFreezing.expectationDecouples)
    (hCV : LocalComparison.DerivDiffLeOfValueDiffLe)
    (hBP : bondsNearCellsPairStatement) : SmoothIncrementExpectations := by
  classical
  obtain ⟨⟨Cq, Cs, hCq, hCs0, hSl⟩, ⟨Ca, hCa0, hAd⟩⟩ := hS, hA
  obtain ⟨B, hB0, hMn⟩ := hM Cq hCq; obtain ⟨C₀, hC₀, hcv⟩ := hCV
  have hP := hMn.and (hSl.and (hAd.and hFz))
  have hR : EventuallyInParameters fun P => P.IsOrdered ∧ 1 ≤ P.coupling :=
    .of_floors (fun _ => 0) 0 1 fun _ hP _ _ hy => ⟨hP, hy⟩
  let A₁ (U : StepParameters) := max 1 (max ((B U + Cs U) * Cs U) (U.Cs * (1 + U.energyRatio) ^ 2 * Ca U))
  refine SummableBounds.joinAtLoweredConstants _ _ _ (fun c => c)
    (fun U => C₀ * (A₁ U * (1 + 64 / U.σ + (64 / U.σ) ^ 2 + 1)) + A₁ U) hP hR ?_
  intro T c c' hc hc' hodd hn₀ hE hη hη1 hGc hK hPT hRT
  obtain ⟨⟨hMnT, hSlT, hAdT, hFzT⟩, ⟨hOrd, hy1⟩⟩ := hPT, hRT
  set T' : StepParameters := { T with Cs := c, CE := c' } with hT'
  set U : StepParameters := parametersBeforeSide T' with hU
  set Bv := B U with hBv; set Csv := Cs U with hCsv
  set Cav := Ca U with hCav; set Cqv := Cq (sizeParameters T') with hCqv
  have hCsP : 0 < Csv := hCs0 U
  have hCaN : 0 ≤ Cav := hCa0 U; have hBN : 0 ≤ Bv := hB0 U
  have hκ : 0 < T.κ := hOrd.κ_pos; have hσ : 0 < T.σ := hOrd.σ_pos
  let A := A₁ U; have hKA : C₀ * (A * (1 + 64 / T.σ + (64 / T.σ) ^ 2 + 1)) + A ≤ T.CE := hK
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAslot : (Bv + Csv) * Csv ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAfz : c * (1 + T.energyRatio) ^ 2 * Cav ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hACE : A ≤ T.CE := by linarith [(show 0 ≤ C₀ * (A * (1 + 64 / T.σ + (64 / T.σ) ^ 2 + 1)) by positivity)]
  intro t x f hfl hrow
  have stand : ∀ (F : BlockFrame) (V : F.GaugeField F.top), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 *
    T.σ) V → IsAdmissibleAt T' t x f F V := fun F V hF hV => ⟨hfl, IsNormBoundedLocalFamily.of_regular hrow, hF, hV⟩
  have mcmp : ∀ (h₀ h₁ : ℝ) (K : FramedFamily), 0 < h₀ → h₀ ≤ h₁ →
      (∀ (F : BlockFrame) (Y : F.Cell) (V : F.GaugeField F.top), IsAdmissibleAt T' t x f F V →
        IsSmoothSlotOfSize T' x f Cqv Csv (Csv * h₀) Y (K F Y) V) →
      (∀ (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell)
        (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
        (j' : ι → (FrameChordBond F')), IsAdmissibleAt T' t x f F V → IsAdmissibleAt T' t x f F' V' →
        AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → IsShortPairing Y Y' q j j' →
        IsComparablePair T' x f (Cav * h₁) q Y Y' j j' (K F Y) (K F' Y') V V') →
      ExpectationDecays T t x f h₀ K ∧ ExpectationIsLocal T t x f h₁ K := by
    intro h₀ h₁ K hh₀ hh hs hadm; have hh₁ := hh₀.trans_le hh
    have decay : ExpectationDecays {T with CE := A} t x f h₀ K := by
      intro F Y W hF hW; have hV := stand F W hF hW; obtain ⟨hslot, hmean⟩ := hs F Y W hV
      obtain ⟨hreg, hdiff⟩ := hMnT t x (Csv * h₀) f F W Y (K F Y) hV hrow (mul_pos hCsP hh₀) hslot
      refine ⟨hreg, fun k b X h1 h3 hX => ?_⟩
      have he : Real.exp (-(2 ^ 5 * T.κ * bondSpan Y b)) ≤ Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y b)) := by
        rw [Real.exp_le_exp]; linarith only [show 0 ≤ T.κ * (bondSpan Y b : ℝ) by positivity]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAslot hh₀.le) (Real.exp_pos _).le)
      rw [mul_assoc (Bv + Csv) Csv, add_mul, add_mul]
      exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hdiff k b X h1 h3 hX))).trans
        (add_le_add le_rfl ((hmean k b X h1 h3 hX).trans (mul_le_mul_of_nonneg_left he (by positivity))))
    constructor
    · intro F Y V hF hV; obtain ⟨hc, hd⟩ := decay F Y V hF hV
      refine ⟨hc, fun k b X h1 h3 hX => (hd k b X h1 h3 hX).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hACE hh₀.le) (Real.exp_pos _).le
    have third (F : BlockFrame) (Y : F.Cell) (hF : IsCubicTopTorus T.L t T.n₀ F)
        (W : F.GaugeField F.top) (b : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions)
        (hW : IsSmallCurvature (5 / 4 * T.σ) W) (hX : AreUnitVectors X) :
        |bondDeriv ((coldHalfLawAt T x f).expectationOf (K F Y)) W b X| ≤ A * h₁ := by
      refine ((decay F Y W hF hW).2 3 b X (by norm_num) le_rfl hX).trans ?_
      have hA0 := zero_le_one.trans hA1
      exact (mul_le_of_le_one_right (mul_nonneg hA0 hh₀.le)
        (Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity)))).trans (mul_le_mul_of_nonneg_left hh hA0)
    intro F F' Y Y' V V' q k b X hF hF' hV hV' hAg hk hbox hX
    refine hcv T.σ T.κ A h₁ T.CE F F' _ _ Y Y' V V' q k b X hσ hκ hA1 hh₁ hk hKA (fun W hW => (decay F Y W hF hW).1)
      (fun W hW => (decay F' Y' W hF' hW).1) (third F Y hF) (third F' Y' hF') ?_ hV hV' hAg hbox hX
    intro W W' hW hW' hA₂
    exact coldHalfExpectation_sub_le_of_agreeOnBall (T := T') (K := K F Y) (K' := K F' Y') hBP hFzT
      hodd hn₀ hfl (IsNormBoundedLocalFamily.of_regular hrow) hF hF' hW hW' hA₂ hCaN hh₁.le hAfz
      fun ι _ _ j j' hnp => hadm F F' W W' Y Y' q ι j j' (stand F W hF hW) (stand F' W' hF' hW') hA₂ hnp
  have hxp : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨bd, bl⟩ := mcmp _ _ (fun _ Y => (coldHalfLawAt T x f).blockIncrement Y) hxp le_rfl
    (fun F Y V hV => (hSlT t x f F V Y hV hrow).1) (fun F F' V V' Y Y' q ι _ _ j j' hV hV' hAg hnp =>
    (hAdT t x f F F' V V' Y Y' q ι j j' hV hV' hrow hAg hnp).1)
  obtain ⟨ld, ll⟩ := mcmp _ _ (fun _ Y => (coldHalfLawAt T x f).linearBlockPart Y) one_pos le_rfl
    (fun F Y V hV => by rw [mul_one]; exact (hSlT t x f F V Y hV hrow).2.1)
    (fun F F' V V' Y Y' q ι _ _ j j' hV hV' hAg hnp => by
      rw [mul_one]
      exact (hAdT t x f F F' V V' Y Y' q ι j j' hV hV' hrow hAg hnp).2.1)
  exact ⟨bd, bl, ld, ll, fun i back =>
    mcmp _ 1 _ one_pos le_rfl
      (fun F Y V hV => by rw [mul_one]; exact (hSlT t x f F V Y hV hrow).2.2 i back)
      (fun F F' V V' Y Y' q ι _ _ j j' hV hV' hAg hnp => by
        rw [mul_one]
        exact (hAdT t x f F F' V V' Y Y' q ι j j' hV hV' hrow hAg hnp).2.2 i back)⟩
end YangMills.Construction.WeightedResponses
