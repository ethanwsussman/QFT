import YangMills.Polymers.Contours.ConvexityOfASetting
import YangMills.Polymers.Bounds.ReferenceAtParameters
import YangMills.Polymers.Observables.FloorsOfTheLocalChainProof
import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Polymers.Bounds.SumOfTheWeightsAboutACell
import YangMills.Polymers.Frames.CalculusOfLocalTerms
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
variable {F : BlockFrame}
noncomputable def localExpansionTail (T : StepParameters) (A : ℝ) (r : ℕ) : ℝ :=
  (T.L : ℝ) ^ 4 * A * (1 / torusDecayFactor T.L T.decayRate ((T.L * (r / 4) : ℕ) : ℝ) +
    (1 / T.η₃) * (2 * ((T.L * (r / 4) : ℕ) : ℝ) + 5) ^ 4 * Real.exp (-(T.chainParams.δ₂ / 8 * r)))
def LocalExpansionParametersAt (A : ℝ → ℕ → ColdChainParameters → ℝ → ℝ) (T : StepParameters) : Prop :=
  ∀ r : ℕ, T.blockIndex ≤ r → 16 ≤ r ∧ T.Ct * Real.exp (-(T.chainParams.δ₂ / 8 * r)) ≤ 1 / 64 ∧
    localExpansionTail T (A T.a T.L T.chainParams T.Ct) r ≤ 2⁻¹ ^ 8 / torusDecayFactor T.L T.decayRate r
def LocalExpansionParametersEventually : Prop :=
  ∀ A : ℝ → ℕ → ColdChainParameters → ℝ → ℝ, EventuallyInParameters (LocalExpansionParametersAt A)
namespace ZeroFamilyRegular
attribute [local irreducible] BlockAverages.torusDecayFactor in
theorem torusDecayWeight_nonneg (L : ℕ) (δ x : ℝ) : 0 ≤ torusDecayFactor L δ x :=
  le_of_lt (BlockAverages.torusDecayFactor_positive L δ x)
theorem bondDeriv_zero {j k : ℕ} (W : F.GaugeField j) (c : Fin k → F.Site j × Fin 4)
    (X : Fin k → imaginaryQuaternions) : bondDeriv (fun _ : F.GaugeField j => (0 : ℝ)) W c X = 0 := by
  simp [bondDeriv, iteratedFDeriv_fun_zero]
end ZeroFamilyRegular
def CentredExpansionsBoundedAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (star : Bool), T.coupling ≤ x →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V →
    CentredExpansionBounds star T.a T.chainParams.ρA T.ballRadius T.κ T.decayRate T.E T.energyRatio T.Ct T.L
      (frameRadius x) f V
def CentredExpansionsBounded : Prop := EventuallyInParameters CentredExpansionsBoundedAt

def CellExponentsBoundedAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (F : BlockFrame) (V : F.GaugeField F.top) (star : Bool), T.coupling ≤ x →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
    CellExponentBounds star T.a T.chainParams.ρA T.ballRadius x T.κ T.Ct (frameRadius x) V ∧
    ∀ (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ T.ballRadius) →
      ContDiffAt ℝ 4 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        cellExponent star T.a T.chainParams.ρA x (frameRadius x) Y (leftTranslate (bondSpread c X q.1) V) q.2) (0, η)
def CellExponentsBounded : Prop := EventuallyInParameters CellExponentsBoundedAt
def ExponentsConvexAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top) (star : Bool) (ν : ℝ),
    T.coupling ≤ x → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V → 0 ≤ ν → ν ≤ 1 →
    StepExponentIsConvex star T.a T.chainParams.ρA T.ballRadius T.chainParams.lam x T.κ (frameRadius x) f ν V
def exponentConvexityStatement : Prop := EventuallyInParameters ExponentsConvexAt
def ExpansionAtFrameLocalityAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → ∀ star : Bool,
      ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r k : ℕ)
        (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
        IsCubicTopTorus T.L t T.n₀ F' → IsSmallCurvature (5 / 4 * T.σ) V' →
        AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r → T.blockIndex ≤ r → k ≤ 2 →
        (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
        |bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y 0) V (bondsAt Y h) X -
          bondDeriv (cellCentredExpansion star T.a T.chainParams.ρA (frameRadius x) f Y' 0) V' (bondsAt Y' h) X| ≤
          2⁻¹ ^ 8 * T.E / torusDecayFactor T.L T.decayRate r
def ExpansionAtFrameLocality : Prop := EventuallyInParameters ExpansionAtFrameLocalityAt

def ExpansionSecondDerivFlatAt (T : StepParameters) : Prop := ∀ (t m : ℕ) (f : LocalFamily) (F : BlockFrame),
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    ∀ (Y : F.Cell) (c : Fin 2 → F.Site F.top × Fin 4) (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA m f Y 0) (uniformField F F.top) c X| ≤
        (T.L : ℝ) ^ (-(1 / 4 : ℝ)) * T.E / torusDecayFactor T.L T.decayRate (bondSpan Y c)
def ExpansionSecondDerivFlat : Prop := EventuallyInParameters ExpansionSecondDerivFlatAt
def InBallProduct (ρ : ℝ) (η : StepVariable (finiteCells F)) : Prop := ∀ b, ‖η b‖ < ρ
structure ExpansionTransportBounds (star : Bool) (a ρA ρ δ E E₃ : ℝ) (L m : ℕ) (f : LocalFamily)
    (V : F.GaugeField F.top) : Prop where
  smooth : ∀ Y : F.Cell, ContDiffThreeAlongBonds (cellCentredExpansion star a ρA m f Y 0) V
  lowDeriv : ∀ (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
    1 ≤ k → k ≤ 2 → AreUnitVectors X →
    |bondDeriv (cellCentredExpansion star a ρA m f Y 0) V c X| ≤ 2⁻¹ ^ 6 * E / torusDecayFactor L δ (bondSpan Y c)
  thirdDeriv : ∀ (Y : F.Cell) (η : StepVariable (finiteCells F)) (c : Fin 3 → F.Site F.top × Fin 4)
    (X : Fin 3 → imaginaryQuaternions), InBallProduct ρ η → AreUnitVectors X →
    |bondDeriv (cellCentredExpansion star a ρA m f Y η) V c X| ≤ 2⁻¹ ^ 6 * E₃ / torusDecayFactor L δ (bondSpan Y c)
def ExpansionLocalAboveFrame (star : Bool) (a ρA δ E : ℝ) (L m : ℕ) (f : LocalFamily) {F' : BlockFrame}
    (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) : Prop :=
  ∀ (k : ℕ) (h : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions), k ≤ 2 →
    (∀ l, BondWithinRadius r (h l)) → AreUnitVectors X →
    |bondDeriv (cellCentredExpansion star a ρA m f Y 0) V (bondsAt Y h) X -
      bondDeriv (cellCentredExpansion star a ρA m f Y' 0) V' (bondsAt Y' h) X| ≤ 2⁻¹ ^ 5 * E / torusDecayFactor L δ r
def expansionTransportAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x →
    IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → ∀ star,
      ExpansionTransportBounds star T.a T.chainParams.ρA T.ballRadius T.decayRate T.E T.energyRatio T.L
        (frameRadius x) f V ∧
      ∀ (F' : BlockFrame) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
        IsCubicTopTorus T.L t T.n₀ F' → IsSmallCurvature (5 / 4 * T.σ) V' →
        AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r →
        ExpansionLocalAboveFrame star T.a T.chainParams.ρA T.decayRate T.E T.L (frameRadius x) f V V' Y Y' r
def expansionTransportStatement : Prop := EventuallyInParameters expansionTransportAt
theorem EventuallyInParameters.mono_ordered {P Q : StepParameters → Prop} (hp : EventuallyInParameters P)
    (h : ∀ T, T.IsOrdered → P T → Q T) : EventuallyInParameters Q := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_ordered, eventuallyInParameters_iff.mp hp] with T hT hP using h T hT hP

/-- The Haar, gap and convexity estimates may use the same parameter thresholds. -/
structure ComparisonFloors (T : StepParameters) : Prop where
  Ct : 1 ≤ T.Ct
  slope : 2 * (T.chainParams.lam + 1) ≤ T.Ct
  κ : 64 * T.κ ≤ T.chainParams.δ₂
  blockIndex : 16 ≤ T.blockIndex
  n₀ : 2 ≤ T.n₀
  coupling : 2 ≤ T.coupling

theorem eventually_comparisonFloors : EventuallyInParameters ComparisonFloors := by
  refine @fun a _ => ⟨0, fun L _ _ c hc => ?_⟩
  have hδ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  refine ⟨max 1 (2 * (c.lam + 1)), fun Ct hCt => ⟨c.δ₂ / 64, by positivity,
    fun κ _ hκ => ⟨1, one_pos, fun _ _ _ _ => ⟨16, fun _ hn => ⟨1, one_pos,
    fun _ _ _ _ _ => ⟨0, fun _ _ _ _ => ⟨2, fun _ hn₀ => ⟨0, fun _ _ => ⟨2, fun _ hy => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  obtain ⟨h1, hs⟩ := max_le_iff.mp hCt; refine ⟨h1, hs, ?_, hn, hn₀, hy⟩
  change 64 * κ ≤ c.δ₂; linarith only [hκ]

def ConvexityOfHessianFloorPlusSmallRows : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ x ℓ₀ κ : ℝ) (d : ι → ι → ℝ) (A R : BondField ι → ℝ) (KA KR : ι → ι → ℝ),
    0 < ρ → 0 < x → 0 < ℓ₀ → 0 ≤ κ → (∀ b b', 0 ≤ d b b') → (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 3 A η) →
    (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ) → ContDiffAt ℝ 3 R η) →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ u : BondField ι, ℓ₀ * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong A η u u) →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b b' : ι) (e e' : BondVector),
      |secondDerivAlong A η (bondVariation b e) (bondVariation b' e')| ≤ KA b b' * ‖e‖ * ‖e'‖) →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b b' : ι) (e e' : BondVector),
      |secondDerivAlong R η (bondVariation b e) (bondVariation b' e')| ≤ KR b b' * ‖e‖ * ‖e'‖) →
    (∀ b b', KA b b' = KA b' b) → (∀ b b', KR b b' = KR b' b) → (∀ b b', 0 ≤ KR b b') →
    (∀ b, ∑ b', KA b b' * (Real.exp (2 * κ * d b b') - 1) ≤ ℓ₀ / 16) →
    (∀ b, ∑ b', KR b b' * Real.exp (2 * κ * d b b') ≤ x * ℓ₀ / 16) →
    ∃ Φ : BondField ι → ℝ, (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → Φ η = x * A η + R η) ∧
      IsUniformlyConvexDecaying ρ (x * ℓ₀ / 4) κ d Φ (fun b b' => x * KA b b' + KR b b') ∧ ∀ (b : ι) (e : BondVector),
        bondPartialDeriv Φ b 0 e = x * bondPartialDeriv A b 0 e + bondPartialDeriv R b 0 e

def GaussianMomentBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ m κ W : ℝ) (d : ι → ι → ℝ)
    (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) (χ : ℝ → ℝ),
    0 < ρ → 0 < m → 0 ≤ κ → IsRadialCutoff ρ χ → IsPseudoMetricOnBonds d → IsUniformlyConvexDecaying ρ m κ d Ψ K →
    (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) →
    (∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt m * ‖e‖) →
    ∀ (q : ℕ) (b₀ : ι), ballExpectation χ Ψ (fun η => ‖η b₀‖ ^ (2 * q)) ≤
      (∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * W)) / m ^ q

def readInChart {E : Type} (G : F.GaugeField F.depth → E) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : E :=
  G (chartedField (fun x i => w x i + stepCoordinates η x i) V)
def gapExcessSum (A : ℝ) (W : F.GaugeField F.depth) : ℝ :=
  ∑ c ∈ innerBonds (finiteCells F) F.top, (haarGap (A * ‖contourAverage W c‖) - haarGap A)
def haarExcessSum (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ b : FrameChordBond F, haarLogRatio (w b.1.1 b.1.2 + stepCoordinates η b.1.1 b.1.2)
def centredExpansionSum (f : LocalFamily) (W : F.GaugeField F.depth) : ℝ :=
  ∑ y ∈ sitesOfCells (finiteCells F) F.depth, subtractTrivial f F y W
def expansionDecayKernel (F : BlockFrame) (δ : ℝ) (b b' : FrameChordBond F) : ℝ :=
  ∑ y ∈ sitesOfCells (finiteCells F) F.depth, Real.exp (-(δ / 3 * ((siteSupDist y b.1.1 : ℝ) +
    siteSupDist y b'.1.1 + siteSupDist b.1.1 b'.1.1)))
structure HasDecayingDerivs (L t n₀ : ℕ) (σ δ E E₃ : ℝ) (f : LocalFamily) : Prop where
  smooth : LocalFamilySmooth L t n₀ σ f
  decay : LocalFamilyDecay L t n₀ σ δ E E₃ f
def exponentInChart (a x : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (f : LocalFamily) (ν : ℝ)
    (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ :=
  x * (chartedEnergyAt a w V η - chartedEnergyAt a w V 0) - readInChart (gapExcessSum (a * x)) w V η -
    haarExcessSum w η - ν * readInChart (centredExpansionSum f) w V η
def ChartSecondDerivBound : Prop := ∃ (C : ℝ) (T : imaginaryQuaternions → BondVector → imaginaryQuaternions), 0 < C ∧
    ∀ (F : BlockFrame) (U : F.GaugeField F.top) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.depth → E),
    (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1) → ContDiffThreeAlongBonds G (chartedField w U) →
    ContDiffAt ℝ 3 (readInChart G w U) 0 ∧ (∀ (b : FrameChordBond F) (e : BondVector), ‖T (w b.1.1 b.1.2) e‖ ≤ C * ‖e‖ ∧
      fderiv ℝ (readInChart G w U) 0 (bondVariation b e) =
        bondDeriv G (chartedField w U) ![b.1] ![T (w b.1.1 b.1.2) e]) ∧
    ∀ (B₁ : (FrameChordBond F) → ℝ) (B₂ : (FrameChordBond F) → (FrameChordBond F) → ℝ),
      (∀ (b : FrameChordBond F) (X : imaginaryQuaternions), ‖X‖ = 1 →
        ‖bondDeriv G (chartedField w U) ![b.1] ![X]‖ ≤ B₁ b) →
      (∀ (b b' : FrameChordBond F) (X X' : imaginaryQuaternions), ‖X‖ = 1 → ‖X'‖ = 1 →
        ‖bondDeriv G (chartedField w U) ![b'.1, b.1] ![X', X]‖ ≤ B₂ b' b) →
      ∀ (b b' : FrameChordBond F) (e e' : BondVector),
        ‖fderiv ℝ (readInChart G w U) 0 (bondVariation b e)‖ ≤ C * B₁ b * ‖e‖ ∧
        ‖fderiv ℝ (fun ζ => fderiv ℝ (readInChart G w U) ζ (bondVariation b e)) 0 (bondVariation b' e')‖ ≤
          (C ^ 2 * B₂ b' b + if b = b' then C * B₁ b else 0) * ‖e‖ * ‖e'‖
section Coupling
open Filter Topology
private lemma frameRadius_lower_bound (x : ℝ) : x ^ (1 / 100 : ℝ) / 2 ^ 11 - 1 ≤ (frameRadius x : ℝ) := by
  let r := ⌈x ^ (1 / 100 : ℝ)⌉₊
  have hdiv : (r : ℝ) ≤ 2048 * ((frameRadius x : ℝ) + 1) := by
    exact_mod_cast (show r ≤ 2048 * (r / 2048 + 1) by omega)
  have h := (Nat.le_ceil _ : x ^ (1 / 100 : ℝ) ≤ (r : ℝ)); linarith
theorem tendsto_frameRadius : Tendsto (fun x : ℝ => (frameRadius x : ℝ)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => x ^ (1 / 100 : ℝ) / 2 ^ 11 - 1) atTop atTop := tendsto_atTop_add_const_right _ _
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).atTop_div_const (by norm_num))
  exact tendsto_atTop_mono frameRadius_lower_bound h
theorem eventually_mul_exp_neg_frameRadius_le_rpow (A p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, A * Real.exp (-(c * frameRadius x)) ≤ x ^ (-p) := by
  filter_upwards [ResponseInTheExpansion.LocalChainFloorsAux.eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 100) hc (by norm_num : (0 : ℝ) < 2048) A p] with x h
  apply h; linarith [frameRadius_lower_bound x]
theorem eventually_mul_rpow_exp_neg_frameRadius_le_one (A p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, A * x ^ p * Real.exp (-(c * frameRadius x)) ≤ 1 := by
  filter_upwards [eventually_mul_exp_neg_frameRadius_le_rpow A p hc, eventually_gt_atTop 0] with x h hx
  rw [Real.rpow_neg hx.le, ← one_div] at h
  calc A * x ^ p * Real.exp (-(c * frameRadius x)) = A * Real.exp (-(c * frameRadius x)) * x ^ p := by ring
       _ ≤ 1 := (le_div_iff₀ (Real.rpow_pos_of_pos hx p)).mp h
end Coupling
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.Estimates
open ColdStepAtMirrorFrames Filter Topology
def frameRadiusGrowthStatement : Prop := ∀ A c : ℝ, 0 < A → 0 < c → ∃ y : ℝ, 1 ≤ y ∧ ∀ x : ℝ, y ≤ x →
    A * x ^ 2 * Real.exp (-(c * frameRadius x)) ≤ 1 ∧ A ≤ frameRadius x
theorem frameRadiusGrowth : frameRadiusGrowthStatement := fun A c hA hc => by
  obtain ⟨y, hy⟩ := eventually_atTop.mp ((eventually_mul_rpow_exp_neg_frameRadius_le_one A 2 hc).and
    (tendsto_frameRadius.eventually_ge_atTop A))
  refine ⟨max 1 y, le_max_left _ _, fun x hx => ?_⟩
  simpa only [Real.rpow_two] using hy x ((le_max_right _ _).trans hx)
end YangMills.Construction.Estimates

namespace YangMills.Construction.SummableBounds
open ColdStepAtMirrorFrames
/-- One exponential estimate controls both the frame displacement and the scaled slope. -/
theorem frameRadius_bounds (hF : Estimates.frameRadiusGrowthStatement) (Cf C : ℝ) {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ y : ℝ, 1 ≤ y ∧ ∀ x : ℝ, y ≤ x → 16 ≤ frameRadius x ∧ frameDecayBound Cf δ (frameRadius x) ≤ 2⁻¹ ^ 10 * σ ∧
      frameDecayBound Cf δ (frameRadius x) ≤ 2⁻¹ ^ 10 ∧ C * x ^ 2 * frameDecayBound Cf δ (frameRadius x) ≤ 1 ∧
      x ^ 2 * Real.exp (-(δ / 4 * frameRadius x)) ≤ 1 := by
  let ε := (2 : ℝ)⁻¹ ^ 10 * min σ 1
  have hε : 0 < ε := by unfold ε; positivity
  let A := max 16 (max (Cf / ε) (C * Cf))
  have h16 : 16 ≤ A := le_max_left _ _
  have hA : 0 < A := lt_of_lt_of_le (by norm_num) h16
  obtain ⟨y, hy, h⟩ := hF A (δ / 4) hA (by positivity); refine ⟨y, hy, fun x hx => ?_⟩
  obtain ⟨hbound, hm⟩ := h x hx
  have hgap : frameDecayBound Cf δ (frameRadius x) ≤ ε := by
    rw [frameDecayBound, ← div_le_one hε, ← div_mul_eq_mul_div]
    refine (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le).trans hbound
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_mul_of_one_le_right hA.le (one_le_pow₀ (hy.trans hx)))
  refine ⟨by exact_mod_cast h16.trans hm, hgap.trans ?_, hgap.trans ?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · exact mul_le_of_le_one_right (by positivity) (min_le_right _ _)
  · unfold frameDecayBound; rw [← mul_assoc, mul_right_comm C]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)) (Real.exp_pos _).le).trans hbound
  · exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (by linarith : 1 ≤ A))
      (Real.exp_pos _).le).trans hbound
end YangMills.Construction.SummableBounds

namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
variable {F : BlockFrame}
structure IsChartBasePoint (T : StepParameters) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) : Prop where
  room : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ + T.ballRadius ≤ T.chainParams.ρA
  small : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ + T.ballRadius ≤ 1 / (64 * (T.L : ℝ))
  curvature_small : IsSmallCurvature (41 / 64 * T.σ) (chartedField w V)
  contour_near_one : ∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (g : Equiv.Perm (Fin 4)), h ∈ centredCube T.L →
    ‖contourHolonomyDefect (chartedField w V) V c h g - 1‖ + 5 * (T.L : ℝ) * T.ballRadius ≤ 1 / 2
def exponentMinusEnergy (a x : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (f : LocalFamily)
    (ν : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ :=
  exponentInChart a x w f ν V η - x * chartedEnergyAt a w V η
def RemainderExponentBoundsWithSlopeAt (T : StepParameters) (slope row : ℝ → ℝ) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (ν : ℝ), T.coupling ≤ x →
    HasDecayingDerivs T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    IsChartBasePoint T w V → 0 ≤ ν → ν ≤ 1 →
    ∃ K : (FrameChordBond F) → (FrameChordBond F) → ℝ, (∀ b b', 0 ≤ K b b') ∧ (∀ b b', K b b' = K b' b) ∧
      (∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
        ContDiffAt ℝ 3 (exponentMinusEnergy T.a x w f ν V) η) ∧
      (∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) →
        ∀ (b b' : FrameChordBond F) (e e' : BondVector),
          |secondDerivAlong (exponentMinusEnergy T.a x w f ν V) η (bondVariation b e) (bondVariation b' e')| ≤
            K b b' * ‖e‖ * ‖e'‖) ∧
      (∀ b, ∑ b', K b b' * Real.exp (2 * T.κ * chordBondDist F b b') ≤ row x) ∧
      ∀ (η : StepVariable (finiteCells F)), (∀ b, ‖η b‖ ≤ T.ballRadius) → ∀ (b : FrameChordBond F) (e : BondVector),
          |bondPartialDeriv (exponentMinusEnergy T.a x w f ν V) b η e| ≤ slope x * ‖e‖
def RemainderExponentBoundsAt (T : StepParameters) : Prop := RemainderExponentBoundsWithSlopeAt T
    (fun x => Real.sqrt (x * T.chainParams.lam / 4) - 1) (fun x => x * T.chainParams.lam / 16)
def RemainderExponentBounds : Prop := EventuallyInParameters RemainderExponentBoundsAt
def UniformRemainderExponentBoundsAt (T : StepParameters) : Prop := ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
    RemainderExponentBoundsWithSlopeAt T (fun x => min M (Real.sqrt (x * T.chainParams.lam / 4) - 1))
      (fun x => min N (x * T.chainParams.lam / 16))
def UniformRemainderExponentBounds : Prop := EventuallyInParameters UniformRemainderExponentBoundsAt
def ConvexAboveChartPointAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x : ℝ) (f : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (ν : ℝ), T.coupling ≤ x →
    HasDecayingDerivs T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f → IsCubicTopTorus T.L t T.n₀ F →
    IsSmallCurvature (5 / 4 * T.σ) V → IsChartBasePoint T w V → (∀ (b : FrameChordBond F) (e : BondVector), ‖e‖ = 1 →
      x * |bondPartialDeriv (chartedEnergyAt T.a w V) b 0 e| ≤ 1) → 0 ≤ ν → ν ≤ 1 →
    IsConvexClassMember T.ballRadius (x * T.chainParams.lam / 4) T.κ (chordBondDist F) (exponentInChart T.a x w f ν V) ∧
    ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → ∀ (b : FrameChordBond F) (e : BondVector),
        |bondPartialDeriv (exponentInChart T.a x w f ν V) b η e| ≤
          (T.Ct * T.ballRadius + T.chainParams.lam + 1) * x * ‖e‖
def ConvexAboveChartPoint : Prop := EventuallyInParameters ConvexAboveChartPointAt

def FrameBoundsForParameters (T : StepParameters) : Prop := ∃ Cf C : ℝ, 0 < Cf ∧ 1 ≤ C ∧
    (Cf ≤ T.Ct ∧ C + 9 * T.L * 2⁻¹ ^ 10 ≤ T.Ct ∧
      ∀ x, T.coupling ≤ x → frameDecayBound Cf T.chainParams.δ₂ (frameRadius x) ≤ 2⁻¹ ^ 10) ∧
    C ≤ T.Ct ∧ 2 ^ 40 ≤ T.L ∧ 64 ≤ T.n₀ ∧ T.κ ≤ 1 ∧ T.σ ≤ 1 ∧
    C * T.σ + T.σ / 64 ≤ 1 / (64 * (T.L : ℝ)) ∧ C * T.σ + 5 * (T.L : ℝ) * (T.σ / 64) ≤ 1 / 2 ∧
    5 / 4 * T.σ ≤ T.chainParams.σA ∧ 1 ≤ T.coupling ∧ 2 ≤ T.a * T.coupling ∧
    ∀ (t : ℕ) (x : ℝ) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (5 / 4 * T.σ) V → FrameBoundsAt T.a T.L T.chainParams Cf C T.σ x (frameRadius x) t T.n₀ F V
def FrameBoundsEventually : Prop := EventuallyInParameters FrameBoundsForParameters

theorem frameBoundsEventually_holds (hW : frameBoundsStatement) : FrameBoundsEventually := fun a ha => by
  refine ⟨2 ^ 40, fun L hL hL0 c hc => ?_⟩
  obtain ⟨Cf, C, σ₀, hCf, hC1, hσ₀, main⟩ := hW a L c ha hL hL0 hc
  have hδ₂ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  have hσA : 0 < c.σA := hc.positivity.2.2.2.1
  refine ⟨max Cf (C + 9 * L * 2⁻¹ ^ 10), fun Ct hCt => ⟨1, one_pos, fun κ hκ hκ₀ => ?_⟩⟩
  refine ⟨1, one_pos, fun η₃ _ _ _ => ⟨0, fun k _ => ?_⟩⟩
  refine ⟨min σ₀ (min (1 / (64 * L * (C + 1))) (min (1 / (2 * (C + 5 * L))) (min (4 / 5 * c.σA) 1))),
    lt_min hσ₀ (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) one_pos))),
    fun σ hσ hσ₁ => ?_⟩
  refine fun p _ => ⟨0, fun Cs _ => ?_⟩; refine fun E _ => ⟨64, fun n₀ hn₀ => ⟨0, fun CE _ => ?_⟩⟩
  obtain ⟨y₀, -, hy₀⟩ := SummableBounds.frameRadius_bounds Estimates.frameRadiusGrowth Cf C hσ hδ₂
  refine ⟨max y₀ (max 1 (2 / a)), fun y₁ hy₁ => ?_⟩
  simp only [le_min_iff] at hσ₁; obtain ⟨s0, s1, s2, s3, s4⟩ := hσ₁
  simp only [max_le_iff] at hy₁; obtain ⟨hy1, hy2, hy3⟩ := hy₁
  have ha0 : 0 < a := by linarith
  obtain ⟨hCfT, hCT⟩ := max_le_iff.mp hCt
  have hC : C ≤ Ct := (le_add_of_nonneg_right (by positivity)).trans hCT
  refine ⟨Cf, C, hCf, hC1, ⟨hCfT, hCT, fun x hx => (hy₀ x (hy1.trans hx)).2.2.1⟩, hC, hL0, hn₀,
    hκ₀, s4, ?_, ?_, ?_, hy2, ?_, ?_⟩
  · change C * σ + σ / 64 ≤ 1 / (64 * (L : ℝ))
    have h1 : σ * (64 * L * (C + 1)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at s1
    have h2 : (C * σ + σ / 64) * (64 * L) ≤ 1 := by nlinarith
    rwa [le_div_iff₀ (by positivity)]
  · change C * σ + 5 * (L : ℝ) * (σ / 64) ≤ 1 / 2
    suffices h1 : σ * (2 * (C + 5 * L)) ≤ 1 by nlinarith
    · rwa [le_div_iff₀ (by positivity)] at s2
  · change 5 / 4 * σ ≤ c.σA; linarith
  · change 2 ≤ a * y₁; rw [div_le_iff₀ ha0] at hy3; linarith
  · intro t x F V hx hF hV; obtain ⟨m16, g1, -, g2, -⟩ := hy₀ x (hy1.trans hx : y₀ ≤ x)
    exact main σ x (frameRadius x) t n₀ hσ s0 m16 hn₀ g1 g2 F V hF hV
theorem eventually_frameSmallness (hW : frameBoundsStatement) : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧
      ∀ (t : ℕ) (x : ℝ) (F : BlockFrame) (V : F.GaugeField F.top), T.coupling ≤ x →
        IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V →
        ∃ C : ℝ, ∀ star, FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂
          T.chainParams.κ₂ C T.σ T.chainParams.Kk (frameRadius x) V := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [eventuallyInParameters_iff.mp (frameBoundsEventually_holds hW)] with T h
  obtain ⟨Cf, C, _, _, _, _, _, hn₀, _, _, _, _, _, _, _, hFrame⟩ := h
  exact ⟨hn₀, fun t x F V hx hF hV => ⟨C, (hFrame t x F V hx hF hV).2.1⟩⟩

def GapTermsChartBounds : Prop := ∀ L : ℕ, Odd L → ∃ Cg : ℝ, 0 < Cg ∧ ∀ (F : BlockFrame) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (A : ℝ), F.blockSide = L → (∀ i, 2 ≤ F.extent i) → 2 ≤ A →
    (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1) →
    (∀ (c : F.Site F.top × Fin 4) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)), h ∈ centredCube L →
      ‖contourHolonomyDefect (chartedField w V) V c h π - 1‖ ≤ 1 / 2) →
    ContDiffAt ℝ 3 (readInChart (gapExcessSum A) w V) 0 ∧ ∀ (b b' : FrameChordBond F) (e e' : BondVector),
      |fderiv ℝ (readInChart (gapExcessSum A) w V) 0 (bondVariation b e)| ≤ Cg * ‖e‖ ∧
      |fderiv ℝ (fun ζ => fderiv ℝ (readInChart (gapExcessSum A) w V) ζ (bondVariation b e)) 0
          (bondVariation b' e')| ≤
        (if siteSupDist b.1.1 b'.1.1 ≤ 10 * L then Cg else 0) * ‖e‖ * ‖e'‖

namespace HessianConvexity

open Metric Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem differentiableAt_fderiv_apply {f : BondField ι → ℝ} {η : BondField ι}
    (hf : ContDiffAt ℝ 3 f η) (u : BondField ι) : DifferentiableAt ℝ (fun ζ => fderiv ℝ f ζ u) η := by
  have h2 : ContDiffAt ℝ 2 (fderiv ℝ f) η := hf.fderiv_right (by norm_num)
  exact (h2.differentiableAt (by norm_num)).clm_apply (differentiableAt_const u)
theorem fderiv_weighted_sum_at {A R Ψ : BondField ι → ℝ} {x : ℝ} {η : BondField ι}
    (hA : DifferentiableAt ℝ A η) (hR : DifferentiableAt ℝ R η) (he : Ψ =ᶠ[𝓝 η] fun ξ => x * A ξ + R ξ)
    (u : BondField ι) : fderiv ℝ Ψ η u = x * fderiv ℝ A η u + fderiv ℝ R η u := by
  have h : HasFDerivAt (fun ξ => x * A ξ + R ξ) (x • fderiv ℝ A η + fderiv ℝ R η) η :=
    (hA.hasFDerivAt.const_mul x).add hR.hasFDerivAt
  rw [he.fderiv_eq, h.fderiv]; simp
theorem secondDerivAlong_self_eq_sum {f : BondField ι → ℝ} {η : BondField ι}
    (hf : ContDiffAt ℝ 3 f η) (u : BondField ι) : secondDerivAlong f η u u =
      ∑ b, ∑ b', secondDerivAlong f η (bondVariation b (u b)) (bondVariation b' (u b')) := by
  have hu : u = ∑ b, bondVariation b (u b) := (Finset.univ_sum_single u).symm
  have hd := (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  simp only [secondDerivAlong_of_differentiableAt _ _ _ _ hd]
  conv_lhs => rw [hu, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_sum, _root_.sum_apply]
theorem convexityOfHessianFloorPlusSmallRows_holds : ConvexityOfHessianFloorPlusSmallRows := by
  intro ι _ _ ρ x lam κ d A R KA KR hρ hx hlam hκ hd hA hR hfloor hKA hKR hsA hsR hR0 hrA hrR
  let U := {η | ContDiffAt ℝ 3 A η ∧ ContDiffAt ℝ 3 R η}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun η hη =>
    (ContDiffAt.eventually hη.1 (by simp)).and (ContDiffAt.eventually hη.2 (by simp))
  have hin (η) (hη : ∀ b, ‖η b‖ ≤ ρ) : η ∈ U := ⟨hA η hη, hR η hη⟩
  obtain ⟨Ψ, hΨs, hΨ⟩ := BallExtensions.contDiffExtensionNearBalls_holds ι ρ 3
    (fun η => x * A η + R η) U hρ ho hin (fun η hη => ((contDiffAt_const.mul hη.1).add hη.2).contDiffWithinAt)
  have hsec (η) (hη : ∀ b, ‖η b‖ < ρ) (u v : BondField ι) :
      secondDerivAlong Ψ η u v = x * secondDerivAlong A η u v + secondDerivAlong R η u v := by
    have hη' (b) := (hη b).le
    refine fderiv_weighted_sum_at (Ψ := fun ζ => fderiv ℝ Ψ ζ u) (x := x)
      (differentiableAt_fderiv_apply (hA η hη') u) (differentiableAt_fderiv_apply (hR η hη') u) ?_ v
    filter_upwards [ho.mem_nhds (hin η hη'), (hΨ η hη').eventuallyEq_nhds] with ζ hζ he
    exact fderiv_weighted_sum_at (hζ.1.differentiableAt (by norm_num)) (hζ.2.differentiableAt (by norm_num)) he u
  have hexp (b b') : 1 ≤ Real.exp (2 * κ * d b b') :=
    Real.one_le_exp (by have := hd b b'; positivity)
  have hrow (b) : ∑ b', KR b b' ≤ x * lam / 16 := by
    refine le_trans (Finset.sum_le_sum fun b' _ => ?_) (hrR b)
    linarith [mul_le_mul_of_nonneg_left (hexp b b') (hR0 b b')]
  refine ⟨Ψ, fun η hη => (hΨ η fun b => (hη b).le).eq_of_nhds, ?_, @fun b e => ?_⟩
  · refine ⟨hΨs, @fun η hη u => ?_, @fun η hη b b' e e' => ?_, @fun b b' => ?_, fun b => ?_⟩
    · have hfl := hfloor η hη u
      have hQ : |secondDerivAlong R η u u| ≤ x * lam / 16 * ∑ b, ‖u b‖ ^ 2 := by
        rw [secondDerivAlong_self_eq_sum (hR η fun b => (hη b).le) u]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
          hKR η hη b b' (u b) (u b')) ?_
        exact FinitePowerEstimates.sum_sum_mul_le_of_row_bound hR0 hsR hrow fun b => ‖u b‖
      rw [hsec η hη]; have h1 := (abs_le.1 hQ).1
      have h2 : x * (lam * ∑ b, ‖u b‖ ^ 2) ≤ x * secondDerivAlong A η u u := mul_le_mul_of_nonneg_left hfl hx.le
      nlinarith [(show 0 ≤ x * lam * ∑ b, ‖u b‖ ^ 2 by positivity)]
    · rw [hsec η hη]
      have h1 := hKA η hη b b' e e'; have h2 := hKR η hη b b' e e'
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hx]
      exact (add_le_add (mul_le_mul_of_nonneg_left h1 hx.le) h2).trans_eq (by ring)
    · simp only [hsA b b', hsR b b']
    · have h2 : ∑ b', KR b b' * (Real.exp (2 * κ * d b b') - 1) ≤ x * lam / 16 := by
        exact le_trans (Finset.sum_le_sum fun b' _ => by nlinarith [hR0 b b']) (hrR b)
      have h3 := mul_le_mul_of_nonneg_left (hrA b) hx.le
      simp only [add_mul, mul_assoc x, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [(show 0 ≤ x * lam by positivity)]
  · have h0 (b : ι) : ‖(0 : BondField ι) b‖ ≤ ρ := by simpa using hρ.le
    exact fderiv_weighted_sum_at ((hA 0 h0).differentiableAt (by norm_num))
      ((hR 0 h0).differentiableAt (by norm_num)) (hΨ 0 h0) (bondVariation b e)
end HessianConvexity

section QuadraticMoments
open MeasureTheory Interpolation
section Moments
open ConvexObservables
namespace QuadraticBoundMoment
variable {ι : Type} [Fintype ι]
theorem momentBound_of_scaled_quadratic [DecidableEq ι] {ρ x M : ℝ} {r : ℝ → ℝ} {Ψ f : BondField ι → ℝ}
    {μ : Measure (BondField ι)} [IsProbabilityMeasure μ] (hmean : ∀ g, ∫ η, g η ∂μ = ballExpectation r Ψ g)
    (hint : ∀ f : BondField ι → ℝ, Integrable f μ ↔ Integrable fun η => f η * ballDensity r Ψ η)
    (hball : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ < ρ) (hx : 0 < x) (q : ℕ) (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hmom : ∀ b : ι, ballExpectation r Ψ (fun η => ‖η b‖ ^ (2 * q)) ≤ M * (x ^ q)⁻¹)
    (hf : ContinuousOn f {η | ∀ b, ‖η b‖ < ρ}) {E β : ℝ} {w : ι → ℝ} (hE : 0 ≤ E) (hβ : 0 ≤ β)
    (hw : ∀ b, 0 ≤ w b) (hb : ∀ η, (∀ b, ‖η b‖ < ρ) → |f η| ≤ β * (E + ∑ b, w b * (x * ‖η b‖ ^ 2))) :
    MomentBound r Ψ f q ((1 + M) * β * (E + ∑ b, w b)) := by
  have hfμ := aestronglyMeasurable_of_continuousOn_ae_open (YangMills.isOpen_coordinateNorm_lt ρ) hball hf
  let W := E + ∑ b, w b
  have hW : 0 ≤ W := add_nonneg hE (Finset.sum_nonneg fun b _ => hw b)
  let a (i : Option ι) := β * i.elim E w
  let v (i : Option ι) (η : BondField ι) := i.elim 1 fun b => x * ‖η b‖ ^ 2
  have ha (i : Option ι) : 0 ≤ a i := mul_nonneg hβ (by cases i; exact hE; exact hw _)
  have hvI (i : Option ι) : Integrable (fun η => |v i η| ^ q) μ ∧ ∫ η, |v i η| ^ q ∂μ ≤ 1 + M := by
    cases i with
    | none =>
      simp only [v, Option.elim_none, abs_one, one_pow, integral_const, probReal_univ, one_smul]
      exact ⟨integrable_const _, le_add_of_nonneg_right hM⟩
    | some b =>
      have hI : Integrable (fun η : BondField ι => ‖η b‖ ^ (2 * q)) μ := by
        have hclosed : ∀ᵐ η ∂μ, η ∈ {ζ : BondField ι | ∀ i, ‖ζ i‖ ≤ ρ} := hball.mono fun _ h i => (h i).le
        rw [← Measure.restrict_eq_self_of_ae_mem hclosed]
        exact ((continuous_norm.comp (continuous_apply b)).pow _).continuousOn.integrableOn_compact
          (isCompact_bondField_le (ι := ι) ρ)
      simp only [v, Option.elim_some, abs_mul, abs_of_pos hx, abs_sq, mul_pow, ← pow_mul]
      refine ⟨hI.const_mul _, ?_⟩; rw [integral_const_mul, hmean]
      calc _ ≤ x ^ q * (M * (x ^ q)⁻¹) := mul_le_mul_of_nonneg_left (hmom b) (pow_pos hx q).le
        _ = M := by field_simp
        _ ≤ 1 + M := le_add_of_nonneg_left zero_le_one
  have hb' : ∀ᵐ η ∂μ, |f η| ≤ ∑ i : Option ι, a i * |v i η| :=
    hball.mono fun η hη => (hb η hη).trans_eq (by
      simp only [Fintype.sum_option, a, v, Option.elim_some, Option.elim_none, abs_one, abs_mul,
        abs_of_pos hx, abs_sq, mul_one, mul_add, Finset.mul_sum, mul_assoc])
  obtain ⟨hi, hmain⟩ := FinitePowerEstimates.integrable_abs_pow_le_weighted_sum Finset.univ hq a v
    (fun i _ => ha i) hfμ (fun i _ => (hvI i).1) (fun i _ => (hvI i).2) hb'
  have haW : ∑ i : Option ι, a i = β * W := by
    simp only [Fintype.sum_option, a, Option.elim_some, Option.elim_none, W, mul_add, Finset.mul_sum]
  rw [haW] at hmain; refine ⟨(hint _).1 hi, ?_⟩
  rw [← hmean]; refine hmain.trans ?_
  calc (β * W) ^ q * (1 + M) ≤ (β * W) ^ q * (1 + M) ^ q :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; dsimp [W]; ring
end QuadraticBoundMoment
open QuadraticBoundMoment in
theorem momentBoundOfQuadraticBound_holds (hM : GaussianMomentBound)
    (hLaw : normalizedBallLawIsProbabilityStatement) : momentBoundOfQuadraticBound := by
  intro ι _ _ ρ x lam κ W W₀ d Ψ K p hρ hx hlam hκ hW hW₀ hcut hd hconv hsum hslope H A q hq hA hcont hEnv
  obtain ⟨w, hw, hSw, hbound⟩ := hEnv
  set r := cutoffFactor ρ p with hr
  obtain ⟨hprob, hmean, hint, hball, -, hdens0, hdensI, hZ, -, -, -⟩ := hLaw ι ρ p Ψ hρ hcut hconv.smooth.continuous
  set P := normalizedBallLaw r Ψ with hP; set m := x * lam / 4 with hm
  have hmpos : 0 < m := by positivity
  set D := ∏ k ∈ Finset.range q, (4 * (k : ℝ) + 8 * W) with hD
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun k _ => by positivity
  have hmom (b : ι) : ballExpectation r Ψ (fun η => ‖η b‖ ^ (2 * q)) ≤ D / m ^ q := by
    have h := hM ι ρ m κ W d Ψ K (fun u => cutoffFactor ρ p (max u 0)) hρ hmpos hκ
      (cutoffFactor_isRadialCutoff ρ p hρ hcut) hd hconv hsum hslope q b
    simpa only [ballExpectation, ballDensity, radialWeightProd, hr, max_eq_left (norm_nonneg _)] using h
  let M := D * (4 / lam) ^ q; have hM0 : 0 ≤ M := mul_nonneg hD0 (pow_nonneg (by positivity) q)
  have hscaled (b : ι) : ballExpectation r Ψ (fun η => ‖η b‖ ^ (2 * q)) ≤ M * (x ^ q)⁻¹ := by
    refine (hmom b).trans_eq ?_
    have he : m⁻¹ = 4 / lam * x⁻¹ := by rw [hm]; field_simp
    rw [div_eq_mul_inv D, ← inv_pow, he, mul_pow, inv_pow, ← mul_assoc]
  letI := hprob
  have hres := momentBound_of_scaled_quadratic (μ := P) hmean hint hball hx q hq hM0 hscaled hcont
    (E := A) (β := 1) (w := w) hA zero_le_one hw (by simpa only [one_mul] using hbound)
  have hsw : 0 ≤ ∑ b, w b := Finset.sum_nonneg fun b _ => hw b
  refine ⟨hres.1, hres.2.trans (pow_le_pow_left₀ (by positivity) ?_ q)⟩; rw [mul_one]
  calc (1 + M) * (A + ∑ b, w b) ≤ (1 + M) * (A + W₀ * A) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hSw) (by positivity)
    _ = lpMomentConstant lam W₀ W q * A := by unfold lpMomentConstant; dsimp [M, D]; ring
end Moments

end QuadraticMoments
namespace HessianConvexity
theorem slope_from_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : BondField ι → ℝ} {K : ι → ℝ} {θ C : ℝ} (η : BondField ι) (b : ι) (e : BondVector)
    (hθ : 0 ≤ θ) (hη : ∀ j, ‖η j‖ ≤ θ) (hrow : ∑ j, K j ≤ C) (hA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 A (t • η))
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j v w,
      |secondDerivAlong A (t • η) (bondVariation b v) (bondVariation j w)| ≤ K j * ‖v‖ * ‖w‖) :
    |bondPartialDeriv A b η e - bondPartialDeriv A b 0 e| ≤ C * θ * ‖e‖ := by
  have hd := LocalCalculus.abs_bondPartialDeriv_sub_le_hessian_sum (A := A) 0 η b e K
    (fun t ht => by simpa only [sub_zero, zero_add] using (hA t ht).of_le (by norm_num))
    (fun t ht j w => by simpa only [sub_zero, zero_add] using hK t ht j e w)
  have h0 (j) : 0 ≤ K j := by
    have h := hK 0 (Set.left_mem_Icc.2 zero_le_one) j (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    have he : ‖(EuclideanSpace.single 0 1 : BondVector)‖ = 1 := by simp
    simpa only [he, mul_one] using (abs_nonneg _).trans h
  simp only [Pi.zero_apply, sub_zero] at hd; refine hd.trans ?_
  calc
    _ ≤ ∑ j, K j * ‖e‖ * θ :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hη j) (mul_nonneg (h0 j) (norm_nonneg _))
    _ = (∑ j, K j) * θ * ‖e‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul, mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrow hθ) (norm_nonneg _)
section Calculus
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem fderiv_comp_add_left_zero_apply (f : P → ℝ) (η u : P) :
    fderiv ℝ (fun ζ => f (η + ζ)) 0 u = fderiv ℝ f η u := by rw [fderiv_comp_add_left]; simp
theorem fderiv_fderiv_comp_add_left_zero (f : P → ℝ) (η u v : P) :
    fderiv ℝ (fun ζ => fderiv ℝ (fun ξ => f (η + ξ)) ζ u) 0 v = fderiv ℝ (fun ζ => fderiv ℝ f ζ u) η v := by
  have h1 : (fun ζ => fderiv ℝ (fun ξ => f (η + ξ)) ζ u) = fun ζ => fderiv ℝ f (η + ζ) u := funext fun ζ => by
    rw [fderiv_comp_add_left]
  exact h1.symm ▸ fderiv_comp_add_left_zero_apply (fun ζ => fderiv ℝ f ζ u) η v
end Calculus
def toImaginaryCLM : BondVector →L[ℝ] imaginaryQuaternions :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
theorem norm_toImaginaryCLM (v : BondVector) : ‖toImaginaryCLM v‖ = ‖v‖ :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
abbrev ChordBond (F : BlockFrame) : Type := (FrameChordBond F)
theorem stepCoordinates_add (η ζ : StepVariable (finiteCells F)) (x : F.Site F.depth) (i : Fin 4) : stepCoordinates
    (η + ζ) x i = stepCoordinates η x i + stepCoordinates ζ x i := (stepCoordinateMap (finiteCells F) x i).map_add η ζ
theorem stepCoordinates_chordBond (η : StepVariable (finiteCells F)) (b : ChordBond F) :
    stepCoordinates η b.1.1 b.1.2 = toImaginaryCLM (η b) := by rw [stepCoordinates, dif_pos b.2]; rfl
def shiftedCoords (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (η : StepVariable (finiteCells F)) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + stepCoordinates η x i
theorem shiftedCoords_bounds {T : StepParameters} (hT : T.IsOrdered) (hM : ChartShiftLipschitz) (hOdd : Odd F.blockSide)
    {V : F.GaugeField F.top} {w : F.Site F.depth → Fin 4 → imaginaryQuaternions}
    (hp : IsChartBasePoint T w V) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
    (∀ x i, ‖shiftedCoords w η x i‖ ≤ ‖w x i‖ + T.ballRadius) ∧
    IsSmallCurvature T.σ (chartedField (shiftedCoords w η) V) := by
  obtain ⟨hcoord, hplaq, _⟩ := hM F V w η T.ballRadius hOdd hη (StepParameters.ballRadius_pos_of hT.σ_pos).le
  refine ⟨fun x i => (norm_add_le _ _).trans (add_le_add le_rfl (hcoord x i)), fun p hp' => ?_⟩
  exact (hplaq p).trans_lt (by
    have hρ : T.ballRadius = T.σ / 64 := rfl
    linarith only [hp.curvature_small p hp', hρ, hT.σ_pos])
theorem chartedEnergyAt_add (a : ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) (η ζ : StepVariable (finiteCells F)) :
    chartedEnergyAt a w V (η + ζ) = chartedEnergyAt a (shiftedCoords w η) V ζ := by
  unfold chartedEnergyAt; congr 1; funext x i
  simp only [shiftedCoords, stepCoordinates_add, add_assoc]
/-- Restrict the coercive Hessian to chord coordinates. The chart ignores the
values off the chords, so the same estimate applies at every base field. -/
theorem chartedEnergy_floor {a lam ρ σ : ℝ} {V : F.GaugeField F.top}
    (hfloor : HasCoerciveHessian a lam ρ σ (finiteCells F) V)
    (hB : BlocksCoverLowerLevel) (hodd : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (η u : StepVariable (finiteCells F))
    (hsm : ContDiffAt ℝ 2 (chartedEnergyAt a w V) η)
    (hcoord : ∀ b ∈ chordBonds (finiteCells F), ‖shiftedCoords w η b.1 b.2‖ ≤ ρ)
    (hc : IsSmallCurvature σ (chartedField (shiftedCoords w η) V)) :
    lam * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong (chartedEnergyAt a w V) η u u := by
  let wm := fun x i => if (x, i) ∈ chordBonds (finiteCells F) then shiftedCoords w η x i else 0
  have he (b) (hb : b ∈ chordBonds (finiteCells F)) : wm b.1 b.2 = shiftedCoords w η b.1 b.2 := if_pos hb
  have h := hfloor wm (stepCoordinates u) (fun _ hb => if_neg hb)
    (fun _ hb => by rw [stepCoordinates, dif_neg hb]) (fun b hb => (he b hb).symm ▸ hcoord b hb)
    (by rw [hB.chartedField_congr hodd hs V he]; exact fun p hp => hc p (Finset.mem_filter.mp hp).2.1)
  have hsum : ∑ b ∈ chordBonds (finiteCells F), ‖stepCoordinates u b.1 b.2‖ ^ 2 = ∑ b : ChordBond F, ‖u b‖ ^ 2 := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun b _ => by rw [stepCoordinates_chordBond, norm_toImaginaryCLM]
  have hfun : (fun τ : ℝ => blockEnergy a (finiteCells F) F.depth
      (chartedField (fun x i => wm x i + τ • stepCoordinates u x i) V) V) =
      fun τ => chartedEnergyAt a w V (η + τ • u) := funext fun τ => by
    apply congrArg (fun W => blockEnergy a (finiteCells F) F.depth W V)
    refine hB.chartedField_congr hodd hs V fun b hb => ?_
    rw [he b hb, stepCoordinates_affine, shiftedCoords, add_assoc]
  rw [hsum, hfun, LineCalculus.second_deriv_along_line hsm] at h
  rwa [secondDerivAlong, LineCalculus.second_fderiv_apply_const hsm]
structure ChartEnergyBoundsOnBall (T : StepParameters) (V : F.GaugeField F.top)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (K : ChordBond F → ChordBond F → ℝ) : Prop where
  torus : IsBlockTorus T.L F
  admissible : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) →
    IsAdmissibleChartPoint T.L T.chainParams.σA (shiftedCoords w η) V
  smooth : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) → ContDiffAt ℝ 3 (chartedEnergyAt T.a w V) η
  floor : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → ∀ u,
    T.chainParams.lam * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong (chartedEnergyAt T.a w V) η u u
  kernel : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ < T.ballRadius) → ∀ (b b' : ChordBond F) (e e' : BondVector),
      |secondDerivAlong (chartedEnergyAt T.a w V) η (bondVariation b e) (bondVariation b' e')| ≤ K b b' * ‖e‖ * ‖e'‖
  symmetric : ∀ b b', K b b' = K b' b
  weightedRows : ∀ b, ∑ b', K b b' * (Real.exp (2 * T.κ * chordBondDist F b b') - 1) ≤ T.chainParams.lam / 16
  rows : ∀ b, ∑ b', K b b' ≤ T.Ct
theorem chartEnergyBoundsOnBall {T : StepParameters} (hT : T.IsOrdered)
    (hRt : ChartEnergyHessianRowsForParameters T) (hM : ChartShiftLipschitz) (hB : BlocksCoverLowerLevel)
    (hn64 : 64 ≤ T.n₀) (hσA : 5 / 4 * T.σ ≤ T.chainParams.σA) {t : ℕ} {V : F.GaugeField F.top}
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hp : IsChartBasePoint T w V) : ∃ K, ChartEnergyBoundsOnBall T V w K := by
  have hOdd := hT.odd_L; have hσ0 := hT.σ_pos
  obtain ⟨hFL, hFt, n, hside, hn⟩ := hF
  have hpos : ∀ i, 0 < F.extent i := fun i => by rw [hside]; omega
  have hOddF : Odd F.blockSide := hFL ▸ hOdd
  have hCT : IsBlockTorus T.L F := ⟨hFL, n, hn64.trans hn, hside⟩
  obtain ⟨KA, hKAs, hKAp, hKArow, hKAM⟩ := hRt F V hCT
  have hfloor := (hT.chain_admissible.estimates F (5 / 4 * T.σ) V hCT (by positivity) hσA hV).hessian
  have hshifted := shiftedCoords_bounds hT hM hOddF hp
  have hσσ : T.σ ≤ T.chainParams.σA := by linarith
  have hsmall (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
      IsAdmissibleChartPoint T.L T.chainParams.σA (shiftedCoords w η) V := by
    exact ⟨fun b hb => ((hshifted η hη).1 b.1 b.2).trans (hp.small b hb),
      fun p hp' => ((hshifted η hη).2 p hp').trans_le hσσ⟩
  set A : StepVariable (finiteCells F) → ℝ := chartedEnergyAt T.a w V with hA
  have hshift (η : StepVariable (finiteCells F)) :
      (fun ζ => A (η + ζ)) = chartedEnergyAt T.a (shiftedCoords w η) V := funext fun ζ => chartedEnergyAt_add T.a w V η ζ
  have hAsm (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) : ContDiffAt ℝ 3 A η := by
    apply Calculus.contDiffAt_of_comp_add_left; rw [hshift]; exact (hKAp _ (hsmall η hη)).1
  have hAker (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) (b b' : ChordBond F)
      (e e' : BondVector) :
      |secondDerivAlong A η (bondVariation b e) (bondVariation b' e')| ≤ KA b b' * ‖e‖ * ‖e'‖ := by
    have h1 := (hKAp _ (hsmall η fun b => (hη b).le)).2 b b' e e'; rw [← hshift] at h1
    unfold secondDerivAlong at h1; rwa [fderiv_fderiv_comp_add_left_zero] at h1
  have hAfl (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) (u : StepVariable (finiteCells F)) :
      T.chainParams.lam * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong A η u u := by
    have hη' (b) : ‖η b‖ ≤ T.ballRadius := (hη b).le
    exact chartedEnergy_floor hfloor hB hOddF hpos w η u ((hAsm η hη').of_le (by norm_num))
      (fun b hb => ((hshifted η hη').1 b.1 b.2).trans (hp.room b hb))
      (fun p hp' => ((hshifted η hη').2 p hp').trans_le hσσ)
  exact ⟨KA, hCT, hsmall, hAsm, hAfl, hAker, hKAs, hKArow, hKAM⟩
theorem convexAboveChartPoint_holds (hO : RemainderExponentBounds)
    (hR : ChartEnergyHessianRowsEventually) (hFr : FrameBoundsEventually) (hM : ChartShiftLipschitz)
    (hB : BlocksCoverLowerLevel) : ConvexAboveChartPoint := by
  apply EventuallyInParameters.mono_ordered (EventuallyInParameters.and hO (EventuallyInParameters.and hR hFr))
  rintro T hT ⟨hOt, hRt, ⟨Cf, C, _, _, hCfT, hCT', hL40, hn64, hκ1, hσ1, _, _, hσA, hy1, hay, _⟩⟩
  have hρ0 : 0 < T.ballRadius := YangMills.Construction.ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of hT.σ_pos
  have hlam : 0 < T.chainParams.lam := hT.chain_admissible.positivity.2.2.1
  intro t x f F V w ν hx hrow hF hV hp hsl hν0 hν1
  have hκ0 : 0 < T.κ := hT.κ_pos; have hx1 : 1 ≤ x := hy1.trans hx
  have hx0 : 0 < x := by linarith
  set A : StepVariable (finiteCells F) → ℝ := chartedEnergyAt T.a w V with hA
  obtain ⟨KA, hAdata⟩ := chartEnergyBoundsOnBall hT hRt hM hB hn64 hσA hF hV hp
  obtain ⟨KR, hKR0, hKRs, hRsm, hRker, hRrow, hRsl⟩ := hOt t x f F V w ν hx hrow hF hp hν0 hν1
  obtain ⟨Ψ, hΨe, hΨc, hΨp⟩ := convexityOfHessianFloorPlusSmallRows_holds
    (ChordBond F) T.ballRadius x T.chainParams.lam T.κ (chordBondDist F) A
    (exponentMinusEnergy T.a x w f ν V) KA KR hρ0 hx0 hlam hκ0.le (fun b b' => Nat.cast_nonneg _) hAdata.smooth hRsm hAdata.floor
    hAdata.kernel hRker hAdata.symmetric hKRs hKR0 hAdata.weightedRows hRrow
  have hs1 (b : ChordBond F) (e : BondVector) : x * |bondPartialDeriv A b 0 e| ≤ ‖e‖ := by
    have hs := UnitSphereBounds.abs_linear_single_le (x • fderiv ℝ A 0) b
      (M := 1) (fun v hv => by
        rw [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hx0]
        exact hsl b v hv) e
    rwa [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hx0, one_mul] at hs
  have hexp : exponentInChart T.a x w f ν V =
      fun η => x * A η + exponentMinusEnergy T.a x w f ν V η := funext fun η => by
    unfold exponentMinusEnergy; exact hA.symm ▸ (by ring)
  refine ⟨⟨Ψ, fun b b' => x * KA b b' + KR b b', @fun η hη => ?_, hΨc, @fun b e => ?_⟩, ?_⟩
  · rw [hΨe η hη, hexp]
  · rw [hΨp]; have h2 := hRsl 0 (fun b => by simpa using hρ0.le) b e
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hx0]; exact (add_le_add (hs1 b e) h2).trans_eq (by ring)
  · intro η hη b e; have hη' (b) : ‖η b‖ ≤ T.ballRadius := (hη b).le
    have hne := norm_nonneg e
    have hseg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (b') : ‖(t • η) b'‖ < T.ballRadius :=
      (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ⟨h0, h1⟩ (η b')).trans_lt (hη b')
    have hdiff := slope_from_rows (A := A) η b e hρ0.le hη' (hAdata.rows b) (fun t ht => hAdata.smooth
      (t • η) (fun j => (hseg t ht.1 ht.2 j).le)) (fun t ht => hAdata.kernel (t • η) (hseg t ht.1 ht.2) b)
    have hAη : |bondPartialDeriv A b η e| ≤ |bondPartialDeriv A b 0 e| + T.Ct * T.ballRadius * ‖e‖ := by
      linarith [(abs_sub_abs_le_abs_sub (bondPartialDeriv A b η e) (bondPartialDeriv A b 0 e)).trans hdiff]
    have hpart : bondPartialDeriv (exponentInChart T.a x w f ν V) b η e =
        x * bondPartialDeriv A b η e + bondPartialDeriv (exponentMinusEnergy T.a x w f ν V) b η e := by
      rw [hexp]
      exact fderiv_weighted_sum_at (x := x) ((hAdata.smooth η hη').differentiableAt (by norm_num))
        ((hRsm η hη').differentiableAt (by norm_num))
        Filter.EventuallyEq.rfl (bondVariation b e)
    rw [hpart]
    have hsq : Real.sqrt (x * T.chainParams.lam / 4) ≤ (T.chainParams.lam + 1) * x := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [mul_pos hlam hx0, sq_nonneg (x * T.chainParams.lam), mul_pos hx0 hx0]
    have h4 : x * |bondPartialDeriv A b η e| ≤ ‖e‖ + x * (T.Ct * T.ballRadius * ‖e‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hAη hx0.le, hs1 b e]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos hx0]
    refine (add_le_add h4 (hRsl η hη' b e)).trans ?_; nlinarith [mul_le_mul_of_nonneg_right hsq hne]
end HessianConvexity
end YangMills.Construction.ColdStepAtMirrorFrames
end
