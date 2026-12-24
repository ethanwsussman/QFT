import YangMills.Polymers.Bounds.KernelsAtTheFramesBetween
import YangMills.Response.Bounds.DecayOfTheFramesBetween
import YangMills.Response.Bounds.GapTermIsBounded
import YangMills.Response.Frames.DensitiesOfTheStep
noncomputable section
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
def topVariationAlongField : Prop :=
  ∀ (F : BlockFrame) (s a ρA ρ : ℝ) (m : ℕ) (V : F.GaugeField F.top) (Th : imaginaryQuaternions → imaginaryQuaternions → imaginaryQuaternions),
    Odd F.blockSide → (∀ i, 2 ≤ F.extent i) → 0 < ρ → (∀ w X : imaginaryQuaternions, ‖w‖ < Real.pi → IsRightTranslationDeriv w X (Th w X)) →
    (∀ b ∈ chordBonds (finiteCells F), IsBondAnalyticAt (interpolatedFrame s a ρA m b) V) →
    (∀ b ∈ chordBonds (finiteCells F), ‖interpolatedFrame s a ρA m b V‖ + ρ ≤ 1) →
    ∀ (G : F.GaugeField F.depth → ℝ) (η : StepVariable (finiteCells F)) (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions),
      (∀ b, ‖η b‖ < ρ) → ContDiffThreeAlongBonds G (interpolatedField s a ρA m V η) →
      bondDeriv (fun W => G (interpolatedField s a ρA m W η)) V (fun _ : Fin 1 => c) (fun _ => X) =
        ∑ b : FrameChordBond F, bondPartialDeriv (fun ζ => G (interpolatedField s a ρA m V ζ)) b η
          (imaginaryCoords (topVariationField Th s a ρA m c X b.1 (toImaginary (η b)) V))

def rightTranslationSmooth : Prop := ∃ (Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions)
    (C : ℝ), 0 ≤ C ∧ (∀ w X : imaginaryQuaternions, ‖w‖ < Real.pi → IsRightTranslationDeriv w X (Th w X)) ∧
    (∀ w : imaginaryQuaternions, ‖w‖ < Real.pi → ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) Th w) ∧
    ∀ (w : imaginaryQuaternions) (j : ℕ), ‖w‖ ≤ 1 → j ≤ 4 → ‖iteratedFDeriv ℝ j Th w‖ ≤ C

def interpolatedExponentBoundsStatement : Prop := EventuallyInParameters fun T => ∀ (t : ℕ) (x : ℝ), T.coupling ≤
    x → ∀ (F : BlockFrame) (V : F.GaugeField F.top) (s : ℝ), IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature
    (5 / 4 * T.σ) V → 0 ≤ s → s ≤ 1 → InterpolatedExponentBounds s T.a T.chainParams.ρA T.ballRadius x T.κ T.Cs
    (frameRadius x) V ∧ InterpolatedPartsSmooth s T.a T.chainParams.ρA T.ballRadius x (frameRadius x) V
theorem interpolatedPartsSmooth (h : interpolatedExponentBoundsStatement) : interpolatedPartsSmoothStatement := by
  exact EventuallyInParameters.mono h fun T hb t x F V s hx ht hc hs hs1 => (hb t x hx F V s ht hc hs hs1).2

variable {F : BlockFrame}
def topVariationCoords (Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions)
    (s a ρA : ℝ) (m : ℕ) (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions)
    (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) (v : BondVector) : BondVector :=
  imaginaryCoords (topVariationField (fun w X' => Th w X') s a ρA m c X b (toImaginary v) V)
def variationFieldConstant (M CT : ℝ) (K : ℕ → ℝ) : ℝ := 2 * M * (K 1 + K 2 + K 3) + CT * (1 + K 1 + K 1 ^ 2 + K 2)
abbrev TopVariationCoordsBoundAt (M : ℝ) : Prop := ∀ (F : BlockFrame) (s a ρA r CT : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions)
    (K : ℕ → ℝ) (b : F.Site F.depth × Fin 4) (c : F.Site F.top × Fin 4) (X : imaginaryQuaternions) (v : BondVector),
    (∀ i, F.period F.top i ≠ 0) → 0 ≤ r → (∀ k, 0 ≤ K k) → 0 ≤ CT →
    (∀ w : imaginaryQuaternions, ‖w‖ < Real.pi → ContDiffAt ℝ ((4 : ℕ) : WithTop ℕ∞) Th w) →
    (∀ (w : imaginaryQuaternions) (j : ℕ), ‖w‖ ≤ 1 → j ≤ 4 → ‖iteratedFDeriv ℝ j Th w‖ ≤ CT) →
    IsBondAnalyticAt (interpolatedFrame s a ρA m b) V →
    (∀ (i : ℕ) (cs : Fin i → F.Site F.top × Fin 4) (Xs : Fin i → imaginaryQuaternions), 1 ≤ i → AreUnitVectors Xs →
      ‖bondDeriv (interpolatedFrame s a ρA m b) V cs Xs‖ ≤
        K i * Real.exp (-(r * bondListDistance (enclosingCell b.1) cs))) →
    ‖interpolatedFrame s a ρA m b V‖ + ‖v‖ < 1 → ‖X‖ = 1 →
    ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4) (X' : Fin k → imaginaryQuaternions), k ≤ 2 → AreUnitVectors X' →
      ContDiffAt ℝ (k : WithTop ℕ∞)
        (fun τ : Fin k → ℝ => topVariationCoords Th s a ρA m c X b (leftTranslate (ColdStepAtMirrorFrames.bondSpread c' X' τ) V) v) 0 ∧
      ContDiffAt ℝ 2
        (fun v' => bondDeriv (fun V' => topVariationCoords Th s a ρA m c X b V' v') V c' X') v ∧
      ‖bondDeriv (fun V' => topVariationCoords Th s a ρA m c X b V' v) V c' X'‖ ≤ variationFieldConstant M CT K *
        Real.exp (-(r * bondListDistance (enclosingCell b.1) (Fin.cons c c' : Fin (k + 1) → F.Site F.top × Fin 4))) ∧
      ‖fderiv ℝ (fun v' => bondDeriv (fun V' => topVariationCoords Th s a ρA m c X b V' v') V c' X') v‖ ≤
        variationFieldConstant M CT K *
          Real.exp (-(r * bondListDistance (enclosingCell b.1) (Fin.cons c c' : Fin (k + 1) → F.Site F.top × Fin 4))) ∧
      ∀ e : BondVector, ‖e‖ = 1 →
        ‖fderiv ℝ (fun w => fderiv ℝ (fun v' => bondDeriv (fun V' =>
          topVariationCoords Th s a ρA m c X b V' v') V c' X') w e) v‖ ≤ variationFieldConstant M CT K *
            Real.exp (-(r * bondListDistance (enclosingCell b.1) (Fin.cons c c' : Fin (k + 1) → F.Site F.top × Fin 4)))
def TopVariationCoordsSmooth : Prop := ∃ M : ℝ, 0 ≤ M ∧ TopVariationCoordsBoundAt M

namespace ExponentBoundSteps
open scoped Quaternion Classical
theorem nonempty_chordBonds (hC : BlocksCoverLowerLevel) (hL : Odd F.blockSide)
    (hs : ∀ i, 2 ≤ F.extent i) : Nonempty ↥(chordBonds (finiteCells F)) := by
  have hpos : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  have hmid : (fun _ : Fin 4 => ((F.blockSide : ℤ) - 1) / 2) ∈ centredCube F.blockSide := by
    simp [centredCube, Fintype.mem_piFinset]
    have := hL.pos; omega
  set x : F.Site F.depth := cellCentre F.depth (0 : F.Cell) +
    siteOfCoords F.depth (fun _ => ((F.blockSide : ℤ) - 1) / 2) with hx
  have hoff := GaugeFixing.cellOffset_cellCentre_add hpos hL (0 : F.Cell) _ hmid
  have hcross : IsCrossingBond (x, (0 : Fin 4)) := (GaugeFixing.isCrossingBond_iff hs hL x 0).2 (by rw [hoff]; rfl)
  have hnot : ¬ IsAxialTreeBond (x, (0 : Fin 4)) := fun h => h.1 hcross
  exact ⟨⟨(x, 0), (hC.mem_chordBonds_iff hL hpos (x, 0)).2 hnot⟩⟩
def derivBoundSum (D : ℕ → ℕ → ℝ) : ℝ := ∑ l ∈ Finset.range 4, ∑ j ∈ Finset.range 4, D l j
theorem derivBoundSum_nonneg {D : ℕ → ℕ → ℝ} (h : ∀ l j, 0 < D l j) : 0 ≤ derivBoundSum D :=
  Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ => (h l j).le
theorem le_derivBoundSum {D : ℕ → ℕ → ℝ} (h : ∀ l j, 0 < D l j) (l j : ℕ) (hl : l ≤ 3) (hj : j ≤ 3) :
    D l j ≤ derivBoundSum D := by
  have hrow : D l j ≤ ∑ j ∈ Finset.range 4, D l j :=
    Finset.single_le_sum (f := fun j => D l j) (fun j _ => (h l j).le) (Finset.mem_range.2 (by omega))
  suffices hall : ∑ j ∈ Finset.range 4, D l j ≤ derivBoundSum D from hrow.trans hall
  · exact Finset.single_le_sum (f := fun l => ∑ j ∈ Finset.range 4, D l j)
            (fun l _ => Finset.sum_nonneg fun j _ => (h l j).le) (Finset.mem_range.2 (by omega))
theorem rate_le_of_le_div {κ δ : ℝ} (hκ : κ ≤ δ / 2 ^ 10) : 2 ^ 10 * κ ≤ δ := by
  simpa only [mul_comm] using (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 10)).mp hκ
theorem eventually_small_frame_gap (hF : Estimates.frameRadiusGrowthStatement) (Ct : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ y, ∀ x, y ≤ x → 2 ≤ x ∧ x * (Ct * (Ct * Real.exp (-(δ / 4 * (frameRadius x : ℝ))))) ≤ 1 := by
  obtain ⟨y, -, hy⟩ := hF (Ct ^ 2 + 1) (δ / 4) (by positivity) (by positivity); refine ⟨max y 2, fun x hx => ?_⟩
  have ⟨hxy, hx2⟩ := max_le_iff.mp hx; have hsq : x ≤ x ^ 2 := by nlinarith
  have hmul : x * Ct ^ 2 ≤ (Ct ^ 2 + 1) * x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg Ct), sq_nonneg x]
  refine ⟨hx2, ?_⟩
  calc
    _ = (x * Ct ^ 2) * Real.exp (-(δ / 4 * (frameRadius x : ℝ))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le).trans (hy x hxy).1
structure ExponentBoundConstants (D : StepParameters → ℕ → ℕ → ℝ) (Cg : ℝ) (T : StepParameters) : Prop where
  n₀_large : 64 ≤ T.n₀
  rate_le : 2 ^ 10 * T.κ ≤ T.chainParams.δ₂
  one_le_Ct : 1 ≤ T.Ct
  σ_small : (T.Ct + 1) * T.σ ≤ 1 / 2
  slope_le : (1 + T.energyRatio) ^ 2 ≤ T.coupling
  small_field : T.Ct * T.σ + 5 * (T.L : ℝ) * T.ballRadius ≤ 1 / 2
  gap_le : ∀ x, T.coupling ≤ x → 2 ≤ x ∧ x * (T.Ct * frameGapBound T (frameRadius x)) ≤ 1
  weight_sums : ∃ Wt : ℝ, (∀ F : BlockFrame, F.blockSide = T.L → (∀ i, 2 ≤ F.extent i) → ∀ z : F.Cell,
      ∑ b : ↥(chordBonds (finiteCells F)),
        Real.exp (-(T.chainParams.δ₂ / 2 * (cellSupDist (enclosingCell b.1.1) z : ℝ))) ≤ Wt) ∧
    ((((centredCube T.L).card * 4 : ℕ) : ℝ) * T.ballRadius +
      (Wt + (((centredCube T.L).card * 4 : ℕ) : ℝ)) / 2 * derivBoundSum (D (rateParameters T)) +
      4 * (Cg + derivBoundSum (D (rateParameters T))) +
      (((centredCube T.L).card * 4 : ℕ) : ℝ) * (1 + derivBoundSum (D (rateParameters T))) ≤ T.Cs) ∧
    (derivBoundSum (D (rateParameters T)) * ((((centredCube T.L).card * 4 : ℕ) : ℝ) + 1) + 1 +
      derivBoundSum (D (rateParameters T)) * (Wt + 1) + 4 * derivBoundSum (D (rateParameters T)) +
      (((centredCube T.L).card * 4 : ℕ) : ℝ) * derivBoundSum (D (rateParameters T)) ≤ T.Cs) ∧
    ((((centredCube T.L).card * 4 : ℕ) : ℝ) * T.ballRadius * derivBoundSum (D (rateParameters T)) +
      2 * derivBoundSum (D (rateParameters T)) + 4 * derivBoundSum (D (rateParameters T)) +
      (((centredCube T.L).card * 4 : ℕ) : ℝ) * derivBoundSum (D (rateParameters T)) ≤ T.Cs)
theorem eventually_exponentBoundConstants (hF : Estimates.frameRadiusGrowthStatement)
    (hS : CellCounting.ExpDecaySumBounded) (D : StepParameters → ℕ → ℕ → ℝ) (Cg : ℝ) :
    EventuallyInParameters (ExponentBoundConstants D Cg) := by
  refine @fun a _ => ⟨0, fun L hL _ c hc => ?_⟩
  have hδ : 0 < c.δ₂ := hc.classical.1.2.2.2.1
  refine ⟨1, fun Ct hCt => ⟨c.δ₂ / 2 ^ 10, by positivity, fun κ hκ hκle => ?_⟩⟩
  refine ⟨1, one_pos, fun η₃ _ _ _ => ⟨0, fun nss _ => ?_⟩⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  have hCL : 0 < Ct + L := by linarith
  refine ⟨(1 / 2) / (Ct + L), by positivity, fun σ hσ hσle p _ => ?_⟩
  have hprod := (le_div_iff₀ hCL).mp hσle
  have hwidth : (Ct + 1) * σ ≤ 1 / 2 := by linarith [mul_le_mul_of_nonneg_right hL1 hσ.le]
  have hfield : Ct * σ + 5 * (L : ℝ) * (σ / 64) ≤ 1 / 2 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hσ.le]
  let W₀ := CellCounting.weightTotal hS L (c.δ₂ / 4)
  have hW (F : BlockFrame) (hFL : F.blockSide = L) (_ : ∀ i, 2 ≤ F.extent i) (z : F.Cell) :
      ∑ b : FrameChordBond F, Real.exp (-(c.δ₂ / 2 * (cellSupDist (enclosingCell b.1.1) z : ℝ))) ≤ W₀ := by
    rw [show c.δ₂ / 2 = 2 * (c.δ₂ / 4) by ring]
    exact (CellCounting.weightTotal_spec hS hL (κ := c.δ₂ / 4) (by positivity)).2 F hFL _
      (fun b : FrameChordBond F => b.1) Subtype.val_injective z
  set Dm := derivBoundSum (D ⟨a, L, c, Ct, κ, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) with hDm
  set Nb : ℝ := (((centredCube L).card * 4 : ℕ) : ℝ) with hNb; set r : ℝ := σ / 64 with hr
  refine ⟨max (max (Nb * r + (W₀ + Nb) / 2 * Dm + 4 * (Cg + Dm) + Nb * (1 + Dm))
      (Dm * (Nb + 1) + 1 + Dm * (W₀ + 1) + 4 * Dm + Nb * Dm))
      (Nb * r * Dm + 2 * Dm + 4 * Dm + Nb * Dm), fun Cs hCs E _ => ?_⟩
  refine ⟨64, fun n₀ hn₀ => ⟨0, fun CE _ => ?_⟩⟩
  obtain ⟨y, hy⟩ := eventually_small_frame_gap hF Ct hδ; refine ⟨max y ((1 + E / η₃) ^ 2), fun y₁ hy₁ => ?_⟩
  obtain ⟨hgap, hslope⟩ := max_le_iff.mp hy₁
  refine ⟨hn₀, rate_le_of_le_div hκle, hCt, hwidth, hslope, hfield,
    fun x hx => hy x (hgap.trans hx), W₀, hW, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans hCs
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans hCs
  · exact (le_max_right _ _).trans hCs
theorem norm_toImaginary (v : EuclideanSpace ℝ (Fin 3)) : ‖toImaginary v‖ = ‖v‖ :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.norm_map v
theorem stepCoordinates_of_chordBond (η : StepVariable (finiteCells F)) (b : ↥(chordBonds (finiteCells F))) :
    stepCoordinates η b.1.1 b.1.2 = toImaginary (η b) := by rw [stepCoordinates, dif_pos b.2]
end ExponentBoundSteps

theorem interpolatedFrames_of_components (hControl : interpolatedFramesControlled)
    (hSlope : interpolatedSlopeSmallOnTorus) (hExponent : interpolatedExponentBoundsStatement)
    (hMix : mixturesOfIntermediateLawsConvex) (hMoments : intermediateLawMoments)
    (hSizes : observableSizesStatement) : interpolatedFramesStatement := by
  obtain ⟨⟨Cq, Cr, hM⟩, ⟨Cz, hO⟩⟩ := hMoments, hSizes; refine ⟨Cq, Cz, Cr, ?_⟩
  refine EventuallyInParameters.mono (((EventuallyInParameters.and hControl hSlope).and hExponent).and
    ((EventuallyInParameters.and hMix hM).and hO)) ?_
  rintro T ⟨⟨⟨h1, h2⟩, h4⟩, ⟨h5, h6⟩, h7⟩ t x hx
  refine ⟨fun F V s ht hc h0 h1' => ?_, fun ι _ _ d n w M hw hM' => ?_⟩
  · exact ⟨((h1 t x hx).single F V s ht hc h0 h1').2, h2 t x hx F V s ht hc h0 h1', (h4 t x hx F V s ht hc h0 h1').1⟩
  · exact ⟨h5 t x hx ι d n w M hw hM', h6 t x hx ι d n w M hw hM', fun M₀ hM₀ => h7 t x hx ι d n w M hw hM' M₀ hM₀⟩

def localSizeOfGradientBoundStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ x lam κ W C g : ℝ) (d : ι → ι → ℝ)
    (Φ : BondField ι → ℝ) (p : ℝ → ℝ) (dZ : ι → ℝ) (T : BondField ι → ℝ),
    0 < ρ → 1 ≤ x → 0 < lam → 0 ≤ κ → 0 ≤ W → 0 ≤ g → IsCutoff ρ p → IsPseudoMetricOnBonds d →
    HasUniformlyConvexLaw ρ lam x κ C d Φ →
    (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) → ∑ b, Real.exp (-(2 * κ * dZ b)) ≤ W →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) T η) →
    (∀ (η : BondField ι) (b : ι) (e : BondVector), (∀ b, ‖η b‖ < ρ) → ‖e‖ = 1 →
      |fderiv ℝ T η (bondVariation b e)| ≤ g * Real.exp (-(2 * κ * dZ b))) →
    HasLocalSize ρ (cutoffFactor ρ p) Φ (lpMomentConstant lam W W) x κ ((W + 1) * g * x ^ (-(1 / 2 : ℝ))) dZ T

def localSizeOfQuadraticBoundsStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ x lam κ W W₀ C h H₀ : ℝ) (d : ι → ι → ℝ)
    (Φ : BondField ι → ℝ) (p : ℝ → ℝ) (dZ w : ι → ℝ) (H : BondField ι → ℝ),
    0 < ρ → 1 ≤ x → 0 < lam → 0 ≤ κ → 0 ≤ W → 0 ≤ W₀ → 0 ≤ h → IsCutoff ρ p → IsPseudoMetricOnBonds d →
    HasUniformlyConvexLaw ρ lam x κ C d Φ → (∀ b₀, ∑ b, Real.exp (-(2 * κ * d b b₀)) ≤ W) →
    (∀ b, 0 ≤ w b) → ∑ b, w b ≤ W₀ → (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) H η) →
    (∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |H η - H₀| ≤ h * (x * ∑ b, w b * ‖η b‖ ^ 2 + 1)) →
    (∀ (η : BondField ι) (b : ι), (∀ b, ‖η b‖ < ρ) →
      bondGradNorm H b η ≤ Real.sqrt x * h * Real.exp (-(2 * κ * dZ b)) * (x * ∑ b, w b * ‖η b‖ ^ 2 + 1)) →
    HasLocalSize ρ (cutoffFactor ρ p) Φ (lpMomentConstant lam W₀ W) x κ h dZ H

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem quadraticEnvelope_of_weight {ρ x W₀ B : ℝ} {w : ι → ℝ} {H : BondField ι → ℝ}
    (hB : 0 ≤ B) (hw : ∀ b, 0 ≤ w b) (hsum : ∑ b, w b ≤ W₀)
    (hb : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |H η| ≤ B * (x * ∑ b, w b * ‖η b‖ ^ 2 + 1)) :
    QuadraticEnvelope ρ x W₀ B H := by
  refine ⟨fun b => B * w b, fun b => mul_nonneg hB (hw b), ?_, fun η hη => (hb η hη).trans_eq ?_⟩
  · rw [← Finset.mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right hsum hB
  · rw [mul_add, mul_one, add_comm, Finset.mul_sum, Finset.mul_sum]
    exact congrArg (B + ·) (Finset.sum_congr rfl fun _ _ => by ring)

theorem localSize_from_quadratic {ρ x W₀ : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} {Cq : ℕ → ℝ}
    (hm : HasQuadraticMoments ρ x W₀ r Ψ Cq) (κ H₀ : ℝ)
    (H : BondField ι → ℝ) (B h : ℝ) (dZ : ι → ℝ) (hB : 0 ≤ B) (hh : 0 ≤ h)
    (hH : ContDiffOn ℝ 1 H {η | ∀ b, ‖η b‖ < ρ}) (hv : QuadraticEnvelope ρ x W₀ (B * h) (fun η => H η - H₀))
    (hg : ∀ b, QuadraticEnvelope ρ x W₀ (Real.sqrt x * B * (h * Real.exp (-(2 * κ * dZ b)))) (bondGradNorm H b)) :
    MomentBound r Ψ (fun η => H η - H₀) 1 (Cq 1 * B * h) ∧ HasLocalSize ρ r Ψ (fun q => Cq q * B) x κ h dZ H := by
  have ho : IsOpen {η : BondField ι | ∀ b, ‖η b‖ < ρ} := YangMills.isOpen_coordinateNorm_lt ρ
  have hv' (q : ℕ) (hq : 1 ≤ q) : MomentBound r Ψ (fun η => H η - H₀) q (Cq q * B * h) := by
    rw [mul_assoc]; exact hm _ _ q hq (mul_nonneg hB hh) (hH.continuousOn.sub continuousOn_const) hv
  refine ⟨hv' 1 le_rfl, fun η hη => (hH.contDiffAt (ho.mem_nhds hη)).differentiableAt (by simp),
    H₀, fun q hq => ⟨hv' q hq, fun b => ?_⟩⟩
  rw [show Cq q * B * Real.sqrt x * h * Real.exp (-(2 * κ * dZ b)) =
    Cq q * (Real.sqrt x * B * (h * Real.exp (-(2 * κ * dZ b)))) by ring]
  exact hm _ _ q hq (by positivity) (bondGradNorm_continuousOn_of_isOpen ho hH b) (hg b)

theorem localSizeOfQuadraticBounds (hM : ColdStepAtMirrorFrames.momentBoundOfQuadraticBound) :
    localSizeOfQuadraticBoundsStatement := by
  intro ι _ _ ρ x lam κ W W₀ C h H₀ d Φ p dZ w H hρ hx hlam hκ hW hW₀ h0 hp hd hL hd₂ hw hsum hC hval hgrad
  obtain ⟨Ψ, K, hag, hcv, hsl, -⟩ := hL
  have hm : HasQuadraticMoments ρ x W₀ (cutoffFactor ρ p) Φ (lpMomentConstant lam W₀ W) := by
    simpa only [HasQuadraticMoments, MomentBound, ballExpectation, CutoffExpectation.density_congr (p := p) hag] using
      hM ι ρ x lam κ W W₀ d Ψ K p hρ (zero_lt_one.trans_le hx) hlam hκ hW hW₀ hp hd hcv hd₂ hsl
  have hc : ContDiffOn ℝ 1 H {η | ∀ b, ‖η b‖ < ρ} :=
    fun η hη => (show ContDiffAt ℝ 1 H η by exact_mod_cast hC η hη).contDiffWithinAt
  have hs := localSize_from_quadratic hm κ H₀ H 1 h dZ zero_le_one h0 hc; simp only [mul_one, one_mul] at hs
  refine (hs (quadraticEnvelope_of_weight h0 hw hsum hval) fun b => ?_).2
  rw [← mul_assoc]; refine quadraticEnvelope_of_weight (by positivity) hw hsum fun η hη => ?_
  rw [abs_of_nonneg (show 0 ≤ bondGradNorm H b η from norm_nonneg _)]; exact hgrad η b hη

structure LocalizedObservable {F : BlockFrame} (r x κ α : ℝ) (p : ℝ → ℝ) (Cq : ℕ → ℝ) (Y : F.Cell)
    (Ψ A : StepVariable (finiteCells F) → ℝ) : Prop where
  smooth : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ r) → ContDiffAt ℝ 2 A η
  hasLocalSize : HasLocalSize r (cutoffFactor r p) Ψ Cq x κ α (TorusComparison.bondDistToCell Y) A
def localizedThirdOrderCovarianceBoundAt (T : StepParameters) (Cq : ℕ → ℝ) : Prop :=
  ∀ (t : ℕ) (x α : ℝ) (φ : LocalFamily) (F : BlockFrame) (V : F.GaugeField F.top)
    (Y : F.Cell) (e : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions)
    (A : StepVariable (finiteCells F) → ℝ),
    T.coupling ≤ x → 0 < α → FamilyNorms.IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio φ →
    IsCubicTopTorus T.L t T.n₀ F → IsSmallCurvature (5 / 4 * T.σ) V → AreUnitVectors X →
    LocalizedObservable T.ballRadius x T.κ α T.p Cq Y (familyLawExponent 1 T.a T.chainParams.ρA x (frameRadius x) φ V) A →
    ∑ y' ∈ sitesOfCells (finiteCells F) F.depth,
      |ballCovariance (cutoffFactor T.ballRadius T.p)
        (familyLawExponent 1 T.a T.chainParams.ρA x (frameRadius x) φ V) A
        (fun η => bondDeriv (interpolatedExpansion 1 T.a T.chainParams.ρA (frameRadius x) φ y' η) V e X)| ≤
      T.Cs * (1 + ∑ q ∈ Finset.range 7, Cq q) * T.energyRatio * α * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y e))
def localizedThirdOrderCovarianceBound : Prop :=
  EventuallyInParameters fun T => ∀ Cq : ℕ → ℝ, (∀ q, 0 ≤ Cq q) → localizedThirdOrderCovarianceBoundAt T Cq
end YangMills.Construction.Interpolation

namespace YangMills.Construction.SummableBoundsOfTheFlow
open BlockAverages ColdStepAtMirrorFrames Interpolation
variable {F : BlockFrame}
theorem chartedField_congr {w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions} (V : F.GaugeField F.top)
    (h : ∀ z i, ¬ IsAxialTreeBond (z, i) → w z i = w' z i) : chartedField w V = chartedField w' V :=
  chartedField_eq_of_agree_off_tree V h

theorem _root_.YangMills.SharedProofs.bondDeriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : F.GaugeField F.top → E)
    (V : F.GaugeField F.top) : bondDeriv G V (Fin.elim0 : Fin 0 → F.Site F.top × Fin 4) (Fin.elim0 : Fin 0 → imaginaryQuaternions) = G V :=
  bondDeriv_eq_of_order_zero G V Fin.elim0 Fin.elim0

end YangMills.Construction.SummableBoundsOfTheFlow
end

namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
theorem interpolatedSlopeSmallOnTorus_of_bounds (hW : frameBoundsStatement) : interpolatedSlopeSmallOnTorus := by
  apply EventuallyInParameters.mono_ordered (frameBoundsEventually_holds hW)
  rintro T hT ⟨Cf, C, hCf, hC, ⟨hCfT, -, -⟩, hCT, -, -, -, -, -, -, -, -, -, hb⟩ t x hx G V s ht hsmall hs0 hs1
  have hsl := (hb t x G V hx ht hsmall).2.2.1 s ⟨hs0, hs1⟩
  refine ⟨hsl.norm_sq_le, fun b h e he k u X hk hX => (hsl.deriv_decay b h e he k u X hk hX).trans ?_⟩
  unfold frameDecayBound frameGapBound
  have hCt := hCf.le.trans hCfT; gcongr

theorem localSizeOfGradientBound_of_quadraticBounds (hSz : localSizeOfQuadraticBoundsStatement) :
    localSizeOfGradientBoundStatement := by
  intro ι _ _ ρ x lam κ W C g d Φ p dZ T hρ hx hlam hκ hW hg hp hd hconv hWd hWz hC hgrad
  have hx0 : 0 < x := by linarith
  set r := Real.sqrt x with hr; have hr0 : 0 < r := Real.sqrt_pos.2 hx0
  have hrr : r * r = x := Real.mul_self_sqrt hx0.le
  have hpow : x ^ (-(1 / 2 : ℝ)) = r⁻¹ := by rw [Real.rpow_neg hx0.le, hr, Real.sqrt_eq_rpow]
  set u : ι → ℝ := fun b => Real.exp (-(2 * κ * dZ b)) with hu; have hu0 (b) : 0 ≤ u b := (Real.exp_pos _).le
  have grad (ζ : BondField ι) (b : ι) (hζ : ∀ b, ‖ζ b‖ < ρ) : bondGradNorm T b ζ ≤ g * u b := by
    unfold bondGradNorm; refine ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg hg (hu0 b)) fun e he => ?_
    simpa only [Real.norm_eq_abs] using! hgrad ζ b e hζ he
  have sq_nonneg' (η : BondField ι) : 0 ≤ ∑ b, u b * ‖η b‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hu0 b) (sq_nonneg _)
  rw [hpow]
  refine hSz ι ρ x lam κ W W C ((W + 1) * g * r⁻¹) (T 0) d Φ p dZ u T hρ hx hlam hκ hW hW (by positivity) hp hd
    hconv hWd hu0 hWz hC ?_ ?_
  · intro η hη
    have hball (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) (b) : ‖(0 + t • (η - 0)) b‖ < ρ := by
      simp only [sub_zero, zero_add]
      exact (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (η b)).trans_lt (hη b)
    have hmv := IteratedDerivative.norm_sub_le_sum_of_unit_single_fderiv T 0 η (fun b => g * u b)
      (fun t ht => (hC _ (hball t ht)).differentiableAt (by simp))
      (fun t ht b e he => by rw [Real.norm_eq_abs]; exact hgrad _ b e (hball t ht) he)
    simp only [Real.norm_eq_abs, Pi.zero_apply, sub_zero] at hmv; refine hmv.trans ?_
    let Sq := ∑ b, u b * ‖η b‖ ^ 2
    calc
      _ ≤ g * r⁻¹ * (x * Sq + ∑ b, u b) := by
        unfold Sq; rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hs : r * ‖η b‖ ≤ x * ‖η b‖ ^ 2 + 1 := by
          rw [← hrr]; nlinarith [sq_nonneg (r * ‖η b‖ - 1), mul_nonneg hr0.le (norm_nonneg (η b))]
        rw [mul_assoc g r⁻¹, inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ hr0]
        convert mul_le_mul_of_nonneg_left hs (mul_nonneg hg (hu0 b)) using 1 <;> ring
      _ ≤ g * r⁻¹ * ((W + 1) * (x * Sq + 1)) := by
        have hxs : 0 ≤ x * Sq := mul_nonneg hx0.le (sq_nonneg' η)
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = (W + 1) * g * r⁻¹ * (x * Sq + 1) := by ring
  · intro η b hη
    have hm : 1 ≤ x * ∑ b, u b * ‖η b‖ ^ 2 + 1 := le_add_of_nonneg_left (mul_nonneg hx0.le (sq_nonneg' η))
    rw [show r * ((W + 1) * g * r⁻¹) = (W + 1) * g by field_simp]; refine (grad η b hη).trans ?_
    exact (mul_le_mul_of_nonneg_right (show g ≤ (W + 1) * g by nlinarith) (hu0 b)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (hu0 b)) hm)
end YangMills.Construction.Interpolation

namespace YangMills.Construction.TorusFreezing
open BlockAverages ColdStepAtMirrorFrames TorusComparison
def ExpectationDecouples (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s : ℝ) (l : StepLaw) (F F' : BlockFrame) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι] (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F'))
    (α : ℝ) (A : StepVariable (finiteCells F) → ℝ) (A' : StepVariable (finiteCells F') → ℝ),
    T.coupling ≤ x → 0 ≤ s → s ≤ 1 → l.IsAdmissible T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio →
    IsCubicTopTorus T.L t T.n₀ F → IsCubicTopTorus T.L t T.n₀ F' →
    IsSmallCurvature (5 / 4 * T.σ) V → IsSmallCurvature (5 / 4 * T.σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → IsShortPairing Y Y' q j j' → 0 ≤ α →
    ContDiffOn ℝ 1 A {η | ∀ b, ‖η b‖ < T.ballRadius} → ContDiffOn ℝ 1 A' {η | ∀ b, ‖η b‖ < T.ballRadius} →
    ComparisonHypotheses T.ballRadius T.chainParams.lam x T.κ α T.p T.blockIndex q Y Y' j j'
      (l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V) A
      (l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V') A' →
    |ballExpectation (cutoffFactor T.ballRadius T.p)
        (l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V) A -
        ballExpectation (cutoffFactor T.ballRadius T.p)
          (l.exponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V') A'| ≤
      T.Cs * l.amplitude T.energyRatio ^ 2 * α * Real.exp (-(T.κ * q / 2 ^ 7))
def expectationDecouples : Prop := EventuallyInParameters ExpectationDecouples

open Interpolation
def RemainderExpectationDecouples (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s τ : ℝ) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (q : ℕ),
    T.coupling ≤ x → 0 ≤ s → s ≤ 1 → 0 ≤ τ → τ ≤ 1 → IsCubicTopTorus T.L t T.n₀ F → IsCubicTopTorus T.L t T.n₀ F' →
    IsSmallCurvature (5 / 4 * T.σ) V → IsSmallCurvature (5 / 4 * T.σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → |ballExpectation (cutoffFactor T.ballRadius T.p)
        (weightLawExponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) τ V)
        (cellExponentRemainder s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) Y V) -
      ballExpectation (cutoffFactor T.ballRadius T.p)
        (weightLawExponent s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) τ V')
        (cellExponentRemainder s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) Y' V')| ≤
      T.Cs * Real.exp (-(T.κ * q / 2 ^ 7))
def remainderExpectationDecouples : Prop := EventuallyInParameters RemainderExpectationDecouples
end YangMills.Construction.TorusFreezing

namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames TorusComparison
def remainderMeansInvariantAt (P : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s τ : ℝ) (F : BlockFrame) (V : F.GaugeField F.top), P.coupling ≤ x → 0 ≤ s → s ≤ 1 →
    IsCubicTopTorus P.L t P.n₀ F → IsSmallCurvature (5 / 4 * P.σ) V →
    let mean (Y : F.Cell) (W : F.GaugeField F.top) := cutoffMean P.ballRadius P.p
        (weightLawExponent s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) τ W)
        (cellExponentRemainder s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) Y W)
    (∀ Y g, mean Y (gaugeTransform g V) = mean Y V) ∧ ∀ Y h, mean (Y + h) (translateField h V) = mean Y V
def remainderMeansInvariant : Prop := EventuallyInParameters remainderMeansInvariantAt
end YangMills.Construction.Interpolation

namespace YangMills.Construction.TorusFreezing
noncomputable section
open BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison
variable {F : BlockFrame}
def stepLawCellPart (l : StepLaw) (s a ρA lam x : ℝ) (m : ℕ) (V : F.GaugeField F.top) (Y : F.Cell)
    (η : StepVariable (finiteCells F)) : ℝ :=
  match l with
  | .ofFamily φ => interpolatedBlockExponent s a ρA x m Y V η - interpolatedBlockExpansion s a ρA m φ Y η V
  | .ofWeight τ => τ * interpolatedBlockExponent s a ρA x m Y V η + (1 - τ) * cellQuadratic lam x Y η
def bondCell (b : FrameChordBond F) : F.Cell := enclosingCell b.1.1
def realCellDist (y z : F.Cell) : ℝ := cellSupDist y z
def StepLawLocalDecomposition (P : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s : ℝ) (l : StepLaw) (F : BlockFrame) [Fintype F.Cell] (V : F.GaugeField F.top),
    P.coupling ≤ x → 0 ≤ s → s ≤ 1 → l.IsAdmissible P.L t P.n₀ P.σ P.decayRate P.E P.energyRatio →
    IsCubicTopTorus P.L t P.n₀ F → IsSmallCurvature (5 / 4 * P.σ) V → ∃ Ψ : StepVariable (finiteCells F) → ℝ,
      (∀ η ∈ openPolyball _ P.ballRadius,
        Ψ η = l.exponent s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) V η) ∧
      IsAdmissiblePotential P.ballRadius (x * P.chainParams.lam / 4) P.κ
        (fun b b' => realCellDist (bondCell b) (bondCell b')) Ψ ∧
      (∀ η ∈ openPolyball _ P.ballRadius,
        Ψ η = ∑ z, stepLawCellPart l s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) V z η) ∧
      ∀ u : ℝ, 1 ≤ u → u ≤ l.amplitude P.energyRatio → u ≤ x →
      ∀ z, IsLocalTermAt P.ballRadius P.κ (P.Cs * l.amplitude P.energyRatio) (x / u) bondCell realCellDist z
        (stepLawCellPart l s P.a P.chainParams.ρA P.chainParams.lam x (frameRadius x) V z)
def stepLawLocalDecomposition : Prop := EventuallyInParameters StepLawLocalDecomposition
end
open BlockAverages ColdStepAtMirrorFrames Interpolation FamilyNorms
def BlockExpansionExpectationDecouples (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s ε : ℝ) (φ h : LocalFamily) (F F' : BlockFrame) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q : ℕ),
    T.coupling ≤ x → 0 ≤ s → s ≤ 1 → 0 < ε → IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio φ →
    IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate ε (ε / T.η₃) h →
    IsCubicTopTorus T.L t T.n₀ F → IsCubicTopTorus T.L t T.n₀ F' →
    IsSmallCurvature (5 / 4 * T.σ) V → IsSmallCurvature (5 / 4 * T.σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → |ballExpectation (cutoffFactor T.ballRadius T.p)
        (familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ V)
        (fun η => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h Y η V) -
      ballExpectation (cutoffFactor T.ballRadius T.p) (familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ V')
        (fun η => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h Y' η V')| ≤
      T.CE * ε * Real.exp (-(T.κ * q / 2 ^ 7))
def blockExpansionExpectationDecouples : Prop := EventuallyInParameters BlockExpansionExpectationDecouples
end YangMills.Construction.TorusFreezing

namespace YangMills.Construction.TorusComparison
open BlockAverages ColdStepAtMirrorFrames
def bondsNearCellsPairStatement : Prop := ∀ (F F' : BlockFrame) (Y : F.Cell) (Y' : F'.Cell) (q : ℕ),
    Odd F.blockSide → F'.blockSide = F.blockSide → (∀ i, 2 * q + 2 < F.extent i) →
    (∀ i, 2 * q + 2 < F'.extent i) → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')), IsShortPairing Y Y' q j j'

def matchedCellPartsGradientBoundAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s : ℝ) (l : StepLaw) (F F' : BlockFrame) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι] (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (h : Fin 4 → ℤ),
    T.coupling ≤ x → 0 ≤ s → s ≤ 1 → l.IsAdmissible T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio →
    IsCubicTopTorus T.L t T.n₀ F → IsCubicTopTorus T.L t T.n₀ F' →
    IsSmallCurvature (5 / 4 * T.σ) V → IsSmallCurvature (5 / 4 * T.σ) V' →
    AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q → IsShortPairing Y Y' q j j' →
    T.blockIndex ≤ q → (∀ i, 8 * |h i| ≤ q) → ∀ ξ ∈ openPolyball ι T.ballRadius, ∀ k : ι,
      bondGradNorm (fun ζ =>
        TorusFreezing.stepLawCellPart l s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V'
          (Y' + siteOfCoords F'.top h) (pushforwardField j' ζ) -
        TorusFreezing.stepLawCellPart l s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V
          (Y + siteOfCoords F.top h) (pushforwardField j ζ)) k ξ ≤
      T.Cs * l.amplitude T.energyRatio * Real.exp (-(4 * T.κ * q)) *
        (x * Real.sqrt (weightedSqNormNear T.κ (fun k => TorusFreezing.bondCell (j k))
          TorusFreezing.realCellDist (Y + siteOfCoords F.top h) ξ) + 1) *
        Real.exp (-(2 * T.κ * TorusFreezing.realCellDist (TorusFreezing.bondCell (j k)) (Y + siteOfCoords F.top h)))
def matchedCellPartsGradientBound : Prop := EventuallyInParameters matchedCellPartsGradientBoundAt
end YangMills.Construction.TorusComparison

namespace YangMills.Construction.TorusFreezing
open BlockAverages ColdStepAtMirrorFrames TorusComparison SummableBounds
theorem exists_shortPairing_of_agreeOnBall (hP : bondsNearCellsPairStatement) {L t n₀ q : ℕ} (hL : Odd L)
    (hn : 1 ≤ n₀) {F F' : BlockFrame} (hF : IsCubicTopTorus L t n₀ F) (hF' : IsCubicTopTorus L t n₀ F')
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    (hA : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q) : ∃ (ι : Type) (_ : Fintype ι)
    (_ : DecidableEq ι) (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')), IsShortPairing Y Y' q j j' := by
  obtain ⟨h1, -, m, hm, hnm⟩ := hF
  obtain ⟨h1', -, m', hm', hnm'⟩ := hF'
  refine hP F F' Y Y' q (by rw [h1]; exact hL) (by rw [h1, h1']) (fun i => ?_) (fun i => ?_)
  · rcases hA.1 i with h | h
    · have := hm i; omega
    · exact h
  · rcases hA.2.1 i with h | h
    · have := hm' i; omega
    · exact h
end YangMills.Construction.TorusFreezing

namespace YangMills.Construction.TorusComparison
open BlockAverages ColdStepAtMirrorFrames FamilyNorms TorusFreezing Interpolation Estimates
open ColdStepAtMirrorFrames.LocalCalculus
variable {F F' : BlockFrame}
private theorem interpolatedBlockExponent_eq (s a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : interpolatedBlockExponent s a ρA x m Y V η =
      interpolatedSlopePart s a ρA x m Y V η - interpolatedGapPart s a ρA x m Y V η -
        interpolatedHaarPart s a ρA m Y V η := rfl
theorem paired_cellQuadratic {T : StepParameters} {t q : ℕ} {x s : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} {o : Fin 4 → ℤ}
    (hD : cellOffsetStatement) (hL : Odd T.L) (hn : 1 ≤ T.n₀)
    (st : InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o) (ζ : BondField ι) :
    cellQuadratic T.chainParams.lam x (Y' + siteOfCoords F'.top o) (pushforwardField j' ζ) =
      cellQuadratic T.chainParams.lam x (Y + siteOfCoords F.top o) (pushforwardField j ζ) := by
  rw [cellQuadratic_pushforwardField _ _ _ st.injective', cellQuadratic_pushforwardField _ _ _ st.injective]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, u, k, hg, hu, e, e'⟩ := st.short.short_offsets i; obtain ⟨hs, hs'⟩ := st.extent_bounds hn
  have ho (l) : 2 * |o l| ≤ (q : ℤ) := by linarith [st.offset_le l, abs_nonneg (o l)]
  have read {G : BlockFrame} (Z : G.Cell) (side : G.blockSide = T.L) (big : ∀ i, 2 * q + 2 < G.extent i) :
      enclosingCell (fineBondAt Z g u k).1 = Z + siteOfCoords G.top o ↔ g = o := by
    have D := hD G (by rw [side]; exact hL) (fun i => by have := big i; omega)
    rw [D.1 Z g u k (by rw [side, ← st.top.1]; exact hu)]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have a := (D.2.2.2 q big Z g o hg ho).1; rw [h] at a
    exact a.symm.trans (D.2.2.2 q big Z o g ho hg).1
  simp only [e, e', read Y st.top.1 hs, read Y' st.top'.1 hs']

theorem pairedPartsCompareSmoothly_three {ι : Type} [Fintype ι] [DecidableEq ι] {ρ Ct ε x κ : ℝ} (hρ : 0 < ρ)
    {j : ι → (FrameChordBond F)} {j' : ι → (FrameChordBond F')} {z : F.Cell}
    {A B C : StepVariable (finiteCells F) → ℝ} {A' B' C' : StepVariable (finiteCells F') → ℝ}
    (h₁ : PairedPartsCompareSmoothly ρ (Ct / 3) ε x κ j j' z A A')
    (h₂ : PairedPartsCompareSmoothly ρ (Ct / 3) ε x κ j j' z B B')
    (h₃ : PairedPartsCompareSmoothly ρ (Ct / 3) ε x κ j j' z C C') :
    PairedPartsCompareSmoothly ρ Ct ε x κ j j' z (fun η => A η - B η - C η)
      (fun η => A' η - B' η - C' η) := by
  obtain ⟨⟨s₁, b₁⟩, ⟨s₂, b₂⟩, ⟨s₃, b₃⟩⟩ := h₁, h₂, h₃
  have e : (fun ζ => (A' (pushforwardField j' ζ) - B' (pushforwardField j' ζ) - C' (pushforwardField j' ζ)) -
      (A (pushforwardField j ζ) - B (pushforwardField j ζ) - C (pushforwardField j ζ))) =
      fun ζ => ((A' (pushforwardField j' ζ) - A (pushforwardField j ζ)) -
          (B' (pushforwardField j' ζ) - B (pushforwardField j ζ))) -
        (C' (pushforwardField j' ζ) - C (pushforwardField j ζ)) := funext fun ζ => by
    ring
  refine ⟨e.symm ▸ (s₁.sub s₂).sub s₃, fun ξ hξ => ⟨?_, fun k => ?_⟩⟩
  · refine le_trans (le_of_eq (congrArg abs (congrFun e ξ))) ?_
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add (b₁ ξ hξ).1 (b₂ ξ hξ).1)) (b₃ ξ hξ).1).trans_eq ?_)
    ring
  refine le_trans (le_of_eq (congrArg (fun f => bondGradNorm f k ξ) e)) ?_
  have h1 := (b₁ ξ hξ).2 k; have h2 := (b₂ ξ hξ).2 k
  have h3 := (b₃ ξ hξ).2 k; have p := bondGradNorm_sub_le hρ (s₁.sub s₂) s₃ hξ k
  have p' := bondGradNorm_sub_le hρ s₁ s₂ hξ k
  exact p.trans ((add_le_add (p'.trans (add_le_add h1 h2)) h3).trans (le_of_eq (by ring)))
theorem matchedCellPartsGradientBound_holds (hs : interpolatedSlopesCompareStatement)
    (hg : GapPartsCompare) (hh : HaarDensitiesCompare)
    (hr : InterpolatedExpansionsCompare) (hD : cellOffsetStatement) : matchedCellPartsGradientBound := by
  apply eventuallyInParameters_iff.mpr
  filter_upwards [stepParameters_eventually_floors id 1 0,
    eventuallyInParameters_iff.mp (((EventuallyInParameters.and hs hg).and hh).and hr)]
    with T ⟨hT, hCs, hn, hy⟩ ⟨⟨⟨a, b⟩, c⟩, d⟩
  intro t x s l F F' V V' Y Y' q ι _ _ j j' o hx h0 h1 hl hF hF' hc hc' hag hp hq ho ξ hξ k
  have hρ : 0 < T.ballRadius := div_pos hT.σ_pos (by norm_num)
  have hE₃ : 0 ≤ T.energyRatio := div_nonneg (zero_le_one.trans hT.one_le_E) hT.η₃_pos.le
  have hε : 0 ≤ Real.exp (-(4 * T.κ * q)) := (Real.exp_pos _).le
  have hS : InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o :=
    ⟨hx, ⟨h0, h1⟩, hF, hF', hc, hc', hag, hq, hp, ho⟩
  have core := pairedPartsCompareSmoothly_three hρ (a t x s F F' V V' Y Y' q ι j j' o hS)
    (b t x s F F' V V' Y Y' q ι j j' o hS) (c t x s F F' V V' Y Y' q ι j j' o hS)
  have b1 := (core.2 ξ hξ).2 k
  have hA : 0 ≤ x * Real.sqrt (weightedSqNormNear T.κ (fun k => bondBlock F (j k))
      (blockDist F) (Y + siteOfCoords F.top o) ξ) + 1 := by
    exact add_nonneg (mul_nonneg (hy.trans hx) (Real.sqrt_nonneg _)) zero_le_one
  have hB : 0 ≤ Real.exp (-(2 * T.κ * blockDist F (bondBlock F (j k))
      (Y + siteOfCoords F.top o))) := (Real.exp_pos _).le
  have scale {u v : ℝ} (h : u ≤ v) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hε) hA) hB
  cases l with
  | ofFamily φ =>
    obtain ⟨sr, br⟩ := d t x s T.E φ F F' V V' Y Y' q ι j j' o hS (zero_le_one.trans hT.one_le_E) (.of_family hl)
    refine (le_of_eq ?_).trans ((bondGradNorm_sub_le hρ core.1 sr hξ k).trans ?_)
    · refine congrArg (fun f => bondGradNorm f k ξ) (funext fun ζ => ?_)
      simp only [stepLawCellPart, interpolatedBlockExponent_eq]; ring
    · refine (add_le_add b1 ((br ξ hξ).2 k)).trans ?_; rw [← add_mul, ← add_mul, ← add_mul, ← mul_one_add]
      exact scale (mul_le_mul_of_nonneg_right hCs (add_nonneg zero_le_one hE₃))
  | ofWeight τ =>
    refine (le_of_eq ?_).trans ((bondGradNorm_linear_combination_le hρ core.1 core.1 τ 0 hξ k).trans ?_)
    · refine congrArg (fun f => bondGradNorm f k ξ) (funext fun ζ => ?_)
      simp only [stepLawCellPart, interpolatedBlockExponent_eq]
      rw [paired_cellQuadratic hD hT.odd_L hn hS ζ]; ring
    · rw [abs_zero, zero_mul, add_zero, abs_of_nonneg hl.1]
      exact (mul_le_of_le_one_left (bondGradNorm_nonneg _ _ _) hl.2).trans
        (b1.trans (scale (hCs.trans_eq (mul_one _).symm)))
end YangMills.Construction.TorusComparison
