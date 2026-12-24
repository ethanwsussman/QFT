import YangMills.Response.Frames.OffsetsOfATorusProof
import YangMills.Response.Bounds.BoxPairingEstimates
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Polymers.Contours.CountFloorCanBeMet
import YangMills.Response.Frames.OneLeastChart
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
def stepDensityBoundsStatement : Prop := EventuallyInParameters DensityConditionsAt

def stepMeasuresRegularStatement : Prop := EventuallyInParameters RegularStepAt

def frameDensityBoundsEventually : Prop := EventuallyInParameters FrameDensityBoundsAt

def ExpansionAtFrameIsLocalDensityAt (T : StepParameters) : Prop := ∀ (t : ℕ) (x : ℝ) (f : LocalFamily)
    (star : Bool), T.coupling ≤ x → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    IsLocalDensity T.L t T.n₀ (5 / 4 * T.σ) (expansionAtFrameFamily T star x f)
def flatLimitAtMinimizerStatement : Prop := ∀ T : StepParameters, T.IsOrdered → 2 ^ 16 ≤
    T.L → 4096 ≤ T.n₀ → expansionTransportAt T → ExpansionAtFrameIsLocalDensityAt T → ∀ (t : ℕ) (x : ℝ)
    (f : LocalFamily), T.coupling ≤ x → IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
    HasBoundedFlatLimitForm T.L t (expansionAtFrameFamily T true x f) 0

section
def expansionAtFrameIsLocalDensityStatement : Prop :=
  ∀ T : StepParameters, T.IsOrdered → 64 ≤ T.n₀ → expansionTransportAt T →
    (∀ (t : ℕ) (x : ℝ) (F : BlockFrame) (V : F.GaugeField F.top) (star : Bool), T.coupling ≤ x → IsCubicTopTorus T.L t T.n₀ F →
      IsSmallCurvature (5 / 4 * T.σ) V → ∃ C : ℝ,
        FrameSmallness star T.a T.chainParams.ρA T.chainParams.δ₂ T.chainParams.κ₂ C T.σ T.chainParams.Kk (frameRadius x) V) →
    ExpansionAtFrameIsLocalDensityAt T
open TorusLumps
noncomputable def torusStepParameters (T : StepParameters) [NeZero T.L] (g : LumpContours.LumpGrid T.L) :
    TorusLumps.StepParameters where
  coupling := T.a
  side := T.L
  grid := g
  baseDepth := 0
  threshold := T.σ
  κ := 1 / 8
  κ₁ := 1
  rt := T.κ
  n₁ := (T.L : ℝ) ^ (1 / 640 : ℝ)
  E := T.E
  E₃ := T.energyRatio
  derivBound := 1
  n₀ := T.n₀
  y₁ := ((2 : ℝ) ^ 16) ^ 100
  B := 1
def expansionAtFrameIsCurvatureFamily : Prop :=
  ∀ (T : StepParameters) [NeZero T.L] (g : LumpContours.LumpGrid T.L), T.IsOrdered → 2 ^ 16 ≤ T.L → 4096 ≤ T.n₀ →
    (torusStepParameters T g).Admissible ∧
      (expansionTransportAt T → ∀ (star : Bool) (t : ℕ) (x : ℝ) (f : LocalFamily), T.coupling ≤ x →
        IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f →
        IsLocalDensity T.L t T.n₀ (5 / 4 * T.σ) (expansionAtFrameFamily T star x f) →
        IsCurvatureFamilyOnMultiples (torusStepParameters T g) 1 T.energyRatio
          (densityOfTopFamily T.L t (expansionAtFrameFamily T star x f)))
end

theorem flatLimitAboveFrameStatement_holds (htr : expansionTransportStatement) (hfr : FrameBoundsEventually)
    (hstar : flatLimitAtMinimizerStatement) (hdens : expansionAtFrameIsLocalDensityStatement) :
    flatLimitAboveFrameStatement := by
  apply EventuallyInParameters.mono_ordered
    (EventuallyInParameters.and htr (EventuallyInParameters.and hfr (EventuallyInParameters.size_floor 4096)))
  rintro T hd ⟨ht, ⟨Cf, C, _, _, _, _, hL, hn, _, _, _, _, _, _, _, hall⟩, hn₀⟩
  exact hstar T hd (by omega) hn₀ ht (hdens T hd hn ht
    (fun t x F V star hx hF hV => ⟨C, (hall t x F V hx hF hV).2.1 star⟩))

section
open TorusFields TorusLumps
def constantCurvatureTop (L t n : ℕ) (X : imaginaryQuaternions) (μ ν : Fin 4) : TorusField n :=
  restrictToTorus n (constantCurvatureChain (torusFrame L t n) X μ ν 1 (torusFrame L t n).top)
def FlatLimitFromExpansion : Prop :=
  ∀ (ℓ : TorusLumps.StepParameters) (t : ℕ) (C e : ℝ) (g : TopLevelFamily), ℓ.Admissible → 0 ≤ e →
    IsCurvatureFamilyOnMultiples ℓ 1 C (densityOfTopFamily ℓ.side t g) →
    (∀ (X : imaginaryQuaternions) (μ ν : Fin 4), ‖X‖ = 1 → μ < ν → ∀ ε : ℝ, 0 < ε →
      ∃ n₁ : ℕ, ∀ (n : ℕ) [NeZero n], n₁ ≤ n →
      |centered (densityOfTopFamily ℓ.side t g) n 0 (constantCurvatureTop ℓ.side t n X μ ν)| ≤
        (e / 2 + ε) * (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) ^ 2) →
    HasBoundedFlatLimitForm ℓ.side t g e
end

open FamilyNorms Interpolation
variable {F F' : BlockFrame}
def PairedPartsCompare {ι : Type} [Fintype ι] [DecidableEq ι] (ρ c ε x κ : ℝ)
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (z : F.Cell)
    (G : StepVariable (finiteCells F) → ℝ) (G' : StepVariable (finiteCells F') → ℝ) : Prop :=
  ∀ ξ ∈ openPolyball ι ρ,
    |G' (pushforwardField j' ξ) - G (pushforwardField j ξ)| ≤
      c * ε * (x * weightedSqNormNear κ (fun k => bondBlock F (j k)) (blockDist F) z ξ + 1) ∧
    ∀ k, bondGradNorm (fun ζ => G' (pushforwardField j' ζ) - G (pushforwardField j ζ)) k ξ ≤
      c * ε * (x * Real.sqrt (weightedSqNormNear κ (fun k => bondBlock F (j k)) (blockDist F) z ξ) + 1) *
        Real.exp (-(2 * κ * blockDist F (bondBlock F (j k)) z))
def PairedPartsCompareSmoothly {ι : Type} [Fintype ι] [DecidableEq ι] (ρ c ε x κ : ℝ)
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (z : F.Cell) (G : StepVariable (finiteCells F) → ℝ)
    (G' : StepVariable (finiteCells F') → ℝ) : Prop := ContDiffOn ℝ 1 (fun ζ => G'
    (pushforwardField j' ζ) - G (pushforwardField j ζ)) (openPolyball ι ρ) ∧ PairedPartsCompare ρ c ε x κ j j' z G G'
structure InterpolatedComparisonSetting (T : StepParameters) (t : ℕ) (x s : ℝ)
    {F F' : BlockFrame} (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell)
    (q : ℕ) {ι : Type} (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (o : Fin 4 → ℤ) : Prop where
  coupling_le : T.coupling ≤ x
  interp_mem : 0 ≤ s ∧ s ≤ 1
  top : IsCubicTopTorus T.L t T.n₀ F
  top' : IsCubicTopTorus T.L t T.n₀ F'
  small : IsSmallCurvature (5 / 4 * T.σ) V
  small' : IsSmallCurvature (5 / 4 * T.σ) V'
  agree : AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' q
  radius_le : T.blockIndex ≤ q
  short : TorusComparison.IsShortPairing Y Y' q j j'
  offset_le : ∀ i, 8 * |o i| ≤ (q : ℤ)
def interpCoords (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top) : F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  fun z i => interpolatedFrame s a ρA m (z, i) V

namespace InterpolatedComparisonSetting
variable {T : StepParameters} {t q : ℕ} {x s : ℝ}
  {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
  {ι : Type} {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} {o : Fin 4 → ℤ}
variable (a : InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o)
include a

theorem injective : Function.Injective j := a.short.isBoxPairing.injective_left
theorem injective' : Function.Injective j' := a.short.isBoxPairing.injective_right
theorem paired (i : ι) : ∃ (g u : Fin 4 → ℤ) (k : Fin 4), u ∈ centredCube F.blockSide ∧ WithinRadius q g ∧
      (j i).1 = fineBondAt Y g u k ∧ (j' i).1 = fineBondAt Y' g u k := by
  obtain ⟨g, u, k, hg, hu, e, e'⟩ := a.short.short_offsets i
  exact ⟨g, u, k, hu, fun l => by linarith [hg l, abs_nonneg (g l)], e, e'⟩
theorem extent_bounds (hn₀ : 0 < T.n₀) : (∀ i, 2 * q + 2 < F.extent i) ∧ (∀ i, 2 * q + 2 < F'.extent i) :=
  ⟨fun i => (a.agree.1 i).resolve_left (a.top.extent_ne_zero hn₀ i),
    fun i => (a.agree.2.1 i).resolve_left (a.top'.extent_ne_zero hn₀ i)⟩
theorem offsetWithinRadius_eighth : WithinRadius (q / 8) o := fun i => by
  have := a.offset_le i; omega
theorem offsetWithinRadius : WithinRadius q o := fun i =>
  (a.offsetWithinRadius_eighth i).trans (by exact_mod_cast Nat.div_le_self q 8)
theorem bond_dist_le (hodd : Odd F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i) (k : ι) :
    blockDist F (bondBlock F (j k)) (Y + siteOfCoords F.top o) ≤ 9 / 8 * (q : ℝ) := by
  obtain ⟨g, u, i, hu, hg, he, _⟩ := a.paired k
  obtain ⟨cell, _, dist, _⟩ := torusOffsetsAboutCell_holds F q Y hodd hs
  have bd := (PatchLocality.cellSupDist_triangle (Y + siteOfCoords F.top g) Y (Y + siteOfCoords F.top o)).trans
    (Nat.add_le_add ((dist g hg).1.trans_le hg.sup_natAbs_le)
      ((dist o a.offsetWithinRadius).2.trans_le a.offsetWithinRadius_eighth.sup_natAbs_le))
  unfold blockDist bondBlock; rw [he, (cell g u i hu).1]
  suffices h : 8 * cellSupDist (Y + siteOfCoords F.top g) (Y + siteOfCoords F.top o) ≤ 9 * q by
    have h' : 8 * (cellSupDist (Y + siteOfCoords F.top g) (Y + siteOfCoords F.top o) : ℝ) ≤ 9 * q := by
      exact_mod_cast h
    linarith only [h']
  omega
theorem closeOnBall (hodd : Odd F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i)
    (hfr : InterpolatedFramesControlledAt T t x) (hCt : 0 ≤ T.Ct * T.σ) (hδ : 0 < T.chainParams.δ₂)
    {r : ℕ} {θ : ℝ} (hr : r + 1 ≤ q) (hθ : T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ / 4 * ((q : ℝ) - r))) ≤ θ) :
    CoordinatesCloseOnBall F.blockSide Y Y' r θ (interpCoords s T.a T.chainParams.ρA (frameRadius x) V)
      (interpCoords s T.a T.chainParams.ρA (frameRadius x) V') := fun g u i hg hu hb => by
  have hloc := hfr.pair F F' V V' Y Y' q s a.top a.top' a.small a.small' a.agree a.interp_mem.1 a.interp_mem.2
  have hgq : WithinRadius q g := fun l => (hg l).trans (by exact_mod_cast (by omega : r ≤ q))
  have hd := (TorusOffsets.fineBond_cellDist_eq (Y := Y) (i := i) hodd hs hgq hu).trans_le hg.sup_natAbs_le
  have hbox := TorusOffsets.fineBondWithinRadius hodd hs hr le_rfl hg hu hb
  refine (hloc.norm_sub_le g u i hbox).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hCt) hθ)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (by exact_mod_cast hd) _) (by positivity)

theorem closeOnHalfBall (hodd : Odd F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i)
    (hfr : InterpolatedFramesControlledAt T t x) (hCt : 0 ≤ T.Ct * T.σ) (hδ : 0 < T.chainParams.δ₂)
    {r : ℕ} (hq : 1 ≤ q) (hr : 2 * r ≤ q) : CoordinatesCloseOnBall F.blockSide Y Y' r
    (T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ * q / 8))) (interpCoords s T.a T.chainParams.ρA (frameRadius x) V)
    (interpCoords s T.a T.chainParams.ρA (frameRadius x) V') := by
  refine a.closeOnBall hodd hs hfr hCt hδ (by omega) (mul_le_mul_of_nonneg_left ?_ hCt)
  have hd : 2 * (r : ℝ) ≤ q := by exact_mod_cast hr
  rw [Real.exp_le_exp]; linarith only [mul_le_mul_of_nonneg_left hd hδ.le]

-- The box pairing bounds every bond distance by 9q/8, so the same
-- uniform error absorbs the spatial weight even for the gradient.
theorem weightedCompare [Fintype ι] [DecidableEq ι] (hodd : Odd F.blockSide)
    (hs : ∀ i, 2 * q + 2 < F.extent i) (hx : 0 ≤ x) (hCt : 0 ≤ T.Ct)
    (hκ : 0 < T.κ) (hδ : 64 * T.κ ≤ T.chainParams.δ₂) {B D : ℝ} (hB : 3 * B * T.σ ≤ 1) (hD : 3 * D * T.σ ≤ 1)
    {G : StepVariable (finiteCells F) → ℝ} {G' : StepVariable (finiteCells F') → ℝ}
    (h : ∀ ξ ∈ openPolyball ι T.ballRadius,
      |G' (pushforwardField j' ξ) - G (pushforwardField j ξ)| ≤
        B * (T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ * q / 8))) ∧
      ∀ k, bondGradNorm (fun ζ => G' (pushforwardField j' ζ) - G (pushforwardField j ζ)) k ξ ≤
        D * (T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ * q / 8)))) :
    PairedPartsCompare T.ballRadius (T.Ct / 3) (Real.exp (-(4 * T.κ * q))) x T.κ j j'
      (Y + siteOfCoords F.top o) G G' := fun ξ hξ => by
  have bound {b d W : ℝ} (hb : 3 * b * T.σ ≤ 1) (hd : d ≤ 2 * q) (hW : 0 ≤ W) :
      b * (T.Ct * T.σ * Real.exp (-(T.chainParams.δ₂ * q / 8))) ≤
        T.Ct / 3 * Real.exp (-(4 * T.κ * q)) * (x * W + 1) * Real.exp (-(2 * T.κ * d)) := by
    have he : Real.exp (-(T.chainParams.δ₂ * q / 8)) ≤ Real.exp (-(4 * T.κ * q)) * Real.exp (-(2 * T.κ * d)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd hκ.le, mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg q)]
    calc
      _ = T.Ct / 3 * (3 * b * T.σ) * Real.exp (-(T.chainParams.δ₂ * q / 8)) := by ring
      _ ≤ T.Ct / 3 * 1 * Real.exp (-(T.chainParams.δ₂ * q / 8)) := by gcongr
      _ ≤ T.Ct / 3 * 1 * (Real.exp (-(4 * T.κ * q)) * Real.exp (-(2 * T.κ * d))) := by gcongr
      _ ≤ _ := by
        rw [mul_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_left (mul_nonneg hx hW))) (Real.exp_pos _).le
  obtain ⟨hv, hg⟩ := h ξ hξ
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  refine ⟨hv.trans ?_, fun k => (hg k).trans (bound hD
    ((a.bond_dist_le hodd hs k).trans (by linarith only [hq])) (Real.sqrt_nonneg _))⟩
  have hw : 0 ≤ weightedSqNormNear T.κ (fun k => bondBlock F (j k)) (blockDist F)
      (Y + siteOfCoords F.top o) ξ := Finset.sum_nonneg fun _ _ => by positivity
  simpa only [mul_zero, neg_zero, Real.exp_zero, mul_one] using bound hB (d := 0) (by positivity) hw
end InterpolatedComparisonSetting

open Classical in
def interpolatedSlopePart (s a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ :=
  x * (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      ∫ v in (0 : ℝ)..1, chartedSlope a (interpolatedCoords s a ρA m V (v • η)) V b.1
        (toImaginary (η b)) else 0)
open Classical in
def interpolatedGapPart (s a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ := ∑ c ∈ (innerBonds (finiteCells F) F.top).filter
    (fun c => c.1 = Y), haarGapExcess a x (interpolatedField s a ρA m V η) c
open Classical in
def interpolatedHaarPart (s a ρA : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2) else 0
def InterpolatedPartComparison
    (part : ∀ (F : BlockFrame) (s a ρA x : ℝ), ℕ → F.Cell → F.GaugeField F.top → StepVariable (finiteCells F) → ℝ)
    (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s : ℝ) (F F' : BlockFrame) (V : F.GaugeField F.top)
    (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (o : Fin 4 → ℤ),
    InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o →
    PairedPartsCompareSmoothly T.ballRadius (T.Ct / 3) (Real.exp (-(4 * T.κ * q))) x T.κ j j' (Y + siteOfCoords F.top o)
      (part F s T.a T.chainParams.ρA x (frameRadius x) (Y + siteOfCoords F.top o) V)
      (part F' s T.a T.chainParams.ρA x (frameRadius x) (Y' + siteOfCoords F'.top o) V')
abbrev GapPartsCompareAt := InterpolatedPartComparison fun F => interpolatedGapPart (F := F)
abbrev HaarDensitiesCompareAt := InterpolatedPartComparison fun F s a ρA _ => interpolatedHaarPart (F := F) s a ρA
abbrev InterpolatedSlopesCompareAt := InterpolatedPartComparison fun F => interpolatedSlopePart (F := F)

def GapPartsCompare : Prop := EventuallyInParameters GapPartsCompareAt
def HaarDensitiesCompare : Prop := EventuallyInParameters HaarDensitiesCompareAt
def interpolatedSlopesCompareStatement : Prop := EventuallyInParameters InterpolatedSlopesCompareAt

/-- Only sites at matching offsets enter the comparison of two blocks.
In particular a single torus can carry a different weight at every site. -/
structure IsMatchedExpansion (L t n₀ : ℕ) (σ δ ε ε₃ : ℝ) (f : LocalFamily)
    (Y : F.Cell) (Y' : F'.Cell) : Prop where
  derivatives : HasDecayingDerivs L t n₀ σ δ ε ε₃ f
  locality : IsCubicTorusAbove L t n₀ F → IsCubicTorusAbove L t n₀ F' →
    ∀ (h o : Fin 4 → ℤ) (W : F.GaugeField F.depth) (W' : F'.GaugeField F'.depth) (r k : ℕ)
      (e : Fin k → (Fin 4 → ℤ) × Fin 4) (X : Fin k → imaginaryQuaternions),
    let y := (fineBondAt Y h o 0).1; let y' := (fineBondAt Y' h o 0).1
    IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y' r → k ≤ 2 →
    (∀ l, BlockAverages.BondWithinRadius r (e l)) → AreUnitVectors X →
    |bondDeriv (subtractTrivial f F y) W (bondsAt y e) X -
        bondDeriv (subtractTrivial f F' y') W' (bondsAt y' e) X| ≤ ε / torusDecayFactor L δ r

theorem IsMatchedExpansion.of_family {L t n₀ : ℕ} {σ δ ε ε₃ : ℝ} {f : LocalFamily} {Y : F.Cell} {Y' : F'.Cell}
    (h : IsNormBoundedLocalFamily L t n₀ σ δ ε ε₃ f) : IsMatchedExpansion L t n₀ σ δ ε ε₃ f Y Y' :=
  ⟨⟨h.smooth, h.decay⟩, fun hF hF' i o => h.locality F F' hF hF' (fineBondAt Y i o 0).1 (fineBondAt Y' i o 0).1⟩

def InterpolatedExpansionsCompareAt (T : StepParameters) : Prop :=
  ∀ (t : ℕ) (x s E : ℝ) (h : LocalFamily) (F F' : BlockFrame) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top)
    (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) (o : Fin 4 → ℤ),
    InterpolatedComparisonSetting T t x s V V' Y Y' q j j' o →
    0 ≤ E → IsMatchedExpansion T.L t T.n₀ T.σ T.decayRate E (E / T.η₃) h Y Y' →
    PairedPartsCompareSmoothly T.ballRadius (T.Ct * (E / T.η₃)) (Real.exp (-(4 * T.κ * q))) x T.κ j j'
      (Y + siteOfCoords F.top o)
      (fun η => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h (Y + siteOfCoords F.top o) η V)
      (fun η => interpolatedBlockExpansion s T.a T.chainParams.ρA (frameRadius x) h (Y' + siteOfCoords F'.top o) η V')
def InterpolatedExpansionsCompare : Prop := EventuallyInParameters InterpolatedExpansionsCompareAt

def ValueAndSlopeComparison {ι : Type} [Fintype ι] [DecidableEq ι] (Bv Bg : ℝ)
    (A A' : BondField ι → ℝ) (ξ : BondField ι) : Prop :=
  ContDiffAt ℝ 3 A ξ ∧ ContDiffAt ℝ 3 A' ξ ∧ |A' ξ - A ξ| ≤ Bv ∧
    ∀ (k : ι) (e : BondVector), ‖e‖ = 1 → |bondPartialDeriv A' k ξ e - bondPartialDeriv A k ξ e| ≤ Bg
private theorem bondGradNorm_le_of {ι : Type} [Fintype ι] [DecidableEq ι] {f : BondField ι → ℝ} {k : ι}
    {ξ : BondField ι} {B : ℝ} (h : ∀ e : BondVector, ‖e‖ = 1 → |bondPartialDeriv f k ξ e| ≤ B) :
    bondGradNorm f k ξ ≤ B := by
  exact ContinuousLinearMap.opNorm_le_of_unit_norm ((abs_nonneg _).trans (h (EuclideanSpace.single 0 1) (by simp))) h
theorem sum_diff_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} (S : Finset P)
    (A A' : P → BondField ι → ℝ) (ρ Bv Bg : ℝ)
    (h : ∀ u ∈ S, ∀ ξ ∈ openPolyball ι ρ, ValueAndSlopeComparison Bv Bg (A u) (A' u) ξ) :
    ContDiffOn ℝ 1 (fun ζ => ∑ u ∈ S, (A' u ζ - A u ζ)) (openPolyball ι ρ) ∧
      ∀ ξ ∈ openPolyball ι ρ, |∑ u ∈ S, (A' u ξ - A u ξ)| ≤ S.card * Bv ∧
        ∀ k, bondGradNorm (fun ζ => ∑ u ∈ S, (A' u ζ - A u ζ)) k ξ ≤ S.card * Bg := by
  refine ⟨ContDiffOn.sum fun u hu ξ hξ =>
    ((((h u hu ξ hξ).2.1.sub (h u hu ξ hξ).1).of_le (by norm_num)).contDiffWithinAt),
    fun ξ hξ => ⟨?_, fun k => ?_⟩⟩
  · rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun u hu => (h u hu ξ hξ).2.2.1)
  · refine bondGradNorm_le_of fun e he => ?_
    have hh : ∀ u ∈ S, HasFDerivAt (fun ζ => A' u ζ - A u ζ) (fderiv ℝ (A' u) ξ - fderiv ℝ (A u) ξ) ξ :=
      fun u hu => ((h u hu ξ hξ).2.1.differentiableAt (by norm_num)).hasFDerivAt.sub
        ((h u hu ξ hξ).1.differentiableAt (by norm_num)).hasFDerivAt
    unfold bondPartialDeriv; rw [(HasFDerivAt.fun_sum hh).fderiv, _root_.sum_apply]
    rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun u hu => (h u hu ξ hξ).2.2.2 k e he)
def PairedExpansionsAtRate (δ C : ℝ) : Prop := ∀ (L t n₀ : ℕ) (σ ε ε₃ : ℝ) (f : LocalFamily), Odd L → 0 ≤ ε →
    ∀ (F F' : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
      (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (q r₂ s : ℕ) (θ : ℝ)
      (Δ : StepVariable (finiteCells F)) (ι : Type) [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
      (j' : ι → (FrameChordBond F')) (h o : Fin 4 → ℤ),
      IsMatchedExpansion L t n₀ σ δ ε ε₃ f Y Y' →
      IsCubicTorusAbove L t n₀ F → IsCubicTorusAbove L t n₀ F' → 0 ≤ θ → r₂ ≤ q →
      (∀ i, 2 * q + 2 < F.extent i) → (∀ i, 2 * q + 2 < F'.extent i) → Function.Injective j → Function.Injective j' →
      (∀ i, ∃ (g u : Fin 4 → ℤ) (k : Fin 4), (∀ l, 2 * |g l| ≤ q) ∧ u ∈ centredCube F.blockSide ∧
        (j i).1 = fineBondAt Y g u k ∧ (j' i).1 = fineBondAt Y' g u k) →
      (∀ b, ‖Δ b‖ ≤ θ) → (∀ (h₁ o₁ : Fin 4 → ℤ) (i : Fin 4), WithinRadius r₂ h₁ → o₁ ∈ centredCube L →
        fineBondAt Y h₁ o₁ i ∈ chordBonds (finiteCells F) →
        shiftCoordinates w Δ (fineBondAt Y h₁ o₁ i).1 i = w' (fineBondAt Y' h₁ o₁ i).1 i) →
      ∀ ξ : BondField ι, (∀ v ∈ Set.Icc (0 : ℝ) 1,
        IsSmallCurvature σ (chartedField (shiftCoordinates w (pushforwardField j ξ + v • Δ)) V) ∧
          ∀ b ∈ chordBonds (finiteCells F), ‖shiftCoordinates w (pushforwardField j ξ + v • Δ) b.1 b.2‖ ≤ 1) →
      (IsSmallCurvature σ (chartedField (shiftCoordinates w' (pushforwardField j' ξ)) V') ∧
          ∀ b ∈ chordBonds (finiteCells F'), ‖shiftCoordinates w' (pushforwardField j' ξ) b.1 b.2‖ ≤ 1) →
      AgreeOnBall (finiteCells F) V (finiteCells F') V' Y Y' r₂ → WithinRadius s h →
      q / 2 + 2 * s + 4 ≤ r₂ → o ∈ centredCube L →
      let drift := C * ε * θ
      let weight := torusDecayFactor L δ ((L : ℝ) * ((r₂ : ℝ) - s - 2))
      ValueAndSlopeComparison (C * ε / weight + drift) (C * ε / weight + drift)
        (fun z => readInChart (subtractTrivial f F (fineBondAt Y h o 0).1) w V (pushforwardField j z))
        (fun z => readInChart (subtractTrivial f F' (fineBondAt Y' h o 0).1) w' V' (pushforwardField j' z)) ξ
end YangMills.Construction.ColdStepAtMirrorFrames
end
