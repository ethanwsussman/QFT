import YangMills.Minimizers.Chains.HolomorphicFixedPoint
import YangMills.Polymers.Chains.PlaquettesNearACell
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
open scoped Matrix.Norms.L2Operator
open ChartCoordinates
theorem chartMove_zeroChart (U : ChainChart F) (t : ℝ) : chartMove U (zeroChart F) t = U := by
  simp [chartMove, zeroChart]
theorem complexChartSub_zero (W : ComplexChainChart F) : complexChartSub W (realChart (zeroChart F)) = W := by
  simp [complexChartSub, realChart, chartMove, zeroChart]
def StableVariations (a θ δ C r r' : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) : Prop :=
  ∀ (φ : F.Cell → ℝ) (θ' : ℝ) (p : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
    (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') →
    ∀ (ζ : Fin k → ℂ) (W₁ W₂ : ComplexChainChart F) (β : ℝ), ∑ l, ‖ζ l‖ < r' → 0 ≤ β →
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) W₁.re.fine →
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) W₁.im.fine →
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) W₂.re.fine →
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) W₂.im.fine →
      complexSupWeightedNorm S δ (referenceFieldChain S V) W₁ ≤ r →
      complexSupWeightedNorm S δ (referenceFieldChain S V) W₂ ≤ r →
      (∀ A : ChainChart F, GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) A.fine →
        ‖complexFirstVariation a S (referenceFieldChain S V) W₁ (complexTwistedTop b X ζ V) A -
            complexFirstVariation a S (referenceFieldChain S V) W₂ (complexTwistedTop b X ζ V) A‖ ≤
          β * weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p))) →
      complexWeightedNorm S (referenceFieldChain S V) (complexChartSub W₁ W₂) (classWeight F φ θ' p) ≤ C * β

structure IsComplexCriticalFamily (a θ δ C r r' : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {k : ℕ}
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (W : (Fin k → ℂ) → ComplexChainChart F) : Prop where
  mem_slice : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ < r' → GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) (W ζ).re.fine ∧
      GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) (W ζ).im.fine
  small : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ < r' → complexSupWeightedNorm S δ (referenceFieldChain S V) (W ζ) ≤ r
  critical : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ < r' → ∀ A : ChainChart F,
    GaugeMap.InGaugeSlice S V (referenceFieldChain S V 0) A.fine →
    complexFirstVariation a S (referenceFieldChain S V) (W ζ) (complexTwistedTop b X ζ V) A = 0
  analytic : ∀ ζ : Fin k → ℂ, ∑ l, ‖ζ l‖ < r' → ∀ ℓ : ChartValues S →ₗ[ℝ] ℝ,
    AnalyticAt ℂ (fun ζ' => (ℓ (chartValues S (W ζ').re) : ℂ) + Complex.I * (ℓ (chartValues S (W ζ').im) : ℂ)) ζ
  real : ∀ ζ : Fin k → ℝ, ∑ l, |ζ l| < r' → (W fun l => (ζ l : ℂ)).im = zeroChart F
  stable : StableVariations a θ δ C r r' S V b X
-- Keep the stability constant independent of L. The estimates on the twisted top
-- need a separate, L-dependent constant.
def complexCriticalFamiliesStatement : Prop :=
  ∀ a θ δ Ca₄ : ℝ, 0 < a → 0 < θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 0 < Ca₄ →
    ReferenceFormWeightedEstimateHolds a θ δ Ca₄ → ∃ Ca Ct C₀ : ℝ, 0 < Ca ∧ 0 < Ct ∧ 0 < C₀ ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c₀ cB cT C CT : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < CT ∧
      ∀ r : ℝ, 0 < r → r ≤ c₀ → ∃ r' s₀ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < s₀ ∧ r ≤ cB ∧
        OnColdTopFields L s₀ fun F m S s V =>
          ActionTaylorBounds a θ δ Ct cT CT s S V ∧
          ∀ (k : ℕ) (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
            TwistedTotalBounds a θ δ Ca cB C s S V b X ∧
              ∃ W : (Fin k → ℂ) → ComplexChainChart F, IsComplexCriticalFamily a θ δ C₀ r r' S V b X W

def topBondAverageVelocity (R : F.FieldChain) (W : ComplexChainChart F) (A : ChainChart F)
    (e : F.Site F.top × Fin 4) : ComplexifiedQuaternions.ComplexQuat :=
  deriv (fun z : ℂ => topBondGaugedAverage R (complexChartMove W A z) e) 0
structure ComplexChartBounds (a θ δ c C : ℝ) (S : Finset F.Cell) (U : F.GaugeField F.top) : Prop where
  analyticAt_total : ∀ (m : ℕ) (A : Fin m → ChainChart F) (w : Fin m → ℂ),
    complexSupWeightedNorm S δ (referenceFieldChain S U) (complexSpan A w) ≤ c →
    AnalyticAt ℂ (fun q : Fin m → ℂ =>
      complexTotalOverTop a S (referenceFieldChain S U) (complexSpan A q) (complexifyField U)) w
  analyticAt_average : ∀ e ∈ innerBonds S F.top, ∀ (m : ℕ) (A : Fin m → ChainChart F) (w : Fin m → ℂ),
    complexSupWeightedNorm S δ (referenceFieldChain S U) (complexSpan A w) ≤ c →
    AnalyticAt ℂ (fun q : Fin m → ℂ => topBondGaugedAverage (referenceFieldChain S U) (complexSpan A q) e) w
  firstVariation_sub_le : ∀ W W' : ComplexChainChart F, complexSupWeightedNorm S δ (referenceFieldChain S U) W ≤ c →
    complexSupWeightedNorm S δ (referenceFieldChain S U) W' ≤ c →
    ∀ (ψ : F.Cell → ℝ) (θ' : ℝ) (x : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
      (∀ y y', |ψ y - ψ y'| ≤ δ * cellSupDist y y') → ∀ A : ChainChart F,
      ‖complexFirstVariation a S (referenceFieldChain S U) W (complexifyField U) A -
          complexFirstVariation a S (referenceFieldChain S U) W' (complexifyField U) A -
          complexReferenceSecondDeriv a S (referenceFieldChain S U) U (complexChartSub W W') A‖ ≤
        C * (complexSupWeightedNorm S δ (referenceFieldChain S U) W +
            complexSupWeightedNorm S δ (referenceFieldChain S U) W') *
          complexWeightedNorm S (referenceFieldChain S U) (complexChartSub W W') (classWeight F ψ θ' x) *
          weightedNorm S (referenceFieldChain S U) A (invertedWeights (classWeight F ψ θ' x))
  velocity_sub_le : ∀ e ∈ innerBonds S F.top, ∀ W W' : ComplexChainChart F,
    complexSupWeightedNorm S δ (referenceFieldChain S U) W ≤ c →
    complexSupWeightedNorm S δ (referenceFieldChain S U) W' ≤ c →
    ∀ (ψ : F.Cell → ℝ) (θ' : ℝ) (x : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
      (∀ y y', |ψ y - ψ y'| ≤ δ * cellSupDist y y') → ∀ A : ChainChart F,
      ‖topBondAverageVelocity (referenceFieldChain S U) W A e -
          topBondAverageVelocity (referenceFieldChain S U) W' A e‖ ≤
        C * (localNorm S (referenceFieldChain S U) (complexChartSub W W').re (classWeight F ψ θ' x) (enclosingCell e.1) +
          localNorm S (referenceFieldChain S U) (complexChartSub W W').im (classWeight F ψ θ' x) (enclosingCell e.1)) *
          localNorm S (referenceFieldChain S U) A (invertedWeights (classWeight F ψ θ' x)) (enclosingCell e.1)
  regular : ∀ W : ChainChart F, supWeightedNorm S δ (referenceFieldChain S U) W ≤ c →
    ChartIsRegular S (referenceFieldChain S U) W
  reference_le : ∀ (φ : F.Cell → ℝ) (θ' : ℝ) (p : F.Site 0), (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) →
    (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') → ∀ X A : ChainChart F,
    |referenceSecondDeriv a S (referenceFieldChain S U) U X A| ≤
      C * weightedNorm S (referenceFieldChain S U) X (classWeight F φ θ' p) *
        weightedNorm S (referenceFieldChain S U) A (invertedWeights (classWeight F φ θ' p))
  second_sub_le : ∀ W A : ChainChart F, supWeightedNorm S δ (referenceFieldChain S U) W ≤ c →
    |deriv (deriv fun τ : ℝ => chartAction a S (referenceFieldChain S U) (chartMove W A τ) U) 0 -
        referenceSecondDeriv a S (referenceFieldChain S U) U A A| ≤
      C * supWeightedNorm S δ (referenceFieldChain S U) W *
        weightedNorm S (referenceFieldChain S U) A (oneSiteWeights F) ^ 2
def complexChartBoundsStatement : Prop := ∃ L₀ : ℕ, ∀ (L : ℕ) (a θ δ : ℝ), Odd L → L₀ ≤ L → 0 < a →
    0 ≤ θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ OnRegularBlockFrames L fun F m S =>
    ∀ (s : ℝ) (U : F.GaugeField F.top), 0 < s → s ≤ c → IsCold S F.top s U → ComplexChartBounds a θ δ c C S U

open BlockAverages TwistedTops GaugeMap
def agreeingPairsComparisonStatement : Prop :=
  ∀ B : ℝ, 0 < B → ∀ a θ δ K : ℝ, 0 < a → 0 < θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 0 < K →
    ReferenceFormWeightedEstimateHolds a θ δ K → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 < C ∧
        ∀ (F F' : BlockFrame) (m : ℕ) (S : Finset F.Cell) (S' : Finset F'.Cell),
          F.blockSide = L → F'.blockSide = L → F'.depth = F.depth →
          IsAdmissibleAmbient F → IsAdmissibleAmbient F' → 1024 ≤ m → IsOrthantRegular S m → IsOrthantRegular S' m →
          ∀ (s : ℝ) (V : F.GaugeField F.top) (V' : F'.GaugeField F'.top) (Y : F.Cell) (Y' : F'.Cell) (r : ℕ),
            0 < s → s ≤ s₀ → IsCold S F.top s V → IsCold S' F'.top s V' → 1000 ≤ r → AgreeOnBall S V S' V' Y Y' r →
            ∀ (U : ChainChart F) (U' : ChainChart F'),
              IsSliceCriticalPoint a θ δ B s S V U → IsSliceCriticalPoint a θ δ B s S' V' U' →
              (∀ z : F.Cell, cellSupDist z Y ≤ 3 →
                localNorm S (referenceFieldChain S V) (chartMove U (chartTranslate Y Y' U') (-1)) (oneSiteWeights F) z ≤
                  C * s * Real.exp (-δ * r / 4))

def coldTopTwistedChainsStatement : Prop := ∀ a θ δ K : ℝ, 0 < a → 0 < θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → 0 < K →
    ReferenceFormWeightedEstimateHolds a θ δ K → ∃ Ca : ℝ, 0 < Ca ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
      ∃ (sL CL : ℝ) (Ck : ℕ → ℝ), 0 < sL ∧ 0 < CL ∧ (∀ k, 0 < Ck k) ∧
        OnColdTopFields L sL fun F m S s V =>
            ∃ U : ChainChart F, IsSliceCriticalPoint a θ δ Ca s S V U ∧ HasTopLocalBounds θ CL s S V V U ∧
              ∀ (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions), 1 ≤ k →
                AreUnitVectors X → ∃ T : (Fin k → ℝ) → ChainChart F, IsTwistedCriticalChain a θ δ Ca CL s Ck S V c X U T

theorem criticalChains_of_parts (hW : weightedSliceEstimateStatement) (hC : coldTopTwistedChainsStatement)
    (hD : agreeingPairsComparisonStatement) : criticalChainsStatement := by
  intro a ha; obtain ⟨θ, del, Ca₄, hθ, hθ8, hdel, hdel8, hCa₄, hE⟩ := hW a ha
  obtain ⟨Ca, hCa, L₁, hC'⟩ := hC a θ del Ca₄ ha hθ hθ8 hdel hdel8 hCa₄ hE
  obtain ⟨L₂, hD'⟩ := hD Ca hCa a θ del Ca₄ ha hθ hθ8 hdel hdel8 hCa₄ hE
  refine ⟨θ, del, Ca, hθ, hθ8, hdel, hdel8, hCa, max L₁ L₂, fun L hL hLge => ?_⟩
  obtain ⟨hL1, hL2⟩ := max_le_iff.mp hLge; obtain ⟨sL, CL, Ck, hsL, hCL0, hCk, hchain⟩ := hC' L hL hL1
  obtain ⟨s₀, C, hs₀, hC0, hcomp⟩ := hD' L hL hL2
  refine ⟨min sL s₀, CL, Ck, lt_min hsL hs₀, hCL0, hCk, ?_, C, hC0, ?_⟩
  · intro F m S hFL hamb hm hreg s V hs hsle hcold
    exact hchain F m S hFL hamb hm hreg s V hs (le_of_le_min_left hsle) hcold
  · intro F F' m S S' hFL hFL' ht hamb hamb' hm hreg hreg' s V V' Y Y' ρ hs hsle hcold hcold' hρ hagree U U' hU hU'
    exact hcomp F F' m S S' hFL hFL' ht hamb hamb' hm hreg hreg' s V V' Y Y' ρ hs
      (le_of_le_min_right hsle) hcold hcold' hρ hagree U U' hU hU'
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.BlockAverages.ComplexChartCoordinates
open scoped Matrix.Norms.L2Operator
open LatticePaths ChartCoordinates ComplexifiedQuaternions FiniteDifferences LatticeFractionalIntegration
variable {S : Finset F.Cell}
theorem complexChainOverTop_of_lt (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top)
    {j : ℕ} (hj : j < F.top) : complexChainOverTop R W T j = complexChartField R W j := by
  rw [complexChainOverTop, Function.update_of_ne (by omega)]
theorem complexChainOverTop_top (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top) :
    complexChainOverTop R W T F.top = T := by rw [complexChainOverTop, Function.update_self]
theorem complexBondTermOverTop_eq (R : F.FieldChain) (W : ComplexChainChart F) (T : F.ComplexField F.top) {j : ℕ}
    (hj : j < F.top) (c : F.Site (j + 1) × Fin 4) : complexBondTermOverTop R W T j c = complexBlockFit
      (complexGaugedContourAverage (complexChartField R W j) (complexBalancingGauge (complexChartField R W j) (R j)) c)
      (complexChainOverTop R W T (j + 1) c.1 c.2) := by
  simp only [complexBondTermOverTop, complexChainOverTop_of_lt R W T hj, complexBalancingGauges]
/-- Restricting to arbitrary sets of bonds covers both the full action and a single cell. -/
theorem sum_complexBondTermOverTop_sub (B : ∀ j, Finset (F.Site j × Fin 4))
    (R : F.FieldChain) (W : ComplexChainChart F) (T T' : F.ComplexField F.top) :
    (∑ j ∈ Finset.range F.top, ∑ e ∈ B (j + 1), complexBondTermOverTop R W T j e) -
    (∑ j ∈ Finset.range F.top, ∑ e ∈ B (j + 1), complexBondTermOverTop R W T' j e) = ∑ e ∈ B F.top, (complexBlockFit
    (topBondGaugedAverage R W e) (T e.1 e.2) - complexBlockFit (topBondGaugedAverage R W e) (T' e.1 e.2)) := by
  have hlow : ∑ j ∈ Finset.range F.depth, ∑ e ∈ B (j + 1), complexBondTermOverTop R W T j e =
      ∑ j ∈ Finset.range F.depth, ∑ e ∈ B (j + 1), complexBondTermOverTop R W T' j e := by
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun e _ => ?_
    have h : j + 1 < F.top := Nat.succ_lt_succ (Finset.mem_range.1 hj)
    have hj' : j < F.top := by omega
    rw [complexBondTermOverTop_eq R W T hj', complexBondTermOverTop_eq R W T' hj',
      complexChainOverTop_of_lt R W T h, complexChainOverTop_of_lt R W T' h]
  rw [show Finset.range F.top = Finset.range (F.depth + 1) from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, hlow, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [complexBondTermOverTop_eq R W T (Nat.lt_succ_self _), complexBondTermOverTop_eq R W T' (Nat.lt_succ_self _),
    complexChainOverTop_top, complexChainOverTop_top, topBondGaugedAverage]
-- Real
theorem complexPlaquetteHolonomy_complexify (X : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) :
    complexPlaquetteHolonomy (complexifyField X) p = ofUnit (plaquetteHolonomy X p) :=
  complexPathHolonomy_complexify X p.1 _
theorem complexPlaquetteTerm_complexify (X : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) : complexPlaquetteTerm
    (complexifyField X) p = ((1 - ((plaquetteHolonomy X p : UnitQuaternion) : ℍ[ℝ]).re : ℝ) : ℂ) := by
  rw [complexPlaquetteTerm, complexPlaquetteHolonomy_complexify, ofUnit, trace_ofQuat]
  push_cast; ring
theorem complexBlockFit_ofQuat_ofUnit (q : ℍ[ℝ]) (g : UnitQuaternion) :
    complexBlockFit (ofQuat q) (ofUnit g) = ((‖q‖ - (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re : ℝ) : ℂ) := by
  have e : ofQuat q * Matrix.adjugate (ofUnit g) = ofQuat (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])) := by
    exact (ofUnit_inv g) ▸ (ofQuat_mul _ _).symm
  rw [complexBlockFit, det_ofQuat, principalSqrt_ofReal_sq (norm_nonneg q), e, trace_ofQuat]
  push_cast; ring
theorem complexBalancingGauges_realChart (R : F.FieldChain) (U : ChainChart F) (j : ℕ) :
    complexBalancingGauges R (realChart U) (j + 1) = fun y => ofUnit (chartGauge R U (j + 1) y) := funext fun y => by
  simp only [complexBalancingGauges, chartGauge, complexChartField_realChart, complexBalancingGauge_complexify]
theorem complexChainOverTop_realChart (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) (j : ℕ) :
    complexChainOverTop R (realChart U) (complexifyField V) j = complexifyField (chartChain R U V j) := by
  open Classical in rcases Decidable.em (j = F.top) with rfl | h
  · suffices h₁ : chartChain R U V F.top = V by rw [complexChainOverTop_top, h₁]
    · simp only [chartChain, Function.update_self]
  · have h₁ : chartChain R U V j = chartField R U j := by rw [chartChain, Function.update_of_ne h]
    have h₂ : complexChainOverTop R (realChart U) (complexifyField V) j = complexChartField R (realChart U) j := by
      rw [complexChainOverTop, Function.update_of_ne h]
    rw [h₁, h₂, complexChartField_realChart]
theorem complexTotalOverTop_realChart (a : ℝ) (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) :
    complexTotalOverTop a S R (realChart U) (complexifyField V) = (chartAction a S R U V : ℂ) := by
  have h0 : 0 < F.top := Nat.succ_pos _
  unfold complexTotalOverTop chartAction gaugedChainAction wilsonAction; push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ => ?_; rw [complexChartField_realChart, complexPlaquetteTerm_complexify]
    rw [show chartChain R U V 0 = chartField R U 0 from by
      unfold chartChain
      rw [Function.update_of_ne (by omega)]]
    push_cast; rfl
  · apply congrArg ((a : ℂ) * ·)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    unfold complexBondTermOverTop gaugedBlockFit
    rw [complexChainOverTop_realChart, complexChainOverTop_realChart, complexBalancingGauges_realChart,
      complexGaugedContourAverage_complexify]
    exact complexBlockFit_ofQuat_ofUnit _ _
theorem complexTwistedTop_ofReal {k : ℕ} (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (ζ : Fin k → ℝ) (V : F.GaugeField F.top) :
    complexTwistedTop b X (fun l => (ζ l : ℂ)) V = complexifyField (rotatedField (bondSpread b X ζ) V) := funext fun y => funext fun i => by
  simp only [complexTwistedTop, complexifyField, rotatedField, bondSpread, ofUnit_mul]; congr 1
  have h : (∑ l, if b l = (y, i) then ((ζ l : ℝ) : ℂ) • ofQuat (X l : ℍ[ℝ]) else 0) =
      ofQuat (((∑ l, if b l = (y, i) then ζ l • X l else 0 : imaginaryQuaternions)) : ℍ[ℝ]) := by
    simp only [← Finset.sum_filter, Submodule.coe_sum, Submodule.coe_smul, ofQuat_sum, ofQuat_smul]
  rw [h, ← ofQuat_exp]; rfl
theorem complexChartMove_realChart (U A : ChainChart F) (τ : ℝ) :
    complexChartMove (realChart U) A (τ : ℂ) = realChart (chartMove U A τ) := by
  simp only [complexChartMove, realChart, Complex.ofReal_re, Complex.ofReal_im, chartMove, zero_smul, add_zero]
open Filter Topology in
theorem complexFirstVariation_real (a : ℝ) (R : F.FieldChain)
    (U A : ChainChart F) (V : F.GaugeField F.top) (hd : DifferentiableAt ℂ
    (fun τ : ℂ => complexTotalOverTop a S R (complexChartMove (realChart U) A τ) (complexifyField V)) 0) :
    HasDerivAt (fun τ : ℝ => chartAction a S R (chartMove U A τ) V) (complexFirstVariation a S R (realChart U)
    (complexifyField V) A).re 0 ∧ (complexFirstVariation a S R (realChart U) (complexifyField V) A).im = 0 := by
  set f : ℂ → ℂ := fun τ => complexTotalOverTop a S R (complexChartMove (realChart U) A τ) (complexifyField V)
    with hf
  have h₁ : HasDerivAt f (deriv f 0) (((0 : ℝ)) : ℂ) := by simpa using hd.hasDerivAt
  have hre := h₁.real_of_complex
  have him : HasDerivAt (fun τ : ℝ => (f (τ : ℂ)).im) (deriv f 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h₁.comp_ofReal
  simp only [hf, complexChartMove_realChart, complexTotalOverTop_realChart, Complex.ofReal_re,
    Complex.ofReal_im] at hre him
  exact ⟨hre, him.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))⟩
end YangMills.Construction.BlockAverages.ComplexChartCoordinates

open scoped Classical
namespace YangMills.Construction.Analytic
open Matrix
def realParts {m : ℕ} (t : Fin m → ℂ) : Fin m → ℝ := fun i => (t i).re
def imagParts {m : ℕ} (t : Fin m → ℂ) : Fin m → ℝ := fun i => (t i).im
def complexifiedSeminorm {m : ℕ} (p : (Fin m → ℝ) → ℝ) (t : Fin m → ℂ) : ℝ := p (realParts t) + p (imagParts t)
def matrixFormPairing {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (t : Fin m → ℂ) (α : Fin m → ℝ) : ℂ :=
  ∑ i, t i * (((M *ᵥ α) i : ℝ) : ℂ)
def directionPairing {m : ℕ} (v : Fin m → ℂ) (α : Fin m → ℝ) : ℂ := ∑ j, (α j : ℂ) * v j
def HolomorphicZeroOfCoerciveFamilyProperty : Prop :=
  ∀ (m k : ℕ) (ι : Type) (q : ι → (Fin m → ℝ) → ℝ) (Y : Seminorm ℝ (Fin m → ℝ)) (M : Matrix (Fin m) (Fin m) ℝ)
    (g : (Fin m → ℂ) × (Fin k → ℂ) → (Fin m → ℂ)) (Ω : Set (Fin k → ℂ)) (Ca K ε r : ℝ),
    (∀ x, Y x = 0 → x = 0) → 0 < Ca → 0 ≤ K → 0 ≤ ε → 0 < r → IsOpen Ω →
    (∀ x β, 0 ≤ β → (∀ i α, |x ⬝ᵥ (M *ᵥ α)| ≤ β * q i α) → Y x ≤ Ca * β) →
    (∀ ζ ∈ Ω, ∀ t, complexifiedSeminorm Y t ≤ r → AnalyticAt ℂ g (t, ζ)) → 8 * Ca * ε ≤ r → 4 * Ca * K ≤ 1 →
    (∀ ζ ∈ Ω, ∀ i α, ‖directionPairing (g (0, ζ)) α‖ ≤ ε * q i α) →
    (∀ ζ ∈ Ω, ∀ t t', complexifiedSeminorm Y t ≤ r → complexifiedSeminorm Y t' ≤ r → ∀ i α,
      ‖directionPairing (g (t, ζ) - g (t', ζ)) α - matrixFormPairing M (t - t') α‖ ≤
        K * complexifiedSeminorm Y (t - t') * q i α) →
    ∃ w : (Fin k → ℂ) → (Fin m → ℂ), ∀ ζ ∈ Ω, AnalyticAt ℂ w ζ ∧ g (w ζ, ζ) = 0 ∧ complexifiedSeminorm Y (w ζ) ≤ r ∧
      ((∀ t, imagParts t = 0 → complexifiedSeminorm Y t ≤ r → imagParts (g (t, ζ)) = 0) → imagParts (w ζ) = 0)
end YangMills.Construction.Analytic
namespace YangMills.Construction.BlockAverages.ComplexChartCoordinates
open scoped Matrix.Norms.L2Operator
open LatticePaths ChartCoordinates ComplexifiedQuaternions FiniteDifferences LatticeFractionalIntegration
variable {S : Finset F.Cell}
theorem complexTotalOverTop_congr (hodd : Odd F.blockSide) (a : ℝ) (R : F.FieldChain) (T : F.ComplexField F.top)
    {W W' : ComplexChainChart F} (h₁ : ChartEqOnBonds S W.re W'.re) (h₂ : ChartEqOnBonds S W.im W'.im) :
    complexTotalOverTop a S R W T = complexTotalOverTop a S R W' T := by
  let X := complexChartField R W; let X' := complexChartField R W'
  let Agree (j : ℕ) := ∀ b ∈ innerBonds S j, X j b.1 b.2 = X' j b.1 b.2
  have path {j : ℕ} (h : Agree j) (x : F.Site j) {l : List PathStep}
      (hl : AllAlong (fun v => x + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 l) :
      complexPathHolonomy (X j) x l = complexPathHolonomy (X' j) x l := by
    have e := ComplexLevels.complexPathHolonomy_congr (X := X j) (X' := X' j) (pathBondsSatisfy_of_sites
      (D := (sitesOfCells S j : Set (F.Site j))) (fun y i hy hy' => h (y, i) (mem_innerBonds hy hy')) x hl)
    rwa [add_siteOfCoords_zero] at e
  have mean {j : ℕ} (hj : j < F.top) (h : Agree j) {c} (hc : c ∈ innerBonds S (j + 1)) :
      complexGaugedContourAverage (X j) (complexBalancingGauge (X j) (R j)) c =
        complexGaugedContourAverage (X' j) (complexBalancingGauge (X' j) (R j)) c := by
    have gauge {y} (hy : y ∈ sitesOfCells S (j + 1)) :
        complexBalancingGauge (X j) (R j) y = complexBalancingGauge (X' j) (R j) y := by
      simp only [complexBalancingGauge, complexRelativePathAverage]
      apply congrArg (fun A : ComplexQuat => Matrix.adjugate (unitPart (contourWeight F • A)))
      refine Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun π _ => ?_
      rw [path h (refineSite y) (allAlong_axisPath hodd hj hy hg π)]
    have avg : complexContourAverage (X j) c = complexContourAverage (X' j) c := by
      apply congrArg (fun A : ComplexQuat => contourWeight F • A)
      exact Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun π _ =>
        path h (refineSite c.1) (allAlong_bondContour hodd hj hc hg π)
    simp only [complexGaugedContourAverage, avg, gauge (innerBonds_ends hc).1, gauge (innerBonds_ends hc).2]
  have hf : ∀ j, j < F.top → Agree j := fun j => by
    induction j with
    | zero => intro _ b hb; simp only [X, X', complexChartField, h₁.1 b hb, h₂.1 b hb]
    | succ j ih =>
      intro hj b hb
      have e := mean (j := j) (by omega) (ih (by omega)) hb; dsimp only [X, X'] at e
      simp only [X, X', complexChartField, e, h₁.2 j hj b hb, h₂.2 j hj b hb]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_)
    (congrArg ((a : ℂ) * ·) (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc => ?_))
  · have e := path (hf 0 (Nat.succ_pos _)) p.1 (allAlong_plaquette hp)
    unfold complexPlaquetteTerm complexPlaquetteHolonomy; dsimp only [X, X'] at e; rw [e]
  · have hjn := Finset.mem_range.1 hj
    have hm := mean hjn (hf j hjn) hc; dsimp only [X, X'] at hm
    rw [complexBondTermOverTop_eq R W T hjn, complexBondTermOverTop_eq R W' T hjn, hm]
    by_cases htop : j + 1 < F.top
    · rw [complexChainOverTop_of_lt R W T htop, complexChainOverTop_of_lt R W' T htop]
      exact congrArg (complexBlockFit _) (hf (j + 1) htop c hc)
    · obtain rfl : j = F.depth := Nat.succ.inj (show j + 1 = F.top from le_antisymm hjn (le_of_not_gt htop))
      rw [complexChainOverTop_top R W T, complexChainOverTop_top R W' T]
end YangMills.Construction.BlockAverages.ComplexChartCoordinates

namespace YangMills.Construction.SpanVariations
open scoped Matrix.Norms.L2Operator
open Filter Topology
open BlockAverages Analytic CoordinateSeminorms BlockAverages.ComplexChartCoordinates
abbrev realCombination {m : ℕ} (v : Fin m → ChartVector F) := Fintype.linearCombination ℝ v
theorem chartMove_toChart (x y : ChartVector F) (c : ℝ) :
    chartMove (toChart x) (toChart y) c = toChart (x + c • y) := rfl
theorem chartShiftMulti_toChart {m : ℕ} (v : Fin m → ChartVector F) (x : Fin m → ℝ) :
    chartShiftAlong (zeroChart F) (fun i => toChart (v i)) x = toChart (realCombination v x) := by
  apply chainChart_ext
  · funext p i
    simp [chartShiftAlong, zeroChart, toChart, realCombination, Fintype.linearCombination_apply, Prod.fst_sum, Finset.sum_apply]
  · funext j p i
    simp [chartShiftAlong, zeroChart, toChart, realCombination, Fintype.linearCombination_apply, Prod.snd_sum, Finset.sum_apply]
theorem complexSpan_eq {m : ℕ} (v : Fin m → ChartVector F) (t : Fin m → ℂ) : complexSpan (fun i => toChart (v i)) t =
      ⟨toChart (realCombination v (realParts t)), toChart (realCombination v (imagParts t))⟩ := by
  rw [complexSpan, chartShiftMulti_toChart, chartShiftMulti_toChart]; rfl
def ofRealVec {m : ℕ} (α : Fin m → ℝ) : Fin m → ℂ := fun i => (α i : ℂ)
theorem complexChartMove_complexSpan {m : ℕ} (v : Fin m → ChartVector F) (t : Fin m → ℂ) (α : Fin m → ℝ) (τ : ℂ) :
    complexChartMove (complexSpan (fun i => toChart (v i)) t) (toChart (realCombination v α)) τ =
      complexSpan (fun i => toChart (v i)) (t + τ • ofRealVec α) := by
  rw [complexSpan_eq, complexSpan_eq]
  simp only [complexChartMove, chartMove_toChart, ← map_smul (realCombination v), ← map_add (realCombination v)]
  have e1 : realParts t + τ.re • α = realParts (t + τ • ofRealVec α) := funext fun i => by
    simp [realParts, ofRealVec]
  suffices e2 : imagParts t + τ.im • α = imagParts (t + τ • ofRealVec α) by rw [e1, e2]
  · funext i; simp [imagParts, ofRealVec]
theorem complexChartSub_complexSpan {m : ℕ} (v : Fin m → ChartVector F) (t t' : Fin m → ℂ) :
    complexChartSub (complexSpan (fun i => toChart (v i)) t) (complexSpan (fun i => toChart (v i)) t') =
      complexSpan (fun i => toChart (v i)) (t - t') := by
  have re : realParts (t - t') = realParts t - realParts t' := funext fun i => by simp [realParts]
  have im : imagParts (t - t') = imagParts t - imagParts t' := funext fun i => by simp [imagParts]
  have hn (x : ChartVector F) : (-1 : ℝ) • x = -x := neg_one_smul ℝ x
  simp only [complexSpan_eq, complexChartSub, chartMove_toChart, re, im, map_sub (realCombination v),
    hn, ← sub_eq_add_neg]
theorem complexSpan_zero {m : ℕ} (v : Fin m → ChartVector F) :
    complexSpan (fun i => toChart (v i)) 0 = realChart (zeroChart F) := by
  simp [complexSpan, chartShiftAlong, zeroChart, realChart]
theorem complexSpan_line (W : ComplexChainChart F) (A : ChainChart F) (τ : ℂ) :
    complexSpan ![W.re, W.im, A] ![1, Complex.I, τ] = complexChartMove W A τ := by
  simp only [complexSpan, chartShiftAlong, zeroChart, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, one_smul, zero_smul, add_zero, zero_add, complexChartMove, chartMove]
  rfl
theorem analyticAt_lineCoefficients : AnalyticAt ℂ (fun τ : ℂ => (![1, Complex.I, τ] : Fin 3 → ℂ)) 0 := by
  rw [analyticAt_pi_iff]; intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_id
theorem differentiableAt_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : ComplexChainChart F} (A : ChainChart F) (f : ComplexChainChart F → E)
    (hf : AnalyticAt ℂ (fun q => f (complexSpan ![W.re, W.im, A] q)) ![1, Complex.I, 0]) :
    DifferentiableAt ℂ (fun τ => f (complexChartMove W A τ)) 0 := by
  simpa only [Function.comp_def, complexSpan_line] using
    (hf.comp (f := fun τ : ℂ => ![1, Complex.I, τ]) (x := (0 : ℂ)) analyticAt_lineCoefficients).differentiableAt
def spanTotal (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {m k : ℕ} (v : Fin m → ChartVector F)
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (q : (Fin m → ℂ) × (Fin k → ℂ)) : ℂ :=
  complexTotalOverTop a S (referenceFieldChain S V) (complexSpan (fun i => toChart (v i)) q.1)
    (complexTwistedTop b X q.2 V)
def spanGradient (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) {m k : ℕ} (v : Fin m → ChartVector F)
    (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (q : (Fin m → ℂ) × (Fin k → ℂ)) : Fin m → ℂ :=
  fun j => fderiv ℂ (spanTotal a S V v b X) q (Pi.single j 1, 0)
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {m k : ℕ} {v : Fin m → ChartVector F}
  {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} {a : ℝ}
theorem complexFirstVariation_complexSpan {t : Fin m → ℂ} {ζ : Fin k → ℂ}
    (hd : DifferentiableAt ℂ (spanTotal a S V v b X) (t, ζ)) (α : Fin m → ℝ) : complexFirstVariation a S
    (referenceFieldChain S V) (complexSpan (fun i => toChart (v i)) t) (complexTwistedTop b X ζ V)
    (toChart (realCombination v α)) = fderiv ℂ (spanTotal a S V v b X) (t, ζ) (ofRealVec α, 0) := by
  have hl : HasDerivAt (fun τ : ℂ => (((t + τ • ofRealVec α, ζ)) : (Fin m → ℂ) × (Fin k → ℂ)))
      (ofRealVec α, 0) 0 := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (ofRealVec α)).const_add t
  have e0 : (((t + (0 : ℂ) • ofRealVec α, ζ)) : (Fin m → ℂ) × (Fin k → ℂ)) = (t, ζ) := by simp
  have hf : HasFDerivAt (spanTotal a S V v b X) (fderiv ℂ (spanTotal a S V v b X) (t, ζ))
      (t + (0 : ℂ) • ofRealVec α, ζ) := e0.symm ▸ hd.hasFDerivAt
  have hc := hf.comp_hasDerivAt (0 : ℂ) hl
  simpa only [complexFirstVariation, Function.comp_def, spanTotal, complexChartMove_complexSpan] using hc.deriv
theorem directionPairing_spanGradient (q : (Fin m → ℂ) × (Fin k → ℂ)) (α : Fin m → ℝ) :
    directionPairing (spanGradient a S V v b X q) α = fderiv ℂ (spanTotal a S V v b X) q (ofRealVec α, 0) := by
  have e : (((ofRealVec α, 0)) : (Fin m → ℂ) × (Fin k → ℂ)) =
      ∑ j, (α j : ℂ) • (((Pi.single j 1, 0)) : (Fin m → ℂ) × (Fin k → ℂ)) := by
    refine Prod.ext ?_ (by simp [Prod.snd_sum])
    · funext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, ofRealVec]
  rw [e, map_sum]; simp only [directionPairing, spanGradient, map_smul, smul_eq_mul]
theorem analyticAt_spanGradient {q : (Fin m → ℂ) × (Fin k → ℂ)} (hf : AnalyticAt ℂ (spanTotal a S V v b X) q) :
    AnalyticAt ℂ (spanGradient a S V v b X) q := AnalyticAt.pi fun j =>
  ((ContinuousLinearMap.apply ℂ ℂ ((Pi.single j 1, 0) : (Fin m → ℂ) × (Fin k → ℂ))).analyticAt _).comp hf.fderiv
theorem complexFirstVariation_complexSpan_eq_pairing {t : Fin m → ℂ} {ζ : Fin k → ℂ}
    (hd : DifferentiableAt ℂ (spanTotal a S V v b X) (t, ζ)) (α : Fin m → ℝ) : complexFirstVariation a S
    (referenceFieldChain S V) (complexSpan (fun i => toChart (v i)) t) (complexTwistedTop b X ζ V)
    (toChart (realCombination v α)) = directionPairing (spanGradient a S V v b X (t, ζ)) α := by
  rw [complexFirstVariation_complexSpan hd, directionPairing_spanGradient]
theorem complexTwistedTop_zero : complexTwistedTop b X 0 V = complexifyField V := funext fun y => funext fun i => by
  simp [complexTwistedTop, complexifyField]
theorem complexChartMove_zero (W : ComplexChainChart F) (A : ChainChart F) : complexChartMove W A 0 = W := by
  simp only [complexChartMove, Complex.zero_re, Complex.zero_im, chartMove, zero_smul, add_zero]
private theorem move_congr {U U' A A' : ChainChart F} (hu : ChartEqOnBonds S U U')
    (ha : ChartEqOnBonds S A A') (t : ℝ) : ChartEqOnBonds S (chartMove U A t) (chartMove U' A' t) :=
  ⟨fun b hb => by simp only [chartMove, hu.1 b hb, ha.1 b hb],
    fun j hj b hb => by simp only [chartMove, hu.2 j hj b hb, ha.2 j hj b hb]⟩
private theorem agree_self (U : ChainChart F) : ChartEqOnBonds S U U := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem complexFirstVariation_congr_direction (hodd : Odd F.blockSide) (R : F.FieldChain)
    (W : ComplexChainChart F) (T : F.ComplexField F.top) {A A' : ChainChart F} (h : ChartEqOnBonds S A A') :
    complexFirstVariation a S R W T A = complexFirstVariation a S R W T A' := by
  exact congrArg (fun f : ℂ → ℂ => deriv f 0) (funext fun τ =>
    complexTotalOverTop_congr hodd a R T (move_congr (agree_self W.re) h τ.re) (move_congr (agree_self W.im) h τ.im))
theorem differentiableAt_complexChartMove_line {θ del Ca c C s : ℝ} (hB : TwistedTotalBounds a θ del Ca c C s S V b X)
    {W : ComplexChainChart F} {ζ : Fin k → ℂ} (hW : complexSupWeightedNorm S del (referenceFieldChain S V) W ≤ c)
    (hζ : ∑ l, ‖ζ l‖ ≤ c) (A : ChainChart F) : DifferentiableAt ℂ (fun τ : ℂ =>
    complexTotalOverTop a S (referenceFieldChain S V) (complexChartMove W A τ) (complexTwistedTop b X ζ V)) 0 := by
  let A' : Fin 3 → ChainChart F := ![W.re, W.im, A]
  have hsp (τ : ℂ) : complexSpan A' ![1, Complex.I, τ] = complexChartMove W A τ := complexSpan_line W A τ
  have h0 := hB.analytic 3 A' ![1, Complex.I, 0] ζ (by rw [hsp, complexChartMove_zero]; exact hW) hζ
  have hline : AnalyticAt ℂ (fun τ : ℂ => (((![1, Complex.I, τ], ζ)) : (Fin 3 → ℂ) × (Fin k → ℂ))) 0 :=
    AnalyticAt.prod analyticAt_lineCoefficients analyticAt_const
  simpa only [Function.comp_def, hsp] using
    (h0.comp (f := fun τ : ℂ => (![1, Complex.I, τ], ζ)) (x := (0 : ℂ)) hline).differentiableAt

end YangMills.Construction.SpanVariations

namespace YangMills.Construction.ComplexFamilies
open scoped Matrix.Norms.L2Operator
open Filter Topology
open BlockAverages CoordinateSeminorms BlockAverages.ChartCoordinates BlockAverages.ComplexChartCoordinates SpanVariations
theorem localNorm_nonneg (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
    (z : F.Cell) : 0 ≤ localNorm S R U w z := Real.sqrt_nonneg _
theorem localNorm_congr (S : Finset F.Cell) (R : F.FieldChain) {U U' : ChainChart F} (w : F.SiteWeights)
    (z : F.Cell) (h : ChartEqOnBonds S U U') : localNorm S R U w z = localNorm S R U' w z := by
  simp only [localNorm, localNormSq_congr S _ R U U' w h]
private theorem exists_linear_le_seminorm {E : Type} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (x : E) : ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ x = p x ∧ ∀ y, |ℓ y| ≤ p y := by
  letI := AddGroupSeminorm.toSeminormedAddCommGroup p.toAddGroupSeminorm
  letI : NormedSpace ℝ E := { norm_smul_le := fun c y => (map_smul_eq_mul p c y).le }
  obtain ⟨g, hg, he⟩ := exists_dual_vector'' ℝ x; refine ⟨g.toLinearMap, he, fun y => ?_⟩
  change |g y| ≤ ‖y‖
  simpa only [← Real.norm_eq_abs] using (g.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hg)
variable {S : Finset F.Cell}
theorem exists_linear_chartValues_le_localNorm (R : F.FieldChain) (w : F.SiteWeights) (hw : ∀ j x, 0 ≤ w j x)
    (z : F.Cell) (A₀ : ChainChart F) : ∃ ℓ : ChartValues S →ₗ[ℝ] ℝ, ℓ (chartValues S A₀) = localNorm S R A₀ w z ∧
      ∀ B : ChainChart F, |ℓ (chartValues S B)| ≤ localNorm S R B w z := by
  set p : ChartValues S → ℝ := fun e => localNorm S R (chartOfValues S (zeroChart F) e) w z with hp
  have hread (B : ChainChart F) : p (chartValues S B) = localNorm S R B w z :=
    localNorm_congr S R w z (chartOfValues_agreeOn _ B)
  have hmove (x y : ChartValues S) (c : ℝ) : p (x + c • y) ≤ p x + |c| * p y := by
    let A := chartOfValues S (zeroChart F) x; let B := chartOfValues S (zeroChart F) y
    have hstep := localNorm_chartMove_le S R A B c w hw z; rw [← hread (chartMove A B c)] at hstep
    simpa only [A, B, chartValues_chartMove, chartValues_chartOfValues] using hstep
  have hadd (x y : ChartValues S) : p (x + y) ≤ p x + p y := by
    simpa only [one_smul, abs_one, one_mul] using hmove x y 1
  have hzero : p 0 = 0 := by change p (chartValues S (zeroChart F)) = 0; rw [hread, localNorm_zeroChart]
  let q : Seminorm ℝ (ChartValues S) := Seminorm.ofSMulLE p hzero hadd fun c x => by
    simpa only [zero_add, hzero, Real.norm_eq_abs] using hmove 0 x c
  obtain ⟨ℓ, h1, h2⟩ := exists_linear_le_seminorm q (chartValues S A₀)
  refine ⟨ℓ, h1.trans (hread A₀), fun B => (h2 _).trans (le_of_eq (hread B))⟩
variable {V : F.GaugeField F.top} {k : ℕ} {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions}
  {a θ δ Ca c C s : ℝ}
theorem complexSupWeightedNorm_realChart (R : F.FieldChain) (U : ChainChart F) :
    complexSupWeightedNorm S δ R (realChart U) = supWeightedNorm S δ R U := by
  change supWeightedNorm S δ R U + supWeightedNorm S δ R (zeroChart F) = _
  rw [CoordinateSeminorms.supWeightedNorm_zeroChart, add_zero]
theorem hasDerivAt_chartAction_of_complexFirstVariation (hB : TwistedTotalBounds a θ δ Ca c C s S V b X)
    (ζ : Fin k → ℝ) (hζ : ∑ l, |ζ l| ≤ c) (U A : ChainChart F)
    (hU : supWeightedNorm S δ (referenceFieldChain S V) U ≤ c) :
    HasDerivAt (fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove U A τ)
          (rotatedField (bondSpread b X ζ) V))
        (complexFirstVariation a S (referenceFieldChain S V) (realChart U)
          (complexTwistedTop b X (fun l => (ζ l : ℂ)) V) A).re 0 ∧
      (complexFirstVariation a S (referenceFieldChain S V) (realChart U)
          (complexTwistedTop b X (fun l => (ζ l : ℂ)) V) A).im = 0 := by
  have hd := differentiableAt_complexChartMove_line hB (W := realChart U) (ζ := fun l => (ζ l : ℂ))
    (by rw [complexSupWeightedNorm_realChart]; exact hU) (by simpa [Complex.norm_real] using hζ) A
  rw [complexTwistedTop_ofReal] at hd ⊢; exact complexFirstVariation_real a _ U A _ hd
end YangMills.Construction.ComplexFamilies

namespace YangMills.Construction.ComplexCriticalFamilies
open scoped Matrix.Norms.L2Operator
open Matrix Filter Topology
open BlockAverages CoordinateSeminorms SpanVariations Analytic GaugeMap
open BlockAverages.ChartCoordinates BlockAverages.ComplexChartCoordinates
theorem exists_finite_spanning_family {W E : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (P : Submodule ℝ W) (π : W →ₗ[ℝ] E) : ∃ (m : ℕ) (e : Fin m → W), (∀ i, e i ∈ P) ∧
    (∀ v ∈ P, ∃ α : Fin m → ℝ, π v = π (∑ i, α i • e i)) ∧ ∀ x : Fin m → ℝ, π (∑ i, x i • e i) = 0 → x = 0 := by
  set Q := P.map π with hQ; set bs := Module.finBasis ℝ Q with hb
  have hlift (i) : ∃ v ∈ P, π v = (bs i : E) := Submodule.mem_map.1 (bs i).2
  choose e he hπ using hlift
  have hsum (x : Fin _ → ℝ) : π (∑ i, x i • e i) = ((∑ i, x i • bs i : Q) : E) := by simp [map_sum, hπ]
  refine ⟨_, e, he, fun v hv => ?_, fun x hx => ?_⟩
  · set y : Q := ⟨π v, Submodule.mem_map_of_mem hv⟩ with hy
    exact ⟨fun i => bs.repr y i, by rw [hsum, bs.sum_repr y]⟩
  · have h0 : (∑ i, x i • bs i : Q) = 0 := Subtype.ext (by rw [← hsum, hx]; rfl)
    exact funext fun i => Fintype.linearIndependent_iff.1 bs.linearIndependent x h0 i
section Pair
variable {S : Finset F.Cell} {V : F.GaugeField F.top} {k m : ℕ} {b : Fin k → F.Site F.top × Fin 4}
  {X : Fin k → imaginaryQuaternions}
def spanSeminorm (S : Finset F.Cell) (hL : 0 < F.blockSide) (e : Fin m → ChartVector F) (R : F.FieldChain)
    (δ : ℝ) (hδ : 0 ≤ δ) : Seminorm ℝ (Fin m → ℝ) := by
  refine Seminorm.of (fun x => supWeightedNorm S δ R (toChart (realCombination e x))) ?_ ?_
  · intro x x'
    have h := supWeightedNorm_chartMove_le S hL δ hδ R (toChart (realCombination e x))
      (toChart (realCombination e x')) 1
    simp only [abs_one, one_mul] at h; rwa [map_add (realCombination e), toChart_add]
  · intro c x
    rw [Real.norm_eq_abs, map_smul (realCombination e), toChart_smul, supWeightedNorm_smul S hL δ R _ c]
variable {a θ δ Ct cT CT s : ℝ}
private theorem chartValues_realCombination (e : Fin m → ChartVector F) (x : Fin m → ℝ) :
    chartValues S (toChart (realCombination e x)) = ∑ i, x i • chartValues S (toChart (e i)) := by
  change bondValues S (realCombination e x) = ∑ i, x i • bondValues S (e i)
  simp only [realCombination, Fintype.linearCombination_apply, map_sum, map_smul]
def secondDerivMatrix (a : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (e : Fin m → ChartVector F) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => referenceSecondDeriv a S (referenceFieldChain S V) V (toChart (e i)) (toChart (e j))
theorem dotProduct_secondDerivMatrix_mulVec (hT : ActionTaylorBounds a θ δ Ct cT CT s S V)
    (e : Fin m → ChartVector F) (x α : Fin m → ℝ) : x ⬝ᵥ (secondDerivMatrix a S V e *ᵥ α) = referenceSecondDeriv a S
    (referenceFieldChain S V) V (toChart (realCombination e x)) (toChart (realCombination e α)) := by
  obtain ⟨H, hH⟩ := hT.hessian; rw [hH, chartValues_realCombination e x, map_sum, _root_.sum_apply]
  simp only [dotProduct, Matrix.mulVec, secondDerivMatrix, Matrix.of_apply, hH, map_smul,
    _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chartValues_realCombination e α, map_sum]; simp only [map_smul, smul_eq_mul, mul_comm]
private theorem sum_mul_real_eq (D : Fin m → ℂ) (x : Fin m → ℝ) :
    ∑ i, D i * (x i : ℂ) = ((realParts D ⬝ᵥ x : ℝ) : ℂ) + Complex.I * ((imagParts D ⬝ᵥ x : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    dotProduct, realParts, imagParts]
theorem matrixFormPairing_secondDerivMatrix_eq (hT : ActionTaylorBounds a θ δ Ct cT CT s S V)
    (e : Fin m → ChartVector F) (D : Fin m → ℂ) (α : Fin m → ℝ) : matrixFormPairing (secondDerivMatrix a S V e) D α =
      complexReferenceSecondDeriv a S (referenceFieldChain S V) V (complexSpan (fun i => toChart (e i)) D)
        (toChart (realCombination e α)) := by
  rw [matrixFormPairing, sum_mul_real_eq, dotProduct_secondDerivMatrix_mulVec hT,
    dotProduct_secondDerivMatrix_mulVec hT, complexSpan_eq]
  rfl
theorem directionPairing_sub (v v' : Fin m → ℂ) (α : Fin m → ℝ) :
    directionPairing (v - v') α = directionPairing v α - directionPairing v' α := by
  simp only [directionPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
variable {Ca c C : ℝ}
theorem norm_complexFirstVariation_zero_le (hT : ActionTaylorBounds a θ δ Ct cT CT s S V)
    (hB : TwistedTotalBounds a θ δ Ca c C s S V b X) (hc : 0 ≤ c) (ζ : Fin k → ℂ) (hζ : ∑ l, ‖ζ l‖ ≤ c)
    (A : ChainChart F) (p : F.Site 0) (y : F.Cell) (θ' : ℝ) (hθ' : θ' = θ ∨ θ' = 0) : ‖complexFirstVariation a S
    (referenceFieldChain S V) (realChart (zeroChart F)) (complexTwistedTop b X ζ V) A‖ ≤ (Ct * s + Ca * ∑ l, ‖ζ l‖) *
    weightedNorm S (referenceFieldChain S V) A (invertedWeights (decayWeights F δ θ' p y)) := by
  have hzero := CoordinateSeminorms.supWeightedNorm_zeroChart S δ (referenceFieldChain S V)
  have hsup : complexSupWeightedNorm S δ (referenceFieldChain S V) (realChart (zeroChart F)) ≤ c := by
    rwa [ComplexFamilies.complexSupWeightedNorm_realChart, hzero]
  have hd := differentiableAt_complexChartMove_line hB (ζ := 0) hsup (by simpa using hc) A
  rw [complexTwistedTop_zero] at hd
  have hr := complexFirstVariation_real a (referenceFieldChain S V) (zeroChart F) A V hd
  have hfv : chartFirstVariation a S (referenceFieldChain S V) V (chartZero F) A = (complexFirstVariation a S
    (referenceFieldChain S V) (realChart (zeroChart F)) (complexifyField V) A).re := hr.1.deriv
  refine (norm_le_norm_sub_add _ (complexFirstVariation a S (referenceFieldChain S V)
    (realChart (zeroChart F)) (complexTwistedTop b X 0 V) A)).trans ?_
  rw [add_mul, add_comm]; refine add_le_add ?_ (hB.twistSource ζ hζ A p y θ' hθ')
  simpa only [complexTwistedTop_zero, ← Complex.abs_re_eq_norm.mpr hr.2, hfv] using hT.source_le A p y θ' hθ'
private theorem stableVariations_of_bounds (hE : ReferenceFormWeightedEstimate a θ δ Ca S V)
    {Ca' r r' : ℝ} (hB : TwistedTotalBounds a θ δ Ca' c C s S V b X) (hC : 0 ≤ C) (hr : 0 < r) (hr'r : r' ≤ r)
    (hrc : r ≤ c) (hκ : 4 * Ca * (C * (3 * r)) ≤ 1) : StableVariations a θ δ (4 * Ca) r r' S V b X := by
  intro φ θ' p hθ' hφ ζ W W' β hζ hβ h1 h2 h3 h4 hW hW' hf; let D := complexChartSub W W'
  let N := complexWeightedNorm S (referenceFieldChain S V) D (classWeight F φ θ' p)
  let Kf := C * (3 * r)
  have hN0 : 0 ≤ N := add_nonneg (weightedNorm_nonneg _ _ _ _) (weightedNorm_nonneg _ _ _ _)
  have hbound (A : ChainChart F) (hA : InGaugeSlice S V (referenceFieldChain S V 0) A.fine) :
      ‖complexReferenceSecondDeriv a S (referenceFieldChain S V) V D A‖ ≤
        (β + Kf * N) * weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p)) := by
    have l1 := hB.lipschitz W W' ζ (hW.trans hrc) (hW'.trans hrc) (hζ.le.trans (hr'r.trans hrc)) φ θ' p hθ' hφ A
    rw [add_mul, add_comm]
    refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ (hf A hA)); rw [norm_sub_rev]
    refine l1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN0) (weightedNorm_nonneg _ _ _ _))
    exact mul_le_mul_of_nonneg_left (by linarith only [hW, hW', hζ, hr'r]) hC
  have hsl (U U' : ChainChart F) (hU : InGaugeSlice S V (referenceFieldChain S V 0) U.fine)
      (hU' : InGaugeSlice S V (referenceFieldChain S V 0) U'.fine) :
      InGaugeSlice S V (referenceFieldChain S V 0) (chartMove U U' (-1)).fine := by
    change ofChart U + (-1 : ℝ) • ofChart U' ∈ gaugeSliceSubmodule S V (referenceFieldChain S V 0)
    exact Submodule.add_mem _ (mem_gaugeSliceSubmodule.2 hU) (Submodule.smul_mem _ _ (mem_gaugeSliceSubmodule.2 hU'))
  have hre := hE φ p θ' hθ' hφ D.re (β + Kf * N) (by positivity) (hsl _ _ h1 h3) (fun A hA => by
      simpa [complexReferenceSecondDeriv] using (Complex.abs_re_le_norm _).trans (hbound A hA))
  have him := hE φ p θ' hθ' hφ D.im (β + Kf * N) (by positivity) (hsl _ _ h2 h4) (fun A hA => by
      simpa [complexReferenceSecondDeriv] using (Complex.abs_im_le_norm _).trans (hbound A hA))
  have hsum : N ≤ 2 * Ca * (β + Kf * N) := (add_le_add hre him).trans_eq (by ring)
  change 4 * Ca * Kf ≤ 1 at hκ
  change N ≤ 4 * Ca * β; linarith only [hsum, mul_le_mul_of_nonneg_right hκ hN0]
theorem exists_isComplexCriticalFamily (hZ : HolomorphicZeroOfCoerciveFamilyProperty) (hL : Odd F.blockSide)
    {Ca₄ r r' : ℝ} (hδ : 0 < δ) (hCa₄ : 0 < Ca₄) (hCt : 0 ≤ Ct) (hCa : 0 ≤ Ca) (hC : 0 ≤ C)
    (hs : 0 < s) (hr : 0 < r) (hr' : 0 < r') (hr'r : r' ≤ r) (hrc : r ≤ c)
    (hE : ReferenceFormWeightedEstimate a θ δ Ca₄ S V) (hT : ActionTaylorBounds a θ δ Ct cT CT s S V)
    (hB : TwistedTotalBounds a θ δ Ca c C s S V b X)
    (hs1' : 16 * Ca₄ * C * r ≤ 1) (hs2 : 16 * Ca₄ * Ct * s ≤ r) (hs3 : 16 * Ca₄ * Ca * r' ≤ r) :
    ∃ Wf : (Fin k → ℂ) → ComplexChainChart F, IsComplexCriticalFamily a θ δ (4 * Ca₄) r r' S V b X Wf := by
  have hc0 : 0 ≤ c := hr.le.trans hrc
  obtain ⟨m, e, he, hspan, hind⟩ :=
    exists_finite_spanning_family (gaugeSliceSubmodule S V (referenceFieldChain S V 0)) (bondValues S)
  have hlin (x) : realCombination e x ∈ gaugeSliceSubmodule S V (referenceFieldChain S V 0) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)
  have hrep (A : ChainChart F) (hA : InGaugeSlice S V (referenceFieldChain S V 0) A.fine) :
      ∃ α : Fin m → ℝ, ChartEqOnBonds S A (toChart (realCombination e α)) :=
    match hspan (ofChart A) (mem_gaugeSliceSubmodule.2 hA) with | ⟨α, hα⟩ => ⟨α, (bondValues_eq_iff S _ _).1 hα⟩
  let Y := spanSeminorm S hL.pos e (referenceFieldChain S V) δ hδ.le
  have hYdef (x : Fin m → ℝ)
      (h0 : supWeightedNorm S δ (referenceFieldChain S V) (toChart (realCombination e x)) = 0) : x = 0 := by
    apply hind
    have h1 : weightedNorm S (referenceFieldChain S V) (toChart (realCombination e x)) (decayWeights F δ 0 0 0) = 0 :=
      le_antisymm ((weightedNorm_decay_le_supWeightedNorm S δ hδ.le _ _ 0).trans h0.le) (weightedNorm_nonneg _ _ _ _)
    have h2 := chartEq_zero_of_weightedNorm_eq_zero S hL _ _ _ (fun j x => decayWeights_pos hL.pos δ 0 0 0 j x) h1
    exact (bondValues_eq_iff S (realCombination e x) 0).2 h2
  let Q (y : F.Cell) (x : Fin m → ℝ) := weightedNorm S (referenceFieldChain S V) (toChart (realCombination e x))
    (invertedWeights (decayWeights F δ 0 0 y))
  have hYc (t : Fin m → ℂ) : complexSupWeightedNorm S δ (referenceFieldChain S V)
    (complexSpan (fun i => toChart (e i)) t) = complexifiedSeminorm Y t := by
    rw [complexSpan_eq]; rfl
  set Ω : Set (Fin k → ℂ) := {ζ | ∑ l, ‖ζ l‖ < r'} with hΩd
  have hΩ : IsOpen Ω := isOpen_lt (by fun_prop) continuous_const
  have hζc : ∀ ζ ∈ Ω, ∑ l, ‖ζ l‖ ≤ c := fun ζ hζ => (le_of_lt hζ).trans (hr'r.trans hrc)
  have hco (x : Fin m → ℝ) (β : ℝ) (hβ : 0 ≤ β)
      (hb : ∀ y α, |x ⬝ᵥ (secondDerivMatrix a S V e *ᵥ α)| ≤ β * Q y α) : Y x ≤ Ca₄ * β := by
    refine supWeightedNorm_le S δ _ (toChart (realCombination e x)) _ fun y => ?_
    refine hE (fun z => -δ * (cellSupDist z y : ℝ)) 0 0 (Or.inr (Or.inl rfl))
      (fun z z' => ComplexFamilies.abs_neg_mul_cellSupDist_sub_le δ hδ.le y z z') (toChart (realCombination e x))
      β hβ (mem_gaugeSliceSubmodule.1 (hlin x)) fun A hA => ?_
    obtain ⟨α, hα⟩ := hrep A hA; obtain ⟨H, hH⟩ := hT.hessian
    rw [hH, chartValues_congr hα, ← hH, weightedNorm_congr S _ A _ _ hα, ← dotProduct_secondDerivMatrix_mulVec hT]
    exact hb y α
  have han (ζ) (hζ : ζ ∈ Ω) (t) (ht : complexifiedSeminorm Y t ≤ r) : AnalyticAt ℂ (spanTotal a S V e b X) (t, ζ) := by
    exact hB.analytic m _ t ζ (by rw [hYc]; exact ht.trans hrc) (hζc ζ hζ)
  have hεr : 8 * Ca₄ * (Ct * s + Ca * r') ≤ r := by linarith only [hs2, hs3]
  have hκ : 4 * Ca₄ * (C * (3 * r)) ≤ 1 := by linarith only [hs1']
  have hsrc (ζ) (hζ : ζ ∈ Ω) (y : F.Cell) (α : Fin m → ℝ) :
      ‖directionPairing (spanGradient a S V e b X (0, ζ)) α‖ ≤ (Ct * s + Ca * r') * Q y α := by
    have hd := (han ζ hζ 0 (by
      rw [← hYc, complexSpan_zero, ComplexFamilies.complexSupWeightedNorm_realChart,
        CoordinateSeminorms.supWeightedNorm_zeroChart]
      exact hr.le)).differentiableAt
    rw [← complexFirstVariation_complexSpan_eq_pairing hd, complexSpan_zero]
    refine (norm_complexFirstVariation_zero_le hT hB hc0 ζ (hζc ζ hζ)
      (toChart (realCombination e α)) 0 y 0 (Or.inr rfl)).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_of_lt hζ) hCa))
      (weightedNorm_nonneg _ _ _ _)
  have hlip (ζ) (hζ : ζ ∈ Ω) (t t') (ht : complexifiedSeminorm Y t ≤ r)
    (ht' : complexifiedSeminorm Y t' ≤ r) (y : F.Cell) (α : Fin m → ℝ) : ‖directionPairing
    (spanGradient a S V e b X (t, ζ) - spanGradient a S V e b X (t', ζ)) α - matrixFormPairing
    (secondDerivMatrix a S V e) (t - t') α‖ ≤ C * (3 * r) * complexifiedSeminorm Y (t - t') * Q y α := by
    have hd := (han ζ hζ t ht).differentiableAt
    have hd' := (han ζ hζ t' ht').differentiableAt
    rw [directionPairing_sub, ← complexFirstVariation_complexSpan_eq_pairing hd,
      ← complexFirstVariation_complexSpan_eq_pairing hd', matrixFormPairing_secondDerivMatrix_eq hT,
      ← hYc (t - t'), ← complexChartSub_complexSpan]
    refine (hB.lipschitz (complexSpan (fun i => toChart (e i)) t) (complexSpan (fun i => toChart (e i)) t') ζ
      (by rw [hYc]; exact ht.trans hrc) (by rw [hYc]; exact ht'.trans hrc) (hζc ζ hζ)
      (fun z => -δ * (cellSupDist z y : ℝ)) 0 0 (Or.inr (Or.inl rfl))
      (fun z z' => ComplexFamilies.abs_neg_mul_cellSupDist_sub_le δ hδ.le y z z') _).trans ?_
    rw [hYc, hYc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ ?_ (by positivity)) (weightedNorm_nonneg _ _ _ _)
    · exact mul_le_mul_of_nonneg_left (by linarith only [ht, ht', (show ∑ l, ‖ζ l‖ < r' from hζ), hr'r]) hC
    · exact add_le_add (weightedNorm_decay_le_supWeightedNorm S δ hδ.le _ _ y)
        (weightedNorm_decay_le_supWeightedNorm S δ hδ.le _ _ y)
    · exact add_nonneg (weightedNorm_nonneg _ _ _ _) (weightedNorm_nonneg _ _ _ _)
  obtain ⟨w, hw⟩ := hZ m k F.Cell Q Y (secondDerivMatrix a S V e)
    (spanGradient a S V e b X) Ω Ca₄ (C * (3 * r)) (Ct * s + Ca * r') r hYdef
    hCa₄ (by positivity) (by positivity) hr hΩ hco
    (fun ζ hζ t ht => analyticAt_spanGradient (han ζ hζ t ht)) hεr hκ hsrc hlip
  refine ⟨fun ζ => complexSpan (fun i => toChart (e i)) (w ζ), ?_⟩
  exact {
    mem_slice := fun ζ _ => by
      rw [complexSpan_eq]; exact ⟨mem_gaugeSliceSubmodule.1 (hlin _), mem_gaugeSliceSubmodule.1 (hlin _)⟩
    small := fun ζ hζ => by simpa only [hYc] using (hw ζ hζ).2.2.1
    critical := fun ζ hζ A hA => by
      obtain ⟨α, hα⟩ := hrep A hA; have hd := (han ζ hζ (w ζ) (hw ζ hζ).2.2.1).differentiableAt
      rw [complexFirstVariation_congr_direction hL _ _ _ hα, complexFirstVariation_complexSpan_eq_pairing hd,
        (hw ζ hζ).2.1]
      simp [directionPairing]
    analytic := fun ζ hζ ℓ => by
      have hwa := (hw ζ hζ).1
      have e' : (fun ζ' => (ℓ (chartValues S (complexSpan (fun i => toChart (e i)) (w ζ')).re) : ℂ) +
          Complex.I * (ℓ (chartValues S (complexSpan (fun i => toChart (e i)) (w ζ')).im) : ℂ)) =
          fun ζ' => ∑ i, w ζ' i * ((ℓ (chartValues S (toChart (e i))) : ℝ) : ℂ) := funext fun ζ' => by
        rw [complexSpan_eq]; simp only [chartValues_realCombination, map_sum, map_smul, smul_eq_mul]
        exact (sum_mul_real_eq (w ζ') (fun i => ℓ (chartValues S (toChart (e i))))).symm
      rw [e']; exact Finset.analyticAt_fun_sum _ fun i _ => ((analyticAt_pi_iff.1 hwa) i).mul analyticAt_const
    real := fun ζ hζ => by
      have hζΩ : (fun l => (ζ l : ℂ)) ∈ Ω := show ∑ l, ‖((ζ l : ℝ) : ℂ)‖ < r' by
        simpa [Complex.norm_real] using hζ
      have him := (hw _ hζΩ).2.2.2 (by
        intro t ht htr; funext j; have hd := (han _ hζΩ t htr).differentiableAt
        have e1 := complexFirstVariation_complexSpan_eq_pairing hd (Pi.single j 1)
        rw [complexSpan_eq, ht, map_zero (realCombination e)] at e1
        have e2 : directionPairing (spanGradient a S V e b X (t, fun l => (ζ l : ℂ))) (Pi.single j 1) =
            spanGradient a S V e b X (t, fun l => (ζ l : ℂ)) j := by
          simp [directionPairing, Pi.single_apply, apply_ite, ite_mul]
        have hre : Y (realParts t) ≤ c := (le_add_of_nonneg_right (apply_nonneg Y (imagParts t))).trans (htr.trans hrc)
        have e3 := (ComplexFamilies.hasDerivAt_chartAction_of_complexFirstVariation hB ζ
          (hζ.le.trans (hr'r.trans hrc)) (toChart (realCombination e (realParts t)))
          (toChart (realCombination e (Pi.single j 1))) hre).2
        exact (congrArg Complex.im (e1.trans e2)).symm.trans e3)
      rw [complexSpan_eq]; change toChart (realCombination e (imagParts (w fun l => (ζ l : ℂ)))) = zeroChart F
      rw [him, map_zero (realCombination e)]; rfl
    stable := stableVariations_of_bounds hE hB hC hr hr'r hrc hκ }
end Pair
theorem complexCriticalFamiliesStatement_holds (hZ : HolomorphicZeroOfCoerciveFamilyProperty)
    (hT : actionTaylorBoundStatement) (hB : rotatedTopTaylorBoundsStatement) : complexCriticalFamiliesStatement := by
  rintro a θ δ Ca₄ ha hθ hθ8 hδ hδ8 hCa₄ ⟨L₁, hE⟩
  obtain ⟨Ct, L₄, hCt, hT'⟩ := hT a θ δ ha hθ.le hθ8 hδ hδ8
  obtain ⟨Ca, hCa, L₂, hB'⟩ := hB a θ δ ha hθ.le hθ8 hδ hδ8
  refine ⟨Ca, Ct, 4 * Ca₄, hCa, hCt, by positivity, max (max L₁ L₂) L₄, fun L hL hLge => ?_⟩
  obtain ⟨⟨hL1, hL2⟩, hL4⟩ := (max_le_iff.mp hLge).imp max_le_iff.mp id
  obtain ⟨cE, hcE, hE'⟩ := hE L hL hL1; obtain ⟨cT, CT, hcT, hCT, hTL⟩ := hT' L hL hL4
  obtain ⟨cB, CB, hcB, hCB, hBL⟩ := hB' L hL hL2
  set c₀ : ℝ := min cB (1 / (16 * Ca₄ * CB)) with hc₀; have hc₀0 : 0 < c₀ := lt_min hcB (by positivity)
  refine ⟨c₀, cB, cT, CB, CT, hc₀0, hCB, hCT, fun r hr hrc => ?_⟩
  obtain ⟨hrB, hr16⟩ := le_min_iff.mp hrc
  set r' : ℝ := min r (r / (16 * Ca₄ * Ca)) with hr'd; have hr'0 : 0 < r' := lt_min hr (by positivity)
  set s₀ : ℝ := min (min cE cT) (min cB (r / (16 * Ca₄ * Ct))) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (lt_min hcE hcT) (lt_min hcB (by positivity))
  refine ⟨r', s₀, hr'0, min_le_left _ _, hs₀0, hrB, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsle hcold
  obtain ⟨⟨hsE, hsT⟩, ⟨hsB, hsr⟩⟩ := (le_min_iff.mp hsle).imp le_min_iff.mp le_min_iff.mp
  have hTp := hTL F m S hFL hamb hm hreg s V hs hsT hcold; refine ⟨hTp, fun k b X hX => ?_⟩
  have hBp := hBL F m S hFL hamb hm hreg s V hs hsB hcold k b X hX; refine ⟨hBp, ?_⟩
  refine exists_isComplexCriticalFamily (c := cB) hZ (hFL ▸ hL) hδ hCa₄ hCt.le hCa.le hCB.le hs hr hr'0
    (min_le_left _ _) hrB (hE' F m S hFL hamb hm hreg s V hs hsE hcold) hTp hBp ?_ ?_ ?_
  · exact (le_div_iff₀' (by positivity : 0 < 16 * Ca₄ * CB)).mp hr16
  · exact (le_div_iff₀' (by positivity : 0 < 16 * Ca₄ * Ct)).mp hsr
  · exact (le_div_iff₀' (by positivity : 0 < 16 * Ca₄ * Ca)).mp (show r' ≤ r / (16 * Ca₄ * Ca) from min_le_right _ _)
end YangMills.Construction.ComplexCriticalFamilies

namespace YangMills.Construction.Analytic
open Matrix
variable {m : ℕ}
def complexCoordSeminorm (Y : Seminorm ℝ (Fin m → ℝ)) : Seminorm ℝ (Fin m → ℂ) :=
  let lift (f : ℂ →ₗ[ℝ] ℝ) : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun i => f.comp (LinearMap.proj i)
  Y.comp (lift Complex.reLm) + Y.comp (lift Complex.imLm)
theorem matrixFormPairing_sub (M : Matrix (Fin m) (Fin m) ℝ) (D D' : Fin m → ℂ) (α : Fin m → ℝ) :
    matrixFormPairing M (D - D') α = matrixFormPairing M D α - matrixFormPairing M D' α := by
  simp only [matrixFormPairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem matrixFormPairing_eq_directionPairing_vecMul (M : Matrix (Fin m) (Fin m) ℝ) (D : Fin m → ℂ)
    (α : Fin m → ℝ) : matrixFormPairing M D α = directionPairing (D ᵥ* M.map (fun x : ℝ => (x : ℂ))) α := by
  change D ⬝ᵥ (Complex.ofRealHom ∘ (M *ᵥ α)) = (Complex.ofRealHom ∘ α) ⬝ᵥ (D ᵥ* M.map Complex.ofRealHom)
  rw [show Complex.ofRealHom ∘ (M *ᵥ α) = M.map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ α) from
    funext (RingHom.map_mulVec Complex.ofRealHom M α), Matrix.dotProduct_mulVec, dotProduct_comm]
theorem holomorphicZeroOfCoerciveFamily_of_fixedPoint (hF : HolomorphicFixedPointProperty) :
    HolomorphicZeroOfCoerciveFamilyProperty := by
  intro m k ι q Y M g Ω Ca K ε r hdef hCa hK hε hr hΩ hco han hεr hκ hsrc hlip
  have hYc (t : Fin m → ℂ) (ht : complexCoordSeminorm Y t = 0) : t = 0 := by
    change Y (realParts t) + Y (imagParts t) = 0 at ht
    obtain ⟨hr, hi⟩ := (add_eq_zero_iff_of_nonneg (apply_nonneg Y (realParts t))
      (apply_nonneg Y (imagParts t))).mp ht
    exact funext fun i => Complex.ext (congrFun (hdef _ hr) i) (congrFun (hdef _ hi) i)
  have hn (t : Fin m → ℂ) : 0 ≤ complexifiedSeminorm Y t := apply_nonneg (complexCoordSeminorm Y) t
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    obtain ⟨v, hv, hvM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hv (hdef v (le_antisymm ?_ (apply_nonneg Y v)))
    simpa using hco v 0 le_rfl (fun _ α => by rw [Matrix.dotProduct_mulVec, hvM]; simp)
  set Mc : Matrix (Fin m) (Fin m) ℂ := M.map (fun x : ℝ => (x : ℂ)) with hMc
  set N : Matrix (Fin m) (Fin m) ℂ := (M⁻¹).map (fun x : ℝ => (x : ℂ)) with hN
  have hNM : N * Mc = 1 := by
    have h := congrArg (fun Q : Matrix (Fin m) (Fin m) ℝ => Complex.ofRealHom.mapMatrix Q)
      (Matrix.nonsing_inv_mul M hdet)
    rwa [map_mul, map_one] at h
  set Lm : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := LinearMap.toContinuousLinearMap (Matrix.vecMulLinear N) with hLm
  have hLa (v) : Lm v = v ᵥ* N := rfl
  set Φ : (Fin m → ℂ) × (Fin k → ℂ) → (Fin m → ℂ) := fun q => q.1 - Lm (g q) with hΦ
  have hback (v) (α) : matrixFormPairing M (Lm v) α = directionPairing v α := by
    rw [matrixFormPairing_eq_directionPairing_vecMul, hLa, Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one]
  have hdiff (ζ) (t) (t') (α) : matrixFormPairing M (Φ (t, ζ) - Φ (t', ζ)) α =
      matrixFormPairing M (t - t') α - directionPairing (g (t, ζ) - g (t', ζ)) α := by
    suffices e : Φ (t, ζ) - Φ (t', ζ) = (t - t') - Lm (g (t, ζ) - g (t', ζ)) by rw [e, matrixFormPairing_sub, hback]
    · simp only [hΦ, map_sub]; abel
  have hcoC (D : Fin m → ℂ) (β : ℝ) (hβ : 0 ≤ β) (hb : ∀ i α, ‖matrixFormPairing M D α‖ ≤ β * q i α) :
      complexifiedSeminorm Y D ≤ 2 * Ca * β := by
    rw [complexifiedSeminorm, two_mul, add_mul]
    refine add_le_add (hco _ β hβ fun i α => ?_) (hco _ β hβ fun i α => ?_)
    · simpa [matrixFormPairing, ComplexCriticalFamilies.sum_mul_real_eq] using
        (Complex.abs_re_le_norm (matrixFormPairing M D α)).trans (hb i α)
    · simpa [matrixFormPairing, ComplexCriticalFamilies.sum_mul_real_eq] using
        (Complex.abs_im_le_norm (matrixFormPairing M D α)).trans (hb i α)
  have hsrcΦ (ζ) (hζ : ζ ∈ Ω) : complexifiedSeminorm Y (Φ (0, ζ)) ≤ 2 * Ca * ε := by
    refine hcoC _ _ hε fun i α => ?_
    rw [hΦ, matrixFormPairing_sub, hback]; simpa [matrixFormPairing] using hsrc ζ hζ i α
  have hcontr (ζ) (hζ : ζ ∈ Ω) (t) (t') (ht : complexifiedSeminorm Y t ≤ r) (ht' : complexifiedSeminorm Y t' ≤ r) :
      complexifiedSeminorm Y (Φ (t, ζ) - Φ (t', ζ)) ≤ (1 / 2) * complexifiedSeminorm Y (t - t') := by
    refine le_trans (hcoC _ _ (mul_nonneg hK (hn (t - t'))) (@fun i α => ?_)) ?_
    · simpa only [hdiff, norm_sub_rev] using hlip ζ hζ t t' ht ht' i α
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith only [hκ]) (hn _)
  obtain ⟨w, hw⟩ := hF m k (complexCoordSeminorm Y) Φ Ω r hr hΩ hYc
    (fun ζ hζ t ht => analyticAt_fst.sub ((Lm.analyticAt _).comp (han ζ hζ t ht)))
    (fun ζ hζ => (hsrcΦ ζ hζ).trans (by linarith only [hεr]))
    hcontr
  refine ⟨w, fun ζ hζ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hw ζ hζ; refine ⟨h1, ?_, h3, fun hreal => ?_⟩
  · have e : Lm (g (w ζ, ζ)) = 0 := sub_eq_self.mp (show w ζ - Lm (g (w ζ, ζ)) = w ζ from h2)
    have e2 : (g (w ζ, ζ) ᵥ* N) ᵥ* Mc = g (w ζ, ζ) := by rw [Matrix.vecMul_vecMul, hNM, Matrix.vecMul_one]
    rw [← e2, ← hLa, e]; simp
  · have hmem := h4 {t | imagParts t = 0} (isClosed_eq (continuous_pi fun i =>
      Complex.continuous_im.comp (continuous_apply i)) continuous_const) (by
        funext i; simp [imagParts]) (by
        intro t ht htr; change imagParts t = 0 at ht
        have hi (i) : (g (t, ζ) i).im = 0 := congrFun (hreal t ht htr) i
        show imagParts (t - Lm (g (t, ζ))) = 0; funext j
        simpa [imagParts, hLa, Matrix.vecMul, dotProduct, hN, Complex.im_sum, Complex.mul_im, hi] using
          congrFun ht j)
    exact hmem
end YangMills.Construction.Analytic

namespace YangMills.Construction.BlockAverages
open scoped Matrix.Norms.L2Operator
variable {j : ℕ}
theorem norm_sum_lowerBonds_le (hodd : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell)
    (f g : (j : ℕ) → F.Site (j + 1) × Fin 4 → ℂ) (hf : ∀ j c, ‖f j c‖ ≤ ‖g j c‖) : ‖∑ j ∈ Finset.range (F.top - 1),
    ∑ c ∈ bondsOver S {z} (j + 1), f j c‖ ≤ ∑ x ∈ ComplexCells.lowerBonds (cellBall S z 1), ‖g x.1 x.2‖ := by
  rw [ComplexCells.lowerBonds, Finset.sum_sigma]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : j + 1 ≤ F.top := by have := Finset.mem_range.1 hj; omega
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => hf j c).trans ?_)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hb => BlockLines.mem_innerBonds_cellBall_of_mem_bondsOver hodd S z hj' hb) fun _ _ _ => norm_nonneg _

namespace GaugeDiffNearCell
open CoordinateSeminorms CoordinateCutoffs CellDistances
theorem cellBondNorm_four_one_eq (S : Finset F.Cell) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (z : F.Cell) :
    cellBondNorm 4 S (fun _ => 1) f z = Real.sqrt (Real.sqrt (∑ b ∈ bondsOver S {z} 0, ‖f b.1 b.2‖ ^ 4)) := by
  simpa [cellBondNorm, LevelRecursion.finsetLpNorm, Real.rpow_ofNat] using
    LevelRecursion.finsetLpNorm_four_eq_sqrt_sqrt (bondsOver S {z} 0) (fun b => ‖f b.1 b.2‖)
end GaugeDiffNearCell
open GaugeDiffNearCell CoordinateSeminorms CoordinateCutoffs in
theorem gaugeMapDifferenceNearCellStatement_of (hG : gaugeMapCurlBoundStatement)
    (hTop : linearPartLocalBoundStatement) : gaugeMapDifferenceNearCellStatement := by
  obtain ⟨⟨c, C, L1, hc, hC, hG'⟩, ⟨C₅, hC₅, hTop'⟩⟩ := hG, hTop
  refine ⟨min c 1, C * (45 ^ 4 * (1 + 2 * C₅)) + C * 45 ^ 4 + 1, max L1 5, lt_min hc one_pos, by positivity, ?_⟩
  intro F m S hodd hL hamb hm hreg s V hs hsle hcold u M hM hlocal z₀ hz₀
  obtain ⟨⟨hL1, hL5⟩, ⟨hsc, hs1⟩⟩ := max_le_iff.mp hL, le_min_iff.mp hsle
  have hmain := hG' F m S hodd hL1 hamb hm hreg s V hs hsc hcold u (fun _ => 0) 0 0 0
    (by norm_num) (by norm_num) (by simp) z₀ hz₀
  rw [CoordinateSeminorms.classWeight_zero] at hmain; simp only [oneSiteWeights] at hmain
  have hsum {f : F.Cell → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ z ∈ S, f z ≤ K) : ∑ z ∈ cellBall S z₀ 22, f z ≤ 45 ^ 4 * K :=
    BlockLines.sum_cellBall_le (by norm_num) hK (fun z hz => h z (Finset.mem_filter.mp hz).1)
  have hsq (z) (hz : z ∈ S) := localNormSq_mono_cells S (B := {z}) (B' := cellBall S z 3)
    (BlockWeights.singleton_subset_cellBall hz) (referenceFieldChain S V) (baseOnlyChart u) (constOneWeights F)
  have hfour (z) (hz : z ∈ S) : cellBondNorm 4 S (fun _ => 1) (fun x i => u x i) z ≤ M := by
    rw [cellBondNorm_four_one_eq]
    have h := (ChartNorms.sqrt_sum_pow_four_le_localNormSq _ _ _ _ _).trans (hsq z hz)
    simp only [constOneWeights, one_mul, baseOnlyChart] at h; exact (Real.sqrt_le_sqrt h).trans (hlocal z hz)
  have hA : ∑ z ∈ cellBall S z₀ 22, (cellPlaquetteNorm 2 S (fun _ => 1)
    (linearizedCurl (referenceFieldChain S V 0) u) z + cellTopNorm S (fun _ => 1)
    (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) z) ≤ 45 ^ 4 * (M + 2 * (C₅ * M)) := by
    refine hsum (by positivity) fun z hz => add_le_add ?_ ?_
    · have h := (ChartNorms.sum_curl_sq_le_localNormSq _ _ _ _ _).trans (hsq z hz)
      simp only [constOneWeights, one_mul, baseOnlyChart] at h
      simp only [cellPlaquetteNorm, one_mul, Real.rpow_two, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_sqrt h).trans (hlocal z hz)
    · simp only [cellTopNorm, one_mul, ← LevelRecursion.finsetLpNorm_two_eq_sqrt]
      refine LevelRecursion.finsetLpNorm_le_of_card (by decide) _ _ (by norm_num) (by positivity) ?_ ?_
      · simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using
          (show ((bondsOver S {z} F.top).card : ℝ) ≤ 4 by simpa using BlockLines.card_bondsOver_le hodd S {z} F.top)
      · intro b hb; obtain ⟨hin, hcell⟩ := mem_bondsOver.1 hb
        have hbd := hTop' F S (referenceFieldChain S V) hodd hL5 hamb (baseOnlyChart u) b hin
        rw [Finset.mem_singleton.1 hcell] at hbd
        rw [abs_norm]; exact hbd.trans (mul_le_mul_of_nonneg_left (hlocal z hz) hC₅.le)
  have hbond2 : 0 ≤ cellBondNorm 2 S (fun x => 1 / scaleRadius F 0 0 x) (formPlusGaugeDiff S V u) z₀ :=
    Real.rpow_nonneg (Finset.sum_nonneg fun b _ => Real.rpow_nonneg
      (mul_nonneg (by positivity [WeightedAverages.Chains.scaleRadius_pos hodd.pos 0 0 b.1]) (norm_nonneg _)) _) _
  have hD : cellBondNorm 4 S (fun _ => 1) (formPlusGaugeDiff S V u) z₀ ≤
      C * (45 ^ 4 * (M + 2 * (C₅ * M))) + C * 1 * (45 ^ 4 * M) := by
    refine (le_add_of_nonneg_right hbond2).trans (hmain.trans (add_le_add (mul_le_mul_of_nonneg_left hA hC.le) ?_))
    exact mul_le_mul_of_nonneg_left (hsum hM hfour) (by positivity : 0 ≤ C * s) |>.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hC.le) (by positivity))
  have hu := hfour z₀ hz₀; rw [cellBondNorm_four_one_eq] at hD hu
  refine le_trans ?_ ((add_le_add hD hu).trans (le_of_eq (by ring)))
  refine sqrt_sqrt_sum_pow_four_le_add _ _ _ _ (fun _ _ => norm_nonneg _) fun b _ => ?_
  simpa only [formPlusGaugeDiff, add_sub_cancel_left] using
    norm_sub_le (formPlusGaugeDiff S V u b.1 b.2) (u b.1 b.2 : ℍ[ℝ])
end YangMills.Construction.BlockAverages
end
