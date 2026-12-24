import YangMills.Minimizers.Chains.EvaluationsOfAChain
import YangMills.Minimizers.Chains.WeightsUpTheLevels
noncomputable section
open scoped Quaternion Classical

namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def chartZero (F : BlockFrame) : ChainChart F := ⟨fun _ _ => 0, fun _ _ _ => 0⟩
def chartFirstVariation (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (U A : ChainChart F) : ℝ := deriv (fun τ : ℝ => chartAction a S R (chartMove U A τ) V) 0
def IsExpPowerPair (F : BlockFrame) (θ δ : ℝ) (φ : F.Cell → ℝ) (θ' : ℝ) : Prop :=
  (θ' = θ ∨ θ' = 0 ∨ θ' = -θ) ∧ ∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y'
structure ActionTaylorBounds (a θ δ Ca c C s : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) : Prop where
  regular : ∀ W : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) W ≤ c →
    ChartIsRegular S (referenceFieldChain S V) W
  hessian : ∃ H : ChartCoordinates.ChartValues S →L[ℝ] ChartCoordinates.ChartValues S →L[ℝ] ℝ,
    ∀ U A : ChainChart F, referenceSecondDeriv a S (referenceFieldChain S V) V U A =
      H (ChartCoordinates.chartValues S U) (ChartCoordinates.chartValues S A)
  hessian_le : ∀ (φ : F.Cell → ℝ) (θ' : ℝ) (p : F.Site 0), IsExpPowerPair F θ δ φ θ' →
    ∀ U A : ChainChart F, |referenceSecondDeriv a S (referenceFieldChain S V) V U A| ≤
      C * weightedNorm S (referenceFieldChain S V) U (classWeight F φ θ' p) *
        weightedNorm S (referenceFieldChain S V) A (invertedWeights (classWeight F φ θ' p))
  source_le : ∀ (A : ChainChart F) (p : F.Site 0) (y0 : F.Cell) (θ' : ℝ), θ' = θ ∨ θ' = 0 →
    |chartFirstVariation a S (referenceFieldChain S V) V (chartZero F) A| ≤
      Ca * s * weightedNorm S (referenceFieldChain S V) A (invertedWeights (decayWeights F δ θ' p y0))
  second_deriv_le : ∀ U A : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) U ≤ c →
    |deriv (deriv fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove U A τ) V) 0 -
        quadraticFormNormSq a S (referenceFieldChain S V) A (oneSiteWeights F)| ≤
      C * (s + supWeightedNorm S δ (referenceFieldChain S V) U) *
        weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2
def actionTaylorBoundStatement : Prop := ∀ a θ δ : ℝ, 0 < a → 0 ≤ θ → θ ≤ 1 / 8 →
    0 < δ → δ ≤ 1 / 8 → ∃ (Ca : ℝ) (L₀ : ℕ), 0 < Ca ∧ ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    OnColdTopFields L c fun F m S s V => ActionTaylorBounds a θ δ Ca c C s S V

def topMeanVelocityStatement : Prop := ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ CL : ℝ, 0 < CL → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      OnColdTopFields L c fun F m S s V =>
        ∀ (U : ChainChart F) (θ : ℝ), supWeightedNorm S δ (referenceFieldChain S V) U ≤ c →
          TwistedTops.HasTopLocalBounds θ CL s S V V U → (∀ b ∈ innerBonds S F.top,
              |(gaugedBondAverage (referenceFieldChain S V) U F.depth b * (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1).re| ≤
                C * (s + supWeightedNorm S δ (referenceFieldChain S V) U)) ∧
          ∀ A : ChainChart F, ∑ b ∈ innerBonds S F.top,
                ‖deriv (fun τ : ℝ => gaugedBondAverage (referenceFieldChain S V) (chartMove U A τ) F.depth b) 0 *
                    (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) -
                  linearPart (referenceFieldChain S V) A F.top b.1 b.2‖ ^ 2 ≤
              (C * (s + supWeightedNorm S δ (referenceFieldChain S V) U)) ^ 2 *
                weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2

def rotatedTopActionStatement : Prop := ∀ a δ : ℝ, 0 < a → 0 < δ → δ ≤ 1 / 8 → ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ CL : ℝ, 0 < CL → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      OnColdTopFields L c fun F m S s V =>
        ∀ U : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) U ≤ c →
          ChartIsRegular S (referenceFieldChain S V) U ∧ ∀ θ, TwistedTops.HasTopLocalBounds θ CL s S V V U →
            ∀ v : F.Site F.top → Fin 4 → imaginaryQuaternions, (∀ A : ChainChart F,
                |deriv (deriv fun τ : ℝ => chartAction a S (referenceFieldChain S V) (chartMove U A τ)
                    (rotatedField (fun y i => τ • v y i) V)) 0 -
                    rotatedTopQuadraticForm a S (referenceFieldChain S V) A v| ≤
                  C * (s + supWeightedNorm S δ (referenceFieldChain S V) U) *
                    (weightedNorm S (referenceFieldChain S V) A (oneSiteWeights F) ^ 2 +
                      ∑ b ∈ innerBonds S F.top, ‖v b.1 b.2‖ ^ 2)) ∧
              |deriv (fun τ : ℝ => chartAction a S (referenceFieldChain S V) U
                  (rotatedField (fun y i => τ • v y i) V)) 0| ≤
                a * CL * s * ∑ c ∈ innerBonds S F.top, ‖v c.1 c.2‖
end YangMills.Construction.BlockAverages

variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
namespace SplitCriticalPointBounds
theorem exists_blockSide_large {K A θ : ℝ} (hK : 0 < K) (hA : 0 < A) (hθ : 0 < θ) :
    ∃ L₂ : ℕ, ∀ L : ℕ, L₂ ≤ L → 1 ≤ L ∧ K / (L : ℝ) ^ 2 ≤ 1 / 32 ∧ A * (1 / (L : ℝ)) ^ θ ≤ 1 / 32 := by
  refine ⟨⌈max 1 (max (32 * K) ((32 * A) ^ (1 / θ)))⌉₊, fun L hL => ?_⟩
  have h1 : max 1 (max (32 * K) ((32 * A) ^ (1 / θ))) ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  obtain ⟨h2, ⟨h3, h4⟩⟩ := (max_le_iff.mp h1).imp id max_le_iff.mp
  have hLr : (0 : ℝ) < L := by linarith
  refine ⟨by exact_mod_cast h2, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  · have h5 : (32 * A) ≤ (L : ℝ) ^ θ := by
      have := Real.rpow_le_rpow (by positivity) h4 hθ.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one] at this
    rw [Real.div_rpow (by norm_num) hLr.le, Real.one_rpow, mul_one_div, div_le_iff₀ (by positivity)]; linarith
end SplitCriticalPointBounds
theorem WeightedChartBound.sup_le {F : BlockFrame} {S : Finset F.Cell}
    {U : ChainChart F} {R : F.FieldChain} {θ δ B : ℝ} (h : WeightedChartBound S R U δ θ B) :
    supWeightedNorm S δ R U ≤ B := CoordinateSeminorms.supWeightedNorm_le _ _ _ _ _ fun y => h 0 y 0 (Or.inr rfl)
theorem WeightedChartBound.local_le {F : BlockFrame} {S : Finset F.Cell}
    {U : ChainChart F} {R : F.FieldChain} {θ δ Ca s : ℝ} (h : WeightedChartBound S R U δ θ (Ca * s))
    (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) {z : F.Cell} (hz : z ∈ S) : localNorm S R U (oneSiteWeights F) z ≤ 2 * Ca * s := by
  rw [mul_assoc]
  exact (CoordinateSeminorms.localNorm_le_twice_supWeightedNorm S R U hδ hδ8 z).trans
    (mul_le_mul_of_nonneg_left (WeightedChartBound.sup_le h) (by norm_num))

def gaugeGeneratorAtLevel (R : F.FieldChain) (U : ChainChart F) (ξ : F.Site 0 → imaginaryQuaternions) :
    (j : ℕ) → F.Site j → ℍ[ℝ]
  | 0 => fun x => ξ x
  | j + 1 => fun y => ‖relativePathAverage (chartField R U j) (R j) y‖⁻¹ • pureComponent
      (((balancingGauge (chartField R U j) (R j) y : UnitQuaternion) : ℍ[ℝ]) *
        ((1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
          ((pathHolonomy (chartField R U j) (refineSite y) (axisPath h π) : UnitQuaternion) : ℍ[ℝ]) *
            gaugeGeneratorAtLevel R U ξ j (refineSite y + siteOfCoords j h) *
            (((pathHolonomy (R j) (refineSite y) (axisPath h π))⁻¹ : UnitQuaternion) : ℍ[ℝ])))
def regularChainGaugeDirectionsStatement : Prop :=
  ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (U : ChainChart F) (W : F.GaugeField F.top), Odd F.blockSide → ChartIsRegular S R U →
    (∀ b ∈ innerBonds S 0, ‖U.fine b.1 b.2‖ ≤ c₀) →
    (∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), ‖U.coarse j b.1 b.2‖ ≤ c₀) →
    ∃ H : (F.Site 0 → imaginaryQuaternions) →ₗ[ℝ] (F.Site 0 → Fin 4 → imaginaryQuaternions),
      (∀ ξ : F.Site 0 → imaginaryQuaternions, (∀ y ∈ S, gaugeGeneratorAtLevel R U ξ F.top y = 0) →
        ∃ A : ChainChart F, A.fine = H ξ ∧ IsStationaryAlong a S R W U A) ∧
      (∀ (ξ : F.Site 0 → imaginaryQuaternions), ∀ b ∈ innerBonds S 0,
        ‖covariantDiff (R 0) (fun x => ξ x) b.1 b.2 + H ξ b.1 b.2‖ ≤
        C₀ * ‖U.fine b.1 b.2‖ * (‖ξ b.1‖ + ‖ξ (b.1 + unitStep 0 b.2)‖))

def smallChartIsRegularStatement : Prop := ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → ∃ c : ℝ,
    0 < c ∧ OnColdTopFields L c fun F m S s V => ∀ U : ChainChart F, supWeightedNorm S δ (referenceFieldChain S V) U ≤
    c → ChartIsRegular S (referenceFieldChain S V) U ∧ ∀ j, j < F.top → ∀ y ∈ sitesOfCells S (j + 1),
    0 < (relativePathAverage (chartField (referenceFieldChain S V) U j) (referenceFieldChain S V j) y).re

def IsChartCurve (S : Finset F.Cell) (C : ℝ → ChainChart F) (U A : ChainChart F) : Prop := ChartEqOnBonds S
    (C 0) U ∧ (∀ b ∈ innerBonds S 0, HasDerivAt (fun τ => (C τ).fine b.1 b.2) (A.fine b.1 b.2) 0) ∧ ∀ j,
    j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), HasDerivAt (fun τ => (C τ).coarse j b.1 b.2) (A.coarse j b.1 b.2) 0
def regularChainFirstVariationStatement : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell)
    (R : F.FieldChain) (U : ChainChart F) (W : F.GaugeField F.top), Odd F.blockSide → ChartIsRegular S R U →
    ∃ D : ChainChart F → ℝ, (∀ A A' : ChainChart F, D (chartSum A A') = D A + D A') ∧ ∀ (C : ℝ → ChainChart F)
    (A : ChainChart F), IsChartCurve S C U A → HasDerivAt (fun τ => chartAction a S R (C τ) W) (D A) 0
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.LowerShare
open BlockAverages
def plaquetteWeight (Y : F.Cell) (p : F.Site 0 × Fin 4 × Fin 4) : ℝ :=
  ∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0
def bondWeight (Y : F.Cell) {j : ℕ} (c : F.Site j × Fin 4) : ℝ :=
  (if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
    (if enclosingCell (c.1 + unitStep j c.2) = Y then (1 / 2 : ℝ) else 0)
def lowerEvaluation (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (Y : F.Cell) (U : ChainChart F) : ℝ :=
  ∑ p ∈ innerPlaquettes S 0, plaquetteWeight Y p *
      (1 - ((plaquetteHolonomy (chartField R U 0) p : UnitQuaternion) : ℍ[ℝ]).re) +
    a * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ innerBonds S (j + 1), bondWeight Y c *
      gaugedBlockFit (chartField R U j) (chartGauge R U (j + 1)) (chartField R U (j + 1)) c
def topRestriction (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) (Y : F.Cell)
    (U : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) : ℝ := a * ∑ c ∈ innerBonds S (F.depth + 1),
    bondWeight Y c * gaugedBlockFit (chartField R U F.depth) (chartGauge R U (F.depth + 1)) (rotatedField v V) c
theorem cellShareInChart_eq_lowerShareInChart_add_topShareInChart (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain)
    (V : F.GaugeField F.top) (Y : F.Cell) (U : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    localCellShare a S R V Y U v = lowerEvaluation a S R Y U + topRestriction a S R V Y U v := by
  unfold localCellShare gaugedCellShare lowerEvaluation topRestriction
  rw [ChartCoordinates.chartChain_of_lt R U _ (Nat.succ_pos F.depth)]
  rw [show F.top - 1 = F.depth by rfl,
    show Finset.range F.top = Finset.range (F.depth + 1) by rfl,
    Finset.sum_range_succ, mul_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg (a * ·) ?_)) (congrArg (a * ·) ?_)
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c _ => ?_
    have h := Finset.mem_range.1 hj
    rw [ChartCoordinates.chartChain_of_lt R U _ (Nat.lt_succ_of_lt h),
      ChartCoordinates.chartChain_of_lt R U _ (Nat.succ_lt_succ h), bondWeight]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [ChartCoordinates.chartChain_of_lt R U _ (Nat.lt_succ_self _), ChartCoordinates.chartChain_top R U _, bondWeight]
end YangMills.Construction.LowerShare
namespace YangMills.Construction.BlockAverages.AgreeingPairShares
open ColdStepAtMirrorFrames.CellEnergyKernels
theorem mem_topBondsMeetingCell_of_bondWeight_ne_zero {S : Finset F.Cell} {Y : F.Cell}
    {b : F.Site (F.depth + 1) × Fin 4} (hS : b ∈ innerBonds S (F.depth + 1))
    (hb : LowerShare.bondWeight Y b ≠ 0) : b ∈ topBondsMeetingCell S Y := by
  refine Finset.mem_filter.2 ⟨hS, ?_⟩; by_contra hcon; push Not at hcon
  apply hb; unfold LowerShare.bondWeight
  rw [if_neg (by rw [PotentialMeans.enclosingCell_self]; exact hcon.1), if_neg (by rw [PotentialMeans.enclosingCell_self]; exact hcon.2)]
  simp
theorem card_topBondsMeetingCell_le (S : Finset F.Cell) (Y : F.Cell) :
    (topBondsMeetingCell S Y).card ≤ 8 := (Finset.card_le_card fun _ hb => mem_bondsAtCell
    ((Finset.mem_filter.1 hb).2.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm))).trans (card_bondsAtCell_le Y)
end YangMills.Construction.BlockAverages.AgreeingPairShares
namespace YangMills.Construction.LowerShare
open BlockAverages
variable {S : Finset F.Cell} {Y : F.Cell} {R : F.FieldChain} {V : F.GaugeField F.top}
theorem topRestriction_eq_sum_topBondsMeetingCell (a : ℝ) (U : ChainChart F) (v : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    topRestriction a S R V Y U v = ∑ b ∈ topBondsMeetingCell S Y, (a * bondWeight Y b) *
      gaugedBlockFit (chartField R U F.depth) (chartGauge R U (F.depth + 1)) (rotatedField v V) b := by
  simp only [topRestriction, Finset.mul_sum, mul_assoc]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hn => ?_
  have hw : bondWeight Y b = 0 := not_ne_iff.mp fun h =>
    hn (BlockAverages.AgreeingPairShares.mem_topBondsMeetingCell_of_bondWeight_ne_zero hb h)
  simp [hw]
end YangMills.Construction.LowerShare

namespace YangMills.Construction.BlockAverages
open ChartCoordinates in
theorem regularChainFirstVariation : regularChainFirstVariationStatement := fun F a S R U W hodd hreg => by
  have hd := (RotatedTopAction.analyticAt_chartAction_ofValues hodd a W hreg).differentiableAt
  refine ⟨fun A => fderiv ℝ (fun e : ChartValues S => chartAction a S R (chartOfValues S U e) W)
    (chartValues S U) (chartValues S A), ?_, ?_⟩
  · intro A A'
    show fderiv ℝ _ _ _ = _; rw [chartSum, chartValues_chartMove, one_smul, map_add]
  · intro C A ⟨h0, hu, hmu⟩
    have hcurve : HasDerivAt (fun τ => chartValues S (C τ)) (chartValues S A) 0 := by
      unfold chartValues
      refine HasDerivAt.prodMk (𝕜 := ℝ) (F := ↥(innerBonds S 0) → imaginaryQuaternions)
        (G := (j : Fin F.depth) → ↥(innerBonds S (j.val + 1)) → imaginaryQuaternions) ?_ ?_
      exact hasDerivAt_pi.2 fun b => hu b.1 b.2
      exact hasDerivAt_pi.2 fun j => hasDerivAt_pi.2 fun b => hmu j.val (Nat.succ_lt_succ j.isLt) b.1 b.2
    have e0 : chartValues S (C 0) = chartValues S U := chartValues_congr h0
    have hcomp := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun τ => chartValues S (C τ))
      (l := fun e : ChartValues S => chartAction a S R (chartOfValues S U e) W) (by
        rw [e0]; exact hd.hasFDerivAt) hcurve
    exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ =>
      (chartAction_congr hodd a R W (chartOfValues_agreeOn U (C τ))).symm)
end YangMills.Construction.BlockAverages
