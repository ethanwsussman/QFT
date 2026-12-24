import YangMills.Polymers.Chains.ChartOnComplexLines
import YangMills.Polymers.Chains.CurlOfTheTopAverageProof
import YangMills.Polymers.Chains.SmoothWeightsThroughTheCurlProof
import YangMills.Polymers.Chains.SecondDifferenceOfAPlaquette
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages.FirstVariation
open YangMills.Construction.BlockLines YangMills.Construction.WeightedAverages.Sums
open YangMills.Construction.LevelRecursion YangMills.Construction.BlockAverages.ChartNorms
open YangMills.Construction.BlockAverages.ChartFits YangMills.Construction.ComplexRemainders
noncomputable abbrev scaleAt (F : BlockFrame) (m : ℕ) : ℝ := (1 / (F.blockSide : ℝ)) ^ (F.top - m)
noncomputable abbrev ray (A : ChainChart F) (τ : ℝ) : ChainChart F := chartMove (zeroChart F) A τ
private theorem parallelAverage_smul {j : ℕ} (R : F.GaugeField j) (ε : ℝ) (f : F.Site j → Fin 4 → ℍ[ℝ])
    (c : F.Site (j + 1) × Fin 4) : parallelAverage R (fun x i => ε • f x i) c = ε • parallelAverage R f c := by
  simp only [parallelAverage, adjointAction, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]; rw [smul_comm]

theorem linearPart_ray (R : F.FieldChain) (U : ChainChart F) (ε : ℝ) (j : ℕ) :
    linearPart R (ray U ε) j = fun x i => ε • linearPart R U j x i := by
  induction j with
  | zero =>
    funext x i; simp only [linearPart, ray, chartMove, zeroChart, zero_add]; rfl
  | succ j ih =>
    funext x i; simp only [linearPart, ih, parallelAverage_smul, smul_add]
    split_ifs <;> simp only [ray, chartMove, zeroChart, zero_add, smul_zero]
    rfl
variable {R : F.FieldChain}
theorem gaugedBondAverage_zeroChart (hodd : Odd F.blockSide) (R : F.FieldChain) (j : ℕ)
    (c : F.Site (j + 1) × Fin 4) : gaugedBondAverage R (zeroChart F) j c = contourAverage (R j) c := by
  rw [gaugedBondAverage, chartField_zeroChart hodd]
  have e : balancingGauge (R j) (R j) = fun _ => 1 := funext (balancingGauge_self hodd (R j))
  rw [e, gaugedContourAverage_one]
theorem bondAverageGap_zeroChart (hodd : Odd F.blockSide) (R : F.FieldChain) (j : ℕ) (c : F.Site (j + 1) × Fin 4) :
    bondAverageGap R (zeroChart F) j c = 1 := by simp [bondAverageGap, gaugedBondAverage_zeroChart hodd]
theorem weightedScaleNorm_linearPart_top_of_blockSide (hSideOdd : Odd F.blockSide) (hSideTwo : 2 ≤ F.blockSide) (A : ChainChart F)
    {D : Finset F.Cell} (hD : D.card ≤ 81) (p : F.Site 0) {ϑ : ℝ} (hϑ : |ϑ| ≤ 1 / 8) {n2 : ℝ} (hn2 : 0 ≤ n2)
    (hf : weightedScaleNorm D p ϑ 4 0 (fun x i => ‖A.fine x i‖) ≤ n2)
    (hmu : ∀ m, m + 1 < F.top → weightedScaleNorm D p ϑ 2 (m + 1) (fun y d => ‖A.coarse m y d‖) ≤ n2) :
    weightedScaleNorm D p ϑ 2 (F.depth + 1) (fun y d => ‖linearPart R A (F.depth + 1) y d‖) ≤ 12 * n2 := by
  classical
  set a : (m : ℕ) → F.Site m → Fin 4 → ℝ := fun m x d => ‖linearPart R A m x d‖ with ha
  have ha0 : ∀ i x d, 0 ≤ a i x d := fun _ _ _ => norm_nonneg _
  refine (weightedScaleNorm_le_of_recursion hSideOdd hSideTwo D p hϑ a ha0 hn2 2 (Or.inr rfl) F.top le_rfl ?_).trans ?_
  · intro i _ _; have hmean := BlockLines.norm_parallelAverage_le (R i) (linearPart R A i)
    -- The coarse source is absent on the final step.
    by_cases hc : i + 1 < F.top
    · refine ⟨fun y d => ‖A.coarse i y d‖, hmu i hc, fun c _ => ?_⟩
      simp only [ha, linearPart, if_pos hc]; exact norm_add_le_of_le (hmean c) le_rfl
    · refine ⟨fun _ _ => 0, ?_, fun c _ => ?_⟩
      · simpa only [weightedScaleNorm, mul_zero, finsetLpNorm_zero (by decide : 1 ≤ 2)] using hn2
      · simp only [ha, linearPart, if_neg hc, add_zero]; exact hmean c
  have hbase := baseTransport_norm_le hSideOdd hSideTwo D p hϑ (a 0) (ha0 0) F.top le_rfl 4 (Or.inl rfl)
  have ht := weightedScaleNorm_two_le_four hSideOdd hD p ϑ F.top (nestedAverage (a 0) F.top)
  rw [Nat.sub_self, pow_zero, mul_one] at ht
  have hf₀ : weightedScaleNorm D p ϑ 4 0 (a 0) ≤ n2 := hf; linarith only [hn2, ht, hbase, hf₀]
end YangMills.Construction.BlockAverages.FirstVariation

namespace YangMills.Construction.BlockAverages
open LevelRecursion
private theorem linearPart_on_weighted_cell {F : BlockFrame} {S : Finset F.Cell} (R : F.FieldChain)
    (hodd : Odd F.blockSide) (hL : 2 ≤ F.blockSide) {b : F.Site F.top × Fin 4} (hb : b ∈ innerBonds S F.top)
    (p : F.Site 0) {θ C : ℝ} (hθ : |θ| ≤ 1 / 8) (hC : 0 ≤ C) (A : ChainChart F) {n : ℝ} (hn : 0 ≤ n)
    (hf : weightedScaleNorm (cellBall S (enclosingCell b.1) 1) p θ 4 0 (fun x i => ‖A.fine x i‖) ≤ C * n)
    (hc : ∀ m, m + 1 < F.top → weightedScaleNorm (cellBall S (enclosingCell b.1) 1) p θ 2 (m + 1)
      (fun x i => ‖A.coarse m x i‖) ≤ C * n) :
    scaleWeight p θ F.top b.1 * ‖linearPart R A F.top b.1 b.2‖ ≤ 12 * (C * n) := by
  have hbD : b ∈ innerBonds (cellBall S (enclosingCell b.1) 1) F.top :=
    BlockLines.mem_innerBonds_cellBall_of_mem_bondsOver (j := F.top) (b := b) hodd S (enclosingCell b.1) le_rfl
      (CoordinateSeminorms.mem_bondsOver.2 ⟨hb, Finset.mem_singleton.2 rfl⟩)
  have hbd := FirstVariation.weightedScaleNorm_linearPart_top_of_blockSide hodd hL A
    (R := R) (D := cellBall S (enclosingCell b.1) 1) (BlockLines.card_cellBall_one_le S (enclosingCell b.1)) p hθ (mul_nonneg hC hn) hf hc
  unfold weightedScaleNorm at hbd
  exact ComplexDifferences.le_of_finsetLpNorm_le (P := 2) (i := b) (by decide) hbd hbD
theorem linearPartLocalBound : linearPartLocalBoundStatement := by
  refine ⟨12, by norm_num, fun F S R hodd hL hamb U b hb => ?_⟩
  let z := enclosingCell b.1; let D := cellBall S z 1
  let n := localNorm S R U (constOneWeights F) z; have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hf : weightedScaleNorm D 0 0 4 0 (fun x i => ‖U.fine x i‖) ≤ n := by
    rw [ComplexDifferences.weightedScaleNorm_zero_weight]
    simpa only [constOneWeights, one_mul] using
      CellNormBounds.finsetLpNorm_fine_le_localNorm hodd S z R U (constOneWeights F)
  have hc (m : ℕ) (hm : m + 1 < F.top) : weightedScaleNorm D 0 0 2 (m + 1) (fun x i => ‖U.coarse m x i‖) ≤ n := by
    rw [ComplexDifferences.weightedScaleNorm_zero_weight]
    simpa only [constOneWeights, one_mul] using
      CellNormBounds.finsetLpNorm_coarse_atLevel_le_localNorm hodd S z R U (constOneWeights F) hm
  simpa only [scaleWeight, neg_zero, Real.rpow_zero, one_mul] using!
    (linearPart_on_weighted_cell R hodd (by omega) hb 0 (θ := 0) (by norm_num) zero_le_one U hn
      (by simpa only [one_mul] using hf) (by simpa only [one_mul] using hc))
namespace WeightAverageCommutator
theorem scaleRadius_top (p : F.Site 0) (x : F.Site F.top) :
    scaleRadius F F.top p x = (F.blockSide : ℝ) ^ F.top := by simp [scaleRadius]
alias classWeights_pos := _root_.YangMills.Construction.NearlyFlatDifferences.classWeight_pos

-- The loss in the pointwise commutator is absorbed by the fixed radial
-- power −1/8 in the top-level transport estimate.
private theorem multiplier_bound {S : Finset F.Cell} (hodd : Odd F.blockSide)
    (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) {D : ℝ} (hD : D ≤ 1 / 8)
    (hθ : |θ| ≤ D) (hφ : ∀ y y', |φ y - φ y'| ≤ D / 3 * cellSupDist y y') (z : F.Cell)
    (l : ℕ) {x : F.Site l} (hx : enclosingCell x ∈ cellBall S z 3)
    (w : ℝ) (hw : Real.exp (-(D / 3)) * classWeight F φ θ p l x ≤ w ∧ w ≤ Real.exp (D / 3) * classWeight F φ θ p l x) :
    scaleWeight p (-(1 / 8)) l x * |w ^ 2 - classWeight F φ θ p F.top z ^ 2| ≤
      scaleWeight p (-(1 / 8)) F.top z * classWeight F φ θ p F.top z * (24 * D) * classWeight F φ θ p l x := by
  have hL := hodd.pos; have hD0 := (abs_nonneg _).trans hθ
  set W := classWeight F φ θ p with hW
  have hwx : 0 < W l x := classWeights_pos hL φ θ p _ _
  have hwz : 0 < W F.top z := classWeights_pos hL φ θ p _ _
  let N := (F.blockSide : ℝ) ^ F.top
  have hN : 0 < N := by unfold N; positivity
  let ρ := scaleRadius F l p x
  have hρ : 0 < ρ := CoordinateSeminorms.scaleRadius_pos hL _ _ _
  let t := ρ / N
  have ht : 0 < t := div_pos hρ hN
  let δ := φ (enclosingCell x) - φ z
  have hδ : |δ| ≤ D := by
    have h : (cellSupDist z (enclosingCell x) : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_filter.mp hx).2
    unfold δ; rw [abs_sub_comm]
    exact (hφ _ _).trans ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ D / 3)).trans_eq (by ring))
  have hratio : W l x / W F.top z = Real.exp δ * t ^ (-θ) := by
    simp only [δ, t, ρ, N, hW, classWeight]
    rw [scaleRadius_top, PotentialMeans.enclosingCell_self, div_self hN.ne', Real.one_rpow, mul_one, Real.exp_sub]
    field_simp
  let L := -Real.log t
  have hL0 : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos ht.le ((div_le_one hN).mpr (min_le_left _ _)))
  have ha : W l x = W F.top z * Real.exp (δ + θ * L) := by
    rw [Real.rpow_def_of_pos ht, ← Real.exp_add] at hratio; rw [(div_eq_iff hwz.ne').mp hratio]
    unfold L; ring_nf
  have hh := SmoothWeightCurl.square_difference_le (L := (2 + L) / 8) hwx hwz ha hw
    (show 0 ≤ 8 * D by positivity) (by linarith) (by
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_; rw [abs_mul, abs_of_nonneg hL0]
      linarith only [hδ, hD0, mul_le_mul_of_nonneg_right hθ hL0])
  have he : Real.exp ((2 + L) / 8) - 1 ≤ 3 / 2 * t ^ (-(1 / 8 : ℝ)) := by
    rw [add_div, Real.exp_add, Real.rpow_def_of_pos ht, show Real.log t * -(1 / 8) = L / 8 by unfold L; ring]
    refine (sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    linarith [SmoothWeightCurl.exp_le_one_add_two_mul (2 / 8) (by norm_num) (by norm_num)]
  have ht' : scaleWeight p (-(1 / 8)) l x * t ^ (-(1 / 8 : ℝ)) = scaleWeight p (-(1 / 8)) F.top z := by
    simp only [scaleWeight, neg_neg, scaleRadius_top]
    change ρ ^ (1 / 8 : ℝ) * (ρ / N) ^ (-(1 / 8 : ℝ)) = N ^ (1 / 8 : ℝ)
    rw [Real.div_rpow hρ.le hN.le, ← mul_div_assoc, ← Real.rpow_add hρ,
      add_neg_cancel, Real.rpow_zero, Real.rpow_neg hN.le, one_div, inv_inv]
  refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))) (scaleWeight_pos hodd _ _ _ _).le).trans_eq ?_
  rw [← ht']; unfold W; ring
private noncomputable def errorChart (U : ChainChart F) (W : F.SiteWeights) (ω : F.Site 0 → ℝ) (c : ℝ) : ChainChart F :=
  ⟨fun x i => (ω x ^ 2 - c ^ 2) • U.fine x i, fun j y i => (W (j + 1) y ^ 2 - c ^ 2) • U.coarse j y i⟩
private theorem linearPart_errorChart (R : F.FieldChain) (U : ChainChart F)
    (W : F.SiteWeights) (ω : F.Site 0 → ℝ) (c : ℝ) (j : ℕ) : linearPart R (errorChart U W ω c) j = fun x i =>
    linearPart R (chartWeightSq ω W U) j x i - (c ^ 2) • linearPart R U j x i := by
  rw [CoordinateLinear.linearPart_add_of_components R (U₁ := chartWeightSq ω W U)
    (U₂ := FirstVariation.ray U (-(c^2))) (U₃ := errorChart U W ω c) _ _ j, FirstVariation.linearPart_ray]
  · simp only [neg_smul, sub_eq_add_neg]
  all_goals
    intros
    simp only [chartWeightSq, errorChart, FirstVariation.ray, chartMove, zeroChart, zero_add,
      add_smul, neg_smul, sub_eq_add_neg]
    rfl
end WeightAverageCommutator
open WeightAverageCommutator in
theorem weightAverageCommutator : weightAverageCommutatorStatement := by
  intro ε hε; let D := min (1 / 8) (ε / (2 * 12 * 24)); have hD : D ≤ 1 / 8 := min_le_left _ _
  have hD0 : 0 < D := lt_min (by norm_num) (by positivity)
  have hεD : 12 * (24 * D) ≤ ε / 2 := by linarith [show D ≤ ε / (2 * 12 * 24) from min_le_right _ _]
  refine ⟨D, D / 3, hD0, by linarith, by positivity, by linarith, fun F S R hodd h5 hamb φ θ p ω hθ hφ hω U => ?_⟩
  let W := classWeight F φ θ p; have hw (l x) : 0 < W l x := classWeights_pos hodd.pos φ θ p _ _
  let n := localNorm S R U W; have hn (z) : 0 ≤ n z := Real.sqrt_nonneg _
  have ht (b : F.Site F.top × Fin 4) (hb : b ∈ innerBonds S F.top) : (W F.top b.1)⁻¹ * ‖linearPart R
    (chartWeightSq ω W U) F.top b.1 b.2 - W F.top b.1 ^ 2 • linearPart R U F.top b.1 b.2‖ ≤ ε / 2 * n b.1 := by
    let A := errorChart U W ω (W F.top b.1)
    let B := cellBall S b.1 1; let s := scaleWeight p (-(1 / 8))
    have hs : 0 < s F.top b.1 := scaleWeight_pos hodd _ _ _ _
    let C := s F.top b.1 * W F.top b.1 * (24 * D)
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg hs.le (hw _ _).le) (by positivity)
    have hnorm {l P : ℕ} (hP : 0 < P) (f : F.Site l → Fin 4 → imaginaryQuaternions) (w : F.Site l → ℝ)
      (h : ∀ x ∈ sitesOfCells S l, Real.exp (-(D / 3)) * W l x ≤ w x ∧ w x ≤ Real.exp (D / 3) * W l x)
      (hf : finsetLpNorm P (innerBonds B l) (fun c => W l c.1 * ‖f c.1 c.2‖) ≤ n b.1) :
      weightedScaleNorm B p (-(1 / 8)) P l (fun x i => ‖(w x ^ 2 - W F.top b.1 ^ 2) • f x i‖) ≤ C * n b.1 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hf hC)
      rw [← finsetLpNorm_scale hP _ _ hC]; refine finsetLpNorm_mono hP _ fun c hc => ?_
      obtain ⟨hc', hnear⟩ := Finset.mem_filter.mp
        (BlockLines.mem_bondsOver_of_mem_innerBonds_cellBall hodd S b.1 l hc)
      have hm := multiplier_bound hodd φ θ p hD hθ hφ b.1 l hnear (w c.1) (h _ (ChartCoordinates.innerBonds_ends hc').1)
      rw [abs_of_nonneg (mul_nonneg (scaleWeight_pos hodd _ _ _ _).le (norm_nonneg _)), norm_smul,
        Real.norm_eq_abs, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans
        (le_trans (le_of_eq (mul_assoc C (W l c.1) _)) (le_abs_self _))
    have hf : weightedScaleNorm B p (-(1 / 8)) 4 0 (fun x i => ‖A.fine x i‖) ≤ C * n b.1 :=
      hnorm (by decide : 0 < (4 : ℕ)) U.fine ω hω (CellNormBounds.finsetLpNorm_fine_le_localNorm hodd S b.1 R U W)
    have hc (m : ℕ) (hm : m + 1 < F.top) :
        weightedScaleNorm B p (-(1 / 8)) 2 (m + 1) (fun x i => ‖A.coarse m x i‖) ≤ C * n b.1 := by
      refine hnorm (by decide : 0 < (2 : ℕ)) (U.coarse m) (W (m + 1)) ?_
        (CellNormBounds.finsetLpNorm_coarse_atLevel_le_localNorm hodd S b.1 R U W hm)
      exact fun x _ => ⟨mul_le_of_le_one_left (hw _ _).le
        (Real.exp_le_one_iff.mpr (by linarith)), le_mul_of_one_le_left (hw _ _).le (Real.one_le_exp (by positivity))⟩
    have hcell := linearPart_on_weighted_cell R hodd (by omega) hb p (θ := -(1 / 8)) (by norm_num) hC A (hn b.1)
    rw [PotentialMeans.enclosingCell_self] at hcell
    have bound := hcell hf hc; unfold A at bound; rw [linearPart_errorChart] at bound
    rw [inv_mul_le_iff₀ (hw _ _)]; apply le_of_mul_le_mul_left _ hs
    refine bound.trans ?_; unfold C
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hεD (hn b.1)) (hw _ _).le) hs.le)
  refine (Finset.sum_le_sum fun b hb => pow_le_pow_left₀
    (mul_nonneg (inv_nonneg.mpr (hw _ _).le) (norm_nonneg _)) (ht b hb) 2).trans ?_
  simp_rw [mul_pow (ε / 2)]
  rw [← Finset.mul_sum, weightedNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have sum := (sum_top_bond_endpoints_le (S := S) (fun z => n z ^ 2) (fun _ => sq_nonneg _)).1
  exact (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq (by unfold n W; ring)
end YangMills.Construction.BlockAverages
noncomputable section
namespace YangMills.Construction.BondSecondDifference
open BlockAverages
def bondEnergy (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) (j : ℕ) (c : F.Site (j + 1) × Fin 4) :
    ℝ := gaugedBlockFit (chartChain R U V j) (chartGauge R U (j + 1)) (chartChain R U V (j + 1)) c
end YangMills.Construction.BondSecondDifference
namespace YangMills.Construction.SmallMultiples
open BlockAverages LevelRecursion
structure DirectionBounds (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (U : ChainChart F) (Bu : ℝ) : Prop where
  fine_le : weightedScaleNorm D p θ 4 0 (fun x i => ‖(U.fine x i : ℍ[ℝ])‖) ≤ Bu
  coarse_le : ∀ m, m + 1 < F.top → weightedScaleNorm D p θ 2 (m + 1) (fun y d => ‖(U.coarse m y d : ℍ[ℝ])‖) ≤ Bu
end YangMills.Construction.SmallMultiples
namespace YangMills.Construction.LowerLevelTerms
open scoped Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions ComplexLevels ComplexRemainders ComplexDifferences HullBounds
  LevelRecursion RealDirections BondSecondDifference BlockLines LinearLevels
structure ReferenceNear (D : Finset F.Cell) (R : F.FieldChain) (C₀ s : ℝ) : Prop where
  contours : ContoursNearUnit R D C₀ s
  defect : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1), ‖((referenceDefect R m c : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
    C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (m + 1))) ^ 3
  defect_top : ∀ c ∈ innerBonds D (F.depth + 1), ‖((referenceDefect R F.depth c : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C₀ * s
  length : ∀ m, m < F.top → ∀ c ∈ innerBonds D (m + 1), |‖contourAverage (R m) c‖ - 1| ≤
    C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (m + 1))) ^ 3
structure SmallDirectionTriple (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (R : F.FieldChain)
    (W₁ W₂ W₃ : ChainChart F) (C₀ s T B₁ B₂ : ℝ) : Prop where
  C₀_pos : 0 < C₀
  s_pos : 0 < s
  spread_le : C₀ * s ≤ 1 / 64
  T_nonneg : 0 ≤ T
  T_le : 4 * T ≤ 1 / 8000
  -- The depth is finite, so the chart step can be taken small on every scale.
  tiny : ∀ k, k ≤ F.top → 8 * T ≤ C₀ * s * ((1 / (F.blockSide : ℝ)) ^ k) ^ 3
  B₁_nonneg : 0 ≤ B₁
  B₂_nonneg : 0 ≤ B₂
  four : ∀ m, m < F.top → ∀ c ∈ innerBonds D (m + 1), ∃ t ≤ T,
    FourBondBounds R (realChart (zeroChart F)) (realChart W₁) (realChart W₂) (realChart W₃) c (C₀ * s) t
  dev₁ : ∀ m, m < F.top → weightedScaleNorm D p θ 4 m
    (fun z d => ‖levelDeviation R (realChart W₁) m z d‖) ≤ 24 * B₁
  dev₂ : ∀ m, m < F.top → weightedScaleNorm D p (-θ) 4 m
    (fun z d => ‖levelDeviation R (realChart W₂) m z d‖) ≤ 24 * B₂
  second : ∀ m, m < F.top → weightedScaleNorm D p 0 2 m
    (fun z d => ‖(levelDeviation R (realChart W₃) m -
      (levelDeviation R (realChart W₁) m + levelDeviation R (realChart W₂) m)) z d‖) ≤
      levelSecondConst F.blockSide * (B₁ * B₂)
  coarse₁ : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1), ‖(W₁.coarse m c.1 c.2 : ℍ[ℝ])‖ ≤ T
  coarse₂ : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1), ‖(W₂.coarse m c.1 c.2 : ℍ[ℝ])‖ ≤ T
  coarse₃ : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1),
    W₃.coarse m c.1 c.2 = W₁.coarse m c.1 c.2 + W₂.coarse m c.1 c.2
  fine₁ : ∀ b ∈ innerBonds D 0, ‖(W₁.fine b.1 b.2 : ℍ[ℝ])‖ ≤ T
  fine₂ : ∀ b ∈ innerBonds D 0, ‖(W₂.fine b.1 b.2 : ℍ[ℝ])‖ ≤ T
  fine₃ : W₃.fine = W₁.fine + W₂.fine
  bound₁ : SmallMultiples.DirectionBounds D p θ W₁ B₁
  bound₂ : SmallMultiples.DirectionBounds D p (-θ) W₂ B₂
open ComplexChainStep RealChartTerms PlaquetteSecondDifference in
theorem SmallDirectionTriple.polar {D : Finset F.Cell} {p : F.Site 0} {θ C₀ s T B₁ B₂ : ℝ}
    {R : F.FieldChain} {W₁ W₂ W₃ : ChainChart F} (dir : SmallDirectionTriple D p θ R W₁ W₂ W₃ C₀ s T B₁ B₂)
    (hodd : Odd F.blockSide) {m : ℕ} (hm : m < F.top) {c : F.Site (m+1) × Fin 4} (hc : c ∈ innerBonds D (m+1)) :
    let x W := levelDeviation R (realChart W) m
    let N W := bondHullNorm c (x W)
    let r W := ‖gaugedBondAverage R W m c‖ - ‖contourAverage (R m) c‖
    let U W := ((bondAverageGap R W m c : UnitQuaternion) : ℍ[ℝ])
    let H := bondHullNorm c (x W₃ - (x W₁ + x W₂))
    let E := 64 * (200000 * (F.blockSide : ℝ) ^ 2) * N W₁ * N W₂
    |r W₁| ≤ N W₁ ∧ |r W₂| ≤ N W₂ ∧ |r W₃ - r W₁ - r W₂| ≤ H + E ∧
    ‖U W₁ - 1‖ ≤ 2 * N W₁ ∧ ‖U W₂ - 1‖ ≤ 2 * N W₂ ∧ ‖U W₃ - 1‖ ≤ 2 * N W₃ ∧
    ‖U W₃ - U W₁ - U W₂ + 1‖ ≤ 2 * H + E ∧ N W₁ ≤ T ∧ N W₂ ≤ T ∧ N W₃ ≤ T := by
  intro x N r U H E; obtain ⟨t, ht, hb⟩ := dir.four m hm c hc
  have first (W) (hW : bondHullNorm c (levelDeviation R (realChart W) m) ≤ t) :
      |r W| ≤ N W ∧ ‖U W - 1‖ ≤ 2 * N W := by
    have hK : (0 : ℝ) ≤ 200000 * (F.blockSide : ℝ) ^ 2 := by positivity
    have h := (ComplexBondTerms.unit_sqrt_bounds hodd hm hb.spread hb.near (y := levelDeviation R (realChart W) m)
      (eight_mul_le_of_lt_hullBallRadius hodd (by linarith [hb.small, hb.radius, hb.pos]))
      (by linarith [hb.lip, mul_le_mul_of_nonneg_left hW hK, mul_nonneg hK hb.radius, mul_nonneg hK hb.pos.le])).2
    rw [linearizedUnit_realChart, CellContexts.norm_ofUnit_sub_one, sqrtRemainder_realChart R W c,
      Complex.norm_real] at h
    exact ⟨h.2, h.1⟩
  obtain ⟨r1, e1⟩ := first W₁ hb.norm₁
  obtain ⟨r2, e2⟩ := first W₂ hb.norm₂
  obtain ⟨-, hu, hr, -⟩ := hb.mixed hodd hm
  refine ⟨r1, r2, ?_, e1, e2, (first W₃ hb.norm₃).2, ?_, hb.norm₁.trans ht, hb.norm₂.trans ht, hb.norm₃.trans ht⟩
  · simp only [sqrtRemainder_realChart, BlockAverages.FirstVariation.gaugedBondAverage_zeroChart hodd,
      sub_self, Complex.ofReal_zero, add_zero, ← Complex.ofReal_sub, Complex.norm_real] at hr
    simpa only [levelDeviation_zeroChart hodd, add_zero, sub_zero, r, H, E, N, x, sub_add_eq_sub_sub, Real.norm_eq_abs] using hr
  · rw [← norm_ofQuat (_ + (1 : ℍ[ℝ])), ofQuat_add, ofQuat_one, ofQuat_sub_eq, ofQuat_sub_eq]
    simp only [linearizedUnit_realChart, BlockAverages.FirstVariation.bondAverageGap_zeroChart hodd, ofUnit_one] at hu
    simpa only [levelDeviation_zeroChart hodd, add_zero, sub_zero, H, E, N, x, U, ofUnit, sub_add_eq_sub_sub] using hu
def bondHullField {m : ℕ} (y : F.Site m → Fin 4 → ComplexQuat) : F.Site (m + 1) → Fin 4 → ℝ :=
  fun b d => bondHullNorm (b, d) y
theorem sum_bondHullField_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    (p : F.Site 0) {m : ℕ} (hm : m < F.top) {u : F.Site m → Fin 4 → ComplexQuat} {B : ℝ}
    (hu : weightedScaleNorm D p 0 2 m (fun z d => ‖u z d‖) ≤ B) : ∑ c ∈ innerBonds D (m + 1), bondHullField u c.1 c.2 ≤
      25 * ((F.blockSide : ℝ) ^ (F.top - (m + 1))) ^ 2 * (hullFactor F.blockSide * B) := by
  have hs := sum_innerBonds_le_weightedScaleNorm hodd hm hD p (θ := 0) le_rfl (by norm_num) (f := bondHullField u)
  simp only [neg_zero, Real.rpow_zero, mul_one, Nat.cast_pow] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (weightedScaleNorm_bondHullSum_le hodd (by norm_num : |(0 : ℝ)| ≤ 1 / 8) hm p 2 (by norm_num)
    (g := fun z d => ‖u z d‖) (fun _ _ => norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hu (ComplexCells.hullFactor_nonneg F.blockSide))
theorem sum_product_le_of_weighted_bounds (hodd : Odd F.blockSide) {D : Finset F.Cell} {p : F.Site 0}
    {θ a b : ℝ} {m : ℕ} {f g : F.Site m → Fin 4 → ℝ} (hf : weightedScaleNorm D p θ 2 m f ≤ a)
    (hg : weightedScaleNorm D p (-θ) 2 m g ≤ b) : ∑ c ∈ innerBonds D m, f c.1 c.2 *
    g c.1 c.2 ≤ a * b := (sum_mul_le_weightedScaleNorm hodd D p θ m f g).trans
    (mul_le_mul hf hg (weightedScaleNorm_nonneg' _ _ _ _ _ _) ((weightedScaleNorm_nonneg' _ _ _ _ _ _).trans hf))

end YangMills.Construction.LowerLevelTerms

namespace YangMills.Construction.TopLevelTerms
open scoped Matrix.Norms.L2Operator
def topLinearConst : ℝ := 12
open LinearLevels (topLinearError)
def topLinearSize (R : F.FieldChain) (W : BlockAverages.ChainChart F) : F.Site (F.depth + 1) → Fin 4 → ℝ :=
  fun y d => ‖BlockAverages.linearPart R W (F.depth + 1) y d‖
structure TopDirectionBounds (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (R : F.FieldChain)
    (W₁ W₂ : BlockAverages.ChainChart F) (B₁ B₂ G₁ G₂ : ℝ) : Prop where
  nu₁ : LevelRecursion.weightedScaleNorm D p θ 2 (F.depth + 1) (topLinearSize R W₁) ≤ topLinearConst * B₁
  nu₂ : LevelRecursion.weightedScaleNorm D p (-θ) 2 (F.depth + 1) (topLinearSize R W₂) ≤ topLinearConst * B₂
  lin₁ : LevelRecursion.weightedScaleNorm D p θ 2 (F.depth + 1) (topLinearError R W₁) ≤ G₁
  lin₂ : LevelRecursion.weightedScaleNorm D p (-θ) 2 (F.depth + 1) (topLinearError R W₂) ≤ G₂

open BlockAverages LowerLevelTerms RealDirections LinearLevels LevelRecursion ComplexLevels ComplexRemainders
  HullBounds PlaquetteSecondDifference BondSecondDifference RealChartTerms
/-- Below the top, the fit sees the negative chart coordinate. At the top
it sees the transported average. Both are relative unit displacements. -/
def fitUnit (R : F.FieldChain) (W : ChainChart F) (j : ℕ) (c : F.Site (j + 1) × Fin 4) :=
  if j + 1 < F.top then expUnit (-W.coarse j c.1 c.2) else bondAverageGap R W j c

def fitLinear (R : F.FieldChain) (W : ChainChart F) (j : ℕ) (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  if j + 1 < F.top then -(W.coarse j c.1 c.2 : ℍ[ℝ]) else linearPart R W (j+1) c.1 c.2

def fitError (R : F.FieldChain) (W : ChainChart F) (j : ℕ) (x : F.Site (j+1)) (i : Fin 4) :=
  ‖(fitUnit R W j (x,i) : ℍ[ℝ]) - 1 - fitLinear R W j (x,i)‖

def fitSize (R : F.FieldChain) (W : ChainChart F) (j : ℕ) (x : F.Site (j+1)) (i : Fin 4) :=
  bondHullNorm (x,i) (levelDeviation R (realChart W) j) + ‖fitLinear R W j (x,i)‖

theorem fit_bounds (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    {p : F.Site 0} {θ B T : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {W : ChainChart F}
    {C₀ s : ℝ} (hB : 0 ≤ B) (hsize : SmallMultiples.DirectionBounds D p θ W B)
    (hdev : ∀ j, j < F.top → weightedScaleNorm D p θ 4 j (fun z d => ‖levelDeviation R (realChart W) j z d‖) ≤ 24 * B)
    (hb : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1), ‖(W.coarse m c.1 c.2 : ℍ[ℝ])‖ ≤ T)
    (hn : weightedScaleNorm D p θ 2 (F.depth + 1) (topLinearSize R W) ≤ topLinearConst * B)
    (he : weightedScaleNorm D p θ 2 (F.depth + 1) (topLinearError R W) ≤ C₀ * s * B * topErrorCold F.blockSide)
    {j} (hj : j < F.top) (ht0 : 0 ≤ T) (ht1 : T ≤ 1)
    (ht : T ≤ C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j + 1))) ^ 3) :
    let M := (F.blockSide : ℝ) ^ (F.top - (j+1))
    let κ := C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j + 1))) ^ 3
    weightedScaleNorm D p θ 2 (j+1) (fun x i => ‖fitLinear R W j (x,i)‖) ≤ 12 * B ∧
    weightedScaleNorm D p θ 2 (j+1) (fitSize R W j) ≤ M * ((5 * (hullFactor F.blockSide * 24) + 12) * B) ∧
    weightedScaleNorm D p θ 2 (j+1) (fitError R W j) ≤ κ * M * (topErrorCold F.blockSide * B) := by
  intro M κ; have hM : 1 ≤ M := one_le_pow₀ (show (1 : ℝ) ≤ F.blockSide by exact_mod_cast hodd.pos)
  have h1 (h : j + 1 < F.top) (c : F.Site (j+1) × Fin 4) :
      ‖fitLinear R W j c‖ = ‖(W.coarse j c.1 c.2 : ℍ[ℝ])‖ := by simp [fitLinear, h]
  have hl : weightedScaleNorm D p θ 2 (j+1) (fun x i => ‖fitLinear R W j (x,i)‖) ≤ 12 * B := by
    rcases lt_or_eq_of_le (show j + 1 ≤ F.top from hj) with h | h
    · simp only [h1 h]; exact (hsize.coarse_le j h).trans (by linarith)
    · obtain rfl : j = F.depth := Nat.succ.inj h
      simpa only [fitLinear, ite_eq_right (show ¬ F.depth + 1 < F.top from lt_irrefl _), topLinearConst] using! hn
  refine ⟨hl, ?_, ?_⟩
  · have hh := weightedScaleNorm_two_bondHullSum_le hodd hD p hθ hj
      (g := fun z d => ‖levelDeviation R (realChart W) j z d‖) (fun _ _ => norm_nonneg _) (hdev j hj)
    refine (weightedScaleNorm_add_le D p θ (by decide : 1 ≤ 2) (j+1)
      (bondHullField (levelDeviation R (realChart W) j)) _).trans ((add_le_add hh hl).trans ?_)
    linear_combination 12 * B * hM
  · rcases lt_or_eq_of_le (show j + 1 ≤ F.top from hj) with h | h
    · have hk : 0 ≤ κ := ht0.trans ht
      refine (ComplexCells.weightedScaleNorm_le_mul hodd p θ (by decide : 1 ≤ 2) (j+1)
        (g := fun x i => ‖(W.coarse j x i : ℍ[ℝ])‖) hk ?_ (fun b _ => norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (hsize.coarse_le j h) hk).trans ?_)
      · intro b hbc; have hl := hb j h b hbc
        have hm := expUnit_linear_remainder_le_sq (-W.coarse j b.1 b.2) (by rw [norm_neg]; exact hl.trans ht1)
        rw [Submodule.coe_neg, norm_neg, sq] at hm
        simpa only [fitError, fitUnit, fitLinear, ite_eq_left h, abs_norm] using!
          hm.trans (mul_le_mul_of_nonneg_right (hl.trans ht) (norm_nonneg _))
      · have hF := ComplexCells.hullFactor_nonneg F.blockSide
        have htop : 1 ≤ topErrorCold F.blockSide := by unfold topErrorCold; linarith [show
            0 ≤ 5 * (4 + 2 * (200000 * (F.blockSide : ℝ) ^ 2)) * (hullFactor F.blockSide * 24) by positivity]
        exact mul_le_mul (le_mul_of_one_le_right hk hM) (le_mul_of_one_le_left hB htop) hB
          (mul_nonneg hk (zero_le_one.trans hM))
    · obtain rfl : j = F.depth := Nat.succ.inj h
      simp only [κ, M, show F.top - (F.depth + 1) = 0 from Nat.sub_self _, pow_zero, one_pow, mul_one]
      refine (ComplexCells.weightedScaleNorm_le_mul hodd p θ (by decide : 1 ≤ 2) _
        (g := topLinearError R W) zero_le_one ?_ (fun b _ => (norm_nonneg _).trans (le_max_left _ _))).trans ?_
      · intro b _
        simp only [fitError, fitUnit, fitLinear, ite_eq_right (show ¬ F.depth + 1 < F.top from lt_irrefl _), abs_norm, one_mul]
        exact le_max_left _ _
      · rw [one_mul]; exact he.trans_eq (by ring)

theorem bondEnergy_eq {R : F.FieldChain} {V : F.GaugeField F.top} (hV : R F.top = V)
    {j : ℕ} (hj : j < F.top) (W : ChainChart F) (c : F.Site (j+1) × Fin 4) :
    bondEnergy R W V j c = (‖contourAverage (R j) c‖ + (‖gaugedBondAverage R W j c‖ - ‖contourAverage (R j) c‖)) *
      (1 - ((fitUnit R W j c * (referenceDefect R j c)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re) := by
  rw [add_sub_cancel, bondEnergy, ChartCoordinates.chartChain_of_lt R W V hj]
  let q := gaugedBondAverage R W j c
  change ‖q‖ - (q * (((chartChain R W V (j+1) c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = _
  rw [ChartFits.re_mul_unit_inv, mul_sub, mul_one]
  rcases lt_or_eq_of_le (show j + 1 ≤ F.top from hj) with h | h
  · rw [ChartCoordinates.chartChain_of_lt R W V h, fitUnit, if_pos h, BlockAverages.expUnit_line_neg]
    change ‖q‖ - ‖q‖ * ((polarUnit q *
      (expUnit (W.coarse j c.1 c.2) * referenceDefect R j c * polarUnit q)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = _
    rw [mul_inv_rev, mul_inv_cancel_left, mul_inv_rev]
    exact congrArg (fun t : ℝ => ‖q‖ - ‖q‖ * t) (GaugedChains.quaternion_re_mul_comm
      ((referenceDefect R j c)⁻¹ : UnitQuaternion) ((expUnit (W.coarse j c.1 c.2))⁻¹ : UnitQuaternion))
  · obtain rfl : j = F.depth := Nat.succ.inj h
    rw [show chartChain R W V (F.depth + 1) = V from ChartCoordinates.chartChain_top R W V, ← hV,
      fitUnit, if_neg (show ¬ F.depth + 1 < F.top from lt_irrefl _)]
    simp only [q, bondAverageGap, referenceDefect, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem bondEnergy_zero (hodd : Odd F.blockSide) {R : F.FieldChain} {V : F.GaugeField F.top} (hV : R F.top = V)
    {j : ℕ} (hj : j < F.top) (c : F.Site (j+1) × Fin 4) : bondEnergy R (zeroChart F) V j c = ‖contourAverage (R j) c‖ *
      (1 - (((referenceDefect R j c)⁻¹ : UnitQuaternion) : ℍ[ℝ]).re) := by
  have hz : fitUnit R (zeroChart F) j c = 1 := by
    unfold fitUnit; split
    · simp only [zeroChart, neg_zero, BlockAverages.expUnit_at_zero]
    · exact BlockAverages.FirstVariation.bondAverageGap_zeroChart hodd _ _ _
  rw [bondEnergy_eq hV hj, add_sub_cancel, hz, one_mul, BlockAverages.FirstVariation.gaugedBondAverage_zeroChart hodd]

theorem inverseDefect_le {D : Finset F.Cell} {R : F.FieldChain} {C₀ s : ℝ}
    (ref : ReferenceNear D R C₀ s) {j : ℕ} (hj : j < F.top) {c : F.Site (j+1) × Fin 4}
    (hc : c ∈ innerBonds D (j+1)) : ‖(((referenceDefect R j c)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j+1))) ^ 3 := by
  rw [norm_coe_inv_sub_one]; rcases lt_or_eq_of_le (show j + 1 ≤ F.top from hj) with h | h
  · exact ref.defect j h c hc
  · obtain rfl : j = F.depth := Nat.succ.inj h
    simpa only [show F.top - (F.depth + 1) = 0 from Nat.sub_self _, pow_zero, one_pow, mul_one]
      using ref.defect_top c hc

def bondMainConst (L : ℕ) : ℝ :=
  let G := 5 * (hullFactor L * 24) + 12
  225 * (hullFactor L * levelSecondConst L) + (320 * (200000 * (L : ℝ) ^ 2) + 10) * G ^ 2 + 6 * topErrorCold L * G

private theorem mixed_fit_le (hodd : Odd F.blockSide) {D : Finset F.Cell}
    {p : F.Site 0} {θ : ℝ} {R : F.FieldChain} {W₁ W₂ W₃ : ChainChart F}
    {C₀ s T B₁ B₂ : ℝ} (V : F.GaugeField F.top) (hV : R F.top = V) (ref : ReferenceNear D R C₀ s)
    (dir : SmallDirectionTriple D p θ R W₁ W₂ W₃ C₀ s T B₁ B₂)
    {j : ℕ} (hj : j < F.top) {c : F.Site (j+1) × Fin 4} (hc : c ∈ innerBonds D (j+1)) :
    let κ := C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j+1))) ^ 3
    let K := 200000 * (F.blockSide : ℝ) ^ 2
    let dev (W : ChainChart F) := levelDeviation R (realChart W) j
    let H := bondHullField (dev W₃ - (dev W₁ + dev W₂))
    let G (W : ChainChart F) := fitSize R W j
    let e (W : ChainChart F) := fitError R W j
    |bondEnergy R W₃ V j c - bondEnergy R W₁ V j c - bondEnergy R W₂ V j c +
        bondEnergy R (zeroChart F) V j c - inner ℝ (fitLinear R W₁ j c) (fitLinear R W₂ j c)| ≤
    9 * κ * H c.1 c.2 + (320 * K + 10) * κ * (G W₁ c.1 c.2 * G W₂ c.1 c.2) +
      4 * (e W₁ c.1 c.2 * G W₂ c.1 c.2) + 2 * (G W₁ c.1 c.2 * e W₂ c.1 c.2) := by
  intro κ K dev H G e; have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  obtain ⟨hl0, hl1, -⟩ := inv_pow_bounds hL (F.top - (j+1))
  let l := (1 / (F.blockSide : ℝ)) ^ (F.top - (j+1))
  have ht0 := dir.T_nonneg; have ht : 8 * T ≤ κ := dir.tiny _ (Nat.sub_le _ _)
  have hk : 0 ≤ κ := by linarith
  have ht4 : T ≤ 1 / 4000 := by linarith only [dir.T_le]
  have hk1 : κ ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left (show l ^ 3 ≤ 1 from pow_le_one₀ hl0 hl1) (mul_pos dir.C₀_pos dir.s_pos).le
    change C₀ * s * l ^ 3 ≤ 1/2; linarith only [h, dir.spread_le]
  have hK : 8256 ≤ 64 * K := by unfold K; nlinarith only [hL]
  have hK0 : 0 ≤ 64 * K := by linarith only [hK]
  let r₀ := ‖contourAverage (R j) c‖; let A (W : ChainChart F) := fitUnit R W j c
  let v (W : ChainChart F) := fitLinear R W j c
  let N (W : ChainChart F) := bondHullNorm c (dev W)
  let U (W : ChainChart F) := G W c.1 c.2; let b (W : ChainChart F) := ‖(A W : ℍ[ℝ]) - 1‖
  have hN (W) : 0 ≤ N W := bondHullNorm_nonneg _ _
  have hn (W) : N W ≤ U W := le_add_of_nonneg_right (norm_nonneg _)
  have hv (W) : ‖v W‖ ≤ U W := le_add_of_nonneg_left (hN W)
  have hu (W) : 0 ≤ U W := (hN W).trans (hn W); have hmis := inverseDefect_le ref hj hc
  obtain ⟨r1,r2,r12,u1,u2,u3,hd,t1,t2,t3⟩ := dir.polar hodd hj hc
  have hb : b W₁ ≤ 2 * T ∧ b W₂ ≤ 2 * T ∧ b W₃ ≤ 4 * T ∧ b W₁ ≤ 2 * U W₁ ∧ b W₂ ≤ 2 * U W₂ ∧
      ‖(A W₃ : ℍ[ℝ]) - A W₁ - A W₂ + 1‖ ≤ 2 * H c.1 c.2 + 64 * K * U W₁ * U W₂ := by
    by_cases h : j+1 < F.top
    · have hv₁ : ‖((-W₁.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ T := by
        rw [Submodule.coe_neg, norm_neg]; exact dir.coarse₁ j h c hc
      have hv₂ : ‖((-W₂.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ T := by
        rw [Submodule.coe_neg, norm_neg]; exact dir.coarse₂ j h c hc
      have hb₁ := SmallCellTerms.norm_coe_expUnit_sub_one_le (-W₁.coarse j c.1 c.2)
      have hb₂ := SmallCellTerms.norm_coe_expUnit_sub_one_le (-W₂.coarse j c.1 c.2)
      have hb₃ := SmallCellTerms.norm_coe_expUnit_sub_one_le (-W₁.coarse j c.1 c.2 + -W₂.coarse j c.1 c.2)
      have he (W) : ‖((-W.coarse j c.1 c.2 : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ U W := by
        simpa only [v, fitLinear, ite_eq_left h, Submodule.coe_neg] using hv W
      simp only [b,A,fitUnit,ite_eq_left h,dir.coarse₃ j h c hc,neg_add]
      refine ⟨hb₁.trans (by linarith only [hv₁, ht0]), hb₂.trans (by linarith only [hv₂, ht0]),
        hb₃.trans ((norm_add_le _ _).trans (by linarith only [hv₁, hv₂, ht0])), hb₁.trans ((he W₁).trans (by linarith only [hu W₁])),
        hb₂.trans ((he W₂).trans (by linarith only [hu W₂])), ?_⟩
      exact (norm_expUnit_second_diff_le (hv₁.trans ht4) (hv₂.trans ht4)).trans
        (le_add_of_nonneg_of_le (mul_nonneg zero_le_two (bondHullNorm_nonneg _ _))
          (mul_le_mul (mul_le_mul hK (he W₁) (norm_nonneg _) hK0) (he _) (norm_nonneg _) (mul_nonneg hK0 (hu W₁))))
    · simp only [b,A,fitUnit,ite_eq_right h]
      exact ⟨u1.trans (by linarith only [t1]), u2.trans (by linarith only [t2]), u3.trans (by linarith only [t3,ht0]),
        u1.trans (mul_le_mul_of_nonneg_left (hn W₁) zero_le_two),
        u2.trans (mul_le_mul_of_nonneg_left (hn W₂) zero_le_two), hd.trans
        (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (hn W₁) hK0)
          (hn W₂) (hN W₂) (mul_nonneg hK0 (hu W₁))))⟩
  rw [bondEnergy_eq hV hj, bondEnergy_eq hV hj, bondEnergy_eq hV hj, bondEnergy_zero hodd hV hj]
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hb
  have h12 := r12.trans (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (hn W₁)
    hK0) (hn W₂) (hN W₂) (mul_nonneg hK0 (hu W₁))))
  refine (SecondDifferences.abs_fit_secondDifference_of_displacement_bounds (r₀ := r₀)
    (v := v W₁) (w := v W₂) hk1 (ref.length j hj c hc) hmis r1 r2
    (by linarith only [t1,t2,ht,ht0]) h12 (show ‖(A W₁ : ℍ[ℝ]) - 1‖ ≤ b W₁ from le_rfl)
    (show ‖(A W₂ : ℍ[ℝ]) - 1‖ ≤ b W₂ from le_rfl) (by linarith only [ht,b1])
    (by linarith only [ht,b2]) (by linarith only [ht,b3]) b6).trans ?_
  have he (W) : 0 ≤ e W c.1 c.2 := norm_nonneg _
  change 2 * κ * (‖v W₁‖ * ‖v W₂‖) + 2 * (2 * κ * (2 * H c.1 c.2 + 64 * K * U W₁ * U W₂) +
    e W₁ c.1 c.2 * b W₂ + ‖v W₁‖ * e W₂ c.1 c.2) + κ * (H c.1 c.2 + 64 * K * U W₁ * U W₂) +
    N W₂ * (2 * κ * b W₁) + N W₁ * (2 * κ * b W₂) ≤ _
  have b0 (W) : 0 ≤ b W := norm_nonneg _
  have he₁ := he W₁; have he₂ := he W₂
  linear_combination 2 * κ * mul_le_mul (hv W₁) (hv W₂) (norm_nonneg _) (hu W₁) +
    2 * e W₁ c.1 c.2 * b5 + 2 * e W₂ c.1 c.2 * hv W₁ +
    2 * κ * mul_le_mul (hn W₂) b4 (b0 W₁) (hu W₂) + 2 * κ * mul_le_mul (hn W₁) b5 (b0 W₂) (hu W₁)

/-- One mixed-difference estimate applies through the last block. The only
level-dependent loss is the square of the volume factor M, paid for by
the cubic decay of the reference defect. -/
theorem sum_abs_bondSecondDiff_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    {p : F.Site 0} {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {W₁ W₂ W₃ : ChainChart F}
    {C₀ s T B₁ B₂ : ℝ} (V : F.GaugeField F.top) (hV : R F.top = V) (ref : ReferenceNear D R C₀ s)
    (dir : SmallDirectionTriple D p θ R W₁ W₂ W₃ C₀ s T B₁ B₂)
    (top : TopDirectionBounds D p θ R W₁ W₂ B₁ B₂
      (C₀ * s * B₁ * topErrorCold F.blockSide) (C₀ * s * B₂ * topErrorCold F.blockSide))
    {j : ℕ} (hj : j < F.top) {Bj : Finset (F.Site (j + 1) × Fin 4)} (hBj : Bj ⊆ innerBonds D (j + 1)) :
    ∑ c ∈ Bj, |bondEnergy R W₃ V j c - bondEnergy R W₁ V j c - bondEnergy R W₂ V j c +
        bondEnergy R (zeroChart F) V j c - inner ℝ (fitLinear R W₁ j c) (fitLinear R W₂ j c)| ≤
      C₀ * s * (1 / (F.blockSide : ℝ)) ^ (F.top - (j + 1)) * (bondMainConst F.blockSide * (B₁ * B₂)) := by
  obtain ⟨hl0, hl1, hlM⟩ := inv_pow_bounds (L := F.blockSide) (by exact_mod_cast hodd.pos) (F.top - (j+1))
  let l := (1 / (F.blockSide : ℝ)) ^ (F.top - (j+1))
  let M := (F.blockSide : ℝ) ^ (F.top - (j+1))
  let κ := C₀ * s * l ^ 3
  let K := 200000 * (F.blockSide : ℝ) ^ 2
  have ht0 := dir.T_nonneg
  have ht : 8 * T ≤ κ := dir.tiny _ (Nat.sub_le _ _)
  have hk : 0 ≤ κ := by linarith
  let dev (W : ChainChart F) := levelDeviation R (realChart W) j
  let H := bondHullField (dev W₃ - (dev W₁ + dev W₂))
  let G (W : ChainChart F) := fitSize R W j
  let e (W : ChainChart F) := fitError R W j
  refine (Finset.sum_le_sum_of_subset_of_nonneg hBj fun _ _ _ => abs_nonneg _).trans ?_
  refine le_trans (b := ∑ c ∈ innerBonds D (j+1),
    (9 * κ * H c.1 c.2 + (320 * K + 10) * κ * (G W₁ c.1 c.2 * G W₂ c.1 c.2) +
      4 * (e W₁ c.1 c.2 * G W₂ c.1 c.2) + 2 * (G W₁ c.1 c.2 * e W₂ c.1 c.2)))
    (Finset.sum_le_sum fun c hc => mixed_fit_le hodd V hV ref dir hj hc) ?_
  · have hτ : T ≤ κ := by linarith
    obtain ⟨-,u1,e1⟩ := fit_bounds hodd hD hθ dir.B₁_nonneg dir.bound₁ dir.dev₁ dir.coarse₁
      top.nu₁ top.lin₁ hj ht0 (by linarith only [dir.T_le]) hτ
    obtain ⟨-,u2,e2⟩ := fit_bounds hodd hD (θ := -θ) (by rwa [abs_neg]) dir.B₂_nonneg dir.bound₂ dir.dev₂ dir.coarse₂
      top.nu₂ top.lin₂ hj ht0 (by linarith only [dir.T_le]) hτ
    have hH := sum_bondHullField_le hodd hD p hj (u := dev W₃ - (dev W₁ + dev W₂)) (dir.second j hj)
    have hG := sum_product_le_of_weighted_bounds hodd u1 u2
    have h1 := sum_product_le_of_weighted_bounds hodd e1 u2
    have h2 := sum_product_le_of_weighted_bounds hodd u1 e2
    have hκ : κ * M ^ 2 = C₀ * s * l := by
      change l * M = 1 at hlM; unfold κ
      rw [show l ^ 3 = l * l ^ 2 by ring, ← mul_assoc, mul_assoc _ (l ^ 2), ← mul_pow, hlM, one_pow, mul_one]
    change _ ≤ C₀ * s * l * _; rw [← hκ]
    have hk0 : 0 ≤ K := by unfold K; positivity
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold bondMainConst; linear_combination 9 * κ * hH + (320 * K + 10) * κ * hG + 4 * h1 + 2 * h2
end YangMills.Construction.TopLevelTerms
end
