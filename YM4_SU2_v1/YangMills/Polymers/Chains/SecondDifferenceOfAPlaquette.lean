import YangMills.Polymers.Frames.LogarithmOfAMovedExponentialProof
import YangMills.Polymers.Defects.TermsOfSmallCoordinatesProof
import YangMills.Polymers.Chains.VariationsAlongAMisfit
import YangMills.Polymers.Chains.CellContexts
namespace YangMills.Construction.PlaquetteSecondDifference
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions ComplexDifferences SecondDifferences
theorem ofQuat_sub_eq (p q : ℍ[ℝ]) : ofQuat (p - q) = ofQuat p - ofQuat q := ofQuatRingHom.map_sub p q
theorem norm_expUnit_second_diff_le {ξ η : imaginaryQuaternions} (hξ : ‖(ξ : ℍ[ℝ])‖ ≤ 1 / 4000)
    (hη : ‖(η : ℍ[ℝ])‖ ≤ 1 / 4000) : ‖((expUnit (ξ + η) : UnitQuaternion) : ℍ[ℝ]) -
    (expUnit ξ : UnitQuaternion) - (expUnit η : UnitQuaternion) + 1‖ ≤ 8256 * ‖(ξ : ℍ[ℝ])‖ * ‖(η : ℍ[ℝ])‖ := by
  have h := norm_unitExp_second_diff_le (y := 0) (e₁ := ofQuat (ξ : ℍ[ℝ])) (e₂ := ofQuat (η : ℍ[ℝ]))
    (by simp) (by rwa [norm_ofQuat]) (by rwa [norm_ofQuat])
  rw [norm_ofQuat, norm_ofQuat, zero_add, zero_add, unitExp_zero, ← ofQuat_add] at h
  have e (x : imaginaryQuaternions) : unitExp (ofQuat (x : ℍ[ℝ])) = ofUnit (expUnit x) := by
    rw [← unitExp_complexifiedImaginary_zero, complexifiedImaginary_zero]
  have es : unitExp (ofQuat ((ξ : ℍ[ℝ]) + η)) = ofUnit (expUnit (ξ + η)) := e (ξ + η); rw [e ξ, e η, es] at h
  rwa [← norm_ofQuat (_ + (1 : ℍ[ℝ])), ofQuat_add, ofQuat_one, ofQuat_sub_eq, ofQuat_sub_eq]
end YangMills.Construction.PlaquetteSecondDifference

namespace YangMills.Construction.RealChartTerms
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexLevels ComplexContours ComplexRemainders ComplexDifferences ComplexifiedQuaternions
  PlaquetteSecondDifference LatticePaths
variable {F : BlockFrame} {j : ℕ}
theorem levelDeviation_zeroChart (hodd : Odd F.blockSide) (R : F.FieldChain) (j : ℕ) :
    levelDeviation R (realChart (zeroChart F)) j = 0 := funext fun x => funext fun i => by
  rw [levelDeviation_realChart, _root_.YangMills.Construction.BlockAverages.ChartFits.chartField_zeroChart hodd, ofUnit_mul_inv, sub_self]
  rfl
end YangMills.Construction.RealChartTerms

namespace YangMills.Construction.RealDirections
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions ComplexDifferences ComplexLevels LevelRecursion HullBounds
  ComplexRemainders PlaquetteSecondDifference RealChartTerms WeightedAverages.Chains BlockLines
variable {F : BlockFrame} {j : ℕ}
theorem weightedScaleNorm_add_le (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) {P : ℕ} (hP : 1 ≤ P) (m : ℕ)
    (f g : F.Site m → Fin 4 → ℝ) : weightedScaleNorm D p θ P m (fun x d => f x d + g x d) ≤
      weightedScaleNorm D p θ P m f + weightedScaleNorm D p θ P m g := by
  simp only [weightedScaleNorm, mul_add]; exact finsetLpNorm_add_le hP _ _ _
theorem weightedScaleNorm_nonneg' (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (P m : ℕ) (f : F.Site m → Fin 4 → ℝ) :
    0 ≤ weightedScaleNorm D p θ P m f := finsetLpNorm_nonneg _ _ _
theorem weightedScaleNorm_two_bondHullSum_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {m : ℕ} (hm : m < F.top) {g : F.Site m → Fin 4 → ℝ}
    (hg : ∀ x d, 0 ≤ g x d) {Y : ℝ} (hY : weightedScaleNorm D p θ 4 m g ≤ Y) :
    weightedScaleNorm D p θ 2 (m + 1) (fun y d => bondHullSum (y, d) g) ≤
      5 * (F.blockSide : ℝ) ^ (F.top - (m + 1)) * (hullFactor F.blockSide * Y) := by
  refine (_root_.YangMills.Construction.LevelRecursion.weightedScaleNorm_two_le_four hodd hD p θ (m + 1) _).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (weightedScaleNorm_bondHullSum_le hodd hθ hm p 4 (by norm_num) hg).trans
    (mul_le_mul_of_nonneg_left hY (ComplexCells.hullFactor_nonneg F.blockSide))
end YangMills.Construction.RealDirections

namespace YangMills.Construction.LinearLevels
open scoped Quaternion Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions ComplexContours ComplexRemainders ComplexLevels ComplexDifferences
  ComplexChainStep RealDirections PlaquetteSecondDifference RealChartTerms HullBounds LevelRecursion
variable {F : BlockFrame} {j : ℕ}
theorem transportedAverage_ofQuat (A : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) :
    transportedAverage A (fun x i => ofQuat (f x i)) c = ofQuat (parallelAverage A f c) := by
  simp only [transportedAverage, parallelAverage, blockContourMean, ofQuat_smul, ofQuat_sum, CellSpans.conjByUnit_ofQuat,
    contourWeight]
theorem purePart_transportedAverage_linearPart (A : F.FieldChain) (V : ChainChart F) (m : ℕ)
    (c : F.Site (m + 1) × Fin 4) : purePart (transportedAverage (A m) (fun x i => ofQuat (linearPart A V m x i)) c) =
      ofQuat (parallelAverage (A m) (linearPart A V m) c) := by
  have h : (fun x i => pureComponent (linearPart A V m x i)) = linearPart A V m := funext fun x => funext fun i =>
    pureComponent_linearPart A V m x i
  rw [transportedAverage_ofQuat, purePart_ofQuat]
  change ofQuat (pureComponent _) = _; rw [pureComponent_parallelAverage, h]
theorem norm_conjByUnit_sub_le (g : UnitQuaternion) (z : ComplexQuat) :
    ‖conjByUnit g z - z‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ * ‖z‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z * ofUnit g⁻¹) _).trans ?_
  rw [conjByUnit, ← sub_mul, norm_mul_ofUnit, ← sub_one_mul, ← mul_sub_one]
  exact (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans
    (le_of_eq (by rw [ContourMean.norm_ofUnit_gap, ContourMean.norm_ofUnit_gap, norm_coe_inv_sub_one]; ring))
theorem norm_ofUnit_expUnit_sub_one_sub_le {x : imaginaryQuaternions} (hx : ‖(x : ℍ[ℝ])‖ ≤ 1) :
    ‖ofUnit (expUnit x) - 1 - ofQuat (x : ℍ[ℝ])‖ ≤ ‖(x : ℍ[ℝ])‖ ^ 2 := by
  rw [ofUnit, ← ofQuat_one, ← ofQuat_sub_eq, ← ofQuat_sub_eq, norm_ofQuat]
  exact expUnit_linear_remainder_le_sq x hx
section Steps
variable (hodd : Odd F.blockSide) (A : F.FieldChain) (V : ChainChart F) {σ t : ℝ}
include hodd
theorem norm_linearizedUnit_sub_linearPart_le (hj : j + 1 ≤ F.top) {c : F.Site (j + 1) × Fin 4} (hσ : σ ≤ 1 / 64)
    (href : ContoursCloseAt (A j) c σ)
    (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c (levelDeviation A (realChart V) j) ≤ 1 / 1024) :
    max ‖linearizedUnit (A j) c (levelDeviation A (realChart V) j) - 1 -
        ofQuat (parallelAverage (A j) (linearPart A V j) c)‖
      ‖liftedBondMean (A j) c (levelDeviation A (realChart V) j) * ofUnit (polarUnit (contourAverage (A j) c))⁻¹ -
        ((‖contourAverage (A j) c‖ : ℝ) : ℂ) • (1 : ComplexQuat) -
        ofQuat (parallelAverage (A j) (linearPart A V j) c)‖ ≤
      lineBlockAverage (fun x d => ‖levelDeviation A (realChart V) j x d - ofQuat (linearPart A V j x d)‖) c +
        200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c (levelDeviation A (realChart V) j) ^ 2 +
          σ * bondHullNorm c (levelDeviation A (realChart V) j)) := by
  set y := levelDeviation A (realChart V) j with hyd
  obtain ⟨-, hu, -, hm⟩ := remainder_bounds hodd hj hσ hy href
  let P := purePart (transportedAverage (A j) y c)
  let Q := ofQuat (parallelAverage (A j) (linearPart A V j) c)
  have hPQ : ‖P - Q‖ ≤ lineBlockAverage (fun x d => ‖y x d - ofQuat (linearPart A V j x d)‖) c := by
    unfold P Q; rw [← purePart_transportedAverage_linearPart, ← purePart_sub, ← transportedAverage_sub]
    exact (norm_purePart_le _).trans (norm_transportedAverage_le _ _ c)
  refine max_le ?_ ?_
  · rw [linearizedUnit_eq_unitPart_mul_polarUnit_inv]
    exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans ((add_le_add hu hPQ).trans_eq (add_comm _ _))
  · exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans ((add_le_add hm hPQ).trans_eq (add_comm _ _))
theorem norm_levelDeviation_sub_linearPart_succ_le (hj : j + 1 < F.top) {c : F.Site (j + 1) × Fin 4}
    (hσ : σ ≤ 1 / 64) (href : ContoursCloseAt (A j) c σ)
    (hy : 8 * (F.blockSide : ℝ) * bondHullNorm c (levelDeviation A (realChart V) j) ≤ 1 / 1024)
    (hK : 200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c (levelDeviation A (realChart V) j) + σ) ≤ 1)
    (hcoarse : ‖(V.coarse j c.1 c.2 : ℍ[ℝ])‖ ≤ 1) :
    ‖levelDeviation A (realChart V) (j + 1) c.1 c.2 - ofQuat (linearPart A V (j + 1) c.1 c.2)‖ ≤
      lineBlockAverage (fun x d => ‖levelDeviation A (realChart V) j x d - ofQuat (linearPart A V j x d)‖) c +
        (‖(V.coarse j c.1 c.2 : ℍ[ℝ])‖ ^ 2 +
          2 * ‖(V.coarse j c.1 c.2 : ℍ[ℝ])‖ * bondHullNorm c (levelDeviation A (realChart V) j) +
          4 * ‖((referenceDefect A j c : UnitQuaternion) : ℍ[ℝ]) - 1‖ *
            bondHullNorm c (levelDeviation A (realChart V) j) +
          200000 * (F.blockSide : ℝ) ^ 2 * (bondHullNorm c (levelDeviation A (realChart V) j) ^ 2 +
              σ * bondHullNorm c (levelDeviation A (realChart V) j))) := by
  have hdev := levelDeviation_succ A (realChart V) c
  have hlin := (le_max_left _ _).trans (norm_linearizedUnit_sub_linearPart_le hodd A V hj.le hσ href hy)
  have hone := (ComplexBondTerms.unit_sqrt_bounds hodd hj.le hσ href hy hK).2.1
  set y := levelDeviation A (realChart V) j with hyd
  set Pu := linearizedUnit (A j) c y with hPu
  set T := parallelAverage (A j) (linearPart A V j) c with hT
  set μ := referenceDefect A j c with hμ
  set x := V.coarse j c.1 c.2 with hx
  have hsrc : levelSource (realChart V) j c.1 c.2 = ofUnit (expUnit x) := unitExp_complexifiedImaginary_zero x
  have hlinF : linearPart A V (j + 1) c.1 c.2 = T + (x : ℍ[ℝ]) := by simp only [if_pos hj, linearPart]; rfl
  rw [hdev, hsrc, hlinF, ofQuat_add, add_comm (ofQuat T)]
  refine (norm_mul_linear_remainder_le _ _ _ _).trans ?_
  have e : conjByUnit μ Pu - 1 = conjByUnit μ (Pu - 1) := by rw [conjByUnit_sub, conjByUnit_one]
  rw [e, norm_conjByUnit, ContourMean.norm_ofUnit_gap]
  have hc := (norm_conjByUnit_sub_le μ (Pu - 1)).trans (mul_le_mul_of_nonneg_left hone (by positivity))
  have hc' := (norm_sub_le_norm_sub_add_norm_sub (conjByUnit μ (Pu - 1)) (Pu - 1) (ofQuat T)).trans (add_le_add hc hlin)
  exact (add_le_add (add_le_add (norm_ofUnit_expUnit_sub_one_sub_le hcoarse) hc')
    (mul_le_mul (SmallCellTerms.norm_coe_expUnit_sub_one_le x) hone (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring)
end Steps
theorem inv_pow_bounds {L : ℝ} (hL1 : 1 ≤ L) (e : ℕ) : 0 ≤ (1 / L) ^ e ∧ (1 / L) ^ e ≤ 1 ∧ (1 / L) ^ e * L ^ e = 1 :=
  ⟨by positivity, pow_le_one₀ (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ hL1),
    by rw [← mul_pow, one_div, inv_mul_cancel₀ (by linarith), one_pow]⟩
def topErrorCold (L : ℕ) : ℝ := 10 + 2 * (3 + 5 * (4 + 2 * (200000 * (L : ℝ) ^ 2)) * (hullFactor L * 24))
/-- Track the unit for the action and the unnormalised mean for the top response. -/
noncomputable def topLinearError (A : F.FieldChain) (V : ChainChart F) (y : F.Site (F.depth + 1)) (d : Fin 4) : ℝ :=
  let c := (y, d); let ν := linearPart A V (F.depth + 1) y d
  let w := (polarUnit (contourAverage (A F.depth) c))⁻¹
  max ‖((bondAverageGap A V F.depth c : UnitQuaternion) : ℍ[ℝ]) - 1 - ν‖
    ‖gaugedBondAverage A V F.depth c * (w : ℍ[ℝ]) - contourAverage (A F.depth) c * (w : ℍ[ℝ]) - ν‖
theorem weightedScaleNorm_topLinearError_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    {D : Finset F.Cell} (hD : D.card ≤ 81) (p : F.Site 0)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {A : F.FieldChain} {V : ChainChart F} {C₀ s T Bd : ℝ}
    (hC : 0 ≤ C₀) (hs : 0 ≤ s) (hnear : ContoursNearUnit A D C₀ s) (hσ : C₀ * s ≤ 1 / 64) (hT0 : 0 ≤ T)
    (hT1 : 200000 * (F.blockSide : ℝ) ^ 2 * (T + C₀ * s) ≤ 1) (hT2 : 8 * (F.blockSide : ℝ) * T ≤ 1 / 1024)
    (hTL : T * (F.blockSide : ℝ) ^ F.top ≤ C₀ * s) (hμ : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1),
      ‖((referenceDefect A m c : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
        C₀ * s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (m + 1))) ^ 3)
    (hu : ∀ b ∈ innerBonds D 0, ‖(V.fine b.1 b.2 : ℍ[ℝ])‖ ≤ T)
    (hcoarse : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1), ‖(V.coarse m c.1 c.2 : ℍ[ℝ])‖ ≤ T)
    (hN : ∀ m, m < F.top → ∀ c ∈ innerBonds D (m + 1), bondHullNorm c (levelDeviation A (realChart V) m) ≤ T)
    (hBd : 0 ≤ Bd) (h0 : weightedScaleNorm D p θ 4 0 (fun x i => ‖(V.fine x i : ℍ[ℝ])‖) ≤ Bd)
    (h1 : ∀ m, m + 1 < F.top → weightedScaleNorm D p θ 2 (m + 1) (fun y d => ‖(V.coarse m y d : ℍ[ℝ])‖) ≤ Bd)
    (hY : ∀ m, m < F.top → weightedScaleNorm D p θ 4 m (fun z d => ‖levelDeviation A (realChart V) m z d‖) ≤ 24 * Bd) :
    weightedScaleNorm D p θ 2 (F.depth + 1) (topLinearError A V) ≤ C₀ * s * Bd * topErrorCold F.blockSide := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hF0 : 0 ≤ hullFactor F.blockSide := _root_.YangMills.Construction.ComplexCells.hullFactor_nonneg F.blockSide
  set K := 200000 * (F.blockSide : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  set Ln := (F.blockSide : ℝ) ^ F.top with hLn
  have hT : T ≤ C₀ * s := (le_mul_of_one_le_right hT0 (one_le_pow₀ hL1)).trans hTL
  have hT3 : T ≤ 1 := by linarith
  let Y := 24 * Bd
  have hY0 : 0 ≤ Y := by unfold Y; positivity
  set a : (m : ℕ) → F.Site m → Fin 4 → ℝ :=
    fun m x d => ‖levelDeviation A (realChart V) m x d - ofQuat (linearPart A V m x d)‖ with ha
  let last := topLinearError A V
  let err := Function.update a (F.depth + 1) last
  have below {i} (hi : i < F.top) : err i = a i := Function.update_of_ne hi.ne _ _
  have atTop : err (F.depth + 1) = last := Function.update_self _ _ _
  let q (i : ℕ) (y : F.Site (i + 1)) (d : Fin 4) :=
    if i + 1 < F.top then ‖(V.coarse i y d : ℍ[ℝ])‖ else 0
  let n (i : ℕ) (y : F.Site (i + 1)) (d : Fin 4) := bondHullNorm (y, d) (levelDeviation A (realChart V) i)
  let l (i : ℕ) := (1 / (F.blockSide : ℝ)) ^ (F.top - (i + 1))
  let G (i : ℕ) := 4 * (C₀ * s * l i ^ 3) + K * T + K * (C₀ * s * l i ^ 2)
  -- Linearize both source terms before transporting them.
  let sf (i : ℕ) (y : F.Site (i + 1)) (d : Fin 4) := 3 * T * q i y d + G i * n i y d
  have ha0 : ∀ m x d, 0 ≤ a m x d := fun _ _ _ => norm_nonneg _
  have err0 (i) (x : F.Site i) d : 0 ≤ err i x d := by
    by_cases hi : i = F.depth + 1
    · subst i; rw [atTop]; exact (norm_nonneg _).trans (le_max_left _ _)
    · simpa only [show err i = a i from Function.update_of_ne hi _ _] using ha0 i x d
  have hG0 i : 0 ≤ G i := by unfold G l; positivity
  have hrec (i) (hi : i < F.top) (c) (hc : c ∈ innerBonds D (i + 1)) :
      err (i + 1) c.1 c.2 ≤ lineBlockAverage (err i) c + sf i c.1 c.2 := by
    rw [below hi]
    have hNc := hN i hi c hc; have hsp := contourSpread_le hodd hC hs i
    have hn := bondHullNorm_nonneg c (levelDeviation A (realChart V) i)
    have hkn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNc hn) hK0; rw [hK] at hkn
    by_cases hlt : i + 1 < F.top
    · rw [below hlt]; have hq := hcoarse i hlt c hc
      have hcK := (mul_le_mul_of_nonneg_left (add_le_add hNc hsp) hK0).trans hT1
      refine (norm_levelDeviation_sub_linearPart_succ_le hodd A V hlt (σ := contourSpread F C₀ s i)
        (hsp.trans hσ) (hnear i hlt.le c hc) (by nlinarith) hcK (hq.trans hT3)).trans (add_le_add le_rfl ?_)
      have hq' := norm_nonneg (V.coarse i c.1 c.2 : ℍ[ℝ])
      simp only [sf, G, l, q, n, contourSpread, hK, if_pos hlt]
      nlinarith only [mul_le_mul_of_nonneg_right hq hq', mul_le_mul_of_nonneg_right hNc hq',
        mul_le_mul_of_nonneg_right (hμ i hlt c hc) hn, hkn]
    · have he : i = F.depth := Nat.succ.inj (show i + 1 = F.top from le_antisymm hi (le_of_not_gt hlt))
      subst i; rw [atTop]
      have linear : linearPart A V (F.depth + 1) c.1 c.2 = parallelAverage (A F.depth) (linearPart A V F.depth) c := by
        simp only [if_neg hlt, add_zero, linearPart]
      have key := norm_linearizedUnit_sub_linearPart_le hodd A V (j := F.depth) (c := c)
        (σ := contourSpread F C₀ s F.depth) le_rfl (hsp.trans hσ) (hnear F.depth le_rfl c hc) (by nlinarith)
      rw [linearizedUnit_realChart (j := F.depth), liftedBondMean_realChart (j := F.depth)] at key
      simp only [last, topLinearError, linear]
      have hu (g : UnitQuaternion) (v : ℍ[ℝ]) : ‖(g : ℍ[ℝ]) - 1 - v‖ = ‖ofUnit g - 1 - ofQuat v‖ := by
        rw [← norm_ofQuat, ofQuat_sub_eq, ofQuat_sub_eq, ofQuat_one, ofUnit]
      have hm (u r v : ℍ[ℝ]) : ‖u * ((polarUnit r)⁻¹ : UnitQuaternion) - r * ((polarUnit r)⁻¹ : UnitQuaternion) - v‖ =
            ‖ofQuat u * ofUnit (polarUnit r)⁻¹ - ((‖r‖ : ℝ) : ℂ) • (1 : ComplexQuat) - ofQuat v‖ := by
        rw [← norm_ofQuat, ofQuat_sub_eq, ofQuat_sub_eq, ofQuat_mul, ofQuat_mul,
          ← ofQuat_mul_ofUnit_polarUnit_inv r] <;> rfl
      rw [hu, hm]; refine key.trans (add_le_add le_rfl ?_)
      simp only [sf, G, l, q, n, contourSpread, hK, if_neg hlt,
        show F.top - (F.depth + 1) = 0 from Nat.sub_self _, pow_zero, one_pow, mul_zero, zero_add, mul_one]
      nlinarith only [hkn, mul_nonneg (mul_nonneg hC hs) hn]
  set B := 3 * T * Bd + 5 * (4 + 2 * K) * (C₀ * s) * (hullFactor F.blockSide * Y) with hB
  have hB0 : 0 ≤ B := by positivity
  have hBi (i) (hi : i + 1 ≤ F.top) : weightedScaleNorm D p θ 2 (i + 1) (sf i) ≤ B := by
    have hq : weightedScaleNorm D p θ 2 (i + 1) (q i) ≤ Bd := by
      by_cases hin : i + 1 < F.top
      · simpa only [q, if_pos hin] using h1 i hin
      · simpa only [q, if_neg hin, weightedScaleNorm, mul_zero, finsetLpNorm_zero (P := 2) (by decide)] using hBd
    set M := (F.blockSide : ℝ) ^ (F.top - (i + 1)) with hM
    obtain ⟨hl0, hl1, hlM⟩ := inv_pow_bounds hL1 (F.top - (i + 1))
    have hnl := weightedScaleNorm_two_bondHullSum_le hodd hD p hθ hi
      (g := fun z d => ‖levelDeviation A (realChart V) i z d‖) (fun _ _ => norm_nonneg _) (hY i hi)
    refine (weightedScaleNorm_add_le D p θ (by decide : 1 ≤ 2) (i + 1)
      (fun y d => 3 * T * q i y d) (fun y d => G i * n i y d)).trans ?_
    rw [weightedScaleNorm_const_mul (by decide : 1 ≤ 2) _ _ _ _ (q i) (by positivity : 0 ≤ 3 * T),
        weightedScaleNorm_const_mul (by decide : 1 ≤ 2) _ _ _ _ (n i) (hG0 i)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity)) (mul_le_mul_of_nonneg_left hnl (hG0 i))).trans ?_
    have hG : G i * M ≤ (4 + 2 * K) * (C₀ * s) := by
      have hpow {k : ℕ} (hk : k ≠ 0) : C₀ * s * l i ^ k * M ≤ C₀ * s := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_of_le_one hl0 hl1 hk) (mul_nonneg hC hs))
          (by positivity : 0 ≤ M)).trans_eq ?_
        rw [mul_assoc, hlM, mul_one]
      have ht := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.sub_le F.top (i + 1))) hT0).trans hTL
      unfold G; linear_combination 4 * hpow (k := 3) (by decide) + K * hpow (k := 2) (by decide) + K * ht
    rw [hB]; unfold Y; linear_combination 5 * (hullFactor F.blockSide * (24 * Bd)) * hG
  have hbase := baseTransport_norm_le hodd h2 D p hθ (a 0) (ha0 0) (F.depth + 1) le_rfl 2 (Or.inr rfl)
  have hw := weightedScaleNorm_le_of_recursion hodd h2 D p hθ err err0 hB0 2 (Or.inr rfl)
    (F.depth + 1) le_rfl (fun i hi _ => ⟨sf i, hBi i hi, hrec i hi⟩)
  rw [atTop, below (show 0 < F.top from Nat.succ_pos _)] at hw
  have h00 : weightedScaleNorm D p θ 2 0 (a 0) ≤ 5 * Ln * (T * Bd) := by
    have e : (F.blockSide : ℝ) ^ (F.top - 0) = Ln := by simp [hLn]
    have s1 := LevelRecursion.weightedScaleNorm_two_le_four hodd hD p θ 0 (a 0); rw [e] at s1
    refine s1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine le_trans (ComplexCells.weightedScaleNorm_le_mul hodd p θ (by norm_num) 0 (κ := T) hT0 (fun b hb => ?_)
      (fun c _ => norm_nonneg _)) (mul_le_mul_of_nonneg_left h0 hT0)
    rw [abs_of_nonneg (ha0 _ _ _)]
    simp only [ha, levelDeviation_realChart, chartField, ofUnit_mul, mul_assoc, ofUnit_mul_inv, mul_one]
    refine (norm_ofUnit_expUnit_sub_one_sub_le ((hu b hb).trans hT3)).trans ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (hu b hb) (norm_nonneg _)
  change weightedScaleNorm D p θ 2 (F.depth + 1) last ≤ _
  refine (hw.trans (add_le_add hbase le_rfl)).trans ?_; rw [hB]
  unfold Y topErrorCold; linear_combination 2 * h00 + 6 * Bd * hT + 10 * Bd * hTL
end YangMills.Construction.LinearLevels
