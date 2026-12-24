import YangMills.Polymers.Chains.DifferencesAreNearlyFlatProof
import YangMills.Polymers.Chains.PlaquettesNearACell

noncomputable section
namespace YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def smoothWeightCurlCommutatorStatement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ θ₀ δ₀ : ℝ, 0 < θ₀ ∧ θ₀ ≤ 1 / 8 ∧ 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧
    ∀ (F : BlockFrame) (S : Finset F.Cell) (R : F.GaugeField 0), Odd F.blockSide → 5 ≤ F.blockSide →
      ∀ (φ : F.Cell → ℝ) (θ δ : ℝ) (p : F.Site 0), |θ| ≤ θ₀ → 0 ≤ δ → δ ≤ δ₀ →
        (∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') → ∃ ω : F.Site 0 → ℝ, (∀ x, 0 < ω x) ∧
          (∀ x ∈ sitesOfCells S 0, Real.exp (-δ) * classWeight F φ θ p 0 x ≤ ω x ∧
            ω x ≤ Real.exp δ * classWeight F φ θ p 0 x) ∧
          ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, ∑ q ∈ plaquettesOver S S 0, ((ω q.1)⁻¹ *
                ‖linearizedCurl R (fun x i => (ω x ^ 2) • u x i) q - (ω q.1 ^ 2) • linearizedCurl R u q‖) ^ 2 ≤
              ε ^ 2 * weightedBondL2Norm S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x)
                (fun x i => u x i) ^ 2

namespace SmoothWeightCurl
alias scaleRadius_pos := _root_.YangMills.Construction.CoordinateSeminorms.scaleRadius_pos
/-- The McShane extension from all cell centres. Using the full lattice
makes the smoothing independent of the region on which we test the curl. -/
def slowExponent (φ : F.Cell → ℝ) (del : ℝ) (x : F.Site 0) : ℝ :=
  ⨅ y : F.Cell, φ y + del * ((baseDistance x (baseSite y) : ℝ) / (F.blockSide : ℝ) ^ F.top)
theorem slowExponent_bounds (hodd : Odd F.blockSide) (φ : F.Cell → ℝ) (del : ℝ)
    (hdel : 0 ≤ del) (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y') (x : F.Site 0) :
    |slowExponent φ del x - φ (enclosingCell x)| ≤ del ∧
      ∀ x' : F.Site 0, (∀ y : F.Cell, baseDistance x (baseSite y) ≤ baseDistance x' (baseSite y) + 1) →
        slowExponent φ del x ≤ slowExponent φ del x' + del / (F.blockSide : ℝ) ^ F.top := by
  let N := (F.blockSide : ℝ) ^ F.top
  have hN : 0 < N := blockScale_pos F hodd.pos
  let z := enclosingCell x
  let f (y : F.Cell) := φ y + del * ((baseDistance x (baseSite y) : ℝ) / N)
  have low (y) : φ z - del ≤ f y := by
    have hd : (cellSupDist z y : ℝ) ≤ baseDistance x (baseSite y) / N + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hN, sub_mul, one_mul, sub_le_iff_le_add]
      unfold N z; exact_mod_cast CellDistances.cellSupDist_mul_le_baseDistance_add hodd (Nat.zero_le _) x y
    unfold f; linarith only [(abs_le.mp (hφ z y)).2, mul_le_mul_of_nonneg_left hd hdel]
  have hb : BddBelow (Set.range f) := ⟨_, Set.forall_mem_range.mpr low⟩
  have eval (y) : slowExponent φ del x ≤ f y := ciInf_le hb y
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, fun x' h => ?_⟩
  · rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg]; exact le_ciInf low
  · refine sub_le_iff_le_add'.mpr ((eval z).trans (add_le_add le_rfl (mul_le_of_le_one_right hdel ?_)))
    rw [div_le_one hN]
    have hd := CellDistances.baseDistance_le_cellSupDist_add_one_mul hodd (Nat.zero_le _) x z
    rw [show enclosingCell x = z from rfl, BlockLines.cellSupDist_self] at hd; norm_num at hd
    unfold N; exact_mod_cast hd
  · apply sub_le_iff_le_add.mp; unfold slowExponent
    refine le_ciInf fun y => sub_le_iff_le_add.mpr ((eval y).trans ?_)
    have hd : (baseDistance x (baseSite y) : ℝ) ≤ baseDistance x' (baseSite y) + 1 := by exact_mod_cast h y
    have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hdel) hN.le
    rw [mul_add, mul_one, add_div, mul_div_assoc, mul_div_assoc] at hle
    exact (add_le_add le_rfl hle).trans_eq (add_assoc _ _ _).symm
theorem exp_le_one_add_two_mul (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : Real.exp u ≤ 1 + 2 * u := by
  have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := u) (by rw [abs_of_nonneg h0]; linarith))).2
  rw [abs_of_nonneg h0] at h; linarith
def slowWeight (φ : F.Cell → ℝ) (del θ : ℝ) (p : F.Site 0) (x : F.Site 0) : ℝ :=
  Real.exp (slowExponent φ del x) * (scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top) ^ (-θ)
theorem slowWeight_pos (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (del θ : ℝ)
    (p x : F.Site 0) : 0 < slowWeight φ del θ p x := by
  simp only [slowWeight]; positivity [scaleRadius_pos hL 0 p x]
/-- Interpolate exponential weights along a chord. In the curl estimate both
weights are smooth. For the block average the input can carry an additional
multiplicative error of exp(±B) relative to the reference weight. -/
theorem square_difference_le {u v w A B T L : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : u = v * Real.exp A) (hw : Real.exp (-B) * u ≤ w ∧ w ≤ Real.exp B * u)
    (hT : 0 ≤ T) (h1 : T ≤ 1) (h : |A| + 2 * B ≤ T * L) : |w ^ 2 - v ^ 2| ≤ v * u * (2 * T * (Real.exp L - 1)) := by
  let e := Real.log (w / u)
  have hw0 := div_pos ((mul_pos (Real.exp_pos _) hu).trans_le hw.1) hu
  have he : |e| ≤ B := abs_le.mpr ⟨(Real.le_log_iff_exp_le hw0).mpr ((le_div_iff₀ hu).mpr hw.1),
      (Real.log_le_iff_le_exp hw0).mpr ((div_le_iff₀ hu).mpr hw.2)⟩
  have id : w ^ 2 - v ^ 2 = v * u * (Real.exp (A + 2 * e) - Real.exp (-A)) := by
    have hw' : w = u * Real.exp e := by rw [Real.exp_log hw0, mul_div_cancel₀ _ hu.ne']
    rw [hw', ha, Real.exp_add, Real.exp_neg, two_mul e, Real.exp_add]; field_simp
  have chord {x y : ℝ} (hx : |x| ≤ T * L) (hy : |y| ≤ T * L) : Real.exp x - Real.exp y ≤ 2 * T * (Real.exp L - 1) := by
    have hc := convexOn_exp.2 (Set.mem_univ L) (Set.mem_univ 0) hT (sub_nonneg.mpr h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    linarith only [hc, Real.exp_le_exp.mpr ((le_abs_self x).trans hx), (abs_le.mp hy).1,
      Real.add_one_le_exp y, mul_le_mul_of_nonneg_left (Real.add_one_le_exp L) hT]
  have hx : |A + 2 * e| ≤ T * L :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  have hy : |-A| ≤ T * L := by rw [abs_neg]; linarith [(abs_nonneg _).trans he]
  rw [id, abs_mul, abs_of_pos (mul_pos hv hu)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨chord hx hy, chord hy hx⟩) (by positivity)
theorem weighted_term_le (hodd : Odd F.blockSide) (φ : F.Cell → ℝ) (del θ : ℝ)
    (p : F.Site 0) (hdel : 0 ≤ del) (hdel8 : del ≤ 1 / 8) (hτ : del + 2 * |θ| ≤ 1)
    (hφ : ∀ y y', |φ y - φ y'| ≤ del * cellSupDist y y') (x : F.Site 0) (j : Fin 4)
    (hcmp : slowWeight φ del θ p (x + unitStep 0 j) ≤ Real.exp del * classWeight F φ θ p 0 (x + unitStep 0 j)) :
    (slowWeight φ del θ p x)⁻¹ * |slowWeight φ del θ p (x + unitStep 0 j) ^ 2 - slowWeight φ del θ p x ^ 2| ≤
      5 * (del + 2 * |θ|) * (classWeight F φ θ p 0 (x + unitStep 0 j) / scaleRadius F 0 p (x + unitStep 0 j)) := by
  have hL := hodd.pos
  set y := x + unitStep 0 j; set ρx := scaleRadius F 0 p x with hρx
  set ρy := scaleRadius F 0 p y with hρy
  have hρx1 : 1 ≤ ρx := by simpa using WeightedAverages.Chains.pow_le_scaleRadius (Nat.zero_le F.top) hL p x
  have hρy1 : 1 ≤ ρy := by simpa using WeightedAverages.Chains.pow_le_scaleRadius (Nat.zero_le F.top) hL p y
  have hρyN : ρy ≤ (F.blockSide : ℝ) ^ F.top := min_le_left _ _
  obtain ⟨hr1, hr2⟩ : ρy ≤ ρx + 1 ∧ ρx ≤ ρy + 1 := WeightedAverages.Chains.scaleRadius_step_add x (j, true) p
  have hρx0 : 0 < ρx := by linarith
  have hρy0 : 0 < ρy := by linarith
  have step (c : F.Cell) := WeightedAverages.Chains.baseDistance_step x (j, true) (baseSite c)
  have ha1 := (slowExponent_bounds hodd φ del hdel hφ y).2 x (fun c => (step c).1)
  have ha2 := (slowExponent_bounds hodd φ del hdel hφ x).2 y (fun c => (step c).2)
  set a := slowExponent φ del y - slowExponent φ del x with ha
  have hab : |a| ≤ del / (F.blockSide : ℝ) ^ F.top := by
    rw [abs_le]
    constructor <;> linarith
  set r := ρy / ρx with hr
  have hr0 : 0 < r := by positivity
  have hlogabs : |Real.log r| ≤ 2 / ρy := by
    refine abs_le.2 ⟨?_, (Real.log_le_sub_one_of_pos hr0).trans ?_⟩
    · rw [neg_le, ← Real.log_inv]; refine (Real.log_le_sub_one_of_pos (inv_pos.2 hr0)).trans ?_
      rw [hr, inv_div, div_sub_one hρy0.ne']; exact div_le_div_of_nonneg_right (by linarith) hρy0.le
    · rw [hr, div_sub_one hρx0.ne', div_le_div_iff₀ hρx0 hρy0]
      nlinarith [mul_le_mul_of_nonneg_right hr1 hρy0.le]
  set z := a - θ * Real.log r with hz
  have hzb : |z| ≤ (del + 2 * |θ|) / ρy := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, add_div, mul_comm 2, mul_div_assoc]
    exact add_le_add (hab.trans (div_le_div_of_nonneg_left hdel hρy0 hρyN))
      (mul_le_mul_of_nonneg_left hlogabs (abs_nonneg _))
  have hωy : slowWeight φ del θ p y = slowWeight φ del θ p x * Real.exp z := by
    simp only [slowWeight, ← hρx, ← hρy, Real.rpow_def_of_pos (by positivity : 0 < ρx / (F.blockSide : ℝ) ^ F.top),
      Real.rpow_def_of_pos (by positivity : 0 < ρy / (F.blockSide : ℝ) ^ F.top), ← Real.exp_add]
    rw [hz, ha, hr, Real.log_div hρy0.ne' hρx0.ne', Real.log_div hρy0.ne' (by positivity),
      Real.log_div hρx0.ne' (by positivity)]
    congr 1; ring
  have hsmall : |z| ≤ 1 := hzb.trans ((div_le_self (by positivity) hρy1).trans hτ)
  have hx := slowWeight_pos hL φ del θ p x
  have hy₀ := slowWeight_pos hL φ del θ p y
  have hcmp' : slowWeight φ del θ p y ≤ 5 / 4 * classWeight F φ θ p 0 y :=
    hcmp.trans (mul_le_mul_of_nonneg_right
      (by linarith [exp_le_one_add_two_mul del hdel (by linarith)]) (NearlyFlatDifferences.classWeight_pos hL φ θ p 0 y).le)
  have hh := square_difference_le (w := slowWeight φ del θ p y) (B := 0) (L := 1)
    hy₀ hx hωy (by simp) (abs_nonneg z) hsmall (by simp)
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hx.le)).trans ?_
  rw [← mul_assoc, inv_mul_cancel_left₀ hx.ne']
  have he : 2 * |z| * (Real.exp 1 - 1) ≤ 4 * ((del + 2 * |θ|) / ρy) := by
    linarith only [hzb, mul_le_mul_of_nonneg_left (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) (abs_nonneg z)]
  refine ((mul_le_mul_of_nonneg_left he hy₀.le).trans (mul_le_mul_of_nonneg_right hcmp' (by positivity))).trans_eq ?_
  rw [hρy]; ring
end SmoothWeightCurl
open SmoothWeightCurl in
theorem smoothWeightCurlCommutator : smoothWeightCurlCommutatorStatement := by
  classical
  intro ε hε
  let t := min (1 / 8) (ε / 37); have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht8 : t ≤ 1 / 8 := min_le_left _ _; have htε : t ≤ ε / 37 := min_le_right _ _
  refine ⟨t, t, ht, ht8, ht, ht8, ?_⟩; intro F S R hodd h5 φ θ del p hθ hdel0 hdel1 hφ
  have hτ2 : del + 2 * |θ| ≤ 1 := by linarith
  have hcmp (x) : Real.exp (-del) * classWeight F φ θ p 0 x ≤ slowWeight φ del θ p x ∧
        slowWeight φ del θ p x ≤ Real.exp del * classWeight F φ θ p 0 x := by
    obtain ⟨h1, h2⟩ := abs_le.1 (slowExponent_bounds hodd φ del hdel0 hφ x).1
    have hP : 0 ≤ (scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top) ^ (-θ) := by
      positivity [scaleRadius_pos hodd.pos 0 p x]
    simp only [slowWeight, classWeight]
    constructor <;>
      (rw [← mul_assoc, ← Real.exp_add]
       exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hP)
  refine ⟨slowWeight φ del θ p, fun x => slowWeight_pos hodd.pos φ del θ p x, fun x _ => hcmp x, fun u => ?_⟩
  set ω := slowWeight φ del θ p with hω; set τ := del + 2 * |θ| with hτd
  have hs := CoordinateCutoffs.sum_curl_commutator_le R u (plaquettesOver S S 0) (innerBonds S 0) (fun _ hq =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2.1) (fun _ hq => ColdBelowTop.plaquette_edges_mem_innerBonds
    (Finset.mem_filter.1 hq).1) (fun x => ω x ^ 2) (fun x => (ω x)⁻¹) (fun x => classWeight F φ θ p 0 x /
    scaleRadius F 0 p x) (5 * τ) (fun x => inv_nonneg.2 (slowWeight_pos hodd.pos φ del θ p x).le)
    (fun x i _ _ => weighted_term_le hodd φ del θ p hdel0 (hdel1.trans ht8) hτ2 hφ x i (hcmp _).2)
  rw [weightedBondL2Norm, Real.sq_sqrt (Finset.sum_nonneg fun b _ => by positivity)]
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hτε : (37 * τ) ^ 2 ≤ (3 * ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg τ]
end YangMills.Construction.BlockAverages
end
