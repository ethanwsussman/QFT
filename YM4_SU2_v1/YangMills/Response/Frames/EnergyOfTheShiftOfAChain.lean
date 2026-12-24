import YangMills.Polymers.Chains.WeightChains
import YangMills.Foundations.Analysis.RealClamping
import YangMills.Response.Frames.SumsOverTheSitesOfATorus
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
def weightedNorm {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) : ℝ := Real.sqrt (weightedNormSq u B)
theorem weightedNorm_nonneg {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) : 0 ≤ weightedNorm u B := Real.sqrt_nonneg _
theorem weightedNorm_sq {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) :
    weightedNorm u B ^ 2 = weightedNormSq u B := Real.sq_sqrt (weightedNormSq_nonneg u B)
theorem weightedNorm_add_le {j : ℕ} (u : F.Site j → ℝ) (X Y : LevelForm F j) :
    weightedNorm u (X + Y) ≤ weightedNorm u X + weightedNorm u Y := by
  simp only [weightedNorm, weightedNormSq, ← Finset.sum_product', Pi.add_apply, mul_add]
  exact FinitePowerEstimates.sqrt_sum_sq_add_le _ _ _
theorem abs_weightedInner_le {j : ℕ} (u v : F.Site j → ℝ) (B D : LevelForm F j) :
    |∑ x ∈ allSites F j, ∑ i : Fin 4, (u x * B x i) * (v x * D x i)| ≤ weightedNorm u B * weightedNorm v D := by
  simp only [weightedNorm, weightedNormSq, ← Finset.sum_product']
  rw [← Real.sqrt_mul (by positivity)]; exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem weightedNorm_sub_le {j : ℕ} (u : F.Site j → ℝ) (B D : LevelForm F j) :
    weightedNorm u (B - D) ≤ weightedNorm u B + weightedNorm u D := by
  simpa [sub_eq_add_neg, weightedNorm, weightedNormSq] using weightedNorm_add_le u B (-D)
def IsReadMonotone (U : (j : ℕ) → F.Site j → ℝ) : Prop := ∀ j, j + 1 ≤ F.top → ∀ (y : F.Site (j + 1)) (k l : Fin 4),
    ∀ h ∈ centredCube F.blockSide, ∀ m ∈ Finset.range F.blockSide, ∀ m' ∈ Finset.range F.blockSide, U (j + 1) y ^ 2 ≤
    U j (BlockAverages.refineSite y + siteOfCoords j h + axisOffset j k (m : ℤ) + axisOffset j l (m' : ℤ)) ^ 2
theorem weightedNorm_lineAverage_le (hL : Odd F.blockSide) (hext : ∀ i, 0 < F.extent i)
    {U : (j : ℕ) → F.Site j → ℝ} (hU : IsReadMonotone U) {j : ℕ} (hj : j + 1 ≤ F.top) (X : LevelForm F j) :
    weightedNorm (U (j + 1)) (lineAverage X) ≤ (1 / (F.blockSide : ℝ)) * weightedNorm (U j) X := by
  have h := weightedNormSq_lineAverage_le hL hext hj (U (j + 1)) (U j) X
    (fun i y h hh l hl => by
      simpa [axisOffset_zero] using hU j hj y i i h hh l hl 0 (Finset.mem_range.2 hL.pos))
  unfold weightedNorm; refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (Nat.cast_nonneg _)]
def chainDefect (B : FormChain F) (j : ℕ) : LevelForm F j := iteratedLineAverage (B 0) j - B j
theorem chainDefect_succ (B : FormChain F) (j : ℕ) :
    chainDefect B (j + 1) = lineAverage (chainDefect B j) + chainMisfit B j := by
  simp only [chainDefect, iteratedLineAverage, lineAverage_sub]
  exact (sub_add_sub_cancel _ (lineAverage (B j)) _).symm
def totalMisfit (U : (j : ℕ) → F.Site j → ℝ) (B : FormChain F) : ℝ :=
  ∑ j ∈ Finset.range F.depth, weightedNormSq (U (j + 1)) (chainMisfit B j)
theorem totalMisfit_nonneg (U : (j : ℕ) → F.Site j → ℝ) (B : FormChain F) : 0 ≤ totalMisfit U B :=
  Finset.sum_nonneg fun _ _ => weightedNormSq_nonneg _ _
theorem weightedNorm_chainDefect_le (hL : Odd F.blockSide) (hext : ∀ i, 0 < F.extent i)
    (h3 : 3 ≤ F.blockSide) {U : (j : ℕ) → F.Site j → ℝ} (hU : IsReadMonotone U) (B : FormChain F)
    {j : ℕ} (hj : j ≤ F.depth) : weightedNorm (U j) (chainDefect B j) ≤ 3 / 2 * Real.sqrt (totalMisfit U B) := by
  have hL3 : (3 : ℝ) ≤ F.blockSide := by exact_mod_cast h3
  induction j with
  | zero => simp only [chainDefect, iteratedLineAverage, sub_self, weightedNorm, weightedNormSq]; simp
  | succ j ih =>
    rw [chainDefect_succ]
    have havg := weightedNorm_lineAverage_le hL hext hU (hj.trans F.depth_le_top) (chainDefect B j)
    have hstep := havg.trans (mul_le_mul (one_div_le_one_div_of_le (by norm_num) hL3)
      (ih (by omega)) (weightedNorm_nonneg _ _) (by norm_num))
    have hmis := Finset.single_le_sum (f := fun l => weightedNormSq (U (l + 1)) (chainMisfit B l))
      (fun _ _ => weightedNormSq_nonneg _ _) (Finset.mem_range.mpr (show j < F.depth from hj))
    exact (weightedNorm_add_le _ _ _).trans ((add_le_add hstep (Real.sqrt_le_sqrt hmis)).trans_eq
      (by unfold totalMisfit; ring))
theorem pow_mul_weightedNorm_le (hL : Odd F.blockSide) (hext : ∀ i, 0 < F.extent i)
    (h3 : 3 ≤ F.blockSide) {U : (j : ℕ) → F.Site j → ℝ} (hU : IsReadMonotone U) (B : FormChain F)
    {j : ℕ} (hj : j ≤ F.depth) : (F.blockSide : ℝ) ^ j * weightedNorm (U j) (B j) ≤
      weightedNorm (U 0) (B 0) + 3 / 2 * (F.blockSide : ℝ) ^ j * Real.sqrt (totalMisfit U B) := by
  have contraction : (F.blockSide : ℝ) ^ j * weightedNorm (U j) (iteratedLineAverage (B 0) j) ≤
      weightedNorm (U 0) (B 0) := by
    induction j with
    | zero => simp [iteratedLineAverage]
    | succ j ih =>
      have h := weightedNorm_lineAverage_le hL hext hU (hj.trans F.depth_le_top) (iteratedLineAverage (B 0) j)
      rw [iteratedLineAverage]
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ (j + 1))).trans ?_
      rw [pow_succ, mul_assoc, ← mul_assoc (F.blockSide : ℝ), mul_one_div_cancel (Nat.cast_ne_zero.mpr hL.pos.ne' : (F.blockSide : ℝ) ≠ 0), one_mul]
      exact ih (by omega)
  have h := weightedNorm_sub_le (U j) (iteratedLineAverage (B 0) j) (chainDefect B j)
  rw [show iteratedLineAverage (B 0) j - chainDefect B j = B j by simp [chainDefect]] at h
  have hd := weightedNorm_chainDefect_le hL hext h3 hU B hj
  linarith only [contraction, mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl hd))
    (by positivity : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ j)]

-- Use the same finest-lattice distance at every level. Pullback preserves the
-- centre and spends at most three of the four reserved site spacings.
def nearWeight (Y : F.Cell) (r j : ℕ) (x : F.Site j) : ℝ :=
  if j ≤ F.depth ∧ baseDistance x (cellCentre 0 Y) + F.blockSide ^ j * 4 ≤ F.blockSide ^ F.top * r then 1 else 0

theorem isReadMonotone_nearWeight (hL : Odd F.blockSide) (hL4 : 4 ≤ F.blockSide)
    (Y : F.Cell) (r : ℕ) : IsReadMonotone (nearWeight Y r) := by
  intro j hj y k l h hh m hm m' hm'; obtain ⟨v, hv, hb⟩ := exists_read_offset hL y k l h hh m m' hm hm'
  rw [hv, nearWeight]; split_ifs with hc
  · rw [nearWeight, if_pos]; refine ⟨by omega, ?_⟩
    have dd := (WeightedAverages.Chains.baseDistance_refineSite_add hj y v (3 * F.blockSide)
      (fun i => by have hi := hb i; rw [Int.abs_eq_natAbs] at hi; exact_mod_cast hi) (cellCentre 0 Y)).1
    have hcost := Nat.mul_le_mul_left (F.blockSide ^ j) (show 3 * F.blockSide + 4 ≤ F.blockSide * 4 by omega)
    rw [Nat.mul_add, ← mul_assoc _ F.blockSide, ← pow_succ] at hcost; omega
  · rw [zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
theorem isReadMonotone_one : IsReadMonotone (F := F) (fun _ _ => 1) := fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl
def shiftLength (F : BlockFrame) (m j : ℕ) : ℤ := (m : ℤ) * (F.blockSide : ℤ) ^ (F.depth - j)
def shiftForm (i : Fin 4) (m j : ℕ) (X : LevelForm F j) : LevelForm F j :=
  fun x k => X (x + axisOffset j i (shiftLength F m j)) k
theorem blockSide_mul_shiftLength_succ (m : ℕ) {j : ℕ} (hj : j + 1 ≤ F.depth) :
    (F.blockSide : ℤ) * shiftLength F m (j + 1) = shiftLength F m j := by
  unfold shiftLength
  rw [(show F.depth - j = (F.depth - (j + 1)) + 1 from by omega), pow_succ]; ring
theorem lineAverage_shiftForm {j : ℕ} (hj : j + 1 ≤ F.depth) (i : Fin 4) (m : ℕ) (X : LevelForm F j) :
    lineAverage (shiftForm i m j X) = shiftForm i m (j + 1) (lineAverage X) := by
  have hj' : j + 1 ≤ F.top := Nat.succ_le_succ (by omega)
  funext y k; unfold lineAverage shiftForm
  beta_reduce
  unfold axisOffset
  rw [BlockAverages.refineSite_add _ hj', mul_single, blockSide_mul_shiftLength_succ m hj]; congr 1
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => congrArg (fun x => X x k) (by abel)
def pathGauge (B₀ : LevelForm F 0) (i : Fin 4) (m : ℕ) : F.Site 0 → ℝ :=
  fun x => lineSum B₀ x i (m * F.blockSide ^ F.depth)
def shiftDifference (B : FormChain F) (i : Fin 4) (m : ℕ) : FormChain F := fun j =>
  shiftForm i m j (B j) - B j - latticeGradient (FlatChainEnergy.iteratedBlockAverage (pathGauge (B 0) i m) j)
theorem shiftDifference_zero_apply (B : FormChain F) (i : Fin 4) (m : ℕ) (x : F.Site 0) (k : Fin 4) :
    shiftDifference B i m 0 x k = ∑ l ∈ Finset.range (m * F.blockSide ^ F.depth),
      plaquetteCurl (B 0) (x + axisOffset 0 i (l : ℤ)) i k := by
  rw [← sub_lineSum_eq_sum_plaquetteCurl]
  simp only [shiftDifference, shiftForm, Pi.sub_apply, shiftLength, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow]
  rfl
theorem chainMisfit_shiftDifference (B : FormChain F) (i : Fin 4) (m : ℕ) {j : ℕ} (hj : j + 1 ≤ F.depth) :
    chainMisfit (shiftDifference B i m) j = shiftForm i m (j + 1) (chainMisfit B j) - chainMisfit B j := by
  have hj' : j + 1 ≤ F.top := Nat.succ_le_succ (by omega)
  funext y k; unfold chainMisfit
  simp only [shiftDifference, lineAverage_sub, lineAverage_shiftForm hj, lineAverage_latticeGradient hj',
    FlatChainEnergy.iteratedBlockAverage]
  simp only [shiftForm, Pi.sub_apply]; ring
theorem plaquetteCurl_shiftForm (i : Fin 4) (m j : ℕ) (X : LevelForm F j) (x : F.Site j) (k l : Fin 4) :
    plaquetteCurl (shiftForm i m j X) x k l = plaquetteCurl X (x + axisOffset j i (shiftLength F m j)) k l := by
  unfold plaquetteCurl shiftForm; rw [add_right_comm x (unitStep j k), add_right_comm x (unitStep j l)]
theorem plaquetteCurl_shiftDifference (B : FormChain F) (i : Fin 4) (m j : ℕ) (x : F.Site j) (k l : Fin 4) :
    plaquetteCurl (shiftDifference B i m j) x k l =
      plaquetteCurl (B j) (x + axisOffset j i (shiftLength F m j)) k l - plaquetteCurl (B j) x k l := by
  rw [shiftDifference, plaquetteCurl_sub, plaquetteCurl_sub, plaquetteCurl_latticeGradient, plaquetteCurl_shiftForm, sub_zero]

theorem weightedNorm_shiftDifference_zero_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (B : FormChain F) (i : Fin 4) (m : ℕ) : weightedNorm (fun _ => 1) (shiftDifference B i m 0) ≤
      2 * ((m * F.blockSide ^ F.depth : ℕ) : ℝ) * Real.sqrt (weightedCurlNormSq (fun _ => 1) (B 0)) := by
  set H : ℕ := m * F.blockSide ^ F.depth with hH
  have hk (k) : ∑ x ∈ allSites F 0, (1 * shiftDifference B i m 0 x k) ^ 2 ≤
      (H : ℝ) ^ 2 * weightedCurlNormSq (fun _ => 1) (B 0) := by
    have shifted (l : ℕ) : ∑ x ∈ allSites F 0, plaquetteCurl (B 0) (x + axisOffset 0 i (l : ℤ)) i k ^ 2 ≤
          weightedCurlNormSq (fun _ => 1) (B 0) := by
      refine (FlatChainEnergy.sum_translate hL hs (axisOffset 0 i (l : ℤ))
        (fun x => plaquetteCurl (B 0) x i k ^ 2)).trans_le (Finset.sum_le_sum fun x _ => ?_)
      simpa only [one_mul] using sq_plaquetteCurl_le_sum (B 0) x 1 i k
    simp only [one_mul, shiftDifference_zero_apply, ← hH]
    simpa only [Finset.card_range] using FlatChainEnergy.sum_sq_columns_le (allSites F 0)
      (Finset.range H) (fun l x => plaquetteCurl (B 0) (x + axisOffset 0 i (l : ℤ)) i k)
      (weightedCurlNormSq (fun _ => 1) (B 0)) (fun l _ => shifted l)
  have hw : weightedNormSq (fun _ => 1) (shiftDifference B i m 0) ≤
      (2 * (H : ℝ)) ^ 2 * weightedCurlNormSq (fun _ => 1) (B 0) := by
    rw [weightedNormSq, Finset.sum_comm]; refine (Finset.sum_le_card_nsmul _ _ _ (fun k _ => hk k)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]; push_cast; ring
  unfold weightedNorm
  exact (Real.sqrt_le_sqrt hw).trans (le_of_eq (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]))
theorem totalMisfit_shiftDifference_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (B : FormChain F)
    (i : Fin 4) (m : ℕ) : totalMisfit (fun _ _ => 1) (shiftDifference B i m) ≤ 4 * totalMisfit (fun _ _ => 1) B := by
  unfold totalMisfit; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_; rw [chainMisfit_shiftDifference B i m (Finset.mem_range.mp hj)]
  have e : weightedNorm (fun _ => 1) (shiftForm i m (j + 1) (chainMisfit B j)) =
    weightedNorm (fun _ => 1) (chainMisfit B j) := congrArg Real.sqrt (FlatChainEnergy.sum_translate hL hs
    (axisOffset (j + 1) i (shiftLength F m (j + 1))) (fun y => ∑ k : Fin 4, (1 * chainMisfit B j y k) ^ 2))
  have d := weightedNorm_sub_le (fun _ => 1) (shiftForm i m (j + 1) (chainMisfit B j)) (chainMisfit B j)
  rw [e, ← two_mul] at d; have d2 := pow_le_pow_left₀ (weightedNorm_nonneg _ _) d 2
  rwa [weightedNorm_sq, mul_pow, weightedNorm_sq, show (2 : ℝ) ^ 2 = 4 by norm_num] at d2
theorem pow_mul_weightedNorm_shiftDifference_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (hL4 : 4 ≤ F.blockSide) (B : FormChain F) (i : Fin 4) (m : ℕ) (hm1 : 1 ≤ m)
    (E : ℝ) (hE : 0 ≤ E) (h1 : Real.sqrt (weightedCurlNormSq (fun _ => 1) (B 0)) ≤ E)
    (h2 : Real.sqrt (totalMisfit (fun _ _ => 1) B) ≤ E) : (F.blockSide : ℝ) ^ F.depth *
    weightedNorm (fun _ => 1) (shiftDifference B i m F.depth) ≤ 5 * ((m * F.blockSide ^ F.depth : ℕ) : ℝ) * E := by
  have b := pow_mul_weightedNorm_le hL hs (by omega) isReadMonotone_one (shiftDifference B i m) le_rfl
  have b0 := weightedNorm_shiftDifference_zero_le hL hs B i m
  set H : ℝ := ((m * F.blockSide ^ F.depth : ℕ) : ℝ) with hH
  have b1 : Real.sqrt (totalMisfit (fun _ _ => 1) (shiftDifference B i m)) ≤ 2 * E := by
    have := Real.sqrt_le_sqrt (totalMisfit_shiftDifference_le hL hs B i m); refine this.trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  have b2 : (F.blockSide : ℝ) ^ F.depth ≤ H := by
    rw [hH]; push_cast; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm1)
  have b3 : 2 * H * Real.sqrt (weightedCurlNormSq (fun _ => 1) (B 0)) ≤ 2 * H * E :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  suffices b4 : 3 / 2 * (F.blockSide : ℝ) ^ F.depth * Real.sqrt (totalMisfit (fun _ _ => 1) (shiftDifference B i m)) ≤
      3 / 2 * H * (2 * E) by nlinarith
  · refine mul_le_mul (by linarith) b1 (Real.sqrt_nonneg _) (by positivity)

def energyBelowTop (a : ℝ) (X : FormChain F) : ℝ :=
  weightedCurlNormSq (fun _ => 1) (X 0) + a * totalMisfit (fun _ _ => 1) X
theorem weightedCurlNormSq_iteratedLineAverage_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {U : (j : ℕ) → F.Site j → ℝ} (hU : IsReadMonotone U) (X : LevelForm F 0) {j : ℕ} (hj : j ≤ F.top) :
    weightedCurlNormSq (U j) (iteratedLineAverage X j) ≤ weightedCurlNormSq (U 0) X := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have h1 := weightedCurlNormSq_lineAverage_le hL hs hj (U (j + 1)) (U j) (iteratedLineAverage X j)
      (fun k l y => hU j hj y k l)
    exact h1.trans (ih (by omega))
theorem weightedCurlNormSq_le_weightedNormSq (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {j : ℕ}
    (u v : F.Site j → ℝ) (h0 : ∀ x, u x ^ 2 ≤ v x ^ 2) (h1 : ∀ x k, u x ^ 2 ≤ v (x + unitStep j k) ^ 2)
    (X : LevelForm F j) : weightedCurlNormSq u X ≤ 96 * weightedNormSq v X := by
  rw [weightedCurlNormSq, Finset.sum_comm]
  have hp : ∀ e ∈ orientedPlanes, ∑ x ∈ allSites F j, (u x * plaquetteCurl X x e.1 e.2) ^ 2 ≤
      16 * weightedNormSq v X := fun e _ => by
    have t (s : F.Site j) (k : Fin 4) (ht : ∀ x, u x ^ 2 ≤ v (x + s) ^ 2) :
        ∑ x ∈ allSites F j, (u x * X (x + s) k) ^ 2 ≤ weightedNormSq v X := by
      refine le_trans ?_ (FlatChainEnergy.sum_translate hL hs s (fun x => ∑ l : Fin 4, (v x * X x l) ^ 2)).le
      refine Finset.sum_le_sum fun x _ => le_trans ?_ (Finset.single_le_sum
        (f := fun l => (v (x + s) * X (x + s) l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
      rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (ht x) (sq_nonneg _)
    have plain (k) := t 0 k (by simpa using h0); simp only [add_zero] at plain
    have step (l k) := t (unitStep j l) k fun x => h1 x l
    have four (p q r s : ℝ) : (p + q - r - s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
      nlinarith [sq_nonneg (p - q), sq_nonneg (p + r), sq_nonneg (p + s), sq_nonneg (q + r),
        sq_nonneg (q + s), sq_nonneg (r - s)]
    simp only [plaquetteCurl, mul_sub, mul_add]; refine (Finset.sum_le_sum fun x _ => four _ _ _ _).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith only [plain e.1, plain e.2, step e.1 e.2, step e.2 e.1]
  refine (Finset.sum_le_card_nsmul _ _ _ hp).trans_eq ?_
  rw [nsmul_eq_mul, show orientedPlanes.card = 6 by decide]
  push_cast; ring
theorem depth_curl_estimate (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (h3 : 3 ≤ F.blockSide)
    {U V : (j : ℕ) → F.Site j → ℝ} (hUm : IsReadMonotone U) (hVm : IsReadMonotone V) (h0 : ∀ x, U F.depth x ^ 2 ≤
    V F.depth x ^ 2) (h1 : ∀ x k, U F.depth x ^ 2 ≤ V F.depth (x + unitStep F.depth k) ^ 2) (B : FormChain F) :
    weightedCurlNormSq (U F.depth) (B F.depth) ≤ 2 * weightedCurlNormSq (U 0) (B 0) + 432 * totalMisfit V B := by
  have htn := F.depth_le_top
  have hsplit : weightedCurlNormSq (U F.depth) (B F.depth) ≤ 2 * weightedCurlNormSq
    (U F.depth) (iteratedLineAverage (B 0) F.depth) + 2 * weightedCurlNormSq (U F.depth) (chainDefect B F.depth) := by
    have two (p q : ℝ) : q ^ 2 ≤ 2 * p ^ 2 + 2 * (p - q) ^ 2 := by nlinarith only [sq_nonneg (2 * p - q)]
    simp only [weightedCurlNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun e _ => ?_
    rw [chainDefect, plaquetteCurl_sub, mul_sub]; exact two _ _
  have havg := weightedCurlNormSq_iteratedLineAverage_le hL hs hUm (B 0) htn
  have hdefect := weightedCurlNormSq_le_weightedNormSq hL hs _ _ h0 h1 (chainDefect B F.depth)
  have hmisfit : weightedNormSq (V F.depth) (chainDefect B F.depth) ≤ 9 / 4 * totalMisfit V B := by
    have g2 := pow_le_pow_left₀ (weightedNorm_nonneg _ _) (weightedNorm_chainDefect_le hL hs h3 hVm B le_rfl) 2
    rw [weightedNorm_sq, mul_pow, Real.sq_sqrt (totalMisfit_nonneg _ _)] at g2
    exact g2.trans (le_of_eq (by norm_num))
  linarith

theorem weightedCurlNormSq_depth_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (h3 : 3 ≤ F.blockSide) {a : ℝ} (ha : 1 ≤ a) (C : FormChain F) :
    weightedCurlNormSq (fun _ => (1 : ℝ)) (C F.depth) ≤ 432 * energyBelowTop a C := by
  have hc := depth_curl_estimate hL hs h3 isReadMonotone_one isReadMonotone_one (fun x => le_rfl) (fun x k => le_rfl) C
  have hb : 0 ≤ weightedCurlNormSq (fun _ => 1) (C 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold energyBelowTop; linarith only [hc, hb, le_mul_of_one_le_left (totalMisfit_nonneg (fun _ _ => 1) C) ha]

private theorem sum_by_parts {α : Type} (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {j : ℕ} (u : F.Site j) (S : Finset α) (f v : F.Site j → α → ℝ) (hv : ∀ x e, v (x + u) e = f (x + u) e - f x e) :
    ∑ x ∈ allSites F j, ∑ e ∈ S, f x e * (v (x + u) e - v x e) = -(∑ x ∈ allSites F j, ∑ e ∈ S, v x e ^ 2) := by
  have eq (x e) : f x e * (v (x + u) e - v x e) = f (x + u) e * v (x + u) e - f x e * v x e - v (x + u) e ^ 2 := by
    rw [hv x e]; ring
  simp only [eq, Finset.sum_sub_distrib, allSites]
  rw [FlatChainEnergy.sum_translate hL hs u (fun x => ∑ e ∈ S, f x e * v x e),
      FlatChainEnergy.sum_translate hL hs u (fun x => ∑ e ∈ S, v x e ^ 2), sub_self, zero_sub]

private theorem polar_difference (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (a : ℝ) (B V : FormChain F) (i : Fin 4) (m : ℕ) (hV : ∀ j, shiftForm i m j (V j) = shiftDifference B i m j) :
    polarBelowTop a B (shiftDifference V i m) = -energyBelowTop a V := by
  have c := sum_by_parts hL hs (j := 0) (axisOffset 0 i (shiftLength F m 0))
    orientedPlanes (fun x e => plaquetteCurl (B 0) x e.1 e.2)
    (fun x e => plaquetteCurl (V 0) x e.1 e.2) (by
      intro x e
      rw [← plaquetteCurl_shiftForm, hV, plaquetteCurl_shiftDifference])
  have p (j) (hj : j ∈ Finset.range F.depth) :
      ∑ y ∈ allSites F (j + 1), ∑ k : Fin 4, chainMisfit B j y k * chainMisfit (shiftDifference V i m) j y k =
      -(∑ y ∈ allSites F (j + 1), ∑ k : Fin 4, chainMisfit V j y k ^ 2) := by
    have hj' : j + 1 ≤ F.depth := Finset.mem_range.mp hj; rw [chainMisfit_shiftDifference V i m hj']
    refine sum_by_parts hL hs (axisOffset (j+1) i (shiftLength F m (j+1)))
      Finset.univ (chainMisfit B j) (chainMisfit V j) ?_
    have he : shiftForm i m (j+1) (chainMisfit V j) = chainMisfit (shiftDifference B i m) j := by
      funext y k
      change shiftForm i m (j+1) (lineAverage (V j)) y k - shiftForm i m (j+1) (V (j+1)) y k = _
      rw [← lineAverage_shiftForm hj', hV, hV] <;> rfl
    rw [chainMisfit_shiftDifference B i m hj'] at he; exact fun x k => congrFun (congrFun he x) k
  simp only [polarBelowTop, energyBelowTop, weightedCurlNormSq, totalMisfit,
    weightedNormSq, one_mul, plaquetteCurl_shiftDifference]
  rw [c, Finset.sum_congr rfl p, Finset.sum_neg_distrib]; ring

private theorem norm_bounds {a : ℝ} (ha : 1 ≤ a) (C : FormChain F) :
    weightedCurlNormSq (fun _ => 1) (C 0) ≤ energyBelowTop a C ∧ totalMisfit (fun _ _ => 1) C ≤ energyBelowTop a C := by
  have hm := totalMisfit_nonneg (fun _ _ => 1) C; unfold energyBelowTop
  exact ⟨le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans ha) hm), (le_mul_of_one_le_left hm ha).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))⟩

private theorem top_norm_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {a : ℝ} (ha : 1 ≤ a) {c : F.Site F.top × Fin 4} {B : FormChain F} (hB : IsFlatChain a c B) :
    weightedNorm (fun _ => 1) (chainMisfit B F.depth) ≤ 1 := by
  have hI : weightedNorm (fun _ => 1) (topBondIndicator c) = 1 := by
    simp only [weightedNorm, weightedNormSq, one_mul, sq, allSites]
    rw [ScalarSlice.at_source hL hs c (topBondIndicator c)]; simp [topBondIndicator]
  have ht := hB.polarBelowTop_add_eq_zero B
  have hh : polarBelowTop a B B = energyBelowTop a B := by
    simp [polarBelowTop, energyBelowTop, weightedCurlNormSq, totalMisfit, weightedNormSq, sq]
  rw [hh] at ht
  have hb : 0 ≤ energyBelowTop a B := (totalMisfit_nonneg _ _).trans (norm_bounds ha B).2
  have hl (y : F.Site F.top) (k) : chainMisfit B F.depth y k * lineAverage (B F.depth) y k =
        chainMisfit B F.depth y k ^ 2 + chainMisfit B F.depth y k * topBondIndicator c y k := by
    rw [← (hB.top_eq : B (F.depth + 1) = topBondIndicator c)]; unfold chainMisfit; ring
  simp only [hl, Finset.sum_add_distrib] at ht
  have hg := abs_weightedInner_le (fun _ => 1) (fun _ => 1) (chainMisfit B F.depth) (topBondIndicator c)
  rw [hI, mul_one] at hg; simp only [one_mul] at hg
  have he := weightedNorm_sq (fun _ => 1) (chainMisfit B F.depth); simp only [weightedNormSq, one_mul] at he
  by_contra! hn; have hqa : 0 < a := by linarith
  have hq : 0 < (∑ y ∈ allSites F (F.depth + 1), ∑ k : Fin 4, chainMisfit B F.depth y k ^ 2) +
      ∑ y ∈ allSites F (F.depth + 1), ∑ k : Fin 4, chainMisfit B F.depth y k * topBondIndicator c y k := by
    nlinarith [(abs_le.mp hg).1]
  exact (add_pos_of_nonneg_of_pos hb (mul_pos hqa hq)).ne' ht

def shiftConstant (a : ℝ) : ℝ := 432 * (5 * a) ^ 2

theorem sum_sq_curl_shift_axis_sub_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (h8 : 8 ≤ F.blockSide) {a : ℝ} (ha : 1 ≤ a) {c : F.Site F.top × Fin 4} {B : FormChain F}
    (hB : IsFlatChain a c B) (s : F.Site F.depth) (i : Fin 4) (m : ℕ) (hm : 1 ≤ m) : ∑ x ∈ allSites F F.depth,
    ∑ e ∈ orientedPlanes, (plaquetteCurl (B F.depth) (x + s + axisOffset F.depth i (m : ℤ)) e.1 e.2 -
    plaquetteCurl (B F.depth) (x + s) e.1 e.2) ^ 2 ≤ shiftConstant a * ((m : ℝ) / F.blockSide) ^ 2 := by
  let V : FormChain F := fun j x => shiftDifference B i m j (x - axisOffset j i (shiftLength F m j))
  have hV (j) : shiftForm i m j (V j) = shiftDifference B i m j := by funext x k; simp [shiftForm, V]
  have ha0 : 0 ≤ a := by linarith
  have hb := norm_bounds ha V
  let E := energyBelowTop a V
  have hE : 0 ≤ E := (totalMisfit_nonneg _ _).trans hb.2
  have h1 := pow_mul_weightedNorm_shiftDifference_le hL hs (by omega) V i m hm (Real.sqrt E)
    (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hb.1) (Real.sqrt_le_sqrt hb.2)
  push_cast at h1
  have hu : weightedNorm (fun _ => 1) (shiftDifference V i m F.depth) ≤ 5 * (m : ℝ) * Real.sqrt E := by
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) (by positivity); ring
  let Q := shiftDifference V i m
  have h2 := weightedNorm_lineAverage_le hL hs isReadMonotone_one (j := F.depth) le_rfl (Q F.depth)
  have h3 := abs_weightedInner_le (fun _ => 1) (fun _ => 1) (chainMisfit B F.depth) (lineAverage (Q F.depth))
  simp only [one_mul] at h3
  have ht := hB.polarBelowTop_add_eq_zero (shiftDifference V i m)
  rw [polar_difference hL hs a B V i m hV] at ht
  have he : E ≤ (5 * a * ((m : ℝ) / F.blockSide)) * Real.sqrt E := by
    calc
      E = a * ∑ y ∈ allSites F F.top, ∑ k : Fin 4, chainMisfit B F.depth y k * lineAverage (Q F.depth) y k := by
        unfold E Q; linarith only [ht]
      _ ≤ a * (1 * ((1 / F.blockSide : ℝ) * (5 * (m : ℝ) * Real.sqrt E))) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h3.trans (mul_le_mul (top_norm_le hL hs ha hB)
            (h2.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (Real.sqrt_nonneg _) zero_le_one))) ha0
      _ = _ := by ring
  have he' : E ≤ (5 * a * ((m : ℝ) / F.blockSide)) ^ 2 := by
    nlinarith [Real.sq_sqrt hE, sq_nonneg (Real.sqrt E - 5 * a * ((m : ℝ) / F.blockSide))]
  have hv (x : F.Site F.depth) (k l) : plaquetteCurl (B F.depth) (x + axisOffset F.depth i (m : ℤ)) k l -
    plaquetteCurl (B F.depth) x k l = plaquetteCurl (V F.depth) (x + axisOffset F.depth i (m : ℤ)) k l := by
    have h := plaquetteCurl_shiftForm i m F.depth (V F.depth) x k l
    rw [hV, plaquetteCurl_shiftDifference] at h; simpa [shiftLength] using h
  simp only [hv]; simp only [add_assoc, allSites]
  rw [FlatChainEnergy.sum_translate hL hs (s + axisOffset F.depth i (m : ℤ))
    (fun x => ∑ e ∈ orientedPlanes, plaquetteCurl (V F.depth) x e.1 e.2 ^ 2)]
  have hc := weightedCurlNormSq_depth_le hL hs (by omega) ha V; simp only [weightedCurlNormSq, one_mul] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_left he' (by norm_num : (0 : ℝ) ≤ 432)).trans (le_of_eq ?_))
  unfold shiftConstant; ring

open scoped Classical
open AxialIntegration in
theorem global_curl_shift {a : ℝ} (ha : 1 ≤ a) {c : F.Site F.top × Fin 4}
    {B : FormChain F} (hL : Odd F.blockSide) (hL8 : 8 ≤ F.blockSide) (hcub : IsLargeCubicTorus F)
    (hB : IsFlatChain a c B) (h : Fin 4 → ℤ) (n : ℕ) (hn : ∀ i, |h i| ≤ n) :
    ∑ p ∈ allSites F F.depth, ∑ e ∈ orientedPlanes,
      (plaquetteCurl (B F.depth) (p + siteOfCoords F.depth h) e.1 e.2 - plaquetteCurl (B F.depth) p e.1 e.2) ^ 2 ≤
      16 * shiftConstant a * ((n : ℝ) / F.blockSide) ^ 2 := by
  have hC0 : 0 < shiftConstant a := by unfold shiftConstant; positivity
  have hs := hcub.extent_ge (by decide : 1 ≤ 64)
  have hLp : (0 : ℝ) < F.blockSide := by exact_mod_cast hL.pos
  set Fc : F.Site F.depth → Fin 4 × Fin 4 → ℝ := fun p e => plaquetteCurl (B F.depth) p e.1 e.2 with hFc
  set S : ℕ → F.Site F.depth := fun k => siteOfCoords F.depth (leadingCoords h k) with hS
  have hS0 : S 0 = 0 := by
    suffices leadingCoords h 0 = 0 by simp only [hS, this, siteOfCoords_zero]
    · funext l; simp [leadingCoords]
  have hS4 : S 4 = siteOfCoords F.depth h := by simp only [hS, leadingCoords_four]
  have hstep (i : Fin 4) : S (i.val + 1) = S i.val + axisOffset F.depth i (h i) := by
    simp only [hS]; rw [leadingCoords_succ, siteOfCoords_add]; rfl
  have hone (i : Fin 4) : ∑ p ∈ allSites F F.depth, ∑ e ∈ orientedPlanes,
    (Fc (p + S (i.val + 1)) e - Fc (p + S i.val) e) ^ 2 ≤ shiftConstant a * ((n : ℝ) / F.blockSide) ^ 2 := by
    have hb := abs_le.mp (hn i)
    have axis (s : F.Site F.depth) (m : ℕ) (hm : m ≤ n) : ∑ p ∈ allSites F F.depth, ∑ e ∈ orientedPlanes,
      (Fc (p + s + axisOffset F.depth i m) e - Fc (p + s) e) ^ 2 ≤ shiftConstant a * ((n : ℝ) / F.blockSide) ^ 2 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simpa [axisOffset_zero] using (show 0 ≤ shiftConstant a * ((n : ℝ) / F.blockSide) ^ 2 by positivity)
      refine (sum_sq_curl_shift_axis_sub_le hL hs hL8 ha hB s i m hm0).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hm) hLp.le) 2) hC0.le
    rcases le_total 0 (h i) with hi | hi
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hi
      rw [hstep, hm]; simpa only [add_assoc] using axis (S i.val) m (by omega)
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, -(h i) = (m : ℤ) := ⟨(-(h i)).toNat, by omega⟩
      refine le_trans (le_of_eq ?_) (axis (S (i.val + 1)) m (by omega))
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
      have he : p + S (i.val + 1) + axisOffset F.depth i (m : ℤ) = p + S i.val := by
        rw [hstep, add_assoc, add_assoc, ← axisOffset_add, ← hm]; simp [axisOffset_zero]
      rw [he]; ring
  let D (k : ℕ) (p : F.Site F.depth) (e : Fin 4 × Fin 4) := Fc (p + S (k + 1)) e - Fc (p + S k) e
  have bound := FlatChainEnergy.sum_sq_columns_le (allSites F F.depth ×ˢ orientedPlanes)
    (Finset.range 4) (fun k pe => D k pe.1 pe.2) (shiftConstant a * ((n : ℝ) / F.blockSide) ^ 2)
    fun k hk => by rw [Finset.sum_product]; exact hone ⟨k, Finset.mem_range.mp hk⟩
  have tele (p e) : ∑ k ∈ Finset.range 4, D k p e = Fc (p + S 4) e - Fc (p + S 0) e :=
    Finset.sum_range_sub (fun k => Fc (p + S k) e) 4
  simpa only [Finset.sum_product, tele, hS4, hS0, add_zero, Finset.card_range, Nat.cast_ofNat,
    show (4 : ℝ) ^ 2 = 16 by norm_num, ← mul_assoc, hFc] using bound

theorem enclosingCell_mem_cellBall_of_nearWeight_ne_zero (hL : Odd F.blockSide) (Y : F.Cell)
    {r : ℕ} (hr : r ≤ 7) {j : ℕ} (x : F.Site j) (h : nearWeight Y r j x ≠ 0) : enclosingCell x ∈ cellBall Y 24 := by
  unfold nearWeight at h; split at h
  · rename_i hx
    change cellSupDist (enclosingCell x) Y ≤ 24
    have he : cellSupDist (enclosingCell x) Y * F.blockSide ^ F.top ≤
        baseDistance x (cellCentre 0 Y) + F.blockSide ^ F.top := by
      exact_mod_cast CellDistances.cellSupDist_mul_le_baseDistance_add hL (hx.1.trans F.depth_le_top) x Y
    apply le_of_mul_le_mul_right _ (pow_pos hL.pos F.top)
    have := hx.2.trans (Nat.mul_le_mul_left _ hr); omega
  · exact (h rfl).elim

theorem sum_sq_nearWeight_le {β : Type*} {j r : ℕ} (hL : Odd F.blockSide) (Y : F.Cell) (hr : r ≤ 7)
    (T : Finset β) (g : F.Site j → β → ℝ) : ∑ x ∈ allSites F j, ∑ e ∈ T, (nearWeight Y r j x * g x e) ^ 2 ≤
    ∑ x ∈ (allSites F j).filter (fun x => enclosingCell x ∈ cellBall Y 24), ∑ e ∈ T, g x e ^ 2 := by
  rw [Finset.sum_filter]; refine Finset.sum_le_sum fun x _ => ?_
  have h : 0 ≤ ∑ e ∈ T, g x e ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hu : nearWeight Y r j x = 0
  · rw [hu]
    split <;> simp [h]
  rw [if_pos (enclosingCell_mem_cellBall_of_nearWeight_ne_zero hL Y hr x hu)]; unfold nearWeight
  split <;> simp [h]

theorem curlSquareSumBound {r : ℕ} (hr : r ≤ 4) {a : ℝ} (ha : 1 ≤ a) (hL : Odd F.blockSide)
    (hL8 : 8 ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (B : FormChain F) (Y : F.Cell) : ∑ p ∈
    (sitesOfCells (finiteCells F) F.depth).filter (fun p => cellSupDist (enclosingCell p) Y ≤ r), ∑ e ∈
    orientedPlanes, plaquetteCurl (B F.depth) p e.1 e.2 ^ 2 ≤ 432 * rawChainEnergyOnCells a B (cellBall Y 24) := by
  have hs := hcub.extent_ge (by decide : 1 ≤ 64)
  have hL4 : 4 ≤ F.blockSide := by omega
  have h3 : 3 ≤ F.blockSide := by omega
  set U := nearWeight Y 6 with hU; set V := nearWeight Y 7 with hV
  have hUm : IsReadMonotone U := isReadMonotone_nearWeight hL hL4 Y 6
  have hVm : IsReadMonotone V := isReadMonotone_nearWeight hL hL4 Y 7
  have hcore : ∑ p ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun p => cellSupDist (enclosingCell p) Y ≤ r),
    ∑ e ∈ orientedPlanes, plaquetteCurl (B F.depth) p e.1 e.2 ^ 2 ≤ weightedCurlNormSq (U F.depth) (B F.depth) := by
    unfold weightedCurlNormSq
    calc _ = ∑ p ∈ (allSites F F.depth).filter (fun p => cellSupDist (enclosingCell p) Y ≤ r),
          ∑ e ∈ orientedPlanes, (U F.depth p * plaquetteCurl (B F.depth) p e.1 e.2) ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp2 := (Finset.mem_filter.1 hp).2
          suffices hu : U F.depth p = 1 by simp only [hu, one_mul]
          · simp only [hU]; unfold nearWeight; rw [if_pos]
            refine ⟨le_rfl, ?_⟩
            have he : baseDistance p (cellCentre 0 Y) ≤
                (cellSupDist (enclosingCell p) Y + 1) * F.blockSide ^ F.top := by
              exact_mod_cast CellDistances.baseDistance_le_cellSupDist_add_one_mul hL F.depth_le_top p Y
            have hcost : F.blockSide ^ F.depth * 4 ≤ F.blockSide ^ F.top := by
              rw [show F.top = F.depth + 1 from rfl, pow_succ]; exact Nat.mul_le_mul_left _ hL4
            have := he.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hp2.trans hr) 1)); omega
      _ ≤ _ := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdepth : weightedCurlNormSq (U F.depth) (B F.depth) ≤
      2 * weightedCurlNormSq (U 0) (B 0) + 432 * totalMisfit V B := by
    have mono (x y : F.Site F.depth) (hy : baseDistance y (cellCentre 0 Y) ≤
      baseDistance x (cellCentre 0 Y) + F.blockSide ^ F.depth) : U F.depth x ^ 2 ≤ V F.depth y ^ 2 := by
      have hside := Nat.pow_le_pow_right hL.pos F.depth_le_top
      simp only [hU, hV, nearWeight, le_refl, true_and]
      split_ifs <;> norm_num <;> omega
    refine depth_curl_estimate hL hs h3 hUm hVm
      (fun x => mono x x (Nat.le_add_right _ _)) (fun x k => mono x (x + unitStep F.depth k) ?_) B
    simpa only [FlatChainEnergy.unitStep_eq, mul_one] using
      BlockWeights.baseDistance_add_le F.depth_le_top x (Pi.single k 1) (cellCentre 0 Y) 1
        (fun i => by rw [Pi.single_apply]; split <;> simp)
  set X := cellBall Y 24 with hX
  have hbottom : weightedCurlNormSq (U 0) (B 0) ≤
      ∑ x ∈ (sitesOfCells (finiteCells F) 0).filter (fun x => enclosingCell x ∈ X),
        ∑ e ∈ orientedPlanes, plaquetteCurl (B 0) x e.1 e.2 ^ 2 :=
    sum_sq_nearWeight_le (j := 0) hL Y (by decide : 6 ≤ 7) orientedPlanes
      (fun x e => plaquetteCurl (B 0) x e.1 e.2)
  have hlevels : totalMisfit V B ≤ ∑ j ∈ Finset.range F.top, ∑ y ∈ (sitesOfCells (finiteCells F) (j + 1)).filter
    (fun y => enclosingCell y ∈ X), ∑ i : Fin 4, chainMisfit B j y i ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono F.depth_le_top)
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact Finset.sum_le_sum fun j _ => sum_sq_nearWeight_le hL Y le_rfl Finset.univ (chainMisfit B j)
  set c0 := ∑ x ∈ (sitesOfCells (finiteCells F) 0).filter (fun x => enclosingCell x ∈ X),
      ∑ e ∈ orientedPlanes, plaquetteCurl (B 0) x e.1 e.2 ^ 2 with hc0
  set c1 := ∑ j ∈ Finset.range F.top,
      ∑ y ∈ (sitesOfCells (finiteCells F) (j + 1)).filter (fun y => enclosingCell y ∈ X),
        ∑ i : Fin 4, chainMisfit B j y i ^ 2 with hc1
  have hen : rawChainEnergyOnCells a B X = c0 + a * c1 := rfl
  have hc0n : 0 ≤ c0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc1n : 0 ≤ c1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hen.symm ▸ (by nlinarith)
end YangMills.Construction.ColdStepAtMirrorFrames
end
