import YangMills.Polymers.Chains.RealPointsOfAComplexFamily
open scoped Quaternion Classical
noncomputable section
open scoped Matrix.Norms.L2Operator
open Filter Topology
namespace YangMills.Construction.BlockAverages.AgreeingPairs
open CoordinateSeminorms ChartCoordinates SpanVariations ComplexFamilies TwistedTops Offsets CoordinateCutoffs CellDistances
variable {F F' : BlockFrame}
theorem abs_le_of_withinCellRadius {L n ρ j : ℕ} (hL : 0 < L) (hj : j ≤ n) {p : Fin 4 → ℤ}
    (hp : WithinCellRadius L n ρ j p) (i : Fin 4) : |p i| ≤ (ρ : ℤ) * (L : ℤ) ^ (n - j) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < (L : ℤ) ^ j by positivity)
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj]; exact hp i
theorem translateSite_siteAtOffset (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) (Y : F.Cell) (Y' : F'.Cell)
    {ρ : ℕ} (hs : ∀ i, F.extent i = 0 ∨ 2 * ρ + 2 < F.extent i) {p : Fin 4 → ℤ}
    (hp : WithinCellRadius F.blockSide F.top ρ j p) :
    translateSite Y Y' (siteAtOffset j Y p) = siteAtOffset j Y' p := by
  unfold translateSite siteAtOffset; rw [add_sub_cancel_left]
  have e : (fun i => (siteOfCoords (F := F) j p i).valMinAbs) = p :=
    funext fun i => valMinAbs_of_bounded_offset hL hs j i (abs_le_of_withinCellRadius hL hj hp i)
  rw [e]
theorem chartsAgree_chartTranslate (hL : 0 < F.blockSide) (Y : F.Cell) (Y' : F'.Cell) {ρ : ℕ}
    (hs : ∀ i, F.extent i = 0 ∨ 2 * ρ + 2 < F.extent i)
    (A' : ChainChart F') : ChartsAgreeAtOffsets Y Y' ρ (chartTranslate Y Y' A') A' where
  fine p i hp := by
    show A'.fine (translateSite Y Y' (siteAtOffset 0 Y p)) i = _
    rw [translateSite_siteAtOffset hL (Nat.zero_le _) Y Y' hs hp]
  coarse j p i hj hp := by
    show A'.coarse j (translateSite Y Y' (siteAtOffset (j + 1) Y p)) i = _
    rw [translateSite_siteAtOffset hL (by omega) Y Y' hs hp]
theorem tentCutoff_eq_one (hL : 0 < F.blockSide) (Y : F.Cell) {ρ : ℝ} {j : ℕ} {x : F.Site j}
    (h : (baseDistance x (cellCentre 0 Y) : ℝ) ≤ (ρ - 1) * (F.blockSide : ℝ) ^ F.top) : tentCutoff F Y ρ j x = 1 := by
  have h1 := (div_le_iff₀ (BlockAverages.blockScale_pos F hL)).2 h
  rw [tentCutoff, min_eq_left (le_sub_comm.mp h1), max_eq_right zero_le_one]
section General
variable {S : Finset F.Cell}
theorem neg_one_smul_imag (x : imaginaryQuaternions) : (-1 : ℝ) • x = -x := neg_one_smul ℝ x
theorem localNorm_congr (hodd : Odd F.blockSide) (R : F.FieldChain) {A A' : ChainChart F} (w : F.SiteWeights)
    (z : F.Cell) (h1 : ∀ b ∈ bondsOver S (cellBall S z 4) 0, A.fine b.1 b.2 = A'.fine b.1 b.2)
    (h2 : ∀ j, j + 1 < F.top → ∀ b ∈ bondsOver S (cellBall S z 4) (j + 1), A.coarse j b.1 b.2 = A'.coarse j b.1 b.2) :
    localNorm S R A w z = localNorm S R A' w z := by
  have liftBond {j : ℕ} {b : F.Site j × Fin 4} (hb : b ∈ bondsOver S (cellBall S z 3) j) :
      b ∈ bondsOver S (cellBall S z 4) j :=
    mem_bondsOver.2 ⟨(mem_bondsOver.1 hb).1, BlockLines.cellBall_mono S z (show 3 ≤ 4 by decide) (mem_bondsOver.1 hb).2⟩
  refine congrArg Real.sqrt (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · exact congrArg Real.sqrt (Finset.sum_congr rfl fun b hb => by rw [h1 b (liftBond hb)])
  · refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hqS, hz⟩ := mem_plaquettesOver.1 hq
    have hq' : q ∈ plaquettesOver S {enclosingCell q.1} 0 := mem_plaquettesOver.2 ⟨hqS, by simp⟩
    have hsub {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds (cellBall S (enclosingCell q.1) 1) 0) :
        b ∈ bondsOver S (cellBall S z 4) 0 := by
      have hc := Finset.mem_filter.1 (CoordinateSeminorms.enclosingCell_mem hodd (innerBonds_ends hb).1)
      refine mem_bondsOver.2 ⟨BlockLines.innerBonds_mono (BlockLines.cellBall_subset S _ 1) 0 hb,
        Finset.mem_filter.2 ⟨hc.1, ?_⟩⟩
      exact (BlockAverages.PatchLocality.cellSupDist_triangle z (enclosingCell q.1) (enclosingCell b.1)).trans
        (Nat.add_le_add (Finset.mem_filter.1 hz).2 hc.2)
    rw [CoordinateSeminorms.linearizedCurl_congr _ (R 0) A.fine A'.fine (fun _ hb => h1 _ (hsub hb)) q
      (PlaquettesNearCell.plaquette_in_cellBall hodd hq')]
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc => ?_
    have := Finset.mem_range.1 hj; rw [h2 j (by omega) c (liftBond hc)]
theorem localNorm_decay_le (δ : ℝ) (hdel : 0 ≤ δ) (R : F.FieldChain) (A : ChainChart F) (y z : F.Cell) :
    localNorm S R A (classWeight F (fun x => -δ * (cellSupDist x y : ℝ)) 0 0) z ≤
      Real.exp (3 * δ - δ * (cellSupDist z y : ℝ)) * localNorm S R A (constOneWeights F) z := by
  simpa only [sub_zero, abs_neg, abs_of_nonneg hdel, neg_mul, ← sub_eq_add_neg, zero_mul,
    CoordinateSeminorms.classWeight_zero, oneSiteWeights, constOneWeights] using!
    localNorm_exp_weight_le (S := S) (-δ) 0 R A y z
theorem localNorm_le_exp_mul_weighted (δ : ℝ) (R : F.FieldChain) (A : ChainChart F) (y z : F.Cell) :
    localNorm S R A (constOneWeights F) z ≤ Real.exp (3 * |δ| - δ * (cellSupDist z y : ℝ)) *
      BlockAverages.weightedNorm S R A (classWeight F (fun x => δ * (cellSupDist x y : ℝ)) 0 0) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (localNorm_le_weightedNorm S R A _ z) (Real.exp_pos _).le)
  simpa only [zero_sub, abs_neg, neg_mul, ← sub_eq_add_neg, zero_mul, CoordinateSeminorms.classWeight_zero,
    oneSiteWeights, constOneWeights] using! localNorm_exp_weight_le (S := S) 0 δ R A y z
theorem localNorm_baseOnlyChart_le (R : F.FieldChain) (A : ChainChart F) (z : F.Cell) :
    localNorm S R (baseOnlyChart A.fine) (constOneWeights F) z ≤ localNorm S R A (constOneWeights F) z := by
  refine Real.sqrt_le_sqrt ?_; simp only [localNormSq, baseOnlyChart, constOneWeights, one_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by simp)
end General
section Sizes
variable {S : Finset F.Cell} {S' : Finset F'.Cell}
theorem tentCutoff_eq_zero_of_far (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {x : F.Site j}
    (hx : x ∈ sitesOfCells S j) (Y : F.Cell) {ρ : ℝ}
    (h : ρ + 1 ≤ (cellSupDist (enclosingCell x) Y : ℝ)) : tentCutoff F Y ρ j x = 0 := by
  have hN := BlockAverages.blockScale_pos F hodd.pos
  refine max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ hN).mpr ?_)))
  have h1 := cellSupDist_mul_le_baseDistance_add hodd hj x Y
  have h2 : (cellSupDist (enclosingCell x) Y : ℝ) * (F.blockSide : ℝ) ^ F.top ≤
      (baseDistance x (cellCentre 0 Y) : ℝ) + (F.blockSide : ℝ) ^ F.top := by exact_mod_cast h1
  linarith [mul_le_mul_of_nonneg_right h hN.le]
theorem tentCutoff_siteAtOffset_eq_one (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) (Y : F.Cell) {ρ : ℝ}
    {ρ' : ℕ} {p : Fin 4 → ℤ} (hρ : (ρ' : ℝ) ≤ ρ - 1) (hp : WithinCellRadius F.blockSide F.top ρ' j p) :
    tentCutoff F Y ρ j (siteAtOffset j Y p) = 1 := tentCutoff_eq_one hL Y (by
  have h2 : (baseDistance (siteAtOffset j Y p) (cellCentre 0 Y) : ℝ) ≤ (ρ' : ℝ) * (F.blockSide : ℝ) ^ F.top := by
    unfold siteAtOffset; exact_mod_cast (CellDistances.baseDistance_cellCentre_add_le (p := p) (ρ := ρ') hj Y hp)
  exact h2.trans (mul_le_mul_of_nonneg_right hρ (BlockAverages.blockScale_pos F hL).le))
theorem chartsAgree_chartSmul (hL : 0 < F.blockSide) (Y : F.Cell) (Y' : F'.Cell) {ρ' : ℕ} {ρ : ℝ}
    (hs : ∀ i, F.extent i = 0 ∨ 2 * ρ' + 2 < F.extent i) (hρ : (ρ' : ℝ) ≤ ρ - 1) (A' : ChainChart F') :
    ChartsAgreeAtOffsets Y Y' ρ' (Offsets.chartSmul (tentCutoff F Y ρ) (chartTranslate Y Y' A')) A' where
  fine p i hp := by
    have h1 := (chartsAgree_chartTranslate hL Y Y' hs A').fine p i hp
    show tentCutoff F Y ρ 0 (siteAtOffset 0 Y p) • (chartTranslate Y Y' A').fine (siteAtOffset 0 Y p) i = _
    rw [tentCutoff_siteAtOffset_eq_one hL (Nat.zero_le _) Y hρ hp, one_smul, h1]
  coarse j p i hj hp := by
    have h1 := (chartsAgree_chartTranslate hL Y Y' hs A').coarse j p i hj hp
    show tentCutoff F Y ρ (j + 1) (siteAtOffset (j + 1) Y p) •
      (chartTranslate Y Y' A').coarse j (siteAtOffset (j + 1) Y p) i = _
    rw [tentCutoff_siteAtOffset_eq_one hL (by omega) Y hρ hp, one_smul, h1]
theorem localNormSq_cutoff_bound (S : Finset F.Cell) (R : F.FieldChain) (A : ChainChart F) (z : F.Cell)
    {M : ℝ} (hM : ∀ y ∈ S, localNorm S R A (constOneWeights F) y ≤ M) :
    20737 * localNormSq S (cellBall S z 4) R A (constOneWeights F) ≤ (11700 * M) ^ 2 := by
  have h : localNormSq S (cellBall S z 4) R A (constOneWeights F) ≤ 6561 * M ^ 2 :=
    (localNormSq_cellBall_le_sum S z 4 R A _).trans (BlockLines.sum_cellBall_le (by norm_num)
      (sq_nonneg M) fun y hy => pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM y (Finset.mem_filter.1 hy).1) 2)
  nlinarith [sq_nonneg M]
theorem localNorm_chartSmul_zero (hodd : Odd F.blockSide) (R : F.FieldChain) (A : ChainChart F) (z : F.Cell)
    (χ : F.SiteWeights) (h : ∀ {j}, j ≤ F.top → ∀ {x : F.Site j}, x ∈ sitesOfCells S j → enclosingCell x ∈
    cellBall S z 4 → χ j x = 0) : localNorm S R (Offsets.chartSmul χ A) (constOneWeights F) z = 0 := by
  have e {j} (hj : j ≤ F.top) {b} (hb : b ∈ bondsOver S (cellBall S z 4) j) : χ j b.1 = 0 :=
    h hj (ChartCoordinates.innerBonds_ends (mem_bondsOver.1 hb).1).1 (mem_bondsOver.1 hb).2
  refine (localNorm_congr hodd R (A' := zeroChart F) _ z ?_ ?_).trans (localNorm_zeroChart _ _ _ _)
  · exact fun b hb => by simp only [Offsets.chartSmul, zeroChart, e (Nat.zero_le _) hb, zero_smul]
  · exact fun j hj b hb => by simp only [Offsets.chartSmul, zeroChart, e hj.le hb, zero_smul]
end Sizes
section Sums
variable {S : Finset F.Cell}
def cellL4 (S : Finset F.Cell) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (z : F.Cell) : ℝ :=
  Real.sqrt (Real.sqrt (∑ b ∈ bondsOver S {z} 0, ‖f b.1 b.2‖ ^ 4))
theorem cellwiseL4Norm_sq_classWeight (φ : F.Cell → ℝ) (p : F.Site 0) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) :
    cellwiseL4Norm S (classWeight F φ 0 p 0) f ^ 2 = ∑ z ∈ S, Real.exp (2 * φ z) * cellL4 S f z ^ 2 := by
  unfold cellwiseL4Norm; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e (b) (hb : b ∈ bondsOver S {z} 0) : (classWeight F φ 0 p 0 b.1 * ‖f b.1 b.2‖) ^ 4 =
      (Real.exp (2 * φ z)) ^ 2 * ‖f b.1 b.2‖ ^ 4 := by
    have hc : enclosingCell b.1 = z := by simpa using (mem_bondsOver.1 hb).2
    rw [CoordinateCutoffs.classWeight_zero, hc, mul_pow, two_mul, Real.exp_add]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
  simp only [cellL4, Real.sq_sqrt (Real.sqrt_nonneg _)]
private theorem norm_le_of_sum_sq {ι : Type} {s : Finset ι} {f g : ι → ℝ} {W K D : ℝ} (hK : 0 ≤ K)
    (hW : W ^ 2 = ∑ z ∈ s, f z) (hsum : ∑ z ∈ s, g z ≤ D) (h : ∀ z ∈ s, f z ≤ K ^ 2 * g z) : W ≤ K * Real.sqrt D := by
  have hsq := Finset.sum_le_sum h; rw [← hW, ← Finset.mul_sum] at hsq
  have hbound := Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg K)))
  rwa [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hbound
theorem cellwiseL4Norm_le_of_vanish {δ K Cd : ℝ} {R : ℕ} (hdel : 0 ≤ δ) (hK : 0 ≤ K) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    (y : F.Cell) (hQ : ∀ z ∈ S, cellL4 S f z ≤ K) (hQ0 : ∀ z ∈ S, cellSupDist z y < R → cellL4 S f z = 0)
    (hCd : ∑ z ∈ S, Real.exp (-δ * cellSupDist z y) ≤ Cd) : cellwiseL4Norm S
    (classWeight F (fun x => -δ * (cellSupDist x y : ℝ)) 0 0 0) f ≤ K * Real.sqrt Cd * Real.exp (-δ * R / 2) := by
  have h1 := cellwiseL4Norm_sq_classWeight (S := S) (fun x => -δ * (cellSupDist x y : ℝ)) 0 f
  rw [mul_right_comm K]; refine norm_le_of_sum_sq (by positivity) h1 hCd fun z hz => ?_
  by_cases hd : cellSupDist z y < R
  · rw [hQ0 z hz hd, zero_pow (by decide : 2 ≠ 0), mul_zero]; positivity
  have hR : (R : ℝ) ≤ cellSupDist z y := by exact_mod_cast le_of_not_gt hd
  rw [mul_pow K, mul_assoc, mul_comm _ (cellL4 S f z ^ 2)]
  refine mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hQ z hz) 2) ?_ (Real.exp_pos _).le (sq_nonneg _)
  rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast
  exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hR hdel])
end Sums
variable {S : Finset F.Cell} in
theorem exists_siteAtOffset (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {x : F.Site j}
    (hx : x ∈ sitesOfCells S j) (Y : F.Cell) {d : ℕ} (hd : cellSupDist (enclosingCell x) Y ≤ d) :
    ∃ p : Fin 4 → ℤ, x = siteAtOffset j Y p ∧ WithinCellRadius F.blockSide F.top (d + 1) j p := by
  obtain ⟨o, h, _, _, _, _, ex, hb⟩ := CellDistances.exists_bounded_offsets_from_cell hodd hj x Y hd
  let p := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * o i) + h; refine ⟨p, ex, fun i => ?_⟩
  have hp : |p i| ≤ |p i| + 1 := by omega
  exact (mul_le_mul_of_nonneg_left hp (show 0 ≤ (F.blockSide : ℤ) ^ j by positivity)).trans (hb i).2
section Comparison
variable {δ : ℝ} {S : Finset F.Cell} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
def cutTranslate (Y : F.Cell) (Y' : F'.Cell) (r : ℕ) (A' : ChainChart F') : ChainChart F :=
  Offsets.chartSmul (tentCutoff F Y ((r : ℝ) - 200)) (chartTranslate Y Y' A')
theorem weightedNorm_of_local {S : Finset F.Cell} {δ M D : ℝ} (hdel : 0 < δ) (R : F.FieldChain)
    (A : ChainChart F) (hM0 : 0 ≤ M) (hM : ∀ z ∈ S, localNorm S R A (constOneWeights F) z ≤ M) (y : F.Cell)
    (hsum : ∑ z ∈ S, Real.exp (-(2 * δ) * cellSupDist z y) ≤ D) : BlockAverages.weightedNorm S R A
    (classWeight F (fun x => -δ * (cellSupDist x y : ℝ)) 0 0) ≤ Real.exp (3 * δ) * M * Real.sqrt D := by
  let w := classWeight F (fun x => -δ * (cellSupDist x y : ℝ)) 0 0
  have hw : BlockAverages.weightedNorm S R A w ^ 2 = ∑ z ∈ S, localNorm S R A w z ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine norm_le_of_sum_sq (by positivity) hw hsum fun z hzs => ?_
  have hz := (localNorm_decay_le (S := S) δ hdel.le R A y z).trans
    (mul_le_mul_of_nonneg_left (hM z hzs) (Real.exp_pos _).le)
  refine (pow_le_pow_left₀ (localNorm_nonneg _ _ _ _ _) hz 2).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_right_comm _ (M ^ 2), ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  push_cast; ring_nf
def innerCut (Y : F.Cell) (r : ℕ) (A : ChainChart F) : ChainChart F :=
  Offsets.chartSmul (tentCutoff F Y ((r : ℝ) - 230)) A
def outerCut (Y : F.Cell) (r : ℕ) (A : ChainChart F) : ChainChart F :=
  Offsets.chartSmul (fun j x => 1 - tentCutoff F Y ((r : ℝ) - 230) j x) A
theorem chartMove_innerCut_outerCut (Y : F.Cell) (r : ℕ) (A : ChainChart F) :
    chartMove (innerCut Y r A) (outerCut Y r A) 1 = A := by
  simp only [chartMove, innerCut, outerCut, Offsets.chartSmul, one_smul, ← add_smul, add_sub_cancel]
theorem baseDistance_siteAtOffset_eq (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) (Y : F.Cell) {ρ : ℕ}
    (hs : ∀ i, F.extent i = 0 ∨ 2 * ρ + 2 < F.extent i) {p : Fin 4 → ℤ}
    (hp : WithinCellRadius F.blockSide F.top ρ j p) : baseDistance (siteAtOffset j Y p) (cellCentre 0 Y) =
      Finset.univ.sup fun i => ((F.blockSide : ℤ) ^ j * p i).natAbs := Finset.sup_congr rfl fun i _ => by
  have e : (baseSite (siteAtOffset j Y p) - cellCentre 0 Y : F.Site 0) i =
      ((((F.blockSide : ℤ) ^ j * p i : ℤ)) : ZMod (F.period 0 i)) := by
    rw [siteAtOffset, baseSite_add j hj, baseSite_cellCentre j hj]; simp [siteOfCoords]
  rw [e, valMinAbs_of_bounded_offset hL hs 0 i]
  simpa only [Nat.sub_zero, abs_mul, abs_of_nonneg (show 0 ≤ (F.blockSide : ℤ) ^ j by positivity)] using hp i
theorem tentCutoff_eq_one_of_near (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {x : F.Site j}
    (hx : x ∈ sitesOfCells S j) (Y : F.Cell) {ρ : ℝ}
    (h : (cellSupDist (enclosingCell x) Y : ℝ) + 2 ≤ ρ) : tentCutoff F Y ρ j x = 1 := tentCutoff_eq_one hodd.pos Y (by
  have h2 : (baseDistance x (cellCentre 0 Y) : ℝ) ≤
      ((cellSupDist (enclosingCell x) Y : ℝ) + 1) * (F.blockSide : ℝ) ^ F.top := by
    exact_mod_cast (baseDistance_le_cellSupDist_add_one_mul hodd hj x Y)
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (BlockAverages.blockScale_pos F hodd.pos).le))
private theorem tentCutoff_eq_one_on_ball (hodd : Odd F.blockSide) {z : F.Cell} {d : ℕ}
    (hd : cellSupDist z Y + d + 6 ≤ r) {j : ℕ} (hj : j ≤ F.top) {x : F.Site j} (hx : x ∈ sitesOfCells S j)
    (hc : enclosingCell x ∈ cellBall S z 4) : tentCutoff F Y ((r : ℝ) - d) j x = 1 := by
  refine tentCutoff_eq_one_of_near hodd hj hx Y ?_
  have h1 : cellSupDist z (enclosingCell x) ≤ 4 := (Finset.mem_filter.1 hc).2
  have h2 := BlockAverages.PatchLocality.cellSupDist_triangle (enclosingCell x) z Y
  rw [BlockLines.cellSupDist_comm (enclosingCell x) z] at h2
  rw [le_sub_iff_add_le]; exact_mod_cast (show cellSupDist (enclosingCell x) Y + 2 + d ≤ r by omega)
theorem localNorm_outerCut_eq_zero (hodd : Odd F.blockSide) (R : F.FieldChain) (A : ChainChart F) {z : F.Cell}
    (hr : 1000 ≤ r) (hz : cellSupDist z Y ≤ r - 236) : localNorm S R (outerCut Y r A) (constOneWeights F) z = 0 := by
  refine localNorm_chartSmul_zero hodd R A z (fun j x => 1 - tentCutoff F Y ((r : ℝ) - 230) j x) ?_
  intro j hj x hx hc
  simpa using sub_eq_zero.2 (tentCutoff_eq_one_on_ball (r := r) (Y := Y) (d := 230) hodd (by omega) hj hx hc).symm
theorem supportedNear_innerCut (hodd : Odd F.blockSide) (hr : 1000 ≤ r) (A : ChainChart F) :
    SupportedNear S Y (r - 202 - 10) (innerCut Y r A) := by
  have vanishes {j} (hj : j ≤ F.top) {b} (hb : b ∈ innerBonds S j)
      (hd : r - 202 - 10 < cellSupDist (enclosingCell b.1) Y) : tentCutoff F Y ((r : ℝ) - 230) j b.1 = 0 := by
    refine tentCutoff_eq_zero_of_far hodd hj (ChartCoordinates.innerBonds_ends hb).1 Y ?_
    have h2 : r ≤ cellSupDist (enclosingCell b.1) Y + 211 := by omega
    linarith [(show (r : ℝ) ≤ (cellSupDist (enclosingCell b.1) Y : ℝ) + 211 by exact_mod_cast h2)]
  exact ⟨fun b hb hd => by simp only [innerCut, Offsets.chartSmul, vanishes (Nat.zero_le _) hb hd, zero_smul],
    fun j hj b hb hd => by simp only [innerCut, Offsets.chartSmul, vanishes (by omega) hb hd, zero_smul]⟩
def nearConst (δ C₀ : ℝ) : ℝ := Real.exp (3 * δ) * C₀
def gaugeDiffConst (Kg δ C₀ : ℝ) : ℝ := Kg * (11700 * nearConst δ C₀)
def supConst (Cd δ C₀ : ℝ) : ℝ := Real.exp (3 * δ) * (11700 * nearConst δ C₀) * Real.sqrt Cd
def formConst (Kp Kg Cd δ C₀ : ℝ) : ℝ := Kp * (gaugeDiffConst Kg δ C₀ * Real.sqrt Cd)
def cutConst : ℝ := Real.exp 1 * (20737 * 6561)
def tailConst (Cd δ C₀ : ℝ) : ℝ := Real.exp (3 * (δ / 2)) * (Real.exp (3 * δ) * (supConst Cd δ C₀ + C₀)) * Real.sqrt Cd
def finalConst (Kp Kg Cd δ C₀ H CT : ℝ) : ℝ :=
  let G := formConst Kp Kg Cd δ C₀
  Real.exp (6 * δ) * (2 * (H * CT * (tailConst Cd δ C₀ * Real.exp (3 * δ / 2) * cutConst + G) + G))
theorem chartMove_split (W A : ChainChart F) (v : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    chartMove W A (-1) = chartMove (chartMove W (chartMove A (baseOnlyChart v) (-1)) (-1)) (baseOnlyChart v) (-1) := by
  apply chainChart_ext
  all_goals
    funext; simp only [chartMove, baseOnlyChart, neg_one_smul_imag]; abel
theorem localNorm_diff_le (hodd : Odd F.blockSide) (hdel : 0 ≤ δ) (hr : 1000 ≤ r) (Rc : F.FieldChain)
    (W : ChainChart F) (A' : ChainChart F') {z : F.Cell} (hz : cellSupDist z Y ≤ 3) {P : ℝ}
    (h1 : BlockAverages.weightedNorm S Rc (chartMove W (cutTranslate Y Y' r A') (-1))
      (classWeight F (fun x => -δ * (cellSupDist x Y : ℝ)) 0 0) ≤ P) :
    localNorm S Rc (chartMove W (chartTranslate Y Y' A') (-1)) (constOneWeights F) z ≤ Real.exp (6 * δ) * P := by
  have hone {j : ℕ} (hj : j ≤ F.top) {x : F.Site j} : x ∈ sitesOfCells S j →
      enclosingCell x ∈ cellBall S z 4 → tentCutoff F Y ((r : ℝ) - 200) j x = 1 := fun hx hc => by
    simpa using tentCutoff_eq_one_on_ball (r := r) (Y := Y) (d := 200) hodd (by omega) hj hx hc
  have e1 : localNorm S Rc (chartMove W (chartTranslate Y Y' A') (-1)) (constOneWeights F) z =
      localNorm S Rc (chartMove W (cutTranslate Y Y' r A') (-1)) (constOneWeights F) z := by
    refine localNorm_congr hodd Rc _ z (fun b hb => ?_) (fun j hj b hb => ?_)
    · obtain ⟨a1, a2⟩ := mem_bondsOver.1 hb
      show _ + (-1 : ℝ) • (chartTranslate Y Y' A').fine b.1 b.2 =
        _ + (-1 : ℝ) • (tentCutoff F Y ((r : ℝ) - 200) 0 b.1 • (chartTranslate Y Y' A').fine b.1 b.2)
      rw [hone (Nat.zero_le _) (Finset.mem_product.1 (Finset.mem_filter.1 a1).1).1 a2, one_smul]
    · obtain ⟨a1, a2⟩ := mem_bondsOver.1 hb
      show _ + (-1 : ℝ) • (chartTranslate Y Y' A').coarse j b.1 b.2 =
        _ + (-1 : ℝ) • (tentCutoff F Y ((r : ℝ) - 200) (j + 1) b.1 • (chartTranslate Y Y' A').coarse j b.1 b.2)
      rw [hone (by omega) (Finset.mem_product.1 (Finset.mem_filter.1 a1).1).1 a2, one_smul]
  refine e1.symm ▸ (localNorm_le_exp_mul_weighted (-δ) Rc _ Y z).trans ?_
  rw [abs_neg, abs_of_nonneg hdel, neg_mul, sub_neg_eq_add]
  have hd : (cellSupDist z Y : ℝ) ≤ 3 := by exact_mod_cast hz
  have hexp : Real.exp (3 * δ + δ * (cellSupDist z Y : ℝ)) ≤ Real.exp (6 * δ) := by
    apply Real.exp_le_exp.2; linarith [mul_le_mul_of_nonneg_left hd hdel]
  exact mul_le_mul hexp h1 (CoordinateSeminorms.weightedNorm_nonneg _ _ _ _) (Real.exp_pos _).le
end Comparison
section Readers
variable {a θ δ C₀ rL r' : ℝ} {S : Finset F.Cell} {V : F.GaugeField F.top} {k : ℕ}
  {b : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} {Wf : (Fin k → ℂ) → ComplexChainChart F}
def realFamilyChart (Wf : (Fin k → ℂ) → ComplexChainChart F) (x : Fin k → ℝ) : ChainChart F := (Wf (ofRealVec x)).re
theorem analyticAt_linear_chartValues (hfam : IsComplexCriticalFamily a θ δ C₀ rL r' S V b X Wf) (hr' : 0 < r')
    (ℓ : ChartValues S →ₗ[ℝ] ℝ) : AnalyticAt ℝ (fun x : Fin k → ℝ => ℓ (chartValues S (realFamilyChart Wf x))) 0 := by
  let ιL : (Fin k → ℝ) →L[ℝ] (Fin k → ℂ) := _root_.YangMills.Construction.Analytic.complexifyCLM
  have hg := hfam.analytic 0 (by simpa using hr') ℓ
  have hg' : AnalyticAt ℂ (fun ζ' => (ℓ (chartValues S (Wf ζ').re) : ℂ) +
      Complex.I * (ℓ (chartValues S (Wf ζ').im) : ℂ)) (ιL 0) := by rwa [map_zero]
  have h1 : AnalyticAt ℝ (fun x => ((ℓ (chartValues S (Wf (ιL x)).re) : ℂ) +
      Complex.I * (ℓ (chartValues S (Wf (ιL x)).im) : ℂ)).re) 0 :=
    (Complex.reCLM.analyticAt _).comp ((hg'.restrictScalars).comp (ιL.analyticAt 0))
  simpa only [realFamilyChart, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, sub_zero, add_zero] using! h1
def realFamilyValues (S : Finset F.Cell) (Wf : (Fin k → ℂ) → ComplexChainChart F) (x : Fin k → ℝ) :
    ChartValues S := chartValues S (realFamilyChart Wf x)
theorem analyticAt_realFamilyValues (hfam : IsComplexCriticalFamily a θ δ C₀ rL r' S V b X Wf) (hr' : 0 < r') :
    AnalyticAt ℝ (realFamilyValues S Wf) 0 := by
  let basis := Module.finBasis ℝ (ChartValues S)
  have e : realFamilyValues S Wf = fun x => ∑ i, basis.repr (realFamilyValues S Wf x) i • basis i :=
    funext fun x => (basis.sum_repr _).symm
  rw [e]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_linear_chartValues hfam hr' (basis.coord i)).smul analyticAt_const
theorem chartValues_chartMixedDeriv (T : (Fin k → ℝ) → ChainChart F)
    (hT : AnalyticAt ℝ (fun ζ => chartValues S (T ζ)) 0) {m : ℕ} (e : Fin m ↪ Fin k) : chartValues S
    (chartMixedDeriv T e) = iteratedFDeriv ℝ m (fun ζ => chartValues S (T ζ)) 0 (fun l => Pi.single (e l) 1) := by
  have hc : ContDiffAt ℝ (m : WithTop ℕ∞) (fun ζ => chartValues S (T ζ)) 0 := hT.contDiffAt
  have project (L : ChartValues S →ₗ[ℝ] imaginaryQuaternions) := congrArg (fun M => M
    (fun l => (Pi.single (e l) 1 : Fin k → ℝ))) (L.toContinuousLinearMap.iteratedFDeriv_comp_left hc (i := m) le_rfl)
  refine Prod.ext (funext fun x => ?_) (funext fun j => funext fun x => ?_)
  · exact project { toFun := fun p => p.1 x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · exact project { toFun := fun p => p.2 j x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
theorem linear_chartValues_chartMixedDeriv (hfam : IsComplexCriticalFamily a θ δ C₀ rL r' S V b X Wf)
    (hr' : 0 < r') {m : ℕ} (e : Fin m ↪ Fin k) (ℓ : ChartValues S →ₗ[ℝ] ℝ) :
    ℓ (chartValues S (chartMixedDeriv (realFamilyChart Wf) e)) =
      iteratedFDeriv ℝ m (fun x => ℓ (chartValues S (realFamilyChart Wf x))) 0 (fun l => Pi.single (e l) 1) := by
  have hc : ContDiffAt ℝ (m : WithTop ℕ∞) (realFamilyValues S Wf) 0 := (analyticAt_realFamilyValues hfam hr').contDiffAt
  have hp := (LinearMap.toContinuousLinearMap ℓ).iteratedFDeriv_comp_left hc (i := m) le_rfl
  have := congrArg (fun M => M (fun l => (Pi.single (e l) 1 : Fin k → ℝ))) hp
  rw [chartValues_chartMixedDeriv (S := S) (realFamilyChart Wf) (analyticAt_realFamilyValues hfam hr') e]
  exact this.symm
end Readers
variable {S : Finset F.Cell} in
-- Across
theorem withinCellRadius_add_single (hL : 0 < F.blockSide) {j ρ : ℕ} (hj : j ≤ F.top) {p : Fin 4 → ℤ}
    (hp : WithinCellRadius F.blockSide F.top ρ j p) (i : Fin 4) :
    WithinCellRadius F.blockSide F.top (ρ + 1) j (p + Pi.single i 1) := fun l => by
  have hL0 : (0 : ℤ) < F.blockSide := by exact_mod_cast hL
  have h1 := hp l
  have h2 : |(p + (Pi.single i 1 : Fin 4 → ℤ)) l| ≤ |p l| + 1 := by
    simp only [Pi.add_apply]; refine (abs_add_le _ _).trans ?_
    exact add_le_add le_rfl (by by_cases h : l = i <;> simp [h])
  have h3 : (F.blockSide : ℤ) ^ j ≤ (F.blockSide : ℤ) ^ F.top := pow_le_pow_right₀ (by omega) hj
  have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos hL0 j).le
  push_cast; nlinarith
theorem rotatedField_zero {k : ℕ} (b : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (V : F.GaugeField F.top) :
    rotatedField (bondSpread b X 0) V = V := funext fun y => funext fun i => by
  simp [rotatedField, bondSpread, BlockAverages.expUnit_at_zero]
end YangMills.Construction.BlockAverages.AgreeingPairs
end

namespace YangMills.Construction.CellTransport
open BlockAverages BlockAverages.Offsets CoordinateSeminorms TwistedTops
variable {F F' : BlockFrame}
theorem FramePairing.symm {S : Finset F.Cell} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
    (t : FramePairing S S' Y Y' r) : FramePairing S' S Y' Y r where
  blockSide_odd := t.blockSide_eq ▸ t.blockSide_odd
  blockSide_eq := t.blockSide_eq.symm
  depth_eq := t.depth_eq.symm
  extent_cond := t.extent_cond'
  extent_cond' := t.extent_cond
  mem_iff h hb := (t.mem_iff h hb).symm
variable {S : Finset F.Cell} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
theorem FramePairing.top_eq (t : FramePairing S S' Y Y' r) : F'.top = F.top := by
  show F'.depth + 1 = F.depth + 1; rw [t.depth_eq]
structure MatchedCells (B : Finset F.Cell) (B' : Finset F'.Cell) (Y : F.Cell) (Y' : F'.Cell) (d : ℕ) : Prop where
  near : ∀ y ∈ B, cellSupDist y Y ≤ d
  near' : ∀ y ∈ B', cellSupDist y Y' ≤ d
  mem_iff : ∀ o : Fin 4 → ℤ, (∀ i, |o i| ≤ (d : ℤ)) → (Y + siteOfCoords F.top o ∈ B ↔ Y' + siteOfCoords F'.top o ∈ B')
theorem MatchedCells.symm {B : Finset F.Cell} {B' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell} {d : ℕ}
    (b : MatchedCells B B' Y Y' d) : MatchedCells B' B Y' Y d := ⟨b.near', b.near, fun o ho => (b.mem_iff o ho).symm⟩
theorem withinCellRadius_of_unit_margin {L n j r : ℕ} {p : Fin 4 → ℤ}
    (hp : ∀ i, (L : ℤ) ^ j * (|p i| + 1) ≤ (r : ℤ) * (L : ℤ) ^ n) :
    WithinCellRadius L n r j p := fun i =>
  (mul_le_mul_of_nonneg_left (by omega : |p i| ≤ |p i| + 1) (by positivity)).trans (hp i)
private theorem radius_mono {L n j r r' : ℕ} {p : Fin 4 → ℤ}
    (hp : WithinCellRadius L n r j p) (h : r ≤ r') : WithinCellRadius L n r' j p := fun i =>
  (hp i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
variable (t : FramePairing S S' Y Y' r) {B : Finset F.Cell} {B' : Finset F'.Cell} {d : ℕ}
    (hb : MatchedCells B B' Y Y' d) (hd : d + 2 ≤ r)
include t B B' d hb hd
private theorem matched_site {j : ℕ} (hj : j ≤ F.top) (x : F.Site j) (hc : enclosingCell x ∈ B) :
    ∃ p : Fin 4 → ℤ, x = siteAtOffset j Y p ∧
      (∀ i, (F.blockSide : ℤ) ^ j * (|p i| + 1) ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ F.top) ∧
      translateSite Y Y' x = siteAtOffset j Y' p ∧ translateSite Y' Y (translateSite Y Y' x) = x ∧
      enclosingCell (translateSite Y Y' x) ∈ B' := by
  have hodd := t.blockSide_odd
  obtain ⟨o, h, ho, hh, hco, _, ex, bounds⟩ := CellDistances.exists_bounded_offsets_from_cell hodd hj x Y (hb.near _ hc)
  have hw2 := fun i => (bounds i).2
  set p : Fin 4 → ℤ := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * o i) + h with hp
  change x = siteAtOffset j Y p at ex
  have hsideρ (i) : F.extent i = 0 ∨ 2 * (d + 1) + 2 < F.extent i := (t.extent_cond i).imp id fun e => by omega
  have hsideρ' (i) : F'.extent i = 0 ∨ 2 * (d + 1) + 2 < F'.extent i := (t.extent_cond' i).imp id fun e => by omega
  have hw : WithinCellRadius F.blockSide F.top (d + 1) j p := withinCellRadius_of_unit_margin hw2
  have e1 : translateSite Y Y' x = siteAtOffset j Y' p :=
    ex.symm ▸ AgreeingPairs.translateSite_siteAtOffset hodd.pos hj Y Y' hsideρ hw
  have hn := t.top_eq; have hj' : j ≤ F'.top := hn ▸ hj
  have hw'' : WithinCellRadius F'.blockSide F'.top (d + 1) j p := by rwa [t.blockSide_eq, hn]
  have e2 : translateSite Y' Y (siteAtOffset j Y' p) = x :=
    ex.symm ▸ (AgreeingPairs.translateSite_siteAtOffset (t.blockSide_eq ▸ hodd.pos) hj' Y' Y hsideρ' hw'')
  refine ⟨p, ex, hw2, e1, by rw [e1, e2], ?_⟩
  have hcube' : h ∈ centredCube (F'.blockSide ^ (F'.top - j)) := by rwa [t.blockSide_eq, hn]
  have hp' : siteAtOffset j Y' p = cellCentre j (Y' + siteOfCoords F'.top o) + siteOfCoords j h := by
    unfold siteAtOffset
    rw [cellCentre_add j hj', add_assoc, ← _root_.YangMills.Construction.BlockAverages.siteOfCoords_add]
    suffices e : (fun i => (F'.blockSide : ℤ) ^ (F'.top - j) * o i) + h = p by rw [e]
    · rw [t.blockSide_eq, hn]
  have hcell' : enclosingCell (siteAtOffset j Y' p) = Y' + siteOfCoords F'.top o :=
    hp'.symm ▸ (CoordinateSeminorms.enclosingCell_cellCentre_add (t.blockSide_eq ▸ hodd) _ h hcube')
  show enclosingCell (translateSite Y Y' x) ∈ _; simpa only [e1, hcell'] using (hb.mem_iff o ho).1 (hco ▸ hc)
-- Translate the base site once, leaving the direction or oriented plane unchanged.
private theorem sum_over_matched_cells {M : Type*} {I : Type} [AddCommMonoid M] {j : ℕ} (hj : j ≤ F.top)
    (s : Finset (F.Site j × I)) (s' : Finset (F'.Site j × I)) (f : F.Site j × I → M) (f' : F'.Site j × I → M)
    (hs : ∀ p i, WithinCellRadius F.blockSide F.top (d + 1) j p →
      ((siteAtOffset j Y p, i) ∈ s ↔ (siteAtOffset j Y' p, i) ∈ s'))
    (hf : ∀ (p : Fin 4 → ℤ) (i : I), (∀ l, (F.blockSide : ℤ) ^ j * (|p l| + 1) ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ F.top) →
      (siteAtOffset j Y p, i) ∈ s → f (siteAtOffset j Y p, i) = f' (siteAtOffset j Y' p, i)) :
    ∑ x ∈ s.filter (fun x => enclosingCell x.1 ∈ B), f x = ∑ x ∈ s'.filter (fun x => enclosingCell x.1 ∈ B'), f' x := by
  have hleft := matched_site t hb hd hj
  have hright := matched_site t.symm hb.symm hd (show j ≤ F'.top by rwa [t.top_eq])
  refine Finset.sum_nbij' (fun x => (translateSite Y Y' x.1, x.2)) (fun x => (translateSite Y' Y x.1, x.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ hx; obtain ⟨hin, hc⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, e, hp, et, -, hc'⟩ := hleft x hc; refine Finset.mem_filter.2 ⟨?_, hc'⟩
    show (translateSite Y Y' x, i) ∈ s'
    simpa only [et] using (hs p i (withinCellRadius_of_unit_margin hp)).1 (e ▸ hin)
  · rintro ⟨x, i⟩ hx; obtain ⟨hin, hc⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, e, hp, et, -, hc'⟩ := hright x hc; rw [t.blockSide_eq, t.top_eq] at hp
    refine Finset.mem_filter.2 ⟨?_, hc'⟩; show (translateSite Y' Y x, i) ∈ s
    simpa only [et] using (hs p i (withinCellRadius_of_unit_margin hp)).2 (e ▸ hin)
  · intro x hx; obtain ⟨_, -, -, -, e, -⟩ := hleft x.1 (Finset.mem_filter.1 hx).2
    exact Prod.ext e rfl
  · intro x hx
    obtain ⟨_, -, -, -, e, -⟩ := hright x.1 (Finset.mem_filter.1 hx).2; exact Prod.ext e rfl
  · rintro ⟨x, i⟩ hx; obtain ⟨hin, hc⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, e, hp, et, -, -⟩ := hleft x hc
    show f (x, i) = f' (translateSite Y Y' x, i); rw [et, e]; exact hf p i hp (e ▸ hin)
theorem sum_bonds_of_matched_cells {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : j ≤ F.top)
    (hS : ∀ q : Fin 4 → ℤ, WithinCellRadius F.blockSide F.top (d + 2) j q →
      (siteAtOffset j Y q ∈ sitesOfCells S j ↔ siteAtOffset j Y' q ∈ sitesOfCells S' j))
    (f : F.Site j × Fin 4 → M) (f' : F'.Site j × Fin 4 → M) (hf : ∀ (p : Fin 4 → ℤ) (i : Fin 4),
      (∀ l, (F.blockSide : ℤ) ^ j * (|p l| + 1) ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ F.top) →
      (siteAtOffset j Y p, i) ∈ innerBonds S j → f (siteAtOffset j Y p, i) = f' (siteAtOffset j Y' p, i)) :
    ∑ x ∈ bondsOver S B j, f x = ∑ x ∈ bondsOver S' B' j, f' x := by
  refine sum_over_matched_cells t hb hd hj (innerBonds S j) (innerBonds S' j) f f' (@fun p i hp => ?_) hf
  have h₀ := hS p (radius_mono hp (by omega))
  have h₁ := hS _ (AgreeingPairs.withinCellRadius_add_single t.blockSide_odd.pos hj hp i)
  simp only [innerBonds, Finset.mem_filter, Finset.mem_product]
  simp only [siteAtOffset, BlockAverages.siteOfCoords_add,
    ← add_assoc, unitStep_eq, LatticeFractionalIntegration.basisVector] at h₀ h₁ ⊢
  rw [h₀, h₁]
theorem sum_plaquettes_of_matched_cells {M : Type*} [AddCommMonoid M]
    (hS : ∀ q : Fin 4 → ℤ, WithinCellRadius F.blockSide F.top (d + 3) 0 q →
      (siteAtOffset 0 Y q ∈ sitesOfCells S 0 ↔ siteAtOffset 0 Y' q ∈ sitesOfCells S' 0))
    (f : F.Site 0 × Fin 4 × Fin 4 → M) (f' : F'.Site 0 × Fin 4 × Fin 4 → M)
    (hf : ∀ (p : Fin 4 → ℤ) (μ ν : Fin 4), (∀ i, |p i| + 1 ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ F.top) →
      (siteAtOffset 0 Y p, μ, ν) ∈ innerPlaquettes S 0 →
        f (siteAtOffset 0 Y p, μ, ν) = f' (siteAtOffset 0 Y' p, μ, ν)) :
    ∑ x ∈ plaquettesOver S B 0, f x = ∑ x ∈ plaquettesOver S' B' 0, f' x := by
  refine sum_over_matched_cells t hb hd (Nat.zero_le _) (innerPlaquettes S 0) (innerPlaquettes S' 0) f f' ?_ ?_
  · rintro p ⟨i, k⟩ hp
    have step := AgreeingPairs.withinCellRadius_add_single t.blockSide_odd.pos (Nat.zero_le _) hp
    have h₀ := hS p (radius_mono hp (by omega))
    have h₁ := hS _ (radius_mono (step i) (by omega))
    have h₂ := hS _ (radius_mono (step k) (by omega))
    have h₃ := hS _ (AgreeingPairs.withinCellRadius_add_single t.blockSide_odd.pos (Nat.zero_le _) (step i) k)
    simp only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, plaquetteCorners, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, siteAtOffset, BlockAverages.siteOfCoords_add, ← add_assoc, unitStep_eq,
      LatticeFractionalIntegration.basisVector] at h₀ h₁ h₂ h₃ ⊢
    rw [h₀, h₁, h₂, h₃]
  · rintro p ⟨i, k⟩ hp; exact hf p i k (fun l => by simpa using hp l)
end YangMills.Construction.CellTransport
