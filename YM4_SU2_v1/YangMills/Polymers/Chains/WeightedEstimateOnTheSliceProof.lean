import YangMills.Polymers.Defects.TopHotPlaquettesPayProof
import YangMills.Polymers.Chains.SmoothWeightsThroughTheCurlProof
import YangMills.Polymers.Defects.CellsPutBackProof
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
namespace WeightedSlice
variable {S : Finset F.Cell}
alias classWeight_pos := _root_.YangMills.Construction.NearlyFlatDifferences.classWeight_pos
theorem scalar_bound (a A K ε σ τ B N p m v bs cs nO r1 e2 dq1 dq2 csm b₀ Xp Xn M0 Rf : ℝ)
    (hA : 0 < A) (ha : A ^ 2 = a) (hK : 0 < K) (hε0 : 0 ≤ ε) (hε : ε * (K + A * K + 1) ≤ 1 / 16)
    (hσ0 : 0 ≤ σ) (hτ0 : 0 ≤ τ) (hB : 0 ≤ B) (hσ : 36 * (K * (1 + A) * σ) ≤ 1 / 8)
    (hτ : 16 * (τ * K ^ 2) ≤ 1 / 4) (hN0 : 0 ≤ N)
    (hN : N ^ 2 = p ^ 2 + a * m ^ 2 + a * v ^ 2) (hbs0 : 0 ≤ bs) (hnO0 : 0 ≤ nO)
    (hr10 : 0 ≤ r1) (he20 : 0 ≤ e2) (hd10 : 0 ≤ dq1) (hd20 : 0 ≤ dq2) (hb00 : 0 ≤ b₀)
    (hnO : nO + bs ≤ K * N) (hcs : cs ≤ nO) (hr1 : r1 ≤ ε * bs) (he2 : e2 ≤ ε * nO)
    (hdq : dq1 + dq2 ≤ σ * csm) (hcsm : csm ≤ 2 * cs + b₀)
    (hM0 : 3 / 4 * p ^ 2 - 2 * p * r1 - p * dq1 + a * m ^ 2 + a * (3 / 4 * v ^ 2 - 2 * v * e2 - v * dq2) ≤ M0)
    (hXp : Xp ≤ 2 * p + 2 * r1 + dq1) (hXn : Xn ≤ 2 * v + 2 * e2 + dq2)
    (hb0 : b₀ ≤ K * (Xp + A * m + A * Xn)) (hRf : M0 - τ * nO * b₀ ≤ Rf) (hRB : Rf ≤ B * b₀) : nO ≤ 64 * K ^ 2 * B := by
  subst a; rw [← mul_pow, ← mul_pow] at hN
  have hp : p ≤ N := le_of_sq_le_sq (by linarith only [hN, sq_nonneg (A * m), sq_nonneg (A * v)]) hN0
  have hm : A * m ≤ N := le_of_sq_le_sq (by linarith only [hN, sq_nonneg p, sq_nonneg (A * v)]) hN0
  have hv : A * v ≤ N := le_of_sq_le_sq (by linarith only [hN, sq_nonneg p, sq_nonneg (A * m)]) hN0
  have hnOK : nO ≤ K * N := (le_add_of_nonneg_right hbs0).trans hnO
  -- Bound the two perturbations together in the same weights as the energy.
  have hsmall : 2 * r1 + 2 * (A * e2) ≤ N / 8 := by
    have hsum : bs + A * nO ≤ (K + A * K + 1) * N := by
      linarith only [hnO, hnO0, hN0, mul_le_mul_of_nonneg_left hnOK hA.le]
    linarith only [hr1, mul_le_mul_of_nonneg_left he2 hA.le,
      mul_le_mul_of_nonneg_left hsum hε0, mul_le_mul_of_nonneg_right hε hN0]
  let D := (1 + A) * (dq1 + dq2)
  have hdA : dq1 + A * dq2 ≤ D := by unfold D; linarith only [hd20, mul_nonneg hA.le hd10]
  have hb1 : b₀ ≤ K * (6 * N + D) := by
    refine hb0.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    linarith only [hp, hm, hv, hN0, hsmall, hXp, mul_le_mul_of_nonneg_left hXn hA.le, hdA]
  have hD : D ≤ N / 8 := by
    have hc : csm ≤ K * (8 * N + D) := by linarith only [hcsm, hb1, hcs.trans hnOK]
    have h : D ≤ 1 / 288 * (8 * N + D) := by
      have hκ : K * (1 + A) * σ ≤ 1 / 288 := by linarith only [hσ]
      refine le_trans (mul_le_mul_of_nonneg_left (hdq.trans (mul_le_mul_of_nonneg_left hc hσ0))
        (show 0 ≤ 1 + A by positivity)) ?_
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hκ (show 0 ≤ 8 * N + D by unfold D; positivity))
    linarith only [h, hN0]
  have hb2 : b₀ ≤ 16 * (K * N) := by linarith only [hb1, mul_le_mul_of_nonneg_left hD hK.le, mul_nonneg hK.le hN0]
  -- Each component is bounded by N, so the combined error costs at most N² / 4.
  have hM : 1 / 2 * N ^ 2 ≤ M0 := by
    have herr : 2 * r1 + dq1 + A * (2 * e2 + dq2) ≤ N / 4 := by linarith only [hsmall, hdA, hD]
    linarith only [hM0, hN, sq_nonneg (A * m), mul_le_mul_of_nonneg_left herr hN0,
      mul_le_mul_of_nonneg_right hp (show 0 ≤ 2 * r1 + dq1 by positivity),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ A * (2 * e2 + dq2) by positivity)]
  have hR : 1 / 4 * N ^ 2 ≤ Rf := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hnOK hτ0) hb2 hb00 (by positivity)
    linarith only [hM, hRf, h, mul_le_mul_of_nonneg_right hτ (sq_nonneg N)]
  have hNle : N ≤ 64 * K * B := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h]; positivity
    · refine le_of_mul_le_mul_right ?_ h; linarith only [hR, hRB, mul_le_mul_of_nonneg_left hb2 hB]
  exact hnOK.trans ((mul_le_mul_of_nonneg_left hNle hK.le).trans_eq (by ring))
theorem weighted_inner_bounds {ι : Type} (s : Finset ι) (d r g : ι → ℍ[ℝ]) (ω W : ι → ℝ)
    (hW : ∀ i ∈ s, 0 < W i) (hω : ∀ i ∈ s, 0 < ω i) (h1 : ∀ i ∈ s, 3 / 4 * W i ^ 2 ≤ ω i ^ 2)
    (h2 : ∀ i ∈ s, ω i ^ 2 ≤ 2 * W i ^ 2) : 3 / 4 * Real.sqrt (∑ i ∈ s, (W i * ‖d i‖) ^ 2) ^ 2 -
        2 * Real.sqrt (∑ i ∈ s, (W i * ‖d i‖) ^ 2) * Real.sqrt (∑ i ∈ s, ((ω i)⁻¹ * ‖r i‖) ^ 2) -
        Real.sqrt (∑ i ∈ s, (W i * ‖d i‖) ^ 2) * Real.sqrt (∑ i ∈ s, ((W i)⁻¹ * ‖g i‖) ^ 2) ≤
      ∑ i ∈ s, inner ℝ (d i) ((ω i ^ 2) • d i + r i - g i) ∧
    Real.sqrt (∑ i ∈ s, ((W i)⁻¹ * ‖(ω i ^ 2) • d i + r i - g i‖) ^ 2) ≤
      2 * Real.sqrt (∑ i ∈ s, (W i * ‖d i‖) ^ 2) + 2 * Real.sqrt (∑ i ∈ s, ((ω i)⁻¹ * ‖r i‖) ^ 2) +
        Real.sqrt (∑ i ∈ s, ((W i)⁻¹ * ‖g i‖) ^ 2) := by
  let P i := W i * ‖d i‖
  let E i := 2 * ((ω i)⁻¹ * ‖r i‖) + (W i)⁻¹ * ‖g i‖
  -- The same residual controls the energy pairing and the dual norm.
  have hres (i) (hi : i ∈ s) : ‖r i - g i‖ ≤ W i * E i := by
    have hw := hW i hi; have ho := hω i hi
    have h : ω i ≤ 2 * W i :=
      (abs_le_of_sq_le_sq' (show ω i ^ 2 ≤ (2 * W i) ^ 2 by
        nlinarith only [h2 i hi, sq_nonneg (W i)]) (by positivity)).2
    refine (norm_sub_le _ _).trans ?_
    unfold E; rw [mul_add, mul_inv_cancel_left₀ hw.ne']; refine add_le_add ?_ le_rfl
    field_simp; linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (r i))]
  have hE := CoercivityProof.ellTwo_add s (fun i => 2 * ((ω i)⁻¹ * ‖r i‖)) (fun i => (W i)⁻¹ * ‖g i‖)
  rw [CoercivityProof.ellTwo_const_mul s (fun i => (ω i)⁻¹ * ‖r i‖) (c := 2) (by norm_num)] at hE
  unfold CoercivityProof.ellTwo at hE; constructor
  · have hsum : 3 / 4 * (∑ i ∈ s, P i ^ 2) - ∑ i ∈ s, P i * E i ≤
        ∑ i ∈ s, inner ℝ (d i) ((ω i ^ 2) • d i + r i - g i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i hi => ?_
      rw [add_sub_assoc, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have h := (abs_real_inner_le_norm (d i) (r i - g i)).trans (mul_le_mul_of_nonneg_left (hres i hi) (norm_nonneg _))
      unfold P; linarith only [(abs_le.mp h).1, mul_le_mul_of_nonneg_right (h1 i hi) (sq_nonneg ‖d i‖)]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h := (Real.sum_mul_le_sqrt_mul_sqrt s P E).trans (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))
    unfold P at h hsum; linarith only [hsum, h]
  · have h := CoercivityProof.ellTwo_add s (fun i => 2 * P i) E
    rw [CoercivityProof.ellTwo_const_mul s P (c := 2) (by norm_num)] at h
    rw [add_assoc]; refine le_trans ?_ (h.trans (add_le_add le_rfl hE))
    refine CoercivityProof.ellTwo_mono s (fun i hi => by positivity [hW i hi]) (fun i hi => ?_)
    rw [inv_mul_le_iff₀ (hW i hi), add_sub_assoc, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hres i hi))
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    unfold P; linarith only [mul_le_mul_of_nonneg_right (h2 i hi) (norm_nonneg (d i))]
theorem invertedWeights_classWeight (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) :
    invertedWeights (classWeight F φ θ p) = classWeight F (fun y => -φ y) (-θ) p := funext fun j => funext fun x => by
  simp only [invertedWeights, classWeight, neg_neg]
  have h := CoordinateSeminorms.scaleRadius_pos hL j p x
  have hr : 0 ≤ scaleRadius F j p x / (F.blockSide : ℝ) ^ F.top := div_nonneg h.le (by positivity)
  rw [mul_inv, ← Real.exp_neg, Real.rpow_neg hr, inv_inv]
open CoordinateSeminorms in
theorem cellwiseL4Norm_le_weightedNorm (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) :
    cellwiseL4Norm S (w 0) (fun x i => U.fine x i) ≤ weightedNorm S R U w := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun z hz => ?_)
  rw [localNorm, Real.sq_sqrt (localNormSq_nonneg S _ R U w)]
  refine le_trans ?_ (localNormSq_mono_cells S (BlockWeights.singleton_subset_cellBall hz) R U w)
  exact ChartNorms.sqrt_sum_pow_four_le_localNormSq S {z} R U w
theorem sqrt_add_le (x y : ℝ) : Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩; rw [add_sq, Real.sq_sqrt', Real.sq_sqrt']
  linarith only [le_max_left x (0 : ℝ), le_max_left y (0 : ℝ),
    show 0 ≤ 2 * Real.sqrt x * Real.sqrt y by positivity]
theorem cellwiseL4Norm_difference_le (S : Finset F.Cell) (R : F.FieldChain) (W Wi : F.SiteWeights)
    (ω : F.Site 0 → ℝ) (U U₂ : ChainChart F) (v : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (hWp : ∀ (j : ℕ) (x : F.Site j), 0 < W j x) (hWi : ∀ (j : ℕ) (x : F.Site j), Wi j x = (W j x)⁻¹)
    (hω1 : ∀ x ∈ sitesOfCells S 0, 3 / 4 * W 0 x ^ 2 ≤ ω x ^ 2 ∧ ω x ^ 2 ≤ 2 * W 0 x ^ 2)
    (hsplit : ∀ x i, (((chartWeightSq ω W U).fine x i : imaginaryQuaternions) : ℍ[ℝ]) = U₂.fine x i + v x i) :
    cellwiseL4Norm S (Wi 0) (fun x i => v x i) ≤
      2 * cellwiseL4Norm S (W 0) (fun x i => U.fine x i) + weightedNorm S R U₂ Wi := by
  have hWi0 (x) : 0 ≤ Wi 0 x := by simpa only [hWi] using (inv_pos.2 (hWp 0 x)).le
  refine le_trans (CoordinateSeminorms.cellwiseL4Norm_le_mul_add S (Wi 0) (W 0) (Wi 0)
    (fun x i => v x i) (fun x i => U.fine x i) (fun x i => U₂.fine x i)
    2 (by norm_num) hWi0 (@fun b hb => ?_)) (add_le_add le_rfl (cellwiseL4Norm_le_weightedNorm (S := S) R U₂ Wi))
  have hω : Wi 0 b.1 * ω b.1 ^ 2 ≤ 2 * W 0 b.1 := by
    rw [hWi]
    exact (inv_mul_le_iff₀ (hWp _ _)).mpr (by linarith [(hω1 _ ((ChartCoordinates.innerBonds_ends (j := 0) hb).1)).2])
  have e : (v b.1 b.2 : ℍ[ℝ]) = ω b.1 ^ 2 • (U.fine b.1 b.2 : ℍ[ℝ]) - U₂.fine b.1 b.2 := by
    rw [eq_sub_iff_add_eq, add_comm]; exact (hsplit _ _).symm
  rw [e]; refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hWi0 _)).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hω (norm_nonneg _)) le_rfl
theorem weighted_estimate_of_bounds (a A K ε σ τ B : ℝ) (hA : 0 < A) (ha : A ^ 2 = a) (hK : 0 < K)
    (hε0 : 0 ≤ ε) (hε : ε * (K + A * K + 1) ≤ 1 / 16) (hσ0 : 0 ≤ σ) (hτ0 : 0 ≤ τ) (hB : 0 ≤ B)
    (hσ : 36 * (K * (1 + A) * σ) ≤ 1 / 8) (hτ : 16 * (τ * K ^ 2) ≤ 1 / 4) (hodd : Odd F.blockSide)
    (S : Finset F.Cell) (R : F.FieldChain) (W Wi : F.SiteWeights) (bw : F.Site 0 → ℝ) (ω : F.Site 0 → ℝ)
    (U U₂ : ChainChart F) (v : F.Site 0 → Fin 4 → imaginaryQuaternions) (Rf : ℝ)
    (hWp : ∀ (j : ℕ) (x : F.Site j), 0 < W j x) (hWi : ∀ (j : ℕ) (x : F.Site j), Wi j x = (W j x)⁻¹)
    (hωp : ∀ x, 0 < ω x) (hω1 : ∀ x ∈ sitesOfCells S 0, 3 / 4 * W 0 x ^ 2 ≤ ω x ^ 2 ∧ ω x ^ 2 ≤ 2 * W 0 x ^ 2)
    (hsplit : ∀ x i, (((chartWeightSq ω W U).fine x i : imaginaryQuaternions) : ℍ[ℝ]) = U₂.fine x i + v x i)
    (hmu : ∀ j y i, U₂.coarse j y i = (chartWeightSq ω W U).coarse j y i)
    (hSN1 : weightedNorm S R U W + weightedBondL2Norm S bw (fun x i => U.fine x i) ≤
      K * Real.sqrt (quadraticFormNormSq a S R U W))
    (hSN2 : weightedNorm S R U₂ Wi ≤ K * Real.sqrt (quadraticFormNormSq a S R U₂ Wi))
    (hC : ∑ q ∈ plaquettesOver S S 0, ((ω q.1)⁻¹ * ‖linearizedCurl (R 0) (fun x i => (ω x ^ 2) • U.fine x i) q -
          (ω q.1 ^ 2) • linearizedCurl (R 0) U.fine q‖) ^ 2 ≤
      ε ^ 2 * weightedBondL2Norm S bw (fun x i => U.fine x i) ^ 2)
    (hAv : ∑ c ∈ innerBonds S F.top, ((W F.top c.1)⁻¹ * ‖linearPart R (chartWeightSq ω W U) F.top c.1 c.2 -
        (W F.top c.1 ^ 2) • linearPart R U F.top c.1 c.2‖) ^ 2 ≤
      ε ^ 2 * weightedNorm S R U W ^ 2)
    (hFlat : Real.sqrt (∑ q ∈ plaquettesOver S S 0, (Wi 0 q.1 * ‖linearizedCurl (R 0) v q‖) ^ 2) +
        Real.sqrt (∑ c ∈ innerBonds S F.top, (Wi F.top c.1 * ‖linearPart R (baseOnlyChart v) F.top c.1 c.2‖) ^ 2) ≤
      σ * cellwiseL4Norm S (Wi 0) (fun x i => v x i))
    (hForm : principalHessian a S R U U₂ - τ * weightedNorm S R U W * weightedNorm S R U₂ Wi ≤ Rf)
    (hRB : Rf ≤ B * weightedNorm S R U₂ Wi) : weightedNorm S R U W ≤ 64 * K ^ 2 * B := by
  have ha0 : 0 < a := by rw [← ha]; positivity
  have hbnd : bondsOver S S F.top = innerBonds S F.top := SharedProofs.bondsOver_self hodd S F.top
  have hq1 (q) (hq : q ∈ plaquettesOver S S 0) : q.1 ∈ sitesOfCells S 0 :=
    (Finset.mem_product.1 (Finset.mem_filter.1 (CoordinateSeminorms.mem_plaquettesOver.1 hq).1).1).1
  have hcurl (q) : linearizedCurl (R 0) (fun x i => (ω x ^ 2) • U.fine x i) q -
      linearizedCurl (R 0) v q = linearizedCurl (R 0) U₂.fine q := by
    change linearizedCurl (R 0) (chartWeightSq ω W U).fine q - _ = _
    simp only [linearizedCurl, hsplit, adjointAction_add]; abel
  obtain ⟨hT1, hX1⟩ := weighted_inner_bounds (plaquettesOver S S 0) (fun q => linearizedCurl (R 0) U.fine q)
    (fun q => linearizedCurl (R 0) (fun x i => (ω x ^ 2) • U.fine x i) q - (ω q.1 ^ 2) • linearizedCurl (R 0) U.fine q)
    (fun q => linearizedCurl (R 0) v q) (fun q => ω q.1) (fun q => W 0 q.1)
    (fun q _ => hWp _ _) (fun q _ => hωp _) (fun q hq => (hω1 _ (hq1 q hq)).1) (fun q hq => (hω1 _ (hq1 q hq)).2)
  have hsum := CoordinateLinear.linearPart_add_of_components R
    (U₁ := U₂) (U₂ := baseOnlyChart v) (U₃ := chartWeightSq ω W U) hsplit
    (fun j x i => by simp [hmu, baseOnlyChart]) F.top
  have hlf (y : F.Site F.top) (i : Fin 4) : linearPart R (chartWeightSq ω W U) F.top y i - linearPart R
    (baseOnlyChart v) F.top y i = linearPart R U₂ F.top y i := sub_eq_iff_eq_add.mpr (congrFun (congrFun hsum y) i)
  obtain ⟨hT3, hX3⟩ := weighted_inner_bounds (bondsOver S S F.top) (fun c => linearPart R U F.top c.1 c.2)
    (fun c => linearPart R (chartWeightSq ω W U) F.top c.1 c.2 - (W F.top c.1 ^ 2) • linearPart R U F.top c.1 c.2)
    (fun c => linearPart R (baseOnlyChart v) F.top c.1 c.2) (fun c => W F.top c.1) (fun c => W F.top c.1)
    (fun c _ => hWp _ _) (fun c _ => hWp _ _) (fun c _ => mul_le_of_le_one_left (sq_nonneg _) (by norm_num))
    (fun c _ => le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  -- Both splits have the same weighted inner-product and dual norm estimates.
  simp only [add_sub_cancel, hcurl] at hT1 hX1
  simp only [add_sub_cancel, hlf] at hT3 hX3
  simp only [hWi, ← hbnd] at hFlat
  let P := ∑ q ∈ plaquettesOver S S 0, (W 0 q.1 * ‖linearizedCurl (R 0) U.fine q‖) ^ 2
  let Mm := ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1), (W (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2
  let Nu := ∑ c ∈ bondsOver S S F.top, (W F.top c.1 * ‖linearPart R U F.top c.1 c.2‖) ^ 2
  have hMm0 : 0 ≤ Mm := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have weighted_coarse (j y i) : U₂.coarse j y i = (W (j + 1) y ^ 2) • U.coarse j y i := hmu j y i
  have eM2 (j y i) : Wi (j + 1) y * ‖U₂.coarse j y i‖ = W (j + 1) y * ‖U.coarse j y i‖ := by
    have hw := hWp (j + 1) y
    rw [weighted_coarse, norm_smul, Real.norm_of_nonneg (sq_nonneg _), hWi]; field_simp
  have eT2 : a * Real.sqrt Mm ^ 2 ≤ a * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
        inner ℝ (U.coarse j c.1 c.2 : ℍ[ℝ]) (U₂.coarse j c.1 c.2 : ℍ[ℝ]) := by
    rw [Real.sq_sqrt hMm0]
    simp only [Mm, weighted_coarse, Submodule.coe_smul, inner_smul_right, real_inner_self_eq_norm_sq, mul_pow]
    exact le_rfl
  have hM0 := add_le_add (add_le_add hT1 eT2) (mul_le_mul_of_nonneg_left hT3 ha0.le)
  have hcs := cellwiseL4Norm_le_weightedNorm (S := S) R U W
  have hcsm := cellwiseL4Norm_difference_le S R W Wi ω U U₂ v hWp hWi hω1 hsplit
  have hN2 : Real.sqrt (quadraticFormNormSq a S R U W) ^ 2 =
      Real.sqrt P ^ 2 + a * Real.sqrt Mm ^ 2 + a * Real.sqrt Nu ^ 2 := by
    change Real.sqrt (P + a * Mm + a * Nu) ^ 2 = _
    have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hNu : 0 ≤ Nu := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt (add_nonneg (add_nonneg hP (mul_nonneg ha0.le hMm0)) (mul_nonneg ha0.le hNu)),
      Real.sq_sqrt hP, Real.sq_sqrt hMm0, Real.sq_sqrt hNu]
  have err {x y : ℝ} (h : x ≤ ε ^ 2 * y ^ 2) (hy : 0 ≤ y) : Real.sqrt x ≤ ε * y :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hε0 hy, h.trans_eq (mul_pow _ _ _).symm⟩
  rw [← hbnd] at hAv
  have components (x z : ℝ) : Real.sqrt (x + a * Mm + a * z) ≤ Real.sqrt x + A * Real.sqrt Mm + A * Real.sqrt z := by
    refine (sqrt_add_le _ _).trans ((add_le_add (sqrt_add_le _ _) le_rfl).trans_eq ?_)
    simp only [Real.sqrt_mul ha0.le, show Real.sqrt a = A by rw [← ha, Real.sqrt_sq hA.le]]
  simp only [quadraticFormNormSq, eM2] at hSN2
  have hb₀ := hSN2.trans (mul_le_mul_of_nonneg_left (components _ _) hK.le); simp only [hWi] at hb₀
  exact scalar_bound a A K ε σ τ B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA ha hK hε0 hε hσ0 hτ0 hB hσ hτ
    (Real.sqrt_nonneg _) hN2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hSN1 hcs (err hC (Real.sqrt_nonneg _)) (err hAv (Real.sqrt_nonneg _)) hFlat hcsm hM0 hX1 hX3 hb₀ hForm hRB
theorem sq_bounds_of_exp_bounds (w x del : ℝ) (hw : 0 < w) (hd0 : 0 ≤ del) (hd : del ≤ 1 / 8)
    (h1 : Real.exp (-del) * w ≤ x) (h2 : x ≤ Real.exp del * w) : 3 / 4 * w ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ 2 * w ^ 2 := by
  have h5 : 7 / 8 * w ≤ x := (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-del)]) hw.le).trans h1
  have h6 : x ≤ 5 / 4 * w :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith [SmoothWeightCurl.exp_le_one_add_two_mul del hd0 (by linarith)]) hw.le)
  have hx : 0 ≤ x := (by positivity : 0 ≤ 7 / 8 * w).trans h5
  constructor <;> nlinarith [pow_le_pow_left₀ (by positivity) h5 2, pow_le_pow_left₀ hx h6 2, sq_nonneg w]
end WeightedSlice
open WeightedSlice in
theorem weightedSliceEstimate (hSN : sliceNormRadiusBoundStatement)
    (hSp : sliceDecompositionStatement) (hCu : smoothWeightCurlCommutatorStatement)
    (hAv : weightAverageCommutatorStatement) (hFo : hessianNearPrincipalStatement)
    (hFl : covariantDiffNearlyFlatStatement) : weightedSliceEstimateStatement := by
  intro a ha; obtain ⟨c₁, K, L₁, hc₁, hK, hSN⟩ := hSN a ha
  have hA : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hA2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le; generalize Real.sqrt a = A at hA hA2
  have hε0 : 0 < 1 / (16 * (K + A * K + 1)) := by positivity
  have hε : 1 / (16 * (K + A * K + 1)) * (K + A * K + 1) ≤ 1 / 16 := by apply le_of_eq; field_simp
  generalize 1 / (16 * (K + A * K + 1)) = ε at hε0 hε
  obtain ⟨θ₁, del₁, hθ₁, hθ₁8, hd₁, hd₁8, hCu⟩ := hCu ε hε0
  obtain ⟨θ₂, del₂, hθ₂, hθ₂8, hd₂, hd₂8, hAv⟩ := hAv ε hε0; have hθ0 : 0 < min θ₁ θ₂ := lt_min hθ₁ hθ₂
  have hθ8 : min θ₁ θ₂ ≤ 1 / 8 := le_trans (min_le_left _ _) hθ₁8
  have hd0 : 0 < min del₁ del₂ := lt_min hd₁ hd₂
  have hd8 : min del₁ del₂ ≤ 1 / 8 := le_trans (min_le_left _ _) hd₁8
  refine ⟨min θ₁ θ₂, min del₁ del₂, 64 * K ^ 2, hθ0, hθ8, hd0, hd8, by positivity, ?_⟩
  obtain ⟨L₃, hFo⟩ := hFo a (min θ₁ θ₂) (min del₁ del₂) ha hθ0.le hθ8 hd0 hd8
  obtain ⟨⟨c₂, C₂, L₂, hc₂, hC₂, hFl⟩, ⟨c₄, _C₄, L₄, hc₄, -, hSp⟩⟩ := hFl, hSp
  refine ⟨max (max L₁ L₂) (max (max L₃ L₄) 5), fun L hodd hLL => ?_⟩
  simp only [max_le_iff] at hLL; obtain ⟨⟨hL1, hL2⟩, ⟨hL3, hL4⟩, h5⟩ := hLL
  obtain ⟨c₃, C₃, hc₃, hC₃, hFo⟩ := hFo L hodd hL3
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄)) (min (1 / (288 * (K * (1 + A) * C₂))) (1 / (64 * (C₃ * K ^ 2)))),
    lt_min (lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold φ p θ' hθ' hφ U B hB0 hU hfB; subst hFL
  simp only [le_min_iff] at hsc; obtain ⟨⟨⟨hsc1, hsc2⟩, hsc3, hsc4⟩, hsc5, hsc6⟩ := hsc
  generalize hdd : min del₁ del₂ = del at *
  generalize hθd : min θ₁ θ₂ = θ at *
  have hdel1 : del ≤ del₁ := by rw [← hdd]; exact min_le_left _ _
  have hdel2 : del ≤ del₂ := by rw [← hdd]; exact min_le_right _ _
  have hθ1 : θ ≤ θ₁ := by rw [← hθd]; exact min_le_left _ _
  have hθ2 : θ ≤ θ₂ := by rw [← hθd]; exact min_le_right _ _
  have hθabs : |θ'| ≤ θ := by
    rcases hθ' with rfl | rfl | rfl <;> simp [abs_of_pos hθ0, hθ0.le]
  have hdabs : |del| ≤ 1 / 8 := by rw [abs_of_pos hd0]; exact hd8
  have hθabs8 : |θ'| ≤ 1 / 8 := le_trans hθabs hθ8
  have hφa (y) (y') : |φ y - φ y'| ≤ |del| * cellSupDist y y' := by simpa only [abs_of_pos hd0] using hφ y y'
  have hφn (y) (y') : |(fun y => -φ y) y - (fun y => -φ y) y'| ≤ |del| * cellSupDist y y' := by
    simpa only [neg_sub_neg, abs_sub_comm (φ y') (φ y)] using hφa y y'
  have hθn : |(-θ')| ≤ 1 / 8 := by rwa [abs_neg]
  obtain ⟨ω, hωp, hωc, hωcurl⟩ := hCu F S (referenceFieldChain S V 0) hodd h5 φ θ' del p
    (le_trans hθabs hθ1) hd0.le hdel1 hφ
  have hWp : ∀ (j : ℕ) (x : F.Site j), 0 < classWeight F φ θ' p j x := classWeight_pos hodd.pos φ θ' p
  obtain ⟨u₁, ξ, hin, hmf, hre, heq, -⟩ := hSp F m S hodd hL4 hamb hm hreg s V hs hsc4 hcold
    (chartWeightSq ω (classWeight F φ θ' p) U).fine
  set v : F.Site 0 → Fin 4 → imaginaryQuaternions :=
    fun x i => (chartWeightSq ω (classWeight F φ θ' p) U).fine x i - u₁ x i with hv
  have hvD (x) (i) : ((v x i : imaginaryQuaternions) : ℍ[ℝ]) = covariantDiff (referenceFieldChain S V 0) ξ x i := by
    simp only [hv, Submodule.coe_sub]; rw [heq]; abel
  set U₂ : ChainChart F := ⟨u₁, (chartWeightSq ω (classWeight F φ θ' p) U).coarse⟩ with hU₂
  have hsplit (x) (i) : (((chartWeightSq ω (classWeight F φ θ' p) U).fine x i : imaginaryQuaternions) : ℍ[ℝ]) =
      U₂.fine x i + v x i := by
    simp only [hv, hU₂, Submodule.coe_sub]; abel
  rw [le_div_iff₀ (by positivity)] at hsc5 hsc6
  have hσ : 36 * (K * (1 + A) * (C₂ * s)) ≤ 1 / 8 := by linarith only [hsc5]
  have hτ : 16 * (C₃ * s * K ^ 2) ≤ 1 / 4 := by linarith only [hsc6]
  have hInv := invertedWeights_classWeight hodd.pos φ θ' p
  have hSN2 := hSN F m S hodd hL1 hamb hm hreg s V hs hsc1 hcold (fun y => -φ y) (-θ') del p hθn hdabs hφn U₂ hin
  rw [← hInv] at hSN2
  obtain ⟨hFl2, -⟩ := hFl F m S hodd hL2 hamb hm hreg s V hs hsc2 hcold (fun y => -φ y) (-θ') del p hθn hdabs hφn ξ v hmf hvD
  rw [← hInv] at hFl2
  have hFo2 := hFo F m S rfl hamb hm hreg s V hs hsc3 hcold φ θ' p hθ' hφ U U₂
  refine weighted_estimate_of_bounds a A K ε (C₂ * s) (C₃ * s) B hA hA2 hK hε0.le hε (by positivity)
    (by positivity) hB0 hσ hτ
    hodd S (referenceFieldChain S V) (classWeight F φ θ' p) (invertedWeights (classWeight F φ θ' p))
    (fun x => classWeight F φ θ' p 0 x / scaleRadius F 0 p x) ω U U₂ v
    (referenceSecondDeriv a S (referenceFieldChain S V) V U U₂) hWp (fun _ _ => rfl) hωp
    (fun x hx => sq_bounds_of_exp_bounds _ _ del (hWp 0 x) hd0.le hd8 (hωc x hx).1 (hωc x hx).2)
    hsplit (fun _ _ _ => rfl)
    (hSN F m S hodd hL1 hamb hm hreg s V hs hsc1 hcold φ θ' del p hθabs8 hdabs hφa U hU)
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hSN2) (hωcurl U.fine) ?_ ?_ ?_ ?_
  · exact hAv F S (referenceFieldChain S V) hodd h5 hamb φ θ' p ω (le_trans hθabs hθ2)
      (fun y y' => le_trans (hφ y y') (mul_le_mul_of_nonneg_right hdel2 (Nat.cast_nonneg _))) (fun x hx =>
      ⟨le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hdel2)) (hWp 0 x).le) (hωc x hx).1,
      le_trans (hωc x hx).2 (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hdel2) (hWp 0 x).le)⟩) U
  · exact hFl2
  · linarith only [(abs_le.1 hFo2).1]
  · exact le_trans (le_abs_self _) (hfB U₂ hin)

namespace SliceFormCurl
theorem sqrt_sum_sq_add_le {ι : Type} (S : Finset ι) (nbhd : ι → Finset ι) (M C s : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs0 : 0 ≤ s) (hN : ∀ f : ι → ℝ, ∑ z ∈ S, (∑ y ∈ nbhd z, f y) ^ 2 ≤ M ^ 2 * ∑ z ∈ S, f z ^ 2) (A B P T U : ι → ℝ)
    (hA : ∀ z, 0 ≤ A z) (hB : ∀ z, 0 ≤ B z) (h : ∀ z ∈ S, A z + B z ≤ C * ∑ y ∈ nbhd z, (P y + T y) +
    C * s * ∑ y ∈ nbhd z, U y) : Real.sqrt (∑ z ∈ S, A z ^ 2) + Real.sqrt (∑ z ∈ S, B z ^ 2) ≤ 2 * C * M *
    (Real.sqrt (∑ z ∈ S, P z ^ 2) + Real.sqrt (∑ z ∈ S, T z ^ 2)) + 2 * C * M * s * Real.sqrt (∑ z ∈ S, U z ^ 2) := by
  let X : ι → ℝ := fun z => A z + B z
  let Y : ι → ℝ := fun z => P z + T z
  let N (f : ι → ℝ) (z : ι) := ∑ y ∈ nbhd z, f y
  let ℓ := CoercivityProof.ellTwo S
  have nhbd (f : ι → ℝ) : ℓ (N f) ≤ M * ℓ f := by
    simpa only [ℓ, N, CoercivityProof.ellTwo, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] using
      Real.sqrt_le_sqrt (hN f)
  have h₁ : ℓ X ≤ ℓ (fun z => C * N Y z) + ℓ (fun z => C * s * N U z) :=
    CoordinateSeminorms.sqrt_sum_sq_le_add S X _ _ (fun z _ => add_nonneg (hA z) (hB z)) h
  unfold ℓ at h₁
  rw [CoercivityProof.ellTwo_const_mul S (N Y) hC, CoercivityProof.ellTwo_const_mul S (N U) (mul_nonneg hC hs0)] at h₁
  have hA' : ℓ A ≤ ℓ X := CoercivityProof.ellTwo_mono S (fun z _ => hA z) fun z _ => le_add_of_nonneg_right (hB z)
  have hB' : ℓ B ≤ ℓ X := CoercivityProof.ellTwo_mono S (fun z _ => hB z) fun z _ => le_add_of_nonneg_left (hA z)
  change ℓ A + ℓ B ≤ 2 * C * M * (ℓ P + ℓ T) + 2 * C * M * s * ℓ U
  linarith only [hA', hB', h₁, mul_le_mul_of_nonneg_left (nhbd Y) hC, mul_le_mul_of_nonneg_left
    (nhbd U) (mul_nonneg hC hs0), mul_le_mul_of_nonneg_left (CoercivityProof.ellTwo_add S P T) (mul_nonneg hC hM)]
end SliceFormCurl
open SliceFormCurl in
theorem gaugeFormCurlBound (hG : gaugeMapCurlBoundStatement) : gaugeFormCurlBoundStatement := by
  obtain ⟨c, C, L1, hc, hC, H⟩ := hG; refine ⟨c, 2 * C * 45 ^ 4, L1, hc, by positivity, ?_⟩
  intro F m S hodd hL1 hamb hm hreg s V hs hsc hcold φ θ del p hθ hdel hφ u v hv
  have key := H F m S hodd hL1 hamb hm hreg s V hs hsc hcold u φ θ del p hθ hdel hφ
  have eq (q : ℝ) (w : F.Site 0 → ℝ) (z : F.Cell) :
      cellBondNorm q S w (formPlusGaugeDiff S V u) z = cellBondNorm q S w v z := by
    unfold cellBondNorm; congr 1
    exact Finset.sum_congr rfl fun b hb => by rw [hv b (Finset.mem_filter.mp hb).1]
  obtain ⟨hw, hw'⟩ := BondSiteNorms.classWeights_nonneg φ θ p 0
  have hAB := sqrt_sum_sq_add_le S (fun z => cellBall S z 22) (45 ^ 4) C s (by norm_num) hC.le hs.le
    (BondSiteNorms.sum_sq_cellBall_le S) (cellBondNorm 4 S (classWeight F φ θ p 0) v)
    (cellBondNorm 2 S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x) v)
    (cellPlaquetteNorm 2 S (classWeight F φ θ p 0) (linearizedCurl (referenceFieldChain S V 0) u))
    (cellTopNorm S (classWeight F φ θ p F.top) (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top))
    (cellBondNorm 4 S (classWeight F φ θ p 0) (fun x i => (u x i : ℍ[ℝ])))
    (BondSiteNorms.cellBondNorm_nonneg _ hw _) (BondSiteNorms.cellBondNorm_nonneg _ hw' _)
    (fun z hz => by simpa only [eq] using key z hz)
  have hsquare {ι : Type} (s : Finset ι) (f : ι → ℝ) : Real.sqrt (∑ i ∈ s, f i ^ 2) ^ 2 = ∑ i ∈ s, f i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [BondSiteNorms.cellwiseL4Norm_eq, weightedBondL2Norm]
  simp only [cellBondNorm, cellPlaquetteNorm, cellTopNorm, Real.rpow_two,
    ← Real.sqrt_eq_rpow, hsquare, ← Reinsertion.sum_bondsOver_eq_sum_cells,
    ← Reinsertion.sum_plaquettesOver_eq_sum_cells, SharedProofs.bondsOver_self hodd S] at hAB
  exact hAB

theorem sliceFormCurlBound (hG : gaugeFormCurlBoundStatement) : sliceFormCurlBoundStatement := by
  obtain ⟨c, C, L, hc, hC, hG⟩ := hG
  refine ⟨min c (1 / (2 * C)), 2 * C, L, lt_min hc (by positivity), by positivity, ?_⟩
  intro F m S ho hL ha hm hr s V hs hsc hv φ θ δ p hθ hδ hφ u hu; obtain ⟨h₁, h₂⟩ := le_min_iff.mp hsc
  have h := hG F m S ho hL ha hm hr s V hs h₁ hv φ θ δ p hθ hδ hφ u (fun x i => u x i)
    (fun _ hb => by
      obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hb
      unfold formPlusGaugeDiff covariantDiff; rw [hu _ h1, hu _ h2]
      simp [adjointAction])
  have h2 : C * s ≤ 1 / 2 := by linarith [(le_div_iff₀ (by positivity)).mp h₂]
  have hn : 0 ≤ weightedBondL2Norm S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x)
      (fun x i => (u x i : ℍ[ℝ])) := Real.sqrt_nonneg _
  have h4 : 0 ≤ cellwiseL4Norm S (classWeight F φ θ p 0) (fun x i => (u x i : ℍ[ℝ])) := Real.sqrt_nonneg _
  linarith only [h, hn, mul_le_mul_of_nonneg_right h2 h4]

end YangMills.Construction.BlockAverages

namespace YangMills.Construction.SliceDecomposition
open BlockAverages GaugeMap SliceProjection

/-- The same estimate, first with zero data and then with the actual gauge map,
gives both injectivity and the weighted bound for the solution. -/
theorem boundedDecomposition (hG : gaugeFormCurlBoundStatement) (hD : covariantDiffNearlyFlatStatement) :
    sliceDecompositionStatement := by
  obtain ⟨⟨c, C, L, hc, hC, hG⟩, ⟨d, D, J, hd, hD, hFlat⟩⟩ := hG, hD
  refine ⟨min (min c d) (min 1 (1 / (2 * C * (D + 1)))), 98 * (1 + D), max L J, by positivity, by positivity, ?_⟩
  intro F m S hodd hL hamb hm hreg s V hs hsc hcold u; obtain ⟨h1, h2⟩ := max_le_iff.mp hL
  simp only [le_min_iff] at hsc; obtain ⟨⟨h3, h4⟩, hs1, hs2⟩ := hsc
  have hCs : C * (D + 1) * s ≤ 1 / 2 := by linarith only [(le_div_iff₀ (by positivity)).mp hs2]
  let R := referenceFieldChain S V 0
  let ξ (η : F.Site 0 → imaginaryQuaternions) := fun x => (η x : ℍ[ℝ])
  have pure := GaugeDirectionKernel.re_covariantDiff R
  let v (η) := fun x i => (⟨covariantDiff R (ξ η) x i, pure η x i⟩ : imaginaryQuaternions)
  have estimate (η) (hη : CellMeanFree S V (ξ η)) (g : F.Site 0 → ℍ[ℝ])
      (he : ∀ x ∈ sitesOfCells S 0, gaugeMap S V R (covariantDiff R (ξ η)) x = g x)
      (φ : F.Cell → ℝ) (δ : ℝ) (p : F.Site 0) (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8)
      (hφ : ∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') :
      Real.sqrt (∑ z ∈ S, cellSiteNorm 4 S (classWeight F φ 0 p 0) (ξ η) z ^ 2) ≤
        D * (cellSideLength F : ℝ) * (2 * cellwiseL4Norm S (classWeight F φ 0 p 0) (covariantDiff R g)) ∧
      weightedNorm S (referenceFieldChain S V) (baseOnlyChart (v η)) (classWeight F φ 0 p) ≤
        98 * (1 + D) * cellwiseL4Norm S (classWeight F φ 0 p 0) (covariantDiff R g) := by
    have ha : |δ| ≤ 1 / 8 := by rwa [abs_of_nonneg hδ]
    have hφ' (y y') : |φ y - φ y'| ≤ |δ| * cellSupDist y y' := by simpa only [abs_of_nonneg hδ] using hφ y y'
    let w := classWeight F φ 0 p
    let f := fun x i => ((v η x i : imaginaryQuaternions) : ℍ[ℝ])
    let t := fun x i => f x i + covariantDiff R g x i
    obtain ⟨hflat, hPo⟩ := hFlat F m S hodd h2 hamb hm hreg s V hs h4 hcold φ 0 δ p
      (by norm_num) ha hφ' (ξ η) (v η) hη (fun _ _ => rfl)
    have h := hG F m S hodd h1 hamb hm hreg s V hs h3 hcold φ 0 δ p (by norm_num) ha hφ' (v η) t
      (fun b hb => by
        obtain ⟨hx, hy⟩ := ChartCoordinates.innerBonds_ends hb
        change f b.1 b.2 + covariantDiff R (gaugeMap S V R (covariantDiff R (ξ η))) b.1 b.2 = _
        rw [covariantDiff, he _ hx, he _ hy] <;> rfl)
    let X := cellwiseL4Norm S (w 0) f
    have hX : 0 ≤ X := Real.sqrt_nonneg _
    have hn : 0 ≤ weightedBondL2Norm S (fun x => w 0 x / scaleRadius F 0 p x) t := Real.sqrt_nonneg _
    have ht : cellwiseL4Norm S (w 0) t ≤ C * (D * s * X) + C * s * X :=
      (le_add_of_nonneg_right hn).trans (h.trans (add_le_add (mul_le_mul_of_nonneg_left hflat hC.le) le_rfl))
    have hxy : X ≤ 2 * cellwiseL4Norm S (w 0) (covariantDiff R g) := by
      have tri := cellwiseL4Norm_le_add_of_bond_le S (w 0) (BondSiteNorms.classWeights_nonneg φ 0 p 0).1
        f t (covariantDiff R g) (fun b _ => by
          simpa only [t, add_sub_cancel_right] using norm_sub_le (t b.1 b.2) (covariantDiff R g b.1 b.2))
      change X ≤ cellwiseL4Norm S (w 0) t + cellwiseL4Norm S (w 0) (covariantDiff R g) at tri
      linarith only [tri, ht, mul_le_mul_of_nonneg_right hCs hX]
    have hN : (0 : ℝ) ≤ cellSideLength F := by exact_mod_cast (cellSideLength_pos (F := F) hodd.pos).le
    refine ⟨hPo.trans (mul_le_mul_of_nonneg_left hxy (mul_nonneg hD.le hN)), ?_⟩
    have hcurl : Real.sqrt (∑ q ∈ plaquettesOver S S 0, (w 0 q.1 * ‖linearizedCurl R (v η) q‖) ^ 2) ≤ D * X :=
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
        (hflat.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD.le hs1) hX))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcurl 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at hsq
    refine le_trans (b := 49 * (1 + D) * X) ?_
      ((mul_le_mul_of_nonneg_left hxy (show 0 ≤ 49 * (1 + D) by positivity)).trans_eq ?_)
    · have hb := SliceNorm.sum_localNorm_sq_le (S := S) (referenceFieldChain S V) (baseOnlyChart (v η)) w
      norm_num [baseOnlyChart] at hb; refine le_of_sq_le_sq ?_ (by positivity)
      rw [weightedNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (X ^ 2)) hsq) (by positivity)).trans ?_)
      linarith only [mul_nonneg hD.le (sq_nonneg X)]
    · unfold w; ring
  obtain ⟨η, hmf, hsol⟩ := solveGaugeSystem S V R hodd
    (GaugeMapLinear.covariantDiffLinear R ∘ₗ sectionCoeLinear F) (frameMeanLinear S V ∘ₗ sectionCoeLinear F) pure
    (fun η => GaugeMapLinear.re_frameCellMean S V _ (fun x => (η x).2))
    (fun η hη hxT => by
      have hP := (estimate η hη 0 hxT (fun _ => 0) 0 0 le_rfl (by norm_num) (by simp)).1
      have hP0 : Real.sqrt (∑ z ∈ S, cellSiteNorm 4 S (fun _ => 1) (ξ η) z ^ 2) = 0 := by
        refine le_antisymm ?_ (Real.sqrt_nonneg _)
        have hw : classWeight F (fun _ => 0) 0 0 0 = fun _ => 1 := by funext x; simp [classWeight]
        simpa [hw, covariantDiff, adjointAction, cellwiseL4Norm] using hP
      have hP1 := (Real.sqrt_eq_zero (Finset.sum_nonneg fun z _ => by positivity)).1 hP0
      have hP2 := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by positivity)).1 hP1
      intro a ha; have hz := BlockLines.enclosingCell_mem hodd ha
      have h4 : cellSiteNorm 4 S (fun _ => 1) (ξ η) (enclosingCell a) = 0 := by simpa using hP2 _ hz
      simp only [cellSiteNorm, one_mul] at h4
      have hsum := (Real.rpow_eq_zero (Finset.sum_nonneg fun y _ => by positivity) (by norm_num)).1 h4
      have hpow := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).1 hsum
        a (Finset.mem_filter.2 ⟨ha, rfl⟩)
      exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).mp hpow)) u
  refine ⟨fun x i => u x i - v η x i, ξ η, @fun a ha => ?_, hmf, fun x => (η x).2, @fun x i => ?_, ?_⟩
  · let G := GaugeMapLinear.gaugeMapLinear S V R
    let uq := fun x i => (u x i : ℍ[ℝ]); have he : G (covariantDiff R (ξ η)) a = G uq a := hsol a ha
    change G (uq - covariantDiff R (ξ η)) a = 0; rw [map_sub, Pi.sub_apply, he, sub_self]
  · exact (sub_add_cancel (u x i : ℍ[ℝ]) (covariantDiff R (ξ η) x i)).symm
  · intro φ δ p hδ hd hφ; simp only [sub_sub_cancel]
    exact (estimate η hmf (gaugeMap S V R fun x i => u x i) hsol φ δ p hδ hd hφ).2
end YangMills.Construction.SliceDecomposition
