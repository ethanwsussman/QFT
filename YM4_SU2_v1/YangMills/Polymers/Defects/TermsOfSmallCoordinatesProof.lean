import YangMills.Polymers.Defects.NormsNearACell
import YangMills.Polymers.Chains.PlaquettesNearACell
import YangMills.Polymers.Defects.DistancesBlocksAndLumpsProof
open scoped Quaternion
namespace YangMills.Construction.SmallCellTerms
open BlockAverages CellTerms LumpContours
open scoped Classical
variable {F : BlockFrame}
theorem plaquetteHolonomy_eq {j : ℕ} (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : plaquetteHolonomy X p =
    X p.1 p.2.1 * X (p.1 + unitStep j p.2.1) p.2.2 * (X (p.1 + unitStep j p.2.2) p.2.1)⁻¹ * (X p.1 p.2.2)⁻¹ := by
  obtain ⟨x, μ, ν⟩ := p; exact BlockAverages.plaquetteHolonomy_eq_four_edges X x μ ν
theorem norm_coe_expUnit_sub_one_le (w : imaginaryQuaternions) :
    ‖(expUnit w : ℍ[ℝ]) - 1‖ ≤ ‖(w : ℍ[ℝ])‖ := norm_exp_sub_one_le w.2
theorem norm_plaquetteHolonomy_chart_sub_one_le (R : F.GaugeField 0) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (p : F.Site 0 × Fin 4 × Fin 4) :
    ‖((plaquetteHolonomy (fun x i => expUnit (u x i) * R x i) p : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
      ‖linearizedCurl R u p‖ + plaquetteDefect R p +
        4 * (‖(u p.1 p.2.1 : ℍ[ℝ])‖ + ‖(u (p.1 + unitStep 0 p.2.1) p.2.2 : ℍ[ℝ])‖ +
          ‖(u (p.1 + unitStep 0 p.2.2) p.2.1 : ℍ[ℝ])‖ + ‖(u p.1 p.2.2 : ℍ[ℝ])‖) ^ 2 := by
  have hrem (w : imaginaryQuaternions) :
      ‖pureComponent ((expUnit w : UnitQuaternion) : ℍ[ℝ]) - (w : ℍ[ℝ])‖ ≤ 2 * ‖(w : ℍ[ℝ])‖ ^ 2 := by
    by_cases hw : ‖(w : ℍ[ℝ])‖ ≤ 1
    · exact (norm_pureComponent_exp_sub_self_le w.2 hw).trans (by linarith [sq_nonneg ‖(w : ℍ[ℝ])‖])
    · have h := (BlockLines.norm_pureComponent_coe_le (expUnit w)).trans (norm_coe_expUnit_sub_one_le w)
      exact (norm_sub_le _ _).trans (by nlinarith [norm_nonneg (w : ℍ[ℝ])])
  let d : F.Site 0 × Fin 4 → ℝ := fun b => ‖(u b.1 b.2 : ℍ[ℝ])‖
  let D := PlaquetteIncidence.edgeSum (unitStep 0) d p
  have hD : PlaquetteIncidence.edgeSum (unitStep 0) (fun b => ‖pureComponent
    ((expUnit (u b.1 b.2) : UnitQuaternion) : ℍ[ℝ]) - (u b.1 b.2 : ℍ[ℝ])‖) p ≤ 2 * D ^ 2 := by
    dsimp only [D, d, PlaquetteIncidence.edgeSum]
    have combine {a b x y : ℝ} (h : a ≤ 2 * x ^ 2) (h' : b ≤ 2 * y ^ 2) (hxy : 0 ≤ x * y) :
        a + b ≤ 2 * (x + y) ^ 2 := by linarith only [h, h', hxy]
    refine combine (combine (combine (hrem _) (hrem _) ?_) (hrem _) ?_) (hrem _) ?_ <;> positivity
  have hp := PlaquetteExpansion.plaquetteDefect_expCoord_le R u p (2 * D ^ 2) hD
  change plaquetteDefect (fun x i => expUnit (u x i) * R x i) p ≤
    ‖PlaquetteExpansion.covariantCurlAt R (fun x i => (u x i : ℍ[ℝ])) p‖ + plaquetteDefect R p + 4 * D ^ 2
  linarith
theorem gaugedBlockFit_le (hL : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F)
    (V : F.GaugeField F.top) (j : ℕ) (c : F.Site (j + 1) × Fin 4) : gaugedBlockFit (chartChain R U V j)
    (chartGauge R U (j + 1)) (chartChain R U V (j + 1)) c ≤ normSubOne (chartBondMisfit R U V j c) ^ 2 /
    2 := CriticalShare.norm_sub_re_mul_inv_le _ (CriticalShare.norm_gaugedContourAverage_le hL
    (chartChain R U V j) (chartGauge R U (j + 1)) c) (chartChain R U V (j + 1) c.1 c.2)
theorem add_four_pow_four_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  rw [add_assoc (a + b) c d]; refine (add_pow_le (add_nonneg ha hb) (add_nonneg hc hd) 4).trans ?_
  have h₁ := add_pow_le ha hb 4; have h₂ := add_pow_le hc hd 4
  norm_num at h₁ h₂ ⊢; linarith
theorem plaquetteEnergy_chart_le (R : F.GaugeField 0) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (p : F.Site 0 × Fin 4 × Fin 4) : plaquetteEnergy (fun x i => expUnit (u x i) * R x i) p ≤
      (3 / 2) * ‖linearizedCurl R u p‖ ^ 2 + (3 / 2) * plaquetteDefect R p ^ 2 +
        1536 * (‖(u p.1 p.2.1 : ℍ[ℝ])‖ ^ 4 + ‖(u (p.1 + unitStep 0 p.2.1) p.2.2 : ℍ[ℝ])‖ ^ 4 +
          ‖(u (p.1 + unitStep 0 p.2.2) p.2.1 : ℍ[ℝ])‖ ^ 4 + ‖(u p.1 p.2.2 : ℍ[ℝ])‖ ^ 4) := by
  rw [HoleFilling.plaquetteEnergy_eq]
  have h := norm_plaquetteHolonomy_chart_sub_one_le R u p
  set D := ‖linearizedCurl R u p‖; set K := plaquetteDefect R p
  set a := ‖(u p.1 p.2.1 : ℍ[ℝ])‖ with ha
  set b := ‖(u (p.1 + unitStep 0 p.2.1) p.2.2 : ℍ[ℝ])‖ with hb
  set c := ‖(u (p.1 + unitStep 0 p.2.2) p.2.1 : ℍ[ℝ])‖ with hc
  set d := ‖(u p.1 p.2.2 : ℍ[ℝ])‖ with hd
  have h4 := add_four_pow_four_le a b c d (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  set E := ‖((plaquetteHolonomy (fun x i => expUnit (u x i) * R x i) p : UnitQuaternion) : ℍ[ℝ]) - 1‖
  have hE : 0 ≤ E := norm_nonneg _
  set Q := (a + b + c + d) ^ 2 with hQ; have h2 : E ^ 2 ≤ (D + K + 4 * Q) ^ 2 := pow_le_pow_left₀ hE h 2
  have h3 : (D + K + 4 * Q) ^ 2 ≤ 3 * (D ^ 2 + K ^ 2 + 16 * Q ^ 2) := by
    nlinarith [sq_nonneg (D - K), sq_nonneg (D - 4 * Q), sq_nonneg (K - 4 * Q)]
  nlinarith
theorem sum_plaquetteEnergy_over_cell_le (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) (hz : z ∈ S)
    (R : F.FieldChain) (U : ChainChart F) (κ : ℝ) (hκ : 0 ≤ κ) (hcurv : ∀ p ∈ innerPlaquettes S 0, plaquetteDefect
    (R 0) p ≤ κ * levelScale F 0 ^ 2) : ∑ p ∈ plaquettesOver S {z} 0, plaquetteEnergy (chartField R U 0) p ≤
    (3 / 2) * unweightedLocalNorm S R U z ^ 2 + 24 * κ ^ 2 + 9216 * unweightedLocalNorm S R U z ^ 4 := by
  obtain ⟨p1, p2, -⟩ := LocalNorms.unweightedLocalNorm_parts_le S R U z
  set P := plaquettesOver S {z} 0 with hP
  set Q := bondsOver S (cellBall S z 3) 0 with hQ
  set f : F.Site 0 × Fin 4 → ℝ := fun b => ‖(U.fine b.1 b.2 : ℍ[ℝ])‖ ^ 4 with hf
  have hf0 (b) : 0 ≤ f b := by positivity
  have hinner (p) (hp : p ∈ P) : p ∈ innerPlaquettes S 0 := (Finset.mem_filter.1 hp).1
  have hmem (p) (hp : p ∈ P) : PlaquetteIncidence.edgesIn (unitStep 0) Q p := by
    obtain ⟨a, b, c, d⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds
      (PlaquettesNearCell.plaquette_in_cellBall hL hp)
    have lift {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds (cellBall S z 1) 0) : b ∈ Q :=
      BlockLines.mem_bondsOver_of_mem_innerBonds_cellBall hL S z 0 hb
    exact ⟨lift a, lift b, lift c, lift d⟩
  have sE : ∑ p ∈ P, PlaquetteIncidence.edgeSum (unitStep 0) f p ≤ 6 * ∑ b ∈ Q, f b := by
    have h := PlaquetteIncidence.sum_ordered_edges_le (unitStep 0) P Q f hf0
      (fun p hp => (Finset.mem_filter.1 (hinner p hp)).2.1) hmem
    norm_num [Fintype.card_fin] at h; exact h
  have sD : ∑ p ∈ P, ‖linearizedCurl (R 0) U.fine p‖ ^ 2 ≤ unweightedLocalNorm S R U z ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity) p2
    exact Finset.mem_filter.2 ⟨hinner p hp, BlockWeights.singleton_subset_cellBall hz (Finset.mem_filter.1 hp).2⟩
  have sK : ∑ p ∈ P, plaquetteDefect (R 0) p ^ 2 ≤ 16 * κ ^ 2 := by
    exact CoordinateSeminorms.sum_scaled_sq_le hL 0 P (plaquetteDefect (R 0)) 16 κ
      (CoordinateSeminorms.card_cell_plaquettes hL S z) fun p hp => ⟨norm_nonneg _, hcurv p (hinner p hp)⟩
  have hterm : ∀ p ∈ P, plaquetteEnergy (chartField R U 0) p ≤ (3 / 2) *
    ‖linearizedCurl (R 0) U.fine p‖ ^ 2 + (3 / 2) * plaquetteDefect (R 0) p ^ 2 +
    1536 * PlaquetteIncidence.edgeSum (unitStep 0) f p := fun p _ => plaquetteEnergy_chart_le (R 0) U.fine p
  refine (Finset.sum_le_sum hterm).trans ?_; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  calc _ ≤ (3 / 2) * unweightedLocalNorm S R U z ^ 2 + (3 / 2) * (16 * κ ^ 2) + 1536 * (6 * ∑ b ∈ Q, f b) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left sD (by norm_num))
        (mul_le_mul_of_nonneg_left sK (by norm_num))) (mul_le_mul_of_nonneg_left sE (by norm_num))
    _ = (3 / 2) * unweightedLocalNorm S R U z ^ 2 + 24 * κ ^ 2 + 9216 * (∑ b ∈ Q, f b) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (show ∑ b ∈ Q, f b ≤ unweightedLocalNorm S R U z ^ 4 from p1) (show (0 : ℝ) ≤ 9216 by norm_num))
theorem gaugedBlockFit_chart_le (hL : Odd F.blockSide) (R : F.FieldChain) (U : ChainChart F)
    (V : F.GaugeField F.top) {j : ℕ} (hj : j + 1 < F.top) (c : F.Site (j + 1) × Fin 4) :
    gaugedBlockFit (chartChain R U V j) (chartGauge R U (j + 1)) (chartChain R U V (j + 1)) c ≤
      ‖(U.coarse j c.1 c.2 : ℍ[ℝ])‖ ^ 2 + unitDeviation (referenceDefect R j c) ^ 2 := by
  refine (gaugedBlockFit_le hL R U V j c).trans ?_
  rw [SmallChartBounds.chartBondMisfit_of_lt_top R U V hj, normSubOne]
  have h1 := norm_coe_mul_sub_one_le (expUnit (U.coarse j c.1 c.2)) (referenceDefect R j c)
  have h2 := norm_coe_expUnit_sub_one_le (U.coarse j c.1 c.2)
  set A := ‖(U.coarse j c.1 c.2 : ℍ[ℝ])‖; set B := unitDeviation (referenceDefect R j c)
  have h3 : ‖((expUnit (U.coarse j c.1 c.2) * referenceDefect R j c : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ A + B :=
    h1.trans (add_le_add_left h2 _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2, sq_nonneg (A - B)]
theorem sum_coarse_sq_over_cell_le (S : Finset F.Cell) (z : F.Cell) (hz : z ∈ S) (R : F.FieldChain) (U : ChainChart F) :
    ∑ j ∈ Finset.range F.depth, ∑ c ∈ bondsOver S {z} (j + 1), ‖(U.coarse j c.1 c.2 : ℍ[ℝ])‖ ^ 2 ≤
      unweightedLocalNorm S R U z ^ 2 := by
  obtain ⟨-, -, p3⟩ := LocalNorms.unweightedLocalNorm_parts_le S R U z
  rw [show F.top - 1 = F.depth by simp [BlockFrame.top]] at p3
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) p3
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by positivity
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
  exact Finset.mem_filter.2 ⟨h1, BlockWeights.singleton_subset_cellBall hz h2⟩
theorem sum_top_gaugedBlockFit_le (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain)
    (U : ChainChart F) (V : F.GaugeField F.top) (κ : ℝ) (hκ : 0 ≤ κ) (hg : ∀ c ∈ bondsOver S {z} F.top,
    normSubOne (chartBondMisfit R U V F.depth c) ≤ κ) : ∑ c ∈ bondsOver S {z} (F.depth + 1), gaugedBlockFit
    (chartChain R U V F.depth) (chartGauge R U (F.depth + 1)) (chartChain R U V (F.depth + 1)) c ≤ 2 * κ ^ 2 := by
  have hterm (c) (hc : c ∈ bondsOver S {z} (F.depth + 1)) : gaugedBlockFit (chartChain R U V F.depth)
    (chartGauge R U (F.depth + 1)) (chartChain R U V (F.depth + 1)) c ≤ κ ^ 2 / 2 := by
    refine (gaugedBlockFit_le hL R U V F.depth c).trans ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg c hc) 2) (by norm_num)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((bondsOver S {z} (F.depth + 1)).card : ℝ) ≤ 4 := by
    simpa [BlockFrame.top] using BlockLines.card_bondsOver_le hL S {z} (F.depth + 1)
  exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
theorem cellTerms_arith (a C0 C1 r b w A T1 T2 : ℝ) (ha : 0 < a) (hr : 0 < r) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hw : r + b ≤ w) (hA : A ≤ (3 / 2) * b ^ 2 + 24 * (C0 * r) ^ 2 + 9216 * b ^ 4)
    (hT1 : T1 ≤ b ^ 2 + 4 * (C0 * r) ^ 2) (hT2 : T2 ≤ 2 * (C1 * (r + b)) ^ 2) :
    A + a * (T1 + T2) ≤ (9218 + 24 * C0 ^ 2 + a * (1 + 4 * C0 ^ 2 + 2 * C1 ^ 2)) * w ^ 2 := by
  have hb2 : b ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hb0 (by linarith) 2
  have hr2 : r ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hr.le (by linarith) 2
  have hrb : (r + b) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  have hb21 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
  have hb4 : b ^ 4 ≤ b ^ 2 := by
    exact (show b ^ 4 = b ^ 2 * b ^ 2 by ring).symm ▸ mul_le_of_le_one_right (sq_nonneg b) hb21
  have q0 : (C0 * r) ^ 2 ≤ C0 ^ 2 * w ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hr2 (sq_nonneg _)
  have q1 : (C1 * (r + b)) ^ 2 ≤ C1 ^ 2 * w ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hrb (sq_nonneg _)
  have hw2 : 0 ≤ w ^ 2 := sq_nonneg _
  have hA' : A ≤ (9218 + 24 * C0 ^ 2) * w ^ 2 := by
    have e : (9218 + 24 * C0 ^ 2) * w ^ 2 = 9218 * w ^ 2 + 24 * (C0 ^ 2 * w ^ 2) := by ring
    rw [e]; linarith
  have hT : T1 + T2 ≤ (1 + 4 * C0 ^ 2 + 2 * C1 ^ 2) * w ^ 2 := by
    have e : (1 + 4 * C0 ^ 2 + 2 * C1 ^ 2) * w ^ 2 = w ^ 2 + 4 * (C0 ^ 2 * w ^ 2) + 2 * (C1 ^ 2 * w ^ 2) := by ring
    rw [e]; linarith
  have h3 := mul_le_mul_of_nonneg_left hT ha.le
  calc _ ≤ (9218 + 24 * C0 ^ 2) * w ^ 2 + a * ((1 + 4 * C0 ^ 2 + 2 * C1 ^ 2) * w ^ 2) := add_le_add hA' h3
    _ = _ := by ring
theorem smallCellTerms (hB : referenceBoundsStatement) (hM : topMisfitNearCellStatement) : smallCellTermsStatement := by
  obtain ⟨⟨C0, c0, L1, hC0, hc0, hB⟩, ⟨C1, hC1, L2, hM⟩⟩ := hB, hM
  intro a ha
  refine ⟨9218 + 24 * C0 ^ 2 + a * (1 + 4 * C0 ^ 2 + 2 * C1 ^ 2), by positivity,
    max (max L1 L2) 3, @fun L hLo hLL del hdel => ?_⟩
  obtain ⟨⟨hL1, hL2⟩, hL3⟩ := (max_le_iff.mp hLL).imp max_le_iff.mp id; obtain ⟨c2, hc2, hM2⟩ := hM L hLo hL2
  have hexp : 1 ≤ Real.exp (3 * del) := Real.one_le_exp (by positivity)
  set e3 := Real.exp (3 * del); have he30 : 0 < e3 := by linarith
  set cm := min (min c0 c2) 1 with hcm; have hcm0 : 0 < cm := lt_min (lt_min hc0 hc2) one_pos
  refine ⟨cm / e3, by positivity, fun F m S hF hamb hm hreg r V hr hrc hcold U hU β z hz hβ hbox => ?_⟩
  subst hF; have hcmle : cm / e3 ≤ cm := div_le_self hcm0.le hexp
  have hrc0 : r ≤ c0 := hrc.trans (hcmle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hrc2 : r ≤ c2 := hrc.trans (hcmle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  set R := referenceFieldChain S V with hR
  set b := unweightedLocalNorm S R U z with hb; have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbβ : b ≤ β := hbox z (Finset.mem_filter.2 ⟨hz, by rw [BlockLines.cellSupDist_self]; omega⟩)
  have hbs : b ≤ cm :=
    (CoordinateSeminorms.localNorm_le_supWeightedNorm S R U hdel.le z).trans ((le_div_iff₀' he30).mp hU)
  have hb1 : b ≤ 1 := hbs.trans (min_le_right _ _)
  have hbc2 : b ≤ c2 := hbs.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨-, b2, b3, -, -, -⟩ := hB F m S hLo hL1 hamb hm hreg r V hr hrc0 hcold
  have hκ0 : 0 ≤ C0 * r := by positivity
  have hA := sum_plaquetteEnergy_over_cell_le hLo S z hz R U (C0 * r) hκ0 (fun p hp => b2 0 (Nat.succ_pos _) p hp)
  have hE := CoordinateSeminorms.sum_bond_deviations hLo (by omega)
    (fun j => bondsOver S {z} (j + 1)) (fun j c => unitDeviation (referenceDefect R j c))
    (show (0 : ℝ) ≤ 4 by norm_num) (C0 * r)
    (fun j => by simpa only [Finset.card_singleton, mul_one, Nat.cast_ofNat] using
      BlockLines.card_bondsOver_le hLo S {z} (j + 1))
    (fun j hj c hc => ⟨norm_nonneg _, b3 j hj c (Finset.mem_filter.1 hc).1⟩)
  have hU2 := sum_coarse_sq_over_cell_le S z hz R U
  have hmid : ∑ j ∈ Finset.range F.depth, ∑ c ∈ bondsOver S {z} (j + 1), gaugedBlockFit
    (chartChain R U V j) (chartGauge R U (j + 1)) (chartChain R U V (j + 1)) c ≤ b ^ 2 + 4 * (C0 * r) ^ 2 := by
    have h1 (j) (hj : j ∈ Finset.range F.depth) : ∑ c ∈ bondsOver S {z} (j + 1),
        gaugedBlockFit (chartChain R U V j) (chartGauge R U (j + 1)) (chartChain R U V (j + 1)) c ≤
        ∑ c ∈ bondsOver S {z} (j + 1), ‖(U.coarse j c.1 c.2 : ℍ[ℝ])‖ ^ 2 +
          ∑ c ∈ bondsOver S {z} (j + 1), unitDeviation (referenceDefect R j c) ^ 2 := by
      have hjt : j < F.depth := Finset.mem_range.1 hj; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => gaugedBlockFit_chart_le hLo R U V (show j + 1 < F.depth + 1 by omega) c
    refine (Finset.sum_le_sum h1).trans ?_; rw [Finset.sum_add_distrib]; linarith
  have hmis := hM2 F m S rfl hamb hm hreg r V hr hrc2 hcold U z b hz hb0 hbc2 le_rfl
  have htop := sum_top_gaugedBlockFit_le hLo S z R U V (C1 * (r + b)) (by positivity) hmis
  unfold chartCellTerms cellTerms
  rw [_root_.YangMills.Construction.BlockAverages.ChartCoordinates.chartChain_of_lt R U V (Nat.succ_pos _), show Finset.range F.top = Finset.range (F.depth + 1) from rfl,
    Finset.sum_range_succ]
  exact cellTerms_arith a C0 C1 r b (r + β) _ _ _ ha hr hb0 hb1 (by linarith) hA hmid htop
end YangMills.Construction.SmallCellTerms
