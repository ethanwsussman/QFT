import YangMills.Polymers.Chains.TermsAtTheTop
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.SmallMultiples
open scoped Matrix.Norms.L2Operator
open BlockAverages (BlockFrame ChainChart chartMove zeroChart linearPart parallelAverage adjointAction
  UnitQuaternion imaginaryQuaternions innerBonds)
open LevelRecursion (finsetLpNorm finsetLpNorm_mono finsetLpNorm_nonneg weightedScaleNorm)
open ComplexLevels (hullBondCount)
def scaledChart (U : ChainChart F) (ε : ℝ) : ChainChart F := chartMove (zeroChart F) U ε
def scaledSumChart (U A : ChainChart F) (ε : ℝ) : ChainChart F := chartMove (chartMove (zeroChart F) U ε) A ε
theorem scaledChart_fine (U : ChainChart F) (ε : ℝ) (x : F.Site 0) (i : Fin 4) :
    (scaledChart U ε).fine x i = ε • U.fine x i := by simp [scaledChart, chartMove, zeroChart]
theorem scaledChart_coarse (U : ChainChart F) (ε : ℝ) (m : ℕ) (y : F.Site (m + 1)) (i : Fin 4) :
    (scaledChart U ε).coarse m y i = ε • U.coarse m y i := by simp [scaledChart, chartMove, zeroChart]
theorem scaledSumChart_fine (U A : ChainChart F) (ε : ℝ) (x : F.Site 0) (i : Fin 4) :
    (scaledSumChart U A ε).fine x i = (scaledChart U ε).fine x i + (scaledChart A ε).fine x i := by
  simp [scaledSumChart, scaledChart, chartMove, zeroChart]
theorem scaledSumChart_coarse (U A : ChainChart F) (ε : ℝ) (m : ℕ) (y : F.Site (m + 1)) (i : Fin 4) :
    (scaledSumChart U A ε).coarse m y i = (scaledChart U ε).coarse m y i + (scaledChart A ε).coarse m y i := by
  simp [scaledSumChart, scaledChart, chartMove, zeroChart]
theorem linearPart_scaledChart (R : F.FieldChain) (U : ChainChart F) (ε : ℝ) (m : ℕ) (x : F.Site m) (i : Fin 4) :
    linearPart R (scaledChart U ε) m x i = ε • linearPart R U m x i := by
  exact congrFun (congrFun (BlockAverages.FirstVariation.linearPart_ray R U ε m) x) i
theorem norm_coe_smul_imaginary (ε : ℝ) (hε : 0 ≤ ε) (x : imaginaryQuaternions) :
    ‖((ε • x : imaginaryQuaternions) : ℍ[ℝ])‖ = ε * ‖(x : ℍ[ℝ])‖ := norm_smul_of_nonneg hε (x : ℍ[ℝ])
abbrev PairWeightedNorms (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (U A : ChainChart F) (Bu Ba : ℝ) :=
  DirectionBounds D p θ U Bu ∧ DirectionBounds D p (-θ) A Ba
theorem DirectionBounds.scale {D : Finset F.Cell} {p : F.Site 0} {θ : ℝ} {U : ChainChart F}
    {Bu ε : ℝ} (h : DirectionBounds D p θ U Bu) (hε : 0 ≤ ε) : DirectionBounds D p θ (scaledChart U ε) (ε * Bu) := by
  refine ⟨?_, @fun m hm => ?_⟩
  · simp only [scaledChart_fine, norm_coe_smul_imaginary ε hε]
    rw [LevelRecursion.weightedScaleNorm_const_mul (P := 4) (by decide) _ _ _ _ _ hε]
    exact mul_le_mul_of_nonneg_left h.fine_le hε
  · simp only [scaledChart_coarse, norm_coe_smul_imaginary ε hε]
    rw [LevelRecursion.weightedScaleNorm_const_mul (P := 2) (by decide) _ _ _ _ _ hε]
    exact mul_le_mul_of_nonneg_left (h.coarse_le m hm) hε
end YangMills.Construction.SmallMultiples

namespace YangMills.Construction.SmallMultiples
open scoped Classical Matrix.Norms.L2Operator
open BlockAverages LevelRecursion
theorem pairWeightedNorms_of_classWeight (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell} (_hz : z ∈ S)
    {φ : F.Cell → ℝ} {δ θ : ℝ} (hδ : 0 ≤ δ) (hφ : ∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') (p : F.Site 0)
    (R : F.FieldChain) (U A : ChainChart F) : PairWeightedNorms (cellBall S z 1) p θ U A
      (Real.exp δ * localNorm S R U (classWeight F φ θ p) z / (Real.exp (φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ))
      (Real.exp δ * (Real.exp (φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ) *
        localNorm S R A (invertedWeights (classWeight F φ θ p)) z) := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  have hN : (0 : ℝ) < (F.blockSide : ℝ) ^ F.top := by positivity
  have bound (W : ChainChart F) (w : F.SiteWeights) (t K : ℝ) (hK : 0 ≤ K)
      (hw : ∀ (j : ℕ) (x : F.Site j), cellSupDist z (enclosingCell x) ≤ 1 → scaleWeight p t j x ≤ K * w j x) :
      DirectionBounds (cellBall S z 1) p t W (K * localNorm S R W w z) := by
    obtain ⟨fine, coarse, -⟩ := CellSpans.weighted_direction_bounds (S := S) (z := z) (w := w) (θ := t)
      hodd R W 1 p hK hw
    simp only [one_smul, ComplexifiedQuaternions.norm_ofQuat, norm_one, one_mul] at fine coarse
    exact ⟨fine, fun _ hm => (CellSources.finsetLpNorm_level_le_lowerBonds (D := cellBall S z 1) hm
      (fun x => CellSources.lowerScaleWeight p t x * ‖(W.coarse x.1 x.2.1 x.2.2 : ℍ[ℝ])‖)).trans coarse⟩
  let w := classWeight F φ θ p
  have up := bound U w θ (Real.exp (δ - φ z) * ((F.blockSide : ℝ) ^ F.top) ^ (-θ))
    (by positivity) (fun j x hx => (CellSpans.scaleWeight_le_classWeight (S := S) hodd hδ hφ θ p z x hx).1)
  have down := bound A (invertedWeights w) (-θ) (Real.exp (δ + φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ)
    (by positivity) (fun j x hx => (CellSpans.scaleWeight_le_classWeight (S := S) hodd hδ hφ θ p z x hx).2)
  have e₁ : Real.exp (δ - φ z) * ((F.blockSide : ℝ) ^ F.top) ^ (-θ) * localNorm S R U w z =
      Real.exp δ * localNorm S R U w z / (Real.exp (φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ) := by
    rw [Real.exp_sub, Real.rpow_neg hN.le]; field_simp
  rw [e₁] at up; rw [Real.exp_add, mul_assoc (Real.exp δ)] at down; exact ⟨up, down⟩
end YangMills.Construction.SmallMultiples

namespace YangMills.Construction.SmallMultiples
open scoped Matrix.Norms.L2Operator
open BlockAverages ComplexDifferences ComplexLevels ComplexContours LowerLevelTerms TopLevelTerms RealChartTerms
  LinearLevels RealDirections HullBounds ComplexRemainders LevelRecursion CellSources ComplexifiedQuaternions
def RealBallControl (R : F.FieldChain) (D : Finset F.Cell) (c : ℝ) : Prop :=
  ∀ (W : ChainChart F) (B : ℝ), 0 ≤ B → B ≤ c → levelDeviationEstimate D R (realChart W) B

theorem sourceBounds_realChart (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell}
    {R : F.FieldChain} {W : ChainChart F} {y : ℝ}
    (h : localNorm S R W (constOneWeights F) z ≤ y) : CellNormBounds.SourceBounds S z R (realChart W) y := by
  apply ComplexChartEstimates.sourceBounds_of_localNorm_pair hodd
  change localNorm S R W _ z + localNorm S R (zeroChart F) _ z ≤ y
  rwa [CoordinateSeminorms.localNorm_zeroChart, add_zero]

theorem DirectionBounds.source {D : Finset F.Cell} {p : F.Site 0}
    {X : ChainChart F} {θ B : ℝ} (h : DirectionBounds D p θ X B) :
    CellSources.SourceDifferenceBounds D p θ (realChart (zeroChart F)) (realChart X) B := by
  have norm_zero (a : imaginaryQuaternions) :
      ‖complexifiedImaginary a 0 - complexifiedImaginary 0 0‖ = ‖(a : ℍ[ℝ])‖ := by
    simp only [complexifiedImaginary_zero]
    change ‖ofQuat a - ofQuat 0‖ = _; rw [ofQuat_zero, sub_zero, norm_ofQuat]
  refine ⟨?_, fun m hm => ?_⟩
  · simpa only [baseSource, realChart, zeroChart, norm_zero] using h.fine_le
  · simpa only [upperSource, realChart, zeroChart, norm_zero] using h.coarse_le m hm
theorem smallDirectionTriple_scaledChart (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) {D : Finset F.Cell}
    (S : Finset F.Cell) (z : F.Cell) (hDz : D = cellBall S z 1) {p : F.Site 0}
    {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {U A : ChainChart F} {C₀ s Bu Ba c : ℝ}
    (hC : 0 < C₀) (hs : 0 < s) (hx : CellNormBounds.SmallParameter F.blockSide (C₀ * s))
    (ref : ReferenceNear D R C₀ s) (hcb : RealBallControl R D c)
    (nm : PairWeightedNorms D p θ U A Bu Ba) (hc : 0 < c) : ∃ M ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
    SmallDirectionTriple D p θ R (scaledChart U ε) (scaledChart A ε) (scaledSumChart U A ε) C₀ s (ε * M) (ε * Bu)
      (ε * Ba) ∧
    TopDirectionBounds D p θ R (scaledChart U ε) (scaledChart A ε) (ε * Bu) (ε * Ba)
      (C₀ * s * (ε * Bu) * topErrorCold F.blockSide)
      (C₀ * s * (ε * Ba) * topErrorCold F.blockSide) := by
  have hθ' : |(-θ)| ≤ 1 / 8 := by rwa [abs_neg]
  subst D
  set D := cellBall S z 1; have hD : D.card ≤ 81 := BlockLines.card_cellBall_one_le S z
  let N (W : ChainChart F) := localNorm S R W (constOneWeights F) z; have hN (W) : 0 ≤ N W := Real.sqrt_nonneg _
  have hBu := (weightedScaleNorm_nonneg' _ _ _ _ _ _).trans nm.1.fine_le
  have hBa := (weightedScaleNorm_nonneg' _ _ _ _ _ _).trans nm.2.fine_le
  let Q := N U + N A; have hQ0 : 0 ≤ Q := add_nonneg (hN _) (hN _)
  have hH0 := ComplexCells.hullBondCount_nonneg F.blockSide; have hx0 : 0 ≤ C₀ * s := by positivity
  let M := 2 * Q + 16 * (hullBondCount F.blockSide * Q)
  have hQM : 2 * Q ≤ M := le_add_of_nonneg_right (by positivity)
  have hHM : 16 * (hullBondCount F.blockSide * Q) ≤ M := le_add_of_nonneg_left (by positivity)
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  let δ := C₀ * s * ((1 / (F.blockSide : ℝ)) ^ F.top) ^ 3 / 8
  refine ⟨M, min c δ / (1 + M), by positivity, fun ε hε hεl => ?_⟩
  set T := ε * M with hT; have hT0 : 0 ≤ T := by positivity
  have hmin : T ≤ min c δ := by rw [lt_div_iff₀ (by positivity)] at hεl; linarith
  obtain ⟨hεM, ht⟩ := le_min_iff.mp hmin
  have tiny (k) (hk : k ≤ F.top) : 8 * T ≤ C₀ * s * ((1 / (F.blockSide : ℝ)) ^ k) ^ 3 := by
    have hpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / (F.blockSide : ℝ))
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hL) hk
    exact (show 8 * T ≤ C₀ * s * ((1 / (F.blockSide : ℝ)) ^ F.top) ^ 3 by
      unfold δ at ht; linarith).trans (by gcongr)
  have hQT : 2 * (ε * Q) ≤ T := by rw [mul_left_comm, hT]; exact mul_le_mul_of_nonneg_left hQM hε.le
  have hεc := hQT.trans hεM
  set η := 8 * (ε * Q) with hη; have hη0 : 0 ≤ η := by positivity
  have hHQ : hullBondCount F.blockSide * η ≤ T / 2 := by
    rw [hη, hT]; linarith only [mul_le_mul_of_nonneg_left hHM hε.le]
  have hsmall : 8 * T ≤ C₀ * s := by simpa using tiny 0 (Nat.zero_le _)
  have hrad : η ≤ 8 * (C₀ * s) := by linarith only [hη, hQT, hsmall, hT0]
  obtain ⟨hspread, hnine, hsm3, hballRadius, hscaled⟩ := hx.hull_bounds le_rfl hrad
  obtain ⟨hfirst, hsecond⟩ := hx.diffFactors (C₀ := C₀) (s := s) le_rfl hrad
  have hεM2 : 4 * T ≤ 1 / 8000 := by linarith only [hsmall, hx.le_bound]
  have hquad : 200000 * (F.blockSide : ℝ) ^ 2 * (T + C₀ * s) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (show T + C₀ * s ≤ 2 * (C₀ * s) by linarith only [hsmall, hT0])
      (show 0 ≤ 200000 * (F.blockSide : ℝ) ^ 2 by positivity)).trans ?_
    rw [mul_left_comm, ← mul_assoc]; exact hx.scale_le
  have hchart : 8 * (F.blockSide : ℝ) * T ≤ 1 / 1024 := by
    have hL₀ := Nat.cast_nonneg (α := ℝ) F.blockSide
    linarith only [hx.chart_scale_le hodd.pos, mul_nonneg hL₀ hx0, mul_le_mul_of_nonneg_left hsmall hL₀]
  let Good (W : ChainChart F) := N W ≤ ε * Q
  have move (W X : ChainChart F) : N (chartMove W X ε) ≤ N W + ε * N X := by
    simpa only [abs_of_pos hε] using CoordinateSeminorms.localNorm_chartMove_le S R W X ε
      (constOneWeights F) (fun _ _ => zero_le_one) z
  have hz : N (zeroChart F) = 0 := CoordinateSeminorms.localNorm_zeroChart _ _ _ _
  have scale (X) : N (scaledChart X ε) ≤ ε * N X := by
    simpa only [scaledChart, hz, zero_add] using move (zeroChart F) X
  have d₀ : Good (zeroChart F) := hz.le.trans (mul_nonneg hε.le hQ0)
  have d₁ : Good (scaledChart U ε) := (scale U).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hN A)) hε.le)
  have d₂ : Good (scaledChart A ε) := (scale A).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hN U)) hε.le)
  have d₃ : Good (scaledSumChart U A ε) :=
    (move (scaledChart U ε) A).trans ((add_le_add (scale U) le_rfl).trans_eq (mul_add ε (N U) (N A)).symm)
  have sources {W : ChainChart F} (d : Good W) := sourceBounds_realChart hodd
    (show localNorm S R W (constOneWeights F) z ≤ ε * Q from d)
  have balls {W : ChainChart F} (d : Good W) : DeviationBall R D (realChart W) η :=
    deviationBall_of_finsetLpNorm_le (hcb W _ (by positivity) hεc) (sources d).base_le (sources d).upper_le
      (by linarith only [hQT, hεM2])
  have b₀ := balls d₀; have b₁ := balls d₁
  have b₂ := balls d₂; have b₃ := balls d₃
  have hB₁ : 0 ≤ ε * Bu := by positivity
  have hB₂ : 0 ≤ ε * Ba := by positivity
  have boundU := nm.1.scale hε.le; have boundA := nm.2.scale hε.le
  have diff {X : ChainChart F} {θ B : ℝ} (ht : |θ| ≤ 1 / 8) (d : Good X) (h : DirectionBounds D p θ X B) :=
    weightedScaleNorm_deviationFirstDiff_le hodd h2 hD p ht hC hs ref.contours b₀ (balls d)
      hη0 (by linarith only [hnine]) hspread hsm3 hfirst (DirectionBounds.source h)
  have dev {X : ChainChart F} {θ B : ℝ} (ht : |θ| ≤ 1 / 8) (d : Good X) (h : DirectionBounds D p θ X B)
      (m) (hm : m < F.top) :
      weightedScaleNorm D p θ 4 m (fun z i => ‖levelDeviation R (realChart X) m z i‖) ≤ 24 * B := by
    have hdev := diff ht d h m hm; unfold ComplexCells.deviationFirstDiff at hdev
    simpa only [levelDeviation_zeroChart hodd, sub_zero] using hdev
  have g₁ := dev hθ d₁ boundU; have g₂ := dev hθ' d₂ boundA
  have four : ComplexCells.FourDeviationBalls R D (realChart (zeroChart F)) (realChart (scaledChart U ε))
      (realChart (scaledChart A ε)) (realChart (scaledSumChart U A ε)) C₀ s η :=
    ⟨ref.contours, b₀, b₁, b₂, b₃, hC, hs, hη0, hnine, hspread, hballRadius, hscaled⟩
  have sec (m) (hm : m < F.top) : weightedScaleNorm D p 0 2 m
      (fun z d => ‖(levelDeviation R (realChart (scaledSumChart U A ε)) m -
      (levelDeviation R (realChart (scaledChart U ε)) m + levelDeviation R (realChart (scaledChart A ε)) m)) z d‖) ≤
      levelSecondConst F.blockSide * (ε * Bu * (ε * Ba)) := by
    have corner (a b : imaginaryQuaternions) : complexifiedImaginary (a + b) 0 =
          complexifiedImaginary a 0 + complexifiedImaginary b 0 - complexifiedImaginary 0 0 := by
      simp only [complexifiedImaginary_zero]
      change ofQuat ((a : ℍ[ℝ]) + (b : ℍ[ℝ])) = ofQuat (a : ℍ[ℝ]) + ofQuat (b : ℍ[ℝ]) - ofQuat 0
      rw [ofQuat_add, ofQuat_zero, sub_zero]
    have par : SourceParallelogram (realChart (zeroChart F)) (realChart (scaledChart U ε))
        (realChart (scaledChart A ε)) (realChart (scaledSumChart U A ε)) := by
      refine ⟨fun x i => ?_, fun x => ?_⟩
      · simp only [baseSource, realChart, zeroChart, scaledSumChart_fine, corner]
      · simp only [upperSource, realChart, zeroChart, scaledSumChart_coarse, corner]
    have h := weightedScaleNorm_deviationSecondDiff_le four hodd h2 par hθ p (diff hθ d₁ boundU)
      (diff hθ' d₂ boundA) (DirectionBounds.source boundU) (DirectionBounds.source boundA) hsecond m hm
    unfold ComplexCells.deviationSecondDiff at h
    rw [levelDeviation_zeroChart hodd, add_zero, ← sub_add_eq_sub_sub] at h
    exact h
  have hTL : T * (F.blockSide : ℝ) ^ F.top ≤ C₀ * s := by
    obtain ⟨hl0, hl1, hprod⟩ := LinearLevels.inv_pow_bounds hL F.top
    have hscale := (tiny F.top le_rfl).trans
      (mul_le_mul_of_nonneg_left (pow_le_of_le_one hl0 hl1 (show (3 : ℕ) ≠ 0 by decide)) hx0)
    exact (mul_le_mul_of_nonneg_right ((show T ≤ 8 * T by linarith).trans hscale)
      (by positivity : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ F.top)).trans_eq (by rw [mul_assoc, hprod, mul_one])
  have hn {W : ChainChart F} (b : DeviationBall R D (realChart W) η) m (hm : m < F.top) c
    (hc : c ∈ innerBonds D (m + 1)) := (b.bondHullNorm_le hodd hη0 hm hc).trans (hHQ.trans (half_le_self hT0))
  have point {ι : Type} {P : ℕ} (hP : 1 ≤ P) {s : Finset ι} {f : ι → ℝ}
      (hf : finsetLpNorm P s f ≤ ε * Q) {b} (hb : b ∈ s) : f b ≤ T :=
    (le_abs_self _).trans ((ComplexCells.abs_le_finsetLpNorm hP f hb).trans (hf.trans (by linarith only [hQT, hT0])))
  have hu {W : ChainChart F} (d : Good W) b (hb : b ∈ innerBonds D 0) : ‖(W.fine b.1 b.2 : ℍ[ℝ])‖ ≤ T := by
    simpa only [baseSource, realChart, complexifiedImaginary_zero, norm_ofQuat] using
      point (by decide) (sources d).base_le hb
  have hco {W : ChainChart F} (d : Good W) m (hm : m + 1 < F.top) c (hc : c ∈ innerBonds D (m + 1)) :
      ‖(W.coarse m c.1 c.2 : ℍ[ℝ])‖ ≤ T := by
    simpa only [upperSource, realChart, complexifiedImaginary_zero, norm_ofQuat] using
      point (by decide) (sources d).upper_le (CellSources.mem_lowerBonds hm hc)
  have linearError {X : ChainChart F} {θ B : ℝ} (ht : |θ| ≤ 1 / 8) (d : Good X) (h : DirectionBounds D p θ X B) :=
    let dec := dev ht d h; let hull := hn (balls d)
    weightedScaleNorm_topLinearError_le hodd h2 hD p ht (V := X) (T := T)
      (Bd := B) hC.le hs.le ref.contours hspread hT0 hquad hchart hTL ref.defect
      (hu d) (hco d) hull ((weightedScaleNorm_nonneg' _ _ _ _ _ _).trans h.fine_le) h.fine_le h.coarse_le dec
  refine ⟨⟨hC, hs, hspread, hT0, hεM2, tiny, hB₁, hB₂,
    (fun m hm c hc => ⟨2 * (hullBondCount F.blockSide * η), by linarith only [hHQ], four.at_bond hodd hm hc⟩),
    g₁, g₂, sec,
    hco d₁, hco d₂,
    fun m _ c _ => scaledSumChart_coarse U A ε m c.1 c.2, hu d₁, hu d₂,
    funext (fun x => funext fun i => scaledSumChart_fine U A ε x i), boundU, boundA⟩,
    ⟨BlockAverages.FirstVariation.weightedScaleNorm_linearPart_top_of_blockSide hodd h2
        (scaledChart U ε) hD p hθ hB₁ boundU.fine_le boundU.coarse_le,
      BlockAverages.FirstVariation.weightedScaleNorm_linearPart_top_of_blockSide hodd h2
        (scaledChart A ε) hD p hθ' hB₂ boundA.fine_le boundA.coarse_le,
      linearError hθ d₁ boundU, linearError hθ' d₂ boundA⟩⟩
end YangMills.Construction.SmallMultiples

namespace YangMills.Construction.SecondDifferences
open BlockAverages Filter Topology
private theorem chartShift_pair (U A : ChainChart F) (τ σ : ℝ) :
    chartMove (chartMove (zeroChart F) U τ) A σ = chartShiftAlong (zeroChart F) ![U, A] ![τ, σ] := by
  simp [chartMove, chartShiftAlong, zeroChart, Fin.sum_univ_two]
theorem tendsto_chartAction_secondDifference (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (U A : ChainChart F)
    (h : AnalyticAt ℝ (fun t : Fin 2 → ℝ => chartAction a S R (chartShiftAlong (zeroChart F) ![U, A] t) V) 0) :
    Tendsto (fun ε : ℝ => (chartAction a S R (SmallMultiples.scaledSumChart U A ε) V - chartAction a S R (SmallMultiples.scaledChart U ε) V -
        chartAction a S R (SmallMultiples.scaledChart A ε) V + chartAction a S R (zeroChart F) V) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (referenceSecondDeriv a S R V U A)) := by
  let f := fun t => chartAction a S R (chartShiftAlong (zeroChart F) ![U, A] t) V
  let e : ℝ × ℝ →L[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap.toContinuousLinearMap
  let g := fun q : ℝ × ℝ => chartAction a S R (chartMove (chartMove (zeroChart F) U q.1) A q.2) V
  have hc : ContDiffAt ℝ 2 g 0 := by
    have hgf : g = f ∘ e := funext fun q => congrArg (fun W => chartAction a S R W V) (chartShift_pair U A q.1 q.2)
    rw [hgf]
    exact ContDiffAt.comp 0 (by rw [map_zero]; exact h.contDiffAt) e.contDiff.contDiffAt
  refine (Calculus.tendsto_secondDifference_div_sq hc).congr fun ε => ?_
  simp only [g, SmallMultiples.scaledSumChart, SmallMultiples.scaledChart, chartMove_zero]
end YangMills.Construction.SecondDifferences

namespace YangMills.Construction.PlaquetteTerms
open scoped Matrix.Norms.L2Operator Classical
open BlockAverages LevelRecursion PlaquetteSecondDifference RealDirections LowerLevelTerms WeightedAverages.Chains
  BlockLines HullBounds ComplexDifferences
open ComplexPlaquettes ComplexifiedQuaternions CellSpans
def plaquetteAction (R : F.FieldChain) (W : ChainChart F) (q : F.Site 0 × Fin 4 × Fin 4) : ℝ :=
  1 - ((plaquetteHolonomy (chartField R W 0) q : UnitQuaternion) : ℍ[ℝ]).re
/-- Use the same holomorphic remainder for the real mixed increment. -/
theorem abs_plaquetteAction_second_diff_le (R : F.FieldChain) {W₁ W₂ W₃ : ChainChart F}
    (q : F.Site 0 × Fin 4 × Fin 4) {t₁ t₂ : ℝ} (h3 : W₃.fine = W₁.fine + W₂.fine)
    (h1 : plaquetteSourceNorm q (ofQuatForm W₁) = t₁) (h2 : plaquetteSourceNorm q (ofQuatForm W₂) = t₂)
    (ht1 : t₁ ≤ 1 / 8000) (ht2 : t₂ ≤ 1 / 8000) :
    |plaquetteAction R W₃ q - plaquetteAction R W₁ q - plaquetteAction R W₂ q + plaquetteAction R (zeroChart F) q -
        inner ℝ (linearizedCurl (R 0) W₁.fine q) (linearizedCurl (R 0) W₂.fine q)| ≤
      200000 * t₁ * t₂ * (plaquetteDefect (R 0) q + t₁ + t₂) := by
  let P := plaquetteHolonomy (R 0) q
  let A (W : ChainChart F) := plaquetteHolonomy (chartField R W 0) q * P⁻¹
  let v (W : ChainChart F) := linearizedCurl (R 0) W.fine q
  let E (W : ChainChart F) := (A W : ℍ[ℝ]) - 1 - v W
  have product (W : ChainChart F) : A W * P = plaquetteHolonomy (chartField R W 0) q := by
    simp only [A, inv_mul_cancel_right]
  have realRem (W : ChainChart F) : plaquetteRemainder (R 0) q (ofQuatForm W) = ofQuat (E W) * ofUnit P := by
    have field : expField (R 0) (ofQuatForm W) = complexifyField (chartField R W 0) := by
      funext x i
      change unitExp (ofQuat (W.fine x i : ℍ[ℝ])) * ofUnit (R 0 x i) = ofUnit (expUnit (W.fine x i) * R 0 x i)
      rw [← complexifiedImaginary_zero, unitExp_complexifiedImaginary_zero, ofUnit_mul]
    have hp : basePlaquetteHolonomy (R 0) q = P := (SmallCellTerms.plaquetteHolonomy_eq _ _).symm
    rw [plaquetteRemainder, field, ComplexChartCoordinates.complexPlaquetteHolonomy_complexify,
      hp, covariantCurl_ofQuatForm]
    unfold E; rw [ofQuat_sub_eq, ofQuat_sub_eq, ofQuat_one, sub_mul, sub_mul, one_mul]
    change _ = ofUnit (A W) * ofUnit P - ofUnit P - ofQuat (v W) * ofUnit P; rw [← ofUnit_mul, product W]
  have first {W : ChainChart F} {t : ℝ} (h : plaquetteSourceNorm q (ofQuatForm W) = t) (ht : t ≤ 1 / 8000) :
      0 ≤ t ∧ ‖v W‖ ≤ t ∧ ‖E W‖ ≤ 2 * t ^ 2 ∧ ‖(A W : ℍ[ℝ]) - 1‖ ≤ 2 * t := by
    have hv : ‖v W‖ ≤ t := by
      rw [← h]; simp only [v, linearizedCurl, plaquetteSourceNorm, ofQuatForm, norm_ofQuat]
      exact norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le le_rfl (BlockLines.norm_adjointAction _ _).le)
        (BlockLines.norm_adjointAction _ _).le) (BlockLines.norm_adjointAction _ _).le
    have he := norm_plaquetteRemainder_le (R 0) q (h.le.trans (ht.trans (by norm_num)))
    rw [realRem, norm_mul_ofUnit, norm_ofQuat, h] at he
    have ht0 := (norm_nonneg _).trans hv; refine ⟨ht0, hv, he, ?_⟩
    exact (norm_le_norm_sub_add _ (v W)).trans ((add_le_add he hv).trans (by nlinarith))
  obtain ⟨ha, hv, he, hn⟩ := first h1 ht1
  obtain ⟨hb, _, hf, hm⟩ := first h2 ht2
  have hd : ‖(A W₃ : ℍ[ℝ]) - A W₁ - A W₂ + 1‖ ≤ 64 * 2 * t₁ * t₂ := by
    have hzero : plaquetteRemainder (R 0) q 0 = 0 := by
      apply norm_le_zero_iff.mp
      simpa [plaquetteSourceNorm] using
        norm_plaquetteRemainder_le (R 0) q (ξ := 0) (by norm_num [plaquetteSourceNorm])
    have e : ofQuatForm W₁ + ofQuatForm W₂ = ofQuatForm W₃ := by
      funext x i; simp only [ofQuatForm, h3, Pi.add_apply, Submodule.coe_add, ofQuat_add]
    have mixed := (plaquetteRemainder_quadraticBound (R 0) q).norm_second_diff_le
      (by norm_num) (by norm_num) (by norm_num) (y := 0) (t := 1 / 8000) (by norm_num) (by norm_num)
      (by simp [plaquetteSourceNorm]) (h1.le.trans ht1) (h2.le.trans ht2)
    rw [zero_add, zero_add, hzero, add_zero, e, realRem, realRem, realRem, ← sub_mul, ← sub_mul,
      norm_mul_ofUnit, ← ofQuat_sub_eq, ← ofQuat_sub_eq, norm_ofQuat, h1, h2] at mixed
    have hv3 : v W₃ = v W₁ + v W₂ := by
      unfold v; rw [h3]
      simpa only [one_smul] using! CoordinateSeminorms.linearizedCurl_add_smul (R 0) W₁.fine W₂.fine 1 q
    suffices cancel : E W₃ - E W₁ - E W₂ = (A W₃ : ℍ[ℝ]) - A W₁ - A W₂ + 1 by rwa [cancel] at mixed
    unfold E; rw [hv3]; abel
  have action (W : ChainChart F) : plaquetteAction R W q = 1 - ((A W * P : UnitQuaternion) : ℍ[ℝ]).re := by
    rw [plaquetteAction, product W]
  have zero : plaquetteAction R (zeroChart F) q = 1 - (P : ℍ[ℝ]).re := by
    have hz : chartField R (zeroChart F) 0 = R 0 := funext fun x => funext fun i => by
      simp [chartField, zeroChart, BlockAverages.expUnit_at_zero]
    rw [plaquetteAction, hz]
  rw [zero, action, action, action]
  have key := SecondDifferences.abs_defect_secondDifference_sub_inner_le (A W₁) (A W₂) (A W₃) P (v W₁) (v W₂)
  let p := ‖(P : ℍ[ℝ]) - 1‖; have hp : 0 ≤ p := norm_nonneg _
  refine key.trans (le_trans (b := 64 * 2 * t₁ * t₂ * p + (2 * t₁ + 2 * t₂) * (64 * 2 * t₁ * t₂) +
    (64 * 2 * t₁ * t₂) ^ 2 / 2 + 2 * t₁ ^ 2 * (2 * t₂) + t₁ * (2 * t₂ ^ 2)) ?_ ?_)
  · unfold E at he hf; unfold p; gcongr
  · change _ ≤ 200000 * t₁ * t₂ * (p + t₁ + t₂)
    have hsq := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ t₁ ^ 2 * t₂ by positivity)
    nlinarith only [hsq, show 0 ≤ t₁ * t₂ * p by positivity, show 0 ≤ t₁ ^ 2 * t₂ by positivity,
      show 0 ≤ t₁ * t₂ ^ 2 by positivity]
theorem card_innerPlaquettes_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81) :
    ((innerPlaquettes D 0).card : ℝ) ≤ (36 * ((F.blockSide : ℝ) ^ F.top) ^ 2) ^ 2 := by
  have h1 : (innerPlaquettes D 0).card ≤ ((sitesOfCells D 0) ×ˢ (Finset.univ : Finset (Fin 4)) ×ˢ
      (Finset.univ : Finset (Fin 4))).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
  have h : (innerPlaquettes D 0).card ≤ 81 * (F.blockSide ^ F.top) ^ 4 * (4 * 4) :=
    h1.trans (Nat.mul_le_mul_right _ ((card_sitesOfCells_le hodd D 0).trans (Nat.mul_le_mul_right _ hD)))
  calc
    _ ≤ 81 * ((F.blockSide : ℝ) ^ F.top) ^ 4 * (4 * 4) := by exact_mod_cast h
    _ = _ := by ring
theorem sum_plaquette_sizes_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81) {p : F.Site 0}
    {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {P : Finset (F.Site 0 × Fin 4 × Fin 4)} (hP : P ⊆ innerPlaquettes D 0)
    {f g : F.Site 0 → Fin 4 → ℝ} {B₁ B₂ : ℝ}
    (h1 : weightedScaleNorm D p θ 4 0 f ≤ B₁) (h2 : weightedScaleNorm D p (-θ) 4 0 g ≤ B₂) :
    ∑ q ∈ P, (∑ i, f (plaquetteLinks q i).1 (plaquetteLinks q i).2) *
        (∑ i, g (plaquetteLinks q i).1 (plaquetteLinks q i).2) ≤
      9216 * ((F.blockSide : ℝ) ^ F.top) ^ 2 * (B₁ * B₂) := by
  have hB₁ : 0 ≤ B₁ := (weightedScaleNorm_nonneg' _ _ _ _ _ _).trans h1
  have hs : Real.sqrt (P.card : ℝ) ≤ 36 * ((F.blockSide : ℝ) ^ F.top) ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, le_trans (by exact_mod_cast Finset.card_le_card hP) (card_innerPlaquettes_le hodd hD)⟩
  let weighted (t : ℝ) (G : F.Site 0 → Fin 4 → ℝ) (q : F.Site 0 × Fin 4 × Fin 4) :=
    scaleWeight p t 0 q.1 * ∑ i, G (plaquetteLinks q i).1 (plaquetteLinks q i).2
  have bound {t B : ℝ} {G : F.Site 0 → Fin 4 → ℝ} (ht : |t| ≤ 1 / 8)
      (hG : weightedScaleNorm D p t 4 0 G ≤ B) : finsetLpNorm 4 P (weighted t G) ≤ 16 * B := by
    have h := PlaquettesNearCell.weighted_plaquette_sum_le hodd p ht (P := 4) (by decide)
      (K := 2) (by norm_num) (by norm_num) hP G
    rw [show (8 : ℝ) * 2 = 16 by norm_num] at h; exact h.trans (mul_le_mul_of_nonneg_left hG (by norm_num))
  have h := (sum_le_sqrt_card_mul_finsetLpNorm_two P (fun q => weighted θ f q * weighted (-θ) g q)).trans
    (mul_le_mul_of_nonneg_left (finsetLpNorm_two_mul_le P (weighted θ f) (weighted (-θ) g)) (Real.sqrt_nonneg _))
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine Finset.sum_congr rfl fun q _ => ?_; unfold weighted
    rw [mul_mul_mul_comm (scaleWeight p θ 0 q.1), ComplexCells.scaleWeight_mul_scaleWeight_neg hodd, one_mul]
  exact (mul_le_mul hs (mul_le_mul (bound hθ h1) (bound (by rwa [abs_neg]) h2)
    (finsetLpNorm_nonneg _ _ _) (by positivity))
    (mul_nonneg (finsetLpNorm_nonneg _ _ _) (finsetLpNorm_nonneg _ _ _)) (by positivity)).trans_eq (by ring)
theorem sum_abs_plaquetteAction_second_diff_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    {p : F.Site 0} {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {W₁ W₂ W₃ : ChainChart F} {C₀ s T B₁ B₂ : ℝ}
    (dir : SmallDirectionTriple D p θ R W₁ W₂ W₃ C₀ s T B₁ B₂)
    {P : Finset (F.Site 0 × Fin 4 × Fin 4)} (hP : P ⊆ innerPlaquettes D 0)
    (hc : ∀ q ∈ innerPlaquettes D 0, plaquetteDefect (R 0) q ≤ C₀ * s * ((1 / (F.blockSide : ℝ)) ^ F.top) ^ 2) :
    ∑ q ∈ P, |plaquetteAction R W₃ q - plaquetteAction R W₁ q - plaquetteAction R W₂ q +
        plaquetteAction R (zeroChart F) q - inner ℝ (linearizedCurl (R 0) W₁.fine q) (linearizedCurl (R 0) W₂.fine q)| ≤
      400000 * (9216 * (C₀ * s * (B₁ * B₂))) := by
  set f : F.Site 0 → Fin 4 → ℝ := fun x i => ‖(W₁.fine x i : ℍ[ℝ])‖ with hf
  set g : F.Site 0 → Fin 4 → ℝ := fun x i => ‖(W₂.fine x i : ℍ[ℝ])‖ with hg
  have hc₀ := mul_nonneg dir.C₀_pos.le dir.s_pos.le
  obtain ⟨hl0, hl1, -⟩ := LinearLevels.inv_pow_bounds (L := F.blockSide) (by exact_mod_cast hodd.pos) F.top
  have htiny := (dir.tiny F.top le_rfl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hl0 hl1 (show 2 ≤ 3 by decide)) hc₀)
  set κ := C₀ * s * ((1 / (F.blockSide : ℝ)) ^ F.top) ^ 2 with hκ
  have hpoint (q) (hq : q ∈ P) : |plaquetteAction R W₃ q - plaquetteAction R W₁ q - plaquetteAction R W₂ q +
      plaquetteAction R (zeroChart F) q - inner ℝ (linearizedCurl (R 0) W₁.fine q) (linearizedCurl (R 0) W₂.fine q)| ≤
      400000 * κ * ((∑ i, f (plaquetteLinks q i).1 (plaquetteLinks q i).2) *
        (∑ i, g (plaquetteLinks q i).1 (plaquetteLinks q i).2)) := by
    have hq' := hP hq
    set t₁ := ∑ i, f (plaquetteLinks q i).1 (plaquetteLinks q i).2 with ht₁
    set t₂ := ∑ i, g (plaquetteLinks q i).1 (plaquetteLinks q i).2 with ht₂
    have upper (v : F.Site 0 → Fin 4 → ℝ) (hv : ∀ b ∈ innerBonds D 0, v b.1 b.2 ≤ T) :
        ∑ i, v (plaquetteLinks q i).1 (plaquetteLinks q i).2 ≤ 4 * T := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => v (plaquetteLinks q i).1 (plaquetteLinks q i).2)
        T (fun i _ => hv _ (plaquetteLinks_mem hq' i))
    have source (W : ChainChart F) : plaquetteSourceNorm q (ofQuatForm W) =
        ∑ i, ‖(W.fine (plaquetteLinks q i).1 (plaquetteLinks q i).2 : ℍ[ℝ])‖ := by
      simp only [Fin.sum_univ_four, plaquetteSourceNorm, ofQuatForm, norm_ofQuat] <;> rfl
    have b1 : t₁ ≤ 4 * T := upper f dir.fine₁
    have b2 : t₂ ≤ 4 * T := upper g dir.fine₂
    have key := abs_plaquetteAction_second_diff_le R q (t₁ := t₁) (t₂ := t₂) dir.fine₃
      (source W₁) (source W₂) (b1.trans dir.T_le) (b2.trans dir.T_le)
    refine key.trans ?_; have hcq : plaquetteDefect (R 0) q ≤ κ := hc q hq'
    have h3 : plaquetteDefect (R 0) q + t₁ + t₂ ≤ 2 * κ := by linarith
    linear_combination 200000 * t₁ * t₂ * h3
  refine (Finset.sum_le_sum hpoint).trans ?_; rw [← Finset.mul_sum]
  have hs := sum_plaquette_sizes_le hodd hD hθ hP (f := f) (g := g) dir.bound₁.fine_le dir.bound₂.fine_le
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ 400000 * κ by positivity)).trans_eq ?_
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  rw [hκ, one_div, inv_pow]; field_simp
end YangMills.Construction.PlaquetteTerms

namespace YangMills.Construction.CellSums
open scoped Matrix.Norms.L2Operator
def cellSecondDiffError (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (W₁ W₂ W₃ : BlockAverages.ChainChart F) (z : F.Cell) : ℝ :=
  ∑ q ∈ BlockAverages.plaquettesOver S {z} 0, |PlaquetteTerms.plaquetteAction R W₃ q -
      PlaquetteTerms.plaquetteAction R W₁ q - PlaquetteTerms.plaquetteAction R W₂ q +
      PlaquetteTerms.plaquetteAction R (BlockAverages.zeroChart F) q -
      inner ℝ (BlockAverages.linearizedCurl (R 0) W₁.fine q) (BlockAverages.linearizedCurl (R 0) W₂.fine q)| +
    a * ∑ j ∈ Finset.range F.top, ∑ c ∈ BlockAverages.bondsOver S {z} (j + 1),
      |BondSecondDifference.bondEnergy R W₃ V j c - BondSecondDifference.bondEnergy R W₁ V j c -
        BondSecondDifference.bondEnergy R W₂ V j c +
        BondSecondDifference.bondEnergy R (BlockAverages.zeroChart F) V j c -
        inner ℝ (TopLevelTerms.fitLinear R W₁ j c) (TopLevelTerms.fitLinear R W₂ j c)|
theorem sum_scaleAt_le_two (h2 : 2 ≤ F.blockSide) :
    ∑ j ∈ Finset.range F.top, (1 / (F.blockSide : ℝ)) ^ (F.top - (j+1)) ≤ 2 := by
  simp only [Nat.add_comm _ 1, ← Nat.sub_sub]; exact LevelRecursion.sum_inv_pow_le_two (by exact_mod_cast h2) _
end YangMills.Construction.CellSums

namespace YangMills.Construction.BlockAverages.FirstVariation
open YangMills.Construction.SmallMultiples YangMills.Construction.LowerLevelTerms
structure ColdTopHyp (del Cb s : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) : Prop where
  odd : Odd F.blockSide
  two : 2 ≤ F.blockSide
  hCb : 0 < Cb
  hdel : 0 < del
  s0 : 0 < s
  top : R F.top = V
  curv : ∀ p ∈ innerPlaquettes S 0, plaquetteDefect (R 0) p ≤ Cb * s * levelScale F 0 ^ 2
  small : CellNormBounds.SmallParameter F.blockSide (Cb * s)
  near : ∀ z ∈ S, ReferenceNear (cellBall S z 1) R Cb s
  ball : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S, RealBallControl R (cellBall S z 1) c
end YangMills.Construction.BlockAverages.FirstVariation

namespace YangMills.Construction.SecondDifferences
open scoped Matrix.Norms.L2Operator
open BlockAverages SmallMultiples LowerLevelTerms TopLevelTerms CellSums HullBounds ComplexLevels
  LevelRecursion BlockLines RealChartTerms PlaquetteTerms BondSecondDifference ComplexDifferences
theorem chartAction_eq_sum (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (W : ChainChart F)
    (V : F.GaugeField F.top) : chartAction a S R W V = wilsonAction S (chartField R W 0) +
      a * ∑ j ∈ Finset.range F.top, ∑ b ∈ innerBonds S (j + 1), bondEnergy R W V j b := by
  rw [chartAction, gaugedChainAction, ChartCoordinates.chartChain_of_lt R W V (Nat.succ_pos _ : 0 < F.top)]; rfl
theorem abs_chartAction_second_diff_sub_inner_le (hodd : Odd F.blockSide) {a : ℝ} (ha : 0 ≤ a)
    (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top) (W₁ W₂ W₃ : ChainChart F) :
    |chartAction a S R W₃ V - chartAction a S R W₁ V - chartAction a S R W₂ V + chartAction a S R (zeroChart F) V -
      (∑ q ∈ innerPlaquettes S 0, inner ℝ (linearizedCurl (R 0) W₁.fine q) (linearizedCurl (R 0) W₂.fine q) +
        a * ∑ j ∈ Finset.range F.depth, ∑ b ∈ innerBonds S (j + 1),
          inner ℝ (W₁.coarse j b.1 b.2 : ℍ[ℝ]) (W₂.coarse j b.1 b.2 : ℍ[ℝ]) +
        a * ∑ b ∈ innerBonds S (F.depth + 1),
          inner ℝ (linearPart R W₁ (F.depth + 1) b.1 b.2) (linearPart R W₂ (F.depth + 1) b.1 b.2))| ≤
      ∑ z ∈ S, cellSecondDiffError a S R V W₁ W₂ W₃ z := by
  set X : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => plaquetteAction R W₃ q - plaquetteAction R W₁ q -
    plaquetteAction R W₂ q + plaquetteAction R (zeroChart F) q -
    inner ℝ (linearizedCurl (R 0) W₁.fine q) (linearizedCurl (R 0) W₂.fine q) with hX
  set Y : (j : ℕ) → F.Site (j + 1) × Fin 4 → ℝ := fun j b => bondEnergy R W₃ V j b - bondEnergy R W₁ V j b -
    bondEnergy R W₂ V j b + bondEnergy R (zeroChart F) V j b -
    inner ℝ (fitLinear R W₁ j b) (fitLinear R W₂ j b) with hY
  refine le_trans (b := |∑ q ∈ innerPlaquettes S 0, X q +
    a * ∑ j ∈ Finset.range F.top, ∑ b ∈ innerBonds S (j+1), Y j b|) (le_of_eq (congrArg abs ?_)) ?_
  · have lower : ∑ j ∈ Finset.range F.depth, ∑ b ∈ innerBonds S (j+1),
        inner ℝ (fitLinear R W₁ j b) (fitLinear R W₂ j b) = ∑ j ∈ Finset.range F.depth, ∑ b ∈ innerBonds S (j+1),
          inner ℝ (W₁.coarse j b.1 b.2 : ℍ[ℝ]) (W₂.coarse j b.1 b.2 : ℍ[ℝ]) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h : j+1 < F.top := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      simp only [fitLinear, ite_eq_left h, inner_neg_neg]
    simp only [chartAction_eq_sum, wilsonAction, plaquetteAction, hX, hY, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show F.top = F.depth + 1 from rfl]; simp only [Finset.sum_range_succ, lower]
    simp only [fitLinear, ite_eq_right (show ¬ F.depth + 1 < F.top from lt_irrefl _)]; ring
  have bX : |∑ q ∈ innerPlaquettes S 0, X q| ≤ ∑ z ∈ S, ∑ q ∈ plaquettesOver S {z} 0, |X q| := by
    rw [← BlockWeights.sum_innerPlaquettes_eq_sum_cells hodd]; exact Finset.abs_sum_le_sum_abs _ _
  have bY : |∑ j ∈ Finset.range F.top, ∑ b ∈ innerBonds S (j+1), Y j b| ≤
      ∑ z ∈ S, ∑ j ∈ Finset.range F.top, ∑ b ∈ bondsOver S {z} (j+1), |Y j b| := by
    rw [Finset.sum_comm]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← BlockWeights.sum_innerBonds_eq_sum_cells hodd]; exact Finset.abs_sum_le_sum_abs _ _
  simp only [cellSecondDiffError, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add bX ?_)
  simpa only [abs_mul, abs_of_nonneg ha] using mul_le_mul_of_nonneg_left bY ha
def cellSecondDiffConst (L : ℕ) (a : ℝ) : ℝ := 400000 * 9216 + a * 2 * bondMainConst L
open RealDirections ComplexRemainders BlockAverages.FirstVariation in
theorem exists_coldTopHyp (hb : referenceBoundsStatement) {del : ℝ} (hdel : 0 < del) :
    ∃ Cb : ℝ, 0 < Cb ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
      OnColdTopFields L c fun F _ S s V => ColdTopHyp del Cb s S (referenceFieldChain S V) V := by
  obtain ⟨Cb, cb, L₁, hCb, hcb, hB⟩ := hb; refine ⟨Cb, hCb, max 5 L₁, fun L hodd hL => ?_⟩
  obtain ⟨h5, hLb⟩ := max_le_iff.mp hL
  obtain ⟨cball, hcball, hball1, hball⟩ := levelDeviation_bound L hodd h5 hCb.le
  obtain ⟨y₀, hy₀, hsmall⟩ := CellContexts.exists_smallParameter hodd.pos
  refine ⟨min (min cb cball) (y₀ / Cb), by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold
  obtain ⟨⟨hsB, hsball⟩, hsS⟩ := (le_min_iff.mp hsc).imp le_min_iff.mp id
  have hoddF : Odd F.blockSide := hFL ▸ hodd; have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hoddF.pos
  obtain ⟨-, b2, b3, b4, b5, b6⟩ := hB F m S hoddF (by omega) hamb hm hreg s V hs hsB hcold
  have hs₂ : s ^ 2 ≤ s := by simpa using pow_le_pow_of_le_one hs.le (hsball.trans hball1) (show 1 ≤ 2 by decide)
  have href (z) : ReferenceNear (cellBall S z 1) (referenceFieldChain S V) Cb s := by
    have sub := cellBall_subset S z 1
    refine ⟨fun j hj c hc h hh π => le_of_eq_of_le (CellContexts.norm_ofUnit_sub_one _)
      (b5 j (by omega) c (innerBonds_mono sub _ hc) h hh π),
      fun m hm c hc => b3 m hm c (innerBonds_mono sub _ hc),
      fun c hc => b4 c (innerBonds_mono sub _ hc), fun m hm c hc => ?_⟩
    obtain ⟨h0, h1⟩ := b6 m hm c (innerBonds_mono sub _ hc); rw [abs_sub_comm, abs_of_nonneg h0]
    obtain ⟨hl0, hl1, -⟩ := LinearLevels.inv_pow_bounds hL1 (F.top - (m + 1))
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs₂ hCb.le)
      (pow_le_pow_of_le_one hl0 hl1 (show 3 ≤ 4 by decide)) (by positivity) (by positivity))
  refine ⟨hoddF, by omega, hCb, hdel, hs, by simp [referenceFieldChain],
    b2 0 (by simp), ?_, fun z _ => href z, cball, hcball, ?_⟩
  · rw [hFL]; exact hsmall _ (mul_pos hCb hs) ((le_div_iff₀' hCb).mp hsS)
  · exact fun z _ W B => hball F (cellBall S z 1) _ (realChart W) s B hFL (card_cellBall_one_le S z)
      (href z).contours hs.le hsball
theorem cellSecondDiffError_scaled_le {a del C₀ s : ℝ} {S : Finset F.Cell}
    {R : F.FieldChain} {V : F.GaugeField F.top} (h : BlockAverages.FirstVariation.ColdTopHyp del C₀ s S R V)
    (ha : 0 ≤ a) {z : F.Cell} (hz : z ∈ S) {p : F.Site 0} {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    {U A : ChainChart F} {Bu Ba : ℝ} (nm : PairWeightedNorms (cellBall S z 1) p θ U A Bu Ba) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      cellSecondDiffError a S R V (scaledChart U ε) (scaledChart A ε) (scaledSumChart U A ε) z ≤
        ε ^ 2 * (C₀ * s * cellSecondDiffConst F.blockSide a * (Bu * Ba)) := by
  obtain ⟨c, hc, hcb⟩ := h.ball
  obtain ⟨M, ε₀, hε₀, hscaled⟩ := smallDirectionTriple_scaledChart h.odd h.two S z rfl
    hθ h.hCb h.s0 h.small (h.near z hz) (hcb z hz) nm hc
  refine ⟨ε₀, hε₀, fun ε hε hεl => ?_⟩
  obtain ⟨dir, top⟩ := hscaled ε hε hεl
  have hD := card_cellBall_one_le S z; have href := h.near z hz
  have P := sum_abs_plaquetteAction_second_diff_le h.odd hD hθ dir (P := plaquettesOver S {z} 0)
    (fun _ hq => PlaquettesNearCell.plaquette_in_cellBall h.odd hq)
    (fun q hq => h.curv q (BlockLines.innerPlaquettes_mono (cellBall_subset S z 1) hq))
  have fits := Finset.sum_le_sum (s := Finset.range F.top) fun j hj =>
    sum_abs_bondSecondDiff_le h.odd hD hθ V h.top href dir top
      (j := j) (Finset.mem_range.mp hj) (Bj := bondsOver S {z} (j+1))
      fun _ hc => mem_innerBonds_cellBall_of_mem_bondsOver h.odd S z (Finset.mem_range.mp hj) hc
  rw [← Finset.sum_mul, ← Finset.mul_sum] at fits
  have hmain : 0 ≤ bondMainConst F.blockSide := by
    have := ComplexCells.hullFactor_nonneg F.blockSide
    unfold bondMainConst levelSecondConst CellBounds.secondDiffConst LinearLevels.topErrorCold; positivity
  have geo := sum_scaleAt_le_two h.two
  have sum := fits.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left geo (mul_pos h.hCb h.s0).le)
    (mul_nonneg hmain (mul_nonneg dir.B₁_nonneg dir.B₂_nonneg)))
  unfold cellSecondDiffError; refine (add_le_add P (mul_le_mul_of_nonneg_left sum ha)).trans_eq ?_
  unfold cellSecondDiffConst; ring
end YangMills.Construction.SecondDifferences

namespace YangMills.Construction
open scoped Matrix.Norms.L2Operator
section
namespace TopAverageBound
open BlockAverages LevelRecursion ComplexLevels HullBounds ComplexRemainders SmallMultiples LowerLevelTerms
  TopLevelTerms BondSecondDifference RealChartTerms BlockLines RealDirections ComplexDifferences Filter Topology
private theorem rpow_mul_le_weightedScaleNorm_top {D : Finset F.Cell} (p : F.Site 0) (θ : ℝ) {P : ℕ} (hP : 1 ≤ P)
    (f : F.Site (F.depth + 1) → Fin 4 → ℝ) {b : F.Site (F.depth + 1) × Fin 4} (hb : b ∈ innerBonds D (F.depth + 1)) :
    ((F.blockSide : ℝ) ^ F.top) ^ θ * f b.1 b.2 ≤ weightedScaleNorm D p (-θ) P (F.depth + 1) f := by
  have h := ComplexCells.abs_le_finsetLpNorm hP (s := innerBonds D (F.depth + 1))
    (fun b => scaleWeight p (-θ) (F.depth + 1) b.1 * f b.1 b.2) hb
  conv_lhs at h => rw [scaleWeight, WeightAverageCommutator.scaleRadius_top, neg_neg]
  exact (le_abs_self _).trans h
private theorem velocity_le_of_linear_bound {f : ℝ → ℍ[ℝ]} {q : ℍ[ℝ]} (hq : HasDerivAt f q 0)
    (w ν : ℍ[ℝ]) {Nθ B ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hY : ∀ ε, 0 < ε → ε < ε₀ → Nθ * ‖f ε * w - f 0 * w - ε • ν‖ ≤ ε * B) : Nθ * ‖q * w - ν‖ ≤ B := by
  let g (τ : ℝ) := f τ * w - τ • ν
  have hg : HasDerivAt g (q * w - ν) 0 := by
    have hν : HasDerivAt (fun τ : ℝ => τ • ν) ν 0 := by
      simpa only [one_smul] using HasDerivAt.smul_const (hasDerivAt_id' (0 : ℝ)) ν
    exact HasDerivAt.sub (HasDerivAt.mul_const hq w) hν
  refine le_of_tendsto (hg.tendsto_slope_zero_right.norm.const_mul Nθ) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have e : g (0 + ε) - g 0 = f ε * w - f 0 * w - ε • ν := by
    simp only [g, zero_add, zero_smul, sub_zero, sub_right_comm]
  rw [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε.1, ← mul_assoc, mul_comm Nθ, mul_assoc]
  exact (inv_mul_le_iff₀ hε.1).2 (hY ε hε.1 hε.2)
end TopAverageBound
open TopAverageBound LinearLevels BlockAverages LevelRecursion ComplexLevels HullBounds ComplexRemainders SmallMultiples
  LowerLevelTerms TopLevelTerms BondSecondDifference RealChartTerms BlockLines RealDirections ComplexDifferences in
theorem BlockAverages.topAverageInDecayWeight_of_referenceBounds (hb : referenceBoundsStatement) :
    topAverageInDecayWeightStatement := by
  intro del hdel hdel8; obtain ⟨Cb, hCb, L₀, hB⟩ := SecondDifferences.exists_coldTopHyp hb hdel
  refine ⟨12 * Real.exp del, by positivity, L₀, fun L hodd hL => ?_⟩
  obtain ⟨c, hc, hctx⟩ := hB L hodd hL
  have hvN : 0 ≤ topErrorCold L := by
    have := ComplexCells.hullFactor_nonneg L
    unfold topErrorCold; positivity
  refine ⟨c, Cb * (Real.exp del * topErrorCold L + 12 * Real.exp del), hc, by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs0 hsc hcold A θ' p y0 hθ0 hθ8 b hbS
  have h := hctx F m S hFL hamb hm hreg s V hs0 hsc hcold
  have hodd' := h.odd; have h2 := h.two
  let R := referenceFieldChain S V; have hV : R F.top = V := h.top
  set z := enclosingCell b.1 with hzd
  have hz : z ∈ S := CoordinateSeminorms.enclosingCell_mem hodd' (Finset.mem_product.1 (Finset.mem_filter.1 hbS).1).1
  have hbD : b ∈ innerBonds (cellBall S z 1) (F.depth + 1) := mem_innerBonds_cellBall_of_mem_bondsOver hodd' S z le_rfl
      (CoordinateSeminorms.mem_bondsOver.2 ⟨hbS, by simp [hzd]⟩)
  have ref := h.near z hz; obtain ⟨cball, hcball0, hcb⟩ := h.ball
  set φ : F.Cell → ℝ := fun y => -del * (cellSupDist y y0 : ℝ) with hφd
  have hφ (y y') : |φ y - φ y'| ≤ del * cellSupDist y y' := ComplexFamilies.abs_neg_mul_cellSupDist_sub_le del hdel.le y0 y y'
  have hw : classWeight F φ θ' p = decayWeights F del θ' p y0 := rfl
  have nm := hw ▸ pairWeightedNorms_of_classWeight hodd' hz hdel.le hφ p R (zeroChart F) A (θ := θ')
  set wi := invertedWeights (decayWeights F del θ' p y0) with hwi
  set nr := localNorm S R A wi z with hnr; have hnr0 : 0 ≤ nr := Real.sqrt_nonneg _
  set Nθ := ((F.blockSide : ℝ) ^ F.top) ^ θ' with hNθ
  have hNθ0 : 0 < Nθ := Real.rpow_pos_of_pos (by positivity) _
  set Ba := Real.exp del * (Real.exp (φ z) * Nθ) * nr with hBa; have hBa0 : 0 ≤ Ba := by positivity
  have hθ'' : |θ'| ≤ 1 / 8 := by rwa [abs_of_nonneg hθ0]
  have hϑ : |(-θ')| ≤ 1 / 8 := by rwa [abs_neg]
  -- Keep the dependence on the anchor through the velocity estimate.
  let n := Real.exp (φ z) * nr; set ν := linearPart R A F.top b.1 b.2 with hν
  have hνb : Nθ * ‖ν‖ ≤ 12 * Ba := by
    have h1 := BlockAverages.FirstVariation.weightedScaleNorm_linearPart_top_of_blockSide hodd' h2 (R := R) A (card_cellBall_one_le S z) p hϑ hBa0
      nm.2.fine_le nm.2.coarse_le
    have h3 := rpow_mul_le_weightedScaleNorm_top (D := cellBall S z 1) p θ' (P := 2) (by norm_num)
      (fun y d => ‖linearPart R A (F.depth + 1) y d‖) hbD
    exact h3.trans h1
  have hνz : ‖ν‖ ≤ 12 * Real.exp del * n := le_of_mul_le_mul_left (hνb.trans_eq (by unfold Ba n; ring)) hNθ0
  refine ⟨hνz, fun q hq => ?_⟩
  set w := polarUnit (_root_.YangMills.Construction.BlockAverages.contourAverage (R F.depth) b) with hwd
  have hvel : Nθ * ‖q * ((w⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ν‖ ≤ Cb * s * (Ba * topErrorCold F.blockSide) := by
    obtain ⟨M, ε₀, hε₀, hscaled⟩ := smallDirectionTriple_scaledChart (Ba := Ba) (R := R)
      hodd' h2 S z rfl hθ'' hCb hs0 h.small ref (hcb z hz) nm hcball0
    refine velocity_le_of_linear_bound hq (↑(w⁻¹) : ℍ[ℝ]) ν hε₀ fun ε hε hεl => ?_
    obtain ⟨-, top⟩ := hscaled ε hε hεl
    have herr := (rpow_mul_le_weightedScaleNorm_top (D := cellBall S z 1) p θ' (P := 2) (by norm_num)
      (topLinearError R (scaledChart A ε)) hbD).trans top.lin₂
    rw [BlockAverages.chartMove_zero, BlockAverages.FirstVariation.gaugedBondAverage_zeroChart hodd']
    simp only [topLinearError, linearPart_scaledChart] at herr
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hNθ0.le).trans (herr.trans_eq (by ring))
  set μ := referenceDefect R F.depth b with hμ
  have hqw : ‖q * ((w⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ν‖ ≤ Cb * s * (Real.exp del * n * topErrorCold F.blockSide) :=
    le_of_mul_le_mul_left (hvel.trans_eq (by unfold Ba n; ring)) hNθ0
  have hVb : V b.1 b.2 = μ * w := by simp only [hμ, referenceDefect, hwd, inv_mul_cancel_right]; rw [← hV]
  have hμ1 : ‖((μ⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ Cb * s :=
    le_of_eq_of_le (norm_coe_inv_sub_one _) (ref.defect_top b hbD)
  have htransport : ‖q * (((V b.1 b.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ν‖ ≤
      ‖q * ((w⁻¹ : UnitQuaternion) : ℍ[ℝ]) - ν‖ + ‖ν‖ * (Cb * s) := by
    rw [hVb, mul_inv_rev]; change ‖q * ((↑(w⁻¹) : ℍ[ℝ]) * ↑(μ⁻¹)) - ν‖ ≤ _
    calc _ = ‖(q * (↑(w⁻¹) : ℍ[ℝ]) - ν) * (↑(μ⁻¹) : ℍ[ℝ]) + ν * ((↑(μ⁻¹) : ℍ[ℝ]) - 1)‖ := by
          congr 1
          noncomm_ring
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_mul, norm_coe_unitQuaternion, mul_one, norm_mul]; gcongr)
  rw [hFL] at hqw
  exact htransport.trans ((add_le_add hqw (mul_le_mul_of_nonneg_right hνz (by positivity))).trans_eq (by
    change _ = Cb * (Real.exp del * topErrorCold L + 12 * Real.exp del) * s * n
    ring))
end

open BlockAverages BlockLines SmallMultiples ComplexDifferences ComplexLevels RealChartTerms
  CellSources LevelRecursion

/-- Centre the weight at the bond. Below the top its radius is at most a
single block fraction of the cell side. -/
theorem BlockAverages.weightedLevelGapsStatement_holds
    (hB : referenceBoundsStatement) : weightedLevelGapsStatement := by
  intro θ δ hθ hθ8 hδ hδ8; obtain ⟨C, L₀, hC, hcxt⟩ := CellContexts.cellHypotheses_of_referenceBounds hB
  refine ⟨24 * Real.exp δ, by positivity, max L₀ 5, fun L ho hL => ?_⟩
  obtain ⟨c, y, hc, hy, hctx⟩ := hcxt L ho (by omega) (by omega)
  refine ⟨min c (min (y / (26 * C)) (y / 2)), by positivity, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold U β hβ hβc hU j hj b hb
  have hodd : Odd F.blockSide := hFL.symm ▸ ho; have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hside := hodd.pos; let R := referenceFieldChain S V
  let z := enclosingCell b.1; let p := baseSite b.1
  have hz : z ∈ S := CoordinateSeminorms.enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1
  have hbD := mem_innerBonds_cellBall_of_mem_bondsOver hodd S z hj.le
      (CoordinateSeminorms.mem_bondsOver.2 ⟨hb, by simp [z]⟩)
  have hcy : 26 * C * s ≤ y := (le_div_iff₀' (by positivity)).1 (hsc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ctx := hctx F m S hFL hamb hm hreg s V hs (le_of_le_min_left hsc) hcold z y hcy le_rfl
  have hCs := ctx.const_mul_scale_le; have hle := ctx.small.le_bound
  have balls (X : ChainChart F) (hx : localNorm S R X (constOneWeights F) z ≤ y) :
      DeviationBall R (cellBall S z 1) (realChart X) (8 * y) := by
    have h := sourceBounds_realChart hodd hx
    exact deviationBall_of_finsetLpNorm_le (ctx.level_le (realChart X)) h.base_le h.upper_le (by linarith)
  have b₀ := balls (zeroChart F) (by rw [CoordinateSeminorms.localNorm_zeroChart]; exact hy.le)
  have b₁ := balls U ((CoordinateSeminorms.localNorm_le_twice_supWeightedNorm S R U hδ.le hδ8 z).trans
    (by linarith only [WeightedChartBound.sup_le hU, hβc.trans ((min_le_right _ _).trans (min_le_right _ _))]))
  let φ : F.Cell → ℝ := fun x => -δ * (cellSupDist x z : ℝ)
  have hφ (x x') : |φ x - φ x'| ≤ δ * cellSupDist x x' := ComplexFamilies.abs_neg_mul_cellSupDist_sub_le δ hδ.le z x x'
  have nm := pairWeightedNorms_of_classWeight hodd hz hδ.le hφ p R U (zeroChart F) (θ := θ)
  rw [show classWeight F φ θ p = decayWeights F δ θ p z from rfl,
    show φ z = 0 by simp [φ, BlockLines.cellSupDist_self], Real.exp_zero, one_mul] at nm
  obtain ⟨hspread, _, hsm, _, _⟩ := ctx.small.hull_bounds hCs le_rfl
  have diff := weightedScaleNorm_deviationFirstDiff_le hodd (by omega) (card_cellBall_one_le S z) p
    (show |θ| ≤ 1/8 by rwa [abs_of_pos hθ]) hC hs ctx.near b₀ b₁ (by positivity) (by linarith)
    hspread hsm (ctx.small.diffFactors hCs le_rfl).1 (DirectionBounds.source nm.1) j hj
  have hpt := ComplexDifferences.le_of_finsetLpNorm_le (by decide : 1 ≤ 4) diff hbD
  simp only [ComplexCells.deviationFirstDiff, levelDeviation_zeroChart hodd, sub_zero] at hpt
  have hscale : scaleWeight p θ j b.1 = ((F.blockSide : ℝ) ^ j) ^ (-θ) := by
    have hd : baseDistance b.1 p = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ => by simp [p])
    rw [scaleWeight, scaleRadius, hd, Nat.cast_zero,
      max_eq_left (by positivity), min_eq_right (pow_le_pow_right₀ hL1 hj.le)]
  rw [norm_levelDeviation_realChart, hscale, Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity)] at hpt
  have hlocal := (CoordinateSeminorms.localNorm_le_weightedNorm S R U (decayWeights F δ θ p z) z).trans
    (hU p z θ (Or.inl rfl))
  have hratio : ((F.blockSide : ℝ) ^ j) / ((F.blockSide : ℝ) ^ F.top) ≤ 1 / (F.blockSide : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ]; exact pow_le_pow_right₀ hL1 hj
  refine hpt.trans ?_
  calc
    _ = 24 * Real.exp δ * localNorm S R U (decayWeights F δ θ p z) z *
        (((F.blockSide : ℝ) ^ j) / ((F.blockSide : ℝ) ^ F.top)) ^ θ := by
      rw [Real.div_rpow (by positivity) (by positivity)]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hlocal (by positivity))
      (Real.rpow_le_rpow (by positivity) hratio hθ.le) (by positivity) (by positivity)
end YangMills.Construction
end
