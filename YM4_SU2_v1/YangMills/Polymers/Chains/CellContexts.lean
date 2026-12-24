import YangMills.Polymers.Chains.RealPointsOfAComplexFamily
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.CellBounds
open scoped Matrix.Norms.L2Operator
open YangMills.Construction
open YangMills.Construction.BlockAverages YangMills.Construction.ComplexDifferences YangMills.Construction.ComplexCells YangMills.Construction.CellSources YangMills.Construction.ComplexLevels YangMills.Construction.ComplexRemainders YangMills.Construction.HullBounds YangMills.Construction.LevelRecursion YangMills.Construction.ComplexPlaquettes YangMills.Construction.PlaquettesNearCell YangMills.Construction.ComplexifiedQuaternions
def cellSecondDiffConst (Hf K a : ℝ) : ℝ :=
  129 ^ 2 + 64 * 128 ^ 2 + |a| * (16512 + (Hf * secondDiffConst Hf K + 64 * K * (Hf * 24) ^ 2) / 2 +
    2 * (Hf * 24) + 4 * (3 * (Hf * secondDiffConst Hf K) + 128 * K * (Hf * 24) ^ 2)) +
     (3 * (Hf * secondDiffConst Hf K) + 128 * K * (Hf * 24) ^ 2)
theorem cellSecondDiff_le_const {u₁ u₂ A₁ A₂ C₁ C₂ Hf K a B₁ B₂ Y Ts Ys : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hHf : 0 ≤ Hf) (hK : 0 ≤ K)
    (hY0 : 0 ≤ Y) (hY : Y ≤ 1) (hTs0 : 0 ≤ Ts) (hTs : Ts ≤ 1) (hYs0 : 0 ≤ Ys) (hYs : Ys ≤ 1)
    (h₁ : u₁ ≤ B₁ ∧ A₁ ≤ B₁ ∧ C₁ ≤ B₁) (h₂ : u₂ ≤ B₂ ∧ A₂ ≤ B₂ ∧ C₂ ≤ B₂) :
    let T₁ := 24 * B₁; let T₂ := 24 * B₂
    let T₁₂ := secondDiffConst Hf K * (B₁ * B₂)
    (C₁ + Ts * (128 * u₁)) * (C₂ + Ts * (128 * u₂)) + 64 * ((128 * u₁) * (128 * u₂)) * Ys +
        |a| * ((16512 * (A₁ * A₂) + (Hf * T₁₂ + 64 * K * ((Hf * T₁) * (Hf * T₂))) / 2 * Y ^ 2 +
            Hf * T₁ * (A₂ * Y) + Hf * T₂ * (A₁ * Y)) +
          4 * (3 * (Hf * T₁₂) + 128 * K * ((Hf * T₁) * (Hf * T₂)))) ≤
      cellSecondDiffConst Hf K a * (B₁ * B₂) := by
  intro T₁ T₂ T₁₂; obtain ⟨bu₁, ba₁, bc₁⟩ := h₁; obtain ⟨bu₂, ba₂, bc₂⟩ := h₂
  have hp₁ := hu₁.trans bu₁; have hp₂ := hu₂.trans bu₂
  have hd : 0 ≤ secondDiffConst Hf K := by unfold secondDiffConst; positivity
  calc
    _ ≤ (B₁ + 1 * (128 * B₁)) * (B₂ + 1 * (128 * B₂)) + 64 * ((128 * B₁) * (128 * B₂)) * 1 +
        |a| * ((16512 * (B₁ * B₂) + (Hf * T₁₂ + 64 * K * ((Hf * T₁) * (Hf * T₂))) / 2 * 1 ^ 2 +
          Hf * T₁ * (B₂ * 1) + Hf * T₂ * (B₁ * 1)) +
          4 * (3 * (Hf * T₁₂) + 128 * K * ((Hf * T₁) * (Hf * T₂)))) := by gcongr
    _ ≤ _ := by
      unfold cellSecondDiffConst; rw [add_mul _ _ (B₁ * B₂)]
      refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity); unfold T₁ T₂ T₁₂; ring
-- Main
def lowerBondSize (R : F.FieldChain) (W₀ W₁ W₂ : ComplexChainChart F) (x : Σ m : ℕ, F.Site (m + 1) × Fin 4) : ℝ :=
  ‖ComplexBondTerms.lowerGap R W₀ x‖ + ‖ComplexBondTerms.lowerGap R W₁ x‖ + ‖ComplexBondTerms.lowerGap R W₂ x‖
theorem sum_norm_complexBondTerm_second_diff_le {R : F.FieldChain} {D : Finset F.Cell}
    {W₀ W₁ W₂ W₃ : ComplexChainChart F} {C₀ s η : ℝ}
    (h : FourDeviationBalls R D W₀ W₁ W₂ W₃ C₀ s η) (hodd : Odd F.blockSide) (V : F.GaugeField F.top) {θ : ℝ}
    (p : F.Site 0) {T₁ T₂ T₁₂ : ℝ} (hT₁0 : 0 ≤ T₁) (hT₂0 : 0 ≤ T₂) (hT₁₂0 : 0 ≤ T₁₂)
    (bounds : HullEstimates D R W₀ W₁ W₂ W₃ p θ (hullFactor F.blockSide * T₁)
      (hullFactor F.blockSide * T₂) (hullFactor F.blockSide * T₁₂))
    (par : SourceParallelogram W₀ W₁ W₂ W₃) :
    let A₁ := finsetLpNorm 2 (lowerBonds D) (fun x => lowerScaleWeight p θ x * ‖upperSource W₁ x - upperSource W₀ x‖)
    let A₂ := finsetLpNorm 2 (lowerBonds D) (fun x => lowerScaleWeight p (-θ) x * ‖upperSource W₂ x - upperSource W₀ x‖)
    let Y := finsetLpNorm 2 (lowerBonds D) (lowerBondSize R W₀ W₁ W₂)
    ∑ x ∈ lowerBonds D, ‖complexBondTerm R W₃ V x.1 x.2 - complexBondTerm R W₁ V x.1 x.2 -
        complexBondTerm R W₂ V x.1 x.2 + complexBondTerm R W₀ V x.1 x.2‖ ≤
      16512 * (A₁ * A₂) + (hullFactor F.blockSide * T₁₂ + 64 * (200000 * (F.blockSide : ℝ) ^ 2) *
            (hullFactor F.blockSide * T₁ * (hullFactor F.blockSide * T₂))) / 2 * Y ^ 2 +
        hullFactor F.blockSide * T₁ * (A₂ * Y) + hullFactor F.blockSide * T₂ * (A₁ * Y) := by
  intro A₁ A₂ Y; let a₁ x := ‖upperSource W₁ x - upperSource W₀ x‖
  let a₂ x := ‖upperSource W₂ x - upperSource W₀ x‖; let yy := lowerBondSize R W₀ W₁ W₂
  have hF0 := hullFactor_nonneg F.blockSide
  set K₁ := hullFactor F.blockSide * T₁ with hK₁
  set K₂ := hullFactor F.blockSide * T₂ with hK₂
  have hK₁0 : 0 ≤ K₁ := mul_nonneg hF0 hT₁0; have hK₂0 : 0 ≤ K₂ := mul_nonneg hF0 hT₂0
  set dm := hullFactor F.blockSide * T₁₂ + 64 * (200000 * (F.blockSide : ℝ) ^ 2) * (K₁ * K₂) with hdm
  set v : (Σ m : ℕ, F.Site (m + 1) × Fin 4) → ℝ := fun x => scaleWeight p θ (x.1 + 1) x.2.1 with hv
  set v' : (Σ m : ℕ, F.Site (m + 1) × Fin 4) → ℝ := fun x => scaleWeight p (-θ) (x.1 + 1) x.2.1 with hv'
  have hpt (x) (hx : x ∈ lowerBonds D) : ‖complexBondTerm R W₃ V x.1 x.2 - complexBondTerm R W₁ V x.1 x.2 -
    complexBondTerm R W₂ V x.1 x.2 + complexBondTerm R W₀ V x.1 x.2‖ ≤ 16512 * ((v x * a₁ x) * (v' x * a₂ x)) +
    dm / 2 * yy x ^ 2 + K₁ * ((v' x * a₂ x) * yy x) + K₂ * ((v x * a₁ x) * yy x) := by
    obtain ⟨hxn, hxb⟩ := mem_lowerBonds hx
    have hm' : x.1 < F.top := by omega
    have hvv : v x * v' x = 1 := scaleWeight_mul_scaleWeight_neg hodd p θ (x.1 + 1) x.2.1
    have hvp : 0 < v x := scaleWeight_pos hodd p θ _ _
    have hvp' : 0 < v' x := scaleWeight_pos hodd p (-θ) _ _
    obtain ⟨q1, q2, q3, hnn⟩ := bounds x.1 hm' x.2 hxb
    set n₁ := bondHullSum x.2 (deviationFirstDiff R W₀ W₁ x.1) with hn₁
    set n₂ := bondHullSum x.2 (deviationFirstDiff R W₀ W₂ x.1) with hn₂
    set hh := bondHullSum x.2 (deviationSecondDiff R W₀ W₁ W₂ W₃ x.1) with hhh
    change v x * n₁ ≤ K₁ at q1; change v' x * n₂ ≤ K₂ at q2
    have hdmx : hh + 64 * (200000 * (F.blockSide : ℝ) ^ 2) * n₁ * n₂ ≤ dm := by
      rw [mul_assoc (64 * (200000 * (F.blockSide : ℝ) ^ 2))]
      exact add_le_add q3 (mul_le_mul_of_nonneg_left hnn (by positivity))
    refine (ComplexBondTerms.norm_complexBondTerm_second_diff_le hodd hxn R W₀ W₁ W₂ W₃ V
      (h.at_bond hodd hm' hxb) hdmx).trans ?_
    let E W := unitExp (upperSource W x)
    change 2 * ‖E W₃ - E W₁ - E W₂ + E W₀‖ + dm / 2 * yy x ^ 2 +
      (n₁ * ‖E W₂ - E W₀‖ + n₂ * ‖E W₁ - E W₀‖) * (yy x / 2) ≤ _
    obtain ⟨he₁x, he₂x, hddx⟩ := norm_unitExp_parallelogram_le (par.upper x)
      (h.ball₀.upper_le x hx) (h.ball₁.upper_le x hx) (h.ball₂.upper_le x hx)
    have hy0 : 0 ≤ yy x := by unfold yy lowerBondSize; positivity
    have cross {w w' n e K a : ℝ} (hw : w * w' = 1) (hn : w * n ≤ K) (ha : e ≤ 2 * a)
        (hp : 0 ≤ w') (he : 0 ≤ e) (hK : 0 ≤ K) : n * e ≤ 2 * K * (w' * a) := by
      have h := mul_le_mul hn (mul_le_mul_of_nonneg_left ha hp) (mul_nonneg hp he) hK
      rw [mul_mul_mul_comm, hw, one_mul] at h; exact h.trans_eq (by ring)
    have h₁ := cross hvv q1 he₂x hvp'.le (norm_nonneg _) hK₁0
    have h₂ := cross ((mul_comm _ _).trans hvv) q2 he₁x hvp.le (norm_nonneg _) hK₂0
    rw [mul_mul_mul_comm (v x) (a₁ x), hvv, one_mul]
    linarith only [hddx, mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) hy0]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := sum_mul_le_finsetLpNorm_two_mul (lowerBonds D) (fun x => v x * a₁ x) (fun x => v' x * a₂ x)
  have s2 := sum_mul_le_finsetLpNorm_two_mul (lowerBonds D) (fun x => v' x * a₂ x) yy
  have s3 := sum_mul_le_finsetLpNorm_two_mul (lowerBonds D) (fun x => v x * a₁ x) yy
  have s4 := sum_sq_eq_finsetLpNorm_two_sq (lowerBonds D) yy
  refine add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s1 (by norm_num))
    (mul_le_mul_of_nonneg_left s4.le (by positivity))) (mul_le_mul_of_nonneg_left s2 (by positivity)))
    (mul_le_mul_of_nonneg_left s3 (by positivity))
def baseSourceDiff (W W' : ComplexChainChart F) : F.Site 0 → Fin 4 → ComplexQuat := baseSource W' - baseSource W
def WeightedSourceBounds (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain) (p : F.Site 0) (θ : ℝ)
    (W W' : ComplexChainChart F) (B : ℝ) : Prop :=
  weightedScaleNorm (cellBall S z 1) p θ 4 0 (fun x i => ‖baseSource W' x i - baseSource W x i‖) ≤ B ∧
  finsetLpNorm 2 (lowerBonds (cellBall S z 1)) (fun x => lowerScaleWeight p θ x * ‖upperSource W' x - upperSource W x‖) ≤ B ∧
  finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => scaleWeight p θ 0 q.1 * ‖covariantCurl (R 0) q (baseSourceDiff W W')‖) ≤ B
theorem WeightedSourceBounds.source {S : Finset F.Cell} {z : F.Cell} {R : F.FieldChain} {p : F.Site 0}
    {θ : ℝ} {W W' : ComplexChainChart F} {B : ℝ} (h : WeightedSourceBounds S z R p θ W W' B) :
    SourceDifferenceBounds (cellBall S z 1) p θ W W' B :=
  ⟨h.1, fun _ hm => (finsetLpNorm_level_le_lowerBonds (D := cellBall S z 1) hm
    (fun x => lowerScaleWeight p θ x * ‖upperSource W' x - upperSource W x‖)).trans h.2.1⟩

theorem baseSource_add_diff (W W' : ComplexChainChart F) : baseSource W + baseSourceDiff W W' = baseSource W' := by
  unfold baseSourceDiff; abel

theorem baseSource_corner {W₀ W₁ W₂ W₃ : ComplexChainChart F} (par : SourceParallelogram W₀ W₁ W₂ W₃) :
    baseSource W₀ + baseSourceDiff W₀ W₁ + baseSourceDiff W₀ W₂ = baseSource W₃ := by
  funext x i; simp only [Pi.add_apply, baseSourceDiff, Pi.sub_apply, par.base x i]; abel

def CellOutputs (a : ℝ) (S : Finset F.Cell) (R : F.FieldChain) (V : F.GaugeField F.top)
    (z : F.Cell) (W₀ W₁ W₂ W₃ : ComplexChainChart F) (M : ℝ) : Prop := ‖complexCellTerms a S R W₃ V z -
    complexCellTerms a S R W₁ V z - complexCellTerms a S R W₂ V z + complexCellTerms a S R W₀ V z‖ ≤ M ∧
    ∀ b ∈ bondsOver S {z} F.top, ‖topBondGaugedAverage R W₃ b - topBondGaugedAverage R W₁ b -
    topBondGaugedAverage R W₂ b + topBondGaugedAverage R W₀ b‖ ≤ M

end YangMills.Construction.CellBounds
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.CellNormBounds
open BlockAverages BlockLines ComplexLevels ComplexCells ComplexDifferences CellSources CellBounds LevelRecursion
  ComplexPlaquettes PlaquettesNearCell HullBounds ComplexifiedQuaternions
theorem le_localNorm_of_sq {S : Finset F.Cell} {R : F.FieldChain} {U : ChainChart F} {w : F.SiteWeights} {z : F.Cell}
    {x : ℝ} (h : x ^ 2 ≤ localNormSq S (cellBall S z 3) R U w) : x ≤ localNorm S R U w z := Real.le_sqrt_of_sq_le h
theorem finsetLpNorm_fine_le_localNorm_of_subset (B : Finset (F.Site 0 × Fin 4)) (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain)
    (U : ChainChart F) (w : F.SiteWeights) (hB : B ⊆ bondsOver S (cellBall S z 3) 0) :
    finsetLpNorm 4 (B) (fun b => w 0 b.1 * ‖U.fine b.1 b.2‖) ≤ localNorm S R U w z := by
  refine le_localNorm_of_sq ?_; rw [finsetLpNorm_four_eq_sqrt_sqrt, Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => by positivity))).trans
    (BlockAverages.ChartNorms.sqrt_sum_pow_four_le_localNormSq S _ R U w)
theorem finsetLpNorm_coarse_le_localNorm_of_subset (B : Finset F.Cell) (S : Finset F.Cell) (z : F.Cell)
    (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
    (hB : ∀ j, innerBonds B j ⊆ bondsOver S (cellBall S z 3) j) : finsetLpNorm 2 (lowerBonds B)
      (fun x => w (x.1 + 1) x.2.1 * ‖U.coarse x.1 x.2.1 x.2.2‖) ≤ localNorm S R U w z := by
  refine le_localNorm_of_sq ?_; rw [← sum_sq_eq_finsetLpNorm_two_sq, lowerBonds, Finset.sum_sigma]
  refine le_trans ?_ (BlockAverages.ChartNorms.sum_coarse_sq_le_localNormSq S (cellBall S z 3) R U w)
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (hB (j + 1)) fun _ _ _ => by positivity
theorem finsetLpNorm_coarse_atLevel_le_localNorm (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell)
    (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) {m : ℕ} (hm : m + 1 < F.top) :
    finsetLpNorm 2 (innerBonds (cellBall S z 1) (m + 1))
      (fun b => w (m + 1) b.1 * ‖U.coarse m b.1 b.2‖) ≤ localNorm S R U w z :=
  (finsetLpNorm_level_le_lowerBonds (D := cellBall S z 1) hm
    (fun x => w (x.1 + 1) x.2.1 * ‖U.coarse x.1 x.2.1 x.2.2‖)).trans
      (finsetLpNorm_coarse_le_localNorm_of_subset _ S z R U w
        (fun j _ hb => mem_bondsOver_of_mem_innerBonds_cellBall hL S z j hb))
theorem finsetLpNorm_curl_le_localNorm_of_dist_le_three (hL : Odd F.blockSide) (S : Finset F.Cell) (Y z : F.Cell) (hz : cellSupDist Y z ≤ 3)
    (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) :
    finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => w 0 q.1 * ‖linearizedCurl (R 0) U.fine q‖) ≤
      localNorm S R U w Y := by
  refine le_localNorm_of_sq ?_; rw [← sum_sq_eq_finsetLpNorm_two_sq]
  refine le_trans ?_ (BlockAverages.ChartNorms.sum_curl_sq_le_localNormSq S (cellBall S Y 3) R U w)
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
  obtain ⟨hqS, hc⟩ := Finset.mem_filter.1 hq; have hcz : enclosingCell q.1 = z := Finset.mem_singleton.1 hc
  refine Finset.mem_filter.2 ⟨hqS, ?_⟩; rw [hcz]
  have hzS : z ∈ S := hcz ▸ BlockLines.enclosingCell_mem hL ((Finset.mem_product.1 (Finset.mem_filter.1 hqS).1).1)
  exact Finset.mem_filter.2 ⟨hzS, hz⟩
theorem finsetLpNorm_fine_le_localNorm (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain)
    (U : ChainChart F) (w : F.SiteWeights) :
    finsetLpNorm 4 (innerBonds (cellBall S z 1) 0) (fun b => w 0 b.1 * ‖U.fine b.1 b.2‖) ≤ localNorm S R U w z :=
  finsetLpNorm_fine_le_localNorm_of_subset _ S z R U w (fun _ hb => mem_bondsOver_of_mem_innerBonds_cellBall hL S z 0 hb)
-- Near
structure SourceBounds (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (B₀ : ℝ) :
    Prop where
  base_le : finsetLpNorm 4 (innerBonds (cellBall S z 1) 0) (fun b => ‖baseSource W b.1 b.2‖) ≤ B₀
  upper_le : finsetLpNorm 2 (lowerBonds (cellBall S z 1)) (fun x => ‖upperSource W x‖) ≤ B₀
  curl_le : finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => ‖covariantCurl (R 0) q (baseSource W)‖) ≤ B₀
theorem weightedScaleNorm_zero_baseSourceDiff_le {D : Finset F.Cell} (p : F.Site 0) {W W' : ComplexChainChart F}
    {B₀ : ℝ} (h : finsetLpNorm 4 (innerBonds D 0) (fun b => ‖baseSource W b.1 b.2‖) ≤ B₀)
    (h' : finsetLpNorm 4 (innerBonds D 0) (fun b => ‖baseSource W' b.1 b.2‖) ≤ B₀) :
    weightedScaleNorm D p 0 4 0 (fun x i => ‖baseSourceDiff W W' x i‖) ≤ 2 * B₀ := by
  rw [weightedScaleNorm_zero_weight]
  have h1 := finsetLpNorm_add_le (P := 4) (by norm_num) (innerBonds D 0) (fun b => ‖baseSource W' b.1 b.2‖)
    (fun b => ‖baseSource W b.1 b.2‖)
  refine le_trans (finsetLpNorm_le_of_le (by norm_num) (fun _ _ => norm_nonneg _) fun b _ => ?_)
    (h1.trans (by linarith))
  exact norm_sub_le _ _
theorem finsetLpNorm_plaquetteSourceNorm_le_bonds (hodd : Odd F.blockSide)
    {S : Finset F.Cell} {z : F.Cell} (p : F.Site 0) (P : ℕ) (hP : 1 ≤ P) (e : F.Site 0 → Fin 4 → ComplexQuat) :
    finsetLpNorm P (plaquettesOver S {z} 0) (fun q => plaquetteSourceNorm q e) ≤
      128 * finsetLpNorm P (innerBonds (cellBall S z 1) 0) (fun b => ‖e b.1 b.2‖) := by
  have h := finsetLpNorm_plaquetteSourceNorm_le (S := S) (z := z) hodd p (θ := 0) (by norm_num) P hP e
  rw [weightedScaleNorm_zero_weight] at h; simpa [scaleWeight] using h
-- Small
structure SmallParameter (L : ℕ) (y : ℝ) : Prop where
  pos : 0 < y
  le_bound : y ≤ 1 / 20000000
  count_le_radius : 48 * (48 * hullBondCount L + 1) * y ≤ hullBallRadius L
  scaled_count_le : 12 * (200000 * (L : ℝ) ^ 2) * (48 * hullBondCount L + 1) * y ≤ 1
  first_le : 4 * (8 + 24 * (200000 * (L : ℝ) ^ 2) * (16 * hullFactor L + 5)) * hullFactor L * y ≤ 1
  second_le : 4 * (72 + 24 * (200000 * (L : ℝ) ^ 2) * (48 * hullBondCount L + 1)) * hullFactor L * y ≤ 1
  scale_le : 2 * (200000 * (L : ℝ) ^ 2) * y ≤ 1
theorem SmallParameter.diffFactors {L : ℕ} {y C₀ s η : ℝ} (hy : SmallParameter L y) (hs : C₀ * s ≤ y) (hη : η ≤ 8 * y) :
    4 * firstDiffFactor L C₀ s η * hullFactor L ≤ 1 ∧ 4 * secondDiffFactor L C₀ s η * hullFactor L ≤ 1 := by
  have hK : 0 ≤ 200000 * (L : ℝ) ^ 2 := by positivity
  have hF := hullFactor_nonneg L
  have source := mul_le_mul_of_nonneg_right hη hF
  have spread := mul_le_mul_of_nonneg_left hs (mul_nonneg hK hF)
  constructor
  · unfold firstDiffFactor
    linarith only [source, spread, mul_le_mul_of_nonneg_left source (mul_nonneg hK hF), hy.first_le]
  · unfold secondDiffFactor
    linarith only [source, spread, hy.second_le,
      mul_le_mul_of_nonneg_left source (mul_nonneg hK (hullBondCount_nonneg L))]
theorem SmallParameter.hull_bounds {L : ℕ} {x y η : ℝ} (hy : SmallParameter L y) (hx : x ≤ y) (hη : η ≤ 8 * y) : x ≤
    1 / 64 ∧ 9 * η ≤ 1 ∧ 3 * (2 * (hullBondCount L * η) + x) < hullBallRadius L ∧ 24 * (6 * (hullBondCount L * η) +
    x) < hullBallRadius L ∧ 12 * (200000 * (L : ℝ) ^ 2) * (6 * (hullBondCount L * η) + x) ≤ 1 := by
  have hc := hullBondCount_nonneg L
  have hK : 0 ≤ 200000 * (L : ℝ) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_left hη hc
  refine ⟨by linarith only [hx, hy.le_bound], by linarith only [hη, hy.le_bound], ?_, ?_, ?_⟩
  · linarith only [hx, h, hy.count_le_radius, hy.pos, mul_nonneg hc hy.pos.le]
  · linarith only [hx, h, hy.count_le_radius, hy.pos, mul_nonneg hc hy.pos.le]
  · linarith only [hy.scaled_count_le, mul_le_mul_of_nonneg_left h hK, mul_le_mul_of_nonneg_left hx hK]
theorem SmallParameter.hull_lt {L : ℕ} {y : ℝ} (hy : SmallParameter L y) :
    3 * (hullBondCount L * (8 * y) + y) < hullBallRadius L := by
  linarith only [hy.count_le_radius, hy.pos, mul_nonneg (hullBondCount_nonneg L) hy.pos.le]
theorem SmallParameter.hull_scale_le {y : ℝ} (hy : SmallParameter F.blockSide y) (hodd : Odd F.blockSide) :
    8 * (F.blockSide : ℝ) * (hullBondCount F.blockSide * (8 * y)) ≤ 1 / 1024 :=
  eight_mul_le_of_lt_hullBallRadius hodd
    (by linarith only [hy.hull_lt, hy.pos, mul_nonneg (hullBondCount_nonneg F.blockSide) hy.pos.le])
theorem SmallParameter.chart_scale_le {L : ℕ} {y : ℝ} (hy : SmallParameter L y) (hL : 0 < L) :
    4 * (L : ℝ) * (8 * y) ≤ 1 / 1024 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hle : (L : ℝ) * y ≤ (L : ℝ) ^ 2 * y := mul_le_mul_of_nonneg_right (by nlinarith) hy.pos.le
  linarith only [hle, hy.scale_le, mul_nonneg (Nat.cast_nonneg L) hy.pos.le]
theorem lpNorm_lowerGap_le {D : Finset F.Cell} {R : F.FieldChain} {W : ComplexChainChart F} {y : ℝ}
    (h : DeviationBall R D W (8 * y))
    (hmis : finsetLpNorm 2 (lowerBonds D) (fun x => ‖ofUnit (referenceDefect R x.1 x.2) - 1‖) ≤ y) :
    finsetLpNorm 2 (lowerBonds D) (fun x => ‖ComplexBondTerms.lowerGap R W x‖) ≤ 3 * y := by
  have ht := lp_add_bound (by decide : 1 ≤ (2 : ℕ)) h.lpNorm_source_le hmis
  refine le_trans (finsetLpNorm_le_of_le (by decide) (fun _ _ => norm_nonneg _) ?_) (ht.trans (by linarith))
  intro x _; let E := levelSource W x.1 x.2.1 x.2.2
  let g := referenceDefect R x.1 x.2; change ‖E * ofUnit g - 1‖ ≤ ‖E - 1‖ + ‖ofUnit g - 1‖
  rw [show E * ofUnit g - 1 = (E - 1) * ofUnit g + (ofUnit g - 1) by noncomm_ring]
  exact norm_add_le_of_le (norm_mul_ofUnit _ _).le le_rfl
-- Main

/-- The same gap bound controls the absolute plaquette sum and all four corners of a second difference. -/
theorem plaquetteBounds_of_sources (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {z : F.Cell} {R : F.FieldChain} {C₀ s y : ℝ} (hy : SmallParameter F.blockSide y) (hCs0 : 0 < C₀ * s)
    (hCs : C₀ * s ≤ y) (hcurv : ∀ q ∈ plaquettesOver S {z} 0, ‖ofUnit (basePlaquetteHolonomy (R 0) q) -
    1‖ ≤ C₀ * s / ((F.blockSide : ℝ) ^ F.top) ^ 2) : ∀ {W : ComplexChainChart F}, SourceBounds S z R W y →
    finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => ‖plaquetteGap (R 0) q (baseSource W)‖) ≤ 38 * y := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hy0 : 0 < y := hy.pos
  have hy1 := hy.le_bound
  set Nn := (F.blockSide : ℝ) ^ F.top with hNn
  set σ₀ := C₀ * s / Nn ^ 2 with hσ₀
  have hσ0 : 0 < σ₀ := by positivity
  set Pz := plaquettesOver S {z} 0 with hPz
  have hcardP : (Pz.card : ℝ) ≤ 1296 * Nn ^ 4 := (CoordinateSeminorms.card_cell_plaquettes hodd S z).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hσ2 : finsetLpNorm 2 Pz (fun _ => σ₀) ≤ 36 * y := by
    have hcard : (Pz.card : ℝ) ≤ (36 * Nn ^ 2) ^ 2 := hcardP.trans_eq (by ring)
    refine (finsetLpNorm_le_of_card (by decide : 0 < 2) Pz (fun _ => σ₀) (T := 36 * Nn ^ 2)
      (by positivity) hσ0.le hcard (fun _ _ => (abs_of_nonneg hσ0.le).le)).trans ?_
    have e : 36 * Nn ^ 2 * σ₀ = 36 * (C₀ * s) := by
      rw [hσ₀, mul_assoc, ← mul_div_assoc, mul_comm (Nn ^ 2), mul_div_cancel_right₀ _ (by positivity : Nn ^ 2 ≠ 0)]
    rw [e]; linarith
  intro W h; let ξ := baseSource W
  have h1 : finsetLpNorm 4 Pz (fun q => plaquetteSourceNorm q ξ) ≤ 128 * y :=
    (finsetLpNorm_plaquetteSourceNorm_le_bonds (S := S) (z := z) hodd (0 : F.Site 0) 4 (by norm_num)
      ξ).trans (mul_le_mul_of_nonneg_left h.base_le (by norm_num))
  have h3 : finsetLpNorm 2 Pz (fun q => ‖covariantCurl (R 0) q ξ‖) ≤ y := h.curl_le
  have h4 (q) (hq : q ∈ Pz) : plaquetteSourceNorm q ξ ≤ 1 / 256 :=
    (le_abs_self _).trans ((abs_le_finsetLpNorm (P := 4) (by norm_num)
      (fun q => plaquetteSourceNorm q ξ) hq).trans (h1.trans (by linarith)))
  have hrem : finsetLpNorm 2 Pz (fun q => ‖plaquetteRemainder (R 0) q ξ‖) ≤ 2 * (128 * y) ^ 2 := by
    refine (finsetLpNorm_le_of_le (by norm_num) (fun _ _ => norm_nonneg _)
      (fun q hq => norm_plaquetteRemainder_le (R 0) q (h4 q hq))).trans ?_
    simp only [sq]
    exact lp_scale_bound (P := 2) (c := 2) (by norm_num) (by norm_num)
      ((finsetLpNorm_two_mul_le Pz _ _).trans (mul_self_le_mul_self (finsetLpNorm_nonneg _ _ _) h1))
  have hey' : ∀ q ∈ Pz, ‖plaquetteGap (R 0) q ξ‖ ≤
      σ₀ + ‖covariantCurl (R 0) q ξ‖ + ‖plaquetteRemainder (R 0) q ξ‖ := fun q hq => by
    rw [plaquetteGap_eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (hcurv q hq) (norm_mul_ofUnit _ _).le)) le_rfl)
  refine (finsetLpNorm_le_of_le (by norm_num) (fun _ _ => norm_nonneg _) hey').trans ?_
  refine (lp_add_bound (by norm_num) (lp_add_bound (by norm_num) hσ2 h3) hrem).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hy1 hy0.le, hy0]

structure CellHypotheses (S : Finset F.Cell) (z : F.Cell) (R : F.FieldChain) (C₀ s y : ℝ) : Prop where
  small : SmallParameter F.blockSide y
  const_pos : 0 < C₀
  scale_pos : 0 < s
  const_mul_scale_le : C₀ * s ≤ y
  near : ContoursNearUnit R (cellBall S z 1) C₀ s
  defect_le : finsetLpNorm 2 (lowerBonds (cellBall S z 1)) (fun x => ‖ofUnit (referenceDefect R x.1 x.2) - 1‖) ≤ y
  plaquette_le : ∀ q ∈ plaquettesOver S {z} 0,
    ‖ofUnit (basePlaquetteHolonomy (R 0) q) - 1‖ ≤ C₀ * s / ((F.blockSide : ℝ) ^ F.top) ^ 2
  level_le : ∀ W : ComplexChainChart F, levelDeviationEstimate (cellBall S z 1) R W (2 * y)
open ComplexRemainders in
theorem cellSecondDiff_of_sources (hodd : Odd F.blockSide)
    (h2 : 2 ≤ F.blockSide) (a : ℝ) {S : Finset F.Cell} {z : F.Cell}
    {R : F.FieldChain} (V : F.GaugeField F.top) {W₀ W₁ W₂ W₃ : ComplexChainChart F} {C₀ s y : ℝ}
    (par : SourceParallelogram W₀ W₁ W₂ W₃) (ctx : CellHypotheses S z R C₀ s y)
    (z₀ : SourceBounds S z R W₀ y) (z₁ : SourceBounds S z R W₁ y) (z₂ : SourceBounds S z R W₂ y)
    (z₃ : SourceBounds S z R W₃ y) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (p : F.Site 0)
    {B₁ B₂ : ℝ} (src₁ : WeightedSourceBounds S z R p θ W₀ W₁ B₁) (src₂ : WeightedSourceBounds S z R p (-θ) W₀ W₂ B₂) :
    CellOutputs a S R V z W₀ W₁ W₂ W₃ (cellSecondDiffConst (hullFactor F.blockSide) (200000 * (F.blockSide : ℝ) ^ 2) a * (B₁ * B₂)) := by
  obtain ⟨hy, hC, hs, hCs, hnear, hmis, hcurv, hcl⟩ := ctx
  have hy0 := hy.pos; have hy1 := hy.le_bound
  have hCs0 := mul_pos hC hs
  set K := 200000 * (F.blockSide : ℝ) ^ 2
  let D := cellBall S z 1
  have hball : ∀ {W : ComplexChainChart F}, SourceBounds S z R W y → DeviationBall R D W (8 * y) := fun {W} h =>
    deviationBall_of_finsetLpNorm_le (hcl W) h.base_le h.upper_le (by linarith)
  have b₀ := hball z₀; have b₁ := hball z₁
  have b₂ := hball z₂; have b₃ := hball z₃
  obtain ⟨hspread, hnine, hsm3, hballRadius, hscaled⟩ := hy.hull_bounds hCs le_rfl
  have hFB : FourDeviationBalls R D W₀ W₁ W₂ W₃ C₀ s (8 * y) :=
    ⟨hnear, b₀, b₁, b₂, b₃, hC, hs, by positivity, hnine, hspread, hballRadius, hscaled⟩
  obtain ⟨hfac1, hfac2⟩ := hy.diffFactors hCs le_rfl
  let Pz := plaquettesOver S {z} 0
  have hpl {W : ComplexChainChart F} (hw : SourceBounds S z R W y) : finsetLpNorm 2 Pz
    (fun q => ‖plaquetteGap (R 0) q (baseSource W)‖) ≤ 38 * y := plaquetteBounds_of_sources hodd hy hCs0 hCs hcurv hw
  have hN₀ : finsetLpNorm 4 Pz (fun q => plaquetteSourceNorm q (baseSource W₀)) ≤ 128 * y := by
    have h1 := finsetLpNorm_plaquetteSourceNorm_le_bonds (S := S) (z := z) hodd p 4 (by norm_num) (baseSource W₀)
    exact h1.trans (mul_le_mul_of_nonneg_left z₀.base_le (by norm_num : (0 : ℝ) ≤ 128))
  have hNd {W W' : ComplexChainChart F} : SourceBounds S z R W y → SourceBounds S z R W' y →
      finsetLpNorm 4 Pz (fun q => plaquetteSourceNorm q (baseSourceDiff W W')) ≤ 256 * y := fun h h' => by
    have h1 := finsetLpNorm_plaquetteSourceNorm_le_bonds (S := S) (z := z) hodd p 4 (by norm_num) (baseSourceDiff W W')
    have h3 := weightedScaleNorm_zero_baseSourceDiff_le (D := D) p h.base_le h'.base_le
    rw [weightedScaleNorm_zero_weight] at h3
    exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 128)).trans (le_of_eq (by ring)))
  have hN₁ := hNd z₀ z₁; have hN₂ := hNd z₀ z₂
  have hTs : finsetLpNorm 4 Pz (fun q => 12 * 2 *
      (3 * (plaquetteSourceNorm q (baseSource W₀) + plaquetteSourceNorm q (baseSourceDiff W₀ W₁) +
        plaquetteSourceNorm q (baseSourceDiff W₀ W₂)))) ≤ 1 / 300 := by
    have hP : 1 ≤ (4 : ℕ) := by decide
    have hN := lp_add_bound hP (lp_add_bound hP hN₀ hN₁) hN₂
    refine (lp_scale_bound hP (c := 12 * 2) (by norm_num) (lp_scale_bound hP (c := 3) (by norm_num) hN)).trans ?_
    linarith only [hy1]
  have hsmq (q) (hq : q ∈ Pz) :
      24 * (3 * (plaquetteSourceNorm q (baseSource W₀) + plaquetteSourceNorm q (baseSourceDiff W₀ W₁) +
        plaquetteSourceNorm q (baseSourceDiff W₀ W₂))) < 1 / 256 := by
    rw [show (24 : ℝ) = 12 * 2 by norm_num]
    exact (le_of_finsetLpNorm_le (by decide) hTs hq).trans_lt (by norm_num)
  have hYs : finsetLpNorm 2 Pz (fun q => ‖plaquetteGap (R 0) q (baseSource W₀)‖ + ‖plaquetteGap (R 0) q
    (baseSource W₀ + baseSourceDiff W₀ W₁)‖ + ‖plaquetteGap (R 0) q (baseSource W₀ + baseSourceDiff W₀ W₂)‖ +
    ‖plaquetteGap (R 0) q (baseSource W₀ + baseSourceDiff W₀ W₁ + baseSourceDiff W₀ W₂)‖) ≤ 1 := by
    rw [baseSource_corner par, baseSource_add_diff, baseSource_add_diff]
    have hP : 1 ≤ (2 : ℕ) := by decide
    refine (lp_add_bound hP (lp_add_bound hP (lp_add_bound hP (hpl z₀) (hpl z₁)) (hpl z₂)) (hpl z₃)).trans ?_
    linarith only [hy1]
  have hY : finsetLpNorm 2 (lowerBonds D) (lowerBondSize R W₀ W₁ W₂) ≤ 1 := by
    have hP : 1 ≤ (2 : ℕ) := by decide
    exact (lp_add_bound hP (lp_add_bound hP (lpNorm_lowerGap_le b₀ hmis) (lpNorm_lowerGap_le b₁ hmis))
      (lpNorm_lowerGap_le b₂ hmis)).trans (by linarith only [hy1])
  -- Propagate the two first differences and their mixed difference up the levels.
  have hθ' : |(-θ)| ≤ 1 / 8 := by rwa [abs_neg]
  have hD : (cellBall S z 1).card ≤ 81 := BlockLines.card_cellBall_one_le S z
  have hB₁ := (finsetLpNorm_nonneg _ _ _).trans src₁.1
  have hB₂ := (finsetLpNorm_nonneg _ _ _).trans src₂.1
  let T₁ := 24 * B₁; let T₂ := 24 * B₂
  have hT₁0 : 0 ≤ T₁ := by positivity
  have hT₂0 : 0 ≤ T₂ := by positivity
  have hη : 8 * y < 1 := by linarith only [hnine]
  have hT₁ : ∀ m, m < F.top → weightedScaleNorm D p θ 4 m (deviationFirstDiff R W₀ W₁ m) ≤ T₁ := fun m hm =>
    weightedScaleNorm_deviationFirstDiff_le hodd h2 hD p hθ hFB.const_pos hFB.scale_pos hFB.near hFB.ball₀ hFB.ball₁
      hFB.radius_nonneg hη hFB.spread_le hsm3 hfac1 src₁.source m hm
  have hT₂ : ∀ m, m < F.top → weightedScaleNorm D p (-θ) 4 m (deviationFirstDiff R W₀ W₂ m) ≤ T₂ := fun m hm =>
    weightedScaleNorm_deviationFirstDiff_le hodd h2 hD p hθ' hFB.const_pos hFB.scale_pos hFB.near hFB.ball₀ hFB.ball₂
      hFB.radius_nonneg hη hFB.spread_le hsm3 hfac1 src₂.source m hm
  set Hf := hullFactor F.blockSide
  have hHf0 : 0 ≤ Hf := hullFactor_nonneg _
  have hK0 : 0 ≤ K := by positivity
  let T₁₂ := secondDiffConst Hf K * (B₁ * B₂)
  have hT₁₂0 : 0 ≤ T₁₂ := by unfold T₁₂ secondDiffConst; positivity
  have hT₁₂ : ∀ m, m < F.top → weightedScaleNorm D p 0 2 m (deviationSecondDiff R W₀ W₁ W₂ W₃ m) ≤ T₁₂ :=
    weightedScaleNorm_deviationSecondDiff_le hFB hodd h2 par hθ p hT₁ hT₂ src₁.source src₂.source hfac2
  have bounds : HullEstimates D R W₀ W₁ W₂ W₃ p θ (Hf * T₁) (Hf * T₂) (Hf * T₁₂) := by
    intro j hm' c hc
    have q1 := scaleWeight_mul_bondHullSum_le hodd hθ hm' p 4 (by decide) (fun _ _ => norm_nonneg _) (hT₁ j hm') hc
    have q2 := scaleWeight_mul_bondHullSum_le hodd hθ' hm' p 4 (by decide) (fun _ _ => norm_nonneg _) (hT₂ j hm') hc
    have q3 := scaleWeight_mul_bondHullSum_le hodd (θ := 0) (by norm_num) hm' p 2 (by decide)
      (fun _ _ => norm_nonneg _) (hT₁₂ j hm') hc
    refine ⟨q1, q2, by simpa [scaleWeight] using! q3, ?_⟩
    have hp := mul_nonneg (scaleWeight_pos hodd p (-θ) (j + 1) c.1).le
      (bondHullSum_nonneg c (f := deviationFirstDiff R W₀ W₂ j) fun _ _ => norm_nonneg _)
    have bound := mul_le_mul q1 q2 hp (mul_nonneg hHf0 hT₁0)
    rwa [mul_mul_mul_comm, scaleWeight_mul_scaleWeight_neg hodd, one_mul] at bound
  -- The last step also controls the average on each top bond.
  let Bt := 3 * (Hf * T₁₂) + 128 * K * ((Hf * T₁) * (Hf * T₂))
  have hb (c) (hc0 : c ∈ bondsOver S {z} F.top) :
      ‖topBondValues R W₃ V c - topBondValues R W₁ V c - topBondValues R W₂ V c + topBondValues R W₀ V c‖ ≤ Bt := by
    have hc := BlockLines.mem_innerBonds_cellBall_of_mem_bondsOver hodd S z le_rfl hc0
    have hm' : F.depth < F.top := Nat.lt_succ_self _
    refine (norm_topBondValues_second_diff_le hodd R W₀ W₁ W₂ W₃ V (hFB.at_bond hodd hm' hc)).trans ?_
    obtain ⟨-, -, q3, hnn⟩ := bounds F.depth hm' c hc
    rw [mul_assoc (128 * (200000 * (F.blockSide : ℝ) ^ 2))]
    exact add_le_add (mul_le_mul_of_nonneg_left q3 (by norm_num)) (mul_le_mul_of_nonneg_left hnn (by positivity))
  refine ⟨?_, fun c hc => ?_⟩
  swap
  · have htop := hb c hc; rw [Prod.norm_def] at htop
    refine (max_le_iff.mp htop).2.trans ?_; unfold cellSecondDiffConst; rw [add_mul]
    refine le_add_of_nonneg_of_le (by positivity [show 0 ≤ secondDiffConst Hf K by unfold secondDiffConst; positivity]) ?_
    exact le_of_eq (by unfold Bt T₁₂ T₁ T₂; ring)
  let g : (j : ℕ) → F.Site (j + 1) × Fin 4 → ℂ := fun j c =>
    complexBondTerm R W₃ V j c - complexBondTerm R W₁ V j c - complexBondTerm R W₂ V j c + complexBondTerm R W₀ V j c
  have htop : ∑ c ∈ bondsOver S {z} F.top, ‖g F.depth c‖ ≤ 4 * Bt := by
    have hterm (c) (hc : c ∈ bondsOver S {z} F.top) := hb c hc; simp only [Prod.norm_def, max_le_iff] at hterm
    refine (Finset.sum_le_card_nsmul _ _ Bt (fun c hc => (hterm c hc).1)).trans ?_; rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (show ((bondsOver S {z} F.top).card : ℝ) ≤ 4 from by
      simpa using BlockLines.card_bondsOver_le hodd S {z} F.top) (by unfold Bt; positivity)
  have e : complexCellTerms a S R W₃ V z - complexCellTerms a S R W₁ V z - complexCellTerms a S R W₂ V z +
      complexCellTerms a S R W₀ V z = ∑ q ∈ plaquettesOver S {z} 0,
        (complexPlaquetteTerm (complexChartField R W₃ 0) q - complexPlaquetteTerm (complexChartField R W₁ 0) q -
          complexPlaquetteTerm (complexChartField R W₂ 0) q + complexPlaquetteTerm (complexChartField R W₀ 0) q) +
      (a : ℂ) * ∑ j ∈ Finset.range F.top, ∑ c ∈ bondsOver S {z} (j + 1), g j c := by
    simp only [complexCellTerms, g, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  have hsum : ‖∑ j ∈ Finset.range F.top, ∑ c ∈ bondsOver S {z} (j + 1), g j c‖ ≤
      (∑ x ∈ lowerBonds D, ‖g x.1 x.2‖) + 4 * Bt := by
    rw [show F.top = F.depth + 1 from rfl, Finset.sum_range_succ]
    exact (norm_add_le _ _).trans (add_le_add (norm_sum_lowerBonds_le hodd S z g g (fun _ _ => le_rfl))
      ((norm_sum_le _ _).trans htop))
  rw [e]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (add_le_add (norm_sum_le _ _) (mul_le_mul_of_nonneg_left hsum (abs_nonneg a))).trans ?_
  have hplaq := sum_norm_complexPlaquetteTerm_second_diff_le (S := S) (z := z) hodd (R 0)
    (ξ := baseSource W₀) (e₁ := baseSourceDiff W₀ W₁) (e₂ := baseSourceDiff W₀ W₂) p hθ hsmq
  conv_lhs =>
    simp only [complexChartField_zero, ← baseSource_corner par, ← baseSource_add_diff W₀ W₁,
      ← baseSource_add_diff W₀ W₂]
  have hmid := sum_norm_complexBondTerm_second_diff_le hFB hodd V p hT₁0 hT₂0 hT₁₂0 bounds par
  refine (add_le_add hplaq (mul_le_mul_of_nonneg_left (add_le_add hmid le_rfl) (abs_nonneg a))).trans ?_
  exact cellSecondDiff_le_const (B₁ := B₁) (B₂ := B₂)
    (finsetLpNorm_nonneg _ _ _) (finsetLpNorm_nonneg _ _ _) (finsetLpNorm_nonneg _ _ _) (finsetLpNorm_nonneg _ _ _)
    (finsetLpNorm_nonneg _ _ _) (finsetLpNorm_nonneg _ _ _) hHf0 hK0
    (finsetLpNorm_nonneg _ _ _) hY (finsetLpNorm_nonneg _ _ _) (hTs.trans (by norm_num))
    (finsetLpNorm_nonneg _ _ _) hYs src₁ src₂
end YangMills.Construction.CellNormBounds

namespace YangMills.Construction.CellSpans
variable {k : ℕ}
def spanChart {ι : Type} [Fintype ι] (U : BlockAverages.ChainChart F) (A : ι → BlockAverages.ChainChart F)
    (t : ι → ℂ) : BlockAverages.ComplexChainChart F := ⟨BlockAverages.chartShiftAlong U A fun l => (t l).re,
    BlockAverages.chartShiftAlong (BlockAverages.zeroChart F) A fun l => (t l).im⟩
theorem conjByUnit_ofQuat (g : BlockAverages.UnitQuaternion) (q : ℍ[ℝ]) : BlockAverages.conjByUnit g
    (ComplexifiedQuaternions.ofQuat q) = ComplexifiedQuaternions.ofQuat (BlockAverages.adjointAction g q) := by
  simp only [BlockAverages.conjByUnit, BlockAverages.adjointAction, BlockAverages.ofUnit,
    ComplexifiedQuaternions.ofQuat_mul]
theorem complexifiedImaginary_span {ι : Type} [Fintype ι] (a₀ : BlockAverages.imaginaryQuaternions)
    (a : ι → BlockAverages.imaginaryQuaternions) (t : ι → ℂ) : BlockAverages.complexifiedImaginary
    (a₀ + ∑ l, (t l).re • a l) ((0 : BlockAverages.imaginaryQuaternions) + ∑ l, (t l).im • a l) =
    ComplexifiedQuaternions.ofQuat (a₀ : ℍ[ℝ]) + ∑ l, t l • ComplexifiedQuaternions.ofQuat (a l : ℍ[ℝ]) := by
  unfold BlockAverages.complexifiedImaginary
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, ComplexifiedQuaternions.ofQuat_add,
    BlockAverages.ofQuat_sum, ComplexifiedQuaternions.ofQuat_smul, zero_add,
    Submodule.coe_zero, ComplexifiedQuaternions.ofQuat_zero, Finset.smul_sum]
  rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun l _ => ?_; rw [smul_smul, ← add_smul]
  congr 1; simpa only [mul_comm] using Complex.re_add_im (t l)
theorem baseSource_spanChart (U : BlockAverages.ChainChart F) (A : Fin k → BlockAverages.ChainChart F)
    (t : Fin k → ℂ) (x : F.Site 0) (i : Fin 4) : CellSources.baseSource (spanChart U A t) x i =
    ComplexifiedQuaternions.ofQuat (U.fine x i : ℍ[ℝ]) + ∑ l, t l • ComplexifiedQuaternions.ofQuat
    ((A l).fine x i : ℍ[ℝ]) := complexifiedImaginary_span (U.fine x i) (fun l => (A l).fine x i) t
theorem upperSource_spanChart (U : BlockAverages.ChainChart F) (A : Fin k → BlockAverages.ChainChart F)
    (t : Fin k → ℂ) (x : Σ m : ℕ, F.Site (m + 1) × Fin 4) : CellSources.upperSource (spanChart U A t) x =
      ComplexifiedQuaternions.ofQuat (U.coarse x.1 x.2.1 x.2.2 : ℍ[ℝ]) +
        ∑ l, t l • ComplexifiedQuaternions.ofQuat ((A l).coarse x.1 x.2.1 x.2.2 : ℍ[ℝ]) :=
  complexifiedImaginary_span (U.coarse x.1 x.2.1 x.2.2) (fun l => (A l).coarse x.1 x.2.1 x.2.2) t
def ofQuatForm (U : BlockAverages.ChainChart F) : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat :=
  fun x i => ComplexifiedQuaternions.ofQuat (U.fine x i : ℍ[ℝ])
theorem baseSource_spanChart_eq (U : BlockAverages.ChainChart F) (A : Fin k → BlockAverages.ChainChart F)
    (t : Fin k → ℂ) :
    CellSources.baseSource (spanChart U A t) = ofQuatForm U + ∑ l, t l • ofQuatForm (A l) := funext fun x => funext fun i =>
  Eq.trans (baseSource_spanChart _ _ _ _ _) (by simp [ofQuatForm, Finset.sum_apply])
theorem ofQuat_sub (p q : ℍ[ℝ]) :
    ComplexifiedQuaternions.ofQuat (p - q) = ComplexifiedQuaternions.ofQuat p - ComplexifiedQuaternions.ofQuat q :=
  eq_sub_of_add_eq (by rw [← ComplexifiedQuaternions.ofQuat_add, sub_add_cancel])
theorem covariantCurl_ofQuatForm (R : F.GaugeField 0) (q : F.Site 0 × Fin 4 × Fin 4)
    (U : BlockAverages.ChainChart F) : ComplexPlaquettes.covariantCurl R q (ofQuatForm U) =
      ComplexifiedQuaternions.ofQuat (BlockAverages.linearizedCurl R U.fine q) := by
  simp only [ComplexPlaquettes.covariantCurl, ofQuatForm, BlockAverages.purePart_ofQuat_imaginary, conjByUnit_ofQuat,
    BlockAverages.linearizedCurl, ComplexPlaquettes.basePlaquetteHolonomy, ComplexifiedQuaternions.ofQuat_add,
    ofQuat_sub]
theorem covariantCurl_smul (R : F.GaugeField 0) (q : F.Site 0 × Fin 4 × Fin 4) (c : ℂ)
    (ξ : F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    ComplexPlaquettes.covariantCurl R q (c • ξ) = c • ComplexPlaquettes.covariantCurl R q ξ := by
  simp only [ComplexPlaquettes.covariantCurl, Pi.smul_apply, ComplexifiedQuaternions.purePart_smul,
    ComplexContours.conjByUnit_smul, smul_add, smul_sub]
theorem covariantCurl_sum (R : F.GaugeField 0) (q : F.Site 0 × Fin 4 × Fin 4) {ι : Type} (s : Finset ι)
    (f : ι → F.Site 0 → Fin 4 → ComplexifiedQuaternions.ComplexQuat) :
    ComplexPlaquettes.covariantCurl R q (∑ i ∈ s, f i) = ∑ i ∈ s, ComplexPlaquettes.covariantCurl R q (f i) :=
  map_sum (AddMonoidHom.mk' (ComplexPlaquettes.covariantCurl R q) (ComplexPlaquettes.covariantCurl_add R q)) f s
-- Sizes
def spanLocalNorm (S : Finset F.Cell) (R : F.FieldChain) (U : BlockAverages.ChainChart F)
    (A : Fin k → BlockAverages.ChainChart F) (t : Fin k → ℂ) (z : F.Cell) : ℝ :=
  BlockAverages.localNorm S R U (BlockAverages.constOneWeights F) z +
    ∑ l, ‖t l‖ * BlockAverages.localNorm S R (A l) (BlockAverages.constOneWeights F) z
open BlockAverages LevelRecursion in
theorem sourceBounds_spanChart_of_subset (hL : Odd F.blockSide) {S : Finset F.Cell} {Y z : F.Cell}
    (hz : cellSupDist Y z ≤ 3) (hB : ∀ j, innerBonds (cellBall S z 1) j ⊆ bondsOver S (cellBall S Y 3) j)
    (R : F.FieldChain) (U : ChainChart F) (A : Fin k → ChainChart F) (t : Fin k → ℂ) {y : ℝ}
    (hy : spanLocalNorm S R U A t Y ≤ y) : CellNormBounds.SourceBounds S z R (spanChart U A t) y := by
  have bound {ι : Type} {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) (f : ChainChart F → ι → ℝ) {g : ι → ℝ}
      (hg : ∀ x ∈ s, 0 ≤ g x) (hpoint : ∀ x ∈ s, g x ≤ f U x + ∑ l, ‖t l‖ * f (A l) x)
      (hn : ∀ W, finsetLpNorm P s (f W) ≤ localNorm S R W (constOneWeights F) Y) : finsetLpNorm P s g ≤ y := by
    refine (CellSources.finsetLpNorm_le_of_le hP hg hpoint).trans
      ((finsetLpNorm_add_le hP s _ _).trans ((add_le_add (hn U) ?_).trans hy))
    refine (finsetLpNorm_sum_le hP Finset.univ s fun l i => ‖t l‖ * f (A l) i).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (ComplexDifferences.finsetLpNorm_const_mul_le hP s (f (A l)) (norm_nonneg (t l))).trans
      (mul_le_mul_of_nonneg_left (hn (A l)) (norm_nonneg _))
  have span (x : ℍ[ℝ]) (v : Fin k → ℍ[ℝ]) : ‖ComplexifiedQuaternions.ofQuat x +
    ∑ l, t l • ComplexifiedQuaternions.ofQuat (v l)‖ ≤ ‖x‖ + ∑ l, ‖t l‖ * ‖v l‖ := by
    refine (norm_add_le _ _).trans (add_le_add (ComplexifiedQuaternions.norm_ofQuat _).le ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun _ _ => by rw [norm_smul, ComplexifiedQuaternions.norm_ofQuat]
  have one_mul' : ∀ {j : ℕ} (x : F.Site j) (c : ℝ), constOneWeights F j x * c = c := fun _ c => one_mul c
  refine ⟨?_, ?_, ?_⟩
  · apply bound (P := 4) (by norm_num) (innerBonds (cellBall S z 1) 0) (fun W b => ‖W.fine b.1 b.2‖) (fun _ _ => norm_nonneg _)
    · intro b _; rw [baseSource_spanChart]
      exact span (U.fine b.1 b.2) (fun l => (A l).fine b.1 b.2)
    · intro W
      simpa only [one_mul'] using CellNormBounds.finsetLpNorm_fine_le_localNorm_of_subset _ S Y R W (constOneWeights F) (hB 0)
  · apply bound (P := 2) (by norm_num) (ComplexCells.lowerBonds (cellBall S z 1)) (fun W x => ‖W.coarse x.1 x.2.1 x.2.2‖) (fun _ _ => norm_nonneg _)
    · intro x _; rw [upperSource_spanChart]
      exact span (U.coarse x.1 x.2.1 x.2.2) (fun l => (A l).coarse x.1 x.2.1 x.2.2)
    · intro W
      simpa only [one_mul'] using CellNormBounds.finsetLpNorm_coarse_le_localNorm_of_subset _ S Y R W (constOneWeights F) hB
  · apply bound (P := 2) (by norm_num) (plaquettesOver S {z} 0) (fun W q => ‖linearizedCurl (R 0) W.fine q‖) (fun _ _ => norm_nonneg _)
    · intro q _
      simp only [baseSource_spanChart_eq, ComplexPlaquettes.covariantCurl_add, covariantCurl_sum,
        covariantCurl_smul, covariantCurl_ofQuatForm]
      exact span (linearizedCurl (R 0) U.fine q) (fun l => linearizedCurl (R 0) (A l).fine q)
    · intro W
      simpa only [one_mul'] using CellNormBounds.finsetLpNorm_curl_le_localNorm_of_dist_le_three hL S Y z hz R W (constOneWeights F)
theorem sourceBounds_spanChart (hL : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell} (R : F.FieldChain)
    (U : BlockAverages.ChainChart F) (A : Fin k → BlockAverages.ChainChart F) (t : Fin k → ℂ) {y : ℝ}
    (hy : spanLocalNorm S R U A t z ≤ y) : CellNormBounds.SourceBounds S z R (spanChart U A t) y :=
  sourceBounds_spanChart_of_subset hL (by rw [BlockLines.cellSupDist_self]; decide)
    (fun j _ hb => BlockLines.mem_bondsOver_of_mem_innerBonds_cellBall hL S z j hb) R U A t hy
theorem sourceParallelogram_spanChart (U : BlockAverages.ChainChart F)
    (A : Fin k → BlockAverages.ChainChart F) {t₀ t₁ t₂ t₃ : Fin k → ℂ} (h : t₃ = t₁ + t₂ - t₀) :
    CellSources.SourceParallelogram (spanChart U A t₀) (spanChart U A t₁) (spanChart U A t₂) (spanChart U A t₃) := by
  subst h; refine ⟨fun x i => ?_, fun x => ?_⟩
  · simp only [baseSource_spanChart, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel
  · simp only [upperSource_spanChart, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel
-- Weights
theorem scaleWeight_le_classWeight {S : Finset F.Cell} (hodd : Odd F.blockSide) {φ : F.Cell → ℝ} {del : ℝ}
    (hdel : 0 ≤ del) (hφ : ∀ y y', |φ y - φ y'| ≤ del * BlockAverages.cellSupDist y y') (θ : ℝ) (p : F.Site 0)
    (z : F.Cell) {j : ℕ} (x : F.Site j) (hx : BlockAverages.cellSupDist z (BlockAverages.enclosingCell x) ≤ 1) :
    LevelRecursion.scaleWeight p θ j x ≤
        (Real.exp (del - φ z) * ((F.blockSide : ℝ) ^ F.top) ^ (-θ)) * BlockAverages.classWeight F φ θ p j x ∧
      LevelRecursion.scaleWeight p (-θ) j x ≤ (Real.exp (del + φ z) * ((F.blockSide : ℝ) ^ F.top) ^ θ) *
        BlockAverages.invertedWeights (BlockAverages.classWeight F φ θ p) j x := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  set N : ℝ := (F.blockSide : ℝ) ^ F.top with hN
  have hN0 : 0 < N := by positivity
  set ρ := BlockAverages.scaleRadius F j p x with hρ
  have hρ0 : 0 < ρ := WeightedAverages.Chains.scaleRadius_pos hodd.pos _ _ _
  set c := BlockAverages.enclosingCell x with hc
  have hd : (BlockAverages.cellSupDist z c : ℝ) ≤ 1 := by exact_mod_cast hx
  have h1 := abs_le.1 (hφ z c)
  have hdd : del * (BlockAverages.cellSupDist z c : ℝ) ≤ del := by linarith [mul_le_mul_of_nonneg_left hd hdel]
  have e1 : BlockAverages.classWeight F φ θ p j x = Real.exp (φ c) * (ρ ^ (-θ) / N ^ (-θ)) := by
    rw [← Real.div_rpow hρ0.le hN0.le]; rfl
  constructor
  · rw [e1]
    refine (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ0 (-θ)).le
      (Real.one_le_exp (show 0 ≤ del - φ z + φ c by linarith))).trans_eq ?_
    rw [Real.exp_add]; field_simp
  · change ρ ^ (- -θ) ≤ _; unfold BlockAverages.invertedWeights
    rw [e1, neg_neg, Real.rpow_neg hN0.le, Real.rpow_neg hρ0.le]
    refine (le_mul_of_one_le_left (Real.rpow_pos_of_pos hρ0 θ).le
      (Real.one_le_exp (show 0 ≤ del + φ z - φ c by linarith))).trans_eq ?_
    rw [Real.exp_sub]; field_simp
theorem weighted_direction_bounds (hL : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell} (R : F.FieldChain)
    (B : BlockAverages.ChainChart F) (τ : ℂ) {w : F.SiteWeights} {κ : ℝ} (p : F.Site 0) {θ : ℝ} (hκ : 0 ≤ κ)
    (hw : ∀ (j : ℕ) (x : F.Site j), BlockAverages.cellSupDist z (BlockAverages.enclosingCell x) ≤ 1 →
      LevelRecursion.scaleWeight p θ j x ≤ κ * w j x) :
    LevelRecursion.weightedScaleNorm (BlockAverages.cellBall S z 1) p θ 4 0
        (fun x i => ‖τ • ComplexifiedQuaternions.ofQuat (B.fine x i : ℍ[ℝ])‖) ≤
      ‖τ‖ * κ * BlockAverages.localNorm S R B w z ∧
      LevelRecursion.finsetLpNorm 2 (ComplexCells.lowerBonds (BlockAverages.cellBall S z 1))
        (fun x => CellSources.lowerScaleWeight p θ x *
          ‖τ • ComplexifiedQuaternions.ofQuat (B.coarse x.1 x.2.1 x.2.2 : ℍ[ℝ])‖) ≤
      ‖τ‖ * κ * BlockAverages.localNorm S R B w z ∧ LevelRecursion.finsetLpNorm 2 (BlockAverages.plaquettesOver S {z} 0)
        (fun q => LevelRecursion.scaleWeight p θ 0 q.1 *
          ‖τ • ComplexifiedQuaternions.ofQuat (BlockAverages.linearizedCurl (R 0) B.fine q)‖) ≤
      ‖τ‖ * κ * BlockAverages.localNorm S R B w z := by
  have hc0 : 0 ≤ ‖τ‖ * κ := mul_nonneg (norm_nonneg _) hκ
  have bound {ι : Type} {P : ℕ} (hP : 1 ≤ P) (T : Finset ι) {a b : ι → ℝ} (f : ι → ℍ[ℝ]) (ha : ∀ x ∈ T, 0 ≤ a x)
    (hab : ∀ x ∈ T, a x ≤ κ * b x) : LevelRecursion.finsetLpNorm P T (fun x => a x * ‖τ •
    ComplexifiedQuaternions.ofQuat (f x)‖) ≤ (‖τ‖ * κ) * LevelRecursion.finsetLpNorm P T (fun x => b x * ‖f x‖) := by
    simp only [norm_smul, ComplexifiedQuaternions.norm_ofQuat]
    have e : (fun x => a x * (‖τ‖ * ‖f x‖)) = fun x => (‖τ‖ * a x) * ‖f x‖ :=
      funext fun x => by ring
    rw [e]
    refine LevelRecursion.finsetLpNorm_weight_le (a := fun x => ‖τ‖ * a x) (b := b) (f := fun x => ‖f x‖) hP T hc0
      (fun x hx => mul_nonneg (norm_nonneg _) (ha x hx)) (fun x _ => norm_nonneg _) (@fun x hx => ?_)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hab x hx) (norm_nonneg τ)
  have hcell {j : ℕ} {b : F.Site j × Fin 4} (hb : b ∈ BlockAverages.innerBonds (BlockAverages.cellBall S z 1) j) :
      BlockAverages.cellSupDist z (BlockAverages.enclosingCell b.1) ≤ 1 :=
    (Finset.mem_filter.1 (BlockLines.enclosingCell_mem hL (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1)).2
  have t1 := bound (ι := F.Site 0 × Fin 4) (a := fun b => LevelRecursion.scaleWeight p θ 0 b.1) (b := fun b => w 0 b.1)
    (by decide : 1 ≤ (4 : ℕ)) (BlockAverages.innerBonds (BlockAverages.cellBall S z 1) 0)
    (fun b => (B.fine b.1 b.2 : ℍ[ℝ])) (fun b _ => (LevelRecursion.scaleWeight_pos hL p θ 0 b.1).le)
    (fun b hb => hw 0 b.1 (hcell hb))
  have t2 := bound (ι := Σ m : ℕ, F.Site (m + 1) × Fin 4)
    (a := CellSources.lowerScaleWeight p θ) (b := fun x => w (x.1 + 1) x.2.1)
    (by decide : 1 ≤ (2 : ℕ)) (ComplexCells.lowerBonds (BlockAverages.cellBall S z 1))
    (fun x => (B.coarse x.1 x.2.1 x.2.2 : ℍ[ℝ])) (fun x _ => (LevelRecursion.scaleWeight_pos hL p θ (x.1 + 1) x.2.1).le)
    (fun x hx => hw (x.1 + 1) x.2.1 (hcell (ComplexCells.mem_lowerBonds hx).2))
  have t3 := bound (ι := F.Site 0 × Fin 4 × Fin 4) (a := fun q => LevelRecursion.scaleWeight p θ 0 q.1) (b := fun q => w 0 q.1)
    (by decide : 1 ≤ (2 : ℕ)) (BlockAverages.plaquettesOver S {z} 0)
    (fun q => BlockAverages.linearizedCurl (R 0) B.fine q)
    (fun q _ => (LevelRecursion.scaleWeight_pos hL p θ 0 q.1).le) fun q hq => by
      exact hw 0 q.1 (by simp [Finset.mem_singleton.1 (Finset.mem_filter.1 hq).2, BlockLines.cellSupDist_self])
  have b1 := CellNormBounds.finsetLpNorm_fine_le_localNorm hL S z R B w
  have b2 := CellNormBounds.finsetLpNorm_coarse_le_localNorm_of_subset (BlockAverages.cellBall S z 1) S z R B w
    (fun j _ hb => BlockLines.mem_bondsOver_of_mem_innerBonds_cellBall hL S z j hb)
  have b3 := CellNormBounds.finsetLpNorm_curl_le_localNorm_of_dist_le_three hL S z z
    (by simp [BlockLines.cellSupDist_self]) R B w
  exact ⟨t1.trans (mul_le_mul_of_nonneg_left b1 hc0), t2.trans (mul_le_mul_of_nonneg_left b2 hc0),
    t3.trans (mul_le_mul_of_nonneg_left b3 hc0)⟩
-- Span
theorem sum_add_smul_single {E : Type} [AddCommGroup E] [Module ℂ E] (t : Fin k → ℂ) (τ : ℂ) (l₀ : Fin k)
    (v : Fin k → E) : ∑ l, (t + τ • (Pi.single l₀ 1 : Fin k → ℂ)) l • v l = ∑ l, t l • v l + τ • v l₀ := by
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
theorem weightedSourceBounds_single {S : Finset F.Cell} {z : F.Cell} (hodd : Odd F.blockSide) (R : F.FieldChain)
    (U : BlockAverages.ChainChart F) (A : Fin k → BlockAverages.ChainChart F) (t : Fin k → ℂ) (τ : ℂ)
    (l : Fin k) {w : F.SiteWeights} {κ : ℝ} (p : F.Site 0) {θ : ℝ} (hκ : 0 ≤ κ)
    (hw : ∀ (j : ℕ) (x : F.Site j), BlockAverages.cellSupDist z (BlockAverages.enclosingCell x) ≤ 1 →
      LevelRecursion.scaleWeight p θ j x ≤ κ * w j x) :
    CellBounds.WeightedSourceBounds S z R p θ (spanChart U A t)
      (spanChart U A (t + τ • (Pi.single l 1 : Fin k → ℂ))) (‖τ‖ * κ * BlockAverages.localNorm S R (A l) w z) := by
  have e : CellBounds.baseSourceDiff (spanChart U A t)
      (spanChart U A (t + τ • (Pi.single l 1 : Fin k → ℂ))) = τ • ofQuatForm (A l) := by
    rw [CellBounds.baseSourceDiff, baseSource_spanChart_eq, baseSource_spanChart_eq, sum_add_smul_single,
      ← add_assoc, add_sub_cancel_left]
  simpa only [CellBounds.WeightedSourceBounds, e, covariantCurl_smul, covariantCurl_ofQuatForm,
    baseSource_spanChart, upperSource_spanChart, sum_add_smul_single, ← add_assoc, add_sub_cancel_left] using
    weighted_direction_bounds (S := S) (z := z) hodd R (A l) τ (w := w) p (θ := θ) hκ hw
end YangMills.Construction.CellSpans

namespace YangMills.Construction.CellContexts
open Filter Topology in
theorem exists_smallParameter {L : ℕ} (hL : 0 < L) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y, 0 < y → y ≤ y₀ → CellNormBounds.SmallParameter L y := by
  let H := ComplexLevels.hullBondCount L
  let Hf := HullBounds.hullFactor L
  let K := 200000 * (L : ℝ) ^ 2
  have hr : 0 < ComplexDifferences.hullBallRadius L := by unfold ComplexDifferences.hullBallRadius; positivity
  have small (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ y : ℝ in 𝓝 0, a * y ≤ b := by
    have h := (show Continuous (fun y : ℝ => a * y) by fun_prop).tendsto 0
    exact h.eventually (ge_mem_nhds (by simpa using hb))
  have Hsmall : ∀ᶠ y : ℝ in 𝓝 0, 0 < y → CellNormBounds.SmallParameter L y := by
    filter_upwards [ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20000000),
      small (48 * (48 * H + 1)) hr, small (12 * K * (48 * H + 1)) one_pos,
      small (4 * (8 + 24 * K * (16 * Hf + 5)) * Hf) one_pos,
      small (4 * (72 + 24 * K * (48 * H + 1)) * Hf) one_pos,
      small (2 * K) one_pos]
      with y h₁ h₂ h₃ h₄ h₅ h₆ using fun hy => ⟨hy, h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨d, hd, h⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp (Hsmall.filter_mono nhdsWithin_le_nhds)
  exact ⟨d, hd, fun y hy hy' => h ⟨hy, hy'⟩ hy⟩
theorem norm_ofUnit_sub_one (g : BlockAverages.UnitQuaternion) :
    ‖BlockAverages.ofUnit g - 1‖ = BlockAverages.unitDeviation g := BlockAverages.ContourMean.norm_ofUnit_gap g
theorem basePlaquetteHolonomy_eq_plaquetteHolonomy (R : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) :
    ComplexPlaquettes.basePlaquetteHolonomy R p = BlockAverages.plaquetteHolonomy R p := by
  apply ComplexContours.ofUnit_injective
  have h1 : BlockAverages.ofUnit (BlockAverages.plaquetteHolonomy R p) = BlockAverages.complexPlaquetteHolonomy
    (BlockAverages.complexifyField R) p := (BlockAverages.complexPathHolonomy_complexify R p.1 _).symm
  rw [h1, ComplexPlaquettes.complexPlaquetteHolonomy_eq]
  simp only [ComplexPlaquettes.basePlaquetteHolonomy, BlockAverages.ofUnit_mul, BlockAverages.ofUnit_inv,
    BlockAverages.complexifyField]
theorem lpNorm_referenceDefect_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    {D : Finset F.Cell} (hD : D.card ≤ 81) {R : F.FieldChain} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ ComplexCells.lowerBonds D, ‖BlockAverages.ofUnit (BlockAverages.referenceDefect R x.1 x.2) - 1‖ ≤ b *
    ((1 / (F.blockSide : ℝ)) ^ (F.top - (x.1 + 1))) ^ 3) : LevelRecursion.finsetLpNorm 2 (ComplexCells.lowerBonds D)
    (fun x => ‖BlockAverages.ofUnit (BlockAverages.referenceDefect R x.1 x.2) - 1‖) ≤ 26 * b := by
  rw [LevelRecursion.finsetLpNorm_two_eq_sqrt]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [ComplexCells.lowerBonds, Finset.sum_sigma, show F.top - 1 = F.depth by simp [BlockAverages.BlockFrame.top]]
  refine (CoordinateSeminorms.sum_bond_deviations hodd h2 (fun j => BlockAverages.innerBonds D (j + 1))
    (fun j c => ‖BlockAverages.ofUnit (BlockAverages.referenceDefect R j c) - 1‖)
    (show (0 : ℝ) ≤ 324 by norm_num) b ?_ ?_).trans ?_
  · intro j
    simpa only [show 4 * (81 : ℕ) = 324 by decide, Nat.cast_ofNat] using
      BlockLines.card_innerBonds_real_le hodd hD (j + 1)
  · exact @fun j hj c hc => ⟨norm_nonneg _, (h ⟨j, c⟩ (CellSources.mem_lowerBonds (D := D) (c := c) hj hc))⟩
  · nlinarith [sq_nonneg b]
-- Hypotheses
theorem cellHypotheses_of_referenceBounds (hbd : BlockAverages.referenceBoundsStatement) :
    ∃ (C : ℝ) (L1 : ℕ), 0 < C ∧ ∀ L : ℕ, Odd L → L1 ≤ L → 5 ≤ L → ∃ c y₀ : ℝ, 0 < c ∧ 0 < y₀ ∧
      ∀ (F : BlockAverages.BlockFrame) (m : ℕ) (S : Finset F.Cell), F.blockSide = L →
        BlockAverages.IsAdmissibleAmbient F → 1024 ≤ m → BlockAverages.IsOrthantRegular S m →
        ∀ (s : ℝ) (V : F.GaugeField F.top), 0 < s → s ≤ c → BlockAverages.IsCold S F.top s V →
          ∀ (z : F.Cell) (y : ℝ), 26 * C * s ≤ y → y ≤ y₀ →
            CellNormBounds.CellHypotheses S z (BlockAverages.referenceFieldChain S V) C s y := by
  obtain ⟨C, c, L1, hC, hc, hb⟩ := hbd; refine ⟨C, L1, hC, fun L hodd hL1 h5 => ?_⟩
  obtain ⟨c₁, hc₁, -, hlev⟩ := BlockAverages.levelDeviation_bound L hodd h5 hC.le
  obtain ⟨y₀, hy₀, hsz⟩ := exists_smallParameter hodd.pos
  refine ⟨min c c₁, min y₀ (c₁ / 2), lt_min hc hc₁, lt_min hy₀ (by positivity), ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold z y hy hyy; subst hFL
  have hoddF : Odd F.blockSide := hodd; have h2 : 2 ≤ F.blockSide := by omega
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb F m S hoddF hL1 hamb hm hreg s V hs (hsc.trans (min_le_left _ _)) hcold
  set R := BlockAverages.referenceFieldChain S V with hR
  have hsub (k) : BlockAverages.innerBonds (BlockAverages.cellBall S z 1) k ⊆ BlockAverages.innerBonds S k :=
    BlockLines.innerBonds_mono (BlockLines.cellBall_subset S z 1) k
  have hnear : ComplexLevels.ContoursNearUnit R (BlockAverages.cellBall S z 1) C s := fun j hj c' hc' h' hh π => by
    rw [norm_ofUnit_sub_one]; exact b5 j (by omega) c' (hsub _ hc') h' hh π
  refine ⟨hsz y hy0 (hyy.trans (min_le_left _ _)), hC, hs, ?_, hnear, ?_, @fun q hq => ?_, ?_⟩
  · suffices C * s ≤ 26 * C * s by linarith
    · nlinarith [mul_pos hC hs]
  · have h1 := lpNorm_referenceDefect_le (D := BlockAverages.cellBall S z 1) (R := R) hoddF h2
      (BlockLines.card_cellBall_one_le S z) (b := C * s)
      (mul_pos hC hs).le (fun x hx => by
        obtain ⟨hxn, hxb⟩ := ComplexCells.mem_lowerBonds hx; rw [norm_ofUnit_sub_one]
        exact b3 x.1 hxn x.2 (hsub _ hxb))
    have e : 26 * (C * s) = 26 * C * s := by ring
    linarith
  · have hqS : q ∈ BlockAverages.innerPlaquettes S 0 := (Finset.mem_filter.1 hq).1
    have := b2 0 (Nat.succ_pos _) q hqS
    rw [basePlaquetteHolonomy_eq_plaquetteHolonomy, norm_ofUnit_sub_one]
    have e : C * s * BlockAverages.levelScale F 0 ^ 2 = C * s / ((F.blockSide : ℝ) ^ F.top) ^ 2 := by
      simp only [BlockAverages.levelScale, Nat.sub_zero]; rw [one_div, inv_pow, inv_pow]; rfl
    rwa [← e]
  · intro W h0 hm'
    exact hlev F (BlockAverages.cellBall S z 1) R W s (2 * y) rfl (BlockLines.card_cellBall_one_le S z) hnear hs.le
      (hsc.trans (min_le_right _ _))
      (by positivity) (by
        have := hyy.trans (min_le_right _ _)
        linarith) h0 hm'
open BlockAverages ComplexifiedQuaternions ComplexLevels ComplexChainStep ComplexContours ComplexRemainders
  ComplexBondTerms ComplexDifferences ComplexCells CellSpans

theorem norm_scalar_half_det_le {r : ℂ} {D : ComplexQuat} {b : ℝ}
    (hr : ‖r‖ ≤ 2) (hd : ‖D‖ ≤ b) : ‖r * (D.det / 2)‖ ≤ b ^ 2 := by
  rw [norm_mul, norm_div, Complex.norm_ofNat]; refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans ?_
  linarith only [norm_det_le D, pow_le_pow_left₀ (norm_nonneg _) hd 2]

theorem topMeanBounds (hodd : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell} {R : F.FieldChain}
    {C₀ s y : ℝ} (ctx : CellNormBounds.CellHypotheses S z R C₀ s y) {W : ComplexChainChart F}
    (hgood : ∀ b ∈ innerBonds (cellBall S z 1) F.depth,
      BondNearReal (complexChartField R W F.depth) (R F.depth) (8 * y) b.1 b.2)
    {c : F.Site (F.depth + 1) × Fin 4} (hc : c ∈ innerBonds (cellBall S z 1) (F.depth + 1)) :
    let M := complexGaugedContourAverage (complexChartField R W F.depth)
      (complexBalancingGauge (complexChartField R W F.depth) (R F.depth)) c
    let w := polarUnit (BlockAverages.contourAverage (R F.depth) c)
    ∀ {X : ComplexQuat}, X.det = 1 → ‖ofUnit w * Matrix.adjugate X - 1‖ ≤ 2 * y →
      ‖complexBlockFit M X‖ ≤ ((32 * hullBondCount F.blockSide + 2) * y) ^ 2 := by
  dsimp only
  have hy := ctx.small; have hy0 := hy.pos
  have hy1 := hy.le_bound; have hCs := ctx.const_mul_scale_le
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hH0 := hullBondCount_nonneg F.blockSide; have hj : F.depth + 1 ≤ F.top := le_rfl
  have hjn : F.depth < F.top := Nat.lt_succ_self _
  set gp := levelDeviation R W F.depth with hgp
  set t := hullBondCount F.blockSide * (8 * y) with ht; set σ := C₀ * s with hσd
  rw [complexGaugedContourAverage_eq_liftedBondMean R W c]
  have hhull : bondHullNorm c gp ≤ t :=
    bondHullSum_le hodd (by positivity) (holdsOnHull_of_innerBonds hjn hodd hc (fun b hb => (hgood b hb).1))
  have hhull0 : 0 ≤ bondHullNorm c gp := bondHullSum_nonneg c fun _ _ => norm_nonneg _
  have hσ64 : σ ≤ 1 / 64 := by linarith
  have href := ctx.near.uniform hodd (mul_pos ctx.const_pos ctx.scale_pos).le F.depth hj c hc
  have hradius : 3 * (bondHullNorm c gp + σ) < hullBallRadius F.blockSide := by
    rw [ht] at hhull; linarith only [hhull, hCs, hy.count_le_radius, hy0, mul_nonneg hH0 hy0.le]
  have hsmall := eight_mul_le_of_lt_hullBallRadius hodd (N := bondHullNorm c gp)
    (by linarith only [hradius, hhull0, mul_pos ctx.const_pos ctx.scale_pos])
  set K : ℝ := 200000 * (F.blockSide : ℝ) ^ 2 with hK
  have hscaled := hy.scaled_count_le; rw [← hK] at hscaled
  have hKt : K * (t + σ) ≤ 1 := by
    rw [ht, hσd]
    linarith only [hscaled, mul_le_mul_of_nonneg_left hCs (by positivity : 0 ≤ K),
      show 0 ≤ K * hullBondCount F.blockSide * y by positivity, show 0 ≤ K * y by positivity]
  obtain ⟨-, hunit, -⟩ := unit_sqrt_bounds hodd hj hσ64 href hsmall
    ((mul_le_mul_of_nonneg_left (add_le_add hhull le_rfl) (by positivity)).trans hKt)
  have hroot := (remainder_bounds hodd hj hσ64 hsmall href).1.2.2; rw [principalSqrt_liftedBondMean_eq] at hroot
  intro X' hX hQ; let U := linearizedUnit (R F.depth) c gp
  let Q := ofUnit (polarUnit (BlockAverages.contourAverage (R F.depth) c)) * Matrix.adjugate X'
  have hdet : (U * Q).det = 1 := by
    unfold U Q
    rw [linearizedUnit_eq_unitPart_mul_polarUnit_inv, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      det_unitPart, det_ofUnit, det_ofUnit, det_adjugate_complexQuat, hX]
    simp
  rw [show complexBlockFit (liftedBondMean (R F.depth) c gp) X' = _ from
    topBlockFit_eq hodd hj hσ64 href hsmall X', ComplexPlaquettes.one_sub_half_trace_eq_half_det hdet]
  refine norm_scalar_half_det_le hroot ?_
  have hQ2 : ‖Q‖ ≤ 2 := by
    have h := norm_sub_norm_le Q 1; rw [norm_one] at h
    change ‖Q - 1‖ ≤ 2 * y at hQ; linarith
  have hU1 : ‖U - 1‖ ≤ 2 * t := hunit.trans (mul_le_mul_of_nonneg_left hhull (by norm_num))
  rw [show U * Q - 1 = (U - 1) * Q + (Q - 1) by noncomm_ring]
  refine (norm_add_le_of_le (norm_mul_le_of_le hU1 hQ2) hQ).trans ?_
  rw [ht]; exact le_of_eq (by ring)
end YangMills.Construction.CellContexts
end
