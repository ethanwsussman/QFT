import YangMills.Polymers.Chains.ComplexDifferences
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.ComplexCells
open scoped Matrix.Norms.L2Operator
open ComplexifiedQuaternions ComplexChainStep BlockAverages ComplexLevels ComplexRemainders ComplexDifferences LevelRecursion HullBounds ComplexBondTerms
variable {j : ℕ}
theorem norm_ofUnit (g : UnitQuaternion) : ‖ofUnit g‖ = 1 := by
  have := norm_ofUnit_mul g 1; rwa [mul_one, CStarRing.norm_one] at this
def topBondValues (R : F.FieldChain) (W : ComplexChainChart F) (V : F.GaugeField F.top)
    (c : F.Site F.top × Fin 4) := (complexBondTerm R W V F.depth c, topBondGaugedAverage R W c)
theorem norm_topBondValues_second_diff_le (hodd : Odd F.blockSide) (R : F.FieldChain)
    (W₀ W₁ W₂ W₃ : ComplexChainChart F) (V : F.GaugeField F.top) {c : F.Site F.top × Fin 4} {σ t : ℝ}
    (hv : FourBondBounds R W₀ W₁ W₂ W₃ (j := F.depth) c σ t) :
    ‖topBondValues R W₃ V c - topBondValues R W₁ V c - topBondValues R W₂ V c + topBondValues R W₀ V c‖ ≤
      3 * bondHullNorm c (levelDeviation R W₃ F.depth - levelDeviation R W₁ F.depth - levelDeviation R W₂ F.depth +
          levelDeviation R W₀ F.depth) +
        128 * (200000 * (F.blockSide : ℝ) ^ 2) * bondHullNorm c (levelDeviation R W₁ F.depth - levelDeviation R W₀ F.depth) *
          bondHullNorm c (levelDeviation R W₂ F.depth - levelDeviation R W₀ F.depth) := by
  have mixed := (hv.mixed hodd le_rfl).2.2
  let j := F.depth; let X' := ofUnit (V c.1 c.2)
  have eq (W : ComplexChainChart F) : topBondValues R W V c =
        (topBlockFit (R j) c X' (levelDeviation R W j), liftedBondMean (R j) c (levelDeviation R W j)) := by
    have ht : complexFieldChain R W V (F.depth + 1) = complexifyField V := Function.update_self ..
    have h : topBondGaugedAverage R W c = liftedBondMean (R j) c (levelDeviation R W j) :=
      complexGaugedContourAverage_eq_liftedBondMean (j := F.depth) R W c
    rw [topBondValues, complexBondTerm, complexFieldChain_of_ne R W V (k := F.depth) (Nat.ne_of_lt (Nat.lt_succ_self _)), ht]
    change (complexBlockFit (topBondGaugedAverage R W c) X', topBondGaugedAverage R W c) = _; rw [h, topBlockFit]
  rw [eq W₃, eq W₁, eq W₂, eq W₀]
  set x₀ := levelDeviation R W₀ j with hx₀; set x₁ := levelDeviation R W₁ j with hx₁
  set x₂ := levelDeviation R W₂ j with hx₂
  set x₃ := levelDeviation R W₃ j with hx₃; set Δ := x₃ - x₁ - x₂ + x₀ with hΔ
  let M := liftedBondMean (R j) c
  let W := M x₃ - M x₁ - M x₂ + M x₀; let ρ := sqrtRemainder (R j) c
  let D := ρ x₃ - ρ x₁ - ρ x₂ + ρ x₀; let κ := 200000 * (F.blockSide : ℝ) ^ 2
  let B := bondHullNorm c Δ + 64 * κ * bondHullNorm c (x₁ - x₀) * bondHullNorm c (x₂ - x₀)
  have hd : ‖D‖ ≤ B := mixed.1; have hm : ‖W‖ ≤ bondHullNorm c Δ + B := mixed.2
  have fit : topBlockFit (R j) c X' x₃ - topBlockFit (R j) c X' x₁ - topBlockFit (R j) c X' x₂ +
      topBlockFit (R j) c X' x₀ = D - (W * Matrix.adjugate X').trace / 2 := by
    simp only [topBlockFit, complexBlockFit, D, ρ, sqrtRemainder, W, M, add_mul, sub_mul,
      Matrix.trace_add, Matrix.trace_sub]
    ring
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, fit]
  have ht' := norm_trace_le (W * Matrix.adjugate X')
  rw [show ‖W * Matrix.adjugate X'‖ = ‖W‖ by rw [show X' = ofUnit (V c.1 c.2) from rfl,
    ← ofUnit_inv, norm_mul_ofUnit]] at ht'
  refine max_le ((norm_sub_le _ _).trans ?_) (hm.trans ?_)
  · rw [norm_div, Complex.norm_ofNat]; unfold B κ at hd hm; linarith only [hd, hm, ht']
  · unfold B κ
    have hB := (norm_nonneg D).trans hd; unfold B κ at hB; linarith only [hB]
theorem scaleWeight_mul_scaleWeight_neg (hodd : Odd F.blockSide) (p : F.Site 0) (θ : ℝ) (m : ℕ) (x : F.Site m) :
    scaleWeight p θ m x * scaleWeight p (-θ) m x = 1 := by
  simp only [scaleWeight, neg_neg]
  rw [← Real.rpow_add (WeightedAverages.Chains.scaleRadius_pos (F := F) hodd.pos m p x)]; simp
theorem weightedScaleNorm_le_mul {D : Finset F.Cell} (hodd : Odd F.blockSide) (p : F.Site 0) (θ : ℝ) {P : ℕ}
    (hP : 1 ≤ P) (m : ℕ) {f g : F.Site m → Fin 4 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hfg : ∀ b ∈ innerBonds D m, |f b.1 b.2| ≤ κ * g b.1 b.2) (hg : ∀ b ∈ innerBonds D m, 0 ≤ g b.1 b.2) :
    weightedScaleNorm D p θ P m f ≤ κ * weightedScaleNorm D p θ P m g := by
  refine le_trans (finsetLpNorm_mono hP _ fun b hb => ?_) (finsetLpNorm_const_mul_le hP _ _ hκ)
  have hw := scaleWeight_pos hodd p θ m b.1
  rw [abs_mul, abs_of_pos hw, abs_mul, abs_mul, abs_of_pos hw, abs_of_nonneg hκ, abs_of_nonneg (hg b hb)]
  linarith [mul_le_mul_of_nonneg_left (hfg b hb) hw.le]
/-- The two variations carry inverse weights. Their product has no weight, at
both the base scale and every later scale. -/
private theorem weighted_product_le (hodd : Odd F.blockSide) {D : Finset F.Cell} {p : F.Site 0} {θ X Y k : ℝ} {j : ℕ}
    {f g : F.Site j → Fin 4 → ℝ} (hk : 0 ≤ k) (hf : weightedScaleNorm D p θ 4 j f ≤ X) (hg : weightedScaleNorm D p
    (-θ) 4 j g ≤ Y) : finsetLpNorm 2 (innerBonds D j) (fun c => k * (f c.1 c.2 * g c.1 c.2)) ≤ k * (X * Y) := by
  have e (c : F.Site j × Fin 4) : f c.1 c.2 * g c.1 c.2 =
      (scaleWeight p θ j c.1 * f c.1 c.2) * (scaleWeight p (-θ) j c.1 * g c.1 c.2) := by
    rw [mul_mul_mul_comm, scaleWeight_mul_scaleWeight_neg hodd, one_mul]
  simp only [e]; unfold weightedScaleNorm at hf hg
  exact lp_scale_bound (by decide) hk ((finsetLpNorm_two_mul_le _ _ _).trans
    (mul_le_mul hf hg (finsetLpNorm_nonneg _ _ _) ((finsetLpNorm_nonneg _ _ _).trans hf)))
-- Sums
theorem sum_mul_le_finsetLpNorm_two_mul {ι : Type} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤ finsetLpNorm 2 s f * finsetLpNorm 2 s g := by
  rw [finsetLpNorm_two_eq_sqrt, finsetLpNorm_two_eq_sqrt]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
structure FourDeviationBalls (R : F.FieldChain) (D : Finset F.Cell) (W₀ W₁ W₂ W₃ : ComplexChainChart F)
    (C₀ s η : ℝ) : Prop where
  near : ContoursNearUnit R D C₀ s
  ball₀ : DeviationBall R D W₀ η
  ball₁ : DeviationBall R D W₁ η
  ball₂ : DeviationBall R D W₂ η
  ball₃ : DeviationBall R D W₃ η
  const_pos : 0 < C₀
  scale_pos : 0 < s
  radius_nonneg : 0 ≤ η
  nine_radius_le_one : 9 * η ≤ 1
  spread_le : C₀ * s ≤ 1 / 64
  lt_hullBallRadius : 24 * (6 * (hullBondCount F.blockSide * η) + C₀ * s) < hullBallRadius F.blockSide
  lipschitz_small : 12 * (200000 * (F.blockSide : ℝ) ^ 2) * (6 * (hullBondCount F.blockSide * η) + C₀ * s) ≤ 1
def deviationFirstDiff (R : F.FieldChain) (W W' : ComplexChainChart F) (m : ℕ) : F.Site m → Fin 4 → ℝ :=
  fun z d => ‖(levelDeviation R W' m - levelDeviation R W m) z d‖
def deviationSecondDiff (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F) (m : ℕ) : F.Site m → Fin 4 → ℝ :=
  fun z d => ‖(levelDeviation R W₃ m - levelDeviation R W₁ m - levelDeviation R W₂ m + levelDeviation R W₀ m) z d‖
theorem FourDeviationBalls.at_bond {R : F.FieldChain} {D : Finset F.Cell} {W₀ W₁ W₂ W₃ : ComplexChainChart F}
    {C₀ s η : ℝ} (h : FourDeviationBalls R D W₀ W₁ W₂ W₃ C₀ s η) (hodd : Odd F.blockSide) {m : ℕ}
    (hm : m < F.top) {c : F.Site (m + 1) × Fin 4} (hc : c ∈ innerBonds D (m + 1)) :
    FourBondBounds R W₀ W₁ W₂ W₃ c (C₀ * s) (2 * (hullBondCount F.blockSide * η)) := by
  have hn := h.radius_nonneg
  have hH := mul_nonneg (hullBondCount_nonneg F.blockSide) hn
  have hN {W : ComplexChainChart F} (hw : DeviationBall R D W η) :
      bondHullNorm c (levelDeviation R W m) ≤ 2 * (hullBondCount F.blockSide * η) :=
    (hw.bondHullNorm_le hodd hn hm hc).trans (by linarith)
  have he : 3 * (2 * (hullBondCount F.blockSide * η)) = 6 * (hullBondCount F.blockSide * η) := by ring
  refine ⟨mul_pos h.const_pos h.scale_pos, h.spread_le, ?_, by positivity,
    by rw [he]; exact h.lt_hullBallRadius, by rw [he]; exact h.lipschitz_small,
    hN h.ball₀, hN h.ball₁, hN h.ball₂, hN h.ball₃,
    h.ball₀.bondHullNorm_sub_le h.ball₁ hodd hn hm hc,
    h.ball₀.bondHullNorm_sub_le h.ball₂ hodd hn hm hc⟩
  exact @fun g hg π => (h.near m hm c hc g hg π).trans (contourSpread_le hodd h.const_pos.le h.scale_pos.le m)
private theorem secondDiffSource_nonneg (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F)
    (j : ℕ) (y : F.Site (j + 1)) (d : Fin 4) : 0 ≤ secondDiffSource R W₀ W₁ W₂ W₃ j y d := by
  have h₁ := bondHullNorm_nonneg (y, d) (levelDeviation R W₁ j - levelDeviation R W₀ j)
  have h₂ := bondHullNorm_nonneg (y, d) (levelDeviation R W₂ j - levelDeviation R W₀ j)
  unfold secondDiffSource; positivity
theorem FourDeviationBalls.propagate_second_difference {R : F.FieldChain} {D : Finset F.Cell}
    {W₀ W₁ W₂ W₃ : ComplexChainChart F} {C₀ s η S : ℝ}
    (h : FourDeviationBalls R D W₀ W₁ W₂ W₃ C₀ s η) (hodd : Odd F.blockSide)
    (h2 : 2 ≤ F.blockSide) (p : F.Site 0) (hS0 : 0 ≤ S)
    (hfac : 4 * secondDiffFactor F.blockSide C₀ s η * hullFactor F.blockSide ≤ 1)
    (hS : ∀ m, m + 1 < F.top → weightedScaleNorm D p 0 2 (m + 1) (secondDiffSource R W₀ W₁ W₂ W₃ m) ≤ S)
    (m : ℕ) (hm : m < F.top) : weightedScaleNorm D p 0 2 m (deviationSecondDiff R W₀ W₁ W₂ W₃ m) ≤
      4 * (weightedScaleNorm D p 0 2 0 (deviationSecondDiff R W₀ W₁ W₂ W₃ 0) + S) := by
  have hη := h.radius_nonneg
  have hcoeff : 0 ≤ secondDiffFactor F.blockSide C₀ s η := by
    have hH := hullBondCount_nonneg F.blockSide
    have hC := h.const_pos; have hs := h.scale_pos
    unfold secondDiffFactor; positivity
  refine weightedScaleNorm_le_of_small_feedback hodd h2 D p (θ := 0) (by norm_num)
    (deviationSecondDiff R W₀ W₁ W₂ W₃) (secondDiffSource R W₀ W₁ W₂ W₃)
    (fun _ _ _ => secondDiffFactor F.blockSide C₀ s η) (fun _ _ _ => norm_nonneg _) ?_ hcoeff hS0
    2 (Or.inr rfl) (fun _ _ => (finsetLpNorm_scale (by decide : 0 < 2) _ _ hcoeff).le) hS hfac m hm
  · intro j hj c hc
    have hsum (x y z : ComplexifiedQuaternions.ComplexQuat) (hx : ‖x - 1‖ ≤ η) (hy : ‖y - 1‖ ≤ η) (hz : ‖z - 1‖ ≤ η) :
        ‖x + y - z‖ ≤ 1 + 9 * η := by
      rw [show x + y - z = (x - 1) + (y - 1) - (z - 1) + 1 by abel]
      have ht := norm_add_le ((x - 1) + (y - 1) - (z - 1)) 1; rw [CStarRing.norm_one] at ht
      linarith [norm_sub_le ((x - 1) + (y - 1)) (z - 1), norm_add_le (x - 1) (y - 1)]
    have hstep := norm_levelDeviation_succ_second_diff_le hodd (by omega : j + 1 ≤ F.top)
      R W₀ W₁ W₂ W₃ (h.at_bond hodd (by omega : j < F.top) hc) (τ := 9 * η) (by positivity) h.nine_radius_le_one
      (hsum _ _ _ (h.ball₁.norm_source_sub_one_le j hj c hc)
        (h.ball₂.norm_source_sub_one_le j hj c hc) (h.ball₀.norm_source_sub_one_le j hj c hc))
    rw [show secondDiffFactor F.blockSide C₀ s η = 9 * η + 2 * (12 * (200000 * (F.blockSide : ℝ) ^ 2) *
      (3 * (2 * (hullBondCount F.blockSide * η)) + C₀ * s)) by unfold secondDiffFactor; ring]
    exact hstep
-- Lower Sum
theorem scaleWeight_mul_bondHullSum_le {D : Finset F.Cell} (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    {m : ℕ} (hm : m < F.top)
    (p : F.Site 0) (P : ℕ) (hP : 1 ≤ P) {g : F.Site m → Fin 4 → ℝ} (hg : ∀ x d, 0 ≤ g x d) {T : ℝ}
    (hT : weightedScaleNorm D p θ P m g ≤ T) {c : F.Site (m + 1) × Fin 4} (hc : c ∈ innerBonds D (m + 1)) :
    scaleWeight p θ (m + 1) c.1 * bondHullSum c g ≤ hullFactor F.blockSide * T := by
  have h1 := weightedScaleNorm_bondHullSum_le (D := D) hodd hθ hm p P hP hg
  have h2 := abs_le_finsetLpNorm hP (s := innerBonds D (m + 1))
    (fun b => scaleWeight p θ (m + 1) b.1 * bondHullSum (b.1, b.2) g) hc
  exact (le_abs_self _).trans (h2.trans (h1.trans (mul_le_mul_of_nonneg_left hT (hullFactor_nonneg _))))
theorem sum_sq_eq_finsetLpNorm_two_sq {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ^ 2 = finsetLpNorm 2 s f ^ 2 := by
  rw [finsetLpNorm_two_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
theorem mem_lowerBonds {D : Finset F.Cell} {x : Σ m : ℕ, F.Site (m + 1) × Fin 4} (hx : x ∈ lowerBonds D) :
    x.1 + 1 < F.top ∧ x.2 ∈ innerBonds D (x.1 + 1) := by
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hx
  have := Finset.mem_range.1 h1; exact ⟨by omega, h2⟩
def HullEstimates (D : Finset F.Cell) (R : F.FieldChain) (W₀ W₁ W₂ W₃ : ComplexChainChart F)
    (p : F.Site 0) (θ K₁ K₂ K₁₂ : ℝ) : Prop :=
  ∀ j, j < F.top → ∀ c ∈ innerBonds D (j + 1),
    scaleWeight p θ (j + 1) c.1 * bondHullSum c (deviationFirstDiff R W₀ W₁ j) ≤ K₁ ∧
    scaleWeight p (-θ) (j + 1) c.1 * bondHullSum c (deviationFirstDiff R W₀ W₂ j) ≤ K₂ ∧
    bondHullSum c (deviationSecondDiff R W₀ W₁ W₂ W₃ j) ≤ K₁₂ ∧
    bondHullSum c (deviationFirstDiff R W₀ W₁ j) * bondHullSum c (deviationFirstDiff R W₀ W₂ j) ≤ K₁ * K₂

end YangMills.Construction.ComplexCells

namespace YangMills.Construction
open scoped Matrix.Norms.L2Operator
open BlockAverages ComplexDifferences LevelRecursion ComplexCells ComplexLevels ComplexContours HullBounds
  ComplexRemainders ComplexPlaquettes ComplexifiedQuaternions FiniteDifferences
-- Uniform constants for differences along two weighted directions, real or complex.
def CellBounds.secondDiffConst (H K : ℝ) : ℝ := 4 * (8256 + (128 * K * (H * 24) ^ 2 + 6 * 8256 + 8 * (H * 24)))
def LowerLevelTerms.levelSecondConst (L : ℕ) : ℝ := CellBounds.secondDiffConst (hullFactor L) (200000 * (L : ℝ) ^ 2)

namespace CellSources
theorem complexChartField_zero (R : F.FieldChain) (W : ComplexChainChart F) :
    complexChartField R W 0 = expField (R 0) (baseSource W) := rfl
theorem levelDeviation_zero (R : F.FieldChain) (W : ComplexChainChart F) (x : F.Site 0) (i : Fin 4) :
    levelDeviation R W 0 x i = unitExp (baseSource W x i) - 1 := by
  simp only [levelDeviation, linkDeviation, complexChartField, mul_assoc, ofUnit_mul_inv, mul_one]; rfl
private theorem lp_unitExp {ι : Type} {P : ℕ} (hP : 1 ≤ P) {s : Finset ι} {f : ι → ComplexQuat} {r : ℝ}
    (hf : finsetLpNorm P s (fun x => ‖f x‖) ≤ r) (hr : r ≤ 1 / 8000) :
    finsetLpNorm P s (fun x => ‖unitExp (f x) - 1‖) ≤ 2 * r := by
  refine (finsetLpNorm_mono hP _ fun x hx => ?_).trans (lp_scale_bound (c := 2) hP (by norm_num) hf)
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
  exact norm_unitExp_sub_one_le ((le_of_finsetLpNorm_le hP hf hx).trans (by linarith))

theorem deviationBall_of_finsetLpNorm_le {R : F.FieldChain} {D : Finset F.Cell}
    {W : ComplexChainChart F} {B₀ : ℝ} (hlev : levelDeviationEstimate D R W (2 * B₀))
    (h0 : finsetLpNorm 4 (innerBonds D 0) (fun b => ‖baseSource W b.1 b.2‖) ≤ B₀) (hm : finsetLpNorm 2
    (lowerBonds D) (fun x => ‖upperSource W x‖) ≤ B₀) (hsmall : B₀ ≤ 1 / 8000) : DeviationBall R D W (8 * B₀) := by
  have hg : finsetLpNorm 4 (innerBonds D 0) (fun b => ‖levelDeviation R W 0 b.1 b.2‖) ≤ 2 * B₀ := by
    simp only [levelDeviation_zero]
    exact lp_unitExp (s := innerBonds D 0) (f := fun b => baseSource W b.1 b.2) (by decide) h0 hsmall
  have hs : finsetLpNorm 2 (lowerBonds D) (fun x => ‖levelSource W x.1 x.2.1 x.2.2 - 1‖) ≤ 2 * B₀ :=
    lp_unitExp (P := 2) (s := lowerBonds D) (f := upperSource W) (by decide) hm hsmall
  refine ⟨fun b hb => (le_of_finsetLpNorm_le (by decide) h0 hb).trans hsmall,
    fun x hx => (le_of_finsetLpNorm_le (by decide) hm hx).trans hsmall, @fun m h => ?_, hs.trans (by linarith)⟩
  have hsrc (j : ℕ) (hj : j + 1 ≤ F.depth) := (finsetLpNorm_level_le_lowerBonds
    (D := D) (m := j) (Nat.lt_succ_of_le hj) (fun x => ‖levelSource W x.1 x.2.1 x.2.2 - 1‖)).trans hs
  exact (hlev hg F.depth (Nat.le_succ _) hsrc m (Nat.le_of_lt_succ h)).trans_eq (by ring)
-- Bounds
def lowerScaleWeight (p : F.Site 0) (θ : ℝ) (x : Σ m : ℕ, F.Site (m + 1) × Fin 4) : ℝ :=
  scaleWeight p θ (x.1 + 1) x.2.1
/-- Source control is needed separately on each level. This covers both
    aggregate complex sources and uniformly bounded real directions. -/
structure SourceDifferenceBounds (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ)
    (W W' : ComplexChainChart F) (A : ℝ) : Prop where
  base : weightedScaleNorm D p θ 4 0 (fun x i => ‖baseSource W' x i - baseSource W x i‖) ≤ A
  level : ∀ m, m + 1 < F.top → weightedScaleNorm D p θ 2 (m + 1)
    (fun y d => ‖upperSource W' ⟨m, (y, d)⟩ - upperSource W ⟨m, (y, d)⟩‖) ≤ A

theorem weightedScaleNorm_deviationFirstDiff_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    {D : Finset F.Cell} (hD : D.card ≤ 81) (p : F.Site 0)
    {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {R : F.FieldChain} {W W' : ComplexChainChart F} {C₀ s η : ℝ}
    (hC : 0 < C₀) (hs : 0 < s) (hnear : ContoursNearUnit R D C₀ s) (hb : DeviationBall R D W η)
    (hb' : DeviationBall R D W' η) (hη0 : 0 ≤ η) (hη1 : η < 1) (hσ : C₀ * s ≤ 1 / 64)
    (hsm : 3 * (2 * (hullBondCount F.blockSide * η) + C₀ * s) < hullBallRadius F.blockSide)
    (hfac : 4 * firstDiffFactor F.blockSide C₀ s η * hullFactor F.blockSide ≤ 1)
    {A : ℝ} (src : SourceDifferenceBounds D p θ W W' A) (m : ℕ) (hm : m < F.top) :
    weightedScaleNorm D p θ 4 m (deviationFirstDiff R W W' m) ≤ 24 * A := by
  have hA0 := (finsetLpNorm_nonneg _ _ _).trans src.base
  have hS (m) (hm : m + 1 < F.top) : weightedScaleNorm D p θ 2 (m + 1)
      (fun y d => 2 * ‖levelSource W' m y d - levelSource W m y d‖) ≤ 4 * A := by
    refine (weightedScaleNorm_le_mul hodd p θ (by norm_num) (m + 1) (κ := 4) (by norm_num)
      (g := fun y d => ‖upperSource W' ⟨m, (y, d)⟩ - upperSource W ⟨m, (y, d)⟩‖)
      (fun c hc => ?_) (fun _ _ => norm_nonneg _)).trans ?_
    · have hx := mem_lowerBonds hm hc
      rw [abs_of_nonneg (by positivity),
        show levelSource W' m c.1 c.2 = unitExp (upperSource W' ⟨m, c⟩) from rfl,
        show levelSource W m c.1 c.2 = unitExp (upperSource W ⟨m, c⟩) from rfl]
      linarith [norm_unitExp_sub_le ((hb.upper_le _ hx).trans (by norm_num))
        ((hb'.upper_le _ hx).trans (by norm_num))]
    · exact mul_le_mul_of_nonneg_left (src.level m hm) (by norm_num)
  have hf := weightedScaleNorm_first_diff_le hodd h2 hD p hθ hC hs hnear hb hb' hη0 hη1 (by positivity) hσ hsm
    hfac hS m hm
  refine hf.trans ?_
  suffices h0 : weightedScaleNorm D p θ 4 0 (fun z d => ‖(levelDeviation R W' 0 - levelDeviation R W 0) z d‖) ≤
      2 * weightedScaleNorm D p θ 4 0 (fun x i => ‖baseSource W' x i - baseSource W x i‖) by linarith [src.base]
  · refine weightedScaleNorm_le_mul hodd p θ (by norm_num) 0 (by norm_num) (fun b hmem => ?_) (fun _ _ => norm_nonneg _)
    rw [abs_of_nonneg (norm_nonneg _)]; simp only [Pi.sub_apply, levelDeviation_zero]
    have e : unitExp (baseSource W' b.1 b.2) - 1 - (unitExp (baseSource W b.1 b.2) - 1) =
        unitExp (baseSource W' b.1 b.2) - unitExp (baseSource W b.1 b.2) := by abel
    rw [e]
    exact norm_unitExp_sub_le ((hb.base_le b hmem).trans (by norm_num)) ((hb'.base_le b hmem).trans (by norm_num))
-- Second Bound
structure SourceParallelogram (W₀ W₁ W₂ W₃ : ComplexChainChart F) : Prop where
  base : ∀ x i, baseSource W₃ x i = baseSource W₁ x i + baseSource W₂ x i - baseSource W₀ x i
  upper : ∀ x, upperSource W₃ x = upperSource W₁ x + upperSource W₂ x - upperSource W₀ x
theorem norm_unitExp_parallelogram_le {a b c d : ComplexQuat} (hd : d = b + c - a) (ha : ‖a‖ ≤ 1 / 8000)
    (hb : ‖b‖ ≤ 1 / 8000) (hc : ‖c‖ ≤ 1 / 8000) : ‖unitExp b - unitExp a‖ ≤ 2 * ‖b - a‖ ∧ ‖unitExp c -
    unitExp a‖ ≤ 2 * ‖c - a‖ ∧ ‖unitExp d - unitExp b - unitExp c + unitExp a‖ ≤ 8256 * ‖b - a‖ * ‖c - a‖ := by
  refine ⟨norm_unitExp_sub_le (ha.trans (by norm_num)) (hb.trans (by norm_num)),
    norm_unitExp_sub_le (ha.trans (by norm_num)) (hc.trans (by norm_num)), ?_⟩
  have h1 : ‖b - a‖ ≤ 1 / 4000 := (norm_sub_le _ _).trans (by linarith)
  have h2 : ‖c - a‖ ≤ 1 / 4000 := (norm_sub_le _ _).trans (by linarith)
  have h := norm_unitExp_second_diff_le (y := a) (e₁ := b - a) (e₂ := c - a) (ha.trans (by norm_num)) h1 h2
  have e1 : a + (b - a) + (c - a) = d := hd.symm ▸ (by abel)
  rwa [e1, add_sub_cancel a b, add_sub_cancel a c] at h
theorem finsetLpNorm_le_of_le {ι : Type} {P : ℕ} (hP : 1 ≤ P) {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : finsetLpNorm P s f ≤ finsetLpNorm P s g :=
  finsetLpNorm_mono hP s fun i hi => by
    simpa only [abs_of_nonneg (hf i hi), abs_of_nonneg ((hf i hi).trans (hfg i hi))] using hfg i hi
theorem weightedScaleNorm_deviationSecondDiff_le {R : F.FieldChain} {D : Finset F.Cell}
    {W₀ W₁ W₂ W₃ : ComplexChainChart F} {C₀ s η : ℝ}
    (h : FourDeviationBalls R D W₀ W₁ W₂ W₃ C₀ s η) (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    (par : SourceParallelogram W₀ W₁ W₂ W₃) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) {A₁ A₂ : ℝ}
    (hT₁ : ∀ m, m < F.top → weightedScaleNorm D p θ 4 m (deviationFirstDiff R W₀ W₁ m) ≤ 24 * A₁)
    (hT₂ : ∀ m, m < F.top → weightedScaleNorm D p (-θ) 4 m (deviationFirstDiff R W₀ W₂ m) ≤ 24 * A₂)
    (src₁ : SourceDifferenceBounds D p θ W₀ W₁ A₁) (src₂ : SourceDifferenceBounds D p (-θ) W₀ W₂ A₂)
    (hfac : 4 * secondDiffFactor F.blockSide C₀ s η * hullFactor F.blockSide ≤ 1) (m : ℕ) (hm : m < F.top) :
    weightedScaleNorm D p 0 2 m (deviationSecondDiff R W₀ W₁ W₂ W₃ m) ≤
      LowerLevelTerms.levelSecondConst F.blockSide * (A₁ * A₂) := by
  have hθ' : |(-θ)| ≤ 1 / 8 := by rwa [abs_neg]
  have hF0 := hullFactor_nonneg F.blockSide
  set K₁ := hullFactor F.blockSide * (24 * A₁) with hK₁
  set K₂ := hullFactor F.blockSide * (24 * A₂) with hK₂
  have hA₁0 := (finsetLpNorm_nonneg _ _ _).trans src₁.base
  have hA₂0 := (finsetLpNorm_nonneg _ _ _).trans src₂.base
  set S₂ := 128 * (200000 * (F.blockSide : ℝ) ^ 2) * (K₁ * K₂) + 6 * 8256 * (A₁ * A₂) + 4 * (A₁ * K₂) +
    4 * (K₁ * A₂) with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  have hS (m) (hm : m + 1 < F.top) : weightedScaleNorm D p 0 2 (m + 1) (secondDiffSource R W₀ W₁ W₂ W₃ m) ≤ S₂ := by
    have hm' : m < F.top := by omega
    have hn₁ := (weightedScaleNorm_bondHullSum_le (D := D) hodd hθ hm' p 4 (by norm_num)
      (g := deviationFirstDiff R W₀ W₁ m) (fun _ _ => norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hT₁ m hm') hF0)
    have hn₂ := (weightedScaleNorm_bondHullSum_le (D := D) hodd hθ' hm' p 4 (by norm_num)
      (g := deviationFirstDiff R W₀ W₂ m) (fun _ _ => norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hT₂ m hm') hF0)
    let q₁ (y : F.Site (m + 1)) (d : Fin 4) := ‖upperSource W₁ ⟨m, (y, d)⟩ - upperSource W₀ ⟨m, (y, d)⟩‖
    let q₂ (y : F.Site (m + 1)) (d : Fin 4) := ‖upperSource W₂ ⟨m, (y, d)⟩ - upperSource W₀ ⟨m, (y, d)⟩‖
    have hq₁ : weightedScaleNorm D p θ 4 (m + 1) q₁ ≤ A₁ := (finsetLpNorm_four_le_two _ _).trans (src₁.level m hm)
    have hq₂ : weightedScaleNorm D p (-θ) 4 (m + 1) q₂ ≤ A₂ := (finsetLpNorm_four_le_two _ _).trans (src₂.level m hm)
    rw [weightedScaleNorm_zero_weight, hS₂]
    let u₁ : F.Site (m + 1) × Fin 4 → ℝ := fun c => bondHullNorm c (levelDeviation R W₁ m - levelDeviation R W₀ m)
    let u₂ : F.Site (m + 1) × Fin 4 → ℝ := fun c => bondHullNorm c (levelDeviation R W₂ m - levelDeviation R W₀ m)
    have hP : 1 ≤ (2 : ℕ) := by decide
    refine (finsetLpNorm_le_of_le hP (fun b _ => secondDiffSource_nonneg R W₀ W₁ W₂ W₃ m b.1 b.2) ?_).trans
      (lp_add_bound hP (lp_add_bound hP (lp_add_bound hP (weighted_product_le hodd (by positivity) hn₁ hn₂)
        (weighted_product_le hodd (by norm_num) hq₁ hq₂))
        (weighted_product_le hodd (by norm_num) hq₁ hn₂))
        (weighted_product_le hodd (by norm_num) hn₁ hq₂))
    intro c hc; have hu₁ : 0 ≤ u₁ c := bondHullSum_nonneg _ fun _ _ => norm_nonneg _
    have hu₂ : 0 ≤ u₂ c := bondHullSum_nonneg _ fun _ _ => norm_nonneg _
    have hx := mem_lowerBonds hm hc
    obtain ⟨h₁, h₂, h₁₂⟩ := norm_unitExp_parallelogram_le (par.upper ⟨m, c⟩)
      (h.ball₀.upper_le _ hx) (h.ball₁.upper_le _ hx) (h.ball₂.upper_le _ hx)
    let E W := unitExp (upperSource W ⟨m, c⟩)
    change 128 * (200000 * (F.blockSide : ℝ) ^ 2) * u₁ c * u₂ c + 6 * ‖E W₃ - E W₁ - E W₂ + E W₀‖ +
      2 * ‖E W₁ - E W₀‖ * u₂ c + 2 * ‖E W₂ - E W₀‖ * u₁ c ≤ 128 * (200000 * (F.blockSide : ℝ) ^ 2) * (u₁ c * u₂ c) +
      6 * 8256 * (q₁ c.1 c.2 * q₂ c.1 c.2) + 4 * (q₁ c.1 c.2 * u₂ c) + 4 * (u₁ c * q₂ c.1 c.2)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hu₂, mul_le_mul_of_nonneg_right h₂ hu₁, h₁₂]
  refine (h.propagate_second_difference hodd h2 p hS₂0 hfac hS m hm).trans ?_
  suffices h0 : weightedScaleNorm D p 0 2 0 (fun z d =>
        ‖(levelDeviation R W₃ 0 - levelDeviation R W₁ 0 - levelDeviation R W₂ 0 + levelDeviation R W₀ 0) z d‖) ≤
      8256 * (A₁ * A₂) by
    refine (mul_le_mul_of_nonneg_left (add_le_add h0 le_rfl) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
    rw [hS₂, hK₁, hK₂, LowerLevelTerms.levelSecondConst, CellBounds.secondDiffConst]; ring
  · rw [weightedScaleNorm_zero_weight]
    refine (finsetLpNorm_le_of_le (by decide) (fun b _ => norm_nonneg _) ?_).trans
      (weighted_product_le hodd (by norm_num) src₁.base src₂.base)
    intro b hb
    obtain ⟨-, -, q⟩ := norm_unitExp_parallelogram_le (par.base b.1 b.2) (h.ball₀.base_le b hb)
      (h.ball₁.base_le b hb) (h.ball₂.base_le b hb)
    simp only [Pi.add_apply, Pi.sub_apply, levelDeviation_zero]
    refine le_trans (le_of_eq ?_) (q.trans_eq (mul_assoc _ _ _))
    congr 1; abel
end CellSources
end YangMills.Construction

section
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.PlaquettesNearCell
open BlockAverages LevelRecursion ComplexPlaquettes ComplexCells HullBounds BlockLines LatticePaths
  WeightedAverages.Chains LatticeFractionalIntegration ComplexifiedQuaternions FiniteDifferences
theorem plaquette_in_ball_of_corner (hL : Odd F.blockSide)
    {S : Finset F.Cell} {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0)
    {x : F.Site 0} (hx : x ∈ plaquetteCorners p) : p ∈ innerPlaquettes (cellBall S (enclosingCell x) 1) 0 := by
  obtain ⟨-, hlt, hsub⟩ := Finset.mem_filter.1 hp
  obtain ⟨a, ha, hbit⟩ := corner_offset hlt.ne hx
  have near : plaquetteCorners p ⊆ sitesOfCells (cellBall S (enclosingCell x) 1) 0 := fun {y} hy => by
    obtain ⟨b, hb, hbit'⟩ := corner_offset hlt.ne hy
    obtain ⟨o, ho, hxo⟩ := exists_offset_from_enclosingCell hL x
    refine (sitesOfCells_iff_enclosingCell_mem hL).2 (Finset.mem_filter.2 ⟨enclosingCell_mem hL (hsub hy), ?_⟩)
    have eq : y = cellCentre 0 (enclosingCell x) + siteOfCoords 0 (o + (b - a)) := by
      rw [BlockAverages.siteOfCoords_add, ← add_assoc, ← hxo, ha, hb, add_assoc,
        ← BlockAverages.siteOfCoords_add, add_comm a, sub_add_cancel]
    rw [cellSupDist_comm, eq]; refine PatchPoints.cellSupDist_enclosingCell_shift_le hL _ ho fun i => ?_
    have hn : (0 : ℤ) < (F.blockSide : ℤ) ^ (F.top - 0) := pow_pos (by exact_mod_cast hL.pos) _
    have h₁ := hbit i; have h₂ := hbit' i
    rw [Pi.sub_apply, Nat.cast_one, one_mul, abs_le]
    constructor <;> omega
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨near (by simp [plaquetteCorners]), by simp⟩, hlt, near⟩

theorem plaquette_in_cellBall (hL : Odd F.blockSide) {S : Finset F.Cell} {z : F.Cell}
    {q : F.Site 0 × Fin 4 × Fin 4} (hq : q ∈ plaquettesOver S {z} 0) : q ∈ innerPlaquettes (cellBall S z 1) 0 := by
  obtain ⟨hp, hc⟩ := Finset.mem_filter.1 hq; rw [← Finset.mem_singleton.1 hc]
  exact plaquette_in_ball_of_corner hL hp (by simp [plaquetteCorners])
-- Weights
end YangMills.Construction.PlaquettesNearCell
namespace YangMills.Construction.PlaquetteTerms
open BlockAverages LevelRecursion WeightedAverages.Chains
def plaquetteLinks (q : F.Site 0 × Fin 4 × Fin 4) : Fin 4 → F.Site 0 × Fin 4 :=
  ![(q.1, q.2.1), (q.1 + unitStep 0 q.2.1, q.2.2), (q.1 + unitStep 0 q.2.2, q.2.1), (q.1, q.2.2)]
theorem plaquetteLinks_mem {D : Finset F.Cell} {q : F.Site 0 × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes D 0)
    (i : Fin 4) : plaquetteLinks q i ∈ innerBonds D 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hq
  fin_cases i <;> simp [plaquetteLinks, h₀, h₁, h₂, h₃]
theorem plaquetteLinks_injective (i : Fin 4) :
    Function.Injective (fun q : F.Site 0 × Fin 4 × Fin 4 => (plaquetteLinks q i, q.2)) := by
  rintro ⟨x, μ, ν⟩ ⟨x', μ', ν'⟩ h; simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl, rfl⟩ := h; have h := congrArg Prod.fst h1
  fin_cases i <;> simp [plaquetteLinks] at h <;> rw [h]
theorem scaleWeight_le_two_mul_plaquetteLinks (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (p : F.Site 0)
    (q : F.Site 0 × Fin 4 × Fin 4) (i : Fin 4) :
    scaleWeight p θ 0 q.1 ≤ 2 * scaleWeight p θ 0 (plaquetteLinks q i).1 := by
  have same : scaleWeight p θ 0 q.1 ≤ 2 * scaleWeight p θ 0 q.1 := by linarith only [scaleWeight_pos hodd p θ 0 q.1]
  have step (k : Fin 4) := scaleRadius_rpow_le_step hodd.pos (hθ.trans (by norm_num)) p q.1 (k, true)
  fin_cases i
  · exact same
  · exact step q.2.1
  · exact step q.2.2
  · exact same
end YangMills.Construction.PlaquetteTerms

namespace YangMills.Construction.PlaquettesNearCell
open BlockAverages LevelRecursion ComplexPlaquettes ComplexCells HullBounds BlockLines LatticePaths
  WeightedAverages.Chains LatticeFractionalIntegration ComplexifiedQuaternions FiniteDifferences PlaquetteTerms
variable {S : Finset F.Cell} {z : F.Cell}
-- Sum
/-- A weighted pullback along one edge costs at most 2 times a factor accounting
for the sixteen choices of directions. In the fourth norm that factor is two. -/
theorem weighted_bondTerm_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (p : F.Site 0) {θ : ℝ} {P : ℕ} (hP : 1 ≤ P)
    {K : ℝ} (hK : 0 ≤ K) (hcard : 16 ≤ K ^ P) (Q : Finset (F.Site 0 × Fin 4 × Fin 4)) (G : F.Site 0 → Fin 4 → ℝ)
    (φ : F.Site 0 × Fin 4 × Fin 4 → F.Site 0 × Fin 4) (hinj : ∀ q q', q.2 = q'.2 → φ q = φ q' → q = q') (hmap : ∀ q ∈
    Q, φ q ∈ innerBonds D 0) (hw : ∀ q ∈ Q, scaleWeight p θ 0 q.1 ≤ 2 * scaleWeight p θ 0 (φ q).1) : finsetLpNorm P Q
    (fun q => scaleWeight p θ 0 q.1 * G (φ q).1 (φ q).2) ≤ 2 * K * weightedScaleNorm D p θ P 0 G := by
  let g (b : F.Site 0 × Fin 4) := |scaleWeight p θ 0 b.1 * G b.1 b.2| ^ P
  have hg (b) : 0 ≤ g b := by unfold g; positivity
  have incidence : ∑ q ∈ Q, g (φ q) ≤ 16 * ∑ b ∈ innerBonds D 0, g b := by
    simpa using PlaquetteIncidence.sum_comp_le_card_mul_sum Q (innerBonds D 0) φ g hg hmap Prod.snd
      (fun q _ q' _ eqBond eqDirections => hinj q q' eqDirections eqBond)
  refine finsetLpNorm_le_of_sum_pow_le hP _ _ _ _ (by positivity) ?_; rw [mul_pow, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (incidence.trans
      (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun b _ => hg b))) (by positivity))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
  unfold g; rw [← mul_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [abs_mul, abs_mul, abs_of_pos (scaleWeight_pos hodd _ _ _ _),
    abs_of_pos (scaleWeight_pos hodd _ _ _ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw q hq) (abs_nonneg _)

theorem weighted_plaquette_sum_le (hodd : Odd F.blockSide) {D : Finset F.Cell} (p : F.Site 0) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 8) {P : ℕ} (hP : 1 ≤ P) {K : ℝ} (hK : 0 ≤ K) (hcard : 16 ≤ K ^ P)
    {Q : Finset (F.Site 0 × Fin 4 × Fin 4)} (hQ : Q ⊆ innerPlaquettes D 0) (G : F.Site 0 → Fin 4 → ℝ) :
    finsetLpNorm P Q (fun q => scaleWeight p θ 0 q.1 *
      ∑ i, G (plaquetteLinks q i).1 (plaquetteLinks q i).2) ≤ 8 * K * weightedScaleNorm D p θ P 0 G := by
  let term (i : Fin 4) := fun q : F.Site 0 × Fin 4 × Fin 4 =>
    scaleWeight p θ 0 q.1 * G (plaquetteLinks q i).1 (plaquetteLinks q i).2
  have h := (finsetLpNorm_sum_le hP Finset.univ Q term).trans (Finset.sum_le_sum fun i _ =>
    weighted_bondTerm_le hodd p hP hK hcard Q G (fun q => plaquetteLinks q i)
      (fun _ _ eqdir eqbond => plaquetteLinks_injective i (Prod.ext eqbond eqdir))
      (fun _ hq => plaquetteLinks_mem (hQ hq) i) (fun q _ => scaleWeight_le_two_mul_plaquetteLinks hodd hθ p q i))
  simp only [Finset.mul_sum, term] at h ⊢; refine h.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem finsetLpNorm_plaquetteSourceNorm_le (hodd : Odd F.blockSide)
    (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (P : ℕ) (hP : 1 ≤ P) (e : F.Site 0 → Fin 4 → ComplexQuat) :
    finsetLpNorm P (plaquettesOver S {z} 0) (fun q => scaleWeight p θ 0 q.1 * plaquetteSourceNorm q e) ≤
      128 * weightedScaleNorm (cellBall S z 1) p θ P 0 (fun x i => ‖e x i‖) := by
  have hQ : plaquettesOver S {z} 0 ⊆ innerPlaquettes (cellBall S z 1) 0 := fun _ hq => plaquette_in_cellBall hodd hq
  have h := weighted_plaquette_sum_le hodd p hθ hP (K := 16) (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega)) hQ (fun x i => ‖e x i‖)
  norm_num [plaquetteSourceNorm, plaquetteLinks, Fin.sum_univ_four] at h ⊢; exact h
-- Plaquette Sum
theorem le_weighted_product {T c1 c2 n1 n2 L Y w w' : ℝ} (h : w * w' = 1)
    (hb : T ≤ (c1 + L * n1) * (c2 + L * n2) + 64 * 2 * n1 * n2 * (Y / 2)) :
    T ≤ (w * c1 + L * (w * n1)) * (w' * c2 + L * (w' * n2)) + 64 * (((w * n1) * (w' * n2)) * Y) := by
  refine hb.trans_eq ?_
  have e1 : (w * c1 + L * (w * n1)) * (w' * c2 + L * (w' * n2)) =
      (w * w') * ((c1 + L * n1) * (c2 + L * n2)) := by ring
  rw [e1, (show ((w * n1) * (w' * n2)) * Y = (w * w') * (n1 * n2 * Y) from by ring), h]; ring
theorem sum_norm_complexPlaquetteTerm_second_diff_le (hodd : Odd F.blockSide)
    (R : F.GaugeField 0) {ξ e₁ e₂ : F.Site 0 → Fin 4 → ComplexQuat} (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    (hsm : ∀ q ∈ plaquettesOver S {z} 0,
      24 * (3 * (plaquetteSourceNorm q ξ + plaquetteSourceNorm q e₁ + plaquetteSourceNorm q e₂)) < 1 / 256) :
    ∑ q ∈ plaquettesOver S {z} 0,
        ‖complexPlaquetteTerm (expField R (ξ + e₁ + e₂)) q - complexPlaquetteTerm (expField R (ξ + e₁)) q -
          complexPlaquetteTerm (expField R (ξ + e₂)) q + complexPlaquetteTerm (expField R ξ) q‖ ≤
      (finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => scaleWeight p θ 0 q.1 * ‖covariantCurl R q e₁‖) +
          finsetLpNorm 4 (plaquettesOver S {z} 0)
              (fun q => 12 * 2 *
                (3 * (plaquetteSourceNorm q ξ + plaquetteSourceNorm q e₁ + plaquetteSourceNorm q e₂))) *
            (128 * weightedScaleNorm (cellBall S z 1) p θ 4 0 (fun x i => ‖e₁ x i‖))) *
        (finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => scaleWeight p (-θ) 0 q.1 * ‖covariantCurl R q e₂‖) +
          finsetLpNorm 4 (plaquettesOver S {z} 0)
              (fun q => 12 * 2 *
                (3 * (plaquetteSourceNorm q ξ + plaquetteSourceNorm q e₁ + plaquetteSourceNorm q e₂))) *
            (128 * weightedScaleNorm (cellBall S z 1) p (-θ) 4 0 (fun x i => ‖e₂ x i‖))) +
      64 * ((128 * weightedScaleNorm (cellBall S z 1) p θ 4 0 (fun x i => ‖e₁ x i‖)) *
          (128 * weightedScaleNorm (cellBall S z 1) p (-θ) 4 0 (fun x i => ‖e₂ x i‖))) *
        finsetLpNorm 2 (plaquettesOver S {z} 0) (fun q => ‖plaquetteGap R q ξ‖ + ‖plaquetteGap R q (ξ + e₁)‖ +
          ‖plaquetteGap R q (ξ + e₂)‖ + ‖plaquetteGap R q (ξ + e₁ + e₂)‖) := by
  set Pz := plaquettesOver S {z} 0 with hPz
  have hθ' : |(-θ)| ≤ 1 / 8 := by rwa [abs_neg]
  have hpt := fun (q : F.Site 0 × Fin 4 × Fin 4) (hq : q ∈ Pz) =>
    let a0 := plaquetteSourceNorm_nonneg q ξ; let a1 := plaquetteSourceNorm_nonneg q e₁
    let a2 := plaquetteSourceNorm_nonneg q e₂
    le_weighted_product (scaleWeight_mul_scaleWeight_neg hodd p θ 0 q.1)
      (norm_complexPlaquetteTerm_second_diff_le R q (ξ := ξ) (e₁ := e₁) (e₂ := e₂)
        (t := plaquetteSourceNorm q ξ + plaquetteSourceNorm q e₁ + plaquetteSourceNorm q e₂)
        (add_nonneg (add_nonneg a0 a1) a2) (hsm q hq) ((le_add_of_nonneg_right a1).trans (le_add_of_nonneg_right a2))
        ((le_add_of_nonneg_left a0).trans (le_add_of_nonneg_right a2))
        (le_add_of_nonneg_left (add_nonneg a0 a1)))
  set v : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => scaleWeight p θ 0 q.1 with hv
  set v' : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => scaleWeight p (-θ) 0 q.1 with hv'
  set Lp : F.Site 0 × Fin 4 × Fin 4 → ℝ :=
    fun q => 12 * 2 * (3 * (plaquetteSourceNorm q ξ + plaquetteSourceNorm q e₁ + plaquetteSourceNorm q e₂))
      with hLp
  set Ys : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => ‖plaquetteGap R q ξ‖ + ‖plaquetteGap R q (ξ + e₁)‖ +
    ‖plaquetteGap R q (ξ + e₂)‖ + ‖plaquetteGap R q (ξ + e₁ + e₂)‖ with hYs
  set n₁ : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => v q * plaquetteSourceNorm q e₁ with hn₁
  set n₂ : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => v' q * plaquetteSourceNorm q e₂ with hn₂
  set c₁ : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => v q * ‖covariantCurl R q e₁‖ with hc₁
  set c₂ : F.Site 0 × Fin 4 × Fin 4 → ℝ := fun q => v' q * ‖covariantCurl R q e₂‖ with hc₂
  refine (Finset.sum_le_sum hpt).trans ?_; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have nU₁ := finsetLpNorm_plaquetteSourceNorm_le (S := S) (z := z) hodd p hθ 4 (by norm_num) e₁
  have nU₂ := finsetLpNorm_plaquetteSourceNorm_le (S := S) (z := z) hodd p hθ' 4 (by norm_num) e₂
  have hL0 := finsetLpNorm_nonneg 4 Pz Lp
  have hs1 := sum_mul_le_finsetLpNorm_two_mul Pz (fun q => c₁ q + Lp q * n₁ q) (fun q => c₂ q + Lp q * n₂ q)
  have step (c n : F.Site 0 × Fin 4 × Fin 4 → ℝ) {U : ℝ} (hn : finsetLpNorm 4 Pz n ≤ U) :
      finsetLpNorm 2 Pz (fun q => c q + Lp q * n q) ≤ finsetLpNorm 2 Pz c + finsetLpNorm 4 Pz Lp * U :=
    (finsetLpNorm_add_le (P := 2) (by norm_num) Pz c (fun q => Lp q * n q)).trans
      (add_le_add le_rfl ((finsetLpNorm_two_mul_le Pz Lp n).trans (mul_le_mul_of_nonneg_left hn hL0)))
  have hU := (finsetLpNorm_nonneg _ _ _).trans nU₁
  have m3 := mul_le_mul (step c₁ n₁ nU₁) (step c₂ n₂ nU₂) (finsetLpNorm_nonneg _ _ _)
    (add_nonneg (finsetLpNorm_nonneg _ _ _) (mul_nonneg hL0 hU))
  have hs2 := sum_mul_le_finsetLpNorm_two_mul Pz (fun q => n₁ q * n₂ q) Ys
  have m4 := (finsetLpNorm_two_mul_le Pz n₁ n₂).trans (mul_le_mul nU₁ nU₂ (finsetLpNorm_nonneg _ _ _) hU)
  rw [mul_assoc 64]
  exact add_le_add (hs1.trans m3) (mul_le_mul_of_nonneg_left
    (hs2.trans (mul_le_mul_of_nonneg_right m4 (finsetLpNorm_nonneg _ _ _))) (by norm_num))
end YangMills.Construction.PlaquettesNearCell
end

namespace YangMills.Construction.CoordinateCutoffs
open scoped Matrix.Norms.L2Operator
open BlockAverages BlockAverages.Offsets CoordinateSeminorms BlockLines PlaquettesNearCell
structure IsCutoff (χ : F.SiteWeights) : Prop where
  nonneg : ∀ j (x : F.Site j), 0 ≤ χ j x
  le_one : ∀ j (x : F.Site j), χ j x ≤ 1
  lipschitz : ∀ (x : F.Site 0) (i : Fin 4), |χ 0 (x + unitStep 0 i) - χ 0 x| ≤ 1 / (F.blockSide : ℝ) ^ F.top
theorem abs_clamp_sub_clamp_le (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
theorem tentCutoff_isCutoff (hL : 0 < F.blockSide) (Y : F.Cell) (ρ : ℝ) : IsCutoff (tentCutoff F Y ρ) where
  nonneg _ _ := le_max_left _ _
  le_one _ _ := max_le zero_le_one (min_le_left _ _)
  lipschitz x i := by
    have hN := BlockAverages.blockScale_pos F hL
    obtain ⟨h1, h2⟩ := WeightedAverages.Chains.baseDistance_step x (i, true) (cellCentre 0 Y)
    refine (abs_clamp_sub_clamp_le _ _).trans ?_; rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le; rw [abs_le]
    have h1' : (baseDistance (x + unitStep 0 i) (cellCentre 0 Y) : ℝ) ≤ baseDistance x (cellCentre 0 Y) + 1 := by
      exact_mod_cast h1
    have h2' : (baseDistance x (cellCentre 0 Y) : ℝ) ≤ baseDistance (x + unitStep 0 i) (cellCentre 0 Y) + 1 := by
      exact_mod_cast h2
    constructor <;> linarith
theorem IsCutoff.one_sub {χ : F.SiteWeights} (h : IsCutoff χ) : IsCutoff (fun j x => 1 - χ j x) where
  nonneg j x := sub_nonneg.mpr (h.le_one j x)
  le_one j x := sub_le_self _ (h.nonneg j x)
  lipschitz x i := by simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using h.lipschitz x i
/-- Only the far edges contribute to the curl commutator. Each occurs once
per transverse direction, for both the cutoff and the exponential weight. -/
theorem sum_curl_commutator_le (R : F.GaugeField 0) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (P : Finset (F.Site 0 × Fin 4 × Fin 4)) (B : Finset (F.Site 0 × Fin 4))
    (hord : ∀ q ∈ P, q.2.1 < q.2.2) (hmem : ∀ q ∈ P, PlaquetteIncidence.edgesIn (unitStep 0) B q)
    (χ w v : F.Site 0 → ℝ) (K : ℝ) (hw : ∀ x, 0 ≤ w x)
    (hd : ∀ x i j, (x + unitStep 0 i, j) ∈ B → w x * |χ (x + unitStep 0 i) - χ x| ≤ K * v (x + unitStep 0 i)) :
    ∑ q ∈ P, (w q.1 * ‖linearizedCurl R (fun x i => χ x • u x i) q - χ q.1 • linearizedCurl R u q‖) ^ 2 ≤
      6 * K ^ 2 * ∑ b ∈ B, (v b.1 * ‖(u b.1 b.2 : ℍ[ℝ])‖) ^ 2 := by
  let A (b : F.Site 0 × Fin 4) := v b.1 * ‖(u b.1 b.2 : ℍ[ℝ])‖
  have hs := PlaquetteIncidence.sum_ordered_side_le (unitStep 0) P B (fun b => A b ^ 2)
    (fun _ => sq_nonneg _) hord hmem true
  norm_num only [Fintype.card_fin, Nat.reduceSub, Nat.cast_ofNat, if_true] at hs
  have hterm (x) (i j) (h : (x + unitStep 0 i, j) ∈ B) (g : UnitQuaternion) : w x *
    ‖(χ (x + unitStep 0 i) - χ x) • adjointAction g (u (x + unitStep 0 i) j)‖ ≤ K * A (x + unitStep 0 i, j) := by
    simp only [A, norm_smul, Real.norm_eq_abs, BlockLines.norm_adjointAction, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd x i j h) (norm_nonneg _)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * K ^ 2)).trans_eq ?_)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨_, e₁, e₂, _⟩ := hmem q hq; rw [linearizedCurl_smul]
    refine (pow_le_pow_left₀ (mul_nonneg (hw _) (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw _)).trans
        (show _ ≤ K * A (q.1 + unitStep 0 q.2.1, q.2.2) + K * A (q.1 + unitStep 0 q.2.2, q.2.1) from ?_)) 2).trans ?_
    · rw [mul_add]; exact add_le_add (hterm _ _ _ e₁ _) (hterm _ _ _ e₂ _)
    · exact (add_sq_le_two_mul _ _).trans_eq (by ring)
  · change 2 * K ^ 2 * (3 * ∑ b ∈ B, A b ^ 2) = 6 * K ^ 2 * ∑ b ∈ B, A b ^ 2; ring
theorem localNormSq_chartSmul_le (hodd : Odd F.blockSide) (S : Finset F.Cell) (R : F.FieldChain)
    {χ : F.SiteWeights} (hχ : IsCutoff χ) (A : ChainChart F) (z : F.Cell) : localNormSq S (cellBall S z 3) R
    (chartSmul χ A) (constOneWeights F) ≤ 20737 * localNormSq S (cellBall S z 4) R A (constOneWeights F) := by
  classical
  set B := cellBall S z 3 with hB; set D := cellBall S z 4 with hD
  have hBD : B ⊆ D := cellBall_mono S z (by decide : 3 ≤ 4)
  set X : ℝ := ∑ b ∈ bondsOver S D 0, ‖(A.fine b.1 b.2 : ℍ[ℝ])‖ ^ 4 with hX
  set Y : ℝ := ∑ p ∈ plaquettesOver S D 0, ‖linearizedCurl (R 0) A.fine p‖ ^ 2 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => by positivity
  set Z : ℝ := ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S D (j + 1), ‖(A.coarse j c.1 c.2 : ℍ[ℝ])‖ ^ 2 with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hLpos : 0 < F.blockSide := hodd.pos
  set N : ℝ := (F.blockSide : ℝ) ^ F.top with hN; have hN0 : 0 < N := by positivity
  -- All terms except the curl commutator contract under a cutoff.
  have cutPow {ι : Type} {P Q : Finset ι} (hPQ : P ⊆ Q) {j : ℕ} (x : ι → F.Site j) (n : ℕ) (f : ι → ℍ[ℝ]) :
      ∑ b ∈ P, ‖χ j (x b) • f b‖ ^ n ≤ ∑ b ∈ Q, ‖f b‖ ^ n := by
    refine (Finset.sum_le_sum fun b _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun b => ‖f b‖ ^ n) hPQ fun _ _ _ => by positivity)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ n; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg j _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one j _)
  have bonds (j : ℕ) : bondsOver S B j ⊆ bondsOver S D j :=
    fun _ hb => mem_bondsOver.mpr ⟨(mem_bondsOver.mp hb).1, hBD (mem_bondsOver.mp hb).2⟩
  have a1 := cutPow (bonds 0) (j := 0) Prod.fst 4 (fun b => A.fine b.1 b.2)
  have a3 := Finset.sum_le_sum (s := Finset.range (F.top - 1)) fun j _ =>
    cutPow (bonds (j + 1)) (j := j + 1) Prod.fst 2 (fun c => A.coarse j c.1 c.2)
  set T : ℝ := ∑ b ∈ innerBonds D 0, ‖(A.fine b.1 b.2 : ℍ[ℝ])‖ ^ 2 with hT
  have hsubX : ∑ b ∈ innerBonds D 0, ‖(A.fine b.1 b.2 : ℍ[ℝ])‖ ^ 4 ≤ X := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun _ _ _ => by positivity
    exact mem_bondsOver.mpr ⟨innerBonds_mono (cellBall_subset S z 4) 0 hb,
      BlockLines.enclosingCell_mem hodd (ChartCoordinates.innerBonds_ends hb).1⟩
  have hTle : T ≤ 162 * N ^ 2 * Real.sqrt X := by
    refine sum_sq_le_of_fourth_moment _ _ (by positivity) ?_ hsubX
    refine (BlockLines.card_innerBonds_real_le hodd (BlockLines.card_cellBall_le S z 4) 0).trans_eq ?_
    norm_num [hN] <;> ring
  have hmap (q) (hq : q ∈ plaquettesOver S B 0) : PlaquetteIncidence.edgesIn (unitStep 0) (innerBonds D 0) q := by
    obtain ⟨hp, hc⟩ := mem_plaquettesOver.1 hq
    have sub : cellBall S (enclosingCell q.1) 1 ⊆ D := fun {y} hy => by
      obtain ⟨hS, hdist⟩ := Finset.mem_filter.1 hy
      have hzq := (Finset.mem_filter.1 hc).2; refine Finset.mem_filter.2 ⟨hS, ?_⟩
      have := BlockAverages.PatchLocality.cellSupDist_triangle z (enclosingCell q.1) y; omega
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds
      (plaquette_in_ball_of_corner hodd hp (x := q.1) (by simp [plaquetteCorners]))
    have inc := innerBonds_mono sub 0; exact ⟨inc e₁, inc e₂, inc e₃, inc e₄⟩
  have a2 : ∑ p ∈ plaquettesOver S B 0, ‖linearizedCurl (R 0) (chartSmul χ A).fine p‖ ^ 2 ≤
      2 * Y + 20736 * Real.sqrt X := by
    let X₁ q := linearizedCurl (R 0) (chartSmul χ A).fine q
    let X₂ (q : F.Site 0 × Fin 4 × Fin 4) := χ 0 q.1 • linearizedCurl (R 0) A.fine q
    have hcomm : ∑ q ∈ plaquettesOver S B 0, ‖X₁ q - X₂ q‖ ^ 2 ≤ 6 * (1 / N) ^ 2 * T := by
      simpa only [one_mul, X₁, X₂, T, chartSmul] using sum_curl_commutator_le (R 0) A.fine (plaquettesOver S B 0)
        (innerBonds D 0) (fun _ hq => (Finset.mem_filter.1 (mem_plaquettesOver.1 hq).1).2.1)
        hmap (χ 0) (fun _ => 1) (fun _ => 1) (1 / N) (fun _ => zero_le_one)
        (fun x i _ _ => by simpa only [one_mul, mul_one] using hχ.lipschitz x i)
    have hχY : ∑ q ∈ plaquettesOver S B 0, ‖X₂ q‖ ^ 2 ≤ Y := by
      refine cutPow (P := plaquettesOver S B 0) (Q := plaquettesOver S D 0) (j := 0) ?_ Prod.fst 2
        (linearizedCurl (R 0) A.fine)
      exact fun _ hq => mem_plaquettesOver.mpr ⟨(mem_plaquettesOver.mp hq).1, hBD (mem_plaquettesOver.mp hq).2⟩
    have hpt q : ‖X₁ q‖ ^ 2 ≤ 2 * ‖X₂ q‖ ^ 2 + 2 * ‖X₁ q - X₂ q‖ ^ 2 := by
      simpa only [add_sub_cancel] using norm_add_sq_le (X₂ q) (X₁ q - X₂ q)
    refine (Finset.sum_le_sum fun q _ => hpt q).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left hχY (by norm_num))
      ((mul_le_mul_of_nonneg_left hcomm (by norm_num)).trans ?_)
    field_simp; nlinarith [mul_nonneg (sq_nonneg N) (Real.sqrt_nonneg X)]
  simp only [localNormSq, constOneWeights, one_mul]
  refine (add_le_add (add_le_add (Real.sqrt_le_sqrt a1) a2) a3).trans ?_
  change Real.sqrt X + (2 * Y + 20736 * Real.sqrt X) + Z ≤ 20737 * (Real.sqrt X + Y + Z)
  linarith only [hY0, hZ0]
theorem classWeight_zero (φ : F.Cell → ℝ) (p : F.Site 0) (j : ℕ) (x : F.Site j) :
    classWeight F φ 0 p j x = Real.exp (φ (enclosingCell x)) := by simp [classWeight]
theorem invertedWeights_classWeight (φ : F.Cell → ℝ) (p : F.Site 0) :
    invertedWeights (classWeight F φ 0 p) = classWeight F (fun y => -φ y) 0 p := funext fun j => funext fun x => by
  simp only [invertedWeights, classWeight_zero, Real.exp_neg]
theorem weightedNorm_chartSmul_le (hodd : Odd F.blockSide) (S : Finset F.Cell)
    (R : F.FieldChain) {χ : F.SiteWeights} (hχ : IsCutoff χ) (A : ChainChart F) (φ : F.Cell → ℝ) (p : F.Site 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ8 : δ ≤ 1 / 8) (hφ : ∀ y y', |φ y - φ y'| ≤ δ * cellSupDist y y') :
    weightedNorm S R (chartSmul χ A) (classWeight F φ 0 p) ≤
      Real.exp 1 * (20737 * 6561) * weightedNorm S R A (classWeight F φ 0 p) := by
  set w := classWeight F φ 0 p with hw
  have hcell (z y : F.Cell) (h : cellSupDist z y ≤ 4) : |φ z - φ y| ≤ 1 / 2 := by
    refine (hφ z y).trans ((mul_le_mul_of_nonneg_left (show (cellSupDist z y : ℝ) ≤ 4 by
      exact_mod_cast h) hδ).trans ?_)
    linarith
  have hz (z) (_ : z ∈ S) : localNormSq S (cellBall S z 3) R (chartSmul χ A) w ≤
      20737 * (Real.exp 1) ^ 2 * ∑ y ∈ cellBall S z 4, localNorm S R A w y ^ 2 := by
    -- The same scale dominates the weights on the smaller ball and is within
    -- a factor of exp 1 of every weight on the larger ball.
    let c := Real.exp (φ z + 1 / 2)
    have upper : localNormSq S (cellBall S z 3) R (chartSmul χ A) w ≤
        c ^ 2 * localNormSq S (cellBall S z 3) R (chartSmul χ A) (constOneWeights F) := by
      simpa only [one_pow, one_mul] using
        BlockAverages.GeneratorMeans.localNormSq_le_of_scaled_weights_le S (cellBall S z 3) R
          (chartSmul χ A) w (constOneWeights F) 1 c (fun j x hx => by
            have h := abs_le.1 (hcell z _ ((Finset.mem_filter.1 hx).2.trans (by decide)))
            rw [one_mul, hw, classWeight_zero, constOneWeights, mul_one]
            exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith)⟩)
    have lower : c ^ 2 * localNormSq S (cellBall S z 4) R A (constOneWeights F) ≤
        (Real.exp 1) ^ 2 * localNormSq S (cellBall S z 4) R A w := by
      refine BlockAverages.GeneratorMeans.localNormSq_le_of_scaled_weights_le _ _ _ _ _ _ _ _ fun j x hx => ?_
      have h := abs_le.1 (hcell z _ (Finset.mem_filter.1 hx).2)
      rw [hw, classWeight_zero, constOneWeights, mul_one, ← Real.exp_add]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by linarith)⟩
    have hsum := localNormSq_cellBall_le_sum S z 4 R A w
    refine upper.trans ((mul_le_mul_of_nonneg_left (localNormSq_chartSmul_le hodd S R hχ A z) (sq_nonneg c)).trans ?_)
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lower.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))) (by norm_num)
  have hsq : weightedNorm S R (chartSmul χ A) w ^ 2 ≤ (Real.exp 1 * (20737 * 6561) * weightedNorm S R A w) ^ 2 := by
    rw [weightedNorm_sq]
    have hsum := Finset.sum_le_sum hz; rw [← Finset.mul_sum] at hsum
    have hball := sum_sum_cellBall_le S 4 (fun y => localNorm S R A w y ^ 2) (fun _ => sq_nonneg _)
    have hw2 : ∑ y ∈ S, localNorm S R A w y ^ 2 = weightedNorm S R A w ^ 2 :=
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hw2] at hball; refine hsum.trans ((mul_le_mul_of_nonneg_left hball (by positivity)).trans ?_)
    norm_num [mul_pow]; nlinarith [mul_nonneg (Real.exp_pos 2).le (sq_nonneg (weightedNorm S R A w))]
  exact (pow_le_pow_iff_left₀ (weightedNorm_nonneg _ _ _ _)
    (mul_nonneg (by positivity) (weightedNorm_nonneg _ _ _ _)) (by norm_num)).1 hsq
end YangMills.Construction.CoordinateCutoffs

namespace YangMills.Construction.SliceProjection
open BlockAverages CoordinateSeminorms CoordinateCutoffs GaugeMap
theorem cellwiseL4Norm_le_add_of_bond_le (S : Finset F.Cell) (w : F.Site 0 → ℝ) (hw : ∀ x, 0 ≤ w x)
    (f g h : F.Site 0 → Fin 4 → ℍ[ℝ]) (hb : ∀ b ∈ innerBonds S 0, ‖f b.1 b.2‖ ≤ ‖g b.1 b.2‖ + ‖h b.1 b.2‖) :
    cellwiseL4Norm S w f ≤ cellwiseL4Norm S w g + cellwiseL4Norm S w h := by
  simpa only [one_mul] using cellwiseL4Norm_le_mul_add S w w w f g h 1 zero_le_one hw
    (fun b hB => by
      rw [one_mul, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hb b hB) (hw _))
end YangMills.Construction.SliceProjection
end
