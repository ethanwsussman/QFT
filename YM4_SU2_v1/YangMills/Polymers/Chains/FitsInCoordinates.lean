import YangMills.Polymers.Chains.ComplexLevels
import YangMills.Polymers.Chains.WeightChains
import YangMills.Minimizers.Chains.MeansOfAPotential
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockLines
open BlockAverages
open scoped Classical
theorem mem_innerBonds_cellBall_of_endpoint (hodd : Odd F.blockSide) {S : Finset F.Cell}
    {Y : F.Cell} {j : ℕ} (hj : j ≤ F.top) {c : F.Site j × Fin 4} (hc : c ∈ innerBonds S j)
    (heq : enclosingCell c.1 = Y ∨ enclosingCell (c.1 + unitStep j c.2) = Y) : c ∈ innerBonds (cellBall S Y 1) j := by
  have he := ChartCoordinates.innerBonds_ends hc
  have hd := LumpContours.BlockLevels.cellSupDist_enclosingCell_step_le hj hodd c.1 c.2
  suffices h : cellSupDist Y (enclosingCell c.1) ≤ 1 ∧
      cellSupDist Y (enclosingCell (c.1 + unitStep j c.2)) ≤ 1 from
    ChartCoordinates.mem_innerBonds (BlockLines.mem_sitesOfCells_of_enclosingCell_mem hodd he.1
        (Finset.mem_filter.2 ⟨BlockLines.enclosingCell_mem hodd he.1, h.1⟩))
      (BlockLines.mem_sitesOfCells_of_enclosingCell_mem hodd he.2
        (Finset.mem_filter.2 ⟨BlockLines.enclosingCell_mem hodd he.2, h.2⟩))
  rcases heq with h | h
  · rw [← h, cellSupDist_self]; exact ⟨Nat.zero_le _, hd⟩
  · rw [← h, cellSupDist_self, cellSupDist_comm]; exact ⟨hd, Nat.zero_le _⟩
theorem mem_innerBonds_cellBall_of_mem_bondsOver (hL : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) {j : ℕ}
    (hj : j ≤ F.top) {b : F.Site j × Fin 4} (hb : b ∈ bondsOver S {z} j) : b ∈ innerBonds (cellBall S z 1) j := by
  obtain ⟨hc, h⟩ := Finset.mem_filter.1 hb
  exact mem_innerBonds_cellBall_of_endpoint hL hj hc (Or.inl (Finset.mem_singleton.1 h))
end YangMills.Construction.BlockLines
namespace YangMills.Construction.HullBounds
open BlockAverages LevelRecursion ComplexLevels ComplexRemainders BlockLines LatticePaths WeightedAverages
  WeightedAverages.Chains LatticeFractionalIntegration
variable {j : ℕ}
theorem bondHullSum_pow_le (hodd : Odd F.blockSide) (c : F.Site (j + 1) × Fin 4)
    {f : F.Site j → Fin 4 → ℝ} (hf : ∀ x d, 0 ≤ f x d) (n : ℕ) :
    bondHullSum c f ^ (n + 1) ≤ hullBondCount F.blockSide ^ n * bondHullSum c (fun x d => f x d ^ (n + 1)) := by
  refine (pow_sum_le_card_mul_sum_pow (s := hullOffsets F.blockSide)
    (f := fun i => f (hullBondAt c i).1 (hullBondAt c i).2) (fun _ _ => hf _ _) n).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (card_hullOffsets_le hodd) _)
    (Finset.sum_nonneg fun _ _ => pow_nonneg (hf _ _) _)
theorem sum_bondHullSum_le {D : Finset F.Cell} (hj : j < F.top) (hodd : Odd F.blockSide)
    {g : F.Site j → Fin 4 → ℝ} (hg : ∀ x d, 0 ≤ g x d) :
    ∑ c ∈ innerBonds D (j + 1), bondHullSum c g ≤ (8 + (F.blockSide : ℝ)) * ∑ b ∈ innerBonds D j, g b.1 b.2 := by
  let S := ∑ b ∈ innerBonds D j, g b.1 b.2
  let G (y : F.Site (j + 1)) := ∑ q ∈ blockBondPairs F.blockSide, g (refineSite y + siteOfCoords j q.1) q.2
  obtain ⟨a, b⟩ := sum_bond_endpoints_le (S := D) G (fun _ => Finset.sum_nonneg fun _ _ => hg _ _)
  have hG : 4 * ∑ y ∈ sitesOfCells D (j + 1), G y ≤ 4 * S :=
    mul_le_mul_of_nonneg_left (sum_blockBondPairs_le hj hodd (fun b => g b.1 b.2) (fun _ => hg _ _)) (by norm_num)
  have t := sum_lineBond_sum_le (B := D) hj hodd _ subset_rfl (fun b => g b.1 b.2) (fun _ => hg _ _)
  simp only [bondHullSum_eq_sum, Finset.sum_add_distrib]
  rw [show (8 + (F.blockSide : ℝ)) * S = 4 * S + 4 * S + F.blockSide * S by ring]
  refine add_le_add (add_le_add (a.trans hG) (b.trans hG)) ?_; simpa only [Finset.sum_product] using t
-- Scale Ratios
theorem scaleWeight_ratio_le (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {l : ℕ} (hl : l < F.top)
    (y : F.Site (l + 1)) (g : Lattice4) (hg : ∀ i, (g i).natAbs ≤ 2 * F.blockSide) (p : F.Site 0) :
    scaleWeight p θ (l + 1) y ≤ 4 * (F.blockSide : ℝ) * scaleWeight p θ l (refineSite y + siteOfCoords l g) := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have h := scaleRadius_rpow_ratio_le hodd hθ hl y g hg p
  have hx := scaleRadius_pos hodd.pos l p (refineSite y + siteOfCoords l g)
  rw [Real.div_rpow (scaleRadius_pos hodd.pos (l + 1) p y).le hx.le, div_le_iff₀ (by positivity)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 4 * F.blockSide) (by norm_num : (1 / 8 : ℝ) ≤ 1)
theorem bondHullSum_mono_of_holdsOnHull (c : F.Site (j + 1) × Fin 4) {f g : F.Site j → Fin 4 → ℝ}
    (h : HoldsOnHull c (fun x d => f x d ≤ g x d)) : bondHullSum c f ≤ bondHullSum c g := by
  exact Finset.sum_le_sum (hullBondAt_spec h)
theorem scaleWeight_holdsOnHull (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (hj : j < F.top)
    (c : F.Site (j + 1) × Fin 4) (p : F.Site 0) {g : F.Site j → Fin 4 → ℝ} (hg : ∀ x d, 0 ≤ g x d) :
    HoldsOnHull c (fun x d => scaleWeight p θ (j + 1) c.1 * g x d ≤
      4 * (F.blockSide : ℝ) * (scaleWeight p θ j x * g x d)) := by
  have key (G : Lattice4) (hG : ∀ i, (G i).natAbs ≤ 2 * F.blockSide) (d) :
    scaleWeight p θ (j + 1) c.1 * g (refineSite c.1 + siteOfCoords j G) d ≤ 4 * (F.blockSide : ℝ) *
    (scaleWeight p θ j (refineSite c.1 + siteOfCoords j G) * g (refineSite c.1 + siteOfCoords j G) d) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaleWeight_ratio_le hodd hθ hj c.1 G hG p) (hg _ _)
  refine ⟨fun h hh k _ => ⟨?_, ?_⟩, fun h hh r hr => ?_⟩
  · exact key h (BlockLines.natAbs_of_twoBlockHull hodd.pos (ColdBelowTop.mem_twoBlockHull_of_mem_centredCube hh c.2)) k
  · have e : refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j h =
        refineSite c.1 + siteOfCoords j ((F.blockSide : ℤ) • basisVector c.2 + h) := by
      rw [refineSite_add_unitStep hj, siteOfCoords_add, add_assoc]
    rw [e]
    exact key _ (BlockLines.natAbs_of_twoBlockHull hodd.pos (ColdBelowTop.smul_basisVector_add_mem_twoBlockHull hh c.2)) k
  · rw [lineBond_fst c h r, show (lineBond c h r).2 = c.2 from rfl]
    exact key _ (BlockLines.natAbs_of_twoBlockHull hodd.pos
      (add_smul_basisVector_mem_twoBlockHull hh c.2 (Finset.mem_range.1 hr).le)) c.2
def hullFactor (L : ℕ) : ℝ := 4 * (L : ℝ) * hullBondCount L
theorem _root_.YangMills.Construction.ComplexCells.hullBondCount_nonneg (L : ℕ) : 0 ≤ hullBondCount L := by
  unfold hullBondCount; positivity
theorem _root_.YangMills.Construction.ComplexCells.hullFactor_nonneg (L : ℕ) : 0 ≤ hullFactor L := by
  unfold hullFactor; positivity [_root_.YangMills.Construction.ComplexCells.hullBondCount_nonneg L]
/-- Each row contains at most 8L⁴ + L⁵ bonds. Each column contains at most
8 + L occurrences, bounded by the same number for L ≥ 1. -/
theorem weightedScaleNorm_bondHullSum_le {D : Finset F.Cell} (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    (hj : j < F.top) (p : F.Site 0) (P : ℕ) (hP : 1 ≤ P) {g : F.Site j → Fin 4 → ℝ} (hg : ∀ x d, 0 ≤ g x d) :
    weightedScaleNorm D p θ P (j + 1) (fun y d => bondHullSum (y, d) g) ≤
      hullFactor F.blockSide * weightedScaleNorm D p θ P j g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
  set W : F.Site j → Fin 4 → ℝ := fun x d => scaleWeight p θ j x * g x d with hW
  have hW0 (x d) : 0 ≤ W x d := mul_nonneg (scaleWeight_pos hodd p θ j x).le (hg x d)
  have hK := _root_.YangMills.Construction.ComplexCells.hullFactor_nonneg F.blockSide
  refine finsetLpNorm_le_of_sum_pow_le hP _ _ _ _ hK ?_
  have hone (c : F.Site (j + 1) × Fin 4) : |scaleWeight p θ (j + 1) c.1 * bondHullSum (c.1, c.2) g| ^ (n + 1) ≤
        (4 * (F.blockSide : ℝ)) ^ (n + 1) *
          (hullBondCount F.blockSide ^ n * bondHullSum c (fun x d => W x d ^ (n + 1))) := by
    have hv := scaleWeight_pos hodd p θ (j + 1) c.1
    have hs := bondHullSum_nonneg c hg
    rw [show (c.1, c.2) = c from rfl, abs_of_nonneg (by positivity)]
    have h := bondHullSum_mono_of_holdsOnHull c (scaleWeight_holdsOnHull hodd hθ hj c p hg)
    rw [bondHullSum_smul, bondHullSum_smul] at h; refine (pow_le_pow_left₀ (by positivity) h _).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (bondHullSum_pow_le hodd c hW0 n) (by positivity)
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hcol : 8 + (F.blockSide : ℝ) ≤ hullBondCount F.blockSide := by
    unfold hullBondCount
    linarith [show (1 : ℝ) ≤ (F.blockSide : ℝ) ^ 4 from one_le_pow₀ hL,
      show (F.blockSide : ℝ) ^ 1 ≤ (F.blockSide : ℝ) ^ 5 from pow_le_pow_right₀ hL (by decide)]
  have hsum := (sum_bondHullSum_le (D := D) hj hodd (g := fun x d => W x d ^ (n + 1))
    (fun x d => pow_nonneg (hW0 x d) _)).trans
    (mul_le_mul_of_nonneg_right hcol (Finset.sum_nonneg fun _ _ => pow_nonneg (hW0 _ _) _))
  refine (Finset.sum_le_sum fun c _ => hone c).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, hullFactor,
    mul_pow (4 * (F.blockSide : ℝ)) (hullBondCount F.blockSide), pow_succ (hullBondCount _), mul_assoc, mul_assoc]
  have hH : 0 ≤ hullBondCount F.blockSide := zero_le_one.trans (one_le_hullBondCount hodd)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hH _)) (by positivity)
  refine hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => ?_) hH)
  exact pow_le_pow_left₀ (hW0 b.1 b.2) (le_abs_self _) _
-- Closing
variable (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) (D : Finset F.Cell) (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    (a : (m : ℕ) → F.Site m → Fin 4 → ℝ) (b e : (m : ℕ) → F.Site (m + 1) → Fin 4 → ℝ) (ha : ∀ m x d, 0 ≤ a m x d)
    (hrec : ∀ m, m + 1 < F.top → ∀ c ∈ innerBonds D (m + 1),
      a (m + 1) c.1 c.2 ≤ lineBlockAverage (a m) c + (b m c.1 c.2 + e m c.1 c.2 * bondHullSum c (a m)))
    {ε S : ℝ} (hε0 : 0 ≤ ε) (hS0 : 0 ≤ S)
include hodd h2 D p θ hθ a b e ha hrec ε S hε0 hS0
/-- The same radius works for quartic forcing and square-summable errors.
Only the bound on the feedback multiplier depends on the exponent. -/
theorem weightedScaleNorm_le_of_small_feedback (P : ℕ) (hP : P = 4 ∨ P = 2) (hfeedback : ∀ i, i + 1 < F.top →
      finsetLpNorm 2 (innerBonds D (i + 1))
        (fun c => e i c.1 c.2 * (scaleWeight p θ (i + 1) c.1 * bondHullSum c (a i))) ≤
      ε * weightedScaleNorm D p θ P (i + 1) (fun y d => bondHullSum (y, d) (a i)))
    (hS : ∀ i, i + 1 < F.top → weightedScaleNorm D p θ 2 (i + 1) (b i) ≤ S)
    (hsmall : 4 * ε * hullFactor F.blockSide ≤ 1) (m : ℕ) (hm : m < F.top) :
    weightedScaleNorm D p θ P m (a m) ≤ 4 * (weightedScaleNorm D p θ P 0 (a 0) + S) := by
  have hP1 : 1 ≤ P := by rcases hP with rfl | rfl <;> decide
  set T := 4 * (weightedScaleNorm D p θ P 0 (a 0) + S) with hT
  have hA0 : 0 ≤ weightedScaleNorm D p θ P 0 (a 0) := finsetLpNorm_nonneg _ _ _
  have hT0 : 0 ≤ T := by positivity
  let K := hullFactor F.blockSide
  have hK0 : 0 ≤ K := by dsimp [K, hullFactor, hullBondCount]; positivity
  let source (i : ℕ) (y : F.Site (i + 1)) (d : Fin 4) := b i y d + e i y d * bondHullSum (y, d) (a i)
  have bound (i) (hi : i ≤ m) : weightedScaleNorm D p θ P i (nestedAverage (a 0) i) + 2 * (S + ε * (K * T)) ≤ T := by
    have hbase := baseTransport_norm_le hodd h2 D p hθ (a 0) (ha 0) i (hi.trans hm.le) P hP
    linarith only [hbase, hT, (mul_le_mul_of_nonneg_right hsmall hT0 : 4 * ε * K * T ≤ 1 * T)]
  refine le_trans (weightedScaleNorm_le_of_recursion hodd h2 D p hθ a ha
    (B := S + ε * (K * T)) (by positivity) P hP m hm.le (@fun i hi ih => ?_)) (bound m le_rfl)
  have hin : i + 1 < F.top := by omega
  refine ⟨source i, ?_, hrec i hin⟩
  have h1 := weightedScaleNorm_bondHullSum_le (D := D) hodd hθ (by omega : i < F.top) p P hP1 (ha i)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (ih.trans (bound i hi.le)) hK0)
  have hadd := finsetLpNorm_add_le (P := 2) (by norm_num) (innerBonds D (i + 1))
    (fun c => scaleWeight p θ (i + 1) c.1 * b i c.1 c.2)
    (fun c => e i c.1 c.2 * (scaleWeight p θ (i + 1) c.1 * bondHullSum c (a i)))
  have hproduct := (hfeedback i hin).trans (mul_le_mul_of_nonneg_left h2 hε0)
  simpa only [weightedScaleNorm, source, mul_add, mul_left_comm] using hadd.trans (add_le_add (hS i hin) hproduct)
end YangMills.Construction.HullBounds

namespace YangMills.Construction.BlockAverages
open LevelRecursion (finsetLpNorm finsetLpNorm_nonneg finsetLpNorm_add_le finsetLpNorm_scale
  finsetLpNorm_four_le_two finsetLpNorm_four_eq_sqrt_sqrt finsetLpNorm_two_eq_sqrt weightedScaleNorm scaleWeight)
open ComplexRemainders (bondHullSum bondHullSum_nonneg le_bondHullSum_of_block le_bondHullSum_of_line)
private theorem sqrt_sqrt_le_iff {a x : ℝ} (ha : 0 ≤ a) : Real.sqrt (Real.sqrt x) ≤ a ↔ x ≤ a ^ 4 := by
  rw [Real.sqrt_le_iff, and_iff_right ha, Real.sqrt_le_iff, and_iff_right (sq_nonneg a), ← pow_mul, show 2 * 2 = (4 : ℕ) from rfl]
def geometricQuarticError (F : BlockFrame) (s : ℝ) (j : ℕ) : ℝ := s * ((1 / (F.blockSide : ℝ)) ^ (F.top - (j + 1))) ^ 2

theorem geometricQuarticError_bound {F : BlockFrame} {D : Finset F.Cell} {j : ℕ} {s : ℝ} {n : ℕ} {C : ℝ}
    (hL : Odd F.blockSide) (hD : D.card ≤ n) (hs : 0 ≤ s) (hC : 0 ≤ C) (hn : ((4 * n : ℕ) : ℝ) ≤ C ^ 4) :
    finsetLpNorm 4 (innerBonds D (j + 1)) (fun _ => geometricQuarticError F s j) ≤ C * s := by
  let u : ℝ := (F.blockSide : ℝ) ^ (F.top - (j + 1))
  have hu : 1 ≤ u := one_le_pow₀ (by exact_mod_cast hL.pos)
  have hcard : ((innerBonds D (j + 1)).card : ℝ) ≤ (C * u) ^ 4 := by
    rw [mul_pow]
    exact (BlockLines.card_innerBonds_real_le hL hD _).trans (mul_le_mul_of_nonneg_right hn (by positivity))
  have he0 : 0 ≤ geometricQuarticError F s j := by unfold geometricQuarticError; positivity
  refine (LevelRecursion.finsetLpNorm_le_of_card (by decide : 0 < 4) _ _ (by positivity)
    he0 hcard (fun _ _ => (abs_of_nonneg he0).le)).trans ?_
  rw [geometricQuarticError, one_div, inv_pow]; change C * u * (s * u⁻¹ ^ 2) ≤ _
  calc
    _ = C * s * u⁻¹ := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hu)

/-- Factor the entire nonlinear contribution before applying Hölder. -/
private theorem source_bound {ι : Type} (Ω : Finset ι) (M E T : ι → ℝ) {B k K d : ℝ}
    (hk : 1 ≤ k) (hK : 0 ≤ K) (hB0 : 0 ≤ B) (hB : B ≤ d) (hc : 48 * K * k ^ 2 * d ≤ 1)
    (hM : finsetLpNorm 2 Ω M ≤ B) (hE : finsetLpNorm 4 Ω E ≤ d) (hT : finsetLpNorm 4 Ω T ≤ 4 * k * B) :
    finsetLpNorm 2 Ω (fun c => M c + K * (T c * (T c + E c + M c))) ≤ 3 / 2 * B := by
  let A := fun c => T c + E c + M c
  have hd := hB0.trans hB; have hk0 := zero_le_one.trans hk
  have hA : finsetLpNorm 4 Ω A ≤ 6 * k * d := by
    refine (finsetLpNorm_add_le (by decide : 1 ≤ 4) Ω (fun c => T c + E c) M).trans ?_
    have h1 := (finsetLpNorm_add_le (by decide : 1 ≤ 4) Ω T E).trans (add_le_add hT hE)
    have h2 := (finsetLpNorm_four_le_two Ω M).trans hM
    nlinarith only [h1, h2, hB, mul_le_mul_of_nonneg_right hk hd, mul_le_mul_of_nonneg_left hB hk0]
  have hprod := (LevelRecursion.finsetLpNorm_two_mul_le Ω T A).trans
    (mul_le_mul hT hA (finsetLpNorm_nonneg _ _ _) (by positivity))
  refine (finsetLpNorm_add_le (by decide : 1 ≤ 2) Ω M (fun c => K * (T c * A c))).trans ?_
  rw [finsetLpNorm_scale (by decide : 0 < 2) Ω _ hK]
  nlinarith only [hM, mul_le_mul_of_nonneg_left hprod hK, mul_le_mul_of_nonneg_right hc hB0]

open ComplexLevels
open scoped Matrix.Norms.L2Operator
abbrev levelDeviationEstimate {F : BlockFrame} (D : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F)
    (B : ℝ) : Prop := finsetLpNorm 4 (innerBonds D 0) (fun b => ‖levelDeviation R W 0 b.1 b.2‖) ≤ B → ∀ n : ℕ, n ≤
    F.top → (∀ j, j + 1 ≤ n → finsetLpNorm 2 (innerBonds D (j + 1)) (fun c => ‖levelSource W j c.1 c.2 - 1‖) ≤ B) →
    ∀ j, j ≤ n → finsetLpNorm 4 (innerBonds D j) (fun b => ‖levelDeviation R W j b.1 b.2‖) ≤ 4 * B

/-- Propagate the fourth moment to any requested level, including the top
when its last source is controlled. -/
theorem levelDeviation_bound (L : ℕ) (hL : Odd L) (h5 : 5 ≤ L) {C₀ : ℝ} (hC : 0 ≤ C₀) : ∃ c : ℝ, 0 < c ∧ c ≤
    1 ∧ ∀ (F : BlockFrame) (D : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (s B : ℝ), F.blockSide =
    L → D.card ≤ 81 → ContoursNearUnit R D C₀ s → 0 ≤ s → s ≤ c → 0 ≤ B → B ≤ c → levelDeviationEstimate D R W B := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  let K := 2 * (200000 * (L : ℝ) ^ 2) + 1
  have hK : 0 ≤ K := by unfold K; positivity
  set c0 : ℝ := 1 / (8192 * (L : ℝ)) with hc0
  have hc0pos : 0 < c0 := by positivity
  let k := HullBounds.hullFactor L + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left (ComplexCells.hullFactor_nonneg L)
  have hkp := zero_lt_one.trans_le hk
  let d := min (c0 / (4 * k)) (1 / (48 * K * k ^ 2 + 1))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨min (min d 1) (min (d / 5 / (C₀ + 1)) (1 / 64 / (C₀ + 1))), by positivity,
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro F D R W s B hFL hD hnear hs0 hs hB0 hBd h0 n hn hM; subst L
  obtain ⟨⟨hB,hB1⟩,_⟩ := (le_min_iff.mp hBd).imp le_min_iff.mp id
  obtain ⟨hδ,hs64⟩ := le_min_iff.mp (le_of_le_min_right hs); rw [le_div_iff₀ (by positivity)] at hδ hs64
  let a := fun (j : ℕ) (x : F.Site j) (i : Fin 4) => ‖levelDeviation R W j x i‖
  have ha (j x i) : 0 ≤ a j x i := norm_nonneg _
  rw [finsetLpNorm_four_eq_sqrt_sqrt] at h0
  have hc : 48 * K * k ^ 2 * d ≤ 1 := by
    have h := (le_div_iff₀ (by positivity)).1 (show d ≤ 1 / (48 * K * k ^ 2 + 1) from min_le_right _ _)
    nlinarith only [h, hd.le]
  have hsmall : 4 * k * B ≤ c0 := by
    have h := (le_div_iff₀ (by positivity)).1 (show B ≤ c0 / (4 * k) from hB.trans (min_le_left _ _))
    rwa [mul_comm] at h
  have bound (j) (hj : j ≤ n) : weightedScaleNorm D 0 0 4 j (nestedAverage (a 0) j) + 2 * (3 / 2 * B) ≤ 4 * B := by
    simp only [weightedScaleNorm, scaleWeight, neg_zero, Real.rpow_zero, one_mul, finsetLpNorm_four_eq_sqrt_sqrt]
    have hv := CarriedCurl.sum_nestedAverage_pow_four_le hL D (ha 0) j (hj.trans hn)
    linarith only [(Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hv)).trans h0]
  intro l hl
  suffices weightedScaleNorm D 0 0 4 l (a l) ≤ 4 * B by
    simpa only [weightedScaleNorm, scaleWeight, neg_zero, Real.rpow_zero, one_mul] using this
  refine le_trans (LevelRecursion.weightedScaleNorm_le_of_recursion hL (by omega) D 0 (θ := 0)
    (by norm_num) a ha (B := 3 / 2 * B) (by positivity) 4 (Or.inl rfl) l (hl.trans hn) ?_) (bound l hl)
  intro j hjl ih; have hj : j + 1 ≤ n := Nat.le_trans hjl hl
  let Ω := innerBonds D (j + 1); let T (c : F.Site (j + 1) × Fin 4) := bondHullSum c (a j)
  have hsumT : finsetLpNorm 4 Ω T ≤ 4 * k * B := by
    have h := HullBounds.weightedScaleNorm_bondHullSum_le (D := D) hL (θ := 0)
      (by norm_num) (by omega : j < F.top) 0 4 (by decide) (ha j)
    have ht := h.trans (mul_le_mul (show HullBounds.hullFactor F.blockSide ≤ k from
      le_add_of_nonneg_right zero_le_one) (ih.trans (bound j (by omega))) (finsetLpNorm_nonneg _ _ _) hkp.le)
    simp only [weightedScaleNorm, scaleWeight, neg_zero, Real.rpow_zero, one_mul] at ht
    exact ht.trans_eq (by ring)
  let M := fun c : F.Site (j + 1) × Fin 4 => ‖levelSource W j c.1 c.2 - 1‖
  let E := fun _ : F.Site (j + 1) × Fin 4 => geometricQuarticError F (C₀ * s) j
  let ρ := fun c => M c + K * (T c * (T c + E c + M c)); refine ⟨fun x d => ρ (x, d), ?_, @fun c hc => ?_⟩
  · simp only [weightedScaleNorm, scaleWeight, neg_zero, Real.rpow_zero, one_mul]
    exact source_bound Ω M E T hk hK hB0 hB hc (hM j hj)
      ((geometricQuarticError_bound (j := j) (C := 5) hL hD (mul_nonneg hC hs0) (by norm_num)
        (by norm_num)).trans (by linarith)) hsumT
  · have hTc : T c ≤ c0 := (le_abs_self _).trans
      ((ComplexCells.abs_le_finsetLpNorm (by decide : 1 ≤ 4) T hc).trans (hsumT.trans hsmall))
    have hsm : 8 * (F.blockSide : ℝ) * T c ≤ 1 / 1024 := by rw [hc0, le_div_iff₀ (by positivity)] at hTc; linarith
    have hσ64 : E c ≤ 1 / 64 :=
      (mul_le_of_le_one_right (mul_nonneg hC hs0)
        (pow_le_one₀ (n := 2) (by positivity) (inv_pow_le_one hL.pos (F.top - (j + 1))))).trans (by linarith)
    have hM1 := (le_abs_self _).trans
      ((ComplexCells.abs_le_finsetLpNorm (by decide : 1 ≤ 2) M hc).trans ((hM j hj).trans hB1))
    exact norm_levelDeviation_succ_le hL (by omega : j + 1 ≤ F.top) R W (c := c) hσ64 hsm (hnear j (by omega) c hc) hM1
end YangMills.Construction.BlockAverages

namespace YangMills.Construction
namespace LevelGaps
open BlockAverages BlockLines
end LevelGaps

namespace WeightedLevelGaps
open BlockAverages BlockLines BlockWeights LatticePaths LatticeFractionalIntegration
end WeightedLevelGaps
namespace BlockAverages
open WeightedLevelGaps BlockLines BlockWeights ComplexLevels
open scoped Matrix.Norms.L2Operator

theorem norm_levelDeviation_realChart {F : BlockFrame} (R : F.FieldChain) (U : ChainChart F)
    (j : ℕ) (x : F.Site j) (i : Fin 4) : ‖levelDeviation R (realChart U) j x i‖ = normSubOne (chartGap R U j x i) := by
  rw [levelDeviation, complexChartField_realChart, ComplexContours.linkDeviation, complexifyField,
    ← ofUnit_mul, ContourMean.norm_ofUnit_gap, chartGap, normSubOne]
end BlockAverages

namespace LevelGaps
open BlockAverages BlockLines BlockWeights ComplexLevels WeightedLevelGaps
open scoped Matrix.Norms.L2Operator

/-- Continue the same quartic recursion to the last level with the last
source set to zero. Its output is the top misfit up to the reference defect. -/
private theorem chart_and_misfit (hB : referenceBoundsStatement) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧
      OnColdTopFields L c fun F m S s V =>
        ∀ (U : ChainChart F) (z : F.Cell) (β : ℝ), z ∈ S → 0 ≤ β → β ≤ c →
          localNorm S (referenceFieldChain S V) U (oneSiteWeights F) z ≤ β →
          (∀ j, j < F.top → ∑ b ∈ innerBonds (cellBall S z 1) j,
            normSubOne (chartGap (referenceFieldChain S V) U j b.1 b.2) ^ 4 ≤ (4 * β) ^ 4) ∧
          ∀ b ∈ bondsOver S {z} F.top,
            normSubOne (chartBondMisfit (referenceFieldChain S V) U V F.depth b) ≤ C * (s + β) := by
  obtain ⟨C, cb, L₀, hC, hcb, hBd⟩ := hB; refine ⟨4 + C, by positivity, max L₀ 5, fun L hL hge => ?_⟩
  obtain ⟨c, hc, -, hlev⟩ := levelDeviation_bound L hL (by omega) hC.le; refine ⟨min cb c, lt_min hcb hc, ?_⟩
  intro F m S hFL hamb hm hreg s V hs hsc hcold U z β hz hβ hβc hN; subst L
  obtain ⟨-, -, -, misfit, near, -⟩ := hBd F m S hL (by omega) hamb hm hreg s V hs (le_of_le_min_left hsc) hcold
  let R := referenceFieldChain S V; let D := cellBall S z 1
  have hDS := cellBall_subset S z 1
  have hnear : ContoursNearUnit R D C s := fun k hk b hb h hh π =>
    le_of_eq_of_le (ContourMean.norm_ofUnit_gap _) (near k (by omega) b (innerBonds_mono hDS _ hb) h hh π)
  let W : ChainChart F := ⟨U.fine, fun j => if j = F.depth then 0 else U.coarse j⟩
  have hbelow (j : ℕ) (hj : j ≤ F.depth) : chartField R W j = chartField R U j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hco : W.coarse j = U.coarse j := by simp [W, show j ≠ F.depth by omega]
      simp only [chartField, hco, ih (by omega)]
  have htop : W.coarse F.depth = 0 := by simp [W]
  have h := hlev F D R (realChart W) s β rfl (card_cellBall_one_le S z) hnear hs.le (le_of_le_min_right hsc)
    hβ (le_of_le_min_right hβc)
  simp only [levelDeviationEstimate, LevelRecursion.finsetLpNorm_four_eq_sqrt_sqrt,
    LevelRecursion.finsetLpNorm_two_eq_sqrt, norm_levelDeviation_realChart] at h
  obtain ⟨hf, hco⟩ := localNorm_sums_le S R U (oneSiteWeights F) (cellBall S z 3) hN
  simp only [oneSiteWeights, one_mul] at hf hco
  have hall (k) (hk : k ≤ F.top) : ∑ b ∈ innerBonds D k, normSubOne (chartGap R W k b.1 b.2) ^ 4 ≤ (4 * β) ^ 4 := by
    refine (sqrt_sqrt_le_iff (a := 4 * β) (by positivity)).mp (h ?_ F.top le_rfl ?_ k hk)
    · refine (sqrt_sqrt_le_iff hβ).mpr ((Finset.sum_le_sum fun b _ => ?_).trans
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun _ hb => mem_bondsOver_of_mem_innerBonds_cellBall hL S z 0 hb)
          (fun _ _ _ => by positivity)).trans hf))
      simp only [chartGap, chartField, mul_inv_cancel_right, normSubOne]
      exact pow_le_pow_left₀ (norm_nonneg _) (GaugeFixing.expUnit_dist_one_le _) _
    · intro j hj
      refine Real.sqrt_le_iff.2 ⟨hβ, (Finset.sum_le_sum (g := fun b => ‖W.coarse j b.1 b.2‖ ^ 2) ?_).trans ?_⟩
      · intro b _
        have e : levelSource (realChart W) j b.1 b.2 = ofUnit (expUnit (W.coarse j b.1 b.2)) :=
          unitExp_complexifiedImaginary_zero (W.coarse j b.1 b.2)
        rw [e, ContourMean.norm_ofUnit_gap]
        exact pow_le_pow_left₀ (norm_nonneg _) (GaugeFixing.expUnit_dist_one_le _) _
      by_cases he : j = F.depth
      · subst j; simpa [htop] using sq_nonneg β
      simp only [W, if_neg he]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hb => mem_bondsOver_of_mem_innerBonds_cellBall hL S z (j + 1) hb)
        (fun _ _ _ => by positivity)).trans (hco j (by unfold BlockFrame.top at *; omega))
  refine ⟨fun j hj => ?_, fun b hb => ?_⟩
  · simpa only [chartGap, hbelow j (Nat.le_of_lt_succ hj)] using hall j hj.le
  have hb' := mem_innerBonds_cellBall_of_mem_bondsOver hL S z le_rfl hb
  have hlast : normSubOne (chartGap R W F.top b.1 b.2) ≤ 4 * β :=
    le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity)
      ((Finset.single_le_sum (f := fun x : F.Cell × Fin 4 => normSubOne (chartGap R W F.top x.1 x.2) ^ 4)
        (fun _ _ => by positivity) hb').trans (hall F.top le_rfl))
  have hR : R F.top = V := ReferenceBounds.referenceFieldChain_top
  have he : chartBondMisfit R U V F.depth b = (chartGap R W F.top b.1 b.2)⁻¹ * referenceDefect R F.depth b := by
    unfold chartBondMisfit chartGap; rw [ChartOverTop.chartChain_top, ChartOverTop.chartChain_depth, hR]
    simp only [BlockFrame.top, chartField, chartGauge, hbelow F.depth le_rfl, htop, Pi.zero_apply,
      expUnit_at_zero, one_mul, Prod.mk.eta]
    group
  change normSubOne (chartBondMisfit R U V F.depth b) ≤ _
  refine he.symm ▸ (norm_coe_mul_sub_one_le _ _).trans ?_; rw [norm_coe_inv_sub_one]
  exact (add_le_add hlast (misfit b (innerBonds_mono hDS _ hb'))).trans (by nlinarith [mul_nonneg hC.le hβ])

theorem levelGapNearCell_holds (hB : referenceBoundsStatement) : levelGapNearCellStatement := by
  obtain ⟨_, _, L₀, h⟩ := chart_and_misfit hB; refine ⟨4, by norm_num, L₀, fun L hL hge => ?_⟩
  obtain ⟨c, hc, hlevel⟩ := h L hL hge; refine ⟨c, hc, ?_⟩
  intro F m S hFL hamb hm hreg s V hs0 hsc hcold U z β hz hβ hβc hN j hj
  have hodd : Odd F.blockSide := hFL.symm ▸ hL
  have hgap := (hlevel F m S hFL hamb hm hreg s V hs0 hsc hcold U z β hz hβ hβc hN).1 j hj
  refine ⟨hgap, le_trans ?_ hgap⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun b hb => mem_innerBonds_cellBall_of_mem_bondsOver hodd S z hj.le hb) fun _ _ _ => by positivity

theorem topMisfitNearCell_holds (hB : referenceBoundsStatement) : topMisfitNearCellStatement := by
  obtain ⟨C, hC, L₀, h⟩ := chart_and_misfit hB; refine ⟨C, hC, L₀, fun L hL hge => ?_⟩
  obtain ⟨c, hc, hlevel⟩ := h L hL hge
  exact ⟨c, hc, fun F m S hFL hamb hm hreg s V hs hsc hcold U z β hz hβ hβc hN =>
    (hlevel F m S hFL hamb hm hreg s V hs hsc hcold U z β hz hβ hβc hN).2⟩
end LevelGaps
end YangMills.Construction

namespace YangMills.Construction.BlockAverages.TermwiseBounds
theorem norm_sub_one_sq_of_norm_eq_one {q : ℍ[ℝ]} (h : ‖q‖ = 1) : ‖q - 1‖ ^ 2 = 2 - 2 * q.re := by
  exact norm_unitQuaternion_sub_one_sq
    ⟨q, UnitQuaternions.mem_unitary_of_normSq_eq_one q (by simp [Quaternion.normSq_eq_norm_mul_self, h])⟩
end YangMills.Construction.BlockAverages.TermwiseBounds

namespace YangMills.Construction.BlockAverages.ChartFits
theorem balancingGauge_self (hodd : Odd F.blockSide) {j : ℕ} (X : F.GaugeField j) (y : F.Site (j + 1)) :
    balancingGauge X X y = 1 := by
  simp only [balancingGauge, relativePathAverage, mul_inv_cancel, OneMemClass.coe_one]
  change (polarUnit (NearBlockMean.cubePermMean F.blockSide (fun _ _ => (1 : ℍ[ℝ]))))⁻¹ = 1
  rw [NearBlockMean.mean_const hodd]
  simpa only [Quaternion.coe_one, inv_one] using congrArg Inv.inv (BlockAverages.polarUnit_coe (r := 1) one_pos)
theorem gaugedContourAverage_one {j : ℕ} (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) :
    gaugedContourAverage X (fun _ => 1) c = contourAverage X c := by simp [gaugedContourAverage]
theorem chartField_zeroChart (hodd : Odd F.blockSide) (R : F.FieldChain) (j : ℕ) :
    chartField R (zeroChart F) j = R j := by
  induction j with
  | zero =>
    funext x i; show expUnit ((zeroChart F).fine x i) * R 0 x i = R 0 x i
    simp [zeroChart, BlockAverages.expUnit_at_zero]
  | succ j ih =>
    funext y i
    show expUnit ((zeroChart F).coarse j y i) * referenceDefect R j (y, i) * polarUnit (gaugedContourAverage
      (chartField R (zeroChart F) j) (balancingGauge (chartField R (zeroChart F) j) (R j)) (y, i)) = R (j + 1) y i
    rw [ih]
    have e : balancingGauge (R j) (R j) = fun _ => 1 := funext (balancingGauge_self hodd (R j))
    rw [e, gaugedContourAverage_one]; simp [zeroChart, BlockAverages.expUnit_at_zero, referenceDefect]
end YangMills.Construction.BlockAverages.ChartFits
end
