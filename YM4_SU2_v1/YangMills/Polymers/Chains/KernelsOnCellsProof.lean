import YangMills.Polymers.Chains.LeastQuarticGaugeProof
import YangMills.Minimizers.Chains.HomotopyFormulaProof
import YangMills.Lattice.Coordinates.ClosedFormsWithVanishingAveragesAreDifferencesProof
import YangMills.Polymers.Chains.VariationsAlongAMisfit
namespace YangMills.Construction
open YangMills.Construction.BlockAverages YangMills.Construction.PatchPoints YangMills.Construction.GaugeMap YangMills.Construction.LatticeFractionalIntegration
namespace CellKernels
open scoped Classical
-- Counting
theorem one_le_clippedRadius (N : ℕ) (hN : 1 ≤ N) (p a : Lattice4) : 1 ≤ clippedRadius N p a := by
  exact le_min hN (le_max_left _ _)
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
-- Chart
theorem clipped_patchSite_sub (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (p : F.Site 0) {a : Lattice4}
    (ha : ∀ i, -(10 * cellSideLength F) ≤ a i ∧ a i < 21 * cellSideLength F) (i : Fin 4) : F.blockSide ^ F.top ⊓
    (((patchSite S z a - p) i).valMinAbs).natAbs = F.blockSide ^ F.top ⊓ (a i - patchChart S z p i).natAbs := by
  let δ := ((patchSite S z a - p) i).valMinAbs
  by_cases hδ : F.blockSide ^ F.top ≤ δ.natAbs
  · refine (inf_eq_left.mpr hδ).trans (inf_eq_left.mpr (hδ.trans ?_)).symm
    have e : (patchSite S z a - p) i =
        ((closedOrthant S z i * (a i - patchChart S z p i) : ℤ) : ZMod (F.period 0 i)) := by
      conv_lhs => rw [← patchSite_patchChart (S := S) (z := z) p]
      simp only [patchSite, siteOfCoords, Pi.sub_apply, Pi.add_apply]; push_cast; ring
    unfold δ; rw [e]
    refine (PatchPoints.natAbs_valMinAbs_intCast_le _ _).trans ?_; rw [Int.natAbs_mul]
    rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> simp
  have hs : |δ| ≤ cellSideLength F := by rw [Int.abs_eq_natAbs, cellSideLength]; exact_mod_cast (not_le.mp hδ).le
  rw [patchChart_sub hamb hodd (S := S) (z := z) ha i hs, Int.natAbs_mul]
  rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> simp
theorem scaleRadius_patchSite (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    (p : F.Site 0) {a : Lattice4} (ha : ∀ i, -(10 * cellSideLength F) ≤ a i ∧ a i < 21 * cellSideLength F) :
    scaleRadius F 0 p (patchSite S z a) = (clippedRadius (F.blockSide ^ F.top) (patchChart S z p) a : ℝ) := by
  have h : min (F.blockSide ^ F.top) (max 1 (baseDistance (patchSite S z a) p)) =
      clippedRadius (F.blockSide ^ F.top) (patchChart S z p) a := by
    simp only [baseDistance, CellBumps.baseSite_zero]
    change F.blockSide ^ F.top ⊓ (1 ⊔ Finset.univ.sup fun i => (((patchSite S z a - p) i).valMinAbs).natAbs) =
      F.blockSide ^ F.top ⊓ (1 ⊔ Finset.univ.sup fun i => (a i - patchChart S z p i).natAbs)
    simp only [inf_sup_left, Finset.sup_inf_distrib_left, clipped_patchSite_sub hamb hodd (S := S) (z := z) p ha]
  rw [scaleRadius, pow_zero, ← h]; norm_cast
-- Sums
theorem sum_cellSites_patchCubicKernel_le (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {q : ℝ} (hq : 0 < q) (w f : F.Site 0 → ℝ) (y : F.Cell) : ∑ x ∈ cellSites S y, |w x * patchCubicKernel S z f x| ^ q ≤
      ∑ a ∈ patchDomain S z,
        |w (patchSite S z a) * ∑ b ∈ patchDomain S z, cubicKernel (a - b) * f (patchSite S z b)| ^ q := by
  refine le_trans (b := ∑ x ∈ patchSiteSet S z, |w x * patchCubicKernel S z f x| ^ q) ?_ ?_
  · refine LeastQuarticGauge.sum_comp_le_of_injOn (cellSites S y) id _
      (fun x => |w x * patchCubicKernel S z f x| ^ q) (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun _ _ _ _ e => e) ?_
    intro x _ hx
    by_contra h; exact hx (by simp [patchCubicKernel, show x ∉ patchSiteSet S z from h, Real.zero_rpow hq.ne'])
  apply le_of_eq; rw [BondShares.sum_patchSiteSet_eq hamb hodd (S := S) (z := z)]
  exact Finset.sum_congr rfl fun a ha => by rw [BondShares.patchCubicKernel_patchSite_eq hamb hodd (S := S) (z := z) f ha]
/-- Transfer an injectively indexed family to the cells meeting its support. -/
private theorem lpNorm_le_sum_cells {ι : Type} {T : Finset ι} {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c)
    (D : Finset F.Cell) (w f : F.Site 0 → ℝ) (a : ι → ℝ) (φ : ι → F.Site 0) (hinj : Set.InjOn φ T)
    (h : ∀ x ∈ T, |a x| ≤ c * |w (φ x) * f (φ x)|)
    (hmem : ∀ x ∈ T, f (φ x) ≠ 0 → φ x ∈ sitesOfCells S 0 ∧ enclosingCell (φ x) ∈ D) :
    (∑ x ∈ T, |a x| ^ q) ^ (1 / q) ≤ c * ∑ y ∈ D, weightedLpNormOnCell q S w f y := by
  have hq0 : 0 < q := by linarith
  let g := fun x => |w x * f x| ^ q
  have hg (x) : 0 ≤ g x := Real.rpow_nonneg (abs_nonneg _) _
  have hs : ∑ x ∈ T, g (φ x) ≤ ∑ y ∈ D, ∑ x ∈ cellSites S y, g x := by
    rw [← Finset.sum_biUnion]
    · refine LeastQuarticGauge.sum_comp_le_of_injOn T φ _ g hg hinj fun x hx hne => ?_
      obtain ⟨ht, hd⟩ := hmem x hx (fun h0 => hne (by simp [g, h0, Real.zero_rpow hq0.ne']))
      exact Finset.mem_biUnion.2 ⟨_, hd, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
    · refine @fun y _ y' _ hne => Finset.disjoint_left.2 fun x hx hx' => hne ?_
      rw [← (Finset.mem_filter.1 hx).2, ← (Finset.mem_filter.1 hx').2]
  have ht : ∑ x ∈ T, |a x| ^ q ≤ c ^ q * ∑ y ∈ D, ∑ x ∈ cellSites S y, g x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hc q)); rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx =>
      (Real.rpow_le_rpow (abs_nonneg _) (h x hx) hq0.le).trans_eq (Real.mul_rpow hc (abs_nonneg _))
  have hr : 0 < 1 / q := by positivity
  have hcell (y) (_ : y ∈ D) : 0 ≤ ∑ x ∈ cellSites S y, g x := Finset.sum_nonneg fun _ _ => hg _
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) ht hr.le).trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg hcell),
    ← Real.rpow_mul hc, show q * (1 / q) = 1 by field_simp, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_sum_le_sum_rpow_of_le_one D _ hcell hr ((div_le_one hq0).mpr hq)) hc
theorem patch_lpNorm_le_sum_cellBall (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m) {q : ℝ} (hq : 1 ≤ q) (w f : F.Site 0 → ℝ) :
    (∑ b ∈ patchDomain S z, |w (patchSite S z b) * f (patchSite S z b)| ^ q) ^ (1 / q) ≤
      ∑ y ∈ cellBall S z 20, weightedLpNormOnCell q S w (restrictToPatch S z f) y := by
  rw [← one_mul (∑ y ∈ cellBall S z 20, weightedLpNormOnCell q S w (restrictToPatch S z f) y)]
  refine lpNorm_le_sum_cells hq zero_le_one (cellBall S z 20) w (restrictToPatch S z f)
    (fun b => w (patchSite S z b) * f (patchSite S z b)) (patchSite S z) (patchSite_injOn hamb hodd (S := S) (z := z)) ?_ ?_
  · intro b hb
    have ht : patchSite S z b ∈ patchSiteSet S z := Finset.mem_image_of_mem _ hb; simp [restrictToPatch, ht]
  · intro b hb _; obtain ⟨hs, hd⟩ := enclosingCell_patchSite hodd hreg hm hb
    exact ⟨hs, Finset.mem_filter.2 ⟨BlockLines.enclosingCell_mem hodd hs, by rwa [cellSupDist_symm]⟩⟩
-- Generic
theorem rpow_inv_le_of_le_rpow {q X K Y : ℝ} (hq : 0 < q) (hX : 0 ≤ X) (hKY : 0 ≤ K * Y) (h : X ≤ (K * Y) ^ q) :
    X ^ (1 / q) ≤ K * Y := by rwa [one_div, Real.rpow_inv_le_iff_of_pos hX hKY hq]
theorem weightedLpNormOnCell_shift_le (hodd : Odd F.blockSide) {q c : ℝ} (hq : 1 ≤ q) (hc : 0 ≤ c) (w : F.Site 0 → ℝ)
    (hw : ∀ x ∈ sitesOfCells S 0, ∀ st : PathStep, x + stepDisplacement 0 st ∈ sitesOfCells S 0 →
      |w x| ≤ c * |w (x + stepDisplacement 0 st)|)
    (st : PathStep) (f : F.Site 0 → ℝ) (z : F.Cell) (hf : ∀ x, x ∉ sitesOfCells S 0 → f x = 0) :
    weightedLpNormOnCell q S w (fun x => f (x + stepDisplacement 0 st)) z ≤
      c * ∑ y ∈ cellBall S z 1, weightedLpNormOnCell q S w f y := by
  refine lpNorm_le_sum_cells (T := cellSites S z) hq hc _ w f (fun x => w x * f (x + stepDisplacement 0 st))
    (fun x => x + stepDisplacement 0 st) (fun _ _ _ _ h => add_right_cancel h) ?_ ?_
  · intro x hx; by_cases ht : x + stepDisplacement 0 st ∈ sitesOfCells S 0
    · rw [abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw x (Finset.mem_filter.1 hx).1 st ht) (abs_nonneg _)
    · simp [hf _ ht]
  · intro x hx hne
    have ht : x + stepDisplacement 0 st ∈ sitesOfCells S 0 := by by_contra h; exact hne (hf _ h)
    exact ⟨ht, mem_cellBall_of_step (st := st) hodd hx ht⟩
-- Weighted
theorem one_le_scaleRadius (hL : 0 < F.blockSide) (p x : F.Site 0) : 1 ≤ scaleRadius F 0 p x := by
  simpa using WeightedAverages.Chains.pow_le_scaleRadius (Nat.zero_le F.top) hL p x
theorem scaleRadius_div_pos (hL : 0 < F.blockSide) (p x : F.Site 0) :
    0 < scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top := by positivity [one_le_scaleRadius hL p x]
-- The worst exponent in the three cell norms is 2(1+θ), at most 9/4.
private theorem cell_moment_le (hodd : Odd F.blockSide) (p : F.Site 0) : ∑ x ∈ cellSites S z,
    (scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top) ^ (-(9 / 4 : ℝ)) ≤ (4 * (F.blockSide : ℝ) ^ F.top) ^ 4 := by
  have h2 : (2 : ℝ) ^ (9 / 4 : ℝ) ≤ 5 := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 4)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (9 / 4 : ℝ) * 4 = 9 by norm_num]; norm_num
  have hs := WeightedAverages.Sums.sum_scaled_radius_powers (Nat.zero_le F.top) hodd.pos
    (cellSites S z) p (e := 9/4) (C := 600) (by norm_num) (by norm_num) (by linarith)
  have hcard : ((cellSites S z).card : ℝ) ≤ ((F.blockSide : ℝ) ^ F.top) ^ 4 := by
    exact_mod_cast card_cellSites_le hodd S z
  rw [Nat.sub_zero] at hs; push_cast at hs
  refine (hs.trans (mul_le_mul_of_nonneg_right h2 (by positivity))).trans ?_
  linarith only [hcard, Nat.cast_nonneg (α := ℝ) (cellSites S z).card]
private theorem cell_norm_radial_le (hodd : Odd F.blockSide) (p : F.Site 0)
    (B β q : ℝ) (m : ℕ) (hB : 0 ≤ B) (hq : 0 < q) (hm : m * q = 4) (hβ : -(9/4) ≤ β * q) (g : F.Site 0 → ℝ)
    (hg : ∀ x ∈ cellSites S z, g x = B * (scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top) ^ β) :
    (∑ x ∈ cellSites S z, |g x| ^ q) ^ (1 / q) ≤ B * (4 * (F.blockSide : ℝ) ^ F.top) ^ m := by
  refine rpow_inv_le_of_le_rpow hq (by positivity) (by positivity) ?_
  rw [Real.mul_rpow hB (by positivity), ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity), hm]
  norm_num only [Real.rpow_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cell_moment_le (S := S) (z := z) hodd p) (Real.rpow_nonneg hB q))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
  have hr := scaleRadius_div_pos hodd.pos p x
  rw [hg x hx, abs_of_nonneg (mul_nonneg hB (Real.rpow_nonneg hr.le β)),
    Real.mul_rpow hB (Real.rpow_nonneg hr.le β), ← Real.rpow_mul hr.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr
    ((div_le_one (BlockAverages.blockScale_pos F hodd.pos)).mpr (min_le_left _ _)) hβ) (Real.rpow_nonneg hB q)
theorem classWeight_of_mem_cellSites (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) {x : F.Site 0} (hx : x ∈ cellSites S z) :
    classWeight F φ θ p 0 x = Real.exp (φ z) * (scaleRadius F 0 p x / (F.blockSide : ℝ) ^ F.top) ^ (-θ) := by
  simp [classWeight, ((Finset.mem_filter.1 hx).2 : enclosingCell x = z)]
theorem weighted_norms_const_le (hodd : Odd F.blockSide) (φ : F.Cell → ℝ) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) :
    weightedLpNormOnCell 4 S (classWeight F φ θ p 0) (fun _ => 1) z +
        weightedLpNormOnCell 2 S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x) (fun _ => 1) z ≤
      20 * (cellSideLength F : ℝ) * Real.exp (φ z) := by
  let N := (F.blockSide : ℝ) ^ F.top
  let A := Real.exp (φ z)
  have hN := BlockAverages.blockScale_pos F hodd.pos
  have hA : 0 < A := Real.exp_pos _
  rw [show (cellSideLength F : ℝ) = N by simp [cellSideLength, N],
    show 20 * N * A = A * (4 * N) ^ 1 + A / N * (4 * N) ^ 2 by unfold N; field_simp; ring]
  refine add_le_add (cell_norm_radial_le (S := S) (z := z) hodd p A (-θ) 4 1 hA.le
    (by norm_num) (by norm_num) (by linarith [(abs_le.mp hθ).2]) (fun x => classWeight F φ θ p 0 x * 1)
    (fun x hx => ?_)) (cell_norm_radial_le (S := S) (z := z) hodd p (A / N) (-θ - 1) 2 2
    (div_nonneg hA.le hN.le) (by norm_num) (by norm_num) (by linarith [(abs_le.mp hθ).2])
    (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x * 1) (fun x hx => ?_))
  · rw [mul_one]; exact classWeight_of_mem_cellSites φ θ p hx
  · have hr := scaleRadius_div_pos hodd.pos p x
    have hρ := zero_lt_one.trans_le (one_le_scaleRadius hodd.pos p x)
    rw [mul_one, classWeight_of_mem_cellSites φ θ p hx, Real.rpow_sub hr, Real.rpow_one]
    unfold A N; field_simp
theorem exp_mul_sum_le (hodd : Odd F.blockSide)
    (φ : F.Cell → ℝ) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (p : F.Site 0) (f : F.Site 0 → ℝ) :
    Real.exp (φ z) * ∑ x ∈ cellSites S z, f x ≤
      64 * (cellSideLength F : ℝ) ^ 3 * weightedLpNormOnCell 4 S (classWeight F φ θ p 0) f z := by
  have hL := hodd.pos
  set N : ℝ := (F.blockSide : ℝ) ^ F.top with hN
  have hN0 : 0 < N := by positivity [(show (0 : ℝ) < F.blockSide by exact_mod_cast hL)]
  have hNc : (cellSideLength F : ℝ) = N := by simp [cellSideLength, hN]
  rw [hNc]; let q : ℝ := 4 / (4 - 1)
  have hpq : (4 : ℝ).HolderConjugate q := Real.HolderConjugate.conjExponent (by norm_num)
  let r := fun x => scaleRadius F 0 p x / N
  have h1 := Real.inner_le_Lp_mul_Lq (cellSites S z) (fun x => classWeight F φ θ p 0 x * f x) (fun x => r x ^ θ) hpq
  refine le_trans (le_of_eq ?_) (h1.trans ?_)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx => ?_
    have hr := scaleRadius_div_pos hL p x; unfold r N
    rw [classWeight_of_mem_cellSites φ θ p hx, mul_right_comm _ (f x), mul_assoc (Real.exp _), ← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero, mul_one]
  rw [mul_comm (64 * N ^ 3)]
  refine mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  exact (cell_norm_radial_le (S := S) (z := z) hodd p 1 θ q 3 zero_le_one
    (by unfold q; norm_num) (by unfold q; norm_num) (by unfold q; linarith [(abs_le.mp hθ).1])
    (fun x => r x ^ θ) (fun _ _ => (one_mul _).symm)).trans_eq (by unfold N; ring)
theorem radialPowerWeight_pos (N : ℕ) (hN : 1 ≤ N) (p : Lattice4) (θ : ℝ) (a : Lattice4) :
    0 < radialPowerWeight N p θ a := by
  unfold radialPowerWeight
  have h1 : (1 : ℝ) ≤ clippedRadius N p a := by exact_mod_cast one_le_clippedRadius N hN p a
  exact Real.rpow_pos_of_pos (by positivity) _
theorem classWeight_patchSite (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ)
    (p : F.Site 0) {a : Lattice4} (ha : ∀ i, -(10 * cellSideLength F) ≤ a i ∧ a i < 21 * cellSideLength F) :
    classWeight F φ θ p 0 (patchSite S z a) = Real.exp (φ (enclosingCell (patchSite S z a))) *
    radialPowerWeight (F.blockSide ^ F.top) (patchChart S z p) θ a := by
  simp only [classWeight, radialPowerWeight]; rw [scaleRadius_patchSite hamb hodd (S := S) (z := z) p ha]
  push_cast; rfl
theorem exp_le_exp_three_mul {φ : F.Cell → ℝ} {del : ℝ} (hdel : |del| ≤ 1 / 8)
    (hlip : ∀ y y', |φ y - φ y'| ≤ |del| * cellSupDist y y')
    {y y' : F.Cell} (hd : cellSupDist y y' ≤ 24) : Real.exp (φ y) ≤ Real.exp 3 * Real.exp (φ y') := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have h1 := (abs_le.1 (hlip y y')).2
  suffices h3 : |del| * cellSupDist y y' ≤ 1 / 8 * 24 by linarith
  · exact mul_le_mul hdel (by exact_mod_cast hd) (by positivity) (by norm_num)
theorem patch_radius (hodd : Odd F.blockSide) {x : Lattice4} (hx : x ∈ patchDomain S z)
    (y) (hy : y ∈ patchDomain S z) : max 1 (supNorm (y - x)) ≤ 64 * F.blockSide ^ F.top := by
  have hL := hodd.pos
  refine max_le (Nat.one_le_iff_ne_zero.mpr (by positivity)) (supNorm_le_iff.mpr fun i => ?_)
  have a := patchDomain_coord_bounds hx i
  have b := patchDomain_coord_bounds hy i; unfold cellSideLength at a b
  push_cast; rw [Pi.sub_apply, abs_le]; omega

theorem weighted_patchCubicKernel_le {C1 : ℝ} (hC0 : 0 ≤ C1) (hC1 : PowerWeightKernelBound 64 C1)
    (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {m : ℕ} (hreg : IsOrthantRegular S m) (hm : 32 ≤ m)
    (φ : F.Cell → ℝ) {θ del : ℝ} (p : F.Site 0) (hθ : |θ| ≤ 1 / 8) (hdel : |del| ≤ 1 / 8)
    (hlip : ∀ y y', |φ y - φ y'| ≤ |del| * cellSupDist y y') (f : F.Site 0 → ℝ) (y : F.Cell) :
    weightedLpNormOnCell 4 S (classWeight F φ θ p 0) (patchCubicKernel S z f) y +
        weightedLpNormOnCell 2 S (fun x => classWeight F φ θ p 0 x / scaleRadius F 0 p x) (patchCubicKernel S z f) y ≤
      (2 * (Real.exp 3 ^ 2 * C1)) *
        ∑ x ∈ cellBall S z 20, weightedLpNormOnCell 2 S (classWeight F φ θ p 0) (restrictToPatch S z f) x := by
  have hN1 : 1 ≤ F.blockSide ^ F.top := Nat.one_le_pow _ _ hodd.pos
  have hpw0 (a) : 0 < radialPowerWeight (F.blockSide ^ F.top) (patchChart S z p) θ a :=
    radialPowerWeight_pos _ hN1 _ θ a
  have hwa : ∀ a ∈ patchDomain S z, classWeight F φ θ p 0 (patchSite S z a) = Real.exp
    (φ (enclosingCell (patchSite S z a))) * radialPowerWeight (F.blockSide ^ F.top) (patchChart S z p) θ a :=
    fun a ha => classWeight_patchSite hamb hodd (S := S) (z := z) φ θ p (patchDomain_coord_bounds ha)
  have hcell (a) (ha : a ∈ patchDomain S z) : cellSupDist (enclosingCell (patchSite S z a)) z ≤ 24 ∧
      cellSupDist z (enclosingCell (patchSite S z a)) ≤ 24 := by
    have h2 := (enclosingCell_patchSite hodd hreg hm ha).2
    exact ⟨h2.trans (by norm_num), le_of_eq_of_le (cellSupDist_symm _ _) (h2.trans (by norm_num))⟩
  let w := classWeight F φ θ p 0
  have hw (a) (ha : a ∈ patchDomain S z) (b) (hb : b ∈ patchDomain S z) :
      |w (patchSite S z a)| * radialPowerWeight (F.blockSide ^ F.top) (patchChart S z p) θ b ≤
      Real.exp 3 ^ 2 * radialPowerWeight (F.blockSide ^ F.top) (patchChart S z p) θ a * |w (patchSite S z b)| := by
    have hl := exp_le_exp_three_mul hdel hlip (hcell b hb).2
    have h := (exp_le_exp_three_mul hdel hlip (hcell a ha).1).trans (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le)
    unfold w
    rw [hwa a ha, hwa b hb, abs_of_pos (mul_pos (Real.exp_pos _) (hpw0 a)),
      abs_of_pos (mul_pos (Real.exp_pos _) (hpw0 b))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (hpw0 a).le) (hpw0 b).le).trans_eq (by ring)
  have hrk (a) (ha : a ∈ patchDomain S z) (b) (hb : b ∈ patchDomain S z) :
      supNorm (a - b) ≤ 64 * F.blockSide ^ F.top := (le_max_right _ _).trans (patch_radius hodd hb a ha)
  have hcore := hC1 (F.blockSide ^ F.top) (patchChart S z p) θ (patchDomain S z) (patchDomain S z)
    (fun a => w (patchSite S z a)) (fun b => f (patchSite S z b)) (Real.exp 3 ^ 2) hN1 hθ (by positivity) hrk hw
  have out {q : ℝ} (hq : 0 < q) (v : F.Site 0 → ℝ) (v' : Lattice4 → ℝ)
      (hv : ∀ a ∈ patchDomain S z, v (patchSite S z a) = v' a) : weightedLpNormOnCell q S v (patchCubicKernel S z f) y ≤
        (∑ a ∈ patchDomain S z, |v' a * ∑ b ∈ patchDomain S z,
          cubicKernel (a - b) * f (patchSite S z b)| ^ q) ^ (1 / q) := by
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) ?_ (by positivity)
    refine (sum_cellSites_patchCubicKernel_le hamb hodd (S := S) (z := z) hq v f y).trans_eq (Finset.sum_congr rfl ?_)
    intro a ha; rw [hv a ha]
  refine (le_trans (add_le_add (out (by norm_num : (0 : ℝ) < 4) w _ (fun _ _ => rfl))
    (out (by norm_num : (0 : ℝ) < 2) (fun x => w x / scaleRadius F 0 p x) _ ?_)) hcore).trans ?_
  · intro a ha; rw [scaleRadius_patchSite hamb hodd (S := S) (z := z) p (patchDomain_coord_bounds ha)]
  · exact mul_le_mul_of_nonneg_left (patch_lpNorm_le_sum_cellBall hamb hodd (S := S) (z := z) hreg hm (q := 2)
      (by norm_num) w f) (by positivity)
-- Assembly
theorem classWeight_le_step (hodd : Odd F.blockSide) {φ : F.Cell → ℝ} {θ del : ℝ} (p : F.Site 0)
    (hθ : |θ| ≤ 1 / 8) (hdel : |del| ≤ 1 / 8)
    (hlip : ∀ y y', |φ y - φ y'| ≤ |del| * cellSupDist y y') {x : F.Site 0} (hx : x ∈ sitesOfCells S 0)
    (st : PathStep) :
    classWeight F φ θ p 0 x ≤ (2 * Real.exp 3) * classWeight F φ θ p 0 (x + stepDisplacement 0 st) := by
  obtain ⟨y, _, h, hh, rfl⟩ := mem_sitesOfCells.1 hx
  set x := cellCentre 0 y + siteOfCoords 0 h with hxd
  have hd : cellSupDist (enclosingCell x) (enclosingCell (x + stepDisplacement 0 st)) ≤ 24 := by
    rw [BlockLines.enclosingCell_cellCentre_add hodd y h hh, cellSupDist_symm]
    exact (cellSupDist_enclosingCell_step hodd (by simpa using hh) st).trans (by norm_num)
  have hρ := WeightedAverages.Chains.scaleRadius_rpow_le_step hodd.pos (hθ.trans (by norm_num)) p x st
  have hxpos := WeightedAverages.Chains.scaleRadius_pos hodd.pos 0 p x
  have hypos := WeightedAverages.Chains.scaleRadius_pos hodd.pos 0 p (x + stepDisplacement 0 st)
  have hN : 0 ≤ (F.blockSide : ℝ) ^ F.top := by positivity
  simp only [classWeight, Real.div_rpow hxpos.le hN, Real.div_rpow hypos.le hN]
  calc _ ≤ _ := mul_le_mul (exp_le_exp_three_mul hdel hlip hd)
        (div_le_div_of_nonneg_right hρ (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring
theorem classWeight_pos (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p x : F.Site 0) :
    0 < classWeight F φ θ p 0 x := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (scaleRadius_div_pos hL p x) _)
end CellKernels
open CellKernels in
theorem BlockAverages.cellKernelBoundsStatement_holds (hP : powerWeightKernelStatement) : cellKernelBoundsStatement := by
  obtain ⟨C1, hC1p, hC1⟩ := hP 64
  set E : ℝ := Real.exp 3 with hE; have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by norm_num)
  set C : ℝ := 64 + 8 * E + 2 * (E ^ 2 * C1) with hC
  have hn : 0 ≤ 2 * (E ^ 2 * C1) := by positivity
  have hCk : 2 * (E ^ 2 * C1) ≤ C := by linarith
  have hC64 : 64 ≤ C := by linarith
  have hCE : 8 * E ≤ C := by linarith
  have hC1' : 1 ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C, by linarith, fun F m S hodd hamb hm hreg => ?_⟩
  have hL := hodd.pos; have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hL
  intro φ θ del p hθ hdel hlip; set w := classWeight F φ θ p 0 with hw
  have hw0 : ∀ x, 0 < w x := classWeight_pos hL φ θ p
  have hmd := weightedLpNormOnCell_isCellSeminorm (q := 4) (by norm_num) S w
  have hrho := weightedLpNormOnCell_isCellSeminorm (q := 2) (by norm_num) S (fun x => w x / scaleRadius F 0 p x)
  have hsr := weightedLpNormOnCell_isCellSeminorm (q := 2) (by norm_num) S w
  have hshift := weightedLpNormOnCell_shift_le (S := S) hodd (q := 4) (by norm_num) hC0 w
    (fun x hx st _ => by
      rw [abs_of_pos (hw0 _), abs_of_pos (hw0 _)]
      exact (classWeight_le_step hodd p hθ hdel hlip hx st).trans
        (mul_le_mul_of_nonneg_right (show 2 * E ≤ C by linarith) (hw0 _).le))
  refine ⟨hmd, hmd.add hrho, hsr, fun f z => ?_, fun f z => ?_, fun z hz f y => ?_, fun z => ?_, fun f z => ?_,
    fun z => Real.exp_pos _, fun y z hd => ?_, fun st f z hf => ?_⟩
  · exact le_add_of_nonneg_right (hrho.nonneg f z)
  · have h1 := weightedLpNormOnCell_le_of_exponent_lt hodd (Q := 2) (P := 4) (by norm_num) (by norm_num)
      (by norm_num) S w f z
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN.le) (hmd.nonneg f z)
  · have h1 := weighted_patchCubicKernel_le hC1p.le hC1 hamb hodd
      hreg (by omega) (S := S) (z := z) φ p hθ hdel hlip f y
    exact h1.trans (mul_le_mul_of_nonneg_right hCk (Finset.sum_nonneg fun _ _ => hsr.nonneg _ _))
  · have h1 := weighted_norms_const_le (S := S) (z := z) hodd φ hθ p
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hN.le) (Real.exp_pos _).le)
    linarith
  · have h1 := exp_mul_sum_le (S := S) (z := z) hodd φ hθ p f
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hmd.nonneg f z))
    linarith
  · have h1 := exp_le_exp_three_mul hdel hlip (hd.trans (by norm_num))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · rw [Finset.sum_add_distrib, mul_add]
    refine add_le_add (hshift st f z hf)
      (weightedLpNormOnCell_shift_le hodd (q := 2) (by norm_num) hC0 (fun x => w x / scaleRadius F 0 p x) ?_ st f z hf)
    intro x hx e _; let y := x + stepDisplacement 0 e
    have hr (u) : 0 < scaleRadius F 0 p u := zero_lt_one.trans_le (one_le_scaleRadius hL p u)
    rw [abs_of_pos (div_pos (hw0 _) (hr _)), abs_of_pos (div_pos (hw0 _) (hr _)),
      ← mul_div_assoc, div_le_div_iff₀ (hr _) (hr _)]
    calc
      _ ≤ (2 * E * w y) * (2 * scaleRadius F 0 p x) := mul_le_mul
          (classWeight_le_step hodd p hθ hdel hlip hx e)
          (WeightedAverages.Chains.scaleRadius_step_le hL p x e).2 (hr _).le (mul_nonneg (by positivity) (hw0 y).le)
      _ = 4 * E * w y * scaleRadius F 0 p x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show 4 * E ≤ C by linarith) (hw0 y).le) (hr _).le
end YangMills.Construction
