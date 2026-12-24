import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Polymers.Contours.ShareOfAChainSplitsProof
import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
import YangMills.Response.Frames.EnergyOfTheShiftOfAChain
namespace YangMills.Construction.ColdStepAtMirrorFrames.TwoTopLabels
open BlockAverages BlockOffsets
open scoped Classical
variable {F : BlockFrame}
theorem siteOfCoords_injOn {j r : ℕ} (hper : ∀ i, 2 * r + 2 < F.period j i) {a b : Fin 4 → ℤ}
    (ha : WithinRadius r a) (hb : WithinRadius r b)
    (h : (siteOfCoords j a : F.Site j) = siteOfCoords j b) : a = b := funext fun i => by
  have hval := congrArg ZMod.valMinAbs (congrFun h i)
  have hp : (2 * (r : ℤ) + 2) < (F.period j i : ℤ) := by exact_mod_cast hper i
  unfold siteOfCoords at hval
  rw [valMinAbs_intCast_of_small (Or.inr (by linarith [ha i])),
    valMinAbs_intCast_of_small (Or.inr (by linarith [hb i]))] at hval
  exact hval
variable {F' : BlockFrame}
/-- Points of a small box have the same bond indicators on both tori, even at different levels. -/
theorem bondSpread_agree {j j' r k : ℕ} (hp : ∀ i, 2 * r + 2 < F.period j i) (hp' : ∀ i, 2 * r + 2 < F'.period j' i)
    (y : F.Site j) (y' : F'.Site j') (h : Fin k → (Fin 4 → ℤ) × Fin 4) (hh : ∀ l, WithinRadius r (h l).1) (X : Fin k →
    imaginaryQuaternions) (τ : Fin k → ℝ) (z : Fin 4 → ℤ) (i : Fin 4) (hz : WithinRadius r z) : bondSpread
    (bondsAt y h) X τ (y + siteOfCoords j z) i = bondSpread (bondsAt y' h) X τ (y' + siteOfCoords j' z) i := by
  refine Finset.sum_congr rfl fun l _ => ?_
  have eq {G : BlockFrame} {n : ℕ} (hn : ∀ i, 2 * r + 2 < G.period n i) :
      (siteOfCoords n (h l).1 : G.Site n) = siteOfCoords n z ↔ (h l).1 = z :=
    ⟨siteOfCoords_injOn hn (hh l) hz, fun e => by rw [e]⟩
  simp only [bondsAt, Prod.mk.injEq, add_right_inj, eq hp, eq hp']
theorem leftTranslate_agree {j j' r n : ℕ} (hp : ∀ i, 2 * r + 2 < F.period j i)
    (hp' : ∀ i, 2 * r + 2 < F'.period j' i) {W : F.GaugeField j} {W' : F'.GaugeField j'} {y : F.Site j}
    {y' : F'.Site j'}
    (hW : ∀ b, BondWithinRadius r b → W (y + siteOfCoords j b.1) b.2 = W' (y' + siteOfCoords j' b.1) b.2)
    (h : Fin n → (Fin 4 → ℤ) × Fin 4) (hh : ∀ l, BondWithinRadius r (h l)) (X : Fin n → imaginaryQuaternions)
    (τ : Fin n → ℝ) (b : (Fin 4 → ℤ) × Fin 4) (hb : BondWithinRadius r b) :
    leftTranslate (bondSpread (bondsAt y h) X τ) W (y + siteOfCoords j b.1) b.2 =
      leftTranslate (bondSpread (bondsAt y' h) X τ) W' (y' + siteOfCoords j' b.1) b.2 := by
  simp only [leftTranslate]; rw [bondSpread_agree hp hp' y y' h (fun l => (hh l).1) X τ b.1 b.2 hb.1, hW b hb]
theorem crossingMove_eq {r : ℕ} (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) (hL' : Odd F'.blockSide)
    (hs' : ∀ i, 2 ≤ F'.extent i) (hLL : F'.blockSide = F.blockSide)
    (hper : ∀ i, 2 * r + 2 < F.period F.top i) (hper' : ∀ i, 2 * r + 2 < F'.period F'.top i)
    (Y : F.Cell) (Y' : F'.Cell) (h o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) (hh : WithinRadius r h)
    (i : Fin 4) (e : Fin 2 → (Fin 4 → ℤ) × Fin 4) (he : ∀ l, WithinRadius r (e l).1)
    (X : Fin 2 → imaginaryQuaternions) :
    crossingMove (bondsAt Y e) X (cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o) i =
      crossingMove (bondsAt Y' e) X (cellCentre F'.depth (Y' + siteOfCoords F'.top h) + siteOfCoords F'.depth o) i := by
  have ho' : o ∈ centredCube F'.blockSide := by rw [hLL]; exact ho
  obtain ⟨hcross, -⟩ := bondKind_iff hL hs hL' hs' hLL Y Y' h h o ho i
  funext τ; unfold crossingMove
  by_cases hc : IsCrossingBond ((cellCentre F.depth (Y + siteOfCoords F.top h) + siteOfCoords F.depth o :
      F.Site F.depth), i)
  · rw [if_pos hc, if_pos (hcross.1 hc), enclosingCell_offset hL hs _ o ho, enclosingCell_offset hL' hs' _ o ho']
    exact bondSpread_agree hper hper' Y Y' e he X τ h i hh
  · rw [if_neg hc, if_neg (fun q => hc (hcross.2 q))]
end YangMills.Construction.ColdStepAtMirrorFrames.TwoTopLabels

namespace YangMills.Construction.ColdStepAtMirrorFrames.CurlSize
open YangMills.Construction.BlockAverages
/-- Bound the value at the start of a line by its mean square and the product of
the two ℓ² norms of the values and first differences along it. -/
private theorem start_sq_le {L : ℕ} {X Y : ℝ} (f : ℕ → ℝ) (hX : ∑ n ∈ Finset.range L, f n ^ 2 ≤ X) (hY : ∑ n ∈
    Finset.range L, (f (n + 1) - f n) ^ 2 ≤ Y) : L * f 0 ^ 2 ≤ X + L * (2 * Real.sqrt X * Real.sqrt Y) := by
  have step (m) (hm : m ∈ Finset.range L) : f 0 ^ 2 ≤ 2 * Real.sqrt X * Real.sqrt Y + f m ^ 2 := by
    rw [← sub_le_iff_le_add]; let d (n : ℕ) := f (n + 1) - f n
    have he := Finset.sum_range_sub (fun i => -(f i ^ 2)) m; rw [neg_sub_neg] at he
    rw [← he, mul_assoc]; have hsub := Finset.range_mono (Finset.mem_range.mp hm).le
    have cs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range m) (fun n => -f n) d; simp only [neg_sq] at cs
    calc
      _ ≤ 2 * ∑ n ∈ Finset.range m, -f n * d n := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by unfold d; nlinarith [sq_nonneg (f i - f (i + 1))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul
        (Real.sqrt_le_sqrt ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hX))
        (Real.sqrt_le_sqrt ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans hY))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)
  have h := Finset.sum_le_sum step
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    nsmul_eq_mul, add_comm] at h
  exact h.trans (add_le_add_left hX _)

theorem curlSizeBound (hCells : CubicTorusCellGeometry) : CurlSizeBound := fun a ha => by
  let C2 : ℝ := 432; have hC2 : 0 < C2 := by norm_num [C2]
  let C1 := shiftConstant a
  have hC1 : 0 ≤ C1 := by unfold C1 shiftConstant; positivity
  let K := 2 * Real.sqrt C2 * Real.sqrt C1
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨Real.sqrt (C2 + K), by positivity, 8, ?_⟩; intro F c B hodd hL hcub hflat Y p e he hd
  have hs := hcub.extent_ge (by decide : 1 ≤ 64)
  have hLR : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  obtain ⟨-, -, -, htri, hgeo⟩ := hCells.1 F hodd hcub
  let f (x : F.Site F.depth) := plaquetteCurl (B F.depth) x e.1 e.2
  let T (n : ℕ) := p + axisOffset F.depth 0 n
  have hr {n : ℕ} (hn : n ∈ Finset.range F.blockSide) : WithinRadius F.blockSide (Pi.single 0 (n : ℤ)) := by
    have := Finset.mem_range.mp hn
    intro i; rw [Pi.single_apply]
    split
    · rw [abs_of_nonneg (Int.natCast_nonneg n)]; omega
    · simp
  have hinj : Set.InjOn T (Finset.range F.blockSide) := by
    intro n hn m hm heq
    have hper (i) : 2 * F.blockSide + 2 < F.period F.depth i := by
      obtain ⟨d, hd, he⟩ := hcub
      rw [F.depth_period_eq_extent_mul_side, he i]; nlinarith [hodd.pos]
    simpa using congrFun (TwoTopLabels.siteOfCoords_injOn hper (hr hn) (hr hm) (add_left_cancel heq)) 0
  have near (n) (hn : n ∈ Finset.range F.blockSide) : cellSupDist (enclosingCell (T n)) Y ≤ 4 := by
    have ht : siteSupDist (T n) p ≤ F.blockSide := siteSupDist_add_coords_le _ _ (hr hn)
    have hnear : cellSupDist (enclosingCell (T n)) (enclosingCell p) ≤ 2 := by
      apply Nat.le_of_mul_le_mul_left _ hodd.pos; exact (hgeo _ _).trans (by omega)
    exact (htri _ _ _).trans (Nat.add_le_add hnear hd)
  let R := rawChainEnergyOnCells a B (cellBall Y 24); have hR : 0 ≤ R := rawChainEnergy_nonneg (by linarith) _ _
  have hsum : ∑ n ∈ Finset.range F.blockSide, f (T n) ^ 2 ≤ C2 * R := by
    refine le_trans ?_ (curlSquareSumBound le_rfl ha hodd hL hcub B Y)
    refine (FinitePowerEstimates.sum_comp_le_of_injOn (g := fun x => f x ^ 2)
      (B := (sitesOfCells (finiteCells F) F.depth).filter (fun x => cellSupDist (enclosingCell x) Y ≤ 4))
      hinj (fun n hn => Finset.mem_filter.mpr ⟨blocksCoverLowerLevel F hodd hs _, near n hn⟩)
      (fun _ _ => sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun e : Fin 4 × Fin 4 => plaquetteCurl (B F.depth) x e.1 e.2 ^ 2) (fun _ _ => sq_nonneg _) he
  have hshift : ∑ n ∈ Finset.range F.blockSide, (f (T (n+1)) - f (T n)) ^ 2 ≤ C1 * (1 / F.blockSide : ℝ) ^ 2 := by
    have hc := sum_sq_curl_shift_axis_sub_le hodd hs hL ha hflat 0 0 1 le_rfl
    simp only [Nat.cast_one, axisOffset_one, add_zero] at hc
    have ht (n) : T (n + 1) = T n + unitStep F.depth 0 := by simp only [T, axisOffset_succ, add_assoc]
    simp only [ht]
    refine (FinitePowerEstimates.sum_comp_le_of_injOn (g := fun x => (f (x + unitStep F.depth 0) - f x) ^ 2)
      (B := allSites F F.depth) hinj (fun _ _ => blocksCoverLowerLevel F hodd hs _) (fun _ _ => sq_nonneg _)).trans
      (le_trans ?_ hc)
    exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
      (f := fun e : Fin 4 × Fin 4 => (plaquetteCurl (B F.depth) (x + unitStep F.depth 0) e.1 e.2 -
        plaquetteCurl (B F.depth) x e.1 e.2) ^ 2) (fun _ _ => sq_nonneg _) he
  have hsq : (F.blockSide : ℝ) * f p ^ 2 ≤ (C2 + K) * chainEnergyOnCells a B (cellBall Y 24) := by
    have h := start_sq_le (fun n => f (T n)) hsum hshift
    rw [show T 0 = p by simp [T, axisOffset_zero], Real.sqrt_mul hC2.le, Real.sqrt_mul hC1,
      Real.sqrt_sq (by positivity)] at h
    refine h.trans ?_; change _ ≤ (C2 + K) * (R + Real.sqrt R)
    have hcost : F.blockSide * (2 * (Real.sqrt C2 * Real.sqrt R) *
        (Real.sqrt C1 * (1 / F.blockSide))) = K * Real.sqrt R := by unfold K; field_simp
    rw [hcost]; nlinarith [mul_nonneg hC2.le (Real.sqrt_nonneg R), mul_nonneg hK hR]
  have henergy := (mul_nonneg hLR.le (sq_nonneg (f p))).trans hsq
  rw [Real.rpow_neg hLR.le, ← Real.sqrt_eq_rpow, mul_right_comm,
    ← Real.sqrt_mul (by positivity), ← div_eq_mul_inv, ← Real.sqrt_div henergy]
  apply Real.le_sqrt_of_sq_le; rwa [sq_abs, le_div_iff₀ hLR, mul_comm]
end YangMills.Construction.ColdStepAtMirrorFrames.CurlSize
