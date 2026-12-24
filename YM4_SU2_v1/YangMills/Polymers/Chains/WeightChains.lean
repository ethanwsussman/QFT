import YangMills.Polymers.Chains.CurlOfACarriedFormProof
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.WeightedAverages
open BlockAverages BlockLines LatticePaths LatticeFractionalIntegration
def meanChain (base : F.Site 0 → Fin 4 → ℝ) : (l : ℕ) → F.Site l → Fin 4 → ℝ
  | 0 => base
  | l + 1 => levelMean (meanChain base l)
theorem lineBlockAverage_pos (hodd : Odd F.blockSide) {l : ℕ} {G : F.Site l → Fin 4 → ℝ}
    (hG : ∀ x d, 0 < G x d) (c : F.Site (l + 1) × Fin 4) : 0 < lineBlockAverage G c := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  have hne : (centredCube F.blockSide).Nonempty := ⟨0, YangMills.Construction.BlockAverages.centredCube_origin hodd.pos⟩
  have hr : (Finset.range F.blockSide).Nonempty := Finset.nonempty_range_iff.2 hodd.pos.ne'
  refine mul_pos (by positivity) (Finset.sum_pos (fun h _ => Finset.sum_pos (fun r _ => hG _ _) hr) hne)
namespace Chains
theorem baseDistance_add_both {j : ℕ} (hj : j ≤ F.top) (x : F.Site j) (g : Lattice4) (G : ℕ)
    (hg : ∀ i, (g i).natAbs ≤ G) (p : F.Site 0) : baseDistance (x + siteOfCoords j g) p ≤ baseDistance x p +
    F.blockSide ^ j * G ∧ baseDistance x p ≤ baseDistance (x + siteOfCoords j g) p + F.blockSide ^ j * G := by
  refine ⟨BlockWeights.baseDistance_add_le hj x g p G hg, ?_⟩
  have h := BlockWeights.baseDistance_add_le hj (x + siteOfCoords j g) (-g) p G (fun i => by simpa using hg i)
  rwa [siteOfCoords_neg, add_neg_cancel_right] at h
theorem baseDistance_refineSite_add {j : ℕ} (hj : j < F.top) (y : F.Site (j + 1)) (g : Fin 4 → ℤ) (G : ℕ)
    (hG : ∀ i, (g i).natAbs ≤ G) (p : F.Site 0) :
    baseDistance (refineSite y + siteOfCoords j g) p ≤ baseDistance y p + F.blockSide ^ j * G ∧
      baseDistance y p ≤ baseDistance (refineSite y + siteOfCoords j g) p + F.blockSide ^ j * G := by
  rw [← BlockWeights.baseDistance_refineSite hj y p]; exact baseDistance_add_both hj.le _ _ _ hG p
theorem baseDistance_step (x : F.Site 0) (st : PathStep) (p : F.Site 0) : baseDistance (x + stepDisplacement 0 st) p ≤
    baseDistance x p + 1 ∧ baseDistance x p ≤ baseDistance (x + stepDisplacement 0 st) p + 1 := by
  rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords]
  have hg := (LatticePaths.supNorm_le_iff _ 1).mp (LatticePaths.supNorm_stepDisplacement st).le
  simpa only [pow_zero, mul_one] using baseDistance_add_both (Nat.zero_le F.top) x _ 1 hg p
alias scaleRadius_pos := _root_.YangMills.Construction.CoordinateSeminorms.scaleRadius_pos
theorem scaleRadius_ratio (hodd : Odd F.blockSide) {l : ℕ} (hl : l < F.top) (y : F.Site (l + 1)) (g : Lattice4)
    (hg : ∀ i, (g i).natAbs ≤ 2 * F.blockSide) (p : F.Site 0) :
    scaleRadius F (l + 1) p y ≤ (1 + 3 * (F.blockSide : ℝ)) * scaleRadius F l p (refineSite y + siteOfCoords l g) ∧
      scaleRadius F l p (refineSite y + siteOfCoords l g) ≤ 3 * scaleRadius F (l + 1) p y := by
  have hL1 : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  obtain ⟨a, b⟩ := baseDistance_refineSite_add hl y g (2 * F.blockSide) hg p
  set dx : ℝ := ((baseDistance (refineSite y + siteOfCoords l g) p : ℕ) : ℝ) with hdx
  set dy : ℝ := ((baseDistance y p : ℕ) : ℝ) with hdy
  set B : ℝ := (F.blockSide : ℝ) ^ l
  set N : ℝ := (F.blockSide : ℝ) ^ F.top
  have hB : 0 < B := by positivity
  have hN : 0 ≤ N := by positivity
  have hx : dx ≤ dy + B * (2 * F.blockSide) := by unfold dx dy B; exact_mod_cast a
  have hy : dy ≤ dx + B * (2 * F.blockSide) := by unfold dx dy B; exact_mod_cast b
  simp only [scaleRadius, pow_succ]
  change min N (max (B * F.blockSide) dy) ≤ (1 + 3 * F.blockSide) * min N (max B dx) ∧
    min N (max B dx) ≤ 3 * min N (max (B * F.blockSide) dy)
  constructor
  · rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 + 3 * F.blockSide)]
    refine le_min ((min_le_left _ _).trans (by nlinarith)) ((min_le_right _ _).trans (max_le ?_ ?_))
    · nlinarith [le_max_left B dx]
    · nlinarith [le_max_left B dx, le_max_right B dx]
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (max_le ?_ ?_))
    · nlinarith [le_max_left (B * F.blockSide) dy]
    · nlinarith [le_max_left (B * F.blockSide) dy, le_max_right (B * F.blockSide) dy]
theorem rpow_neg_ratio_le {a b K θ t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hK : 1 ≤ K) (hab : a ≤ K * b) (hba : b ≤ K * a) (hθ : |θ| ≤ t) : (a / b) ^ (-θ) ≤ K ^ t := by
  rcases le_total 0 θ with ht | ht
  · rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ ha).2 hba) ht).trans
      (Real.rpow_le_rpow_of_exponent_le hK (abs_le.1 hθ).2)
  · exact (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hb).2 hab) (neg_nonneg.2 ht)).trans
      (Real.rpow_le_rpow_of_exponent_le hK (by linarith [(abs_le.1 hθ).1]))
theorem scaleRadius_rpow_ratio_le (hodd : Odd F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {l : ℕ}
    (hl : l < F.top) (y : F.Site (l + 1)) (g : Lattice4) (hg : ∀ i, (g i).natAbs ≤ 2 * F.blockSide)
    (p : F.Site 0) : (scaleRadius F (l + 1) p y / scaleRadius F l p (refineSite y + siteOfCoords l g)) ^ (-θ) ≤
      (4 * (F.blockSide : ℝ)) ^ (1 / 8 : ℝ) := by
  obtain ⟨a, b⟩ := scaleRadius_ratio hodd hl y g hg p
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hy := scaleRadius_pos hodd.pos (l + 1) p y
  have hx := scaleRadius_pos hodd.pos l p (refineSite y + siteOfCoords l g)
  exact rpow_neg_ratio_le (K := 4 * F.blockSide) hy hx (by linarith) (a.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le))
    (b.trans (mul_le_mul_of_nonneg_right (by linarith) hy.le)) hθ
theorem natAbs_le_baseDistance {l : ℕ} (x : F.Site l) (p : F.Site 0) (i : Fin 4) :
    (((baseSite x - p : F.Site 0) i).valMinAbs).natAbs ≤ baseDistance x p :=
  Finset.le_sup (f := fun i => (((baseSite x - p : F.Site 0) i).valMinAbs).natAbs) (Finset.mem_univ i)
theorem card_le_of_baseDistance_le {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide) (X : Finset (F.Site l))
    (p : F.Site 0) (r : ℕ) (hX : ∀ x ∈ X, baseDistance x p ≤ r) : X.card ≤ (2 * r / F.blockSide ^ l + 1) ^ 4 := by
  have hR : (0 : ℤ) < (F.blockSide : ℤ) ^ l := by positivity [(show (0 : ℤ) < F.blockSide by exact_mod_cast hL)]
  set R₀ : ℤ := (F.blockSide : ℤ) ^ l with hR₀
  set T : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) (2 * (r : ℤ) / R₀) with hT
  have hTc : T.card = (2 * r / F.blockSide ^ l + 1) ^ 4 := by
    simp only [hT, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
  rw [← hTc]
  set vm : F.Site l → Fin 4 → ℤ := fun x i => ((baseSite x - p : F.Site 0) i).valMinAbs with hvm
  have hbd (x) (hx : x ∈ X) (i) : -(r : ℤ) ≤ vm x i ∧ vm x i ≤ r := by
    have h1 := natAbs_le_baseDistance x p i; have h2 := hX x hx
    simp only [hvm]; omega
  apply Finset.card_le_card_of_injOn (fun x i => (vm x i + r) / R₀)
  · refine @fun x hx => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => ?_)
    obtain ⟨h1, h2⟩ := hbd x (Finset.mem_coe.1 hx) i
    exact Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hR.le, Int.ediv_le_ediv hR (by omega)⟩
  · intro x hx x' hx' e; funext i
    have he := congrFun e i; simp only at he
    set A := vm x i with hA; set A' := vm x' i with hA'
    set a := siteCoords x i with ha; set a' := siteCoords x' i with ha'
    have hdiff : ((A - A' : ℤ) : ZMod (F.period 0 i)) = ((R₀ * (a - a') : ℤ) : ZMod (F.period 0 i)) := by
      rw [mul_sub, Int.cast_sub, Int.cast_sub]
      simp only [hA, hA', hvm, ZMod.coe_valMinAbs, Pi.sub_apply, sub_sub_sub_cancel_right]; rfl
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hdiff
    rw [BlockAverages.period_zero_eq l hl i] at hq
    -- A shift by a multiple of the site spacing shifts the quotient by exactly that multiple.
    have eq : A + r = A' + r + R₀ * ((a - a') - (F.period l i : ℤ) * q) := by linear_combination (-1 : ℤ) * hq
    rw [eq, Int.add_mul_ediv_left _ _ hR.ne'] at he
    have hxc := (ZMod.intCast_eq_intCast_iff_dvd_sub a a' (F.period l i)).2 ⟨-q, by linarith⟩
    simpa only [ha, ha', siteCoords, ZMod.intCast_zmod_cast] using hxc
theorem pow_le_scaleRadius {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide) (p : F.Site 0) (x : F.Site l) :
    (F.blockSide : ℝ) ^ l ≤ scaleRadius F l p x := by
  simp only [scaleRadius]; exact le_min (pow_le_pow_right₀ (by exact_mod_cast hL) hl) (le_max_left _ _)
theorem scaleRadius_step_add (x : F.Site 0) (st : PathStep) (p : F.Site 0) :
    scaleRadius F 0 p (x + stepDisplacement 0 st) ≤ scaleRadius F 0 p x + 1 ∧
      scaleRadius F 0 p x ≤ scaleRadius F 0 p (x + stepDisplacement 0 st) + 1 := by
  have bound (N : ℝ) {d d' : ℕ} (h : d' ≤ d + 1) : min N (max 1 (d' : ℝ)) ≤ min N (max 1 (d : ℝ)) + 1 := by
    have hd : (d' : ℝ) ≤ d + 1 := by exact_mod_cast h
    rcases le_total N (max 1 (d : ℝ)) with hN | hN
    · rw [min_eq_left hN]; linarith [min_le_left N (max 1 (d' : ℝ))]
    · rw [min_eq_right hN]
      exact (min_le_right _ _).trans
        (max_le (by linarith [le_max_left 1 (d : ℝ)]) (by linarith [le_max_right 1 (d : ℝ)]))
  obtain ⟨h₁, h₂⟩ := baseDistance_step x st p
  simp only [scaleRadius, pow_zero]; exact ⟨bound _ h₁, bound _ h₂⟩
theorem scaleRadius_step_le (hL : 0 < F.blockSide) (p x : F.Site 0) (st : PathStep) :
    scaleRadius F 0 p x ≤ 2 * scaleRadius F 0 p (x + stepDisplacement 0 st) ∧
      scaleRadius F 0 p (x + stepDisplacement 0 st) ≤ 2 * scaleRadius F 0 p x := by
  have h (y : F.Site 0) : 1 ≤ scaleRadius F 0 p y := by simpa using pow_le_scaleRadius (Nat.zero_le F.top) hL p y
  obtain ⟨a, b⟩ := scaleRadius_step_add x st p
  exact ⟨by linarith [h (x + stepDisplacement 0 st)], by linarith [h x]⟩
theorem scaleRadius_rpow_le_step (hL : 0 < F.blockSide) {θ : ℝ} (hθ : |θ| ≤ 1) (p x : F.Site 0) (st : PathStep) :
    scaleRadius F 0 p x ^ (-θ) ≤ 2 * scaleRadius F 0 p (x + stepDisplacement 0 st) ^ (-θ) := by
  have hx := scaleRadius_pos hL 0 p x
  have hy := scaleRadius_pos hL 0 p (x + stepDisplacement 0 st)
  obtain ⟨a, b⟩ := scaleRadius_step_le hL p x st
  have h := rpow_neg_ratio_le hx hy (by norm_num : (1 : ℝ) ≤ 2) a b hθ
  rwa [Real.div_rpow hx.le hy.le, Real.rpow_one, div_le_iff₀ (by positivity)] at h
private theorem card_scaleRadius_lt {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide) (X : Finset (F.Site l))
    (p : F.Site 0) (A : ℝ) (ha : (F.blockSide : ℝ) ^ l < A) (hA : A ≤ (F.blockSide : ℝ) ^ F.top) :
    ((X.filter fun x => scaleRadius F l p x < A).card : ℝ) ≤ 81 * (A / (F.blockSide : ℝ) ^ l) ^ 4 := by
  have h := card_le_of_baseDistance_le hl hL (X.filter fun x => scaleRadius F l p x < A) p ⌊A⌋₊ (by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2; rw [scaleRadius, min_lt_iff, max_lt_iff] at hx'
    exact Nat.le_floor (hx'.resolve_left hA.not_gt).2.le)
  let q := 2 * ⌊A⌋₊ / F.blockSide ^ l
  have hq : (q : ℝ) * (F.blockSide : ℝ) ^ l ≤ 2 * A := by
    refine le_trans (b := 2 * (⌊A⌋₊ : ℝ)) (by exact_mod_cast (Nat.div_mul_le_self (2 * ⌊A⌋₊) (F.blockSide ^ l))) ?_
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith [show 0 ≤ (F.blockSide : ℝ) ^ l by positivity]))
      (by norm_num)
  have he : (q : ℝ) + 1 ≤ 3 * (A / (F.blockSide : ℝ) ^ l) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
  have hh : ((X.filter fun x => scaleRadius F l p x < A).card : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := by exact_mod_cast h
  exact hh.trans ((pow_le_pow_left₀ (by positivity) he 4).trans_eq (by ring))
-- A decreasing power can exceed its cutoff value only inside the core.
private theorem sum_rpow_excess_le {ι : Type} (X : Finset ι) (r : ι → ℝ) (hr : ∀ x, 0 < r x)
    {A κ : ℝ} (ha : 0 < A) (hk : κ ≤ 0) : ∑ x ∈ X, max (r x ^ κ - A ^ κ) 0 ≤ ∑ x ∈ X with r x < A, r x ^ κ := by
  rw [Finset.sum_filter]; refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact max_le (sub_le_self _ (by positivity)) (Real.rpow_nonneg (hr x).le _)
  · exact max_le (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos ha (le_of_not_gt (by assumption)) hk)) le_rfl

private theorem sum_rpow_le_cutoff {ι : Type} {S X : Finset ι} (h : S ⊆ X)
    (r : ι → ℝ) (hr : ∀ x, 0 < r x) {A κ : ℝ} (ha : 0 < A) (hk : κ ≤ 0) :
    ∑ x ∈ S, r x ^ κ ≤ (∑ x ∈ X with r x < A, r x ^ κ) + S.card * A ^ κ := by
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (sum_rpow_excess_le X r hr ha hk)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => le_max_right _ _)
  exact Finset.sum_le_sum fun _ _ => le_max_left _ _

-- A single radius cutoff handles both the initial excess of a chain and sums over a full level.
theorem sum_radius_below {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide)
    (X : Finset (F.Site l)) (p : F.Site 0) {κ C : ℝ} (hk : κ ≤ 0) (hC : 0 ≤ C)
    (hc : (C / 16 + 81) * 2 ^ (-κ) ≤ C) (A : ℝ) (ha : 0 < A) (hA : A ≤ (F.blockSide : ℝ) ^ F.top) :
    ∑ x ∈ X with scaleRadius F l p x < A, scaleRadius F l p x ^ κ ≤
      C * (A / (F.blockSide : ℝ) ^ l) ^ 4 * A ^ κ := by
  let M := (F.blockSide : ℝ) ^ l
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A / M) (by norm_num : (1 : ℝ) < 2); rw [div_lt_iff₀ hm] at hn
  have small (Y : ℝ) (hy : 0 < Y) (h : Y ≤ M) : ∑ x ∈ X with scaleRadius F l p x < Y, scaleRadius F l p x ^ κ ≤
        C * (Y / (F.blockSide : ℝ) ^ l) ^ 4 * Y ^ κ := by
    rw [Finset.filter_false_of_mem (fun x _ => (h.trans (pow_le_scaleRadius hl hL p x)).not_gt), Finset.sum_empty]
    positivity
  induction n generalizing A with
  | zero => rw [pow_zero, one_mul] at hn; exact small A ha hn.le
  | succ n ih =>
    rcases le_or_gt A M with h | h
    · exact small A ha h
    rw [pow_succ] at hn
    have hi := ih (A / 2) (by positivity) (by linarith) (by linarith)
    have split := sum_rpow_le_cutoff (Finset.filter_subset (fun x => scaleRadius F l p x < A) X)
      (scaleRadius F l p) (scaleRadius_pos hL l p) (half_pos ha) hk
    refine split.trans ((add_le_add hi (mul_le_mul_of_nonneg_right
      (card_scaleRadius_lt hl hL X p A h hA) (by positivity))).trans ?_)
    have hh : (A / 2) ^ κ = 2 ^ (-κ) * A ^ κ := by
      rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hh]
    convert mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ (A / (F.blockSide : ℝ) ^ l) ^ 4 * A ^ κ) using 1 <;> ring
theorem baseDistance_lineBond {l : ℕ} (hl : l < F.top) (c : F.Site (l + 1) × Fin 4) {h : Lattice4}
    (hh : h ∈ centredCube F.blockSide) {r : ℕ} (hr : r ∈ Finset.range F.blockSide) (p : F.Site 0) :
    ((baseDistance (lineBond c h r).1 p : ℕ) : ℝ) ≤ baseDistance c.1 p + 2 * (F.blockSide : ℝ) ^ (l + 1) ∧
      ((baseDistance c.1 p : ℕ) : ℝ) ≤ baseDistance (lineBond c h r).1 p + 2 * (F.blockSide : ℝ) ^ (l + 1) := by
  have hr' := Finset.mem_range.1 hr
  have hb := natAbs_of_twoBlockHull (show 1 ≤ F.blockSide by omega)
    (add_smul_basisVector_mem_twoBlockHull hh c.2 hr'.le)
  obtain ⟨a, b⟩ := baseDistance_refineSite_add hl c.1 (h + (r : ℤ) • basisVector c.2) (2 * F.blockSide) hb p
  rw [← lineBond_fst c h r] at a b
  have e : ((F.blockSide ^ l * (2 * F.blockSide) : ℕ) : ℝ) = 2 * (F.blockSide : ℝ) ^ (l + 1) := by push_cast; ring
  have cast {d d' : ℕ} (h : d ≤ d' + F.blockSide ^ l * (2 * F.blockSide)) :
      (d : ℝ) ≤ d' + 2 * (F.blockSide : ℝ) ^ (l + 1) := by
    rw [← e]; exact_mod_cast h
  exact ⟨cast a, cast b⟩
def radiusPower (p : F.Site 0) (κ : ℝ) (x : F.Site 0) (_ : Fin 4) : ℝ := scaleRadius F 0 p x ^ κ
-- A pointwise bound on the interval of possible radii propagates through all the averages.
private theorem meanChain_radius_bound (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    (p : F.Site 0) (f : ℝ → ℝ) (l : ℕ) (hl : l ≤ F.top) (x : F.Site l) (d : Fin 4) (C : ℝ) (h : ∀ r : ℝ, 0 < r →
      min ((F.blockSide : ℝ) ^ F.top) ((baseDistance x p : ℝ) - 4 * (F.blockSide : ℝ) ^ l) ≤ r →
      r ≤ min ((F.blockSide : ℝ) ^ F.top) ((baseDistance x p : ℝ) + 4 * (F.blockSide : ℝ) ^ l) →
      f r ≤ C) : meanChain (fun y _ => f (scaleRadius F 0 p y)) l x d ≤ C := by
  have hL : (2 : ℝ) ≤ F.blockSide := by exact_mod_cast h2
  induction l generalizing d C with
  | zero =>
    refine h _ (scaleRadius_pos hodd.pos 0 p x) ?_ ?_
    · exact min_le_min le_rfl ((sub_le_self _ (by positivity)).trans (le_max_right _ _))
    · refine min_le_min le_rfl (max_le ?_ (le_add_of_nonneg_right (by positivity)))
      rw [pow_zero]; linarith only [Nat.cast_nonneg (α := ℝ) (baseDistance x p)]
  | succ l ih =>
    rw [meanChain, levelMean, one_div, inv_mul_le_iff₀ ((by norm_num : (0 : ℝ) < 2).trans_le hL)]
    refine lineBlockAverage_le hodd fun g hg k hk => ?_
    obtain ⟨ha, hb⟩ := baseDistance_lineBond (by omega) (x, d) hg hk p; simp only at ha hb
    have hs : 2 * (F.blockSide : ℝ) ^ l ≤ (F.blockSide : ℝ) ^ (l + 1) := by
      rw [pow_succ, mul_comm 2]; exact mul_le_mul_of_nonneg_left hL (by positivity)
    refine ih (by omega) _ _ C (fun r hr hlo hhi => h r hr ?_ ?_)
    · exact le_trans (min_le_min le_rfl (by linarith only [hb, hs])) hlo
    · exact hhi.trans (min_le_min le_rfl (by linarith only [ha, hs]))
theorem levelMean_add {l : ℕ} (f g : F.Site l → Fin 4 → ℝ) (y : F.Site (l + 1)) (d : Fin 4) :
    levelMean (fun x e => f x e + g x e) y d = levelMean f y d + levelMean g y d := by
  simp only [levelMean, lineBlockAverage, Finset.sum_add_distrib, mul_add]
theorem sum_inner_le {S : Finset F.Cell} {l : ℕ} {g : F.Site l → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ b ∈ innerBonds S l, g b.1 ≤ 4 * ∑ x ∈ sitesOfCells S l, g x := (sum_bond_endpoints_le g hg).1
-- Only the positive excess over a constant has to be propagated through the averages.
private theorem sum_excess_le (hodd : Odd F.blockSide) (D : Finset F.Cell) (ψ : F.Site 0 → Fin 4 → ℝ)
    (a : ℝ) (l : ℕ) (hl : l ≤ F.top) : ∑ b ∈ innerBonds D l, max (meanChain ψ l b.1 b.2 - a) 0 ≤
    (1 / (F.blockSide : ℝ) ^ 4) ^ l * ∑ b ∈ innerBonds D 0, max (ψ b.1 b.2 - a) 0 := by
  have hL : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  induction l with
  | zero => simp [meanChain]
  | succ l ih =>
    let f (x : F.Site l) d := max (meanChain ψ l x d - a) 0
    have hf : ∀ x d, 0 ≤ f x d := fun _ _ => le_max_right _ _
    have hm (y : F.Site (l + 1)) d : max (meanChain ψ (l + 1) y d - a) 0 ≤ levelMean f y d := by
      rw [meanChain]
      refine max_le (sub_le_iff_le_add.mpr ?_) (mul_nonneg (by positivity : 0 ≤ 1 / (F.blockSide : ℝ))
        (lineBlockAverage_nonneg hf (y, d)))
      rw [← levelMean_const hodd a y d, ← levelMean_add]; unfold levelMean
      exact mul_le_mul_of_nonneg_left
        (lineBlockAverage_mono (fun x k => sub_le_iff_le_add.mp (le_max_left _ _)) _) (by positivity)
    have h := sum_lineBlockAverage_pow_le (B := D) (j := l) (by omega) hodd _ subset_rfl f hf 1 le_rfl
    simp only [pow_one] at h; refine (Finset.sum_le_sum (fun b _ => hm b.1 b.2)).trans ?_
    simp only [levelMean, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (F.blockSide : ℝ))).trans ?_
    rw [← mul_assoc, show (1 / (F.blockSide : ℝ)) * (F.blockSide / (F.blockSide : ℝ) ^ 4) =
      1 / (F.blockSide : ℝ) ^ 4 by field_simp, pow_succ' (1 / (F.blockSide : ℝ) ^ 4) l, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
private theorem two_rpow_small {e : ℝ} (he : e ≤ 1 / 4) : (2 : ℝ) ^ e ≤ 3 / 2 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show e ≤ 1 / 2 by linarith)).trans ?_
  rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
/-- Only the core of radius one eighth of a block contributes excess.
The four-dimensional volume factor 8⁻⁴ offsets the constant in the
radial counting lemma. -/
theorem meanChain_radiusPower_le (hodd : Odd F.blockSide) (p : F.Site 0) {κ : ℝ} (hκ : κ ≤ 0)
    (hκ3 : -(1 / 6) ≤ κ) (l : ℕ) (hl : l ≤ F.top) (D : Finset F.Cell) {c : F.Site l × Fin 4} (hc : c ∈ innerBonds D l) :
    meanChain (radiusPower p κ) l c.1 c.2 ≤ 5 / 4 * ((F.blockSide : ℝ) ^ l / 8) ^ κ := by
  let B := (F.blockSide : ℝ) ^ l / 8
  have hL : (1 : ℝ) ≤ F.blockSide := by exact_mod_cast hodd.pos
  have hB : 0 < B := by unfold B; positivity
  have hpow := two_rpow_small (show -κ ≤ 1 / 4 by linarith)
  let r := scaleRadius F 0 p
  have hr (x) : 0 < r x := scaleRadius_pos hodd.pos 0 p x
  have hs := sum_radius_below (Nat.zero_le F.top) hodd.pos (sitesOfCells D 0) p hκ (C := 144)
    (by norm_num) (by linarith) B hB
    ((div_le_self (by positivity) (by norm_num : (1 : ℝ) ≤ 8)).trans (pow_le_pow_right₀ hL hl))
  have ht := (sum_inner_le (S := D) (l := 0) (g := fun x => max (r x ^ κ - B ^ κ) 0)
    (fun _ => le_max_right _ _)).trans (mul_le_mul_of_nonneg_left
      ((sum_rpow_excess_le (sitesOfCells D 0) r hr hB hκ).trans hs) (by norm_num))
  have h := (Finset.single_le_sum (f := fun b => max (meanChain (radiusPower p κ) l b.1 b.2 - B ^ κ) 0)
    (fun _ _ => le_max_right _ _) hc).trans (sum_excess_le hodd D _ _ l hl)
  have ht' := h.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [pow_zero, div_one, div_pow, one_pow, pow_right_comm (F.blockSide : ℝ) 4] at ht'
  have he : (1 / ((F.blockSide : ℝ) ^ l) ^ 4) * (4 * (144 * B ^ 4 * B ^ κ)) = 9 / 64 * B ^ κ := by
    unfold B
    field_simp
    <;> ring
  rw [he] at ht'
  change _ ≤ 5 / 4 * B ^ κ; linarith only [(le_max_left _ _).trans ht', (Real.rpow_nonneg hB.le κ)]
theorem meanChain_radiusPower_le_scaleRadius (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) (p : F.Site 0)
    {κ : ℝ} (hκ : |κ| ≤ 1 / 6) (l : ℕ) (hl : l ≤ F.top) (D : Finset F.Cell)
    {c : F.Site l × Fin 4} (hc : c ∈ innerBonds D l) :
    meanChain (radiusPower p κ) l c.1 c.2 ≤ 5 / 2 * scaleRadius F l p c.1 ^ κ := by
  have hκ1 := abs_le.1 hκ
  set ρ := scaleRadius F l p c.1 with hρ
  have hρpos : 0 < ρ := scaleRadius_pos hodd.pos _ _ _
  have hρκ : 0 ≤ ρ ^ κ := Real.rpow_nonneg hρpos.le _
  set N : ℝ := (F.blockSide : ℝ) ^ F.top with hN
  set B : ℝ := (F.blockSide : ℝ) ^ l with hB
  have hBpos : 0 < B := by positivity
  set d : ℝ := ((baseDistance c.1 p : ℕ) : ℝ) with hd
  have hρdef : ρ = min N (max B d) := rfl
  have two {q : ℝ} (hq : q ≤ 1 / 6) : (64 : ℝ) ^ q ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64) hq).trans_eq ?_
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rcases le_total 0 κ with hpos | hneg
  · have hm : min N (d + 4 * B) ≤ 5 * ρ := by
      rw [hρdef, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 5)]
      refine min_le_min (by linarith [show 0 ≤ N by positivity]) ?_
      linarith only [le_max_left B d, le_max_right B d]
    refine meanChain_radius_bound hodd h2 p (fun r => r ^ κ) l hl c.1 c.2 _ fun r hr _ hhi =>
      (Real.rpow_le_rpow hr.le (hhi.trans hm) hpos).trans ?_
    rw [Real.mul_rpow (by norm_num) hρpos.le]; refine mul_le_mul_of_nonneg_right ?_ hρκ
    exact (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) ≤ 64) hpos).trans
      ((two hκ1.2).trans (by norm_num))
  · have hmax : ρ ≤ max B d := min_le_right _ _
    have hscale (r : ℝ) (hr : (1 / 64) * ρ ≤ r) : r ^ κ ≤ 2 * ρ ^ κ := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hr hneg).trans ?_
      rw [Real.mul_rpow (by norm_num) hρpos.le]; refine mul_le_mul_of_nonneg_right ?_ hρκ
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 64), ← Real.rpow_neg (by norm_num)]
      exact two (by linarith)
    rcases le_or_gt (8 * B) d with hfar | hnear
    · refine meanChain_radius_bound hodd h2 p (fun r => r ^ κ) l hl c.1 c.2 _ fun r _ hlo _ =>
        (hscale r (le_trans ?_ hlo)).trans (by linarith only [hρκ])
      rw [max_eq_right (by linarith : B ≤ d)] at hmax
      exact le_min (by linarith [show ρ ≤ N from min_le_left _ _]) (by linarith)
    · have hb := hscale (B / 8) (by linarith [max_le (by linarith : B ≤ 8 * B) hnear.le])
      have h := meanChain_radiusPower_le hodd p hneg (by linarith) l hl D hc
      rw [← hB] at h; linarith only [h, hb, hρκ]
end Chains
open Chains in
theorem sum_weighted_four_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) (D : Finset F.Cell)
    (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) (l : ℕ) (hl : l ≤ F.top)
    (a : F.Site 0 → Fin 4 → ℝ) (ha : ∀ x d, 0 ≤ a x d) :
    ∑ c ∈ innerBonds D l, (scaleRadius F l p c.1 ^ (-θ) * nestedAverage a l c.1 c.2) ^ 4 ≤
      (5 / 2 : ℝ) ^ 3 * ∑ b ∈ innerBonds D 0, (scaleRadius F 0 p b.1 ^ (-θ) * a b.1 b.2) ^ 4 := by
  let κ := θ * 4 / 3
  have hκ : |κ| ≤ 1 / 6 := by
    unfold κ; rw [abs_div, abs_mul]
    norm_num; linarith
  let G := meanChain (radiusPower p κ)
  have hGpos (m) : ∀ x d, 0 < G m x d := by
    induction m with
    | zero => exact fun x _ => Real.rpow_pos_of_pos (scaleRadius_pos hodd.pos 0 p x) _
    | succ m ih =>
      exact @fun x d => mul_pos (by positivity : 0 < 1 / (F.blockSide : ℝ)) (lineBlockAverage_pos hodd ih _)
  let f := nestedAverage a
  have hf := nestedAverage_nonneg ha
  let Nrm := fun m => ∑ b ∈ innerBonds D m, f m b.1 b.2 ^ 4 * ((G m b.1 b.2)⁻¹) ^ 3
  have hiter (m) (hm : m ≤ F.top) : Nrm m ≤ Nrm 0 := by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := lineBlockAverage_weighted_pow_le (B := D) (l := m) hm hodd (innerBonds D (m + 1))
        subset_rfl (hGpos m) (hf m) 4 (by decide)
      rw [div_self (by positivity), one_mul] at h; exact h.trans (ih (by omega))
  have dualPower {ρ : ℝ} (hρ : 0 < ρ) : (ρ ^ (-θ)) ^ 4 = ((ρ ^ κ)⁻¹) ^ 3 := by
    rw [← Real.rpow_neg hρ.le, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le]
    congr 1; unfold κ
    push_cast; ring
  have hbot : Nrm 0 = ∑ b ∈ innerBonds D 0, (scaleRadius F 0 p b.1 ^ (-θ) * a b.1 b.2) ^ 4 := by
    refine Finset.sum_congr rfl fun b _ => ?_; simp only [f, G, meanChain, nestedAverage, radiusPower]
    rw [mul_pow, dualPower (scaleRadius_pos hodd.pos 0 p b.1), mul_comm]
  have htop : ∑ c ∈ innerBonds D l, (scaleRadius F l p c.1 ^ (-θ) * f l c.1 c.2) ^ 4 ≤ (5 / 2 : ℝ) ^ 3 * Nrm l := by
    unfold Nrm; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c hc => ?_
    have hρ := scaleRadius_pos (F := F) hodd.pos l p c.1
    have hcmp := meanChain_radiusPower_le_scaleRadius hodd h2 p hκ l hl D hc
    have hGc := hGpos l c.1 c.2
    have h3 : (scaleRadius F l p c.1 ^ κ)⁻¹ ≤ 5 / 2 * (G l c.1 c.2)⁻¹ := by
      have hpk : 0 < scaleRadius F l p c.1 ^ κ := Real.rpow_pos_of_pos hρ _
      rwa [inv_le_comm₀ hpk (by positivity), mul_inv, inv_inv, inv_mul_le_iff₀ (by norm_num)]
    rw [mul_pow, dualPower hρ, mul_comm (f l c.1 c.2 ^ 4), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 _) (pow_nonneg (hf _ _ _) _)
  exact hbot ▸ htop.trans (mul_le_mul_of_nonneg_left (hiter l hl) (by positivity))
end YangMills.Construction.WeightedAverages

namespace YangMills.Construction.LevelRecursion
open BlockAverages BlockLines WeightedAverages WeightedAverages.Chains LatticeFractionalIntegration
theorem lineBlockAverage_add {l : ℕ} (f g : F.Site l → Fin 4 → ℝ) (c : F.Site (l + 1) × Fin 4) :
    lineBlockAverage (fun x d => f x d + g x d) c = lineBlockAverage f c + lineBlockAverage g c := by
  simp only [lineBlockAverage, Finset.sum_add_distrib, mul_add]
theorem lineBlockAverage_mono_on {D : Finset F.Cell} {l : ℕ} (hl : l < F.top) (hodd : Odd F.blockSide)
    {f g : F.Site l → Fin 4 → ℝ} (h : ∀ b ∈ innerBonds D l, f b.1 b.2 ≤ g b.1 b.2) {c : F.Site (l + 1) × Fin 4}
    (hc : c ∈ innerBonds D (l + 1)) : lineBlockAverage f c ≤ lineBlockAverage g c := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun r hr => ?_
  exact h _ (lineBond_mem_innerBonds hl hodd c hc k hk r (Finset.mem_range.1 hr))
def scaleWeight (p : F.Site 0) (θ : ℝ) (m : ℕ) (x : F.Site m) : ℝ := scaleRadius F m p x ^ (-θ)
theorem scaleWeight_pos (hodd : Odd F.blockSide) (p : F.Site 0) (θ : ℝ) (m : ℕ) (x : F.Site m) :
    0 < scaleWeight p θ m x := Real.rpow_pos_of_pos (scaleRadius_pos hodd.pos _ _ _) _
def weightedScaleNorm (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (P m : ℕ) (f : F.Site m → Fin 4 → ℝ) : ℝ :=
  finsetLpNorm P (innerBonds D m) fun b => scaleWeight p θ m b.1 * f b.1 b.2
theorem weightedScaleNorm_const_mul {P : ℕ} (hP : 1 ≤ P) (D : Finset F.Cell) (p : F.Site 0) (ϑ : ℝ) (m : ℕ)
    (f : F.Site m → Fin 4 → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weightedScaleNorm D p ϑ P m (fun x i => c * f x i) = c * weightedScaleNorm D p ϑ P m f := by
  unfold weightedScaleNorm; rw [← finsetLpNorm_scale hP _ _ hc]; congr 1
  funext b; ring
theorem sum_inv_pow_le_two {L : ℝ} (hL : 2 ≤ L) (m : ℕ) : ∑ i ∈ Finset.range m, (1 / L) ^ (m - 1 - i) ≤ 2 := by
  rw [Finset.sum_range_reflect (fun i => (1 / L) ^ i)]
  have h1 : 1 / L ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hL
  exact (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) h1 k).trans (sum_geometric_two_le m)

theorem eighthRoot_le_half {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : 2 * K ≤ (L / 2) ^ 7) :
    (K * L) ^ (1 / 8 : ℝ) ≤ L / 2 := by
  rw [one_div, Real.rpow_inv_le_iff_of_pos (mul_nonneg hK hL)
    (div_nonneg hL (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num : (0 : ℝ) < 8),
    show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right h hL]
theorem weightedScaleNorm_average_le_half (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    (D : Finset F.Cell) (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8) {j : ℕ} (hj : j < F.top)
    (f : F.Site j → Fin 4 → ℝ) (hf : ∀ x d, 0 ≤ f x d) :
    weightedScaleNorm D p θ 2 (j + 1) (fun x d => lineBlockAverage f (x, d)) ≤
      1 / 2 * weightedScaleNorm D p θ 2 j f := by
  have hL : (3 : ℝ) ≤ F.blockSide := by
    have h : 3 ≤ F.blockSide := by obtain ⟨k, hk⟩ := hodd; omega
    exact_mod_cast h
  have hhalf : (4 * (F.blockSide : ℝ)) ^ (1 / 8 : ℝ) ≤ F.blockSide / (2 : ℝ) :=
    eighthRoot_le_half (by norm_num) (Nat.cast_nonneg _)
      ((by norm_num : (2 : ℝ) * 4 ≤ (3 / 2) ^ 7).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 7))
  refine finsetLpNorm_le_of_sum_pow_le (by decide : 1 ≤ 2) _ _ _ _ (by norm_num) ?_
  simp only [sq_abs, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  refine sum_weighted_lineBlockAverage_sq_le hj hodd f hf (lineBlockAverage f)
    (lineBlockAverage_nonneg hf) (fun _ => le_rfl) _ (scaleWeight_pos hodd p θ) fun c h hh r hr => ?_
  rw [lineBond_fst]
  have hratio := scaleRadius_rpow_ratio_le hodd hθ hj c.1 _
    (natAbs_of_twoBlockHull hodd.pos (add_smul_basisVector_mem_twoBlockHull hh c.2 (Finset.mem_range.1 hr).le)) p
  have hx := scaleRadius_pos hodd.pos j p (refineSite c.1 + siteOfCoords j (h + (r : ℤ) • basisVector c.2))
  rw [Real.div_rpow (scaleRadius_pos hodd.pos (j + 1) p c.1).le hx.le, div_le_iff₀ (by positivity)] at hratio
  exact hratio.trans (mul_le_mul_of_nonneg_right hhalf (by positivity))
theorem baseTransport_norm_le (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide) (D : Finset F.Cell) (p : F.Site 0) {θ : ℝ}
    (hθ : |θ| ≤ 1 / 8) (a : F.Site 0 → Fin 4 → ℝ) (ha : ∀ x d, 0 ≤ a x d) (m : ℕ) (hm : m ≤ F.top)
    (P : ℕ) (hP : P = 4 ∨ P = 2) :
    weightedScaleNorm D p θ P m (nestedAverage a m) ≤ 2 * weightedScaleNorm D p θ P 0 a := by
  rcases hP with rfl | rfl
  · have h := sum_weighted_four_le hodd h2 D p hθ m hm a ha
    refine finsetLpNorm_le_of_sum_pow_le (by norm_num) _ _ _ _ (by positivity) ?_
    have e (x : ℝ) : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    simp only [e]; refine h.trans ?_
    refine mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  · induction m with
    | zero => exact le_mul_of_one_le_left (finsetLpNorm_nonneg _ _ _) (by norm_num)
    | succ m ih =>
      refine (weightedScaleNorm_average_le_half hodd h2 D p hθ hm (nestedAverage a m)
        (nestedAverage_nonneg ha m)).trans ?_
      exact (mul_le_of_le_one_left (finsetLpNorm_nonneg _ _ _) (by norm_num)).trans (ih (by omega))
theorem weightedScaleNorm_two_le_four (hodd : Odd F.blockSide) {D : Finset F.Cell} (hD : D.card ≤ 81)
    (p : F.Site 0) (θ : ℝ) (m : ℕ) (f : F.Site m → Fin 4 → ℝ) :
    weightedScaleNorm D p θ 2 m f ≤ 5 * (F.blockSide : ℝ) ^ (F.top - m) * weightedScaleNorm D p θ 4 m f := by
  have h := finsetLpNorm_le_of_card (by decide : 0 < 4) (innerBonds D m) (fun _ => 1) (by positivity) zero_le_one
    (BlockLines.card_innerBonds_le_five_mul_pow hodd hD m) (by simp)
  simpa only [weightedScaleNorm, one_mul, mul_one] using (finsetLpNorm_two_mul_le (innerBonds D m) (fun _ => 1)
    (fun b => scaleWeight p θ m b.1 * f b.1 b.2)).trans (mul_le_mul_of_nonneg_right h (finsetLpNorm_nonneg _ _ _))
/-- Carry just the accumulated error alongside the nested average. The inductive
bound on the whole field allows the new error to depend on the previous level. -/
theorem weightedScaleNorm_le_of_recursion (hodd : Odd F.blockSide) (h2 : 2 ≤ F.blockSide)
    (D : Finset F.Cell) (p : F.Site 0) {θ : ℝ} (hθ : |θ| ≤ 1 / 8)
    (a : (m : ℕ) → F.Site m → Fin 4 → ℝ) (ha : ∀ m x d, 0 ≤ a m x d)
    {B : ℝ} (hB0 : 0 ≤ B) (P : ℕ) (hP : P = 4 ∨ P = 2) (m : ℕ) (hm : m ≤ F.top)
    (hstep : ∀ i < m, weightedScaleNorm D p θ P i (a i) ≤ weightedScaleNorm D p θ P i (nestedAverage (a 0) i) + 2 * B →
      ∃ s : F.Site (i + 1) → Fin 4 → ℝ, weightedScaleNorm D p θ 2 (i + 1) s ≤ B ∧
        ∀ c ∈ innerBonds D (i + 1), a (i + 1) c.1 c.2 ≤ lineBlockAverage (a i) c + s c.1 c.2) :
    weightedScaleNorm D p θ P m (a m) ≤ weightedScaleNorm D p θ P m (nestedAverage (a 0) m) + 2 * B := by
  have h1 : 1 ≤ P := by omega
  let v := nestedAverage (a 0)
  have total (i) (ε : F.Site i → Fin 4 → ℝ) (he : ∀ b ∈ innerBonds D i, a i b.1 b.2 ≤ v i b.1 b.2 + ε b.1 b.2)
      (hb : weightedScaleNorm D p θ 2 i ε ≤ 2 * B) :
      weightedScaleNorm D p θ P i (a i) ≤ weightedScaleNorm D p θ P i (v i) + 2 * B := by
    refine le_trans ?_ ((finsetLpNorm_add_le h1 (innerBonds D i) (fun b => scaleWeight p θ i b.1 * v i b.1 b.2)
      (fun b => scaleWeight p θ i b.1 * ε b.1 b.2)).trans (add_le_add le_rfl ?_))
    · refine finsetLpNorm_mono h1 _ fun b h => ?_
      have hw := (scaleWeight_pos hodd p θ i b.1).le; rw [← mul_add, abs_of_nonneg (mul_nonneg hw (ha _ _ _))]
      exact (mul_le_mul_of_nonneg_left (he b h) hw).trans (le_abs_self _)
    · rcases hP with rfl | rfl
      · exact (finsetLpNorm_four_le_two _ _).trans hb
      · exact hb
  have main (i) : i ≤ m → ∃ ε : F.Site i → Fin 4 → ℝ, (∀ x d, 0 ≤ ε x d) ∧
      (∀ b ∈ innerBonds D i, a i b.1 b.2 ≤ v i b.1 b.2 + ε b.1 b.2) ∧ weightedScaleNorm D p θ 2 i ε ≤ 2 * B := by
    induction i with
    | zero =>
      refine @fun _ => ⟨fun _ _ => 0, fun _ _ => le_rfl, fun b _ => by simp [v, nestedAverage], ?_⟩
      simpa only [weightedScaleNorm, mul_zero, finsetLpNorm_zero (by decide : 1 ≤ 2)]
        using (show 0 ≤ 2 * B by positivity)
    | succ i ih =>
      intro hi
      obtain ⟨ε, hε, he, hb⟩ := ih (by omega); obtain ⟨s, hsize, hrec⟩ := hstep i hi (total i ε he hb)
      -- Taking the absolute value preserves the source norm and gives a nonnegative error.
      let u := fun x d => |s x d|
      have hu : weightedScaleNorm D p θ 2 (i + 1) u ≤ B := by
        simpa only [u, weightedScaleNorm, finsetLpNorm, abs_mul, abs_abs] using hsize
      have hi' : i < F.top := hi.trans hm; let t := fun x d => lineBlockAverage ε (x, d)
      refine ⟨fun x d => t x d + u x d, fun _ _ => add_nonneg (lineBlockAverage_nonneg hε _) (abs_nonneg _), ?_, ?_⟩
      · intro c hc
        have hadd := lineBlockAverage_mono_on hi' hodd (f := a i) (g := fun x d => v i x d + ε x d) he hc
        rw [lineBlockAverage_add] at hadd
        exact (hrec c hc).trans ((add_le_add hadd (le_abs_self _)).trans_eq (add_assoc _ _ _))
      · have ht : weightedScaleNorm D p θ 2 (i + 1) t ≤ B :=
          (weightedScaleNorm_average_le_half hodd h2 D p hθ hi' ε hε).trans (by linarith only [hb])
        simp only [weightedScaleNorm, mul_add]; rw [two_mul]
        exact (finsetLpNorm_add_le (by decide : 1 ≤ 2) (innerBonds D (i + 1))
          (fun c => scaleWeight p θ (i + 1) c.1 * t c.1 c.2)
          (fun c => scaleWeight p θ (i + 1) c.1 * u c.1 c.2)).trans (add_le_add ht hu)
  obtain ⟨ε, _, he, hb⟩ := main m le_rfl; exact total m ε he hb
end YangMills.Construction.LevelRecursion

namespace YangMills.Construction.WeightedAverages.Sums
open BlockAverages WeightedAverages.Chains BlockLines
open CellDistanceSums (expCellCount sum_exp_cellSupDist_le)
/-- Split at half the outer radius. The exceptional core costs only a
sixteenth of the ambient volume in four dimensions. -/
theorem sum_scaled_radius_powers {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide) (X : Finset (F.Site l))
    (p : F.Site 0) {e C : ℝ} (he0 : 0 ≤ e) (hC : 0 ≤ C) (hc : (C / 16 + 81) * 2 ^ e ≤ C) :
    ∑ x ∈ X, (scaleRadius F l p x / (F.blockSide : ℝ) ^ F.top) ^ (-e) ≤
      2 ^ e * (C / 16 * (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 + X.card) := by
  let N := (F.blockSide : ℝ) ^ F.top
  have hN : 0 < N := by unfold N; positivity
  have hr (x) := scaleRadius_pos hL l p x
  have hs := sum_radius_below hl hL X p (neg_nonpos.mpr he0) hC (by rwa [neg_neg]) (N / 2) (by positivity) (by linarith)
  have split := sum_rpow_le_cutoff (Finset.Subset.refl X) (scaleRadius F l p) hr (half_pos hN) (neg_nonpos.mpr he0)
  have ht (x) : (scaleRadius F l p x / N) ^ (-e) = scaleRadius F l p x ^ (-e) / N ^ (-e) :=
    Real.div_rpow (hr x).le hN.le _
  rw [Finset.sum_congr rfl (fun x _ => ht x), ← Finset.sum_div, div_le_iff₀ (by positivity)]
  have hq : N / (F.blockSide : ℝ) ^ l = (F.blockSide : ℝ) ^ (F.top - l) :=
    by rw [pow_sub₀ _ (by positivity) hl, div_eq_mul_inv]
  refine (split.trans (add_le_add hs le_rfl)).trans_eq ?_
  rw [div_right_comm N 2, hq, Real.div_rpow hN.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  push_cast; ring
private theorem sum_scaleRadius_div_rpow_neg_le {l : ℕ} (hl : l ≤ F.top) (hL : 0 < F.blockSide) (X : Finset (F.Site l))
    (p : F.Site 0) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 4) :
    ∑ x ∈ X, (scaleRadius F l p x / (F.blockSide : ℝ) ^ F.top) ^ (-e) ≤
      3 / 2 * (144 / 16 * (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 + X.card) := by
  have h := two_rpow_small he
  exact (sum_scaled_radius_powers hl hL X p he0 (C := 144) (by norm_num) (by linarith)).trans
    (mul_le_mul_of_nonneg_right h (by positivity))
theorem card_sitesOfCells_enclosingCell_le (hodd : Odd F.blockSide) (S : Finset F.Cell) (l : ℕ) (z : F.Cell) :
    (((sitesOfCells S l).filter fun x => enclosingCell x = z).card : ℝ) ≤
      (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 := by
  have hsub : ((sitesOfCells S l).filter fun x => enclosingCell x = z) ⊆ sitesOfCells {z} l := by
    intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact BlockLines.mem_sitesOfCells_of_enclosingCell_mem hodd h1 (by simp [h2])
  have h1 := (Finset.card_le_card hsub).trans (card_sitesOfCells_le hodd {z} l)
  simp only [Finset.card_singleton, one_mul] at h1; exact_mod_cast h1
theorem sum_sitesOfCells_decayWeights_sq_le (hodd : Odd F.blockSide) {l : ℕ} (hl : l ≤ F.top) (S : Finset F.Cell)
    {δ θ : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) (p : F.Site 0) (y₀ : F.Cell) : ∑ x ∈ sitesOfCells S l,
    decayWeights F δ θ p y₀ l x ^ 2 ≤ 15 * expCellCount δ * (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 := by
  have hmaps : ∀ x ∈ sitesOfCells S l, enclosingCell x ∈ S := fun x hx => enclosingCell_mem hodd hx
  set Q : ℝ := (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 with hQ
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcell : ∀ z ∈ S, ∑ x ∈ sitesOfCells S l with enclosingCell x = z, decayWeights F δ θ p y₀ l x ^ 2 ≤
      Real.exp (-(2 * δ) * cellSupDist z y₀) * (15 * Q) := fun z _ => by
    have h := sum_scaleRadius_div_rpow_neg_le hl hodd.pos ((sitesOfCells S l).filter fun x => enclosingCell x = z)
      p (e := 2 * θ) (by positivity) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (by
      linarith [card_sitesOfCells_enclosingCell_le hodd S l z])) (Real.exp_pos _).le)
    rw [Finset.mul_sum]; refine le_of_eq (Finset.sum_congr rfl fun x hx => ?_)
    have hr := div_nonneg (scaleRadius_pos hodd.pos l p x).le (pow_nonneg (Nat.cast_nonneg F.blockSide) F.top)
    rw [decayWeights, (Finset.mem_filter.1 hx).2, mul_pow, ← Real.exp_nat_mul,
      ← Real.rpow_natCast (_ ^ (-θ)), ← Real.rpow_mul hr]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  refine (Finset.sum_le_sum hcell).trans ?_; rw [← Finset.sum_mul]
  calc _ ≤ expCellCount δ * (15 * Q) := mul_le_mul_of_nonneg_right (sum_exp_cellSupDist_le hδ S y₀) (by positivity)
    _ = _ := by ring
theorem sum_innerPlaquettes_le {S : Finset F.Cell} {l : ℕ} {g : F.Site l → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ q ∈ innerPlaquettes S l, g q.1 ≤ 16 * ∑ x ∈ sitesOfCells S l, g x := by
  have hsub : innerPlaquettes S l ⊆ sitesOfCells S l ×ˢ (Finset.univ ×ˢ Finset.univ) := Finset.filter_subset _ _
  calc _ ≤ ∑ b ∈ sitesOfCells S l ×ˢ ((Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4))), g b.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _
    _ = _ := by simp [Finset.sum_product, Finset.mul_sum]
theorem sum_innerBonds_scaleRadius_rpow_neg_le (hodd : Odd F.blockSide) {l : ℕ} (hl : l ≤ F.top)
    {D : Finset F.Cell} (hD : D.card ≤ 81) (p : F.Site 0) {e : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1 / 4) :
    ∑ b ∈ innerBonds D l, (scaleRadius F l p b.1 / (F.blockSide : ℝ) ^ F.top) ^ (-e) ≤
      625 * (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 := by
  have h1 := Chains.sum_inner_le (S := D) (l := l)
    (g := fun x => (scaleRadius F l p x / (F.blockSide : ℝ) ^ F.top) ^ (-e))
    (fun x => Real.rpow_nonneg (div_nonneg (scaleRadius_pos hodd.pos l p x).le (by positivity)) _)
  have h2 := sum_scaleRadius_div_rpow_neg_le hl hodd.pos (sitesOfCells D l) p he0 he
  suffices h3 : ((sitesOfCells D l).card : ℝ) ≤ 81 * (((F.blockSide ^ (F.top - l) : ℕ) : ℝ)) ^ 4 by linarith [Nat.cast_nonneg (α := ℝ) (sitesOfCells D l).card]
  · exact_mod_cast (card_sitesOfCells_le hodd D l).trans (Nat.mul_le_mul_right _ hD)
end YangMills.Construction.WeightedAverages.Sums

namespace YangMills.Construction.LevelRecursion
open YangMills.Construction.BlockAverages YangMills.Construction.BlockLines YangMills.Construction.WeightedAverages.Sums YangMills.Construction.WeightedAverages.Chains
theorem sum_mul_le_weightedScaleNorm (hodd : Odd F.blockSide) (D : Finset F.Cell) (p : F.Site 0) (θ : ℝ) (m : ℕ)
    (f g : F.Site m → Fin 4 → ℝ) : ∑ b ∈ innerBonds D m, f b.1 b.2 * g b.1 b.2 ≤
      weightedScaleNorm D p θ 2 m f * weightedScaleNorm D p (-θ) 2 m g := by
  unfold weightedScaleNorm; rw [finsetLpNorm_two_eq_sqrt, finsetLpNorm_two_eq_sqrt]
  have e (b : F.Site m × Fin 4) : f b.1 b.2 * g b.1 b.2 =
      (scaleWeight p θ m b.1 * f b.1 b.2) * (scaleWeight p (-θ) m b.1 * g b.1 b.2) := by
    rw [mul_mul_mul_comm, scaleWeight, scaleWeight, neg_neg,
      ← Real.rpow_add (scaleRadius_pos hodd.pos m p b.1), neg_add_cancel, Real.rpow_zero, one_mul]
  simp only [e]; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
theorem sum_innerBonds_le_weightedScaleNorm (hodd : Odd F.blockSide) {l : ℕ} (hl : l ≤ F.top) {D : Finset F.Cell}
    (hD : D.card ≤ 81) (p : F.Site 0) {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) {f : F.Site l → Fin 4 → ℝ} :
    ∑ b ∈ innerBonds D l, f b.1 b.2 ≤ 25 * ((F.blockSide ^ (F.top - l) : ℕ) : ℝ) ^ 2 *
    ((F.blockSide : ℝ) ^ F.top) ^ (-θ) * weightedScaleNorm D p (-θ) 2 l f := by
  set N : ℝ := (F.blockSide : ℝ) ^ F.top with hN
  have hN0 : 0 < N := by positivity [hodd.pos]
  set Q : ℝ := ((F.blockSide ^ (F.top - l) : ℕ) : ℝ) with hQ
  have hr (x : F.Site l) : 0 < scaleRadius F l p x := scaleRadius_pos hodd.pos l p x
  have h1 := sum_mul_le_weightedScaleNorm hodd D p θ l (fun _ _ => 1) f; simp only [one_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (finsetLpNorm_nonneg _ _ _))
  simp only [weightedScaleNorm, finsetLpNorm_two_eq_sqrt, scaleWeight, mul_one]
  have h2 : ∑ b ∈ innerBonds D l, (scaleRadius F l p b.1 ^ (-θ)) ^ 2 ≤ (N ^ (-θ)) ^ 2 * (625 * Q ^ 4) := by
    have h3 := sum_innerBonds_scaleRadius_rpow_neg_le hodd hl hD p (e := 2 * θ) (by positivity) (by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)); rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
    rw [Real.div_rpow (hr _).le hN0.le, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hr _).le,
      ← Real.rpow_mul hN0.le, mul_div_assoc', show -θ * ((2 : ℕ) : ℝ) = -(2 * θ) by push_cast; ring]
    field_simp
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h2.trans_eq (by ring)⟩
end YangMills.Construction.LevelRecursion

namespace YangMills.Construction.BlockAverages.CellDistances
theorem cellSupDist_mul_le_baseDistance_add (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top)
    (x : F.Site j) (Y : F.Cell) : (cellSupDist (enclosingCell x) Y : ℤ) * (F.blockSide : ℤ) ^ F.top ≤
      baseDistance x (cellCentre 0 Y) + (F.blockSide : ℤ) ^ F.top := by
  let N := F.blockSide ^ F.top; let d := baseDistance x (cellCentre 0 Y)
  have hN : 0 < N := pow_pos hodd.pos _
  have hceil : d ≤ (d / N + 1) * N := by nlinarith [Nat.div_add_mod d N, Nat.mod_lt d hN]
  have hc : cellSupDist (enclosingCell x) Y ≤ d / N + 1 := by
    rw [← GaugeChangeDensity.enclosingCell_baseSite hodd hj x]
    exact PatchPoints.cellSupDist_enclosingCell_le hodd (baseSite x) Y _
      fun i => (WeightedAverages.Chains.natAbs_le_baseDistance x (cellCentre 0 Y) i).trans hceil
  have hn : cellSupDist (enclosingCell x) Y * N ≤ d + N := calc
    _ ≤ (d / N + 1) * N := Nat.mul_le_mul_right _ hc
    _ = d / N * N + N := by rw [Nat.add_mul, one_mul]
    _ ≤ _ := Nat.add_le_add_right (Nat.div_mul_le_self d N) _
  dsimp only [d, N] at hn; exact_mod_cast hn
theorem exists_bounded_offsets_from_cell (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top)
    (x : F.Site j) (Y : F.Cell) {d : ℕ} (hd : cellSupDist (enclosingCell x) Y ≤ d) :
    ∃ o h : Fin 4 → ℤ, (∀ i, |o i| ≤ (d : ℤ)) ∧ h ∈ centredCube (F.blockSide ^ (F.top - j)) ∧
      enclosingCell x = Y + siteOfCoords F.top o ∧ x = cellCentre j (enclosingCell x) + siteOfCoords j h ∧
      let p := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * o i) + h
      x = cellCentre j Y + siteOfCoords j p ∧ ∀ i,
        |p i| + 1 ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ (F.top - j) ∧
        (F.blockSide : ℤ) ^ j * (|p i| + 1) ≤ ((d + 1 : ℕ) : ℤ) * (F.blockSide : ℤ) ^ F.top := by
  obtain ⟨h, hh, ex⟩ := exists_offset_from_enclosingCell hodd x
  let o := cellDisplacement Y (enclosingCell x)
  have hc : enclosingCell x = Y + siteOfCoords F.top o := (PatchLocality.add_siteOfCoords_cellDisplacement _ _).symm
  have ho (i) : |o i| ≤ (d : ℤ) := (PatchLocality.abs_cellDisplacement_le i).trans (by exact_mod_cast hd)
  have hL : (0 : ℤ) < F.blockSide := by exact_mod_cast hodd.pos
  let N := (F.blockSide : ℤ) ^ (F.top - j)
  have hN : 0 < N := pow_pos hL _
  have htop : (F.blockSide : ℤ) ^ F.top = (F.blockSide : ℤ) ^ j * N := by
    dsimp only [N]; rw [← pow_add, show j + (F.top - j) = F.top by omega]
  refine ⟨o, h, ho, hh, hc, ex, ?_, fun i => ?_⟩
  · calc x = cellCentre j (enclosingCell x) + siteOfCoords j h := ex
      _ = _ := by rw [hc, cellCentre_add j hj, siteOfCoords_add, add_assoc]
  · have hh' := centredCube_mem_abs.mp hh i
    have hcast : ((F.blockSide ^ (F.top - j) : ℕ) : ℤ) = N := by simp [N]
    rw [hcast] at hh'
    have hb : |(N * o i + h i)| + 1 ≤ ((d + 1 : ℕ) : ℤ) * N := by
      have hsum := abs_add_le (N * o i) (h i); rw [abs_mul, abs_of_pos hN] at hsum
      have hcub : |h i| + 1 ≤ N := by omega
      push_cast; nlinarith only [hsum, hcub, mul_le_mul_of_nonneg_left (ho i) hN.le]
    refine ⟨hb, ?_⟩
    rw [htop]; exact (mul_le_mul_of_nonneg_left hb (pow_pos hL j).le).trans (le_of_eq (by ring))

theorem baseDistance_cellCentre_add_le {j : ℕ} (hj : j ≤ F.top) (Y : F.Cell) {ρ : ℕ}
    {p : Fin 4 → ℤ} (hp : ∀ i, (F.blockSide : ℤ) ^ j * |p i| ≤ (ρ : ℤ) * (F.blockSide : ℤ) ^ F.top) :
    (baseDistance (cellCentre j Y + siteOfCoords j p) (cellCentre 0 Y) : ℤ) ≤ (ρ : ℤ) * (F.blockSide : ℤ) ^ F.top := by
  have hsup : baseDistance (cellCentre j Y + siteOfCoords j p) (cellCentre 0 Y) ≤ (ρ * F.blockSide ^ F.top : ℕ) := by
    refine Finset.sup_le fun i _ => ?_
    have e : (baseSite (cellCentre j Y + siteOfCoords j p) - cellCentre 0 Y : F.Site 0) i =
        ((((F.blockSide : ℤ) ^ j * p i : ℤ)) : ZMod (F.period 0 i)) := by
      rw [baseSite_add j hj, baseSite_cellCentre j hj]; simp [siteOfCoords]
    refine e.symm ▸ (BlockWeights.natAbs_valMinAbs_intCast_le _).trans ?_
    have h2 : (((F.blockSide : ℤ) ^ j * p i).natAbs : ℤ) ≤ ((ρ * F.blockSide ^ F.top : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (F.blockSide : ℤ) ^ j)]
      push_cast; exact (hp i)
    exact_mod_cast h2
  exact_mod_cast hsup
theorem baseDistance_le_cellSupDist_add_one_mul (hodd : Odd F.blockSide) {j : ℕ}
    (hj : j ≤ F.top) (x : F.Site j) (Y : F.Cell) :
    (baseDistance x (cellCentre 0 Y) : ℤ) ≤ (cellSupDist (enclosingCell x) Y + 1 : ℕ) * (F.blockSide : ℤ) ^ F.top := by
  obtain ⟨o, h, _, _, _, _, ex, hb⟩ := exists_bounded_offsets_from_cell hodd hj x Y (le_refl _)
  let p := (fun i => (F.blockSide : ℤ) ^ (F.top - j) * o i) + h
  have hd := baseDistance_cellCentre_add_le hj Y (p := p) (ρ := cellSupDist (enclosingCell x) Y + 1)
    fun i => le_trans (mul_le_mul_of_nonneg_left (show |p i| ≤ |p i| + 1 by omega)
      (by positivity)) (hb i).2
  have hp : x = cellCentre j Y + siteOfCoords j p := ex; rwa [← hp] at hd
end YangMills.Construction.BlockAverages.CellDistances
end
