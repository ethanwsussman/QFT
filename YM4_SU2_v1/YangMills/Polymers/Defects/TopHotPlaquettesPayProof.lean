import YangMills.Polymers.Defects.BoxesByTheirCorners
import YangMills.Polymers.Defects.ExcitedCellsPayProof
import YangMills.Polymers.Defects.CurvatureBelowTheElementsAtItsCornersProof
import YangMills.Polymers.Defects.CrowdedCellsAreFewProof
import YangMills.Polymers.Defects.SquareGoesDownProof
open scoped Quaternion Classical
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.ChainEnergies
open BlockAverages LumpContours
theorem continuous_cutChainEnergy (a : ℝ) (j : ℕ) (S : Finset (F.Site j)) :
    Continuous fun U : F.FieldChain => cutChainEnergy a j S U := by
  unfold cutChainEnergy; refine Continuous.add ?_ (continuous_const.mul ?_)
  · refine continuous_finsetSum (cutPlaquettes (cutBelow 0 S)) fun p _ => ?_
    have hp : Continuous fun U : F.FieldChain => plaquetteHolonomy (U 0) p := (MinimalChain.continuous_pathHolonomy
      (F := F) (j := 0) [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] p.1).comp (continuous_apply 0)
    exact continuous_const.sub (Quaternion.continuous_re.comp (continuous_subtypeVal.comp hp))
  · refine continuous_finsetSum (Finset.range j) fun i _ => ?_
    refine continuous_finsetSum (cutBonds (cutBelow (i + 1) S)) fun c _ => ?_
    exact MinimalChain.continuous_blockFit (F := F) (j := i) (fun U : F.FieldChain => U i)
      (fun U => U (i + 1)) (continuous_apply i) (continuous_apply (i + 1)) c
theorem cutChainEnergy_nonneg {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (S : Finset (F.Site j)) (U : F.FieldChain) :
    0 ≤ cutChainEnergy a j S U := by
  refine add_nonneg (Finset.sum_nonneg fun _ _ => CutAction.plaquetteEnergy_nonneg _ _)
    (mul_nonneg ha (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => MinimalChain.blockFit_nonneg _ _ _))
theorem cutEffectiveAction_le {a : ℝ} (ha : 0 ≤ a) (j : ℕ) (S : Finset (F.Site j)) (U : F.FieldChain) :
    cutEffectiveAction a j S (U j) ≤ cutChainEnergy a j S U := by
  refine ciInf_le ?_ (⟨U, rfl⟩ : {W : F.FieldChain // W j = U j})
  exact ⟨0, Set.forall_mem_range.mpr fun W => cutChainEnergy_nonneg ha j S W.1⟩
theorem exists_minimizing_chain {a : ℝ} (j : ℕ) (S : Finset (F.Site j)) (V : F.GaugeField j) :
    ∃ U : F.FieldChain, U j = V ∧ cutChainEnergy a j S U = cutEffectiveAction a j S V := by
  have hclosed : IsClosed {U : F.FieldChain | U j = V} := isClosed_eq (continuous_apply j) continuous_const
  obtain ⟨U, hU, hmin⟩ := hclosed.isCompact.exists_sInf_image_eq
    ⟨Function.update (fun _ _ _ => 1) j V, Function.update_self _ _ _⟩ (continuous_cutChainEnergy a j S).continuousOn
  rw [Set.image_eq_range] at hmin; exact ⟨U, hU, hmin.symm⟩
theorem cutChainEnergy_top_eq (a : ℝ) (hL : Odd F.blockSide) (S : Finset F.Cell) (U : F.FieldChain) :
    cutChainEnergy a F.top S U = cutChainEnergy a F.depth (cutBelow F.depth S) U +
      a * ∑ c ∈ cutBonds S, blockFit (U F.depth) (U F.top) c := by
  have htop := CutAction.cutChainEnergy_sitesOfCells hL a S (le_refl F.top) U; rw [sitesOfCells_at_top] at htop
  have hlow := CutAction.cutChainEnergy_sitesOfCells hL a S (j := F.depth) (Nat.le_succ _) U
  rw [htop, BlockLevels.cutBelow_eq_sitesOfCells, hlow]
  have h := ColdInduction.cost_succ a S F.depth U; unfold innerBonds at h
  rwa [show sitesOfCells S (F.depth + 1) = S from sitesOfCells_at_top] at h
theorem plainBlockEnergy_le {a : ℝ} (ha : 0 ≤ a) (hL : Odd F.blockSide) (S : Finset F.Cell) (U : F.FieldChain) :
    plainBlockEnergy a S (U F.depth) (U F.top) ≤ cutChainEnergy a F.top S U := by
  rw [cutChainEnergy_top_eq a hL, plainBlockEnergy]
  exact add_le_add (cutEffectiveAction_le ha F.depth (cutBelow F.depth S) U) le_rfl
end YangMills.Construction.ChainEnergies

noncomputable section
namespace YangMills.Construction
open BlockAverages LumpContours SquareDescent BondContours GroupMeans
namespace CoercivityProof
theorem rectangle_mem_cutBelow {i j m : ℕ} (hij : i ≤ j) (hjm : j ≤ m) (hm : m ≤ F.top) (hL : Odd F.blockSide)
    (X : Finset (F.Site m)) (p : F.Site j × Fin 4 × Fin 4) (hp : p ∈ cutPlaquettes (cutBelow j X))
    {x : F.Site i} (hx : x ∈ sitesBelow i p.1) (r1 r2 : ℕ) (h1 : r1 ≤ F.blockSide ^ (j - i))
    (h2 : r2 ≤ F.blockSide ^ (j - i)) : x + r1 • unitStep i p.2.1 + r2 • unitStep i p.2.2 ∈ cutBelow i X := by
  simp only [cutPlaquettes, Finset.mem_filter] at hp; obtain ⟨-, -, hc⟩ := hp
  obtain ⟨a, ha, hx'⟩ := BlockLevels.moveAlongAxis hij (hjm.trans hm) hL hx p.2.1 h1
  obtain ⟨b, hb, hu⟩ := BlockLevels.moveAlongAxis hij (hjm.trans hm) hL hx' p.2.2 h2
  have hcorner : p.1 + a • unitStep j p.2.1 + b • unitStep j p.2.2 ∈ plaquetteCorners p := by
    simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton]
    interval_cases a <;> interval_cases b <;> simp
  have hin := hc hcorner; simp only [cutBelow, Finset.mem_biUnion] at hin ⊢
  exact match hin with | ⟨x0, hx0, hw⟩ => ⟨x0, hx0, BlockLevels.sitesBelow_trans hij hjm hm hL x0 hw hu⟩
def ellTwo {A : Type} (Y : Finset A) (f : A → ℝ) : ℝ := Real.sqrt (∑ x ∈ Y, f x ^ 2)
theorem ellTwo_nonneg {A : Type} (Y : Finset A) (f : A → ℝ) : 0 ≤ ellTwo Y f := Real.sqrt_nonneg _
theorem ellTwo_sq {A : Type} (Y : Finset A) (f : A → ℝ) : ellTwo Y f ^ 2 = ∑ x ∈ Y, f x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem ellTwo_le {A : Type} (Y : Finset A) (f : A → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (h : ∑ x ∈ Y, f x ^ 2 ≤ R ^ 2) : ellTwo Y f ≤ R := Real.sqrt_le_iff.2 ⟨hR, h⟩
theorem ellTwo_add {A : Type} (Y : Finset A) (f g : A → ℝ) :
    ellTwo Y (fun x => f x + g x) ≤ ellTwo Y f + ellTwo Y g := FinitePowerEstimates.sqrt_sum_sq_add_le Y f g
theorem ellTwo_mono {A : Type} (Y : Finset A) {f g : A → ℝ} (h0 : ∀ x ∈ Y, 0 ≤ f x) (h : ∀ x ∈ Y, f x ≤ g x) :
    ellTwo Y f ≤ ellTwo Y g := Real.sqrt_le_sqrt (Finset.sum_le_sum fun x hx => pow_le_pow_left₀ (h0 x hx) (h x hx) 2)
theorem ellTwo_const_mul {A : Type} (Y : Finset A) (f : A → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ellTwo Y (fun x => c * f x) = c * ellTwo Y f := CoordinateSeminorms.sqrt_sum_mul_sq Y c hc f
def sideOffset (l n : ℕ) (μ ν : Fin 4) (s : Fin 4) (r : ℕ) : F.Site l :=
  ![r • unitStep l μ, n • unitStep l μ + r • unitStep l ν,
    n • unitStep l μ + n • unitStep l ν - (r + 1) • unitStep l μ, n • unitStep l ν - (r + 1) • unitStep l ν] s
def sideDirection (μ ν : Fin 4) (s : Fin 4) : Fin 4 := ![μ, ν, μ, ν] s
theorem sumAroundSquare_eq_sum_sides {l : ℕ} (f : F.Site l × Fin 4 → ℝ) (x : F.Site l) (n : ℕ) (μ ν : Fin 4) :
    sumAroundSquare f x n μ ν = ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset (Fin 4)),
      f (x + sideOffset l n μ ν q.2 q.1, sideDirection μ ν q.2) := by
  rw [sumAroundSquare, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_; rw [Fin.sum_univ_four]
  simp only [sideOffset, sideDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [add_assoc, add_sub_assoc]
theorem card_sideIndex (n : ℕ) : ((Finset.range n ×ˢ (Finset.univ : Finset (Fin 4))).card : ℝ) = 4 * n := by
  simp; ring
theorem sum_sumAroundSquare_le {l : ℕ} (Y : Finset (F.Site l)) (C : Finset (F.Site l × Fin 4)) (f : F.Site l × Fin 4 →
    ℝ) (hf : ∀ c, 0 ≤ f c) (n : ℕ) (μ ν : Fin 4) (hC : ∀ x ∈ Y, ∀ r < n, ∀ s, (x + sideOffset l n μ ν s r,
    sideDirection μ ν s) ∈ C) : ∑ x ∈ Y, sumAroundSquare f x n μ ν ≤ (4 * n : ℝ) * ∑ c ∈ C, f c := by
  simp only [sumAroundSquare_eq_sum_sides]; rw [Finset.sum_comm]
  refine (Finset.sum_le_card_nsmul _ _ (∑ c ∈ C, f c) (fun q hq => ?_)).trans_eq ?_
  · exact FinitePowerEstimates.sum_comp_le_of_injOn (g := f) (T := fun x => (x + sideOffset l n μ ν q.2 q.1,
      sideDirection μ ν q.2)) (fun ⦃_⦄ _ ⦃_⦄ _ he => add_right_cancel (congrArg Prod.fst he))
      (fun x hx => hC x hx q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1) q.2) (fun c _ => hf c)
  · rw [nsmul_eq_mul, card_sideIndex]
theorem sum_sq_sumAroundSquare_le {l : ℕ} (Y : Finset (F.Site l)) (C : Finset (F.Site l × Fin 4))
    (f : F.Site l × Fin 4 → ℝ) (n : ℕ) (μ ν : Fin 4) (hC : ∀ x ∈ Y, ∀ r < n, ∀ s, (x + sideOffset l n μ ν s r,
    sideDirection μ ν s) ∈ C) : ∑ x ∈ Y, sumAroundSquare f x n μ ν ^ 2 ≤ (4 * n : ℝ) ^ 2 * ∑ c ∈ C, f c ^ 2 := by
  rw [sq (4 * n : ℝ), mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_sumAroundSquare_le Y C (fun c => f c ^ 2) (fun _ => sq_nonneg _) n μ ν hC) (by positivity))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x hx => ?_
  rw [sumAroundSquare_eq_sum_sides, sumAroundSquare_eq_sum_sides, ← card_sideIndex]
  exact sq_sum_le_card_mul_sum_sq
theorem nsmul_unitStep_injective {l n r r' : ℕ} (i : Fin 4) (hp : F.period l i = 0 ∨ n ≤ F.period l i)
    (hr : r < n) (hr' : r' < n) (h : r • (unitStep l i : F.Site l) = r' • unitStep l i) : r = r' := by
  have c := congrFun h i; simp [Pi.smul_apply, unitStep, siteOfCoords, nsmul_eq_mul] at c
  exact BondContours.natCast_zmod_injective_of_lt hp hr hr' c
theorem sideOffset_injOn {l : ℕ} (n : ℕ) (μ ν : Fin 4) (hp : ∀ k, F.period l k = 0 ∨ n ≤ F.period l k) (s : Fin 4) :
    Set.InjOn (fun r => (sideOffset l n μ ν s r : F.Site l)) (Finset.range n : Finset ℕ) := fun ⦃r⦄ hr ⦃r'⦄ hr' h => by
  refine nsmul_unitStep_injective (sideDirection μ ν s) (hp _) (by simpa using hr) (by simpa using hr') ?_
  fin_cases s <;> simpa [sideOffset, sideDirection, add_smul] using h
theorem sumAroundSquare_le_four_mul {l : ℕ} (C : Finset (F.Site l × Fin 4)) (f : F.Site l × Fin 4 → ℝ) (hf : ∀ c,
    0 ≤ f c) (x : F.Site l) (n : ℕ) (μ ν : Fin 4) (hp : ∀ k, F.period l k = 0 ∨ n ≤ F.period l k) (hC : ∀ r < n,
    ∀ s, (x + sideOffset l n μ ν s r, sideDirection μ ν s) ∈ C) : sumAroundSquare f x n μ ν ≤ 4 * ∑ c ∈ C, f c := by
  rw [sumAroundSquare_eq_sum_sides, Finset.sum_product_right]
  refine (Finset.sum_le_card_nsmul _ _ (∑ c ∈ C, f c) ?_).trans_eq (by simp [nsmul_eq_mul])
  exact @fun s _ => FinitePowerEstimates.sum_comp_le_of_injOn (g := f) (T := fun r =>
    (x + sideOffset l n μ ν s r, sideDirection μ ν s)) (fun ⦃_⦄ hr ⦃_⦄ hr' h => sideOffset_injOn n μ ν hp s hr hr'
    (add_left_cancel (congrArg Prod.fst h))) (fun r hr => hC r (Finset.mem_range.1 hr) s) (fun c _ => hf c)
theorem ellTwo_blockAverage_le {i : ℕ} (hi : i < F.top) (hL : Odd F.blockSide) (Y : Finset (F.Site (i + 1)))
    (Z : Finset (F.Site i)) (T : F.Site i → ℝ) (hZ : ∀ x ∈ Y, ∀ h ∈ centredCube F.blockSide,
    refineSite x + siteOfCoords i h ∈ Z) : ellTwo Y (fun x => average (centredCube F.blockSide) fun h =>
    T (refineSite x + siteOfCoords i h)) ≤ ((F.blockSide : ℝ) ^ 2)⁻¹ * ellTwo Z T := by
  have hL0 : (0 : ℝ) < F.blockSide := by exact_mod_cast hL.pos
  have hc := BlockAverages.GeneratorMeans.card_centredCube_real hL
  -- The uniform weights have mass one, and distinct blocks use disjoint fine sites.
  have mass : ∑ _ ∈ centredCube F.blockSide, ((F.blockSide : ℝ) ^ 4)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, hc]
    exact (mul_inv_cancel₀ (by positivity : (F.blockSide : ℝ) ^ 4 ≠ 0)).le
  have avg (x : F.Site (i + 1)) := FinitePowerEstimates.weighted_sum_sq_le (centredCube F.blockSide)
    (fun _ => ((F.blockSide : ℝ) ^ 4)⁻¹) (fun h => T (refineSite x + siteOfCoords i h)) (fun _ _ => by positivity) mass
  simp only [← Finset.mul_sum, one_mul] at avg
  refine ellTwo_le Y _ (mul_nonneg (by positivity) (ellTwo_nonneg _ _)) ?_
  simp only [average, hc, one_div]; refine (Finset.sum_le_sum fun x _ => avg x).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_product', mul_pow, ellTwo_sq, inv_pow, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine FinitePowerEstimates.sum_comp_le_of_injOn (T := fun q : F.Site (i + 1) × (Fin 4 → ℤ) =>
    refineSite q.1 + siteOfCoords i q.2) (g := fun z => T z ^ 2) ?_ ?_ (fun _ _ => sq_nonneg _)
  · intro p hp q hq e
    obtain ⟨hx, hh⟩ := BlockLines.refineSite_add_injective hi hL p.1 q.1 p.2 q.2
      (Finset.mem_product.mp (Finset.mem_coe.mp hp)).2 (Finset.mem_product.mp (Finset.mem_coe.mp hq)).2 e
    exact Prod.ext hx hh
  · exact @fun p hp => hZ p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
-- chain
structure PlaneCut (F : BlockFrame) (m j : ℕ) (X : Finset (F.Site m)) (μ ν : Fin 4)
    (Y : Finset (F.Site j)) : Prop where
  ordered : μ < ν
  level_le : j ≤ m
  le_top : m ≤ F.top
  odd_side : Odd F.blockSide
  four_le : 4 ≤ F.blockSide
  mem_cut : ∀ y ∈ Y, (y, μ, ν) ∈ cutPlaquettes (cutBelow j X)
variable {m j : ℕ} {X : Finset (F.Site m)} {μ ν : Fin 4} {Y : Finset (F.Site j)}
theorem PlaneCut.rectangle_mem (D : PlaneCut F m j X μ ν Y) {l : ℕ} (hl : l ≤ j) {x : F.Site l}
    (hx : x ∈ cutBelow l Y) (r1 r2 : ℕ) (h1 : r1 ≤ F.blockSide ^ (j - l)) (h2 : r2 ≤ F.blockSide ^ (j - l)) :
    x + r1 • unitStep l μ + r2 • unitStep l ν ∈ cutBelow l X := by
  simp only [cutBelow, Finset.mem_biUnion] at hx; obtain ⟨y, hy, hxy⟩ := hx
  exact rectangle_mem_cutBelow hl D.level_le D.le_top D.odd_side X (y, μ, ν) (D.mem_cut y hy) hxy r1 r2 h1 h2
theorem sides_mem_cutBonds (D : PlaneCut F m j X μ ν Y) {l : ℕ} (hl : l ≤ j) {x : F.Site l}
    (hx : x ∈ cutBelow l Y) (r : ℕ) (hr : r < F.blockSide ^ (j - l)) (s : Fin 4) :
    (x + sideOffset l (F.blockSide ^ (j - l)) μ ν s r, sideDirection μ ν s) ∈ cutBonds (cutBelow l X) := by
  set n := F.blockSide ^ (j - l) with hn
  obtain ⟨q, hq⟩ : ∃ q, n = q + (r + 1) := ⟨n - (r + 1), by omega⟩
  have R := fun r1 r2 h1 h2 => D.rectangle_mem hl hx r1 r2 h1 h2
  simp only [cutBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
  have hnq (e : F.Site l) : n • e = q • e + (r + 1) • e := by rw [hq, add_smul]
  have edge (t : ℕ) (ht : t ≤ 1) :
      x + sideOffset l n μ ν s r + t • unitStep l (sideDirection μ ν s) ∈ cutBelow l X := by
    fin_cases s
    · simpa [sideOffset, sideDirection, add_smul, add_assoc] using R (r + t) 0 (by omega) (Nat.zero_le _)
    · simpa [sideOffset, sideDirection, add_smul, add_assoc] using R n (r + t) le_rfl (by omega)
    · change x + (n • unitStep l μ + n • unitStep l ν - (r + 1) • unitStep l μ) + t • unitStep l μ ∈ cutBelow l X
      rw [hnq (unitStep l μ)]
      convert R (q + t) n (by omega) le_rfl using 1
      rw [add_smul q t]; abel
    · change x + (n • unitStep l ν - (r + 1) • unitStep l ν) + t • unitStep l ν ∈ cutBelow l X
      rw [hnq (unitStep l ν)]
      convert R 0 (q + t) (Nat.zero_le _) (by omega) using 1
      rw [add_smul q t, zero_smul]; abel
  exact ⟨by simpa using edge 0 zero_le_one, by simpa using edge 1 le_rfl⟩
def levelDefectNorm (U : F.FieldChain) (j l : ℕ) (μ ν : Fin 4) (Y : Finset (F.Site j)) : ℝ :=
  ellTwo (cutBelow l Y) fun x => squareHolonomyDefect (U l) x (F.blockSide ^ (j - l)) μ ν
def cutFitSum (X : Finset (F.Site m)) (U : F.FieldChain) (l : ℕ) : ℝ :=
  ∑ c ∈ cutBonds (cutBelow (l + 1) X), blockFit (U l) (U (l + 1)) c
def cutVarianceSum (X : Finset (F.Site m)) (U : F.FieldChain) (l : ℕ) : ℝ :=
  ∑ c ∈ cutBonds (cutBelow (l + 1) X), contourVariance (U l) c
theorem sitesBelow_subset_cutBelow {l : ℕ} (hl : l < m) (hm : m ≤ F.top) (hL : Odd F.blockSide)
    {X : Finset (F.Site m)} {w : F.Site (l + 1)} (hw : w ∈ cutBelow (l + 1) X) :
    sitesBelow l w ⊆ cutBelow l X := fun {z} hz => by
  simp only [cutBelow, Finset.mem_biUnion] at hw ⊢; obtain ⟨x0, hx0, hx⟩ := hw
  exact ⟨x0, hx0, BlockLevels.sitesBelow_trans (by omega) hl hm hL x0 hx hz⟩
theorem ellTwo_fit_term_le {l : ℕ} (Y1 : Finset (F.Site (l + 1))) (C : Finset (F.Site (l + 1) × Fin 4))
    (W : F.GaugeField l) (V : F.GaugeField (l + 1)) (n : ℕ) (μ ν : Fin 4) (hCs : ∀ x ∈ Y1, ∀ r < n, ∀ s,
    (x + sideOffset (l + 1) n μ ν s r, sideDirection μ ν s) ∈ C) : ellTwo Y1 (fun x => sumAroundSquare
    (fun c => 2 * Real.sqrt (blockFit W V c)) x n μ ν) ≤ 8 * (n : ℝ) * Real.sqrt (∑ c ∈ C, blockFit W V c) := by
  have hf0 : ∀ c, 0 ≤ blockFit W V c := BlockLevels.blockFit_nonneg W V
  refine ellTwo_le Y1 _ (by positivity) ?_
  refine (sum_sq_sumAroundSquare_le Y1 C _ n μ ν hCs).trans_eq ?_
  simp_rw [mul_pow, fun c => Real.sq_sqrt (hf0 c)]
  rw [← Finset.mul_sum, Real.sq_sqrt (Finset.sum_nonneg fun c (_ : c ∈ C) => hf0 c)]; ring
theorem ellTwo_variance_term_le {l : ℕ} (Y1 : Finset (F.Site (l + 1))) (C : Finset (F.Site (l + 1) × Fin 4))
    (W : F.GaugeField l) (n : ℕ) (μ ν : Fin 4) (hCs : ∀ x ∈ Y1, ∀ r < n, ∀ s, (x + sideOffset (l + 1) n μ ν s r,
    sideDirection μ ν s) ∈ C) (hp : ∀ k, F.period (l + 1) k = 0 ∨ n ≤ F.period (l + 1) k) : ellTwo Y1 (fun x =>
    sumAroundSquare (contourVariance W) x n μ ν) ≤ 4 * Real.sqrt (n : ℝ) * ∑ c ∈ C, contourVariance W c := by
  have hs0 (c) : 0 ≤ contourVariance W c := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hss : 0 ≤ ∑ c ∈ C, contourVariance W c := Finset.sum_nonneg fun c _ => hs0 c
  have hn0 : (0 : ℝ) ≤ n := by positivity
  refine ellTwo_le Y1 _ (by positivity) ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (sum_sumAroundSquare_le Y1 C (contourVariance W) hs0 n μ ν hCs)
    (show 0 ≤ 4 * ∑ c ∈ C, contourVariance W c by positivity)).trans_eq ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_; rw [sq]
    exact mul_le_mul_of_nonneg_right (sumAroundSquare_le_four_mul C _ hs0 x n μ ν hp (fun r hr s => hCs x hx r hr s))
      (by rw [sumAroundSquare_eq_sum_sides]; exact Finset.sum_nonneg fun _ _ => hs0 _)
  · rw [mul_pow, mul_pow, Real.sq_sqrt hn0]; ring
theorem ellTwo_le_three {A : Type} {Y : Finset A} {T a g b : A → ℝ} {c P Q R : ℝ}
    (ha : ellTwo Y a ≤ P) (hg : ellTwo Y g ≤ Q) (hb : ellTwo Y b ≤ R) (hc : 0 ≤ c)
    (hnn : ∀ x ∈ Y, 0 ≤ T x) (hpt : ∀ x ∈ Y, T x ≤ a x + g x + c * b x) : ellTwo Y T ≤ P + Q + c * R := by
  refine (ellTwo_mono Y hnn hpt).trans ?_
  refine (ellTwo_add Y (fun x => a x + g x) (fun x => c * b x)).trans ?_; rw [ellTwo_const_mul Y _ hc]
  exact add_le_add ((ellTwo_add Y a g).trans (add_le_add ha hg)) (mul_le_mul_of_nonneg_left hb hc)
theorem levelDefectNorm_succ_le (D : PlaneCut F m j X μ ν Y) (U : F.FieldChain) {l : ℕ} (hl : l < j) :
    levelDefectNorm U j (l + 1) μ ν Y ≤ ((F.blockSide : ℝ) ^ 2)⁻¹ * levelDefectNorm U j l μ ν Y +
      8 * ((F.blockSide ^ (j - (l + 1)) : ℕ) : ℝ) * Real.sqrt (cutFitSum X U l) +
      (2 * ((F.blockSide ^ (j - (l + 1)) : ℕ) : ℝ) + 2) *
        (4 * Real.sqrt ((F.blockSide ^ (j - (l + 1)) : ℕ) : ℝ) * cutVarianceSum X U l) := by
  have hl' : l < F.top := hl.trans_le (D.level_le.trans D.le_top)
  have hnL : F.blockSide ^ (j - (l + 1)) * F.blockSide = F.blockSide ^ (j - l) := by
    rw [← pow_succ, show j - (l + 1) + 1 = j - l by omega]
  have hCs (x) (hx : x ∈ cutBelow (l + 1) Y) (r) (hr : r < F.blockSide ^ (j - (l + 1))) (s) :
      (x + sideOffset (l + 1) (F.blockSide ^ (j - (l + 1))) μ ν s r, sideDirection μ ν s) ∈
        cutBonds (cutBelow (l + 1) X) := sides_mem_cutBonds D hl hx r hr s
  have hA := ellTwo_blockAverage_le hl' D.odd_side (cutBelow (l + 1) Y) (cutBelow l Y)
    (fun z => squareHolonomyDefect (U l) z (F.blockSide ^ (j - l)) μ ν)
    (fun x hx h hh => sitesBelow_subset_cutBelow hl (D.level_le.trans D.le_top) D.odd_side hx
      (BlockLevels.refineSite_add_mem_sitesBelow l x (BlockLevels.withinBlock_of_mem_centredCube hh)))
  have hG := ellTwo_fit_term_le (cutBelow (l + 1) Y) (cutBonds (cutBelow (l + 1) X)) (U l) (U (l + 1))
    (F.blockSide ^ (j - (l + 1))) μ ν hCs
  have hB := ellTwo_variance_term_le (cutBelow (l + 1) Y) (cutBonds (cutBelow (l + 1) X)) (U l)
    (F.blockSide ^ (j - (l + 1))) μ ν hCs (fun k => period_eq_zero_or_pow_le (F := F) (i := l + 1) hl (D.level_le.trans D.le_top) k)
  have hc : (0 : ℝ) ≤ 2 * ((F.blockSide ^ (j - (l + 1)) : ℕ) : ℝ) + 2 := by positivity
  refine ellTwo_le_three hA hG hB hc (fun _ _ => norm_nonneg _) fun x _ => ?_
  have h := SquareDescent.OneLevel.squareHolonomyDefect_le l hl' D.odd_side (U l) (U (l + 1)) x (F.blockSide ^ (j - (l + 1))) μ ν
  rw [hnL] at h; refine h.trans_eq ?_
  simp only [sumAroundSquare_eq_sum_sides, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
theorem squareHolonomyDefect_one {l : ℕ} (Xf : F.GaugeField l) (x : F.Site l) (μ ν : Fin 4) :
    squareHolonomyDefect Xf x 1 μ ν = plaquetteDefect Xf (x, μ, ν) := by
  simp [squareHolonomyDefect, plaquetteDefect, squarePath, plaquetteHolonomy]
def curvatureEnergy {l : ℕ} (Z : Finset (F.Site l)) (W : F.GaugeField l) : ℝ :=
  ∑ p ∈ cutPlaquettes Z, plaquetteDefect W p ^ 2
theorem levelDefectNorm_zero_le (D : PlaneCut F m j X μ ν Y) (U : F.FieldChain) : levelDefectNorm U j 0 μ ν Y ≤
    Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0)) * ((F.blockSide : ℝ) ^ (j - 0)) ^ 2 := by
  let N := F.blockSide ^ j; let I := Finset.range N ×ˢ Finset.range N
  let t (q : ℕ × ℕ) (x : F.Site 0) := (x + q.1 • unitStep 0 μ + q.2 • unitStep 0 ν, μ, ν)
  let d (x : F.Site 0) (q : ℕ × ℕ) := plaquetteDefect (U 0) (t q x)
  have hI : ((F.blockSide : ℝ) ^ (j - 0)) ^ 2 = (I.card : ℝ) := by simp [I, N, sq]
  rw [hI, mul_comm]
  have hpt (x : F.Site 0) : squareHolonomyDefect (U 0) x N μ ν ≤ ∑ q ∈ I, d x q := by
    rw [Finset.sum_product]; exact BondContours.squareHolonomyDefect_le_sum (U 0) x N μ ν D.ordered
  refine ellTwo_le _ _ (by positivity) ?_
  have hrow (q) (hq : q ∈ I) : ∑ x ∈ cutBelow 0 Y, d x q ^ 2 ≤ curvatureEnergy (cutBelow 0 X) (U 0) := by
    refine FinitePowerEstimates.sum_comp_le_of_injOn
      (g := fun p => plaquetteDefect (U 0) p ^ 2) (T := t q) ?_ ?_ (fun _ _ => sq_nonneg _)
    · exact fun ⦃_⦄ _ ⦃_⦄ _ h => add_right_cancel (add_right_cancel (congrArg Prod.fst h))
    intro x hx; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have h := squarePlaquette_mem_cutPlaquettes_of_grid (X := cutBelow 0 X) x (μ, true) ν N N
      D.ordered.ne (fun r hr s hs => D.rectangle_mem (Nat.zero_le j) hx r s hr hs)
      q.1 (Finset.mem_range.mp h1) q.2 (Finset.mem_range.mp h2)
    simpa only [t, squarePlaquette, squareBase, stepDisplacement, if_true,
      min_eq_left D.ordered.le, max_eq_right D.ordered.le] using h
  refine (Finset.sum_le_sum fun x (_ : x ∈ cutBelow 0 Y) =>
    (pow_le_pow_left₀ (norm_nonneg _ : 0 ≤ squareHolonomyDefect (U 0) x N μ ν)
      (hpt x) 2).trans sq_sum_le_card_mul_sum_sq).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_pow,
    Real.sq_sqrt (show 0 ≤ curvatureEnergy (cutBelow 0 X) (U 0) from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h := Finset.sum_le_sum hrow; rw [Finset.sum_const, nsmul_eq_mul] at h
  rw [sq (I.card : ℝ), mul_assoc (I.card : ℝ)]; exact mul_le_mul_of_nonneg_left h (by positivity)
theorem ellTwo_plane_curvature_le (D : PlaneCut F m j X μ ν Y) (U : F.FieldChain) {P Q : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤
    Q) (hP : ∀ l < j, Real.sqrt (cutFitSum X U l) ≤ P) (hQ : ∀ l < j, cutVarianceSum X U l ≤ Q) : ellTwo Y (fun y =>
    plaquetteDefect (U j) (y, μ, ν)) ≤ Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0)) + 2 * (8 * P + 16 * Q) := by
  -- At side n the propagated error is at most 2 K n √n. Rescaling a
  -- previous error uses half that allowance, leaving half for the new terms.
  set L := (F.blockSide : ℝ) with hL
  have h4 : 4 ≤ L := by rw [hL]; exact_mod_cast D.four_le
  have hL0 : 0 < L := by linarith
  have hroot : 2 * Real.sqrt L ≤ L := by linarith [Real.sq_sqrt hL0.le, sq_nonneg (Real.sqrt L - 2)]
  let K := 8 * P + 16 * Q
  let A := Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0))
  have bound (l : ℕ) (hl : l ≤ j) :
      levelDefectNorm U j l μ ν Y ≤ A * (L ^ (j - l)) ^ 2 + 2 * K * L ^ (j - l) * Real.sqrt (L ^ (j - l)) := by
    induction l with
    | zero => exact (levelDefectNorm_zero_le D U).trans (le_add_of_nonneg_right (by positivity))
    | succ l ih =>
      have prior := ih (by omega)
      have step := levelDefectNorm_succ_le D U (show l < j from hl); rw [Nat.cast_pow, ← hL] at step
      set n := L ^ (j - (l + 1)) with hn
      have hn1 : 1 ≤ n := by rw [hn]; exact one_le_pow₀ (by linarith)
      have hr := Real.one_le_sqrt.2 hn1
      have scale : L ^ (j - l) = n * L := by rw [hn, ← pow_succ, show j - (l + 1) + 1 = j - l by omega]
      rw [scale, Real.sqrt_mul (by positivity)] at prior
      have old : (L ^ 2)⁻¹ * levelDefectNorm U j l μ ν Y ≤ A * n ^ 2 + K * n * Real.sqrt n := by
        rw [inv_mul_le_iff₀ (by positivity)]; refine prior.trans ?_
        linarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ K * n * L * Real.sqrt n by positivity)]
      have fit : 8 * n * Real.sqrt (cutFitSum X U l) ≤ 8 * n * P * Real.sqrt n :=
        (mul_le_mul_of_nonneg_left (hP l hl) (by positivity)).trans (le_mul_of_one_le_right (by positivity) hr)
      have variance : (2 * n + 2) * (4 * Real.sqrt n * cutVarianceSum X U l) ≤ (4 * n) * (4 * Real.sqrt n * Q) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ l hl) (by positivity))
          (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith only [hn1]) (by positivity)
      change levelDefectNorm U j (l + 1) μ ν Y ≤ A * n ^ 2 + 2 * K * n * Real.sqrt n
      unfold K at old ⊢; linarith only [step, old, fit, variance]
  simpa only [levelDefectNorm, Nat.sub_self, pow_zero, one_pow, Real.sqrt_one, mul_one,
    CutActionLevels.cutBelow_self, squareHolonomyDefect_one, A, K] using bound j le_rfl
theorem sqrt_curvatureEnergy_le (hjm : j ≤ m) (hm : m ≤ F.top) (hL : Odd F.blockSide) (h4 : 4 ≤ F.blockSide)
    (X : Finset (F.Site m)) (U : F.FieldChain) {P Q : ℝ} (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q) (hP : ∀ l < j,
    Real.sqrt (cutFitSum X U l) ≤ P) (hQ : ∀ l < j, cutVarianceSum X U l ≤ Q) : Real.sqrt (curvatureEnergy
    (cutBelow j X) (U j)) ≤ 4 * (Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0)) + 2 * (8 * P + 16 * Q)) := by
  set R := Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0)) + 2 * (8 * P + 16 * Q) with hR
  apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
  -- Group by direction pair before filtering the admissible origins.
  unfold curvatureEnergy cutPlaquettes; rw [Finset.sum_filter, Finset.sum_product_right]
  refine le_trans (b := ∑ _ ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin 4)), R ^ 2)
    (Finset.sum_le_sum ?_) (le_of_eq (by simp; ring))
  rintro ⟨μ, ν⟩ _; rw [← Finset.sum_filter]
  by_cases hlt : μ < ν
  · let Yp := (cutBelow j X).filter fun y => μ < ν ∧ plaquetteCorners (y, μ, ν) ⊆ cutBelow j X
    have D : PlaneCut F m j X μ ν Yp := ⟨hlt, hjm, hm, hL, h4, fun _ hy =>
      mem_cutPlaquettes.mpr (Finset.mem_filter.mp hy)⟩
    rw [← ellTwo_sq]; exact pow_le_pow_left₀ (ellTwo_nonneg _ _) (ellTwo_plane_curvature_le D U hP0 hQ0 hP hQ) 2
  · simp only [hlt, false_and, Finset.filter_false, Finset.sum_empty]; positivity
alias sitesBelow_unique := _root_.YangMills.Construction.LumpContours.BlockLevels.eq_of_mem_sitesBelow_of_mem_sitesBelow
theorem cutVarianceSum_le (hm : m ≤ F.top) (hL : Odd F.blockSide) (X : Finset (F.Site m)) (U : F.FieldChain) {l : ℕ}
    (hl : l < m) : cutVarianceSum X U l ≤ 128 * (F.blockSide : ℝ) ^ 2 * curvatureEnergy (cutBelow l X) (U l) := by
  have hl' : l < F.top := by omega
  have h1 : ∀ c ∈ cutBonds (cutBelow (l + 1) X), contourVariance (U l) c ≤
      16 * (F.blockSide : ℝ) ^ 2 * ∑ p ∈ blockPairPlaquettes c, plaquetteDefect (U l) p ^ 2 :=
    fun c _ => BondContours.contourVariance_le_curvature l hl' hL (U l) c
  have h2 : ∑ c ∈ cutBonds (cutBelow (l + 1) X), ∑ p ∈ blockPairPlaquettes c, plaquetteDefect (U l) p ^ 2 ≤
      ((8 : ℕ) : ℝ) * curvatureEnergy (cutBelow l X) (U l) := by
    refine BlockLevels.sum_sum_le_mul_sum_of_card_le _ _ _ _ (fun q => sq_nonneg _) 8 ?_ ?_
    · intro c hc; simp only [cutBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hc
      refine LumpContours.BlockLevels.cutPlaquettes_mono ?_
      exact Finset.union_subset (sitesBelow_subset_cutBelow hl hm hL hc.1) (sitesBelow_subset_cutBelow hl hm hL hc.2)
    · intro p _
      -- The direction and the endpoint containing the basepoint recover
      -- the coarse bond, without choosing a reference bond.
      let tag (c : F.Site (l + 1) × Fin 4) := (c.2, decide (p.1 ∈ sitesBelow l c.1))
      have mem (c : F.Site (l + 1) × Fin 4) (hc : p ∈ blockPairPlaquettes c) :
          p.1 ∈ sitesBelow l c.1 ∨ p.1 ∈ sitesBelow l (c.1 + unitStep (l + 1) c.2) :=
        Finset.mem_union.1 (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).1
      refine (Finset.card_le_card_of_injOn (t := Finset.univ) tag (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
      rintro ⟨x, μ⟩ hx ⟨y, ν⟩ hy e
      simp only [tag, Prod.mk.injEq, decide_eq_decide] at e; obtain ⟨rfl, he⟩ := e
      by_cases hx' : p.1 ∈ sitesBelow l x
      · exact Prod.ext (sitesBelow_unique (Nat.le_succ _) hl' hL hx' (he.mp hx')) rfl
      · have h1 := (mem _ (Finset.mem_filter.1 hx).2).resolve_left hx'
        have h2 := (mem _ (Finset.mem_filter.1 hy).2).resolve_left (mt he.mpr hx')
        exact Prod.ext (add_right_cancel (sitesBelow_unique (Nat.le_succ _) hl' hL h1 h2)) rfl
  have h := Finset.sum_le_sum h1; rw [← Finset.mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_); push_cast; ring
theorem plaquetteDefect_sq_eq (W : F.GaugeField 0) (p : F.Site 0 × Fin 4 × Fin 4) :
    plaquetteDefect W p ^ 2 = 2 * plaquetteEnergy W p := by
  unfold plaquetteDefect plaquetteEnergy; exact Eq.trans (GaugeFixing.norm_coe_sub_one_sq _) (by ring)
theorem cutChainEnergy_bounds {a : ℝ} (ha : 1 ≤ a) (X : Finset (F.Site m)) (U : F.FieldChain) : curvatureEnergy
    (cutBelow 0 X) (U 0) ≤ 2 * cutChainEnergy a m X U ∧ ∀ l < m, cutFitSum X U l ≤ cutChainEnergy a m X U := by
  have hf (i) : 0 ≤ cutFitSum X U i := Finset.sum_nonneg fun c _ => BlockLevels.blockFit_nonneg _ _ _
  have hs : 0 ≤ ∑ i ∈ Finset.range m, cutFitSum X U i := Finset.sum_nonneg fun i _ => hf i
  have he : 0 ≤ ∑ p ∈ cutPlaquettes (cutBelow 0 X), plaquetteEnergy (U 0) p :=
    Finset.sum_nonneg fun p _ => CutAction.plaquetteEnergy_nonneg _ _
  refine ⟨?_, @fun l hl => ?_⟩
  · simp only [curvatureEnergy, plaquetteDefect_sq_eq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans ha) hs)) (by norm_num)
  · exact (Finset.single_le_sum (f := cutFitSum X U) (fun i _ => hf i)
      (Finset.mem_range.2 hl)).trans (le_add_of_nonneg_of_le he (le_mul_of_one_le_left hs ha))
theorem sqrt_curvatureEnergy_le_of_small {a : ℝ} (ha : 1 ≤ a) (hm : m ≤ F.top) (hL : Odd F.blockSide) (h4 : 4 ≤ F.blockSide) (X : Finset (F.Site m)) (U : F.FieldChain)
    {b : ℝ} (hbdef : b = 72 * Real.sqrt (cutChainEnergy a m X U)) (hsmall : 65536 * (F.blockSide : ℝ) ^ 2 * b ≤ 1) :
    ∀ j ≤ m, Real.sqrt (curvatureEnergy (cutBelow j X) (U j)) ≤ 2 * b := by
  obtain ⟨h0, hfit⟩ := cutChainEnergy_bounds (m := m) ha X U
  have hb0 : 0 ≤ b := by rw [hbdef]; positivity
  set P := Real.sqrt (cutChainEnergy a m X U) with hP
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hE0 : Real.sqrt (curvatureEnergy (cutBelow 0 X) (U 0)) ≤ 2 * P := (Real.sqrt_le_sqrt h0).trans (by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hP0)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set Q := 128 * (F.blockSide : ℝ) ^ 2 * (2 * b) ^ 2 with hQ; have hQ0 : 0 ≤ Q := by positivity
    have h1 := sqrt_curvatureEnergy_le hj hm hL h4 X U hP0 hQ0 (fun l hl => Real.sqrt_le_sqrt (hfit l (by omega)))
      (fun l hl => by
        refine (cutVarianceSum_le hm hL X U (by omega)).trans ?_
        exact mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_left (by positivity : 0 ≤ 2 * b)).mp (ih l hl (by omega))) (by positivity))
    refine h1.trans ?_
    suffices h5 : 128 * Q ≤ b by linarith
    · have : 128 * Q = (65536 * (F.blockSide : ℝ) ^ 2 * b) * b := hQ.symm ▸ (by ring)
      exact this.trans_le (mul_le_of_le_one_left hb0 hsmall)
theorem plaquette_coercive {a : ℝ} (ha : 1 ≤ a) (hm : m ≤ F.top) (hL : Odd F.blockSide) (h4 : 4 ≤ F.blockSide) (p : F.Site m × Fin 4 × Fin 4)
    (hp : p.2.1 < p.2.2) (U : F.FieldChain) :
    (1 / 4718592 ^ 2 : ℝ) * min (plaquetteDefect (U m) p ^ 2) ((F.blockSide : ℝ) ^ (-4 : ℤ)) ≤
      cutChainEnergy a m (plaquetteCorners p) U := by
  have hT0 := ChainEnergies.cutChainEnergy_nonneg (by linarith : 0 ≤ a) m (plaquetteCorners p) U
  set A := cutChainEnergy a m (plaquetteCorners p) U with hAdef
  set b := 72 * Real.sqrt A with hb'
  have hpm : p ∈ cutPlaquettes (cutBelow m (plaquetteCorners p)) := by
    rw [CutActionLevels.cutBelow_self]
    exact LumpContours.mem_cutPlaquettes.2 ⟨by simp [plaquetteCorners], hp, Finset.Subset.refl _⟩
  have hcE : plaquetteDefect (U m) p ^ 2 ≤ curvatureEnergy (cutBelow m (plaquetteCorners p)) (U m) :=
    Finset.single_le_sum (f := fun q => plaquetteDefect (U m) q ^ 2) (fun _ _ => sq_nonneg _) hpm
  have hsA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hT0
  rw [one_div, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 4718592 ^ 2)]
  by_cases hsmall : 65536 * (F.blockSide : ℝ) ^ 2 * b ≤ 1
  · refine min_le_of_left_le (hcE.trans ?_)
    have h1 := sqrt_curvatureEnergy_le_of_small ha hm hL h4 (plaquetteCorners p) U hb' hsmall m le_rfl
    refine ((Real.sqrt_le_left (by rw [hb']; positivity : 0 ≤ 2 * b)).1 h1).trans ?_
    rw [hb', mul_pow, mul_pow, hsA]; linarith
  · refine min_le_of_right_le ?_; rw [zpow_neg, zpow_ofNat, inv_le_iff_one_le_mul₀ (by positivity)]
    have hsq := pow_le_pow_left₀ zero_le_one (lt_of_not_ge hsmall).le 2
    rw [hb', mul_pow, mul_pow (72 : ℝ), hsA] at hsq; linarith only [hsq]
end CoercivityProof
theorem CoercivityProof.chainCoercivity_holds : ChainCoercivity := by
  refine ⟨1 / 4718592 ^ 2 / 24, by positivity, by norm_num, 4, ?_⟩
  intro a L ha hodd hL4 F hFL _ j hj; subst hFL
  have hone := fun (p : F.Site j × Fin 4 × Fin 4) (hp : p.2.1 < p.2.2) (U : F.FieldChain) =>
    CoercivityProof.plaquette_coercive ha hj hodd hL4 p hp U
  refine ⟨@fun p U hp => ?_, @fun X V => ?_⟩
  · have h1 := hone p hp U
    have h0 : 0 ≤ min (plaquetteDefect (U j) p ^ 2) ((F.blockSide : ℝ) ^ (-4 : ℤ)) :=
      le_min (sq_nonneg _) (by positivity)
    refine le_trans ?_ h1
    exact mul_le_mul_of_nonneg_right (show (1 / 4718592 ^ 2 / 24 : ℝ) ≤ 1 / 4718592 ^ 2 by norm_num) h0
  · obtain ⟨U, rfl, hU⟩ := ChainEnergies.exists_minimizing_chain (a := a) j X V; rw [← hU]
    have h1 := Finset.sum_le_sum (s := cutPlaquettes X) fun p hp => hone p (mem_cutPlaquettes.mp hp).2.1 U
    have h2 := CornerCounting.sum_cutChainEnergy_corners_le (by linarith : (0 : ℝ) ≤ a) hj hodd X (cutPlaquettes X) U (fun _ h => h)
    rw [← Finset.mul_sum] at h1; linarith [h1.trans h2]
end YangMills.Construction
end

namespace YangMills.Construction.LumpContours
open BlockAverages GroupMeans
namespace BottomModified
-- bottom Modified
variable {t : ℕ} (G : Finset (F.Site t)) (U : F.FieldChain) (U₀ : F.GaugeField 0)
theorem bottomModifiedField_cut (hb : ∀ b ∈ cutBonds (cutBelow 0 G), U₀ b.1 b.2 = U 0 b.1 b.2) :
    ∀ i, ∀ b ∈ cutBonds (cutBelow i G), bottomModifiedField G U U₀ i b.1 b.2 = U i b.1 b.2 := fun i b hbm => by
  cases i with
  | zero => exact hb b hbm
  | succ i =>
    obtain ⟨y, d⟩ := b; simp only [bottomModifiedField, if_pos hbm]
variable (ht : t ≤ F.top) (hL : Odd F.blockSide) (hb : ∀ b ∈ cutBonds (cutBelow 0 G), U₀ b.1 b.2 = U 0 b.1 b.2)
include ht hL hb
theorem contourAverage_bottomModifiedField {i : ℕ} (hi : i < t) (c : F.Site (i + 1) × Fin 4) (hc : c ∈
    cutBonds (cutBelow (i + 1) G)) : contourAverage (bottomModifiedField G U U₀ i) c = contourAverage (U i) c := by
  have hi' : i < F.top := by omega
  have h := Finset.mem_filter.1 hc
  have h1 := (Finset.mem_product.1 h.1).1
  have hZ : sitesBelow i c.1 ∪ sitesBelow i (c.1 + unitStep (i + 1) c.2) ⊆ cutBelow i G :=
    Finset.union_subset (CoercivityProof.sitesBelow_subset_cutBelow hi ht hL h1) (CoercivityProof.sitesBelow_subset_cutBelow hi ht hL h.2)
  unfold contourAverage; congr 1
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun π _ => ?_
  rw [GaugeFixing.pathHolonomy_congr (X := bottomModifiedField G U U₀ i) (X' := U i)
    (Q := sitesBelow i c.1 ∪ sitesBelow i (c.1 + unitStep (i + 1) c.2))
    (fun b hb' => bottomModifiedField_cut G U U₀ hb i b (BlockLevels.cutBonds_mono hZ hb')) _ _
    (BlockLevels.gaugePathWithin_bondContour i hi' hL c e (BlockLevels.withinBlock_of_mem_centredCube he) π)]
theorem blockFit_bottomModifiedField {i : ℕ} (hi : i < t) (c : F.Site (i + 1) × Fin 4) :
    blockFit (bottomModifiedField G U U₀ i) (bottomModifiedField G U U₀ (i + 1)) c =
      if c ∈ cutBonds (cutBelow (i + 1) G) then blockFit (U i) (U (i + 1)) c else 0 := by
  by_cases hc : c ∈ cutBonds (cutBelow (i + 1) G)
  · rw [if_pos hc]; unfold blockFit
    rw [contourAverage_bottomModifiedField G U U₀ ht hL hb hi c hc, bottomModifiedField_cut G U U₀ hb (i + 1) c hc]
  · obtain ⟨y, d⟩ := c; simp only [blockFit, bottomModifiedField, if_neg hc]
    rw [ChartFits.re_mul_unit_inv, mul_inv_cancel]; simp
end BottomModified
end YangMills.Construction.LumpContours

namespace YangMills.Construction.HoleSavings
open BlockAverages LumpContours
namespace TopHotPlaquetteCost
/-- Assign each affected cell to a nearby hot lump. The cell is within
three steps of the enclosing cell of any point of that lump. -/
theorem card_near_hotLumps_le {g : LumpGrid F.blockSide} {a s θ : ℝ} {J₀ : ℕ}
    (D : HoleData F g a s θ J₀) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    (S : Finset F.Cell) (K : Finset (Finset (F.Site F.depth)))
    (hne : ∀ y ∈ S, ∃ z, cellSupDist y z ≤ 1 ∧ ∃ l ∈ K, l ∈ nearbyLumps D.hotFineLumps z) : S.card ≤ K.card * 2401 := by
  let center (l : Finset (F.Site F.depth)) : F.Cell := if h : l.Nonempty then enclosingCell h.choose else 0
  have hsub : S ⊆ K.biUnion fun l => BlockAverages.cellBall S (center l) 3 := fun {y} hy => by
    obtain ⟨z, hyz, l, hl, hnear⟩ := hne y hy; obtain ⟨hhot, hcut⟩ := Finset.mem_filter.1 hnear
    have hn : l.Nonempty := CrowdedCells.nonempty_of_mem_hotLumps hL g s _ D.fineField hhot
    have lift (T : Finset F.Cell) (h : l ⊆ cutBelow F.depth T) : enclosingCell hn.choose ∈ T :=
      (GaugeFixing.mem_cutBelow_depth hs hL T hn.choose).1 (h (Exists.choose_spec hn))
    have hmem := lift (LumpContours.cellBall z 2) hcut
    refine Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨hy, ?_⟩⟩
    rw [BlockLines.cellSupDist_comm, show center l = enclosingCell hn.choose from dif_pos hn]
    exact (BlockLines.cellSupDist_le_add _ z _).trans (Nat.add_le_add hyz ((LumpContours.mem_cellBall_dist _ _ _).mp hmem))
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun l _ =>
    BlockLines.card_cellBall_le S (center l) 3)
-- cuts
/-- All corners are within one cell of the base corner, at every level. -/
theorem corner_distance {j : ℕ} (hj : j ≤ F.top) (hL : Odd F.blockSide) {p : F.Site j × Fin 4 × Fin 4}
    (hp : p.2.1 < p.2.2) {x y : F.Site j} (hx : x ∈ plaquetteCorners p) (hy : y ∈ plaquetteCorners p) :
    cellSupDist (enclosingCell x) (enclosingCell y) ≤ 2 := by
  have near {c} (hc : c ∈ plaquetteCorners p) :=
    (LumpContours.mem_cellBall_dist _ _ _).mp (BlockLevels.enclosingCell_corner_mem_cellBall hj hL p hp hc)
  exact (BlockAverages.PatchLocality.cellSupDist_triangle _ (enclosingCell p.1) _).trans
    (Nat.add_le_add ((BlockLines.cellSupDist_comm _ _).trans_le (near hx)) (near hy))
theorem energyOn_le_sdiff {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
    (ha : 0 ≤ a) (hL : Odd F.blockSide) {X S : Finset F.Cell}
    (hS : S ⊆ D.cells) (hX : X ⊆ D.cells) (hd : Disjoint X S) : D.energyOn X ≤ D.totalEnergy - D.energyOn S := by
  refine (energyOn_le_energyOver D ha hL).1 X X hX (Finset.Subset.refl _) |>.trans ?_
  have h := ExcitedCells.energyOver_gap ({()} : Finset Unit) (fun _ => X) 1 D ha hL hS (fun _ _ => hd.symm)
    (fun _ _ _ _ _ _ _ => Finset.card_filter_le _ _ |>.trans (by simp))
  simpa using h
-- near
theorem mem_lumpsNeighbourhood {j : ℕ} {H : Finset (Finset (F.Site j))} {l : Finset (F.Site j)} (hl : l ∈ H)
    {x : F.Site j} (hx : x ∈ l) : x ∈ lumpsNeighbourhood H :=
  Finset.mem_biUnion.2 ⟨l, hl, (HoleSites.mem_thicken_iff _ l x).2 ⟨x, hx, by simp [supDist]⟩⟩
theorem exists_hot_plaquette_of_mem_hotLumps {L : ℕ} (g : LumpGrid L) {s : ℝ} {j : ℕ}
    {X : Finset (F.Site j)} {W : F.GaugeField j} {l : Finset (F.Site j)} (hl : l ∈ hotLumps g s X W) :
    ∃ p ∈ cutPlaquettes X, s ≤ plaquetteDefect W p ∧ ∃ x ∈ plaquetteCorners p, l = lumpOf g x := by
  simp only [hotLumps, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hl
  obtain ⟨p, ⟨hp, hh⟩, x, hx, rfl⟩ := hl; exact ⟨p, hp, hh, x, hx, rfl⟩
theorem mem_torusCells (hs : ∀ i, 0 < F.extent i) (x : F.Cell) : x ∈ torusCells F := by
  letI : ∀ i, NeZero (F.period F.top i) := fun i => ⟨by rw [GaugeFixing.period_top]; exact (hs i).ne'⟩
  simpa only [TorusLumps.levelSites, GaugeFixing.period_top, torusCells] using
    TorusLumps.mem_levelSites_of_period (F := F) (j := F.top) x
-- payment
variable {L : ℕ} {g : LumpGrid L} {a s θ : ℝ} {J₀ : ℕ} (D : HoleData F g a s θ J₀)
theorem corner_not_mem_keptCells (hL : Odd L) {p : F.Cell × Fin 4 × Fin 4} (hp : p ∈ cutPlaquettes D.cells)
    (hh : θ ≤ plaquetteDefect D.topField p) {c : F.Cell} (hc : c ∈ plaquetteCorners p) : c ∉ D.keptCells := by
  intro hk
  refine (Finset.mem_sdiff.1 hk).2 (mem_lumpsNeighbourhood (l := lumpOf g c) ?_ (HoleSites.mem_lumpOf hL.pos hL g c))
  exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hh⟩, Finset.mem_image.2 ⟨c, hc, rfl⟩⟩
/-- Away from the exceptional cells every hot lump comes from one of four
corners of a hot plaquette in the discarded part of the core. -/
theorem hotTopLumps_le (hL : Odd L) (hF : Odd F.blockSide) (C : ℝ) : D.hotTopLumps.card ≤
      4 * ((cutPlaquettes (D.coreCells C 5 \ D.keptCells)).filter
        fun p => θ ≤ plaquetteDefect D.topField p).card + 28561 * ((D.excitedCells C).card + D.crowdedCells.card) := by
  let X := D.coreCells C 5 \ D.keptCells
  let P := (cutPlaquettes X).filter fun p => θ ≤ plaquetteDefect D.topField p
  let B := fun z => BlockAverages.cellBall D.cells z 6
  have hsub : D.hotTopLumps ⊆ ((P.biUnion plaquetteCorners) ∪ ((D.badCells C).biUnion B)).image (lumpOf g) := by
    intro l hl; obtain ⟨p, hp, hh, x, hx, rfl⟩ := exists_hot_plaquette_of_mem_hotLumps g hl
    obtain ⟨_, hlt, hcorners⟩ := LumpContours.mem_cutPlaquettes.1 hp
    refine Finset.mem_image.2 ⟨x, Finset.mem_union.2 ?_, rfl⟩
    by_cases h : plaquetteCorners p ⊆ D.coreCells C 5
    · have hX : plaquetteCorners p ⊆ X := fun c hc => Finset.mem_sdiff.2 ⟨h hc, corner_not_mem_keptCells D hL hp hh hc⟩
      left; refine Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨?_, hh⟩, hx⟩
      exact LumpContours.mem_cutPlaquettes.2 ⟨hX (by simp [plaquetteCorners]), hlt, hX⟩
    · right
      obtain ⟨c, hc, hcc⟩ := Finset.not_subset.1 h
      have : ¬ ∀ z ∈ D.badCells C, 5 ≤ cellSupDist c z := fun h => hcc (Finset.mem_filter.2 ⟨hcorners hc, h⟩)
      push_neg at this; obtain ⟨z, hz, hd⟩ := this
      refine Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_filter.2 ⟨hcorners hx, ?_⟩⟩
      rw [BlockLines.cellSupDist_comm]
      have := BlockAverages.PatchLocality.cellSupDist_triangle x c z
      have hdist := corner_distance le_rfl hF hlt hx hc
      rw [BlockLevels.enclosingCell_cell hF.pos, BlockLevels.enclosingCell_cell hF.pos] at hdist; omega
  have hP : (P.biUnion plaquetteCorners).card ≤ P.card * 4 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_le_four
  have hB : ((D.badCells C).biUnion B).card ≤ (D.badCells C).card * 28561 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun z _ => BlockLines.card_cellBall_le D.cells z 6
  have hbad : (D.badCells C).card ≤ (D.excitedCells C).card + D.crowdedCells.card := Finset.card_union_le _ _
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_))
  rw [Nat.mul_comm 4, Nat.mul_comm 28561]; exact Nat.add_le_add hP (hB.trans (Nat.mul_le_mul_right _ hbad))
end TopHotPlaquetteCost
/-- Coercivity on a single cut pays for every hot plaquette on it. This uses
the filling error only once, independent of the number of overlapping corners. -/
theorem topHotPlaquettesPaid_holds (hK : ChainCoercivity) : topHotPlaquettesPaidStatement := by
  obtain ⟨cK, hc0, _, L₁, hco⟩ := hK
  refine ⟨cK / 4, by positivity, fun J₀ a Θ C CJ ε ha hΘ hε => ⟨L₁, fun L hLo hLL g => ?_⟩⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hLo.pos
  refine ⟨Real.sqrt ((L : ℝ) ^ (-4 : ℤ)), by positivity, fun s hs0 hs F D U2 S₁ hFL hcub hfill hS₁ => ?_⟩
  subst hFL
  have hamb : IsAdmissibleAmbient F := Or.inr fun i => by
    rw [hcub.1 i]
    have := hcub.2; omega
  let X := D.coreCells C 5 \ D.keptCells
  let P := (cutPlaquettes X).filter fun p => Θ * s ≤ plaquetteDefect D.topField p
  refine ⟨4 * P.card, ?_, TopHotPlaquetteCost.hotTopLumps_le D hLo hLo C⟩
  let price := fun p => min (plaquetteDefect D.topField p ^ 2) ((F.blockSide : ℝ) ^ (-4 : ℤ))
  have hsmall : s ^ 2 ≤ (F.blockSide : ℝ) ^ (-4 : ℤ) := by
    exact (pow_le_pow_left₀ hs0.le hs 2).trans_eq (Real.sq_sqrt (by positivity))
  have hsum : (P.card : ℝ) * s ^ 2 ≤ ∑ p ∈ cutPlaquettes X, price p := by
    calc
      _ = ∑ _p ∈ P, s ^ 2 := by simp
      _ ≤ ∑ p ∈ P, price p := Finset.sum_le_sum fun p hp => le_min
        (pow_le_pow_left₀ hs0.le ((le_mul_of_one_le_left hs0.le hΘ).trans (Finset.mem_filter.1 hp).2) 2)
        hsmall
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
        le_min (sq_nonneg _) (by positivity)
  have ha0 : 0 ≤ a := by linarith
  have hmin := ChainEnergies.cutEffectiveAction_le ha0 F.top X U2; rw [hfill.1] at hmin
  have hsub : X ⊆ D.coreCells C 5 := Finset.sdiff_subset
  have henergy := TopHotPlaquetteCost.energyOn_le_sdiff D ha0 hLo (hS₁.trans Finset.sdiff_subset) (hsub.trans
    (Finset.filter_subset _ _)) (Finset.disjoint_left.2 fun _ hy hy' => (Finset.mem_sdiff.1 hy).2 (hS₁ hy'))
  have hnear : ((D.nearbyFineLumps X).card : ℝ) ≤ (D.hotFineLumps.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (D.nearbyFineLumps_subset X)
  calc
    _ = cK * ((P.card : ℝ) * s ^ 2) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc0.le
    _ ≤ _ := (hco a F.blockSide ha hLo hLL F rfl hamb F.top le_rfl).2 X D.topField
    _ ≤ _ := hmin
    _ ≤ _ := hfill.2.1 X hsub
    _ ≤ _ := add_le_add henergy (mul_le_mul_of_nonneg_left hnear (by positivity))
end YangMills.Construction.HoleSavings

namespace YangMills.Construction.LumpContours
open YangMills.Construction.BlockAverages YangMills.Construction.HoleBounds
namespace ThickenedComplement
theorem lumpRange_eq : lumpRange = 4096 := by norm_num [lumpRange]
section line
variable {p : ℕ} (G : PeriodicLineGrid p)
/-- If a right endpoint lies strictly before a left endpoint, they are adjacent
or the gap spans the entire grid interval just before the left endpoint. -/
theorem edges_far (c c' : ℤ) : 8188 < |(G.right c' + 4096) - (G.left c - 4096)| := by
  by_contra h; have hgap := abs_le.mp (not_lt.mp h)
  set d := G.left c - 1
  have hl := G.left_le d; have hr := G.le_right d
  have hleft : G.right d < G.left c := by
    by_contra hdc; have h₁ := (G.interval_eq d (G.left c) (by omega) (not_lt.mp hdc)).1
    have h₂ := (G.interval_eq c (G.left c) le_rfl ((G.left_le c).trans (G.le_right c))).1; omega
  have hlen := (G.interval_length d).1
  have h₁ := (G.interval_eq d (G.right c') (by omega) (by omega)).2
  have h₂ := (G.interval_eq c' (G.right c') ((G.left_le c').trans (G.le_right c')) le_rfl).2; omega
theorem exists_sign_preserving (u : ℤ) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ c x y : ℤ, |x - u| ≤ 4094 → |y - u| ≤ 4094 →
    0 ≤ e * (y - x) → G.left c - 4096 ≤ y → y ≤ G.right c + 4096 → G.left c - 4096 ≤ x ∧ x ≤ G.right c + 4096 := by
  by_cases hb : ∃ c1, u - 4094 < G.left c1 - 4096 ∧ G.left c1 - 4096 ≤ u + 4094
  · obtain ⟨c1, h1, h2⟩ := hb; refine ⟨-1, Or.inr rfl, fun c x y hx hy he hl hh => ?_⟩
    have hx' := abs_le.1 hx; have hy' := abs_le.1 hy
    refine ⟨by omega, ?_⟩; by_contra hc
    have hap := edges_far G c1 c; rw [lt_abs] at hap; omega
  · refine ⟨1, Or.inl rfl, fun c x y hx hy he hl hh => ?_⟩
    have hx' := abs_le.1 hx; have hy' := abs_le.1 hy
    exact ⟨(Decidable.byContradiction fun hc => hb ⟨c, by omega, by omega⟩), by omega⟩
theorem add_mul_period (m : ℤ) (c : ℤ) :
    G.left (c + m * p) = G.left c + m * p ∧ G.right (c + m * p) = G.right c + m * p := by
  have shift (f : ℤ → ℤ) (h : ∀ x, f (x + p) = f x + p) : f (c + m * p) = f c + m * p := by
    have hp : Function.Periodic (fun x => f x - x) (p : ℤ) := fun x => by simp only [h]; ring
    have e := hp.zsmul m c; simp only [zsmul_eq_mul, Int.cast_id] at e; linarith
  exact ⟨shift _ (fun x => (G.periodic x).1), shift _ (fun x => (G.periodic x).2)⟩
end line
set_option maxRecDepth 100000 in
set_option linter.constructorNameAsVariable false in
theorem isOrthantRegular_cellsOffLumps (G : (i : Fin 4) → PeriodicLineGrid (F.extent i)) (H : Finset (Finset F.Cell))
    (hs : ∀ i, 0 < F.extent i) (hH : ∀ l ∈ H, ∃ c, l = gridBox G c) : IsOrthantRegular (cellsOffLumps F H) 2047 := fun z => by
  choose e he hkeep using fun i => exists_sign_preserving (G i) (siteCoords z i)
  refine ⟨e, he, @fun q hq hd h hsign hsize => ?_⟩
  unfold cellsOffLumps at hq ⊢; have hq' := Finset.mem_sdiff.1 hq
  refine Finset.mem_sdiff.2 ⟨HoleSavings.TopHotPlaquetteCost.mem_torusCells hs _, fun hin => hq'.2 ?_⟩
  simp only [lumpsNeighbourhood, Finset.mem_biUnion] at hin ⊢
  obtain ⟨l, hl, hnear⟩ := hin; refine ⟨l, hl, ?_⟩
  obtain ⟨c, rfl⟩ := hH l hl
  -- Work in the lift of the enlarged box, so no separate offset witness is needed.
  have hbox := CornerBoxes.thicken_boxSites (F := F) (j := F.top) 4096 (fun i => (G i).left (c i))
    (fun i => (G i).right (c i)) (fun i => ((G i).left_le (c i)).trans ((G i).le_right (c i)))
  simp only [lumpNeighbourhood, gridBox, lumpRange_eq, hbox, CornerBoxes.mem_boxOfCorners, Nat.cast_ofNat] at hnear ⊢
  obtain ⟨a, ha, he⟩ := hnear; let u := a - h
  have hu : siteOfCoords F.top u = q := by
    suffices siteOfCoords F.top u + siteOfCoords F.top h = q + siteOfCoords F.top h from add_right_cancel this
    rwa [← GaugeFixing.siteOfCoords_add, show u + h = a from sub_add_cancel _ _]
  have hgrid (i) : (G i).left (c i) - 4096 ≤ u i ∧ u i ≤ (G i).right (c i) + 4096 := by
    let t := siteCoords z i + (q i - z i).valMinAbs
    have heq : (t : ZMod (F.period F.top i)) = (u i : ZMod (F.period F.top i)) := by
      change _ = siteOfCoords F.top u i
      rw [hu]; simp [t, BlockLevels.siteCoords_cast, ZMod.coe_valMinAbs]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, GaugeFixing.period_top] at heq; obtain ⟨m, hm⟩ := heq
    have et : t = u i + (-m) * (F.extent i : ℤ) := by rw [neg_mul, mul_comm m]; linarith
    have hd' : (q i - z i).valMinAbs.natAbs ≤ 2047 :=
      (Finset.le_sup (f := fun i => (q i - z i).valMinAbs.natAbs) (Finset.mem_univ i)).trans hd
    have ht : |t - siteCoords z i| ≤ 2047 := by
      rw [show t - siteCoords z i = _ from add_sub_cancel_left _ _, Int.abs_eq_natAbs]; exact_mod_cast hd'
    have hy := hsize i; push_cast at hy; rw [abs_le] at ht hy
    have hu' : u i = a i - h i := rfl
    have hp := add_mul_period (G i) (-m) (c i); have hi := ha i
    have keep := hkeep i (c i + (-m) * (F.extent i : ℤ)) t (t + h i)
      (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [add_sub_cancel_left]; exact hsign i)
      (by rw [hp.1]; omega)
      (by rw [hp.2]; omega)
    rw [hp.1, hp.2] at keep; omega
  exact ⟨u, hgrid, hu⟩
noncomputable def lineGridOfLumpGrid {L : ℕ} (g : LumpGrid L) (hL : Odd L) (p : ℕ) (hp : L ∣ p) : PeriodicLineGrid p where
  left := fun c => c - offsetFromCentre L c + g.lower (offsetFromCentre L c)
  right := fun c => c - offsetFromCentre L c + g.upper (offsetFromCentre L c)
  left_le := fun c => by linarith [(g.mem_interval _ (TorusLumps.offsetFromCentre_spec hL.pos hL c).2).2.1]
  le_right := fun c => by linarith [(g.mem_interval _ (TorusLumps.offsetFromCentre_spec hL.pos hL c).2).2.2.1]
  interval_eq := fun c c' h1 h2 => by
    have he := TorusLumps.stripStart_eq_of_mem hL.pos hL g c c' h1 h2
    let last (x : ℤ) := x - offsetFromCentre L x + g.upper (offsetFromCentre L x)
    have upper (x y : ℤ) (h : TorusLumps.stripStart g x = TorusLumps.stripStart g y) : last x ≤ last y := by
      have hx := g.mem_interval _ (TorusLumps.offsetFromCentre_spec hL.pos hL x).2
      have he' := TorusLumps.stripStart_eq_of_mem hL.pos hL g x (last x)
        (add_le_add le_rfl (hx.2.1.trans hx.2.2.1)) le_rfl
      exact (TorusLumps.mem_of_stripStart_eq hL.pos hL g y (last x) (he'.trans h)).2
    exact ⟨he, le_antisymm (upper c' c he) (upper c c' he.symm)⟩
  interval_length := fun c => by
    rw [add_sub_add_left_eq_sub]; exact g.interval_length _ (TorusLumps.offsetFromCentre_spec hL.pos hL c).2
  periodic := fun c => by
    rw [TorusLumps.offsetFromCentre_periodic (L := L) c p (by exact_mod_cast hp)]
    constructor <;> ring
end ThickenedComplement
theorem complementOfThickenedLumpsRegular : ComplementOfThickenedLumpsRegular := by
  refine ⟨fun F G H hs hH => ThickenedComplement.isOrthantRegular_cellsOffLumps G H hs hH, ?_⟩
  intro L g F H hL hs hd hH
  refine ThickenedComplement.isOrthantRegular_cellsOffLumps
    (fun i => ThickenedComplement.lineGridOfLumpGrid g hL (F.extent i) (hd i)) H hs (@fun l hl => ?_)
  obtain ⟨x, rfl⟩ := hH l hl; exact ⟨siteCoords x, rfl⟩
end YangMills.Construction.LumpContours

namespace YangMills.Construction.HoleBounds.FromThresholds
open BlockAverages LumpContours HoleBounds LatticeFractionalIntegration
theorem enclosingCell_of_mem_sitesBelow (hL : Odd F.blockSide) {x : F.Site F.depth} {y : F.Cell}
    (hx : x ∈ sitesBelow F.depth y) : enclosingCell x = y :=
  (BlockLevels.enclosingCell_of_mem_sitesBelow (Nat.le_succ _) le_rfl hL hx).trans (BlockLevels.enclosingCell_cell hL.pos y)
theorem hasLumpWall_of_isCold {L : ℕ} (hL : Odd L) (hFL : F.blockSide = L)
    (g : LumpGrid L) {s : ℝ} (hs : 0 < s) (H : Finset (Finset (F.Site F.top))) (V : F.GaugeField F.top)
    (W Wl : F.GaugeField F.depth)
    (hcold : H.Nonempty → IsCold (cellsOffLumps F H \ lumpsNeighbourhood (hotLumps g s (cellsOffLumps F H) V))
      F.depth (s / 8) Wl)
    (hap : CellsSeparated (2 * wallMargin) (lumpsNeighbourhood (hotLumps g s (cellsOffLumps F H) V))
      (lumpsNeighbourhood H))
    (hag : AgreesWithMinimizerNear (lumpsNeighbourhood H)
      (cellsOffLumps F H \ lumpsNeighbourhood (hotLumps g s (cellsOffLumps F H) V)) W Wl) :
    HasLumpWall (cellsOffLumps F H) (hotLumps g s (cutBelow F.depth (cellsOffLumps F H)) W) := by
  have hLF : Odd F.blockSide := hFL ▸ hL
  set S₀ := cellsOffLumps F H with hS₀
  set S := S₀ \ lumpsNeighbourhood (hotLumps g s S₀ V) with hS
  intro l hl y hy hly z hz; by_contra hd
  have hzN : z ∈ lumpsNeighbourhood H := by
    have := Finset.mem_sdiff.1 hz
    by_contra hn; exact this.2 (Finset.mem_sdiff.2 ⟨this.1, hn⟩)
  obtain ⟨p, hpc, hcurv, c, hc, rfl⟩ := HoleSavings.TopHotPlaquetteCost.exists_hot_plaquette_of_mem_hotLumps g hl
  obtain ⟨_, hlt, hcor⟩ := LumpContours.mem_cutPlaquettes.1 hpc
  have hcy : enclosingCell c = y := enclosingCell_of_mem_sitesBelow hLF (hly (HoleSites.mem_lumpOf hL.pos hL g c))
  have hnear (c') (hc' : c' ∈ plaquetteCorners p) : cellSupDist (enclosingCell c') z ≤ 4 := by
    have h1 := HoleSavings.TopHotPlaquetteCost.corner_distance (Nat.le_succ _) hLF hlt hc' hc; rw [hcy] at h1
    have := PatchLocality.cellSupDist_triangle (enclosingCell c') y z; omega
  have hinS (c') (hc' : c' ∈ plaquetteCorners p) : c' ∈ cutBelow F.depth S := by
    obtain ⟨y', hy', hu⟩ := Finset.mem_biUnion.1 (hcor hc')
    have hcy' : enclosingCell c' = y' := enclosingCell_of_mem_sitesBelow hLF hu
    refine Finset.mem_biUnion.2 ⟨y', Finset.mem_sdiff.2 ⟨hy', fun hin => ?_⟩, hu⟩
    have h10 := hap y' hin z hzN; have h3 := hcy' ▸ hnear c' hc'
    simp only [wallMargin] at h10; omega
  have hhol : plaquetteHolonomy W p = plaquetteHolonomy Wl p := by
    refine GaugeFixing.pathHolonomy_congr (Q := plaquetteCorners p) (X := W) (X' := Wl) ?_ _ _
      (GaugeFixing.pathWithin_plaquette p (Finset.Subset.refl _))
    intro b hb; simp only [cutBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb
    refine hag b ?_ z hzN ((hnear _ hb.1).trans (by decide))
    simp only [cutBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨hinS _ hb.1, hinS _ hb.2⟩
  have hpS : p ∈ innerPlaquettes S F.depth := by
    have hsit : cutBelow F.depth S = sitesOfCells S F.depth :=
      _root_.YangMills.Construction.LumpContours.BlockLevels.cutBelow_eq_sitesOfCells F.depth S
    have hp1 : p.1 ∈ plaquetteCorners p := by simp [plaquetteCorners]
    simp only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    exact hsit ▸ ⟨hinS _ hp1, hlt, fun x hx => hinS x hx⟩
  obtain ⟨l', hl', _⟩ := Finset.mem_biUnion.mp hzN
  have h8 := hcold ⟨l', hl'⟩ p hpS; unfold plaquetteDefect at hcurv h8
  rw [hhol] at hcurv; linarith
end YangMills.Construction.HoleBounds.FromThresholds
