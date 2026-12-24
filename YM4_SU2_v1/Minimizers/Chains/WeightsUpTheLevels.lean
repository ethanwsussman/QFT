import YangMills.Minimizers.Chains.LinesOfTheBlocksOfABond
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockWeights
open BlockAverages BlockLines LatticePaths
theorem cellSupDist_add_unitStep_le (y : F.Cell) (i : Fin 4) : cellSupDist y (y + unitStep F.top i) ≤ 1 := by
  rw [BlockLines.cellSupDist_comm]
  apply cellSupDist_add_siteOfCoords_le y (Pi.single i 1); intro l
  by_cases h : l = i <;> simp [h]

theorem natAbs_valMinAbs_add_le_add {m : ℕ} (a b : ZMod m) : ((a + b).valMinAbs).natAbs ≤
    (a.valMinAbs).natAbs + (b.valMinAbs).natAbs := (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)
theorem baseDistance_add_le {j : ℕ} (hj : j ≤ F.top) (x : F.Site j) (v : Fin 4 → ℤ) (p : F.Site 0) (B : ℕ)
    (hv : ∀ i, (v i).natAbs ≤ B) : baseDistance (x + siteOfCoords j v) p ≤ baseDistance x p + F.blockSide ^ j * B := by
  refine Finset.sup_le fun i _ => ?_; rw [baseSite_add j hj x v, add_sub_right_comm, Pi.add_apply]
  refine (natAbs_valMinAbs_add_le_add _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun i => (((baseSite x - p : F.Site 0) i).valMinAbs).natAbs) (Finset.mem_univ i)
  · refine (natAbs_valMinAbs_intCast_le _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (hv i)
theorem baseDistance_refineSite {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) (p : F.Site 0) :
    baseDistance (refineSite y) p = baseDistance y p := by simp only [baseDistance, baseSite_refineSite j hj]
theorem localNorm_sums_le (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
    (B : Finset F.Cell) {β : ℝ} (hN : Real.sqrt (localNormSq S B R U w) ≤ β) :
    ∑ b ∈ bondsOver S B 0, (w 0 b.1 * ‖U.fine b.1 b.2‖) ^ 4 ≤ β ^ 4 ∧
      ∀ j, j + 1 < F.top → ∑ c ∈ bondsOver S B (j + 1), (w (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2 ≤ β ^ 2 := by
  have hsq := (Real.sqrt_le_iff.1 hN).2
  refine ⟨(ChartNorms.sum_pow_four_le_localNormSq_sq S B R U w).trans ?_, fun j hj => ?_⟩
  · simpa only [← pow_mul, Nat.reduceMul] using pow_le_pow_left₀ (by unfold localNormSq; positivity) hsq 2
  · refine le_trans ?_ ((ChartNorms.sum_coarse_sq_le_localNormSq S B R U w).trans hsq)
    exact Finset.single_le_sum (f := fun k => ∑ c ∈ bondsOver S B (k + 1),
      (w (k + 1) c.1 * ‖U.coarse k c.1 c.2‖) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
/-- Split either the real action or its holomorphic extension by the cell
containing the initial site. -/
theorem sum_innerBonds_eq_sum_cells {M : Type} [AddCommMonoid M] (hodd : Odd F.blockSide) (S : Finset F.Cell)
    (j : ℕ) (f : F.Site j × Fin 4 → M) : ∑ b ∈ innerBonds S j, f b = ∑ z ∈ S, ∑ b ∈ bondsOver S {z} j, f b := by
  have h : ∀ b ∈ innerBonds S j, enclosingCell b.1 ∈ S := fun _ hb =>
    enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hb).1).1
  simpa only [bondsOver, Finset.mem_singleton] using (Finset.sum_fiberwise_of_maps_to h f).symm
theorem sum_innerPlaquettes_eq_sum_cells {M : Type} [AddCommMonoid M] (hodd : Odd F.blockSide) (S : Finset F.Cell)
    (f : F.Site 0 × Fin 4 × Fin 4 → M) :
    ∑ p ∈ innerPlaquettes S 0, f p = ∑ z ∈ S, ∑ p ∈ plaquettesOver S {z} 0, f p := by
  have h : ∀ p ∈ innerPlaquettes S 0, enclosingCell p.1 ∈ S := fun _ hp =>
    enclosingCell_mem hodd (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
  simpa only [plaquettesOver, Finset.mem_singleton] using (Finset.sum_fiberwise_of_maps_to h f).symm
theorem singleton_subset_cellBall {S : Finset F.Cell} {z : F.Cell} (hz : z ∈ S) :
    ({z} : Finset F.Cell) ⊆ cellBall S z 3 :=
  Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hz, by rw [cellSupDist_self]; omega⟩)
variable {S : Finset F.Cell} (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
theorem weighted_fine_norm_le_localNorm {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds S 0)
    (hz : enclosingCell b.1 ∈ S) : w 0 b.1 * ‖U.fine b.1 b.2‖ ≤ localNorm S R U w (enclosingCell b.1) := by
  have hmem : b ∈ bondsOver S (cellBall S (enclosingCell b.1) 3) 0 :=
    Finset.mem_filter.2 ⟨hb, singleton_subset_cellBall hz (Finset.mem_singleton_self _)⟩
  refine le_of_pow_le_pow_left₀ (n := 4) (by decide) (Real.sqrt_nonneg _) ?_
  refine le_trans ?_ (localNorm_sums_le S R U w (cellBall S (enclosingCell b.1) 3) le_rfl).1
  exact Finset.single_le_sum (f := fun d : F.Site 0 × Fin 4 => (w 0 d.1 * ‖U.fine d.1 d.2‖) ^ 4)
    (fun _ _ => by positivity) hmem
theorem weighted_coarse_norm_le_localNorm {j : ℕ} (hj : j + 1 < F.top) {c : F.Site (j + 1) × Fin 4}
    (hc : c ∈ innerBonds S (j + 1)) (hz : enclosingCell c.1 ∈ S) :
    w (j + 1) c.1 * ‖U.coarse j c.1 c.2‖ ≤ localNorm S R U w (enclosingCell c.1) := by
  have hmem : c ∈ bondsOver S (cellBall S (enclosingCell c.1) 3) (j + 1) :=
    Finset.mem_filter.2 ⟨hc, singleton_subset_cellBall hz (Finset.mem_singleton_self _)⟩
  refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _) ?_
  refine le_trans ?_ ((localNorm_sums_le S R U w (cellBall S (enclosingCell c.1) 3) le_rfl).2 j hj)
  exact Finset.single_le_sum (f := fun d : F.Site (j + 1) × Fin 4 =>
    (w (j + 1) d.1 * ‖U.coarse j d.1 d.2‖) ^ 2) (fun _ _ => by positivity) hmem
theorem fine_norm_le_localNorm {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds S 0)
    (hz : enclosingCell b.1 ∈ S) (hw : 1 ≤ w 0 b.1) : ‖U.fine b.1 b.2‖ ≤ localNorm S R U w (enclosingCell b.1) :=
  (le_mul_of_one_le_left (norm_nonneg _) hw).trans (weighted_fine_norm_le_localNorm R U w hb hz)
theorem coarse_norm_le_localNorm {j : ℕ} (hj : j + 1 < F.top) {c : F.Site (j + 1) × Fin 4}
    (hc : c ∈ innerBonds S (j + 1)) (hz : enclosingCell c.1 ∈ S) (hw : 1 ≤ w (j + 1) c.1) :
    ‖U.coarse j c.1 c.2‖ ≤ localNorm S R U w (enclosingCell c.1) :=
  (le_mul_of_one_le_left (norm_nonneg _) hw).trans (weighted_coarse_norm_le_localNorm R U w hj hc hz)
end YangMills.Construction.BlockWeights

namespace YangMills.Construction.BlockAverages
def transportedForm (R : F.FieldChain) (f : F.Site 0 → Fin 4 → ℍ[ℝ]) : (j : ℕ) → F.Site j → Fin 4 → ℍ[ℝ]
  | 0 => f
  | j + 1 => fun y i => parallelAverage (R j) (transportedForm R f j) (y, i)
theorem transportedForm_eq_linearPart_of_fine (R : F.FieldChain) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (j : ℕ) :
    transportedForm R (fun x i => (u x i : ℍ[ℝ])) j = linearPart R (⟨u, fun _ _ _ => 0⟩ : ChainChart F) j := by
  induction j with
  | zero => rfl
  | succ j ih => funext y i; simp [transportedForm, linearPart, ih]
theorem adjointAction_mul (a b : UnitQuaternion) (w : ℍ[ℝ]) :
    adjointAction (a * b) w = adjointAction a (adjointAction b w) := by
  simp only [adjointAction, Submonoid.coe_mul, mul_inv_rev, mul_assoc]
theorem adjointAction_one (w : ℍ[ℝ]) : adjointAction 1 w = w := by simp [adjointAction]
theorem adjointAction_add (g : UnitQuaternion) (x y : ℍ[ℝ]) :
    adjointAction g (x + y) = adjointAction g x + adjointAction g y := by
  simp only [adjointAction, mul_add, add_mul]
theorem adjointAction_smul (g : UnitQuaternion) (t : ℝ) (x : ℍ[ℝ]) :
    adjointAction g (t • x) = t • adjointAction g x := by
  simp only [adjointAction, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
theorem adjointAction_sum {ι : Type*} (g : UnitQuaternion) (s : Finset ι) (f : ι → ℍ[ℝ]) :
    adjointAction g (∑ i ∈ s, f i) = ∑ i ∈ s, adjointAction g (f i) := by
  simp only [adjointAction, Finset.mul_sum, Finset.sum_mul]
end YangMills.Construction.BlockAverages

namespace YangMills.Construction
namespace LevelRecursion
variable {ι : Type}
def finsetLpNorm (P : ℕ) (s : Finset ι) (f : ι → ℝ) : ℝ := (∑ i ∈ s, |f i| ^ P) ^ (1 / (P : ℝ))
theorem finsetLpNorm_nonneg (P : ℕ) (s : Finset ι) (f : ι → ℝ) : 0 ≤ finsetLpNorm P s f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _
theorem finsetLpNorm_pow {P : ℕ} (hP : 0 < P) (s : Finset ι) (f : ι → ℝ) :
    finsetLpNorm P s f ^ P = ∑ i ∈ s, |f i| ^ P := by
  rw [finsetLpNorm, one_div]; exact Real.rpow_inv_natCast_pow (Finset.sum_nonneg fun _ _ => by positivity) hP.ne'
theorem finsetLpNorm_le_of_card {P : ℕ} (hP : 0 < P) (s : Finset ι) (f : ι → ℝ) {T x : ℝ}
    (hT : 0 ≤ T) (hx : 0 ≤ x) (hcard : (s.card : ℝ) ≤ T ^ P) (hf : ∀ i ∈ s, |f i| ≤ x) :
    finsetLpNorm P s f ≤ T * x := by
  apply (pow_le_pow_iff_left₀ (finsetLpNorm_nonneg _ _ _) (mul_nonneg hT hx) hP.ne').mp
  rw [finsetLpNorm_pow hP, mul_pow]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hf i hi) P).trans ?_
  simpa only [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (pow_nonneg hx P)
theorem finsetLpNorm_scale {P : ℕ} (hP : 0 < P) (s : Finset ι) (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    finsetLpNorm P s (fun i => c * f i) = c * finsetLpNorm P s f := by
  simp only [finsetLpNorm, abs_mul, abs_of_nonneg hc, mul_pow, ← Finset.mul_sum]
  rw [one_div, Real.mul_rpow (pow_nonneg hc P) (Finset.sum_nonneg fun _ _ => by positivity),
    Real.pow_rpow_inv_natCast hc hP.ne']
theorem finsetLpNorm_add_le {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) (f g : ι → ℝ) :
    finsetLpNorm P s (fun i => f i + g i) ≤ finsetLpNorm P s f + finsetLpNorm P s g := by
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  simpa only [finsetLpNorm, Real.rpow_natCast] using (Real.Lp_add_le s f g hPR)
theorem finsetLpNorm_mono {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) {f g : ι → ℝ} (h : ∀ i ∈ s, |f i| ≤ |g i|) :
    finsetLpNorm P s f ≤ finsetLpNorm P s g := by
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by positivity)
  exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (abs_nonneg _) (h i hi) P
theorem finsetLpNorm_weight_le {ι : Type} {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) {a b f : ι → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, 0 ≤ f i) (hab : ∀ i ∈ s, a i ≤ K * b i) :
    finsetLpNorm P s (fun i => a i * f i) ≤ K * finsetLpNorm P s (fun i => b i * f i) := by
  rw [← finsetLpNorm_scale (by omega : 0 < P) _ _ hK]; refine finsetLpNorm_mono hP s fun i hi => ?_
  rw [abs_of_nonneg (mul_nonneg (ha i hi) (hf i hi)), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hab i hi) (hf i hi)).trans (le_abs_self _)
theorem finsetLpNorm_zero {P : ℕ} (hP : 1 ≤ P) (s : Finset ι) : finsetLpNorm P s (fun _ => 0) = 0 := by
  simp [finsetLpNorm, (show P ≠ 0 from by omega), (show (0 : ℝ) < P by exact_mod_cast hP).ne']
theorem finsetLpNorm_sum_le {P : ℕ} (hP : 1 ≤ P) {κ : Type} (T : Finset κ) (s : Finset ι) (f : κ → ι → ℝ) :
    finsetLpNorm P s (fun i => ∑ t ∈ T, f t i) ≤ ∑ t ∈ T, finsetLpNorm P s (f t) := by
  simpa only [← Finset.sum_apply] using Finset.le_sum_of_subadditive (finsetLpNorm P s)
    (finsetLpNorm_zero hP s).le (finsetLpNorm_add_le hP s) T f
theorem finsetLpNorm_le_of_sum_pow_le {P : ℕ} (hP : 1 ≤ P) {κ : Type} (s : Finset ι) (s' : Finset κ) (f : ι → ℝ) (g : κ → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∑ i ∈ s, |f i| ^ P ≤ C ^ P * ∑ i ∈ s', |g i| ^ P) : finsetLpNorm P s f ≤ C * finsetLpNorm P s' g := by
  apply (pow_le_pow_iff_left₀ (finsetLpNorm_nonneg _ _ _) (mul_nonneg hC (finsetLpNorm_nonneg _ _ _))
    (by omega : P ≠ 0)).mp
  simpa only [mul_pow, finsetLpNorm_pow (by omega : 0 < P)] using h
theorem finsetLpNorm_four_le_two (s : Finset ι) (f : ι → ℝ) : finsetLpNorm 4 s f ≤ finsetLpNorm 2 s f := by
  simpa only [finsetLpNorm, Real.rpow_natCast] using
    Real.rpow_sum_rpow_le s (f := fun i => |f i|) (fun _ _ => abs_nonneg _)
      (by norm_num : (0 : ℝ) < (↑(2 : ℕ) : ℝ)) (by norm_num : (↑(2 : ℕ) : ℝ) ≤ ↑(4 : ℕ))
theorem finsetLpNorm_two_eq_sqrt (s : Finset ι) (f : ι → ℝ) : finsetLpNorm 2 s f = Real.sqrt (∑ i ∈ s, f i ^ 2) := by
  norm_num [finsetLpNorm, Real.sqrt_eq_rpow, sq_abs]
theorem finsetLpNorm_four_eq_sqrt_sqrt (s : Finset ι) (f : ι → ℝ) : finsetLpNorm 4 s f = Real.sqrt (Real.sqrt (∑ i ∈ s, f i ^ 4)) := by
  have h0 : 0 ≤ ∑ i ∈ s, f i ^ 4 := Finset.sum_nonneg fun i _ => by positivity
  simp only [finsetLpNorm, Even.pow_abs (show Even (4 : ℕ) from ⟨2, rfl⟩)]
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; norm_num
theorem sum_le_sqrt_card_mul_finsetLpNorm_two (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ≤ Real.sqrt (s.card : ℝ) * finsetLpNorm 2 s f := by
  rw [finsetLpNorm_two_eq_sqrt, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq
theorem finsetLpNorm_two_mul_le (s : Finset ι) (x y : ι → ℝ) :
    finsetLpNorm 2 s (fun i => x i * y i) ≤ finsetLpNorm 4 s x * finsetLpNorm 4 s y := by
  rw [finsetLpNorm_two_eq_sqrt, finsetLpNorm_four_eq_sqrt_sqrt, finsetLpNorm_four_eq_sqrt_sqrt,
    ← Real.sqrt_mul (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  simpa only [mul_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul] using
    Real.sum_mul_le_sqrt_mul_sqrt s (fun i => x i ^ 2) (fun i => y i ^ 2)
end LevelRecursion
namespace ComplexCells
open LevelRecursion
theorem abs_le_finsetLpNorm {ι : Type} {P : ℕ} (hP : 1 ≤ P) {s : Finset ι} (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    |f i| ≤ finsetLpNorm P s f := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (finsetLpNorm_nonneg _ _ _) (by omega : P ≠ 0)).mp
  rw [finsetLpNorm_pow (by omega : 0 < P)]
  exact Finset.single_le_sum (f := fun k => |f k| ^ P) (fun _ _ => by positivity) hi
end ComplexCells
namespace BlockAverages
open LatticeFractionalIntegration
def blockBondPairs (L : ℕ) : Finset (Lattice4 × Fin 4) :=
  (centredCube L ×ˢ Finset.univ).filter fun q => q.1 + Pi.single q.2 1 ∈ centredCube L
theorem sum_blockBondPairs_le {F : BlockFrame} {j : ℕ} {D : Finset F.Cell} (hj : j < F.top)
    (hodd : Odd F.blockSide) (g : F.Site j × Fin 4 → ℝ) (hg : ∀ b, 0 ≤ g b) : ∑ y ∈ sitesOfCells D (j + 1),
    ∑ q ∈ blockBondPairs F.blockSide, g (refineSite y + siteOfCoords j q.1, q.2) ≤ ∑ b ∈ innerBonds D j, g b := by
  let T (z : F.Site (j + 1) × Lattice4 × Fin 4) := (refineSite z.1 + siteOfCoords j z.2.1, z.2.2)
  rw [← Finset.sum_product']
  refine FinitePowerEstimates.sum_comp_le_of_injOn (T := T) (g := g) ?_ ?_ (fun _ _ => hg _)
  · intro z hz z' hz' e
    have hz1 := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_product.1 hz).2).1).1
    have hz2 := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_product.1 hz').2).1).1
    simp only [T, Prod.mk.injEq] at e
    obtain ⟨a, b⟩ := LocalQuarticNorms.refineSite_add_injective hodd hj hz1 hz2 e.1
    exact Prod.ext a (Prod.ext b e.2)
  · intro z hz; obtain ⟨hy, hq⟩ := Finset.mem_product.1 hz
    obtain ⟨hm, hk⟩ := Finset.mem_filter.1 hq
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨refineSite_add_mem_sitesOfCells_of_pos hodd.pos hj hy (Finset.mem_product.1 hm).1, Finset.mem_univ _⟩, ?_⟩
    change refineSite z.1 + siteOfCoords j z.2.1 + unitStep j z.2.2 ∈ sitesOfCells D j
    rw [unitStep_eq, add_assoc, ← siteOfCoords_add]
    exact refineSite_add_mem_sitesOfCells_of_pos hodd.pos hj hy hk
end BlockAverages
namespace BlockAverages.GeneratorMeans
theorem localNormSq_le_of_scaled_weights_le (S B : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    (w w' : F.SiteWeights) (a b : ℝ) (h : ∀ j (x : F.Site j), enclosingCell x ∈
    B → 0 ≤ a * w j x ∧ a * w j x ≤ b * w' j x) : a ^ 2 * localNormSq S B R U w ≤ b ^ 2 * localNormSq S B R U w' := by
  have term (k j : ℕ) (x : F.Site j) (c : ℝ) (hc : 0 ≤ c) (hx : enclosingCell x ∈ B) :
      a ^ k * (w j x * c) ^ k ≤ b ^ k * (w' j x * c) ^ k := by
    rw [← mul_pow, ← mul_pow, ← mul_assoc, ← mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg (h j x hx).1 hc) (mul_le_mul_of_nonneg_right (h j x hx).2 hc) k
  have quartic (t s : ℝ) : t ^ 2 * Real.sqrt s = Real.sqrt (t ^ 4 * s) := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  simp only [localNormSq, mul_add]; refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [quartic, quartic, Finset.mul_sum, Finset.mul_sum]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun e he =>
      term 4 0 e.1 _ (norm_nonneg _) (Finset.mem_filter.1 he).2)
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => term 2 0 p.1 _ (norm_nonneg _) (Finset.mem_filter.1 hp).2
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun e he => term 2 (j + 1) e.1 _ (norm_nonneg _) (Finset.mem_filter.1 he).2
end BlockAverages.GeneratorMeans
namespace ComplexFamilies
open BlockAverages
theorem abs_mul_cellSupDist_sub_le (δ : ℝ) (hδ : 0 ≤ δ) (y₀ y y' : F.Cell) :
    |δ * (cellSupDist y y₀ : ℝ) - δ * (cellSupDist y' y₀ : ℝ)| ≤ δ * cellSupDist y y' := by
  have t1 : (cellSupDist y y₀ : ℝ) ≤ cellSupDist y y' + cellSupDist y' y₀ := by
    exact_mod_cast BlockLines.cellSupDist_le_add y y' y₀
  have t2 : (cellSupDist y' y₀ : ℝ) ≤ cellSupDist y y' + cellSupDist y y₀ := by
    have := BlockLines.cellSupDist_le_add y' y y₀
    rw [BlockLines.cellSupDist_comm y' y] at this; exact_mod_cast this
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  refine mul_le_mul_of_nonneg_left ?_ hδ; rw [abs_le]
  constructor <;> linarith
theorem abs_neg_mul_cellSupDist_sub_le (δ : ℝ) (hδ : 0 ≤ δ) (y₀ y y' : F.Cell) :
    |(-δ * (cellSupDist y y₀ : ℝ)) - (-δ * (cellSupDist y' y₀ : ℝ))| ≤ δ * cellSupDist y y' := by
  rw [← mul_sub, neg_mul, abs_neg, mul_sub]; exact abs_mul_cellSupDist_sub_le δ hδ y₀ y y'
end ComplexFamilies
namespace BlockAverages
theorem add_sq_le_two_mul (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
theorem norm_add_sq_le (p q : ℍ[ℝ]) : ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2).trans (add_sq_le_two_mul _ _)
theorem weighted_norm_add_sq_le (w : ℝ) (p q : ℍ[ℝ]) : (w * ‖p + q‖) ^ 2 ≤ 2 * (w * ‖p‖) ^ 2 + 2 * (w * ‖q‖) ^ 2 := by
  simp only [mul_pow]; linarith only [mul_le_mul_of_nonneg_left (norm_add_sq_le p q) (sq_nonneg w)]

open BlockLines
def coarseOnlyChart (U : ChainChart F) : ChainChart F := ⟨fun _ _ => 0, U.coarse⟩
theorem linearPart_split (R : F.FieldChain) (U : ChainChart F) (k : ℕ) :
    linearPart R U k = fun x i =>
      linearPart R (baseOnlyChart U.fine) k x i + linearPart R (coarseOnlyChart U) k x i :=
  CoordinateLinear.linearPart_add_of_components R
    (fun _ _ => by simp [coarseOnlyChart, baseOnlyChart]) (fun _ _ _ => by simp [coarseOnlyChart, baseOnlyChart]) k

/-- The last average has no new source, so the full contraction applies at the top. -/
theorem sum_linearPart_coarseOnly_sq_le (hodd : Odd F.blockSide) (S : Finset F.Cell)
    (R : F.FieldChain) (U : ChainChart F) (W : F.SiteWeights) (hW : ∀ j x, 0 < W j x)
    (hw : ∀ j, j < F.top → ∀ c : F.Site (j + 1) × Fin 4, ∀ h ∈ centredCube F.blockSide,
      ∀ r ∈ Finset.range F.blockSide, W (j + 1) c.1 ≤ (F.blockSide : ℝ) / 2 * W j (lineBond c h r).1) :
    ∑ b ∈ innerBonds S F.top, (W F.top b.1 * ‖linearPart R (coarseOnlyChart U) F.top b.1 b.2‖) ^ 2 ≤
      1 / 2 * ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S S (j + 1),
        (W (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2 := by
  let X := linearPart R (coarseOnlyChart U)
  let E j := ∑ b ∈ innerBonds S j, (W j b.1 * ‖X j b.1 b.2‖) ^ 2
  let P j := ∑ c ∈ innerBonds S (j + 1), (W (j + 1) c.1 * ‖parallelAverage (R j) (X j) c‖) ^ 2
  let M j := ∑ c ∈ innerBonds S (j + 1), (W (j + 1) c.1 * ‖U.coarse j c.1 c.2‖) ^ 2
  have step (j) (hj : j < F.top) : P j ≤ 1 / 4 * E j := sum_weighted_lineBlockAverage_sq_le hj hodd
    (fun x i => ‖X j x i‖) (fun _ _ => norm_nonneg _) (fun c => ‖parallelAverage (R j) (X j) c‖)
    (fun _ => norm_nonneg _) (norm_parallelAverage_le (R j) (X j)) W hW (hw j hj)
  have lower (j) (hj : j < F.top) : E j ≤ 2 * ∑ i ∈ Finset.range j, M i := by
    induction j with
    | zero => simp [E, X, linearPart, coarseOnlyChart]
    | succ j ih =>
      have h : E (j + 1) ≤ 2 * P j + 2 * M j := by
        unfold E P M; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c _ => ?_
        simp only [X, linearPart, if_pos hj, coarseOnlyChart]; exact weighted_norm_add_sq_le _ _ _
      have hn : 0 ≤ E j := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Finset.sum_range_succ]; linarith only [h, hn, ih (by omega), step j (by omega)]
  simp only [SharedProofs.bondsOver_self hodd]; change E F.top ≤ 1 / 2 * ∑ j ∈ Finset.range F.depth, M j
  rw [show E F.top = P F.depth by simp [E, P, X, BlockFrame.top, linearPart]]
  linarith only [step F.depth (Nat.lt_succ_self _), lower F.depth (Nat.lt_succ_self _)]
end BlockAverages
namespace CoordinateSeminorms
open BlockAverages
theorem sum_sq_le_of_fourth_moment {ι : Type} (s : Finset ι) (f : ι → ℝ) {M X : ℝ}
    (hM : 0 ≤ M) (hc : (s.card : ℝ) ≤ M ^ 2) (hf : ∑ i ∈ s, f i ^ 4 ≤ X) : ∑ i ∈ s, f i ^ 2 ≤ M * Real.sqrt X := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i ^ 2)
  simp only [← pow_mul, Nat.reduceMul] at h
  have h' := Real.le_sqrt_of_sq_le
    (h.trans (mul_le_mul hc hf (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)))
  rwa [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] at h'
section Minkowski
open LevelRecursion
variable {ι : Type}
theorem sqrt_sum_sq_le_add (s : Finset ι) (f g h : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfgh : ∀ i ∈ s, f i ≤ g i + h i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ Real.sqrt (∑ i ∈ s, g i ^ 2) + Real.sqrt (∑ i ∈ s, h i ^ 2) := by
  exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi =>
    pow_le_pow_left₀ (hf i hi) (hfgh i hi) 2)).trans (FinitePowerEstimates.sqrt_sum_sq_add_le s g h)
theorem sqrt_sqrt_sum_pow_four_le_add (s : Finset ι) (f g h : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hfgh : ∀ i ∈ s, f i ≤ g i + h i) : Real.sqrt (Real.sqrt (∑ i ∈ s, f i ^ 4)) ≤
      Real.sqrt (Real.sqrt (∑ i ∈ s, g i ^ 4)) + Real.sqrt (Real.sqrt (∑ i ∈ s, h i ^ 4)) := by
  simp only [← finsetLpNorm_four_eq_sqrt_sqrt]; refine le_trans ?_ (finsetLpNorm_add_le (by decide) s g h)
  refine finsetLpNorm_mono (by decide) s fun i hi => ?_
  rw [abs_of_nonneg (hf i hi)]; exact (hfgh i hi).trans (le_abs_self _)
end Minkowski
theorem linearizedCurl_add_smul (R : F.GaugeField 0) (u v : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : ℝ)
    (p : F.Site 0 × Fin 4 × Fin 4) :
    linearizedCurl R (fun x i => u x i + t • v x i) p = linearizedCurl R u p + t • linearizedCurl R v p := by
  simp only [linearizedCurl, Submodule.coe_add, Submodule.coe_smul, BlockAverages.adjointAction_add, BlockAverages.adjointAction_smul,
    smul_add, smul_sub]
  abel
theorem linearizedCurl_smul (R : F.GaugeField 0) (χ : F.Site 0 → ℝ) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (q : F.Site 0 × Fin 4 × Fin 4) : linearizedCurl R (fun x i => χ x • u x i) q - χ q.1 • linearizedCurl R u q =
    (χ (q.1 + unitStep 0 q.2.1) - χ q.1) • adjointAction (R q.1 q.2.1) (u (q.1 + unitStep 0 q.2.1) q.2.2) -
    (χ (q.1 + unitStep 0 q.2.2) - χ q.1) • adjointAction (R q.1 q.2.1 * R (q.1 + unitStep 0 q.2.1) q.2.2 *
    (R (q.1 + unitStep 0 q.2.2) q.2.1)⁻¹) (u (q.1 + unitStep 0 q.2.2) q.2.1) := by
  simp only [linearizedCurl, Submodule.coe_smul, BlockAverages.adjointAction_smul, sub_smul, smul_sub, smul_add]
  abel
theorem localNormSq_nonneg (S B : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) :
    0 ≤ localNormSq S B R U w := by unfold localNormSq; positivity
theorem sqrt_sum_mul_sq {ι : Type} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c) (g : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (c * g i) ^ 2) = c * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem sqrt_sqrt_sum_mul_pow_four {ι : Type} (s : Finset ι) (c : ℝ) (hc : 0 ≤ c) (g : ι → ℝ) :
    Real.sqrt (Real.sqrt (∑ i ∈ s, (c * g i) ^ 4)) = c * Real.sqrt (Real.sqrt (∑ i ∈ s, g i ^ 4)) := by
  simpa only [LevelRecursion.finsetLpNorm_four_eq_sqrt_sqrt] using
    LevelRecursion.finsetLpNorm_scale (by decide : 0 < 4) s g hc
private theorem sqrt_pair_le {a b d e f g t : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (h : Real.sqrt a ≤ Real.sqrt b + t * Real.sqrt d) (h' : Real.sqrt e ≤
    Real.sqrt f + t * Real.sqrt g) : Real.sqrt (a + e) ≤ Real.sqrt (b + f) + t * Real.sqrt (d + g) := by
  have := sqrt_sum_sq_le_add (Finset.univ : Finset Bool) (fun i => if i then Real.sqrt a else Real.sqrt e)
    (fun i => if i then Real.sqrt b else Real.sqrt f) (fun i => if i then t * Real.sqrt d else t * Real.sqrt g)
    (fun i _ => by split <;> exact Real.sqrt_nonneg _)
    (fun i _ => by cases i <;> simp [h, h'])
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_true, if_false] at this
  rwa [Real.sq_sqrt ha, Real.sq_sqrt he, Real.sq_sqrt hb, Real.sq_sqrt hf, mul_pow, mul_pow,
    Real.sq_sqrt hd, Real.sq_sqrt hg, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht] at this
theorem localNorm_chartMove_le (S : Finset F.Cell) (R : F.FieldChain) (U A : ChainChart F) (t : ℝ)
    (w : F.SiteWeights) (hw : ∀ j x, 0 ≤ w j x) (z : F.Cell) :
    localNorm S R (chartMove U A t) w z ≤ localNorm S R U w z + |t| * localNorm S R A w z := by
  let B := cellBall S z 3
  let coarse (X : ChainChart F) (j : ℕ) :=
    Real.sqrt (∑ c ∈ bondsOver S B (j + 1), (w (j + 1) c.1 * ‖X.coarse j c.1 c.2‖) ^ 2)
  have expand (X : ChainChart F) : ∑ j ∈ Finset.range (F.top - 1), ∑ c ∈ bondsOver S B (j + 1),
      (w (j + 1) c.1 * ‖X.coarse j c.1 c.2‖) ^ 2 = ∑ j ∈ Finset.range (F.top - 1), coarse X j ^ 2 :=
    Finset.sum_congr rfl fun _ _ => (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  have step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v d : E) {c : ℝ} (hc : 0 ≤ c) :
      c * ‖v + t • d‖ ≤ c * ‖v‖ + |t| * (c * ‖d‖) := by
    rw [mul_left_comm |t|, ← mul_add, ← Real.norm_eq_abs, ← norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hc
  unfold localNorm localNormSq; rw [expand (chartMove U A t), expand U, expand A]
  refine sqrt_pair_le (abs_nonneg t) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) ?_ ?_
  · refine sqrt_pair_le (abs_nonneg t) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (by positivity) (by positivity) (by positivity) ?_ ?_
    · rw [← sqrt_sqrt_sum_mul_pow_four _ _ (abs_nonneg t)]
      exact sqrt_sqrt_sum_pow_four_le_add _ _ _ _ (fun _ _ => mul_nonneg (hw _ _) (norm_nonneg _))
        fun _ _ => step _ _ (hw _ _)
    · rw [← sqrt_sum_mul_sq _ _ (abs_nonneg t)]
      refine sqrt_sum_sq_le_add _ _ _ _ (fun _ _ => mul_nonneg (hw _ _) (norm_nonneg _)) fun p _ => ?_
      simp only [chartMove, linearizedCurl_add_smul]; exact step _ _ (hw _ _)
  · rw [← sqrt_sum_mul_sq _ _ (abs_nonneg t)]
    refine sqrt_sum_sq_le_add _ _ _ _ (fun _ _ => Real.sqrt_nonneg _) fun j _ => ?_
    unfold coarse; rw [← sqrt_sum_mul_sq _ _ (abs_nonneg t)]
    exact sqrt_sum_sq_le_add _ _ _ _ (fun _ _ => mul_nonneg (hw _ _) (norm_nonneg _)) fun _ _ => step _ _ (hw _ _)
theorem weightedNorm_chartMove_le (S : Finset F.Cell) (R : F.FieldChain) (U A : ChainChart F) (t : ℝ)
    (w : F.SiteWeights) (hw : ∀ j x, 0 ≤ w j x) :
    weightedNorm S R (chartMove U A t) w ≤ weightedNorm S R U w + |t| * weightedNorm S R A w := by
  unfold weightedNorm; rw [← sqrt_sum_mul_sq _ _ (abs_nonneg t)]
  exact sqrt_sum_sq_le_add _ _ _ _ (fun i _ => Real.sqrt_nonneg _) (fun z _ => localNorm_chartMove_le S R U A t w hw z)
theorem weightedNorm_nonneg (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) :
    0 ≤ weightedNorm S R U w := Real.sqrt_nonneg _
theorem weightedNorm_sq (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights) :
    weightedNorm S R U w ^ 2 = ∑ z ∈ S, localNormSq S (cellBall S z 3) R U w := by
  unfold weightedNorm localNorm; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun z _ => Real.sq_sqrt (localNormSq_nonneg _ _ _ _ _)
theorem localNormSq_mono_cells (S : Finset F.Cell) {B B' : Finset F.Cell} (h : B ⊆ B') (R : F.FieldChain)
    (U : ChainChart F) (w : F.SiteWeights) : localNormSq S B R U w ≤ localNormSq S B' R U w := by
  have bonds (j) : bondsOver S B j ⊆ bondsOver S B' j := fun _ hx =>
    Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp id (fun he => h he))
  have faces : plaquettesOver S B 0 ⊆ plaquettesOver S B' 0 := fun _ hx =>
    Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp id (fun he => h he))
  exact add_le_add (add_le_add
    (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (bonds 0) fun _ _ _ => by positivity))
    (Finset.sum_le_sum_of_subset_of_nonneg faces fun _ _ _ => by positivity))
    (Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (bonds (j + 1)) fun _ _ _ => by positivity)
/-- Changing the exponential rate costs at most three cells beyond the distance to the centre. -/
theorem localNorm_exp_weight_le {S : Finset F.Cell} (s t : ℝ) (R : F.FieldChain) (A : ChainChart F) (y z : F.Cell) :
    localNorm S R A (classWeight F (fun x => s * (cellSupDist x y : ℝ)) 0 0) z ≤
      Real.exp (3 * |s - t| + (s - t) * (cellSupDist z y : ℝ)) *
        localNorm S R A (classWeight F (fun x => t * (cellSupDist x y : ℝ)) 0 0) z := by
  unfold localNorm; rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_; rw [← one_mul (localNormSq S _ R A _), ← one_pow 2]
  refine GeneratorMeans.localNormSq_le_of_scaled_weights_le _ _ _ _ _ _ _ _ fun j x hx => ?_
  simp only [classWeight, neg_zero, Real.rpow_zero, mul_one, one_mul, ← Real.exp_add]
  refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
  have hd : |(cellSupDist z y : ℝ) - (cellSupDist (enclosingCell x) y : ℝ)| ≤ 3 := by
    have h := ComplexFamilies.abs_mul_cellSupDist_sub_le 1 zero_le_one y z (enclosingCell x)
    simp only [one_mul] at h; exact h.trans (by exact_mod_cast (Finset.mem_filter.mp hx).2)
  have h := mul_le_mul_of_nonneg_left hd (abs_nonneg (s - t))
  rw [← abs_mul] at h; linarith only [(abs_le.mp h).1]
theorem localNorm_le_decayWeights (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : F.Cell) :
    localNorm S R U (oneSiteWeights F) z ≤ Real.exp (3 * δ) * localNorm S R U (decayWeights F δ 0 0 z) z := by
  have h0 : classWeight F (fun _ => 0) 0 0 = oneSiteWeights F := by funext j x; simp [classWeight, oneSiteWeights]
  have h := localNorm_exp_weight_le (S := S) 0 (-δ) R U z z
  simp only [BlockLines.cellSupDist_self, Nat.cast_zero, mul_zero, add_zero, zero_sub, neg_neg,
    abs_of_nonneg hδ, zero_mul, h0] at h
  exact h
theorem weightedNorm_decay_le_supWeightedNorm (S : Finset F.Cell) (del : ℝ)
    (hdel : 0 ≤ del) (R : F.FieldChain) (U : ChainChart F) (y0 : F.Cell) :
    weightedNorm S R U (decayWeights F del 0 0 y0) ≤ supWeightedNorm S del R U := by
  refine le_ciSup (f := fun y => weightedNorm S R U (decayWeights F del 0 0 y))
    ⟨weightedNorm S R U (oneSiteWeights F), ?_⟩ y0
  rintro _ ⟨y, rfl⟩; rw [← Real.sqrt_sq (weightedNorm_nonneg S R U (oneSiteWeights F)), weightedNorm_sq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun z _ => ?_)
  rw [localNorm, Real.sq_sqrt (localNormSq_nonneg _ _ _ _ _)]
  simpa using GeneratorMeans.localNormSq_le_of_scaled_weights_le S (cellBall S z 3) R U
    (decayWeights F del 0 0 y) (oneSiteWeights F) 1 1 (fun j x _ => by
      simp only [one_mul, decayWeights, neg_zero, Real.rpow_zero, mul_one, oneSiteWeights]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hdel) (Nat.cast_nonneg _))⟩)
theorem sum_cell_plaquettes (S B : Finset F.Cell) (g : F.Site 0 × Fin 4 × Fin 4 → ℝ) :
    ∑ y ∈ B, ∑ q ∈ plaquettesOver S {y} 0, g q = ∑ q ∈ plaquettesOver S B 0, g q := by
  simp only [plaquettesOver, Finset.mem_singleton]
  exact Finset.sum_fiberwise_eq_sum_filter (innerPlaquettes S 0) B (fun q => enclosingCell q.1) g
theorem sum_cell_bonds (S B : Finset F.Cell) (j : ℕ) (g : F.Site j × Fin 4 → ℝ) :
    ∑ y ∈ B, ∑ b ∈ bondsOver S {y} j, g b = ∑ b ∈ bondsOver S B j, g b := by
  simp only [bondsOver, Finset.mem_singleton]
  exact Finset.sum_fiberwise_eq_sum_filter (innerBonds S j) B (fun b => enclosingCell b.1) g
theorem localNormSq_le_sum_singletons (S B : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    (w : F.SiteWeights) : localNormSq S B R U w ≤ ∑ y ∈ B, localNormSq S {y} R U w := by
  simp only [localNormSq, Finset.sum_add_distrib]; rw [Finset.sum_comm (s := B) (t := Finset.range (F.top - 1))]
  simp only [sum_cell_plaquettes, sum_cell_bonds]; refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← sum_cell_bonds]; simp only [Real.sqrt_eq_rpow]
  exact Real.rpow_sum_le_sum_rpow _ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by norm_num) (by norm_num)
theorem localNormSq_cellBall_le_sum (S : Finset F.Cell) (z : F.Cell) (r : ℕ) (R : F.FieldChain) (U : ChainChart F)
    (w : F.SiteWeights) : localNormSq S (cellBall S z r) R U w ≤ ∑ y ∈ cellBall S z r, localNorm S R U w y ^ 2 := by
  refine (localNormSq_le_sum_singletons S _ R U w).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [localNorm, Real.sq_sqrt (localNormSq_nonneg _ _ _ _ _)]
  exact localNormSq_mono_cells S (BlockWeights.singleton_subset_cellBall (BlockLines.cellBall_subset S z r hy)) R U w
theorem localNorm_le_weightedNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) (w : F.SiteWeights)
    (z : F.Cell) : localNorm S R U w z ≤ weightedNorm S R U w :=
  Real.sqrt_le_sqrt ((localNormSq_cellBall_le_sum S z 3 R U w).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (BlockLines.cellBall_subset S z 3) fun _ _ _ => sq_nonneg _))
instance cell_nonempty : Nonempty F.Cell := ⟨0⟩
theorem supWeightedNorm_nonneg (S : Finset F.Cell) (del : ℝ) (R : F.FieldChain) (U : ChainChart F) :
    0 ≤ supWeightedNorm S del R U := Real.iSup_nonneg fun _ => weightedNorm_nonneg _ _ _ _
theorem supWeightedNorm_le (S : Finset F.Cell) (del : ℝ) (R : F.FieldChain) (U : ChainChart F) (β : ℝ)
    (h : ∀ y0, weightedNorm S R U (decayWeights F del 0 0 y0) ≤ β) : supWeightedNorm S del R U ≤ β := ciSup_le h
theorem localNorm_le_supWeightedNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F)
    {δ : ℝ} (hδ : 0 ≤ δ) (z : F.Cell) :
    localNorm S R U (oneSiteWeights F) z ≤ Real.exp (3 * δ) * supWeightedNorm S δ R U :=
  (localNorm_le_decayWeights S R U hδ z).trans (mul_le_mul_of_nonneg_left ((localNorm_le_weightedNorm S R U _ z).trans
      (weightedNorm_decay_le_supWeightedNorm S δ hδ R U z)) (Real.exp_pos _).le)
theorem localNorm_le_twice_supWeightedNorm (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) {δ : ℝ} (hδ : 0 ≤
    δ) (hδ8 : δ ≤ 1 / 8) (z : F.Cell) : localNorm S R U (oneSiteWeights F) z ≤ 2 * supWeightedNorm S δ R U := by
  have hhalf : 1 / 2 ≤ Real.exp (-(3 * δ)) := by linarith [Real.add_one_le_exp (-(3 * δ))]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos _)] at hhalf
  exact (localNorm_le_supWeightedNorm S R U hδ z).trans
    (mul_le_mul_of_nonneg_right (by simpa using hhalf) (supWeightedNorm_nonneg _ _ _ _))
theorem mem_innerBonds_of_mem_bondsOver {S B : Finset F.Cell} {j : ℕ} {b : F.Site j × Fin 4}
    (h : b ∈ bondsOver S B j) : b ∈ innerBonds S j := (Finset.mem_filter.1 h).1
theorem linearizedCurl_congr (S : Finset F.Cell) (R : F.GaugeField 0) (u u' : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (h : ∀ b ∈ innerBonds S 0, u b.1 b.2 = u' b.1 b.2) (p : F.Site 0 × Fin 4 × Fin 4)
    (hp : p ∈ innerPlaquettes S 0) : linearizedCurl R u p = linearizedCurl R u' p := by
  obtain ⟨b1, b2, b3, b4⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hp
  simp only [linearizedCurl, h _ b1, h _ b2, h _ b3, h _ b4]
theorem localNormSq_congr (S B : Finset F.Cell) (R : F.FieldChain) (U U' : ChainChart F)
    (w : F.SiteWeights) (h : ChartEqOnBonds S U U') : localNormSq S B R U w = localNormSq S B R U' w := by
  unfold localNormSq; refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ ?_
    · apply congrArg Real.sqrt
      exact Finset.sum_congr rfl fun b hb => by rw [h.1 b (mem_innerBonds_of_mem_bondsOver hb)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      suffices hp' : p ∈ innerPlaquettes S 0 by rw [linearizedCurl_congr S (R 0) U.fine U'.fine h.1 p hp']
      · exact (Finset.mem_filter.1 hp).1
  · refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun c hc => ?_
    suffices hj' : j + 1 < F.top by rw [h.2 j hj' c (mem_innerBonds_of_mem_bondsOver hc)]
    · have := Finset.mem_range.1 hj; omega
theorem weightedNorm_congr (S : Finset F.Cell) (R : F.FieldChain) (U U' : ChainChart F)
    (w : F.SiteWeights) (h : ChartEqOnBonds S U U') : weightedNorm S R U w = weightedNorm S R U' w := by
  unfold weightedNorm localNorm; apply congrArg Real.sqrt
  exact Finset.sum_congr rfl fun z _ => by rw [localNormSq_congr S _ R U U' w h]
end CoordinateSeminorms
end YangMills.Construction

namespace YangMills.Construction.BlockAverages
open BlockWeights
def weightedLevelGapsStatement : Prop := ∀ θ δ : ℝ, 0 < θ → θ ≤ 1 / 8 → 0 < δ → δ ≤ 1 / 8 → ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ c : ℝ, 0 < c ∧ OnColdTopFields L c fun F m S s V => ∀ (U : ChainChart F)
    (β : ℝ), 0 ≤ β → β ≤ c → WeightedChartBound S (referenceFieldChain S V) U δ θ β → ∀ j, j < F.top → ∀ b ∈
    innerBonds S j, normSubOne (chartGap (referenceFieldChain S V) U j b.1 b.2) ≤ C * β * (1 / (F.blockSide : ℝ)) ^ θ

open YangMills.Construction.GaugeMap
noncomputable def cellBumpSection (S : Finset F.Cell) (V : F.GaugeField F.top) (b : F.Cell → ℍ[ℝ]) : F.Site 0 → ℍ[ℝ] :=
  fun x => ∑ y ∈ S, normalizedBump S x y • adjointAction (frameChange S V y x) (b y)
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.CellBumps
open BlockAverages GaugeMap LatticeFractionalIntegration LatticePaths
theorem adjointAction_inv_adjointAction (g : UnitQuaternion) (w : ℍ[ℝ]) :
    adjointAction g⁻¹ (adjointAction g w) = w := by
  rw [← BlockAverages.adjointAction_mul, inv_mul_cancel, adjointAction_one]
theorem abs_prod_sub_prod_le (f g : Fin 4 → ℝ) (i : Fin 4) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (he : ∀ j, j ≠ i → f j = g j) : |∏ j, f j - ∏ j, g j| ≤ |f i - g i| := by
  have e1 := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)
  have e2 := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)
  have e3 : ∏ j ∈ Finset.univ.erase i, g j = ∏ j ∈ Finset.univ.erase i, f j :=
    Finset.prod_congr rfl fun j hj => (he j (Finset.ne_of_mem_erase hj)).symm
  have hP0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, f j := Finset.prod_nonneg fun j _ => (hf j).1
  have hP1 : ∏ j ∈ Finset.univ.erase i, f j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hf j).1) fun j _ => (hf j).2
  rw [← e1, ← e2, e3, ← sub_mul, abs_mul, abs_of_nonneg hP0]; exact mul_le_of_le_one_right (abs_nonneg _) hP1
variable (S : Finset F.Cell) (V : F.GaugeField F.top) (R : F.GaugeField 0)
theorem signed_offset_mem_centredCube (hodd : Odd F.blockSide) (z : F.Cell) (x : Lattice4) (hx : x ∈ cellOffsets F) :
    (fun i => closedOrthant S z i * (x i - (cellSideLength F - 1) / 2)) ∈ centredCube (F.blockSide ^ (F.top - 0)) := by
  obtain ⟨h0, h1⟩ := cellSideLength_half (F := F) hodd
  rw [Nat.sub_zero, LatticePaths.mem_centredCube_iff,
    show ((F.blockSide ^ F.top : ℕ) : ℤ) = cellSideLength F by simp [cellSideLength]]
  intro i; have := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
  rcases closedOrthant_signs S z i with hs | hs <;> rw [hs] <;> constructor <;> omega
theorem interiorBump_nonneg (s : F.Site 0) (y : F.Cell) : 0 ≤ interiorBump s y :=
  Finset.prod_nonneg fun _ _ => cutoffProfile_nonneg _
theorem exists_centredCube_of_interiorBump_ne_zero (hodd : Odd F.blockSide) {s : F.Site 0} {y : F.Cell}
    (h : interiorBump s y ≠ 0) :
    ∃ t : Lattice4, t ∈ centredCube (F.blockSide ^ F.top) ∧ s = cellCentre 0 y + siteOfCoords 0 t := by
  have hN := cellSideLength_pos (F := F) hodd.pos; have hNr : (0 : ℝ) < cellSideLength F := Int.cast_pos.mpr hN
  refine ⟨fun i => ((s - cellCentre 0 y) i).valMinAbs, ?_, ?_⟩
  · refine centredCube_mem_abs.2 fun i => ?_
    have g1 := abs_lt_of_cutoffProfile_ne_zero ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))
    rw [abs_div, abs_mul, abs_of_pos hNr, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), div_lt_iff₀ hNr] at g1
    have g2 : 25 * |((s - cellCentre 0 y) i).valMinAbs| < 9 * cellSideLength F := by
      exact_mod_cast (show (25 : ℝ) * |(((s - cellCentre 0 y) i).valMinAbs : ℝ)| < 9 * (cellSideLength F : ℝ) by nlinarith)
    have hhalf : |((s - cellCentre 0 y) i).valMinAbs| ≤ (cellSideLength F - 1) / 2 := by omega
    simpa only [Nat.cast_pow, GaugeMap.cellSideLength] using hhalf
  · funext i; simp only [siteOfCoords, Pi.add_apply, ZMod.coe_valMinAbs, Pi.sub_apply]; ring
theorem enclosingCell_eq_of_normalizedBump_ne_zero {S : Finset F.Cell} (hodd : Odd F.blockSide)
    {s : F.Site 0} {y : F.Cell} (h : normalizedBump S s y ≠ 0) : enclosingCell s = y := by
  unfold normalizedBump at h
  obtain ⟨t, ht, e⟩ := exists_centredCube_of_interiorBump_ne_zero hodd (div_ne_zero_iff.mp h).1
  exact e.symm ▸ BlockLines.enclosingCell_cellCentre_add hodd y t (by simpa using ht)
theorem interiorBump_le_one (s : F.Site 0) (y : F.Cell) : interiorBump s y ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => cutoffProfile_nonneg _) fun _ _ => cutoffProfile_le_one _
noncomputable def bumpCellMean (S : Finset F.Cell) (y : F.Cell) : ℝ :=
  (1 / (cellSideLength F : ℝ) ^ 4) * ∑ x ∈ cellOffsets F, interiorBump (patchSite S y x) y
theorem normalizedBump_eq (s : F.Site 0) (y : F.Cell) :
    normalizedBump S s y = interiorBump s y / bumpCellMean S y := rfl
theorem one_div_81_le_bumpCellMean (hodd : Odd F.blockSide) (y : F.Cell) : 1 / 81 ≤ bumpCellMean S y := by
  have hN := cellSideLength_pos (F := F) hodd.pos
  obtain ⟨hhalf, hparity⟩ := cellSideLength_half (F := F) hodd
  have hNr : (0 : ℝ) < (cellSideLength F : ℝ) := by exact_mod_cast hN
  set k : ℤ := (cellSideLength F - 1) / 2 with hk; set r : ℤ := cellSideLength F / 5 with hr
  set I : Finset Lattice4 := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (k - r) (k + r) with hI
  have hsub : I ⊆ cellOffsets F := @fun x hx => Fintype.mem_piFinset.2 fun i => by
    have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
    rw [Finset.mem_Ico]; omega
  have hone (x) (hx : x ∈ I) : interiorBump (patchSite S y x) y = 1 := Finset.prod_eq_one fun i _ => by
    have hxi := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hx i)
    let q : ℤ := closedOrthant S y i * (x i - k)
    have he : (patchSite S y x - cellCentre 0 y) i = (q : ZMod (F.period 0 i)) := by simp [q, patchSite, siteOfCoords, hk]
    have hq : |q| ≤ r := by
      unfold q; rw [abs_mul, abs_closedOrthant, one_mul, abs_le]; omega
    have hmin := BlockWeights.natAbs_valMinAbs_intCast_le (m := F.period 0 i) q
    have h5 : 5 * |(q : ZMod (F.period 0 i)).valMinAbs| ≤ cellSideLength F := by
      rw [Int.abs_eq_natAbs] at hq ⊢; omega
    have h5' : (5 : ℝ) * |(((q : ZMod (F.period 0 i)).valMinAbs : ℤ) : ℝ)| ≤ (cellSideLength F : ℝ) := by exact_mod_cast h5
    rw [he]; apply cutoffProfile_eq_one
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_of_pos hNr, div_le_iff₀ hNr]; linarith
  have hwidth : (cellSideLength F : ℝ) / 3 ≤ (Finset.Icc (k - r) (k + r)).card := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (show cellSideLength F ≤ ((Finset.Icc (k - r) (k + r)).card : ℤ) * 3 by
      rw [Int.card_Icc]
      omega)
  have hcard : ((cellSideLength F : ℝ) / 3) ^ 4 ≤ I.card := by
    simpa [hI, Fintype.card_piFinset] using pow_le_pow_left₀ (by positivity) hwidth 4
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => interiorBump (patchSite S y x) y)
    hsub (fun x _ _ => interiorBump_nonneg _ _)
  rw [Finset.sum_congr rfl hone] at hsum; unfold bumpCellMean
  calc (1 : ℝ) / 81 = (1 / (cellSideLength F : ℝ) ^ 4) * ((cellSideLength F : ℝ) / 3) ^ 4 := by
        field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (hcard.trans (by simpa using hsum)) (by positivity)
theorem normalizedBump_mem_Icc (hodd : Odd F.blockSide) (s : F.Site 0) (y : F.Cell) :
    0 ≤ normalizedBump S s y ∧ normalizedBump S s y ≤ 81 := by
  have hD := one_div_81_le_bumpCellMean S hodd y
  have hD0 : 0 < bumpCellMean S y := by linarith
  refine (normalizedBump_eq S s y).symm ▸ ⟨div_nonneg (interiorBump_nonneg _ _) hD0.le, ?_⟩
  rw [div_le_iff₀ hD0]; linarith [interiorBump_le_one s y]
theorem cellBumpSection_cellCentre_add (hodd : Odd F.blockSide) (b : F.Cell → ℍ[ℝ]) (y : F.Cell) (hy : y ∈ S)
    (h : Fin 4 → ℤ) (hh : h ∈ centredCube (F.blockSide ^ (F.top - 0))) :
    cellBumpSection S V b (cellCentre 0 y + siteOfCoords 0 h) = normalizedBump S (cellCentre 0 y + siteOfCoords 0 h) y •
        adjointAction (frameChange S V y (cellCentre 0 y + siteOfCoords 0 h)) (b y) := by
  simp only [cellBumpSection]; refine Finset.sum_eq_single_of_mem y hy fun y' _ hne => ?_
  have h0 : normalizedBump S (cellCentre 0 y + siteOfCoords 0 h) y' = 0 := by
    by_contra hn
    exact hne ((enclosingCell_eq_of_normalizedBump_ne_zero hodd hn).symm.trans
      (BlockLines.enclosingCell_cellCentre_add hodd y h hh))
  rw [h0, zero_smul]
theorem frameCellMean_cellBumpSection (hodd : Odd F.blockSide) (b : F.Cell → ℍ[ℝ]) (y : F.Cell) (hy : y ∈ S) :
    frameCellMean S V y (cellBumpSection S V b) = b y := by
  have hD := one_div_81_le_bumpCellMean S hodd y
  have hD0 : 0 < bumpCellMean S y := by linarith
  have hpoint (x) (hx : x ∈ cellOffsets F) : adjointAction (frameChange S V y (patchSite S y x))⁻¹
    (cellBumpSection S V b (patchSite S y x)) = (interiorBump (patchSite S y x) y / bumpCellMean S y) • b y := by
    have := cellBumpSection_cellCentre_add S V hodd b y hy _ (signed_offset_mem_centredCube S hodd y x hx)
    have e : cellBumpSection S V b (patchSite S y x) = normalizedBump S (patchSite S y x) y •
        adjointAction (frameChange S V y (patchSite S y x)) (b y) := this
    rw [e, BlockAverages.adjointAction_smul, adjointAction_inv_adjointAction]; rfl
  change (1 / (cellSideLength F : ℝ) ^ 4) • ∑ x ∈ cellOffsets F,
    adjointAction (frameChange S V y (patchSite S y x))⁻¹ (cellBumpSection S V b (patchSite S y x)) = b y
  rw [Finset.sum_congr rfl hpoint, ← Finset.sum_smul, smul_smul]
  suffices hone : (1 / (cellSideLength F : ℝ) ^ 4) *
      ∑ x ∈ cellOffsets F, interiorBump (patchSite S y x) y / bumpCellMean S y = 1 by rw [hone, one_smul]
  · rw [← Finset.sum_div, ← mul_div_assoc]; exact div_self hD0.ne'
theorem norm_cellBumpSection_le (hodd : Odd F.blockSide) (b : F.Cell → ℍ[ℝ]) {x : F.Site 0}
    (hx : x ∈ sitesOfCells S 0) : ‖cellBumpSection S V b x‖ ≤ 625 * ‖b (enclosingCell x)‖ := by
  obtain ⟨h, hh, e⟩ := exists_offset_from_enclosingCell hodd x
  have hb := cellBumpSection_cellCentre_add S V hodd b _ (BlockLines.enclosingCell_mem hodd hx) h hh
  rw [← e] at hb
  rw [hb, norm_smul, BlockLines.norm_adjointAction, Real.norm_of_nonneg (normalizedBump_mem_Icc S hodd x _).1]
  exact mul_le_mul_of_nonneg_right ((normalizedBump_mem_Icc S hodd x _).2.trans (by norm_num)) (norm_nonneg _)
theorem card_le_of_enclosingCell_eq (hodd : Odd F.blockSide) (c : F.Cell) (A : Finset (F.Site 0))
    (hA : ∀ x ∈ A, x ∈ sitesOfCells S 0 ∧ enclosingCell x = c) : (A.card : ℝ) ≤ (cellSideLength F : ℝ) ^ 4 := by
  unfold cellSideLength; exact_mod_cast BlockLines.card_sites_in_cell_le hodd c A (fun x hx => (hA x hx).2)
theorem baseSite_zero (x : F.Site 0) : baseSite x = x := by
  simpa only [baseSite, pow_zero, one_mul] using siteOfCoords_siteCoords x
-- Evenness lets us use the unsigned cyclic distance even across a change of representatives.
theorem scaled_cutoff_step (hodd : Odd F.blockSide) (x : F.Site 0) (i : Fin 4) (z : F.Cell) {c : ℝ} (hc : 0 < c) :
    |(∏ j, cutoffProfile (c * (((x + unitStep 0 i - cellCentre 0 z : F.Site 0) j).valMinAbs : ℝ) / (cellSideLength F : ℝ))) -
      ∏ j, cutoffProfile (c * (((x - cellCentre 0 z) j).valMinAbs : ℝ) / (cellSideLength F : ℝ))| ≤
      cutoffBound * (c / (cellSideLength F : ℝ)) := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have hC := one_le_cutoffBound
  have hdist (u : ZMod (F.period 0 i)) : |(|((u + 1).valMinAbs : ℝ)| - |(u.valMinAbs : ℝ)|)| ≤ 1 := by
    have h := BlockWeights.natAbs_valMinAbs_add_le_add (u + 1) (-1)
    rw [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h
    have h' := BlockWeights.natAbs_valMinAbs_add_le_add u 1
    have h1 : ((1 : ZMod (F.period 0 i)).valMinAbs).natAbs ≤ 1 := by
      simpa using BlockWeights.natAbs_valMinAbs_intCast_le (m := F.period 0 i) (1 : ℤ)
    exact_mod_cast (show |(|(u + 1).valMinAbs| - |u.valMinAbs|)| ≤ 1 by
      rw [Int.abs_eq_natAbs (u + 1).valMinAbs, Int.abs_eq_natAbs u.valMinAbs, abs_le]
      constructor <;> omega)
  have hev (t : ℝ) : cutoffProfile t = cutoffProfile |t| := by simp [cutoffProfile]
  refine (abs_prod_sub_prod_le _ _ i (fun _ => ⟨cutoffProfile_nonneg _, cutoffProfile_le_one _⟩) ?_).trans ?_
  · intro j hj; simp [unitStep, siteOfCoords, hj]
  have he : (x + unitStep 0 i - cellCentre 0 z : F.Site 0) i = (x - cellCentre 0 z) i + 1 := by
    simp [unitStep, siteOfCoords, add_sub_right_comm]
  rw [he, hev, hev (c * (((x - cellCentre 0 z) i).valMinAbs : ℝ) / (cellSideLength F : ℝ))]
  refine (cutoffProfile_derivBound.lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hN, abs_of_pos hc, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_pos hc, abs_of_pos hN]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le (hdist _)) hN.le
theorem normalizedBump_step (hodd : Odd F.blockSide) (x : F.Site 0) (i : Fin 4) (z : F.Cell) :
    |normalizedBump S (x + unitStep 0 i) z - normalizedBump S x z| ≤ 625 * (cutoffBound / (cellSideLength F : ℝ)) := by
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have hC := one_le_cutoffBound
  have hd := scaled_cutoff_step hodd x i z (c := 5 / 2) (by norm_num)
  have hm := one_div_81_le_bumpCellMean S hodd z
  have hm0 : 0 < bumpCellMean S z := by linarith
  rw [normalizedBump_eq, normalizedBump_eq, ← sub_div, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  have hc : 0 ≤ cutoffBound / (cellSideLength F : ℝ) := by positivity
  rw [show cutoffBound * (5 / 2 / (cellSideLength F : ℝ)) = 5 / 2 * (cutoffBound / (cellSideLength F : ℝ)) by ring] at hd
  refine hd.trans ?_; linarith only [hc, mul_le_mul_of_nonneg_left hm hc]
theorem norm_weighted_frame_step_le (f f' U : UnitQuaternion) (v v' : ℍ[ℝ]) (χ χ' : ℝ)
    {u d M D : ℝ} (hU : ‖(U : ℍ[ℝ]) - 1‖ ≤ u) (hd : ‖v' - v‖ ≤ d) (hM : |χ'| ≤ M) (hD : |χ - χ'| ≤ D) :
    ‖χ' • adjointAction (f * U * f'⁻¹) (adjointAction f' v') - χ • adjointAction f v‖ ≤
      M * (2 * u * ‖v'‖ + d) + D * ‖v‖ := by
  have hframe : adjointAction (f * U * f'⁻¹) (adjointAction f' v') = adjointAction f (adjointAction U v') := by
    rw [BlockAverages.adjointAction_mul, adjointAction_inv_adjointAction, BlockAverages.adjointAction_mul]
  have hsplit : χ' • adjointAction U v' - χ • v = χ' • (adjointAction U v' - v) + (χ' - χ) • v := by
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  rw [hframe, ← BlockAverages.adjointAction_smul f χ' (adjointAction U v'), ← BlockAverages.adjointAction_smul f χ v,
    ← BlockLines.adjointAction_sub, BlockLines.norm_adjointAction, hsplit]
  have hrot : ‖adjointAction U v' - v‖ ≤ 2 * u * ‖v'‖ + d := calc
    _ ≤ ‖adjointAction U v' - v'‖ + ‖v' - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add ((BlockLines.norm_adjointAction_sub_le U v').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) (norm_nonneg _))) hd
  refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul hM hrot (norm_nonneg _) ((abs_nonneg _).trans hM))
    (mul_le_mul_of_nonneg_right ((abs_sub_comm χ' χ).le.trans hD) (norm_nonneg _))

end YangMills.Construction.CellBumps
end
