import YangMills.Minimizers.Chains.CriticalChainsOfTurnedTops
import YangMills.Polymers.Chains.SeminormsOfCoordinates
import YangMills.Polymers.Contours.ContoursFromBases
import YangMills.Polymers.Defects.DistancesBlocksAndLumpsProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open BlockAverages
variable {F : BlockFrame}
abbrev allSites (F : BlockFrame) (j : ℕ) : Finset (F.Site j) := sitesOfCells (finiteCells F) j
namespace FlatChainEnergy
theorem sum_over_blocks {j j' : ℕ} {M : ℕ} (hM : Odd M) (hper : ∀ i, F.period j i = M * F.period j' i) (S : Finset
    (F.Site j)) (S' : Finset (F.Site j')) (hS : ∀ x, x ∈ S) (hS' : ∀ y, y ∈ S') (g : F.Site j → ℝ) : ∑ y ∈ S', ∑ h ∈
    centredCube M, g (siteOfCoords j (fun i => (M : ℤ) * siteCoords y i) + siteOfCoords j h) = ∑ x ∈ S, g x := by
  rw [← Finset.sum_product']
  have hp (i) : (F.period j i : ℤ) = (F.period j' i : ℤ) * M := by rw [hper, Nat.cast_mul, mul_comm]
  refine Finset.sum_nbij (fun p => siteOfCoords j (fun i => (M : ℤ) * siteCoords p.1 i) + siteOfCoords j p.2)
    (fun _ _ => hS _) ?_ ?_ (fun _ _ => rfl)
  · intro p hp₁ p' hp₂ he
    obtain ⟨e₁, e₂⟩ := centeredSite_injective hM.pos hp (y := p.1) (y' := p'.1)
      (Finset.mem_product.1 hp₁).2 (Finset.mem_product.1 hp₂).2 he
    exact Prod.ext e₁ e₂
  · intro x _; obtain ⟨r, hr, he⟩ := centeredSite_remainder hM hp x
    exact ⟨(_, r), Finset.mem_product.2 ⟨hS' _, hr⟩, he.symm⟩
theorem mem_sitesOfCells_finite (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {j : ℕ} (x : F.Site j) :
    x ∈ sitesOfCells (finiteCells F) j :=
  BlockAverages.mem_sitesOfCells_of_all_cells hL (ColdStepAtMirrorFrames.mem_finiteCells_of_pos_extent hs) x
theorem sum_translate (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {j : ℕ} (u : F.Site j) (g : F.Site j → ℝ) :
    ∑ x ∈ sitesOfCells (finiteCells F) j, g (x + u) = ∑ x ∈ sitesOfCells (finiteCells F) j, g x :=
  Finset.sum_nbij' (fun x => x + u) (fun x => x - u) (fun _ _ => mem_sitesOfCells_finite hL hs _)
    (fun _ _ => mem_sitesOfCells_finite hL hs _) (fun x _ => by simp) (fun x _ => by simp) (fun _ _ => rfl)
theorem sq_sum_sum_le_card_mul {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) ^ 2 ≤ (s.card * t.card : ℝ) * ∑ a ∈ s, ∑ b ∈ t, f a b ^ 2 := by
  simp only [← Finset.sum_product']
  simpa [Finset.card_product] using sq_sum_le_card_mul_sum_sq (s := s ×ˢ t) (f := fun p : α × β => f p.1 p.2)
theorem sum_sq_columns_le {α β : Type*} (rows : Finset α) (cols : Finset β) (f : β → α → ℝ) (Q : ℝ)
    (h : ∀ i ∈ cols, ∑ x ∈ rows, f i x ^ 2 ≤ Q) : ∑ x ∈ rows, (∑ i ∈ cols, f i x) ^ 2 ≤ (cols.card : ℝ) ^ 2 * Q := by
  refine le_trans (Finset.sum_le_sum fun x _ => sq_sum_le_card_mul_sum_sq) ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq (cols.card : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul cols _ Q h
theorem unitStep_eq (j : ℕ) (i : Fin 4) : (unitStep j i : F.Site j) = siteOfCoords j (Pi.single i 1) := rfl
theorem lineAverage_gradient {j : ℕ} (hj : j < F.top) (ψ : F.Site j → ℝ)
    (y : F.Site (j + 1)) (i : Fin 4) : lineAverage (fun x k => ψ (x + unitStep j k) - ψ x) y i =
      blockAverage ψ (y + unitStep (j + 1) i) - blockAverage ψ y := by
  simpa [addGradient, lineAverage] using lineAverage_addGradient hj (0 : LevelForm F j) ψ y i

def iteratedBlockAverage (ψ : F.Site 0 → ℝ) : (j : ℕ) → F.Site j → ℝ
  | 0 => ψ
  | j + 1 => blockAverage (iteratedBlockAverage ψ j)
private theorem iteratedBlockAverage_coords (ψ : F.Site 0 → ℝ) (j : ℕ) (hj : j ≤ F.top)
    (v : Fin 4 → ℤ) : iteratedBlockAverage ψ j (siteOfCoords j v) =
      GeneratorMeans.iteratedBlockAverage F.blockSide (fun z => ψ (siteOfCoords 0 z)) j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    simp only [iteratedBlockAverage, GeneratorMeans.iteratedBlockAverage, blockAverage,
      GeneratorMeans.blockAverage, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun h _ => ?_
    rw [BlockLines.refineSite_siteOfCoords hj, BlockLines.siteOfCoords_add_fun]; exact ih (by omega) _
theorem iteratedBlockAverage_top (hL : Odd F.blockSide) (ψ : F.Site 0 → ℝ) (z : F.Cell) :
    iteratedBlockAverage ψ F.top z = cellAverage ψ z := by
  have he := iteratedBlockAverage_coords ψ F.top le_rfl (siteCoords z)
  rw [BlockAverages.siteOfCoords_siteCoords] at he
  rw [he, GeneratorMeans.iteratedBlockAverage_eq hL, smul_eq_mul]
  unfold cellAverage cellCentre; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_; simp only [BlockLines.siteOfCoords_add_fun, Nat.sub_zero]
  unfold GeneratorMeans.blockSite; rw [Nat.cast_pow]
end FlatChainEnergy
alias siteOfCoords_add := _root_.YangMills.Construction.GaugeFixing.siteOfCoords_add
alias siteOfCoords_zero := GaugeFixing.siteOfCoords_zero
theorem mem_centredCube_iff {M k : ℕ} (hM : M = 2 * k + 1) (h : Fin 4 → ℤ) :
    h ∈ centredCube M ↔ ∀ i, - (k : ℤ) ≤ h i ∧ h i ≤ k := by
  rw [LumpContours.CutAction.mem_centredCube, BlockAverages.centredCube_halfWidth k hM]
alias mem_allSites := mem_sitesOfCells_finiteCells
def axisOffset (j : ℕ) (i : Fin 4) (m : ℤ) : F.Site j := siteOfCoords j (Pi.single i m)
theorem axisOffset_add (j : ℕ) (i : Fin 4) (m m' : ℤ) :
    (axisOffset j i (m + m') : F.Site j) = axisOffset j i m + axisOffset j i m' := by
  unfold axisOffset; rw [← siteOfCoords_add, Pi.single_add]
theorem axisOffset_zero (j : ℕ) (i : Fin 4) : (axisOffset j i 0 : F.Site j) = 0 := by
  rw [axisOffset, Pi.single_zero, siteOfCoords_zero]
theorem axisOffset_one (j : ℕ) (i : Fin 4) : (axisOffset j i 1 : F.Site j) = unitStep j i := rfl
theorem axisOffset_succ (j : ℕ) (i : Fin 4) (m : ℕ) :
    (axisOffset j i ((m + 1 : ℕ) : ℤ) : F.Site j) = axisOffset j i (m : ℤ) + unitStep j i := by
  rw [← axisOffset_one, ← axisOffset_add]; push_cast; rfl
def weightedNormSq {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) : ℝ :=
  ∑ x ∈ allSites F j, ∑ i : Fin 4, (u x * B x i) ^ 2
def weightedCurlNormSq {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) : ℝ :=
  ∑ x ∈ allSites F j, ∑ e ∈ orientedPlanes, (u x * plaquetteCurl B x e.1 e.2) ^ 2
theorem weightedNormSq_nonneg {j : ℕ} (u : F.Site j → ℝ) (B : LevelForm F j) : 0 ≤ weightedNormSq u B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem plaquetteCurl_swap {j : ℕ} (B : LevelForm F j) (x : F.Site j) (k l : Fin 4) :
    plaquetteCurl B x k l = - plaquetteCurl B x l k := by unfold plaquetteCurl; ring
theorem sq_plaquetteCurl_le_sum {j : ℕ} (B : LevelForm F j) (x : F.Site j) (c : ℝ) (k l : Fin 4) :
    (c * plaquetteCurl B x k l) ^ 2 ≤ ∑ e ∈ orientedPlanes, (c * plaquetteCurl B x e.1 e.2) ^ 2 := by
  have key (k l : Fin 4) (h : k < l) :
      (c * plaquetteCurl B x k l) ^ 2 ≤ ∑ e ∈ orientedPlanes, (c * plaquetteCurl B x e.1 e.2) ^ 2 := by
    have hm : (k, l) ∈ orientedPlanes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact Finset.single_le_sum (s := orientedPlanes) (a := (k, l)) (f := fun e : Fin 4 × Fin 4 =>
      (c * plaquetteCurl B x e.1 e.2) ^ 2) (fun e _ => sq_nonneg (c * plaquetteCurl B x e.1 e.2)) hm
  rcases lt_trichotomy k l with h | h | h
  · exact key k l h
  · subst l
    rw [CharZero.eq_neg_self_iff.mp (plaquetteCurl_swap B x k k), mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [plaquetteCurl_swap B x k l, mul_neg, neg_sq]; exact key l k h
theorem mul_single (i : Fin 4) (c m : ℤ) : (fun k => c * (Pi.single i m : Fin 4 → ℤ) k) = Pi.single i (c * m) := by
  simpa only [Pi.smul_def, smul_eq_mul] using (Pi.single_smul' i c m).symm
def latticeGradient {j : ℕ} (φ : F.Site j → ℝ) : LevelForm F j := fun x i => φ (x + unitStep j i) - φ x
def lineSum {j : ℕ} (Z : LevelForm F j) (x : F.Site j) (i : Fin 4) (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range m, Z (x + axisOffset j i (l : ℤ)) i
theorem lineAverage_eq_lineSum {j : ℕ} (B : LevelForm F j) (y : F.Site (j + 1)) (i : Fin 4) :
    lineAverage B y i = (1 / (F.blockSide : ℝ) ^ 4) *
      ∑ h ∈ centredCube F.blockSide, lineSum B (BlockAverages.refineSite y + siteOfCoords j h) i F.blockSide := rfl
theorem lineAverage_latticeGradient {j : ℕ} (hj : j + 1 ≤ F.top) (φ : F.Site j → ℝ) :
    lineAverage (latticeGradient φ) = latticeGradient (blockAverage φ) := funext fun y => funext fun i =>
  FlatChainEnergy.lineAverage_gradient (Nat.lt_of_succ_le hj) φ y i
theorem lineAverage_sub {j : ℕ} (B D : LevelForm F j) :
    lineAverage (B - D) = lineAverage B - lineAverage D := funext fun y => funext fun i => by
  simp only [lineAverage, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
/-- A block average of a sum of translates. Each translate sees each fine
site once, so the same estimate works for lines and for plaquettes. -/
theorem weighted_block_sum_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i)
    {j : ℕ} (hj : j + 1 ≤ F.top) {ι : Type} (I : Finset ι) (d : ι → F.Site j)
    (u : F.Site (j + 1) → ℝ) (v g : F.Site j → ℝ) (hw : ∀ y, ∀ h ∈ centredCube F.blockSide, ∀ i ∈ I,
      u y ^ 2 ≤ v (BlockAverages.refineSite y + siteOfCoords j h + d i) ^ 2) :
    ∑ y ∈ allSites F (j + 1), (u y * ((1 / (F.blockSide : ℝ) ^ 4) *
      ∑ h ∈ centredCube F.blockSide, ∑ i ∈ I, g (BlockAverages.refineSite y + siteOfCoords j h + d i))) ^ 2 ≤
      ((I.card : ℝ) ^ 2 / (F.blockSide : ℝ) ^ 4) * ∑ x ∈ allSites F j, (v x * g x) ^ 2 := by
  let site (y : F.Site (j + 1)) (h : Fin 4 → ℤ) (i : ι) := BlockAverages.refineSite y + siteOfCoords j h + d i
  let G (x : F.Site j) := (v x * g x) ^ 2
  have count (i) : ∑ y ∈ allSites F (j + 1), ∑ h ∈ centredCube F.blockSide, G (site y h i) = ∑ x ∈ allSites F j, G x :=
    (FlatChainEnergy.sum_over_blocks hL (LumpContours.BlockLevels.period_succ j (Nat.lt_of_succ_le hj))
      (allSites F j) (allSites F (j + 1)) (FlatChainEnergy.mem_sitesOfCells_finite hL hs) (FlatChainEnergy.mem_sitesOfCells_finite hL hs)
      (fun x => G (x + d i))).trans (FlatChainEnergy.sum_translate hL hs _ G)
  let C := (1 / (F.blockSide : ℝ) ^ 4) ^ 2 * (((centredCube F.blockSide).card : ℝ) * I.card)
  refine le_trans (b := ∑ y ∈ allSites F (j + 1), C * ∑ i ∈ I,
    ∑ h ∈ centredCube F.blockSide, G (site y h i)) (Finset.sum_le_sum fun y _ => ?_) ?_
  · let a (h : Fin 4 → ℤ) (i : ι) := u y * g (site y h i)
    rw [mul_left_comm, mul_pow, Finset.sum_comm (s := I)]
    simp only [Finset.mul_sum (centredCube F.blockSide) _ (u y), Finset.mul_sum I _ (u y)]
    unfold C; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((FlatChainEnergy.sq_sum_sum_le_card_mul _ _ a).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh =>
        Finset.sum_le_sum fun i hi => ?_) (by positivity))) (sq_nonneg _)
    simp only [a, G, mul_pow]; exact mul_le_mul_of_nonneg_right (hw y h hh i hi) (sq_nonneg _)
  · rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [count, Finset.sum_const, nsmul_eq_mul, C, LatticePaths.card_centredCube hL]
    have hne : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
    push_cast; exact le_of_eq (by unfold G; field_simp)
theorem weightedNormSq_lineAverage_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {j : ℕ}
    (hj : j + 1 ≤ F.top) (u : F.Site (j + 1) → ℝ) (v : F.Site j → ℝ) (B : LevelForm F j)
    (hw : ∀ i y, ∀ h ∈ centredCube F.blockSide, ∀ l ∈ Finset.range F.blockSide,
      u y ^ 2 ≤ v (BlockAverages.refineSite y + siteOfCoords j h + axisOffset j i (l : ℤ)) ^ 2) :
    weightedNormSq u (lineAverage B) ≤ 1 / (F.blockSide : ℝ) ^ 2 * weightedNormSq v B := by
  unfold weightedNormSq; rw [Finset.sum_comm, Finset.sum_comm (s := allSites F j), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := weighted_block_sum_le hL hs hj (Finset.range F.blockSide)
    (fun l => axisOffset j i (l : ℤ)) u v (fun x => B x i) (hw i)
  have hne : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  rwa [Finset.card_range, show (F.blockSide : ℝ) ^ 2 / (F.blockSide : ℝ) ^ 4 =
    1 / (F.blockSide : ℝ) ^ 2 by field_simp] at h
private theorem telescope_axis {j : ℕ} (f : F.Site j → ℝ) (p : F.Site j) (k : Fin 4) (n : ℕ) :
    ∑ m ∈ Finset.range n, (f (p + axisOffset j k (m : ℤ) + unitStep j k) - f (p + axisOffset j k (m : ℤ))) =
      f (p + axisOffset j k (n : ℤ)) - f p := by
  have h := Finset.sum_range_sub (fun m : ℕ => f (p + axisOffset j k (m : ℤ))) n
  simp only [axisOffset_succ, Nat.cast_zero, axisOffset_zero] at h
  rw [add_zero] at h; refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) h
  rw [add_assoc]
theorem sub_lineSum_eq_sum_plaquetteCurl {j : ℕ} (Z : LevelForm F j) (x : F.Site j) (i k : Fin 4) (m : ℕ) :
    Z (x + axisOffset j i (m : ℤ)) k - Z x k - (lineSum Z (x + unitStep j k) i m - lineSum Z x i m) =
      ∑ l ∈ Finset.range m, plaquetteCurl Z (x + axisOffset j i (l : ℤ)) i k := by
  rw [← telescope_axis (fun y => Z y k) x i m, lineSum, lineSum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_right_comm x (unitStep j k), plaquetteCurl]; ring
theorem sum_plaquetteCurl_square {j : ℕ} (B : LevelForm F j) (p : F.Site j)
    (k l : Fin 4) (M n : ℕ) : ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range M,
    plaquetteCurl B (p + axisOffset j k (m : ℤ) + axisOffset j l (m' : ℤ)) k l = lineSum B p k n +
    lineSum B (p + axisOffset j k (n : ℤ)) l M - lineSum B (p + axisOffset j l (M : ℤ)) k n - lineSum B p l M := by
  rw [add_sub_right_comm, add_sub_assoc, ← telescope_axis (fun x => lineSum B x l M) p k n, lineSum, lineSum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_; rw [add_right_comm p (axisOffset j l (M : ℤ))]
  simp only [plaquetteCurl_swap B _ k l, Finset.sum_neg_distrib, ← sub_lineSum_eq_sum_plaquetteCurl]; ring
theorem plaquetteCurl_lineAverage {j : ℕ} (hj : j + 1 ≤ F.top) (B : LevelForm F j) (y : F.Site (j + 1))
    (k l : Fin 4) : plaquetteCurl (lineAverage B) y k l = (1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈
    centredCube F.blockSide, ∑ m ∈ Finset.range F.blockSide, ∑ m' ∈ Finset.range F.blockSide, plaquetteCurl B
    (BlockAverages.refineSite y + siteOfCoords j h + axisOffset j k (m : ℤ) + axisOffset j l (m' : ℤ)) k l := by
  have move (i : Fin 4) (h : Fin 4 → ℤ) : BlockAverages.refineSite (y + unitStep (j + 1) i) + siteOfCoords j h =
        BlockAverages.refineSite y + siteOfCoords j h + axisOffset j i (F.blockSide : ℤ) := by
    rw [unitStep, BlockAverages.refineSite_add _ hj, mul_single, mul_one]; exact add_right_comm _ _ _
  rw [plaquetteCurl]
  simp only [lineAverage_eq_lineSum, move, sum_plaquetteCurl_square, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_add, mul_sub]
theorem weightedCurlNormSq_lineAverage_le (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {j : ℕ}
    (hj : j + 1 ≤ F.top) (u : F.Site (j + 1) → ℝ) (v : F.Site j → ℝ) (B : LevelForm F j) (hw : ∀ k l y,
    ∀ h ∈ centredCube F.blockSide, ∀ m ∈ Finset.range F.blockSide, ∀ m' ∈ Finset.range F.blockSide, u y ^ 2 ≤
    v (BlockAverages.refineSite y + siteOfCoords j h + axisOffset j k (m : ℤ) + axisOffset j l (m' : ℤ)) ^ 2) :
    weightedCurlNormSq u (lineAverage B) ≤ weightedCurlNormSq v B := by
  unfold weightedCurlNormSq; rw [Finset.sum_comm, Finset.sum_comm (s := allSites F j)]
  refine Finset.sum_le_sum fun e _ => ?_
  let I := Finset.range F.blockSide ×ˢ Finset.range F.blockSide
  have h := weighted_block_sum_le hL hs hj I (fun p => axisOffset j e.1 (p.1 : ℤ) + axisOffset j e.2 (p.2 : ℤ))
    u v (fun x => plaquetteCurl B x e.1 e.2) (fun y h hh p hp => by
      obtain ⟨hm, hm'⟩ := Finset.mem_product.mp hp; rw [← add_assoc]
      exact hw e.1 e.2 y h hh p.1 hm p.2 hm')
  have hne : (F.blockSide : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  have hI : (I.card : ℝ) ^ 2 = (F.blockSide : ℝ) ^ 4 := by simp [I] <;> ring
  rw [hI, div_self (by positivity), one_mul] at h
  simpa only [plaquetteCurl_lineAverage hj, I, Finset.sum_product, add_assoc] using h
theorem exists_read_offset (hL : Odd F.blockSide) {j : ℕ} (y : F.Site (j + 1)) (k l : Fin 4) (h : Fin 4 → ℤ)
    (hh : h ∈ centredCube F.blockSide) (m m' : ℕ) (hm : m ∈ Finset.range F.blockSide)
    (hm' : m' ∈ Finset.range F.blockSide) :
    ∃ v : Fin 4 → ℤ, BlockAverages.refineSite y + siteOfCoords j h + axisOffset j k (m : ℤ) + axisOffset j l (m' : ℤ) =
        BlockAverages.refineSite y + siteOfCoords j v ∧
      ∀ i, |v i| ≤ 3 * (F.blockSide : ℤ) := by
  obtain ⟨a, ha⟩ := id hL
  have hb := (mem_centredCube_iff ha h).1 hh
  have h1 := Finset.mem_range.1 hm; have h2 := Finset.mem_range.1 hm'
  refine ⟨h + Pi.single k (m : ℤ) + Pi.single l (m' : ℤ), ?_, fun i => ?_⟩
  · unfold axisOffset; rw [siteOfCoords_add, siteOfCoords_add]; abel
  · have q := hb i; simp only [Pi.add_apply, Pi.single_apply, abs_le]
    split_ifs <;> omega

theorem plaquetteCurl_latticeGradient {j : ℕ} (φ : F.Site j → ℝ) (x : F.Site j) (k l : Fin 4) :
    plaquetteCurl (latticeGradient φ) x k l = 0 := by
  unfold plaquetteCurl latticeGradient; rw [add_right_comm x (unitStep j l)]; ring
theorem plaquetteCurl_sub {j : ℕ} (B D : LevelForm F j) (x : F.Site j) (k l : Fin 4) :
    plaquetteCurl (B - D) x k l = plaquetteCurl B x k l - plaquetteCurl D x k l := by
  simp only [plaquetteCurl, Pi.sub_apply]; ring
def polarBelowTop (a : ℝ) (X Y : FormChain F) : ℝ :=
  (∑ x ∈ allSites F 0, ∑ e ∈ orientedPlanes, plaquetteCurl (X 0) x e.1 e.2 * plaquetteCurl (Y 0) x e.1 e.2) +
    a * ∑ j ∈ Finset.range F.depth, ∑ y ∈ allSites F (j + 1), ∑ i : Fin 4, chainMisfit X j y i * chainMisfit Y j y i
theorem IsFlatChain.polarBelowTop_add_eq_zero {a : ℝ} {c : F.Site F.top × Fin 4} {B : FormChain F}
    (hB : IsFlatChain a c B) (C : FormChain F) :
    polarBelowTop a B C + a * ∑ y ∈ allSites F F.top, ∑ i : Fin 4, chainMisfit B F.depth y i * lineAverage (C F.depth) y i = 0 := by
  set D : FormChain F := fun j => if j = F.top then 0 else C j with hD
  have hDtop : D F.top = 0 := if_pos rfl
  have hD0 : D 0 = C 0 := if_neg (by unfold BlockFrame.top; omega)
  have h := hB.stationary D hDtop; unfold chainEnergyPolar at h
  rw [hD0] at h
  have hlow (j) (hj : j ∈ Finset.range F.depth) :
      ∑ y ∈ allSites F (j + 1), ∑ i : Fin 4, chainMisfit B j y i * chainMisfit D j y i =
      ∑ y ∈ allSites F (j + 1), ∑ i : Fin 4, chainMisfit B j y i * chainMisfit C j y i := by
    have hj' := Finset.mem_range.mp hj
    have h1 : D j = C j := if_neg (by unfold BlockFrame.top; omega)
    have h2 : D (j + 1) = C (j + 1) := if_neg (by unfold BlockFrame.top; omega)
    simp only [chainMisfit, h1, h2]
  have hhigh : chainMisfit D F.depth = lineAverage (C F.depth) := by
    have h1 : D F.depth = C F.depth := if_neg (by unfold BlockFrame.top; omega)
    funext y i
    simp only [chainMisfit, h1, show D (F.depth + 1) = 0 from hDtop, Pi.zero_apply, sub_zero]
  unfold allSites at hlow
  rw [show F.top = F.depth + 1 from rfl, Finset.sum_range_succ, Finset.sum_congr rfl hlow, hhigh,
    mul_add, ← add_assoc] at h
  exact h
end
end YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion
open BlockAverages GaugeMap Filter
namespace ScalarSlice
variable {F : BlockFrame}
private abbrev trivialChain (F : BlockFrame) : F.FieldChain := fun _ _ _ => 1

private theorem cold {s : ℝ} (hs : 0 < s) : IsCold (finiteCells F) F.top s (trivialChain F F.top) := by
  intro p _; simpa [plaquetteDefect, plaquetteHolonomy, trivialChain, ChartOverTop.pathHolonomy_one] using hs

private theorem lead (S : Finset F.Cell) (x : F.Site 0) (y : F.Cell) :
    leadingFrame S (trivialChain F F.top) x y = Real.sqrt (cellPartition S x y) • (1 : ℍ[ℝ]) := by
  have hi (n : ℕ) (z : F.Cell) : frameIterate S (trivialChain F F.top) x n z = 1 := by
    induction n generalizing z with
    | zero => simp [frameIterate, cellParallelTransport, ChartOverTop.pathHolonomy_one]
    | succ n ih =>
      simp only [frameIterate, frameAverage, cellParallelTransport, ChartOverTop.pathHolonomy_one,
        Submonoid.coe_one, one_mul] at ih ⊢
      simp only [ih, one_mul]; abel
  have he : Filter.limUnder Filter.atTop (fun n => frameIterate S (trivialChain F F.top) x n y) = 1 := by
    simp only [hi]; exact Filter.Tendsto.limUnder_eq tendsto_const_nhds
  rw [leadingFrame, he, mul_one]
  ext <;> simp

private theorem polar (S : Finset F.Cell) (x y : F.Site 0) : polarUnit (quaternionPairing S
    (leadingFrame S (trivialChain F F.top) x) (leadingFrame S (trivialChain F F.top) y)) = 1 := by
  let c := ∑ i ∈ S, Real.sqrt (cellPartition S x i) * Real.sqrt (cellPartition S y i)
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => by positivity
  have e : quaternionPairing S (leadingFrame S (trivialChain F F.top) x)
      (leadingFrame S (trivialChain F F.top) y) = c • (1 : ℍ[ℝ]) := by
    unfold c; rw [quaternionPairing, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lead, lead, quaternion_star_real_smul, star_one, smul_mul_assoc, one_mul, smul_smul]
  rw [e]; rcases hc.eq_or_lt with hc | hc
  · simp [← hc, polarUnit]
  · rw [show c • (1 : ℍ[ℝ]) = (c : ℍ[ℝ]) by ext <;> simp]
    exact polarUnit_coe hc

private theorem reference (S : Finset F.Cell) :
    referenceFieldChain S (trivialChain F F.top) = trivialChain F := funext fun j => by
  by_cases h : j = F.top
  · subst j; simp [referenceFieldChain]
  · rw [referenceFieldChain, Function.update_of_ne h]; exact funext fun x => funext fun i => polar S _ _

private theorem mean_free {S : Finset F.Cell} {ξ : F.Site 0 → ℍ[ℝ]}
    (hL : Odd F.blockSide) (hreg : IsOrthantRegular S 1024) (hm : CellMeanFree S (trivialChain F F.top) ξ)
    (ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ) (z : F.Cell) (hz : z ∈ S) : cellAverage (fun x => ℓ (ξ x)) z = 0 := by
  have htr (x : F.Site 0) :
      transportVector S (trivialChain F F.top) z x = leadingFrame S (trivialChain F F.top) x := funext fun y => by
    rw [lead]; simp [transportVector, cellTransport, ChartOverTop.pathHolonomy_one]
  have hfr (x) : frameChange S (trivialChain F F.top) z x = 1 := by rw [frameChange, htr, polar]
  have h := hm z hz
  simp only [frameCellMean, hfr, inv_one, BlockAverages.adjointAction, Submonoid.coe_one, one_mul, mul_one] at h
  rw [PatchPotentials.sum_cellOffsets_patchSite hL (closedOrthant_spec hreg (by norm_num) z).1 ξ] at h
  simpa [cellAverage, cellSideLength, map_sum] using (congrArg ℓ h)

private theorem parallel_project (ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ) {j : ℕ} (u : F.Site j → Fin 4 → ℍ[ℝ]) (x : F.Site (j + 1))
    (i : Fin 4) : ℓ (parallelAverage (trivialChain F j) u (x, i)) = lineAverage (fun y k => ℓ (u y k)) x i := by
  have step (r : ℕ) : (r : ℤ) • (unitStep j i : F.Site j) = siteOfCoords j (Pi.single i (r : ℤ)) := by
    rw [unitStep, ← LocalQuarticNorms.siteOfCoords_zsmul, ← Pi.single_smul', smul_eq_mul, mul_one]
  have card : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by simp [Fintype.card_perm, Nat.factorial]
  simp only [parallelAverage, ChartOverTop.pathHolonomy_one, BlockAverages.adjointAction, inv_one, Submonoid.coe_one,
    one_mul, mul_one, step, map_smul, smul_eq_mul, map_sum, Finset.sum_const, Finset.card_univ, card, lineAverage]
  simp only [map_nsmul, map_sum]; simp only [nsmul_eq_mul, ← Finset.mul_sum]
  push_cast; ring

private theorem curl_eq {B : LevelForm F 0} {u : F.Site 0 → Fin 4 → imaginaryQuaternions}
    {ξ : F.Site 0 → ℍ[ℝ]} {q : ℍ[ℝ]} (hu : ∀ x i, (u x i : ℍ[ℝ]) = B x i • q + (ξ x - ξ (x + unitStep 0 i)))
    (x : F.Site 0) (i j : Fin 4) : linearizedCurl (trivialChain F 0) u (x, i, j) = plaquetteCurl B x i j • q := by
  simp only [linearizedCurl, trivialChain, hu, BlockAverages.adjointAction, inv_one, one_mul, Submonoid.coe_one, mul_one,
    plaquetteCurl, sub_smul, add_smul]
  rw [add_right_comm x (unitStep 0 i) (unitStep 0 j)]; abel

private theorem linear_part_eq {B : FormChain F} {U : ChainChart F} {ξ : F.Site 0 → ℍ[ℝ]} {q : ℍ[ℝ]}
    (hL : Odd F.blockSide) (hu : ∀ x i, (U.fine x i : ℍ[ℝ]) = B 0 x i • q + (ξ x - ξ (x + unitStep 0 i)))
    (hc : ∀ j x i, (U.coarse j x i : ℍ[ℝ]) = -chainMisfit B j x i • q)
    (hξ : ∀ ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ, ∀ z, cellAverage (fun x => ℓ (ξ x)) z = 0) (y : F.Cell) (i : Fin 4) :
    linearPart (trivialChain F) U F.top y i = (chainMisfit B F.depth y i + B F.top y i) • q := by
  suffices h : ∀ ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ,
      ℓ (linearPart (trivialChain F) U F.top y i) = ℓ ((chainMisfit B F.depth y i + B F.top y i) • q) by
    exact ext_inner_left ℝ fun x => h (innerSL ℝ x).toLinearMap
  intro ℓ; let ψ := fun x => ℓ (ξ x)
  have hstep (j : ℕ) (hj : j < F.top) (x : F.Site j) (k : Fin 4) :
      ℓ (linearPart (trivialChain F) U j x k) = B j x k * ℓ q -
          (FlatChainEnergy.iteratedBlockAverage ψ j (x + unitStep j k) - FlatChainEnergy.iteratedBlockAverage ψ j x) := by
    induction j with
    | zero =>
      change ℓ (U.fine x k : ℍ[ℝ]) = B 0 x k * ℓ q - (ψ (x + unitStep 0 k) - ψ x)
      rw [hu, map_add, map_smul, map_sub, smul_eq_mul]; unfold ψ; ring
    | succ j ih =>
      simp only [linearPart, if_pos hj, hc, map_add, map_smul, smul_eq_mul, parallel_project,
        FlatChainEnergy.iteratedBlockAverage]
      rw [← FlatChainEnergy.lineAverage_gradient (Nat.lt_of_succ_lt hj)]
      simp only [chainMisfit, lineAverage, ih (Nat.lt_of_succ_lt hj), Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
  have hd : F.depth < F.top := Nat.lt_succ_self _
  have he (x : F.Cell) : FlatChainEnergy.iteratedBlockAverage ψ F.top x = 0 := by
    simpa only [FlatChainEnergy.iteratedBlockAverage_top hL] using hξ ℓ x
  have hz := FlatChainEnergy.lineAverage_gradient hd (FlatChainEnergy.iteratedBlockAverage ψ F.depth) y i
  change _ = FlatChainEnergy.iteratedBlockAverage ψ F.top _ - FlatChainEnergy.iteratedBlockAverage ψ F.top _ at hz
  rw [he, he, sub_zero] at hz; change ℓ (linearPart (trivialChain F) U (F.depth + 1) y i) = _
  simp only [linearPart, if_neg (show ¬ F.depth + 1 < F.top from lt_irrefl _), add_zero, parallel_project,
    map_smul, smul_eq_mul, chainMisfit, sub_add_cancel]
  simp only [lineAverage, hstep _ hd, Finset.sum_sub_distrib, ← Finset.sum_mul] at hz ⊢; linear_combination -hz

private theorem plaquettes (hs : ∀ i, 0 < F.extent i) :
    plaquettesOver (finiteCells F) (finiteCells F) 0 = innerPlaquettes (finiteCells F) 0 := by
  exact Finset.filter_true_of_mem fun p _ => mem_finiteCells_of_pos_extent hs _
private theorem bonds (hs : ∀ i, 0 < F.extent i) (j : ℕ) :
    bondsOver (finiteCells F) (finiteCells F) j = innerBonds (finiteCells F) j := by
  exact Finset.filter_true_of_mem fun b _ => mem_finiteCells_of_pos_extent hs _
theorem at_source (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (c : F.Cell × Fin 4) (f : LevelForm F F.top) :
    (∑ x ∈ sitesOfCells (finiteCells F) F.top, ∑ i, topBondIndicator c x i * f x i) = f c.1 c.2 := by
  obtain ⟨c, k⟩ := c
  simp [topBondIndicator, mem_sitesOfCells_finiteCells hL hs (le_refl F.top) c, Prod.mk.injEq, ite_mul, ite_and]
private theorem force {B : FormChain F} {U : ChainChart F} {q : ℍ[ℝ]} {c : F.Cell × Fin 4}
    {a : ℝ} (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (hb : IsFlatChain a c B)
    (hcurl : ∀ x i j, linearizedCurl (trivialChain F 0) U.fine (x,i,j) = plaquetteCurl (B 0) x i j • q)
    (hc : ∀ j x i, (U.coarse j x i : ℍ[ℝ]) = -chainMisfit B j x i • q)
    (ht : ∀ x i, linearPart (trivialChain F) U F.top x i =
      (chainMisfit B F.depth x i + B F.top x i) • q) (A : ChainChart F) :
    principalHessian a (finiteCells F) (trivialChain F) U A =
      a * inner ℝ q (linearPart (trivialChain F) A F.top c.1 c.2) := by
  let ℓ := (innerSL ℝ q).toLinearMap
  let D : FormChain F := fun j x i => ℓ (linearPart (trivialChain F) A j x i)
  have hd0 (x i j) : ℓ (linearizedCurl (trivialChain F 0) A.fine (x,i,j)) = plaquetteCurl (D 0) x i j := by
    simp [linearizedCurl, BlockAverages.adjointAction, trivialChain, plaquetteCurl, D, BlockFrame.top, linearPart]
  have hDm (j) (hj : j < F.depth) (x i) : chainMisfit D j x i = -ℓ (A.coarse j x i) := by
    simp only [chainMisfit, D, linearPart, if_pos (Nat.succ_lt_succ hj), map_add, parallel_project, sub_add_cancel_left]
  have hDt (x i) : lineAverage (D F.depth) x i = ℓ (linearPart (trivialChain F) A F.top x i) := by
    change _ = ℓ (linearPart (trivialChain F) A (F.depth + 1) x i)
    simp only [D, linearPart, if_neg (show ¬ F.depth+1 < F.top from lt_irrefl _), add_zero, parallel_project]
  have h := hb.polarBelowTop_add_eq_zero D
  have hm (j) (hj : j ∈ Finset.range F.depth) : (∑ d ∈ bondsOver (finiteCells F) (finiteCells F) (j+1),
        inner ℝ (U.coarse j d.1 d.2 : ℍ[ℝ]) (A.coarse j d.1 d.2 : ℍ[ℝ])) =
      ∑ y ∈ sitesOfCells (finiteCells F) (j+1), ∑ i, chainMisfit B j y i * chainMisfit D j y i := by
    have hj' := Finset.mem_range.mp hj; rw [bonds hs, sum_innerBonds_finiteCells hL hs (Nat.succ_le_succ hj'.le)]
    simp only [hc, real_inner_smul_left, hDm j hj', neg_mul, mul_neg]; rfl
  unfold principalHessian
  rw [plaquettes hs, bonds hs, sum_innerPlaquettes_finiteCells hL hs (Nat.zero_le _),
    sum_innerBonds_finiteCells hL hs le_rfl, show F.top - 1 = F.depth from rfl,
    Finset.sum_congr rfl hm]
  have hT := at_source hL hs c (fun x i => ℓ (linearPart (trivialChain F) A F.top x i))
  have he (u v : ℍ[ℝ]) (r : ℝ) : inner ℝ (r • u) v = r * inner ℝ u v := real_inner_smul_left _ _ _
  have hq (v : ℍ[ℝ]) : inner ℝ q v = ℓ v := rfl
  simp only [hcurl, ht, he, hq, hd0, hb.top_eq, add_mul, Finset.sum_add_distrib, hT]
  simp only [polarBelowTop, allSites, hDt] at h; linear_combination h

open CoordinateSeminorms
private abbrev wgt (z : F.Cell) (δ : ℝ) := classWeight F (fun y => δ * cellSupDist y z) 0 0

private theorem top_decay (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) {K : ℝ} (hK : 0 < K)
    (htop : ∀ A : ChainChart F, ∀ b ∈ innerBonds (finiteCells F) F.top,
      ‖linearPart (trivialChain F) A F.top b.1 b.2‖ ≤ K *
        localNorm (finiteCells F) (trivialChain F) A (fun _ _ => 1) (enclosingCell b.1))
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (z : F.Cell) (A : ChainChart F) (x : F.Cell) (i : Fin 4) :
    wgt z δ F.top x * ‖linearPart (trivialChain F) A F.top x i‖ ≤
      K * Real.exp 3 * localNorm (finiteCells F) (trivialChain F) A (wgt z δ) x := by
  have h := htop A (x,i) (FrameTorusAction.mem_innerBonds_of_all_sites (mem_sitesOfCells_finiteCells hL hs le_rfl) _)
  rw [LumpContours.BlockLevels.enclosingCell_cell hL.pos] at h
  have hw : wgt z δ F.top x = Real.exp (δ * cellSupDist x z) := by
    simp [wgt, classWeight, LumpContours.BlockLevels.enclosingCell_cell hL.pos]
  have h0 : wgt z 0 = fun _ _ => 1 := by funext j y; simp [wgt, classWeight]
  have hs' := localNorm_exp_weight_le (S := finiteCells F) 0 δ (trivialChain F) A z x
  change localNorm _ _ _ (wgt z 0) x ≤ _ at hs'
  simp only [zero_sub, abs_neg, abs_of_nonneg hd, h0] at hs'; rw [hw]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hs' hK.le)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
    (Real.sqrt_nonneg _)) hK.le
private theorem sum_filter_le_weighted {j : ℕ} {β : Type*} {T : Finset β} (P : F.Site j → Prop) [DecidablePred P]
    {A : ℝ} (hA : 0 ≤ A) (u : F.Site j → ℝ) (hP : ∀ x, P x → 1 ≤ A * u x ^ 2) (g : F.Site j → β → ℝ) :
    ∑ x ∈ (sitesOfCells (finiteCells F) j).filter P, ∑ e ∈ T, g x e ^ 2 ≤ A * ∑ x ∈ sitesOfCells (finiteCells F) j, ∑ e ∈ T, (u x * g x e) ^ 2 := by
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _)
    fun _ _ _ => mul_nonneg hA (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun x hx => ?_; simp only [mul_pow, ← Finset.mul_sum, ← mul_assoc]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hP x (Finset.mem_filter.1 hx).2)

private theorem energy {B : FormChain F} {U : ChainChart F} {q : ℍ[ℝ]} {c : F.Cell × Fin 4}
    {a : ℝ} (ha : 1 ≤ a) (hL : Odd F.blockSide) (hs : ∀ i, 0 < F.extent i) (hb : IsFlatChain a c B)
    (hcurl : ∀ x i j, linearizedCurl (trivialChain F 0) U.fine (x,i,j) = plaquetteCurl (B 0) x i j • q)
    (hc : ∀ j x i, (U.coarse j x i : ℍ[ℝ]) = -chainMisfit B j x i • q)
    (ht : ∀ x i, linearPart (trivialChain F) U F.top x i = (chainMisfit B F.depth x i + B F.top x i) • q)
    (hq : ‖q‖ = 1) {δ K : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hK : 0 < K) (htop : ∀ A : ChainChart F, ∀ b ∈ innerBonds (finiteCells F) F.top,
      ‖linearPart (trivialChain F) A F.top b.1 b.2‖ ≤ K *
        localNorm (finiteCells F) (trivialChain F) A (fun _ _ => 1) (enclosingCell b.1))
    (z : F.Cell) {r : ℕ} (hr : r ≤ 24) :
    let N := weightedNorm (finiteCells F) (trivialChain F) U (wgt c.1 δ)
    rawChainEnergyOnCells a B (cellBall z r) ≤ Real.exp (48 - 2 * δ * cellSupDist z c.1) *
      (N ^ 2 + a * (N ^ 2 + (4 * (2 * (K * Real.exp 3) ^ 2) * N ^ 2 + 2))) := by
  intro N; let w := wgt c.1 δ; let S := finiteCells F
  let n := localNorm S (trivialChain F) U w
  have hn : (∑ x ∈ S, n x ^ 2) = N ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hN : localNormSq S S (trivialChain F) U w ≤ N ^ 2 := by
    unfold N; rw [weightedNorm_sq]
    exact (localNormSq_le_sum_singletons S S _ _ _).trans (Finset.sum_le_sum fun y hy =>
      localNormSq_mono_cells S (BlockWeights.singleton_subset_cellBall hy) _ _ _)
  have h0 := (ChartNorms.sum_curl_sq_le_localNormSq S S _ _ _).trans hN
  have h1 := (ChartNorms.sum_coarse_sq_le_localNormSq S S _ _ _).trans hN; unfold S at h0 h1
  rw [plaquettes hs, sum_innerPlaquettes_finiteCells hL hs (Nat.zero_le _)] at h0
  simp only [hcurl, norm_smul, hq, mul_one, Real.norm_eq_abs, mul_pow, sq_abs] at h0
  have hbase : ∑ x ∈ sitesOfCells S 0, ∑ e ∈ orientedPlanes,
      (w 0 x * plaquetteCurl (B 0) x e.1 e.2) ^ 2 ≤ N ^ 2 := by simpa only [mul_pow] using h0
  let T (j : ℕ) := ∑ x ∈ sitesOfCells S (j+1), ∑ i, (w (j+1) x * chainMisfit B j x i) ^ 2
  have hlow : ∑ j ∈ Finset.range F.depth, T j ≤ N ^ 2 := by
    change (∑ j ∈ Finset.range (F.top-1), T j) ≤ N ^ 2
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) h1
    rw [bonds hs, sum_innerBonds_finiteCells hL hs ((Finset.mem_range.mp hj).trans_le (Nat.sub_le _ _))]
    unfold T
    simp only [show ∀ y i, ‖U.coarse j y i‖ = |chainMisfit B j y i| from fun y i => by
      change ‖(U.coarse j y i : ℍ[ℝ])‖ = _
      rw [hc, norm_smul, hq, mul_one, Real.norm_eq_abs, abs_neg], mul_pow, sq_abs]
    exact le_rfl
  let C := 2 * (K * Real.exp 3) ^ 2
  have hlast (x : F.Cell) (i : Fin 4) : (w F.top x * chainMisfit B F.depth x i) ^ 2 ≤ C * n x ^ 2 +
        topBondIndicator c x i * (2 * w F.top x ^ 2) := by
    have h := top_decay hL hs hK htop hd.le hd' c.1 U x i
    rw [ht, hb.top_eq, norm_smul, hq, mul_one, Real.norm_eq_abs] at h
    have hw : 0 < w F.top x := by simp [w, wgt, classWeight, Real.exp_pos]
    have h2 := pow_le_pow_left₀ (mul_nonneg hw.le (abs_nonneg _)) h 2; rw [mul_pow, sq_abs, mul_pow] at h2
    change w F.top x ^ 2 * _ ≤ _ * n x ^ 2 at h2; unfold C
    by_cases hxi : (x,i) = c
    · simp only [topBondIndicator, if_pos hxi] at h2 ⊢
      nlinarith only [h2, sq_nonneg (w F.top x * (chainMisfit B F.depth x i + 2))]
    · simp only [topBondIndicator, if_neg hxi] at h2 ⊢
      nlinarith only [h2, sq_nonneg (w F.top x * chainMisfit B F.depth x i)]
  have hT : T F.depth ≤ 4 * C * N ^ 2 + 2 := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hlast x i).trans ?_
    simp only [Finset.sum_add_distrib]; rw [at_source hL hs c (fun x _ => 2 * w F.top x ^ 2)]
    have hw : w F.top c.1 = 1 := by
      simp [w, wgt, classWeight, LumpContours.BlockLevels.enclosingCell_cell hL.pos, BlockLines.cellSupDist_self]
    rw [hw, one_pow, mul_one]; refine add_le_add_left ?_ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    have hsum : (∑ x ∈ sitesOfCells S F.top, n x ^ 2) ≤ ∑ x ∈ S, n x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x _ => mem_finiteCells_of_pos_extent hs _) (fun _ _ _ => sq_nonneg _)
    rw [← hn]; simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * C by positivity)
  let L := Real.exp (48 - 2 * δ * cellSupDist z c.1)
  have hZ (j : ℕ) (x : F.Site j) (hx : enclosingCell x ∈ cellBall z r) : 1 ≤ L * w j x ^ 2 := by
    have hdist : (cellSupDist z c.1 : ℝ) ≤ 24 + (cellSupDist (enclosingCell x) c.1 : ℝ) := by
      exact_mod_cast (PatchLocality.cellSupDist_triangle z (enclosingCell x) c.1).trans
        (Nat.add_le_add_right (by rw [BlockLines.cellSupDist_comm]; exact (show cellSupDist (enclosingCell x) z ≤ r from hx).trans hr) _)
    simp only [L, w, wgt, classWeight, neg_zero, Real.rpow_zero, mul_one, sq, ← Real.exp_add]
    exact Real.one_le_exp (by nlinarith)
  have hL0 : 0 ≤ L := (Real.exp_pos _).le; have ha0 : 0 ≤ a := by linarith
  unfold rawChainEnergyOnCells; change _ ≤ L * _; rw [mul_add L, mul_left_comm L a]
  refine add_le_add ((sum_filter_le_weighted _ hL0 (w 0) (hZ 0)
    (fun x (e : Fin 4 × Fin 4) => plaquetteCurl (B 0) x e.1 e.2)).trans
      (mul_le_mul_of_nonneg_left hbase hL0)) (mul_le_mul_of_nonneg_left ?_ ha0)
  have hT' : ∑ j ∈ Finset.range F.top, T j ≤ N ^ 2 + (4 * C * N ^ 2 + 2) := by
    rw [show F.top = F.depth + 1 from rfl, Finset.sum_range_succ]; exact add_le_add hlow hT
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hT' hL0); rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sum_filter_le_weighted _ hL0 (w (j+1)) (hZ _) (chainMisfit B j)

private theorem abs_zero_of_small {y c C u v : ℝ} (hc : 0 < c)
    (h : ∀ s : ℝ, 0 < s → s ≤ c → |y| ≤ C * s * u * v) : y = 0 := by
  have hlim : Tendsto (fun s : ℝ => C * s * u * v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * 0 * u * v)) :=
    ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _).mul_const _
  have e : |y| ≤ C * 0 * u * v := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc)] with s hs hs'
    exact h s hs hs')
  exact abs_nonpos_iff.mp (by simpa using e)
end ScalarSlice

open ScalarSlice CoordinateSeminorms in
theorem flatChainEnergyNearCell_of_slice (hS : sliceDecompositionStatement) (hR : weightedSliceEstimateStatement)
    (hH : hessianNearPrincipalStatement) (hA : linearPartLocalBoundStatement) : flatChainEnergyNearCell := by
  intro a ha; have ha0 : 0 < a := by linarith
  obtain ⟨cs, _, Ls, hcs, _, split⟩ := hS
  obtain ⟨θ, δ, C, hθ, hθ', hd, hd', hC, Lr, inv⟩ := hR a ha0
  obtain ⟨Lh, hess⟩ := hH a θ δ ha0 hθ.le hθ' hd hd'
  obtain ⟨K, hK, average⟩ := hA; let M := C * (a * (K * Real.exp 3))
  have hd1 : δ ≤ 1 := by linarith
  let P := Real.exp 48 * (M ^ 2 + a * (M ^ 2 + (4 * (2 * (K * Real.exp 3) ^ 2) * M ^ 2 + 2)))
  have hDpos : 0 < P := by unfold P; positivity
  refine ⟨δ / 2, P + Real.sqrt P, by positivity, by linarith, by positivity, max (max 5 Ls) (max Lh Lr), ?_⟩
  intro F c B hL hside hcub hb z r hr; obtain ⟨h₁, h₂⟩ := max_le_iff.mp hside
  obtain ⟨h5, hLs⟩ := max_le_iff.mp h₁; obtain ⟨hLh, hLr⟩ := max_le_iff.mp h₂
  obtain ⟨cr, hcr, bound⟩ := inv F.blockSide hL hLr
  obtain ⟨ch, D, hch, hD, hmain⟩ := hess F.blockSide hL hLh; obtain ⟨n, hn, he⟩ := hcub
  have hs (i) : 0 < F.extent i := by rw [he i]; omega
  have hamb : IsAdmissibleAmbient F := Or.inr fun i => by rw [he i]; exact hn
  have hreg : IsOrthantRegular (finiteCells F) 1024 := fun _ =>
    ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ _ _ _ _ _ => mem_finiteCells_of_pos_extent hs _⟩
  let s := min cs cr; have hs' : 0 < s := lt_min hcs hcr
  let q := CriticalChainFirstOrder.imaginaryUnitI
  have hq : ‖q‖ = 1 := CriticalChainFirstOrder.norm_imaginaryUnitI
  obtain ⟨u, ξ, hu, hmean, _, heq, -⟩ := split F _ _ hL hLs hamb le_rfl hreg
    s _ hs' (min_le_left _ _) (cold hs') (fun x i => B 0 x i • q)
  have hu' (x i) : (u x i : ℍ[ℝ]) = B 0 x i • (q : ℍ[ℝ]) + (ξ x - ξ (x + unitStep 0 i)) := by
    have h := heq x i; rw [reference] at h
    simp only [covariantDiff, trivialChain, BlockAverages.adjointAction, inv_one, Submonoid.coe_one, one_mul, mul_one] at h
    change B 0 x i • (q : ℍ[ℝ]) = _ at h; rw [h]; abel
  let U : ChainChart F := ⟨u, fun j x i => -chainMisfit B j x i • q⟩
  have hc (j x i) : (U.coarse j x i : ℍ[ℝ]) = -chainMisfit B j x i • (q : ℍ[ℝ]) := rfl
  have hξ (ℓ : ℍ[ℝ] →ₗ[ℝ] ℝ) (y) := mean_free hL hreg hmean ℓ y (mem_finiteCells_of_pos_extent hs _)
  have ht := linear_part_eq (B := B) (U := U) (q := (q : ℍ[ℝ])) hL hu' hc hξ
  have hcurl := curl_eq (B := B 0) (u := u) (q := (q : ℍ[ℝ])) hu'
  let φ := fun y => δ * cellSupDist y c.1
  have hφ := ComplexFamilies.abs_mul_cellSupDist_sub_le δ hd.le c.1; let S := finiteCells F
  let R := trivialChain F; let w := wgt c.1 δ
  let J := fun A : ChainChart F => a * inner ℝ (q : ℍ[ℝ]) (linearPart R A F.top c.1 c.2)
  have hJ (A : ChainChart F) : referenceSecondDeriv a S R (R F.top) U A = J A := by
    have err (t : ℝ) (hpos : 0 < t) (hle : t ≤ ch) :=
      hmain F _ _ rfl hamb le_rfl hreg t _ hpos hle (cold hpos) φ 0 0 (Or.inr (Or.inl rfl)) hφ U A
    simp only [reference] at err
    exact (sub_eq_zero.mp (abs_zero_of_small hch err)).trans
      (force (B := B) (U := U) (q := (q : ℍ[ℝ])) (c := c) (a := a) hL hs hb hcurl hc ht A)
  have havg := average F S R hL h5 hamb
  have hJB (A : ChainChart F) : |J A| ≤ a * (K * Real.exp 3) * weightedNorm S R A (invertedWeights w) := by
    have hx := havg A c (FrameTorusAction.mem_innerBonds_of_all_sites (mem_sitesOfCells_finiteCells hL hs le_rfl) _)
    rw [LumpContours.BlockLevels.enclosingCell_cell hL.pos] at hx
    have hw : decayWeights F δ 0 0 c.1 = invertedWeights w := by
      funext j x; simp [w, wgt, invertedWeights, classWeight, decayWeights, Real.exp_neg]
    have hy := hw ▸ localNorm_le_decayWeights S R A hd.le c.1
    have hy' := hy.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (show 3 * δ ≤ 3 by linarith)) (Real.sqrt_nonneg _))
    unfold J; rw [abs_mul, abs_of_pos ha0, mul_assoc, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) ha0.le
    rw [show ‖(q : ℍ[ℝ])‖ = 1 from hq, one_mul]
    exact hx.trans (mul_le_mul_of_nonneg_left (hy'.trans
      (mul_le_mul_of_nonneg_left (localNorm_le_weightedNorm _ _ _ _ _) (Real.exp_pos _).le)) hK.le)
  have H := bound F _ _ rfl hamb le_rfl hreg s _ hs' (min_le_right _ _) (cold hs') φ 0 0
    (Or.inr (Or.inl rfl)) hφ U (a * (K * Real.exp 3)) (by positivity) hu
  rw [reference] at H; have hN : weightedNorm S R U w ≤ M := H fun A _ => (congrArg abs (hJ A)).trans_le (hJB A)
  have H' := energy (B := B) (U := U) (q := (q : ℍ[ℝ])) (c := c) (a := a) (δ := δ) (K := K)
    ha hL hs hb hcurl hc ht hq hd hd1 hK havg z hr
  let d : ℝ := cellSupDist z c.1
  have hbnd : rawChainEnergyOnCells a B (cellBall z r) ≤ P * Real.exp (-(2 * δ * d)) := by
    unfold P d; refine H'.trans ?_; rw [sub_eq_add_neg, Real.exp_add]
    have hN2 := pow_le_pow_left₀ (show 0 ≤ weightedNorm S R U w from Real.sqrt_nonneg _) hN 2
    rw [mul_right_comm (Real.exp 48) (Real.exp _)]; gcongr
  unfold chainEnergyOnCells
  rw [add_mul, show -(2 * (δ / 2) * (cellSupDist z c.1 : ℝ)) = -(δ * d) by unfold d; ring]
  refine add_le_add (hbnd.trans ?_) (Real.sqrt_le_iff.mpr ⟨by positivity, hbnd.trans ?_⟩)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hDpos.le
    have hd0 : 0 ≤ d := Nat.cast_nonneg _; nlinarith
  · rw [mul_pow, Real.sq_sqrt hDpos.le, ← Real.exp_nat_mul]; push_cast
    ring_nf; exact le_rfl
end YangMills.Construction.ColdStepAtMirrorFrames
end
