import YangMills.Lattice.Coordinates.ClosedFormsWithVanishingAveragesAreDifferencesProof
import YangMills.Polymers.Frames.ClassicalChainAtGivenNumbersProof
import YangMills.Response.Frames.LabelsOfTwoTops
open scoped Classical
noncomputable section
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames.FlatResponseSums
variable {F : BlockFrame}
open YangMills.Construction.AxialIntegration
open LumpContours.FrameDistance (natAbs_valMinAbs_sub_le_supDist)
theorem unitStep_eq (j : ℕ) (i : Fin 4) : unitStep (F := F) j i = siteOfCoords j (axisVec i 1) := rfl
theorem latticeCurl_eq {j : ℕ} (B : LevelForm F j) (y : F.Site j) (v : Fin 4 → ℤ) (μ ν : Fin 4) :
    latticeCurl (fun v i => B (y + siteOfCoords j v) i) v μ ν = plaquetteCurl B (y + siteOfCoords j v) μ ν := by
  simp only [latticeCurl, plaquetteCurl, GaugeFixing.siteOfCoords_add, unitStep_eq, add_assoc]
theorem period_depth (F : BlockFrame) (i : Fin 4) : F.period F.depth i = F.extent i * F.blockSide := by apply MinimizingChart.period_depth
structure IsAdmissible (F : BlockFrame) : Prop where
  blockSide_odd : Odd F.blockSide
  extent_ge : ∀ i, 64 ≤ F.extent i
theorem IsAdmissible.blockSide_pos (h : IsAdmissible F) : 0 < F.blockSide := h.blockSide_odd.pos
theorem IsAdmissible.period_pos (h : IsAdmissible F) (j : ℕ) (i : Fin 4) : 0 < F.period j i :=
  F.period_pos_of_pos (i := i) h.blockSide_pos (by have := h.extent_ge i; omega) j
theorem blockSide_mul_cellSupDist_le (h : IsAdmissible F) (x x' : F.Site F.depth) :
    F.blockSide * cellSupDist (enclosingCell x) (enclosingCell x') ≤ siteSupDist x x' + F.blockSide :=
  blockSide_mul_cellSupDist_enclosingCell_le h.blockSide_odd x x'
theorem cellSupDist_comm (x y : F.Cell) : cellSupDist x y = cellSupDist y x := siteSupDist_comm x y
theorem cellSupDist_triangle (a b c : F.Cell) : cellSupDist a c ≤ cellSupDist a b + cellSupDist b c := by apply BlockAverages.PatchLocality.cellSupDist_triangle
theorem mem_finiteCells (h : IsAdmissible F) (z : F.Cell) : z ∈ finiteCells F :=
  mem_finiteCells_of_pos_extent (F.extent_ge_of_lower (m := 1) h.extent_ge (by omega)) z
theorem mem_sitesOfCells (h : IsAdmissible F) (x : F.Site F.depth) : x ∈ sitesOfCells (finiteCells F) F.depth :=
  BlockAverages.mem_sitesOfCells_of_all_cells h.blockSide_odd (mem_finiteCells h) x
theorem card_blockFineSites_le (h : IsAdmissible F) (Y : F.Cell) : (blockFineSites Y).card ≤ F.blockSide ^ 4 :=
  card_blockFineSites_le_of_odd h.blockSide_odd Y
theorem enclosingCell_of_mem (Y : F.Cell) (y : F.Site F.depth) (hy : y ∈ blockFineSites Y) :
    enclosingCell y = Y := by unfold blockFineSites at hy; exact (Finset.mem_filter.mp hy).2
theorem sum_sitesOfCells_le (h : IsAdmissible F) (f : F.Cell → ℝ) (hf : ∀ z, 0 ≤ f z) : ∑ x ∈
    sitesOfCells (finiteCells F) F.depth, f (enclosingCell x) ≤ (F.blockSide : ℝ) ^ 4 * ∑ z ∈ finiteCells F, f z := by
  rw [← Nat.cast_pow]; exact CellDistanceSums.sum_comp_le_mul_sum_of_fibres
    (sitesOfCells (finiteCells F) F.depth) (finiteCells F) enclosingCell f (F.blockSide ^ 4) hf
    (fun x _ => mem_finiteCells h (enclosingCell x)) (fun z _ => by
      simpa only [blockFineSites] using card_blockFineSites_le h z)
def offsetBox (A : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(A : ℤ)) A
theorem mem_offsetBox (A : ℕ) (o : Fin 4 → ℤ) : o ∈ offsetBox A ↔ ∀ i, |o i| ≤ A := by
  simp [offsetBox, Fintype.mem_piFinset, abs_le]
def cellDecaySum (κ : ℝ) : ℝ := CellDistanceSums.expCellCount (κ / 2)
theorem cellDecaySum_pos {κ : ℝ} (hκ : 0 < κ) : 0 < cellDecaySum κ := CellDistanceSums.expCellCount_pos (half_pos hκ)
def weightScale (L : ℕ) : ℝ := (L : ℝ) ^ (1 / 640 : ℝ)
theorem weightScale_pow (L : ℕ) : weightScale L ^ 640 = L := by
  rw [weightScale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
theorem decayWeight_def (L : ℕ) (δ x : ℝ) :
    torusDecayFactor L δ x = max 1 ((x / weightScale L) ^ 16000) * Real.exp (δ * x) := rfl
attribute [local irreducible] torusDecayFactor
theorem one_le_decayWeight (L : ℕ) {δ x : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) : 1 ≤ torusDecayFactor L δ x := by
  exact one_le_torusDecayFactor_of_nonneg L hδ hx
theorem pow_mul_decayWeight_le (L : ℕ) {δ x n : ℝ} (hδ : 0 ≤ δ) (hs2 : 2 ≤ weightScale L)
    (hn : 0 ≤ n) (hx : weightScale L ^ 5 ≤ x) (hxn : (L : ℝ) * n ≤ 4 * x) :
    weightScale L ^ 64000 * torusDecayFactor L δ n ≤ torusDecayFactor L δ x := by
  set ν := weightScale L with hνdef
  have hν : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have hL4 : ν ^ 4 * 4 ≤ (L : ℝ) := by
    rw [← weightScale_pow L]
    have h1 : (2 : ℝ) ^ 2 ≤ ν ^ 2 := pow_le_pow_left₀ (by norm_num) hs2 2
    exact (show ν ^ 4 * 4 ≤ ν ^ 6 by nlinarith [pow_pos hν 4]).trans (pow_le_pow_right₀ hν1 (by norm_num : 6 ≤ 640))
  have hnx : n ≤ x := by nlinarith [(show (4 : ℝ) ≤ L by nlinarith [one_le_pow₀ hν1 (n := 4)])]
  have hsmall : ν ^ 4 ≤ x / ν := (le_div_iff₀ hν).2 (by rw [← pow_succ]; exact hx)
  have hlarge : ν ^ 4 * (n / ν) ≤ x / ν := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hL4 hn]) hν.le
  rw [decayWeight_def, decayWeight_def, ← hνdef, ← mul_assoc, mul_max_of_nonneg _ _ (pow_nonneg hν.le _), mul_one]
  refine mul_le_mul (max_le ?_ ?_) (Real.exp_le_exp.mpr (by gcongr)) (Real.exp_pos _).le
    (zero_le_one.trans (le_max_left _ _))
  · exact (show ν ^ 64000 ≤ (x / ν) ^ 16000 from
      (pow_mul ν 4 16000).le.trans (pow_le_pow_left₀ (by positivity) hsmall _)).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_right _ _)
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity) hlarge 16000
theorem decayWeight_mul_exp_le_one (L : ℕ) (hL : 0 < L) {δ del n : ℝ} (hδ : 0 ≤ δ) (hdel : 0 < del)
    (hδd : δ ≤ del / 64) (hs : 1000000 / del ≤ weightScale L) (hn : 0 ≤ n) :
    torusDecayFactor L δ n * Real.exp (-(del * n / 8)) ≤ 1 := by
  set ν := weightScale L
  have hν : 0 < ν := lt_of_lt_of_le (by positivity) hs
  rw [decayWeight_def, mul_assoc, ← Real.exp_add]
  set u := n / ν with hu; have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : max 1 (u ^ 16000) ≤ Real.exp (16000 * u) := by
    refine max_le (Real.one_le_exp (by positivity)) ?_
    exact (pow_le_pow_left₀ hu0 h1 16000).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
  have h3 : 1000000 ≤ del * ν := by rw [div_le_iff₀ hdel] at hs; linarith
  have he : del * n = (del * ν) * u := by rw [hu]; field_simp
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_; rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith only [he, hu0, mul_le_mul_of_nonneg_right hδd hn, mul_le_mul_of_nonneg_right h3 hu0]
def stripIndices (A : ℕ) : Finset ((Fin 4 → ℤ) × Fin 4 × Fin 4 × ℕ) := (offsetBox A ×ˢ
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.range A))).filter fun ι => ι.2.1 < ι.2.2.1 ∧ ι.2.2.2 < (ι.1 ι.2.2.1).natAbs
theorem card_stripIndices (A : ℕ) : (stripIndices A).card ≤ (2 * A + 1) ^ 4 * (4 * (4 * A)) := by
  unfold stripIndices; refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, offsetBox, TorusMetric.card_symmetricIntegerBox]; simp
theorem strip_index {A : ℕ} {ι : (Fin 4 → ℤ) × Fin 4 × Fin 4 × ℕ} (h : ι ∈ stripIndices A) :
    ι.2.1 < ι.2.2.1 ∧ ∀ l, |stripSite ι.1 ι.2.2.1 ι.2.2.2 l| ≤ (A : ℤ) := by
  obtain ⟨hι, hik, hs⟩ := Finset.mem_filter.mp h
  exact ⟨hik, abs_stripSite_le _ _ _ hs A ((mem_offsetBox _ _).mp (Finset.mem_product.mp hι).1)⟩
def stripTotal (A : ℕ) (Φ : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ ι ∈ stripIndices A, Φ (stripSite ι.1 ι.2.2.1 ι.2.2.2) ι.2.1 ι.2.2.1
theorem sum_stripTotal_sq_le {J : Type} (S : Finset J) (A : ℕ) (Φ : J → (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ) (Q : ℝ)
    (h : ∀ (v : Fin 4 → ℤ) (i k : Fin 4), i < k → (∀ l, |v l| ≤ (A : ℤ)) → ∑ y ∈ S, Φ y v i k ^ 2 ≤ Q) :
    ∑ y ∈ S, stripTotal A (Φ y) ^ 2 ≤ ((stripIndices A).card : ℝ) ^ 2 * Q := by
  exact FlatChainEnergy.sum_sq_columns_le S (stripIndices A) (fun ι y => Φ y
    (stripSite ι.1 ι.2.2.1 ι.2.2.2) ι.2.1 ι.2.2.1) Q fun ι hι => h _ _ _ (strip_index hι).1 (strip_index hι).2
def nearbyBonds (A : ℕ) (y : F.Site F.depth) : Finset (F.Site F.depth × Fin 4) :=
  (fineBonds F).filter fun b => siteSupDist b.1 y ≤ A
theorem IsAdmissible.period_ge (h : IsAdmissible F) (i : Fin 4) : 64 * F.blockSide ≤ F.period F.depth i := by
  rw [period_depth]; exact Nat.mul_le_mul_right _ (h.extent_ge i)
theorem offset_small {A : ℕ} (hs : ∀ i, 2 * A < F.period F.depth i) {o : Fin 4 → ℤ} (ho : WithinRadius A o) :
    ∀ i, 2 * |o i| < (F.period F.depth i : ℤ) := fun i => by
  have := hs i
  have := ho i; omega
theorem sum_nearbyBonds (hodd : Odd F.blockSide) (hpos : ∀ i, 0 < F.extent i) {A : ℕ} (hs : ∀ i,
    2 * A < F.period F.depth i) (y : F.Site F.depth) (f : F.Site F.depth × Fin 4 → ℝ) : ∑ b ∈ nearbyBonds A y,
    f b = ∑ p ∈ offsetBox A ×ˢ (Finset.univ : Finset (Fin 4)), f (y + siteOfCoords F.depth p.1, p.2) := by
  symm
  refine Finset.sum_nbij' (fun p => (y + siteOfCoords F.depth p.1, p.2))
    (fun b => (siteOffset y b.1, b.2)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · exact @fun p hp => Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨FlatChainEnergy.mem_sitesOfCells_finite hodd hpos _,
      Finset.mem_univ _⟩, siteSupDist_add_coords_le y _ ((mem_offsetBox A _).mp (Finset.mem_product.mp hp).1)⟩
  · refine @fun b hb => Finset.mem_product.2 ⟨(mem_offsetBox A _).mpr fun i => ?_, Finset.mem_univ _⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (natAbs_valMinAbs_sub_le_supDist b.1 y i).trans (Finset.mem_filter.mp hb).2
  · exact @fun p hp => Prod.ext (siteOffset_add_siteOfCoords y _ (offset_small hs
      ((mem_offsetBox A _).mp (Finset.mem_product.mp hp).1))) rfl
  · exact fun b _ => Prod.ext (add_siteOfCoords_siteOffset y b.1) rfl
theorem localAxialGauge_of_mem_offsetBox (h : IsAdmissible F) (R : ℝ) (W : LevelForm F F.depth)
    (y : F.Site F.depth) (A : ℕ) (hA : (A : ℝ) + 1 ≤ R)
    (hA2 : 2 * (A + 1) < 64 * F.blockSide) (o : Fin 4 → ℤ) (ho : o ∈ offsetBox A) (i : Fin 4) :
    siteOffset y (y + siteOfCoords F.depth o) = o ∧ localAxialGauge R y W (y + siteOfCoords F.depth o) i =
      ∑ k : Fin 4, if i < k then
        segmentSum (fun j => plaquetteCurl W (y + siteOfCoords F.depth (leadingCoords o k.val + axisVec k j)) k i)
          (o k) else 0 := by
  have hb : WithinRadius A o := (mem_offsetBox A o).mp ho
  have hstep : WithinRadius (A + 1) (o + axisVec i 1) := NearUniformTop.withinRadius_add_single _ i hb
  have hs (l) := hA2.trans_le (h.period_ge l)
  have off1 := siteOffset_add_siteOfCoords y o
    (offset_small (A := A) (F := F) (fun l => by have := hs l; omega) hb)
  have off2 := siteOffset_add_siteOfCoords y _ (offset_small hs hstep)
  have cutoff (x : F.Site F.depth) (hx : siteSupDist x y ≤ A + 1) : smoothCutoff R y x = 1 := by
    unfold smoothCutoff; have hR : 0 < R := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ A)]
    have h1 := (div_le_one hR).mpr ((show (siteSupDist x y : ℝ) ≤ A + 1 by exact_mod_cast hx).trans hA)
    rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  have h1 := (siteSupDist_add_coords_le y o hb).trans (Nat.le_succ A)
  have h2 := siteSupDist_add_coords_le y _ hstep
  have e : y + siteOfCoords F.depth o + unitStep F.depth i = y + siteOfCoords F.depth (o + axisVec i 1) := by
    rw [GaugeFixing.siteOfCoords_add, unitStep_eq, add_assoc]
  have key := bond_add_latticePathSum_sub (fun v i => W (y + siteOfCoords F.depth v) i) o i
  simp only [latticeCurl_eq] at key; refine ⟨off1, ?_⟩; rw [← key]
  simp only [localAxialGauge, addGradient, axialPrimitive, e, cutoff _ h1, cutoff _ h2, off1, off2, one_mul]
  ring
def curlMagnitudes (W : LevelForm F F.depth) (y : F.Site F.depth) : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ :=
  fun v i k => |plaquetteCurl W (y + siteOfCoords F.depth v) k i|
/-- Subtracting a constant curvature from every strip treats both the original
field and the error of freezing its curl at the centre. -/
theorem sum_nearbyBonds_abs_sub_le (h : IsAdmissible F) (R : ℝ) (W : LevelForm F F.depth)
    (y : F.Site F.depth) (A : ℕ) (hA : (A : ℝ) + 1 ≤ R) (hA2 : 2 * (A + 1) < 64 * F.blockSide) (B : Fin 4 → Fin 4 → ℝ) :
    ∑ b ∈ nearbyBonds A y, |localAxialGauge R y W b.1 b.2 - axialGaugePotential y B b.1 b.2| ≤
      stripTotal A (fun v i k => |plaquetteCurl W (y + siteOfCoords F.depth v) k i - B k i|) := by
  have hs (i) : 2 * A < F.period F.depth i := (by omega : 2 * A < 64 * F.blockSide).trans_le (h.period_ge i)
  rw [sum_nearbyBonds h.blockSide_odd (fun i => by have := h.extent_ge i; omega) hs]
  simp only [stripTotal, stripIndices, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_le_sum fun o ho => Finset.sum_le_sum fun i _ => ?_
  obtain ⟨hoff, hstrip⟩ := localAxialGauge_of_mem_offsetBox h R W y A hA hA2 o ho i
  simp only [hstrip, axialGaugePotential, hoff, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases hik : i < k
  · simp only [hik, if_true, true_and]; rw [← segmentSum_const, ← segmentSum_sub, ← Finset.sum_filter]
    have hlen : (o k).natAbs ≤ A := by
      have := (mem_offsetBox A o).mp ho k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    rw [show (Finset.range A).filter (fun s => s < (o k).natAbs) = Finset.range (o k).natAbs by
      ext s; simp only [Finset.mem_range, Finset.mem_filter]; omega]
    exact abs_segmentSum_le _ _
  · simp [hik]
theorem sum_nearbyBonds_abs_localAxialGauge_le (h : IsAdmissible F) (R : ℝ) (W : LevelForm F F.depth)
    (y : F.Site F.depth) (A : ℕ) (hA : (A : ℝ) + 1 ≤ R) (hA2 : 2 * (A + 1) < 64 * F.blockSide) :
    ∑ b ∈ nearbyBonds A y, |localAxialGauge R y W b.1 b.2| ≤ stripTotal A (curlMagnitudes W y) := by
  unfold curlMagnitudes
  simpa [axialGaugePotential] using sum_nearbyBonds_abs_sub_le h R W y A hA hA2 (fun _ _ => 0)
theorem exp_natCast_le_three_pow (m : ℕ) : Real.exp m ≤ 3 ^ m := by
  have h : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp m = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul]; simp
    _ ≤ 3 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h _
theorem exp_neg_le_three_pow_mul {del : ℝ} (h0 : 0 < del) (h1 : del ≤ 1) (a b m : ℕ) (hab : a ≤ b + m) :
    Real.exp (-(del * b)) ≤ 3 ^ m * Real.exp (-(del * a)) := by
  have e : Real.exp (-(del * b)) ≤ Real.exp m * Real.exp (-(del * a)) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [(show (a : ℝ) ≤ b + m by exact_mod_cast hab)]
  exact e.trans (mul_le_mul_of_nonneg_right (exp_natCast_le_three_pow m) (Real.exp_pos _).le)
theorem cellSupDist_le_two (h : IsAdmissible F) (x x' : F.Site F.depth) (hd : siteSupDist x x' ≤ F.blockSide) :
    cellSupDist (enclosingCell x) (enclosingCell x') ≤ 2 := by
  apply Nat.le_of_mul_le_mul_left _ h.blockSide_pos
  rw [Nat.mul_two]; exact (blockSide_mul_cellSupDist_le h x x').trans (Nat.add_le_add_right hd _)
theorem smoothCutoff_eq_zero {F : BlockFrame} {R : ℝ} {y z : F.Site F.depth} (hR : 0 < R)
    (h : 2 * R ≤ siteSupDist z y) : smoothCutoff R y z = 0 := by
  suffices h1 : 2 - (siteSupDist z y : ℝ) / R ≤ 0 by simp [smoothCutoff, max_eq_left h1]
  · suffices 2 ≤ (siteSupDist z y : ℝ) / R by linarith
    · rwa [le_div_iff₀ hR]
theorem abs_cutoff_primitive_le {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (y : F.Site F.depth) (W : LevelForm F F.depth) (z : F.Site F.depth)
    (hW : (siteSupDist z y : ℝ) < 2 * R → ∀ x, (siteSupDist x y : ℝ) < 2 * R → ∀ i, |W x i| ≤ M) :
    |smoothCutoff R y z * (-axialPrimitive y W z)| ≤ 8 * R * M := by
  by_cases hz : 2 * R ≤ siteSupDist z y
  · rw [smoothCutoff_eq_zero hR hz, zero_mul, abs_zero]; positivity
  have hc : 0 ≤ smoothCutoff R y z := le_min zero_le_one (le_max_left _ _)
  rw [abs_mul, abs_neg, abs_of_nonneg hc]
  have hc1 : smoothCutoff R y z ≤ 1 := min_le_left _ _
  refine (mul_le_of_le_one_left (abs_nonneg _) hc1).trans ?_
  have hb (i) : |siteOffset y z i| ≤ (siteSupDist z y : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast (natAbs_valMinAbs_sub_le_supDist z y i)
  refine (abs_latticePathSum_le (fun v i => W (y + siteOfCoords F.depth v) i) (siteOffset y z) hM
    (fun i => natAbs_valMinAbs_sub_le_supDist z y i) ?_).trans
      (mul_le_mul_of_nonneg_right (show 4 * (siteSupDist z y : ℝ) ≤ 8 * R by linarith only [lt_of_not_ge hz]) hM)
  intro k s hs; have hp := siteSupDist_add_coords_le y _ (abs_stripSite_le (siteOffset y z) k s hs _ hb)
  exact hW (lt_of_not_ge hz) _ (lt_of_le_of_lt (Nat.cast_le.mpr hp) (lt_of_not_ge hz)) k
section ResponseBounds
variable (W : LevelForm F F.depth) (cc : F.Cell) (K del : ℝ)
theorem abs_localAxialGauge_le (h : IsAdmissible F) (h0 : 0 < del) (h1 : del ≤ 1) (hK : 0 ≤ K)
    (hW : ∀ x i, |W x i| ≤ K * Real.exp (-(del * cellSupDist (enclosingCell x) cc))) (R : ℝ) (hR1 : 1 ≤ R)
    (hRL : 2 * R ≤ F.blockSide) (y x : F.Site F.depth) (i : Fin 4) :
    |localAxialGauge R y W x i| ≤ 12000 * R * K * Real.exp (-(del * cellSupDist (enclosingCell x) cc)) := by
  set Dx := Real.exp (-(del * cellSupDist (enclosingCell x) cc)) with hDx
  have hR0 : 0 < R := by linarith
  have hφ (z) (hz : siteSupDist z x ≤ 1) : |smoothCutoff R y z * (- axialPrimitive y W z)| ≤ 5832 * R * K * Dx := by
    have hL := h.blockSide_pos; have M : 0 ≤ K * (3 ^ 6 * Dx) := by positivity
    refine (abs_cutoff_primitive_le hR0 M y W z (fun hzy u hu j => ?_)).trans_eq (by ring)
    have hnear (v) (hv : (siteSupDist v y : ℝ) < 2 * R) : cellSupDist (enclosingCell v) (enclosingCell y) ≤ 2 :=
      cellSupDist_le_two h v y (by exact_mod_cast hv.le.trans hRL)
    refine (hW u j).trans (mul_le_mul_of_nonneg_left
        (exp_neg_le_three_pow_mul h0 h1 (cellSupDist (enclosingCell x) cc) (cellSupDist (enclosingCell u) cc) 6 ?_) hK)
    have hzx := cellSupDist_le_two h z x (hz.trans hL); rw [cellSupDist_comm] at hzx
    have huy := hnear u hu; rw [cellSupDist_comm] at huy
    have hxy := cellSupDist_triangle (enclosingCell x) (enclosingCell z) (enclosingCell y)
    have hxc := cellSupDist_triangle (enclosingCell x) (enclosingCell y) cc
    have hyc := cellSupDist_triangle (enclosingCell y) (enclosingCell u) cc
    have := hnear z hzy; omega
  have hb : |W x i| ≤ R * K * Dx :=
    (hW x i).trans (by linarith [(le_mul_of_one_le_left (by positivity) hR1 : K * Dx ≤ R * (K * Dx))])
  have hx1 := hφ x (by simp [siteSupDist, ZMod.valMinAbs_zero])
  have hx2 := hφ (x + unitStep F.depth i) (by
    rw [unitStep_eq]; apply siteSupDist_add_coords_le; intro l
    by_cases hl : l = i
    · subst hl; simp [axisVec]
    · simp [axisVec, hl])
  unfold localAxialGauge addGradient; have hh : 0 ≤ R * K * Dx := by positivity
  rw [abs_le] at hb hx1 hx2 ⊢
  constructor <;> nlinarith [hb.1, hb.2, hx1.1, hx1.2, hx2.1, hx2.2]
theorem sum_fineBonds_le (h : IsAdmissible F) (f : F.Cell → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ b ∈ fineBonds F, f (enclosingCell b.1) ≤ 4 * ((F.blockSide : ℝ) ^ 4 * ∑ z ∈ finiteCells F, f z) := by
  unfold fineBonds; rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← Finset.mul_sum]
  have := sum_sitesOfCells_le h f hf
  push_cast; linarith
theorem sum_exp_fineBonds_le (h : IsAdmissible F) (hdel : 0 < del) : ∑ b ∈ fineBonds F,
    Real.exp (-(del * cellSupDist (enclosingCell b.1) cc)) ≤ 4 * ((F.blockSide : ℝ) ^ 4 * cellDecaySum del) := by
  refine (sum_fineBonds_le h (fun z => Real.exp (-(del * cellSupDist z cc))) fun _ => (Real.exp_pos _).le).trans ?_
  have hs : ∑ y ∈ finiteCells F, Real.exp (-(del * cellSupDist y cc)) ≤ cellDecaySum del := by
    simpa only [cellDecaySum, neg_mul] using CellDistanceSums.sum_exp_neg_dist_le hdel (finiteCells F) cc
  gcongr
end ResponseBounds
theorem exists_slot_bondSpan_le {k : ℕ} (hk : 0 < k) (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4) :
    ∃ l, bondSpan Y c ≤ 2 * cellSupDist Y (c l).1 := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k)) Finset.univ_nonempty
    (fun l => siteSupDist Y (c l).1)
  refine ⟨l, ?_⟩
  have hm (l') : siteSupDist Y (c l').1 ≤ siteSupDist Y (c l).1 :=
    hl ▸ Finset.le_sup (f := fun l => siteSupDist Y (c l).1) (Finset.mem_univ l')
  exact bondSpan_le_twice_of_radius cellSupDist_comm cellSupDist_triangle hm
private theorem exp_reserve_le {L : ℕ} (hL : 0 < L) {δ del n D : ℝ} (hδ : 0 ≤ δ)
    (hdel : 0 < del) (hd1 : del ≤ 1) (hδd : δ ≤ del / 64) (hs : 1000000 / del ≤ weightScale L)
    (hn : 0 ≤ n) (hd : n ≤ 4 * D + 4) : Real.exp (-(del / 2 * D)) ≤ 4 * (torusDecayFactor L δ n)⁻¹ := by
  refine le_trans (b := Real.exp 1 * Real.exp (-(del * n / 8))) ?_ ?_
  · rw [← Real.exp_add, Real.exp_le_exp]; linarith [mul_le_mul_of_nonneg_left hd hdel.le]
  · refine mul_le_mul (by linarith [Real.exp_one_lt_d9]) ?_ (Real.exp_pos _).le (by norm_num)
    rw [inv_eq_one_div, le_div_iff₀ (torusDecayFactor_positive _ _ _), mul_comm]
    exact decayWeight_mul_exp_le_one L hL hδ hdel hδd hs hn

/-- On a far tuple, use half the exponential response decay to pay for the
coarse span. The other half will be summed independently in each slot. -/
theorem far_weight_le (h : IsAdmissible F) {k : ℕ} (hk : 0 < k) (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4)
    {δ del : ℝ} (hδ : 0 ≤ δ) (hdel : 0 < del) (hd1 : del ≤ 1) (hδd : δ ≤ del / 64)
    (hs : 1000000 / del ≤ weightScale F.blockSide) (hs2 : 2 ≤ weightScale F.blockSide) (y : F.Site F.depth)
    (hy : y ∈ blockFineSites Y) (A : ℕ) (hA : weightScale F.blockSide ^ 5 ≤ (A : ℝ) + 1)
    (β : Fin k → F.Site F.depth × Fin 4)
    (hβ : β ∈ (Fintype.piFinset fun _ : Fin k => fineBonds F).filter (fun β => ¬ ∀ l, β l ∈ nearbyBonds A y)) :
    (torusDecayFactor F.blockSide δ (bondSpan y β))⁻¹ *
        ∏ l, Real.exp (-(del / 2 * cellSupDist (enclosingCell (β l).1) (c l).1)) ≤
      4 * (weightScale F.blockSide ^ 64000)⁻¹ * (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
  obtain ⟨hβ1,hβ2⟩ := Finset.mem_filter.mp hβ; rw [Fintype.mem_piFinset] at hβ1
  push_neg at hβ2; obtain ⟨l₀,hl₀⟩ := hβ2
  have hfar : A < siteSupDist (β l₀).1 y := lt_of_not_ge fun hle => hl₀ (Finset.mem_filter.mpr ⟨hβ1 l₀, hle⟩)
  let r := bondSpan y β; let n := bondSpan Y c
  let D l := cellSupDist (enclosingCell (β l).1) (c l).1
  have hr (l) : siteSupDist (β l).1 y ≤ r := by
    rw [siteSupDist_comm]
    exact (Finset.le_sup (f := fun j => siteSupDist y (β j).1) (Finset.mem_univ l)).trans (le_max_left _ _)
  have hrν : weightScale F.blockSide ^ 5 ≤ (r : ℝ) :=
    hA.trans (by exact_mod_cast Nat.succ_le_of_lt (hfar.trans_le (hr _)))
  have hν : 0 < weightScale F.blockSide := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hi : 0 < torusDecayFactor F.blockSide δ n := torusDecayFactor_positive _ _ _
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rcases Nat.lt_or_ge (4 * r) (F.blockSide * n) with hsmall | hlarge
  · obtain ⟨l,hl⟩ := exists_slot_bondSpan_le hk Y c
    have hc := blockSide_mul_cellSupDist_le h (β l).1 y; rw [enclosingCell_of_mem Y y hy] at hc
    have ht := cellSupDist_triangle Y (enclosingCell (β l).1) (c l).1
    rw [cellSupDist_comm Y (enclosingCell (β l).1)] at ht
    have hnear : 4 * cellSupDist (enclosingCell (β l).1) Y < n + 4 := by
      apply Nat.lt_of_mul_lt_mul_left (a := F.blockSide); nlinarith [hr l]
    have hd : (n : ℝ) ≤ 4 * ∑ i, (D i : ℝ) + 4 := by
      have hs' : D l ≤ ∑ i, D i := Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      change n ≤ _ at hl
      have : n ≤ 4 * (∑ i, D i) + 4 := by unfold D at *; omega
      exact_mod_cast this
    have hex := exp_reserve_le h.blockSide_pos hδ hdel hd1 hδd hs hn hd
    have hpow := pow_mul_decayWeight_le _ hδ hs2 le_rfl hrν (by rw [mul_zero]; positivity)
    generalize (64000 : ℕ) = m at hpow ⊢
    have hw := inv_anti₀ (pow_pos hν m)
      ((le_mul_of_one_le_right (by positivity) (one_le_decayWeight _ hδ le_rfl)).trans hpow)
    rw [mul_comm 4, mul_assoc]; exact mul_le_mul hw hex (Real.exp_pos _).le (by positivity)
  · have hw := pow_mul_decayWeight_le _ hδ hs2 hn hrν (by exact_mod_cast hlarge)
    generalize (64000 : ℕ) = m at hw ⊢
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ del / 2 * ∑ i, (D i : ℝ) by positivity))
    refine (mul_le_of_le_one_right (inv_nonneg.mpr (torusDecayFactor_positive _ _ _).le) he).trans ?_
    refine (inv_anti₀ (mul_pos (pow_pos hν _) hi) hw).trans ?_; rw [mul_inv]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) (by norm_num)) (inv_nonneg.mpr hi.le)
def curlSquareNear (W : LevelForm F F.depth) (Y : F.Cell) : ℝ := ∑ p ∈ (sitesOfCells (finiteCells F) F.depth).filter
    (fun p => cellSupDist (enclosingCell p) Y ≤ 2), ∑ e ∈ orientedPlanes, plaquetteCurl W p e.1 e.2 ^ 2
theorem mem_orientedPlanes {i k : Fin 4} (h : i < k) : (i, k) ∈ orientedPlanes := by simp [orientedPlanes, h]
theorem enclosingCell_near (h : IsAdmissible F) (Y : F.Cell) (y : F.Site F.depth) (hy : y ∈ blockFineSites Y)
    (A : ℕ) (hA : A ≤ F.blockSide) (v : Fin 4 → ℤ) (hv : ∀ l, |v l| ≤ (A : ℤ)) :
    cellSupDist (enclosingCell (y + siteOfCoords F.depth v)) Y ≤ 2 := by
  have := cellSupDist_le_two h (y + siteOfCoords F.depth v) y
    ((siteSupDist_add_coords_le (r := A) y v hv).trans hA)
  rwa [enclosingCell_of_mem Y y hy] at this
theorem sum_curlMagnitudes_sq_le (h : IsAdmissible F) (W : LevelForm F F.depth) (Y : F.Cell)
    (A : ℕ) (hA : A ≤ F.blockSide) (v : Fin 4 → ℤ) (i k : Fin 4) (hik : i < k) (hv : ∀ l, |v l| ≤ (A : ℤ)) :
    ∑ y ∈ blockFineSites Y, curlMagnitudes W y v i k ^ 2 ≤ curlSquareNear W Y := by
  have hinj : Set.InjOn (fun y : F.Site F.depth => y + siteOfCoords F.depth v) (blockFineSites Y) :=
    fun a _ b _ e => add_right_cancel e
  refine le_trans ?_ (FinitePowerEstimates.sum_comp_le_of_injOn
    (B := (sitesOfCells (finiteCells F) F.depth).filter (fun p => cellSupDist (enclosingCell p) Y ≤ 2))
    (g := fun p => ∑ e ∈ orientedPlanes, plaquetteCurl W p e.1 e.2 ^ 2) hinj
    (fun y hy => Finset.mem_filter.mpr ⟨mem_sitesOfCells h _, enclosingCell_near h Y y hy A hA v hv⟩)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  refine Finset.sum_le_sum fun y _ => ?_
  simpa only [curlMagnitudes, sq_abs, one_mul] using sq_plaquetteCurl_le_sum W (y + siteOfCoords F.depth v) 1 k i
theorem sum_mul_le_of_sq {J : Type} {S : Finset J} {u v : J → ℝ} {x z : ℝ} (hu : ∑ y ∈ S, u y ^ 2 ≤ x ^ 2)
    (hv : ∑ y ∈ S, v y ^ 2 ≤ z ^ 2) (hx : 0 ≤ x) (hz : 0 ≤ z) : ∑ y ∈ S, u y * v y ≤ x * z := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
  have a : Real.sqrt (∑ y ∈ S, u y ^ 2) ≤ x := Real.sqrt_le_iff.mpr ⟨hx, hu⟩
  exact mul_le_mul a (Real.sqrt_le_iff.mpr ⟨hz, hv⟩ : Real.sqrt (∑ y ∈ S, v y ^ 2) ≤ z) (Real.sqrt_nonneg _) hx
theorem sum_prod_le_of_two_square_means {J : Type} (S : Finset J) {k : ℕ} (n : ℕ) (hk : n + 2 ≤ k) (s : Fin k → J → ℝ)
    (hs : ∀ l y, 0 ≤ s l y) (g : Fin k → ℝ) (hg : ∀ l, 0 ≤ g l) (m τ : ℝ) (hm : 0 ≤ m) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (h2 : ∀ l, ∑ y ∈ S, s l y ^ 2 ≤ m ^ 2 * g l ^ 2) (hsup : ∀ l, ∀ y ∈ S, s l y ≤ τ * g l) :
    ∑ y ∈ S, ∏ l, s l y ≤ m ^ 2 * τ ^ n * ∏ l, g l := by
  obtain ⟨k, rfl⟩ : ∃ p : ℕ, k = p + 2 := ⟨k - 2, by omega⟩
  -- Use Cauchy–Schwarz on the first two slots and the uniform bound on the rest.
  have hsq (i) : ∑ y ∈ S, s i y ^ 2 ≤ (m * g i) ^ 2 := by rw [mul_pow]; exact h2 i
  have hcs := sum_mul_le_of_sq (hsq 0) (hsq (Fin.succ 0)) (mul_nonneg hm (hg _)) (mul_nonneg hm (hg _))
  let T := ∏ l : Fin k, g l.succ.succ
  have hT : 0 ≤ T := Finset.prod_nonneg fun l _ => hg _
  calc
    _ ≤ (∑ y ∈ S, s 0 y * s (Fin.succ 0) y) * (τ ^ n * T) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun y hy => ?_
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hs _ _) (hs _ _))
      calc
        _ ≤ ∏ l : Fin k, τ * g l.succ.succ := Finset.prod_le_prod₀ (fun _ _ => hs _ y) fun _ _ => hsup _ y hy
        _ = τ ^ k * T := by simp [T, Finset.prod_mul_distrib]
        _ ≤ τ ^ n * T := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hτ hτ1 (by omega)) hT
    _ ≤ (m * g 0) * (m * g (Fin.succ 0)) * (τ ^ n * T) :=
      mul_le_mul_of_nonneg_right hcs (mul_nonneg (pow_nonneg hτ _) hT)
    _ = _ := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; unfold T; ring
theorem isAdmissible_of (h1 : Odd F.blockSide) (h2 : IsLargeCubicTorus F) : IsAdmissible F := ⟨h1, h2.extent_ge le_rfl⟩
theorem sqrt_blockSide_eq (L : ℕ) : Real.sqrt (L : ℝ) = weightScale L ^ 320 := by
  rw [Real.sqrt_eq_rpow, weightScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
theorem blockSide_rpow_neg_half (L : ℕ) : (L : ℝ) ^ (-(1 / 2 : ℝ)) = (weightScale L ^ 320)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, sqrt_blockSide_eq]
theorem blockSide_rpow_neg_quarter (L : ℕ) : (L : ℝ) ^ (-(1 / 4 : ℝ)) = (weightScale L ^ 160)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), weightScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
structure FlatConstants (a del CS CE D : ℝ) (L₁ : ℕ) : Prop where
  rate_pos : 0 < del
  rate_le_one : del ≤ 1
  one_le_sizeConst : 1 ≤ CS
  one_le_energyConst : 1 ≤ CE
  response_bound : ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F) (W : LevelForm F F.depth),
    Odd F.blockSide → L₁ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B → IsAxialResponse c B W → ∀ x i,
      |W x i| ≤ CS * (F.blockSide : ℝ) ^ 3 * Real.exp (-(del * cellSupDist (enclosingCell x) c.1))
  energy_bound : ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide → L₁ ≤ F.blockSide →
    IsLargeCubicTorus F → IsFlatChain a c B → ∀ z : F.Cell,
      chainEnergyOnCells a B (cellBall z 24) ≤ CE * Real.exp (-(2 * del * cellSupDist z c.1))
  curl_bound : ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide → L₁ ≤ F.blockSide →
    IsLargeCubicTorus F → IsFlatChain a c B → ∀ (Y : F.Cell) (p : F.Site F.depth) (e : Fin 4 × Fin 4),
      e ∈ orientedPlanes → cellSupDist (enclosingCell p) Y ≤ 2 → |plaquetteCurl (B F.depth) p e.1 e.2| ≤
        D * (F.blockSide : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (chainEnergyOnCells a B (cellBall Y 24))
  coupling_ge : 1 ≤ a
  side_ge : 8 ≤ L₁
  square_le : 432 ≤ D
  shift_bound : Real.sqrt (16 * shiftConstant a * (4 * 432)) ≤ D
  scale : ∀ L : ℕ, L₁ ≤ L → 2 ≤ weightScale L ∧ 1000000 / del ≤ weightScale L ∧
    48000 * CS * cellDecaySum (del / 2) ≤ weightScale L ∧ 32000000000000 * (D ^ 3 * CE ^ 6) ≤ weightScale L
theorem FlatConstants.one_le_curlConst {a del CS CE D : ℝ} {L₁ : ℕ}
    (hN : FlatConstants a del CS CE D L₁) : 1 ≤ D := by linarith [hN.square_le]
theorem weightScale_facts (L : ℕ) (hs : 2 ≤ weightScale L) : weightScale L ^ 5 ≤ (⌈weightScale L ^ 5⌉₊ : ℝ) +
    1 ∧ ((⌈weightScale L ^ 5⌉₊ : ℝ) + 1 ≤ Real.sqrt L) ∧ 2 * (⌈weightScale L ^ 5⌉₊ + 1) < 64 * L ∧
    ⌈weightScale L ^ 5⌉₊ ≤ L ∧ (((stripIndices ⌈weightScale L ^ 5⌉₊).card : ℕ) : ℝ) ≤ 20000 * weightScale L ^ 25 ∧
    1 ≤ Real.sqrt L ∧ 2 * Real.sqrt L ≤ L ∧ (⌈weightScale L ^ 5⌉₊ : ℝ) ≤ 2 * weightScale L ^ 5 := by
  have hν0 : 0 < weightScale L := by linarith
  rw [sqrt_blockSide_eq L]
  have hp : (L : ℝ) = weightScale L ^ 640 := (weightScale_pow L).symm
  set ν := weightScale L; set A := ⌈ν ^ 5⌉₊ with hAdef
  have hν1 : 1 ≤ ν := by linarith
  have h5 : 32 ≤ ν ^ 5 := by linarith [(pow_le_pow_left₀ (by norm_num) hs 5 : (2 : ℝ) ^ 5 ≤ ν ^ 5)]
  have hA1 : ν ^ 5 ≤ A := Nat.le_ceil _
  have hA2 : (A : ℝ) < ν ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h6 : 2 * ν ^ 5 ≤ ν ^ 6 := by rw [pow_succ' ν 5]; exact mul_le_mul_of_nonneg_right hs (by positivity)
  have h320 : ν ^ 6 ≤ ν ^ 320 := pow_le_pow_right₀ hν1 (by norm_num)
  have hAR : (A : ℝ) + 1 ≤ ν ^ 320 := by linarith
  have h2R : 2 ≤ ν ^ 320 := by linarith
  have hRL : 2 * ν ^ 320 ≤ (L : ℝ) := by
    rw [hp, show (640 : ℕ) = 320 + 320 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h2R (pow_nonneg hν0.le _)
  refine ⟨by linarith, hAR, ?_, ?_, ?_, by linarith, hRL, by linarith⟩
  · exact_mod_cast (show (2 : ℝ) * ((A : ℝ) + 1) < 64 * L by linarith)
  · exact_mod_cast (show (A : ℝ) ≤ L by linarith)
  · refine (Nat.cast_le.mpr (card_stripIndices A)).trans ?_; push_cast
    have b1 : 2 * (A : ℝ) + 1 ≤ 5 * ν ^ 5 := by linarith
    have b2 : (A : ℝ) ≤ 2 * ν ^ 5 := by linarith
    calc (2 * (A : ℝ) + 1) ^ 4 * (4 * (4 * A)) ≤ (5 * ν ^ 5) ^ 4 * (4 * (4 * (2 * ν ^ 5))) := by gcongr
      _ = 20000 * ν ^ 25 := by ring
-- The near and far sums spend different powers on coefficients and counting.
-- Retain r powers after absorbing the coefficient and the cost of counting.
private theorem retain_decay {ν d x : ℝ} (hν : 2 ≤ ν) (hd : 0 ≤ d)
    (k m n r : ℕ) (hx : x ≤ d * ν ^ k) (h : k + m + r ≤ n) : x * ν ^ m * (ν ^ n)⁻¹ ≤ d * (ν ^ r)⁻¹ := by
  have hν0 : 0 < ν := by linarith
  rw [mul_inv_le_iff₀ (pow_pos hν0 n), mul_right_comm d, le_mul_inv_iff₀ (pow_pos hν0 r)]
  calc
    _ ≤ d * ν ^ k * ν ^ m * ν ^ r := by gcongr
    _ = d * ν ^ (k + m + r) := by rw [pow_add, pow_add]; ring
    _ ≤ d * ν ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) hd
theorem chainEnergyOnCells_nonneg {a : ℝ} (ha : 0 < a) (B : FormChain F) (X : Set F.Cell) :
    0 ≤ chainEnergyOnCells a B X := (rawChainEnergy_nonneg ha.le B X).trans (rawChainEnergy_le a B X)
theorem curlSquareNear_of_isAxialResponse {a : ℝ} (c : F.Site F.top × Fin 4) (B : FormChain F) (W : LevelForm F F.depth)
    (ht : IsAxialResponse c B W) (Y : F.Cell) : curlSquareNear W Y = curlSquareNear (B F.depth) Y := by
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e he => by rw [ht.curl_eq p e he]
theorem sqrt_chainEnergyOnCells_le {a del CE : ℝ} (ha : 0 < a) (hCE : 1 ≤ CE) (B : FormChain F) (Y : F.Cell)
    (d : ℝ) (h : chainEnergyOnCells a B (cellBall Y 24) ≤ CE * Real.exp (-(2 * del * d))) :
    Real.sqrt (chainEnergyOnCells a B (cellBall Y 24)) ≤ CE * Real.exp (-(del * d)) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h.trans ?_⟩
  have e : Real.exp (-(2 * del * d)) = Real.exp (-(del * d)) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [e, mul_pow]; apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
theorem FlatConstants.curl_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁) (Y : F.Cell)
    {c : F.Site F.top × Fin 4} {B : FormChain F} {W : LevelForm F F.depth}
    (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (hf : IsFlatChain a c B)
    (ht : IsAxialResponse c B W) (y : F.Site F.depth) (hy : cellSupDist (enclosingCell y) Y ≤ 2)
    (i k : Fin 4) (hik : i < k) : |plaquetteCurl W y i k| ≤ D * (weightScale F.blockSide ^ 320)⁻¹ *
      Real.sqrt (chainEnergyOnCells a B (cellBall Y 24)) := by
  have h := hN.curl_bound F c B hodd hL₁ hcub hf Y y (i, k) (mem_orientedPlanes hik) hy
  rwa [← ht.curl_eq y (i, k) (mem_orientedPlanes hik), blockSide_rpow_neg_half F.blockSide] at h
theorem stripTotal_bounds {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁)
    (F : BlockFrame) (Y : F.Cell) (c : F.Site F.top × Fin 4) (B : FormChain F) (W : LevelForm F F.depth)
    (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (hf : IsFlatChain a c B)
    (ht : IsAxialResponse c B W) (A : ℕ) (hAL : A ≤ F.blockSide) :
    ∑ y ∈ blockFineSites Y, stripTotal A (curlMagnitudes W y) ^ 2 ≤
        (((stripIndices A).card : ℝ) * D) ^ 2 * Real.sqrt (chainEnergyOnCells a B (cellBall Y 24)) ^ 2 ∧
      ∀ y ∈ blockFineSites Y, stripTotal A (curlMagnitudes W y) ≤
        (((stripIndices A).card : ℝ) * (D * (weightScale F.blockSide ^ 320)⁻¹)) *
          Real.sqrt (chainEnergyOnCells a B (cellBall Y 24)) := by
  have hg := isAdmissible_of hodd hcub
  have he0 : 0 ≤ chainEnergyOnCells a B (cellBall Y 24) := chainEnergyOnCells_nonneg (one_pos.trans_le hN.coupling_ge) _ _
  have hD := hN.one_le_curlConst; refine ⟨?_, @fun y hy => ?_⟩
  · refine (sum_stripTotal_sq_le (blockFineSites Y) A (fun y => curlMagnitudes W y) _
      (sum_curlMagnitudes_sq_le hg W Y A hAL)).trans ?_
    rw [curlSquareNear_of_isAxialResponse (a := a) c B W ht Y, Real.sq_sqrt he0, mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have a1 := (curlSquareSumBound (by decide : 2 ≤ 4) hN.coupling_ge hodd (hN.side_ge.trans hL₁) hcub B Y).trans
      (mul_le_mul_of_nonneg_left (rawChainEnergy_le a B _) (by linarith))
    exact a1.trans (mul_le_mul_of_nonneg_right (show 432 ≤ D ^ 2 by nlinarith [hN.square_le]) he0)
  · rw [mul_assoc, stripTotal, ← nsmul_eq_mul]; refine Finset.sum_le_card_nsmul _ _ _ fun ι hι => ?_
    obtain ⟨hik, hv⟩ := strip_index hι; rw [curlMagnitudes, plaquetteCurl_swap, abs_neg]
    exact hN.curl_le Y hodd hL₁ hcub hf ht _ (enclosingCell_near hg Y y hy A hAL _ hv) _ _ hik
theorem prod_sqrt_energy_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁) (F : BlockFrame)
    (δ : ℝ) (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (B : Fin k → FormChain F) (hk6 : k ≤ 6)
    (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (hδ : 0 ≤ δ) (hδd : δ ≤ del / 64)
    (hf : ∀ i, IsFlatChain a (c i) (B i)) (hsd : 1000000 / del ≤ weightScale F.blockSide) : ∏ l, Real.sqrt
    (chainEnergyOnCells a (B l) (cellBall Y 24)) ≤ CE ^ 6 * (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
  have hCE := hN.one_le_energyConst; have hdel := hN.rate_pos
  have hLp := (isAdmissible_of hodd hcub).blockSide_pos
  have hGn0 : 0 < torusDecayFactor F.blockSide δ (bondSpan Y c) := torusDecayFactor_positive _ _ _
  have h1 : ∀ l ∈ (Finset.univ : Finset (Fin k)), Real.sqrt (chainEnergyOnCells a (B l) (cellBall Y 24)) ≤
    CE * Real.exp (-(del * cellSupDist Y (c l).1)) := fun l _ => sqrt_chainEnergyOnCells_le
    (one_pos.trans_le hN.coupling_ge) hCE (B l) Y _ (hN.energy_bound F (c l) (B l) hodd hL₁ hcub (hf l) Y)
  calc ∏ l, Real.sqrt (chainEnergyOnCells a (B l) (cellBall Y 24))
      ≤ ∏ l, (CE * Real.exp (-(del * cellSupDist Y (c l).1))) :=
        Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) h1
    _ = CE ^ k * Real.exp (-(del * ∑ l, (cellSupDist Y (c l).1 : ℝ))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]; simp
    _ ≤ CE ^ 6 * (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
        have b1 : CE ^ k ≤ CE ^ 6 := pow_le_pow_right₀ hCE hk6
        have b2 : ((bondSpan Y c : ℕ) : ℝ) ≤ 2 * ∑ l, (cellSupDist Y (c l).1 : ℝ) := by
          exact_mod_cast (bondSpan_le_twice_of_radius (y := Y) (c := c) cellSupDist_comm cellSupDist_triangle
            fun l => Finset.single_le_sum (f := fun l => cellSupDist Y (c l).1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
        have hn0 : (0 : ℝ) ≤ (bondSpan Y c : ℕ) := Nat.cast_nonneg _
        have b3 : Real.exp (-(del * ∑ l, (cellSupDist Y (c l).1 : ℝ))) ≤
            Real.exp (-(del * ((bondSpan Y c : ℕ) : ℝ) / 8)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have b4 : Real.exp (-(del * ((bondSpan Y c : ℕ) : ℝ) / 8)) ≤
            (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
          have := decayWeight_mul_exp_le_one F.blockSide hLp hδ hdel hδd hsd hn0
          have hE0 := Real.exp_pos (-(del * ((bondSpan Y c : ℕ) : ℝ) / 8))
          rwa [le_inv_comm₀ hE0 hGn0, inv_eq_one_div, le_div_iff₀ hE0]
        exact mul_le_mul b1 (b3.trans b4) (Real.exp_pos _).le (by positivity)
theorem slot_constant_le (L : ℕ) (CS cs : ℝ) (hs2 : 2 ≤ weightScale L) (hsT : 48000 * CS * cs ≤ weightScale L) :
    12000 * Real.sqrt L * (CS * (L : ℝ) ^ 3) * (4 * ((L : ℝ) ^ 4 * cs)) ≤ weightScale L ^ 6400 := by
  have hν0 : 0 < weightScale L := by linarith
  have hν1 : 1 ≤ weightScale L := by linarith
  rw [sqrt_blockSide_eq L, ← weightScale_pow L]
  generalize weightScale L = ν at *
  have e : 12000 * ν ^ 320 * (CS * (ν ^ 640) ^ 3) * (4 * ((ν ^ 640) ^ 4 * cs)) =
      (48000 * CS * cs) * ν ^ 4800 := by ring
  rw [e]
  calc _ ≤ ν * ν ^ 4800 := mul_le_mul_of_nonneg_right hsT (pow_nonneg hν0.le _)
    _ = ν ^ 4801 := by ring
    _ ≤ ν ^ 6400 := pow_le_pow_right₀ hν1 (by norm_num)
theorem sum_far_tuples_at_site_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁)
    (F : BlockFrame) (δ : ℝ) (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (B : Fin k → FormChain F)
    (W : Fin k → LevelForm F F.depth) (hk : 0 < k) (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide)
    (hcub : IsLargeCubicTorus F) (hδ : 0 ≤ δ) (hδd : δ ≤ del / 64) (hf : ∀ i, IsFlatChain a (c i) (B i))
    (ht : ∀ i, IsAxialResponse (c i) (B i) (W i))
    (A : ℕ) (hA1 : weightScale F.blockSide ^ 5 ≤ (A : ℝ) + 1) (hR1 : 1 ≤ Real.sqrt F.blockSide)
    (hRL : 2 * Real.sqrt F.blockSide ≤ F.blockSide) (y : F.Site F.depth) (hy : y ∈ blockFineSites Y) :
    ∑ b ∈ (Fintype.piFinset fun _ : Fin k => fineBonds F).filter
        (fun β => ¬ ∀ l, β l ∈ nearbyBonds A y),
      (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ *
        ∏ i, |localAxialGauge (Real.sqrt F.blockSide) y (W i) (b i).1 (b i).2| ≤
      4 * (weightScale F.blockSide ^ 64000)⁻¹ * (weightScale F.blockSide ^ 6400) ^ k *
        (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
  have hg := isAdmissible_of hodd hcub
  obtain ⟨hs2, hsd, hsT, -⟩ := hN.scale _ hL₁
  have hdel := hN.rate_pos; have hdel1 := hN.rate_le_one
  have hCS := hN.one_le_sizeConst
  have hslotT := slot_constant_le F.blockSide CS (cellDecaySum (del / 2)) hs2 hsT
  have hK (l : Fin k) (x i) : |W l x i| ≤
      CS * (F.blockSide : ℝ) ^ 3 * Real.exp (-(del * cellSupDist (enclosingCell x) (c l).1)) :=
    hN.response_bound F (c l) (B l) (W l) hodd hL₁ hcub (hf l) (ht l) x i
  have hK0 : 0 ≤ CS * (F.blockSide : ℝ) ^ 3 := by positivity
  let decay (l : Fin k) (b : F.Site F.depth × Fin 4) := Real.exp (-(del / 2 * cellSupDist (enclosingCell b.1) (c l).1))
  let V l b := 12000 * Real.sqrt F.blockSide * (CS * (F.blockSide : ℝ) ^ 3) * decay l b
  have hV (l b) : 0 ≤ V l b := by unfold V decay; positivity
  have hsum : ∑ β ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F), ∏ i, V i (β i) ≤
      (weightScale F.blockSide ^ 6400) ^ k := by
    rw [← Finset.prod_univ_sum]
    have hslot (l : Fin k) : ∑ b ∈ fineBonds F, V l b ≤ weightScale F.blockSide ^ 6400 := by
      unfold V; rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_exp_fineBonds_le (c l).1 (del / 2) hg (half_pos hdel)) (by positivity)).trans hslotT
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun l _ => Finset.sum_nonneg fun b _ => hV l b)
      (fun l _ => hslot l)
  have hG := torusDecayFactor_positive F.blockSide δ (bondSpan Y c)
  rw [mul_right_comm _ (_ ^ k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity)); rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun β hβ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun β _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hV i _))
  have hpt (l : Fin k) :
      |localAxialGauge (Real.sqrt F.blockSide) y (W l) (β l).1 (β l).2| ≤ decay l (β l) * V l (β l) := by
    refine (abs_localAxialGauge_le (W l) (c l).1 _ del hg hdel hdel1 hK0 (hK l) _ hR1 hRL y _ _).trans_eq ?_
    unfold V decay; rw [mul_left_comm (Real.exp _), ← Real.exp_add]; ring_nf
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => hpt l)
    (inv_nonneg.mpr (torusDecayFactor_positive _ _ _).le)).trans ?_
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (far_weight_le hg hk Y c hδ hdel hdel1 hδd hsd hs2 y hy A hA1 β hβ)
    (Finset.prod_nonneg fun i _ => hV i _)
theorem sum_nearby_add_far {k : ℕ} (A : ℕ) (y : F.Site F.depth) (f : (Fin k → F.Site F.depth × Fin 4) → ℝ) :
    ∑ b ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F), f b = ∑ b ∈ Fintype.piFinset
    (fun _ : Fin k => nearbyBonds A y), f b + ∑ b ∈ (Fintype.piFinset fun _ : Fin k => fineBonds F).filter
    (fun β => ¬ ∀ l, β l ∈ nearbyBonds A y), f b := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun β => ∀ l, β l ∈ nearbyBonds A y)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
  ext β; simp only [Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨And.right, fun h => ⟨fun l => (Finset.mem_filter.mp (h l)).1, h⟩⟩
theorem strip_ratio_le_one (ν M D : ℝ) (hν : 2 ≤ ν) (hM0 : 0 ≤ M) (hMb : M ≤ 20000 * ν ^ 25) (hD : 0 ≤ D)
    (h : 20000 * D ≤ ν) : M * (D * (ν ^ 320)⁻¹) ≤ 1 := by
  have bound := retain_decay hν zero_le_one 1 25 320 0 (x := 20000 * D) (by simpa using h) (by decide)
  calc
    _ ≤ 20000 * ν ^ 25 * (D * (ν ^ 320)⁻¹) := by gcongr
    _ = 20000 * D * ν ^ 25 * (ν ^ 320)⁻¹ := by ring
    _ ≤ 1 := by simpa using bound
/-- All local errors use at most three strip factors. Each also has a small
factor from a pointwise curl, a translation difference or the axial test. -/
theorem strip_totals_le (ν M N D CE Gi P : ℝ) (hν : 2 ≤ ν)
    (hM0 : 0 ≤ M) (hM : M ≤ 20000 * ν ^ 25) (hN0 : 0 ≤ N) (hN : N ≤ ν ^ 2560)
    (hD : 1 ≤ D) (hCE : 1 ≤ CE) (hGi : 0 ≤ Gi) (hP0 : 0 ≤ P) (hP : P ≤ CE ^ 6 * Gi)
    (hX : 32000000000000 * (D ^ 3 * CE ^ 6) ≤ ν) :
    (M * D) ^ 2 * (M * (D * (ν ^ 320)⁻¹)) * P ≤ 1 / 4 * (ν ^ 160)⁻¹ * Gi ∧
    M ^ 2 * (D * (ν ^ 317)⁻¹) * (2 * D + D * (ν ^ 317)⁻¹) * P ≤ 1 / 4 * (ν ^ 160)⁻¹ * Gi ∧
    (ν ^ 8320)⁻¹ * N * (4 * (D * (ν ^ 320)⁻¹)) ^ 2 * P ≤ 1 / 4 * (ν ^ 160)⁻¹ * Gi := by
  have hν1 : 1 ≤ ν := by linarith
  let X := 20000 * ν ^ 25 * D
  have hMD : M * D ≤ X := mul_le_mul_of_nonneg_right hM (by positivity)
  have hDX : 4 * D ≤ X := mul_le_mul_of_nonneg_right (by linarith [one_le_pow₀ hν1 (n := 25)]) (by positivity)
  have hX1 : 1 ≤ X := by linarith
  have hT : X ^ 3 * (ν ^ 317)⁻¹ * P ≤ 1 / 4 * (ν ^ 160)⁻¹ * Gi := by
    have h := retain_decay hν (show (0 : ℝ) ≤ 1 / 4 by norm_num) 1 75 317 160
      (x := 8000000000000 * (D ^ 3 * CE ^ 6)) (by rw [pow_one]; linarith only [hX]) (by decide)
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
    exact le_trans (le_of_eq (by unfold X; ring)) (mul_le_mul_of_nonneg_right h hGi)
  have hr (n : ℕ) : D * (ν ^ n)⁻¹ ≤ D := mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hν1))
  refine ⟨le_trans ?_ hT, le_trans ?_ hT, le_trans ?_ hT⟩
  · rw [show (M * D) ^ 2 * (M * (D * (ν ^ 320)⁻¹)) = (M * D) ^ 3 * (ν ^ 320)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hMD 3)
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ hν1 (by decide : 317 ≤ 320))) (by positivity)
      (by positivity)) hP0
  · have hs : 2 * D + D * (ν ^ 317)⁻¹ ≤ X := by linarith [hr 317]
    have hd := (mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by decide : 2 ≠ 0)) (sq_nonneg M)).trans
      ((mul_pow M D 2).symm.le.trans (pow_le_pow_left₀ (by positivity) hMD 2))
    rw [show M ^ 2 * (D * (ν ^ 317)⁻¹) * (2 * D + D * (ν ^ 317)⁻¹) =
      M ^ 2 * D * (2 * D + D * (ν ^ 317)⁻¹) * (ν ^ 317)⁻¹ by ring, pow_succ X 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hd hs (by positivity) (sq_nonneg X)) (by positivity)) hP0
  · have ht : (ν ^ 8320)⁻¹ * N ≤ (ν ^ 317)⁻¹ := by
      rw [mul_comm]; refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
      simpa using retain_decay hν zero_le_one 0 2560 8320 317 (x := 1) (by simp) (by decide)
    rw [mul_comm ((ν ^ 8320)⁻¹ * N)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (hr 320) (by norm_num : (0 : ℝ) ≤ 4)).trans hDX) 2).trans
        (pow_le_pow_right₀ hX1 (by decide : 2 ≤ 3))) ht (by positivity) (by positivity)) hP0

theorem far_total_le (ν N Gi : ℝ) (k : ℕ) (hν : 2 ≤ ν) (hN0 : 0 ≤ N) (hN : N ≤ ν ^ 2560) (hk : k ≤ 6)
    (hGi : 0 ≤ Gi) : N * (4 * (ν ^ 64000)⁻¹ * (ν ^ 6400) ^ k * Gi) ≤ 1 / 2 * (ν ^ 160)⁻¹ * Gi := by
  have hν1 : 1 ≤ ν := by linarith
  have hTk : (ν ^ 6400) ^ k ≤ ν ^ 38400 := by rw [← pow_mul]; exact pow_le_pow_right₀ hν1 (by omega)
  have bound := retain_decay hν (show (0 : ℝ) ≤ 1 / 2 by norm_num) 3 40960 64000 160
    (x := 4) (by linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hν 3]) (by decide)
  calc
    _ ≤ ν ^ 2560 * (4 * (ν ^ 64000)⁻¹ * ν ^ 38400 * Gi) := by gcongr ?_ * (_ * ?_ * _)
    _ = 4 * ν ^ 40960 * (ν ^ 64000)⁻¹ * Gi := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound hGi
theorem card_blockFineSites_le_pow (h : IsAdmissible F) (Y : F.Cell) :
    ((blockFineSites Y).card : ℝ) ≤ weightScale F.blockSide ^ 2560 := by
  rw [show (2560 : ℕ) = 640 * 4 by decide, pow_mul, weightScale_pow]; exact_mod_cast card_blockFineSites_le h Y
theorem plain_total_le (ν M D CE Gi P : ℝ) (hν : 2 ≤ ν) (hM0 : 0 ≤ M) (hMb : M ≤ 20000 * ν ^ 25)
    (hD : 1 ≤ D) (hCE : 1 ≤ CE) (hGi : 0 ≤ Gi) (hP : P ≤ CE ^ 6 * Gi) :
    (M * D) ^ 2 * P + 1 / 2 * (ν ^ 160)⁻¹ * Gi ≤ (400000000 * D ^ 2 * CE ^ 6 + 1) * ν ^ 50 * Gi := by
  have hν1 : 1 ≤ ν := by linarith
  have b3 : 1 / 2 * (ν ^ 160)⁻¹ ≤ ν ^ 50 := by
    linarith [(inv_le_one_of_one_le₀ (one_le_pow₀ hν1) : (ν ^ 160)⁻¹ ≤ 1), (one_le_pow₀ hν1 : 1 ≤ ν ^ 50)]
  calc
    _ ≤ (20000 * ν ^ 25 * D) ^ 2 * (CE ^ 6 * Gi) + ν ^ 50 * Gi := by
      refine add_le_add ((mul_le_mul_of_nonneg_left hP (sq_nonneg _)).trans ?_) (mul_le_mul_of_nonneg_right b3 hGi)
      gcongr
    _ = _ := by ring
theorem multilinear_sum_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁)
    (F : BlockFrame) (δ : ℝ) (Y : F.Cell) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4) (B : Fin k → FormChain F)
    (W : Fin k → LevelForm F F.depth) (hk2 : 2 ≤ k) (hk6 : k ≤ 6) (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide)
    (hcub : IsLargeCubicTorus F) (hδ : 0 < δ) (hδd : δ ≤ del / 64) (hf : ∀ i, IsFlatChain a (c i) (B i))
    (ht : ∀ i, IsAxialResponse (c i) (B i) (W i)) :
    ∑ y ∈ blockFineSites Y, ∑ b ∈ Fintype.piFinset (fun _ : Fin k => fineBonds F),
      (torusDecayFactor F.blockSide δ (bondSpan y b))⁻¹ *
        ∏ i, |localAxialGauge (Real.sqrt F.blockSide) y (W i) (b i).1 (b i).2| ≤
      (if k = 2 then (400000000 * D ^ 2 * CE ^ 6 + 1) * weightScale F.blockSide ^ 50
        else (weightScale F.blockSide ^ 160)⁻¹) / torusDecayFactor F.blockSide δ (bondSpan Y c) := by
  have hg := isAdmissible_of hodd hcub
  obtain ⟨hs2, hsd, hsT, hsX⟩ := hN.scale _ hL₁
  obtain ⟨hA1, hAR, hA64, hAL, hM, hR1, hRL, -⟩ := weightScale_facts F.blockSide hs2
  have hCE := hN.one_le_energyConst
  have hD := hN.one_le_curlConst
  have hGn0 : 0 < torusDecayFactor F.blockSide δ (bondSpan Y c) := torusDecayFactor_positive _ _ _
  have hGi : 0 ≤ (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by positivity
  generalize ⌈weightScale F.blockSide ^ 5⌉₊ = A at *
  have hM0 : (0 : ℝ) ≤ (stripIndices A).card := Nat.cast_nonneg _
  have hX1 : D ≤ D ^ 3 * CE ^ 6 := (le_self_pow₀ hD (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hCE))
  have hτ1 := strip_ratio_le_one (weightScale F.blockSide) ((stripIndices A).card) D hs2 hM0 hM
    (by linarith) (by linarith)
  have hs (l) := stripTotal_bounds hN F Y (c l) (B l) (W l) hodd hL₁ hcub (hf l) (ht l) A hAL
  have hnear := sum_prod_le_of_two_square_means (blockFineSites Y) (k := k)
    (if k = 2 then 0 else 1) (by split <;> omega)
    (fun l y => stripTotal A (curlMagnitudes (W l) y)) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun l => Real.sqrt (chainEnergyOnCells a (B l) (cellBall Y 24)))
    (fun l => Real.sqrt_nonneg _) (((stripIndices A).card : ℝ) * D)
    (((stripIndices A).card : ℝ) * (D * (weightScale F.blockSide ^ 320)⁻¹)) (by positivity) (by positivity) hτ1
    (fun l => (hs l).1) (fun l => (hs l).2)
  have hprod := prod_sqrt_energy_le hN F δ Y k c B hk6 hodd hL₁ hcub hδ.le hδd hf hsd
  have hfarAll := far_total_le (weightScale F.blockSide) ((blockFineSites Y).card) _ k hs2 (Nat.cast_nonneg _)
    (card_blockFineSites_le_pow hg Y) hk6 hGi
  calc _ ≤ ∑ y ∈ blockFineSites Y, (∏ l, stripTotal A (curlMagnitudes (W l) y) +
        4 * (weightScale F.blockSide ^ 64000)⁻¹ * (weightScale F.blockSide ^ 6400) ^ k *
          (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹) := by
        refine Finset.sum_le_sum fun y hy => ?_; rw [sum_nearby_add_far A y]
        refine add_le_add ?_ (sum_far_tuples_at_site_le hN F δ Y k c B W (by omega)
          hodd hL₁ hcub hδ.le hδd hf ht A hA1 hR1 hRL y hy)
        let U (l : Fin k) (b : F.Site F.depth × Fin 4) :=
          |localAxialGauge (Real.sqrt F.blockSide) y (W l) b.1 b.2|
        refine le_trans (b := ∑ b ∈ Fintype.piFinset (fun _ : Fin k => nearbyBonds A y), ∏ l, U l (b l))
          (Finset.sum_le_sum fun b _ => mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (inv_le_one_of_one_le₀ (one_le_decayWeight _ hδ.le (Nat.cast_nonneg _)))) ?_
        rw [← Finset.prod_univ_sum]
        exact Finset.prod_le_prod₀ (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          fun l _ => sum_nearbyBonds_abs_localAxialGauge_le hg _ (W l) y A hAR hA64
    _ = ∑ y ∈ blockFineSites Y, ∏ l, stripTotal A (curlMagnitudes (W l) y) +
        ((blockFineSites Y).card : ℝ) * (4 * (weightScale F.blockSide ^ 64000)⁻¹ *
          (weightScale F.blockSide ^ 6400) ^ k * (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        rw [div_eq_mul_inv]; refine (add_le_add hnear hfarAll).trans ?_
        by_cases hk : k = 2
        · simp only [if_pos hk, pow_zero, mul_one]
          exact plain_total_le (weightScale F.blockSide) ((stripIndices A).card) D CE _ _ hs2 hM0 hM hD hCE hGi hprod
        · simp only [if_neg hk, pow_one]
          have hsmall := (strip_totals_le (weightScale F.blockSide) ((stripIndices A).card)
            ((blockFineSites Y).card) D CE _ (∏ l, Real.sqrt (chainEnergyOnCells a (B l) (cellBall Y 24))) hs2 hM0 hM
            (Nat.cast_nonneg _) (card_blockFineSites_le_pow hg Y) hD hCE hGi
            (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hprod hsX).1
          have hq : (0 : ℝ) ≤ (weightScale F.blockSide ^ 160)⁻¹ *
              (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by positivity
          linarith only [hsmall, hq]
def curlIncrements (W : LevelForm F F.depth) (y : F.Site F.depth) : (Fin 4 → ℤ) → Fin 4 → Fin 4 → ℝ :=
  fun v i k => |plaquetteCurl W (y + siteOfCoords F.depth v) k i - plaquetteCurl W y k i|
theorem sum_curlIncrements_sq_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁)
    (F : BlockFrame) (Y : F.Cell) (c : F.Site F.top × Fin 4) (B : FormChain F) (W : LevelForm F F.depth)
    (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (hf : IsFlatChain a c B)
    (ht : IsAxialResponse c B W) (A : ℕ) (hAL : A ≤ F.blockSide) (v : Fin 4 → ℤ) (i k : Fin 4) (hik : i < k)
    (hv : ∀ l, |v l| ≤ (A : ℤ)) : ∑ y ∈ blockFineSites Y, curlIncrements W y v i k ^ 2 ≤
      D * ((A : ℝ) / F.blockSide) * chainEnergyOnCells a B (cellBall Y 24) := by
  have hg := isAdmissible_of hodd hcub
  have hterm (y) : curlIncrements W y v i k ^ 2 =
      (plaquetteCurl (B F.depth) (y + siteOfCoords F.depth v) i k - plaquetteCurl (B F.depth) y i k) ^ 2 := by
    simp only [curlIncrements, sq_abs]
    have e1 := ht.curl_eq (y + siteOfCoords F.depth v) (i, k) (mem_orientedPlanes hik)
    have e2 := ht.curl_eq y (i, k) (mem_orientedPlanes hik); simp only at e1 e2
    rw [plaquetteCurl_swap W (y + siteOfCoords F.depth v) k i, plaquetteCurl_swap W y k i, e1, e2]; ring
  let E := rawChainEnergyOnCells a B (cellBall Y 24)
  let S := ∑ y ∈ blockFineSites Y, curlIncrements W y v i k ^ 2
  have hE : 0 ≤ E := rawChainEnergy_nonneg (zero_le_one.trans hN.coupling_ge) _ _
  have hs : 0 ≤ shiftConstant a := by unfold shiftConstant; positivity
  have hglobal : S ≤ 16 * shiftConstant a * ((A : ℝ) / F.blockSide) ^ 2 := by
    refine le_trans ?_ (global_curl_shift hN.coupling_ge hodd (hN.side_ge.trans hL₁) hcub hf v A hv); unfold S
    refine (Finset.sum_le_sum (fun y _ => ?_)).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x _ => mem_sitesOfCells hg x) (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [hterm]
    exact Finset.single_le_sum (s := orientedPlanes) (a := (i, k))
      (f := fun e : Fin 4 × Fin 4 => (plaquetteCurl (B F.depth) (y + siteOfCoords F.depth v) e.1 e.2 -
        plaquetteCurl (B F.depth) y e.1 e.2) ^ 2)
      (fun e _ => sq_nonneg (plaquetteCurl (B F.depth) (y + siteOfCoords F.depth v) e.1 e.2 -
        plaquetteCurl (B F.depth) y e.1 e.2)) (mem_orientedPlanes hik)
  have hlocal : S ≤ 4 * 432 * E := by
    have ht' := (curlSquareNear_of_isAxialResponse (a := a) c B W ht Y).le.trans
      (curlSquareSumBound (by decide : 2 ≤ 4) hN.coupling_ge hodd (hN.side_ge.trans hL₁) hcub B Y)
    have hu := sum_curlMagnitudes_sq_le hg W Y A hAL
    refine le_trans (b := ∑ y ∈ blockFineSites Y,
        (2 * curlMagnitudes W y v i k ^ 2 + 2 * curlMagnitudes W y 0 i k ^ 2)) ?_ ?_
    · refine Finset.sum_le_sum fun y _ => ?_
      simp only [curlIncrements, curlMagnitudes, GaugeFixing.siteOfCoords_zero, add_zero, sq_abs]
      nlinarith only [sq_nonneg (plaquetteCurl W (y + siteOfCoords F.depth v) k i + plaquetteCurl W y k i)]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold E; linarith only [(hu v i k hik hv).trans ht', (hu 0 i k hik (by simp)).trans ht']
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans (b := Real.sqrt (16 * shiftConstant a * (4 * 432)) * ((A : ℝ) / F.blockSide) * Real.sqrt E) ?_
    (mul_le_mul (mul_le_mul_of_nonneg_right hN.shift_bound (by positivity))
      (le_add_of_nonneg_left hE) (Real.sqrt_nonneg _) (by have := hN.one_le_curlConst; positivity))
  apply le_of_sq_le_sq _ (by positivity); rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hE]
  nlinarith only [mul_le_mul hglobal hlocal hS (by positivity)]
theorem sum_piFinset_two {α : Type} [DecidableEq α] (S : Finset α) (f : α → α → ℝ) :
    ∑ β ∈ Fintype.piFinset (fun _ : Fin 2 => S), f (β 0) (β 1) = ∑ b ∈ S, ∑ b' ∈ S, f b b' := by
  rw [← Finset.sum_product']; refine Finset.sum_equiv (finTwoArrowEquiv α) (fun β => ?_) (fun _ _ => rfl)
  simp [Fintype.mem_piFinset, Fin.forall_fin_two]
theorem abs_near_pairs_sub_le (h : IsAdmissible F) (R : ℝ) (A : ℕ) (y : F.Site F.depth) (hAR : (A : ℝ) + 1 ≤ R)
    (hA64 : 2 * (A + 1) < 64 * F.blockSide) (q : F.Site F.depth × Fin 4 → F.Site F.depth × Fin 4 → ℝ) (E : ℝ)
    (hE : 0 ≤ E) (hq : ∀ b b', |q b b'| ≤ E) (W₀ W₁ : LevelForm F F.depth) :
    |∑ b ∈ nearbyBonds A y, ∑ b' ∈ nearbyBonds A y,
        q b b' * localAxialGauge R y W₀ b.1 b.2 * localAxialGauge R y W₁ b'.1 b'.2 -
      ∑ b ∈ nearbyBonds A y, ∑ b' ∈ nearbyBonds A y,
        q b b' * axialGaugePotential y (fun μ ν => plaquetteCurl W₀ y μ ν) b.1 b.2 *
          axialGaugePotential y (fun μ ν => plaquetteCurl W₁ y μ ν) b'.1 b'.2| ≤
      E * (stripTotal A (curlIncrements W₀ y) * stripTotal A (curlMagnitudes W₁ y) +
        (stripTotal A (curlMagnitudes W₀ y) + stripTotal A (curlIncrements W₀ y)) *
          stripTotal A (curlIncrements W₁ y)) := by
  let U (W : LevelForm F F.depth) (b : F.Site F.depth × Fin 4) := localAxialGauge R y W b.1 b.2
  let X (W : LevelForm F F.depth) (b : F.Site F.depth × Fin 4) :=
    axialGaugePotential y (fun μ ν => plaquetteCurl W y μ ν) b.1 b.2
  let D (W : LevelForm F F.depth) b := U W b - X W b
  have mag W : ∑ b ∈ nearbyBonds A y, |U W b| ≤ stripTotal A (curlMagnitudes W y) :=
    sum_nearbyBonds_abs_localAxialGauge_le h R W y A hAR hA64
  have inc W : ∑ b ∈ nearbyBonds A y, |D W b| ≤ stripTotal A (curlIncrements W y) :=
    sum_nearbyBonds_abs_sub_le h R W y A hAR hA64 (plaquetteCurl W y)
  have aux (u v : F.Site F.depth × Fin 4 → ℝ) {s t : ℝ}
      (hu : ∑ b ∈ nearbyBonds A y, |u b| ≤ s) (hv : ∑ b ∈ nearbyBonds A y, |v b| ≤ t) :
      |∑ b ∈ nearbyBonds A y, ∑ b' ∈ nearbyBonds A y, q b b' * u b * v b'| ≤ E * (s * t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity)
      ((show 0 ≤ ∑ b ∈ nearbyBonds A y, |u b| by positivity).trans hu)) hE)
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
    rw [abs_mul, abs_mul, ← mul_assoc]; gcongr
    exact hq b b'
  have x0 : ∑ b ∈ nearbyBonds A y, |X W₀ b| ≤
      stripTotal A (curlMagnitudes W₀ y) + stripTotal A (curlIncrements W₀ y) := by
    refine le_trans ?_ (add_le_add (mag W₀) (inc W₀)); rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_; simpa [D] using abs_sub (U W₀ b) (U W₀ b - X W₀ b)
  rw [mul_add]; refine le_trans ?_ (add_le_add (aux _ _ (inc W₀) (mag W₁)) (aux _ _ x0 (inc W₁)))
  refine le_trans (le_of_eq ?_) (abs_add_le _ _); congr 1
  simp only [D, U, X, mul_sub, sub_mul, Finset.sum_sub_distrib]; ring
theorem shift_rate_le (ν A L D : ℝ) (hν : 2 ≤ ν) (hL : L = ν ^ 640) (hA0 : 0 ≤ A) (hA : A ≤ 2 * ν ^ 5)
    (hD : 1 ≤ D) : D * (A / L) ≤ (D * (ν ^ 317)⁻¹) ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have h0L : 0 ≤ L := hL.symm ▸ pow_nonneg hν0.le 640
  have e : (D * (ν ^ 317)⁻¹) ^ 2 = D ^ 2 * (ν ^ 634)⁻¹ := by rw [mul_pow, inv_pow, ← pow_mul]
  rw [e]; refine mul_le_mul (show D ≤ D ^ 2 by nlinarith) ?_ (div_nonneg hA0 h0L) (sq_nonneg _)
  have bound := retain_decay hν zero_le_one 1 5 640 634 (x := 2) (by simpa using hν) (by decide)
  rw [hL, div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_right hA (by positivity)).trans (by simpa using bound)
theorem bilinear_sum_le {a del CS CE D : ℝ} {L₁ : ℕ} (hN : FlatConstants a del CS CE D L₁)
    (F : BlockFrame) (δ E : ℝ) (Y : F.Cell) (c : Fin 2 → F.Site F.top × Fin 4) (B : Fin 2 → FormChain F)
    (W : Fin 2 → LevelForm F F.depth) (q : F.Site F.depth → F.Site F.depth × Fin 4 → F.Site F.depth × Fin 4 → ℝ)
    (hodd : Odd F.blockSide) (hL₁ : L₁ ≤ F.blockSide) (hcub : IsLargeCubicTorus F) (hδ : 0 < δ)
    (hδd : δ ≤ del / 64) (hE : 0 ≤ E)
    (hf : ∀ i, IsFlatChain a (c i) (B i)) (ht : ∀ i, IsAxialResponse (c i) (B i) (W i))
    (hq0 : ∀ y, bondPairing (q y) (W 0) (W 1) = bondPairing (q y) (localAxialGauge (Real.sqrt F.blockSide) y (W 0))
        (localAxialGauge (Real.sqrt F.blockSide) y (W 1)))
    (hq1 : ∀ y b b', |q y b b'| ≤ E / torusDecayFactor F.blockSide δ (bondSpan y ![b, b']))
    (hq2 : ∀ y, SmallAxialTest y (q y) E) : |∑ y ∈ blockFineSites Y, bondPairing (q y) (W 0) (W 1)| ≤
      (weightScale F.blockSide ^ 160)⁻¹ * E / torusDecayFactor F.blockSide δ (bondSpan Y c) := by
  have hg := isAdmissible_of hodd hcub
  obtain ⟨hs2, hsd, hsT, hsX⟩ := hN.scale _ hL₁
  obtain ⟨hA1, hAR, hA64, hAL, hM, hR1, hRL, hAν⟩ := weightScale_facts F.blockSide hs2
  have hCE := hN.one_le_energyConst
  have hD := hN.one_le_curlConst
  have hGn0 : 0 < torusDecayFactor F.blockSide δ (bondSpan Y c) := torusDecayFactor_positive _ _ _
  have hGi : 0 ≤ (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by positivity
  generalize ⌈weightScale F.blockSide ^ 5⌉₊ = A at *
  have hM0 : (0 : ℝ) ≤ (stripIndices A).card := Nat.cast_nonneg _
  have hLr : (F.blockSide : ℝ) = weightScale F.blockSide ^ 640 := (weightScale_pow F.blockSide).symm
  have hdr := shift_rate_le (weightScale F.blockSide) A F.blockSide D hs2 hLr (Nat.cast_nonneg _) hAν hD
  set e : Fin 2 → ℝ := fun l => chainEnergyOnCells a (B l) (cellBall Y 24) with he
  have he0 (l) : 0 ≤ e l := chainEnergyOnCells_nonneg (one_pos.trans_le hN.coupling_ge) _ _
  set g : Fin 2 → ℝ := fun l => Real.sqrt (e l) with hgdef; have hg0 (l) : 0 ≤ g l := Real.sqrt_nonneg _
  set M : ℝ := ((stripIndices A).card : ℝ) with hMdef
  set r := D * (weightScale F.blockSide ^ 317)⁻¹ with hr
  have hs (l) : ∑ y ∈ blockFineSites Y, stripTotal A (curlMagnitudes (W l) y) ^ 2 ≤ (M * D * g l) ^ 2 := by
    have := (stripTotal_bounds hN F Y (c l) (B l) (W l) hodd hL₁ hcub (hf l) (ht l) A hAL).1
    rwa [mul_pow (M * D)]
  have hd (l) : ∑ y ∈ blockFineSites Y, stripTotal A (curlIncrements (W l) y) ^ 2 ≤ (M * r * g l) ^ 2 := by
    have a1 := sum_stripTotal_sq_le (blockFineSites Y) A (fun y => curlIncrements (W l) y)
      (D * ((A : ℝ) / F.blockSide) * e l) (fun v i k hik hv => sum_curlIncrements_sq_le hN F Y
      (c l) (B l) (W l) hodd hL₁ hcub (hf l) (ht l) A hAL v i k hik hv)
    refine a1.trans ?_; rw [mul_pow (M * r), mul_pow M r, Real.sq_sqrt (he0 l)]
    rw [mul_assoc (M ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdr (he0 l)) (sq_nonneg _)
  have hprod : g 0 * g 1 ≤ CE ^ 6 * (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹ := by
    have := prod_sqrt_energy_le hN F δ Y 2 c B (by norm_num) hodd hL₁ hcub hδ.le hδd hf hsd
    rwa [Fin.prod_univ_two] at this
  have hs0 (l) : 0 ≤ M * D * g l := mul_nonneg (by positivity) (hg0 l)
  have hd0 (l) : 0 ≤ M * r * g l := mul_nonneg (by positivity) (hg0 l)
  have hsum01 := sum_mul_le_of_sq (hd 0) (hs 1) (hd0 0) (hs0 1)
  have hsum10 := sum_mul_le_of_sq (hs 0) (hd 1) (hs0 0) (hd0 1)
  have hsum11 := sum_mul_le_of_sq (hd 0) (hd 1) (hd0 0) (hd0 1)
  have hP0 := mul_nonneg (hg0 0) (hg0 1)
  obtain ⟨-, hN1, hN2⟩ := strip_totals_le (weightScale F.blockSide) M ((blockFineSites Y).card)
    D CE _ _ hs2 hM0 hM (Nat.cast_nonneg _) (card_blockFineSites_le_pow hg Y) hD hCE hGi hP0 hprod hsX
  have hN3 := far_total_le (weightScale F.blockSide) ((blockFineSites Y).card) _ 2 hs2 (Nat.cast_nonneg _)
    (card_blockFineSites_le_pow hg Y) (by norm_num) hGi
  have hpt (y) (hy : y ∈ blockFineSites Y) : |bondPairing (q y) (W 0) (W 1)| ≤
        E * (stripTotal A (curlIncrements (W 0) y) * stripTotal A (curlMagnitudes (W 1) y) +
          (stripTotal A (curlMagnitudes (W 0) y) + stripTotal A (curlIncrements (W 0) y)) *
            stripTotal A (curlIncrements (W 1) y)) +
        (weightScale F.blockSide ^ 8320)⁻¹ * E * ((4 * (D * (weightScale F.blockSide ^ 320)⁻¹ * g 0)) *
           (4 * (D * (weightScale F.blockSide ^ 320)⁻¹ * g 1))) +
        E * (4 * (weightScale F.blockSide ^ 64000)⁻¹ * (weightScale F.blockSide ^ 6400) ^ 2 *
          (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹) := by
    have hν1 : 1 ≤ weightScale F.blockSide := le_trans (by norm_num) hs2
    let R := Real.sqrt (F.blockSide : ℝ)
    have hqE (b) (b') : |q y b b'| ≤ E :=
      (hq1 y b b').trans (div_le_self hE (one_le_decayWeight _ hδ.le (Nat.cast_nonneg _)))
    let U (l : Fin 2) (b : F.Site F.depth × Fin 4) := localAxialGauge R y (W l) b.1 b.2
    have e0 : bondPairing (q y) (W 0) (W 1) = ∑ b ∈ fineBonds F, ∑ b' ∈ fineBonds F, q y b b' * U 0 b * U 1 b' := hq0 y
    have hpairs (s : Finset (F.Site F.depth × Fin 4)) := sum_piFinset_two s (fun b b' => q y b b' * U 0 b * U 1 b')
    rw [e0, ← hpairs, sum_nearby_add_far A y, hpairs]
    let Far := ∑ β ∈ (Fintype.piFinset fun _ : Fin 2 => fineBonds F).filter
      (fun β => ¬ ∀ l, β l ∈ nearbyBonds A y), q y (β 0) (β 1) * U 0 (β 0) * U 1 (β 1)
    let NN := ∑ b ∈ nearbyBonds A y, ∑ b' ∈ nearbyBonds A y, q y b b' * U 0 b * U 1 b'
    let X : Fin 2 → F.Site F.depth × Fin 4 → ℝ := fun l b =>
      axialGaugePotential y (fun μ ν => plaquetteCurl (W l) y μ ν) b.1 b.2
    let NX := ∑ b ∈ nearbyBonds A y, ∑ b' ∈ nearbyBonds A y, q y b b' * X 0 b * X 1 b'
    have hfar : |Far| ≤ E * (4 * (weightScale F.blockSide ^ 64000)⁻¹ * (weightScale F.blockSide ^ 6400) ^ 2 *
        (torusDecayFactor F.blockSide δ (bondSpan Y c))⁻¹) := by
      have hmain := sum_far_tuples_at_site_le hN F δ Y 2 c B W (by norm_num) hodd hL₁ hcub hδ.le hδd hf ht A hA1
        hR1 hRL y hy
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain hE); rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      have e1 : (![β 0, β 1] : Fin 2 → F.Site F.depth × Fin 4) = β := funext fun l => by
        fin_cases l <;> rfl
      have h1 := hq1 y (β 0) (β 1); rw [e1] at h1
      rw [Fin.prod_univ_two, abs_mul, abs_mul, mul_assoc, ← mul_assoc E, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hnear : |NN - NX| ≤ _ := abs_near_pairs_sub_le hg R A y hAR hA64 (q y) E hE hqE (W 0) (W 1)
    have hA : 1 ≤ A := by
      have : 2 ≤ weightScale F.blockSide ^ 5 := hs2.trans (le_self_pow₀ hν1 (by decide))
      exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
    have hsq : (A : ℝ) ^ 2 ≤ F.blockSide := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg F.blockSide)]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hp : (F.blockSide : ℝ) ≤ ((A : ℝ) + 1) ^ 128 :=
      le_trans (le_of_eq (show (F.blockSide : ℝ) = (weightScale F.blockSide ^ 5) ^ 128 by
        rw [← pow_mul]; exact (weightScale_pow F.blockSide).symm)) (pow_le_pow_left₀ (by positivity) hA1 _)
    have hcell : cellSupDist (enclosingCell y) Y ≤ 2 :=
      (enclosingCell_of_mem Y y hy).symm ▸ (by simp [cellSupDist, ZMod.valMinAbs_zero])
    have hsum := hq2 y A hA hsq hp (fun μ ν => plaquetteCurl (W 0) y μ ν) (fun μ ν => plaquetteCurl (W 1) y μ ν)
      (fun μ ν => plaquetteCurl_swap _ _ _ _) (fun μ ν => plaquetteCurl_swap _ _ _ _)
      _ _ (by positivity) (by positivity)
      (hN.curl_le Y hodd hL₁ hcub (hf 0) (ht 0) y hcell) (hN.curl_le Y hodd hL₁ hcub (hf 1) (ht 1) y hcell)
    rw [show (F.blockSide : ℝ) ^ 13 = weightScale F.blockSide ^ 8320 by
      rw [← weightScale_pow F.blockSide, ← pow_mul]] at hsum
    have hNN2 : |NN| ≤ |NN - NX| + |NX| := by linarith only [abs_sub_abs_le_abs_sub NN NX]
    exact le_trans (b := |NN| + |Far|) (abs_add_le _ _) (add_le_add (hNN2.trans (add_le_add hnear hsum)) hfar)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  simp only [add_mul, mul_add E, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left hN1 hE, mul_le_mul_of_nonneg_left hN2 hE,
    mul_le_mul_of_nonneg_left hsum01 hE, mul_le_mul_of_nonneg_left hsum10 hE, mul_le_mul_of_nonneg_left hsum11 hE,
    mul_le_mul_of_nonneg_left hN3 hE]
theorem blockSide_rpow_fifty (L : ℕ) : (L : ℝ) ^ (50 / 640 : ℝ) = weightScale L ^ 50 := by
  rw [weightScale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
theorem le_weightScale_of_le {ν₀ : ℝ} {L : ℕ} (h : ⌈ν₀⌉₊ ^ 640 ≤ L) : ν₀ ≤ weightScale L := by
  have hs0 : 0 ≤ weightScale L := by unfold weightScale; positivity
  apply (Nat.le_ceil ν₀).trans
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hs0 (show 640 ≠ 0 by decide), weightScale_pow]; exact_mod_cast h
end YangMills.Construction.ColdStepAtMirrorFrames.FlatResponseSums

/-- One choice of constants and side threshold for all flat response estimates. -/
def YangMills.Construction.ColdStepAtMirrorFrames.FlatResponseSumBounds : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (del CS CE D : ℝ)
    (L₁ : ℕ), YangMills.Construction.ColdStepAtMirrorFrames.FlatResponseSums.FlatConstants a del CS CE D L₁

namespace YangMills.Construction.ColdStepAtMirrorFrames.TorusCells
theorem cubicTorusCellGeometry : CubicTorusCellGeometry := by
  refine ⟨@fun F h1 h2 => ?_, @fun r hr => ?_⟩
  · exact ⟨fun _ x y => FlatResponseSums.siteSupDist_comm x y,
      fun _ x y z => LumpContours.FrameDistance.supDist_triangle x y z,
      FlatResponseSums.cellSupDist_comm, FlatResponseSums.cellSupDist_triangle,
      FlatResponseSums.blockSide_mul_cellSupDist_le (FlatResponseSums.isAdmissible_of h1 h2)⟩
  · refine ⟨4 * FlatResponseSums.cellDecaySum r, by have := FlatResponseSums.cellDecaySum_pos hr; positivity, ?_⟩
    intro F h1 h2 z
    exact (FlatResponseSums.sum_exp_fineBonds_le z r (FlatResponseSums.isAdmissible_of h1 h2) hr).trans_eq (by ring)
end YangMills.Construction.ColdStepAtMirrorFrames.TorusCells
end
