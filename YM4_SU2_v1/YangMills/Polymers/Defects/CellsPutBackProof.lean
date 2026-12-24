import YangMills.Foundations.Analysis.RealClamping
import YangMills.Polymers.Defects.CostOnWholeCellsIsTheLeastAction
import YangMills.Polymers.Chains.ComparisonOfAgreeingPairsProof
import YangMills.Polymers.Defects.ReferenceReadsItsDataNearbyProof
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction
namespace Reinsertion
open BlockAverages LumpContours CellTerms
variable {F : BlockFrame}
def FarFrom (D : Finset F.Cell) (m : ℕ) (v : F.Cell) : Prop := ∀ d ∈ D, m < cellSupDist v d
theorem FarFrom.of_dist_le {D : Finset F.Cell} {m k : ℕ} {v w : F.Cell} (h : FarFrom D (m + k) v)
    (hw : cellSupDist v w ≤ k) : FarFrom D m w := fun d hd => by
  have h1 := h d hd
  have h2 := BlockAverages.PatchLocality.cellSupDist_triangle v w d; omega
theorem FarFrom.mono {D : Finset F.Cell} {m k : ℕ} {v : F.Cell} (h : FarFrom D m v) (hk : k ≤ m) : FarFrom D k v :=
  fun d hd => lt_of_le_of_lt hk (h d hd)
theorem mem_of_farFrom_sdiff {S S₁ : Finset F.Cell} {v : F.Cell} {m : ℕ} (hv : v ∈ S)
    (h : FarFrom (S \ S₁) m v) : v ∈ S₁ := Decidable.byContradiction fun hc => by
  have := h v (Finset.mem_sdiff.2 ⟨hv, hc⟩); rw [BlockLines.cellSupDist_self] at this; omega
-- Remove the union of the tents around the missing cells. The complement
-- vanishes up to radius 200, and is already one beyond radius 202.
def cutoff (D : Finset F.Cell) (x : F.Site 0) : ℝ :=
  if hd : D.Nonempty then D.inf' hd (fun d => 1 - Offsets.tentCutoff F d 202 0 x) else 1
private theorem cutoff_isCutoff (hodd : Odd F.blockSide) (D : Finset F.Cell) :
    CoordinateCutoffs.IsCutoff (F := F) (fun _ x => cutoff D (baseSite x)) := by
  have ht (d : F.Cell) := CoordinateCutoffs.tentCutoff_isCutoff hodd.pos d 202
  by_cases h : D.Nonempty
  · have le (x : F.Site 0) {d : F.Cell} (hd : d ∈ D) : cutoff D x ≤ 1 - Offsets.tentCutoff F d 202 0 x := by
      rw [cutoff, dif_pos h]; exact Finset.inf'_le _ hd
    have hit (x : F.Site 0) : ∃ d ∈ D, cutoff D x = 1 - Offsets.tentCutoff F d 202 0 x := by
      rw [cutoff, dif_pos h]; exact Finset.exists_mem_eq_inf' h _
    refine ⟨@fun j x => ?_, @fun j x => ?_, @fun x i => ?_⟩
    · obtain ⟨d, _, he⟩ := hit (baseSite x); rw [he]; exact sub_nonneg.2 ((ht d).le_one 0 _)
    · obtain ⟨d, hd⟩ := h; exact (le (baseSite x) hd).trans (sub_le_self _ ((ht d).nonneg 0 _))
    · simp only [CellBumps.baseSite_zero]
      obtain ⟨d, hd, he⟩ := hit x; obtain ⟨d', hd', he'⟩ := hit (x + unitStep 0 i)
      rw [abs_le]; constructor
      · linarith only [he', le x hd', (abs_le.1 ((ht d').lipschitz x i)).2]
      · linarith only [he, le (x + unitStep 0 i) hd, (abs_le.1 ((ht d).lipschitz x i)).1]
  · refine ⟨fun j x => ?_, fun j x => ?_, fun x i => ?_⟩ <;> simp [cutoff, h]
private theorem tent_baseSite (d : F.Cell) {j : ℕ} (y : F.Site j) :
    Offsets.tentCutoff F d 202 0 (baseSite y) = Offsets.tentCutoff F d 202 j y := by
  simp only [Offsets.tentCutoff, baseDistance, CellBumps.baseSite_zero]
theorem cutoff_baseSite_eq_zero (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {D : Finset F.Cell}
    (y : F.Site j) (h : ¬ FarFrom D 200 (enclosingCell y)) : cutoff D (baseSite y) = 0 := by
  have hy : y ∈ sitesOfCells {enclosingCell y} j :=
    (BlockLines.sitesOfCells_iff_enclosingCell_mem hodd).2 (Finset.mem_singleton_self _)
  unfold FarFrom at h; push Not at h; obtain ⟨d, hd, hdist⟩ := h
  refine le_antisymm ?_ ((cutoff_isCutoff hodd D).nonneg j y)
  rw [cutoff, dif_pos (show D.Nonempty from ⟨d, hd⟩)]
  refine (Finset.inf'_le (fun w => 1 - Offsets.tentCutoff F w 202 0 (baseSite y)) hd).trans ?_
  have hdist' : (cellSupDist (enclosingCell y) d : ℝ) + 2 ≤ 202 := by
    exact_mod_cast (show cellSupDist (enclosingCell y) d + 2 ≤ 202 by omega)
  exact sub_nonpos.mpr ((tent_baseSite d y).trans (AgreeingPairs.tentCutoff_eq_one_of_near hodd hj hy d hdist')).ge
theorem cutoff_baseSite_eq_one (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {D : Finset F.Cell}
    (y : F.Site j) (h : FarFrom D 299 (enclosingCell y)) : cutoff D (baseSite y) = 1 := by
  have hy : y ∈ sitesOfCells {enclosingCell y} j :=
    (BlockLines.sitesOfCells_iff_enclosingCell_mem hodd).2 (Finset.mem_singleton_self _)
  refine le_antisymm ((cutoff_isCutoff hodd D).le_one j y) ?_; rw [cutoff]; split_ifs with hd
  · refine Finset.le_inf' _ _ fun d hd => ?_
    have hdist : (202 : ℝ) + 1 ≤ (cellSupDist (enclosingCell y) d : ℝ) := by
      exact_mod_cast (show 202 + 1 ≤ cellSupDist (enclosingCell y) d by have := h d hd; omega)
    apply le_of_eq; rw [tent_baseSite, AgreeingPairs.tentCutoff_eq_zero_of_far hodd hj hy d hdist, sub_zero]
  · exact le_rfl
theorem sum_bondsOver_eq_sum_cells {M : Type} [AddCommMonoid M] {S B : Finset F.Cell} {j : ℕ}
    (f : F.Site j × Fin 4 → M) : ∑ b ∈ bondsOver S B j, f b = ∑ v ∈ B, ∑ b ∈ bondsOver S {v} j, f b := by
  simp only [bondsOver, Finset.mem_singleton]
  exact (Finset.sum_fiberwise_eq_sum_filter (innerBonds S j) B (fun b => enclosingCell b.1) f).symm
theorem sum_plaquettesOver_eq_sum_cells {M : Type} [AddCommMonoid M] {S B : Finset F.Cell} {j : ℕ}
    (f : F.Site j × Fin 4 × Fin 4 → M) :
    ∑ p ∈ plaquettesOver S B j, f p = ∑ v ∈ B, ∑ p ∈ plaquettesOver S {v} j, f p := by
  simp only [plaquettesOver, Finset.mem_singleton]
  exact (Finset.sum_fiberwise_eq_sum_filter (innerPlaquettes S j) B (fun p => enclosingCell p.1) f).symm
def farCells (S S₁ : Finset F.Cell) (m : ℕ) : Finset F.Cell := S.filter (FarFrom (S \ S₁) m)
theorem mem_farCells {S S₁ : Finset F.Cell} {m : ℕ} {v : F.Cell} :
    v ∈ farCells S S₁ m ↔ v ∈ S ∧ FarFrom (S \ S₁) m v := by simp [farCells]

open LumpContours.BlockLevels
variable {S S₁ : Finset F.Cell} {m : ℕ}
theorem farCells_subset : farCells S S₁ m ⊆ S₁ := by
  exact @fun z hz => mem_of_farFrom_sdiff (mem_farCells.1 hz).1 (mem_farCells.1 hz).2
theorem plaquettes_mono {A B : Finset F.Cell} (h : A ⊆ B) {j : ℕ} : innerPlaquettes A j ⊆ innerPlaquettes B j := by
  intro p hp
  simp only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
  exact ⟨BlockLines.sitesOfCells_mono h j hp.1, hp.2.1, hp.2.2.trans (BlockLines.sitesOfCells_mono h j)⟩

-- Cutting off at a vertex leaves its entire incident plaquette inside the
-- original domain. The same support calculation works at either cutoff radius.
private theorem far_bond (hL : Odd F.blockSide) {j} (hj : j ≤ F.top) {b : F.Site j × Fin 4} (hb : b ∈ innerBonds S j)
    (hf : FarFrom (S \ S₁) (m + 1) (enclosingCell b.1)) : b ∈ innerBonds (farCells S S₁ m) j := by
  simp only [innerBonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
    mem_sitesOfCells_iff hj hL, mem_farCells] at hb ⊢
  exact ⟨⟨hb.1, hf.mono (Nat.le_succ _)⟩, hb.2, FarFrom.of_dist_le (m := m) (k := 1) hf
    (cellSupDist_enclosingCell_step_le hj hL _ _)⟩

private theorem far_plaquette (hL : Odd F.blockSide) {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0)
    (hf : FarFrom (S \ S₁) (m + 1) (enclosingCell p.1)) : p ∈ innerPlaquettes (farCells S S₁ m) 0 := by
  simp only [innerPlaquettes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
  have inside : plaquetteCorners p ⊆ sitesOfCells (farCells S S₁ m) 0 := fun {x} hx => by
    refine (mem_sitesOfCells_iff (Nat.zero_le _) hL).2 (mem_farCells.2
      ⟨BlockLines.enclosingCell_mem hL (hp.2.2 hx), FarFrom.of_dist_le (m := m) (k := 1) hf ?_⟩)
    obtain ⟨o, ho, he⟩ := Finset.mem_image.1 (enclosingCell_corner_mem_cellBall (Nat.zero_le _) hL p hp.2.1 hx)
    rw [← he, BlockLines.cellSupDist_comm]
    exact BlockWeights.cellSupDist_add_siteOfCoords_le _ o (fun i => by
      have := ((LumpContours.CutAction.mem_centredCube _ _).1 ho) i; rw [abs_le]
      simpa using this)
  exact ⟨inside (by simp [plaquetteCorners]), hp.2.1, inside⟩

private theorem sum_supported_le {ι : Type} {A B : Finset ι} {f g : ι → ℝ}
    (hn : ∀ i, 0 ≤ g i) (h : ∀ i ∈ A, f i ≠ 0 → i ∈ B ∧ f i = g i) : ∑ i ∈ A, f i ≤ ∑ i ∈ B, g i := by
  rw [← Finset.sum_filter_ne_zero A]
  have key (i) (hi : i ∈ A.filter fun i => f i ≠ 0) := h i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
  refine le_trans (Finset.sum_le_sum fun i hi => (key i hi).2.le) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (by intro i hi; exact (key i hi).1) fun i _ _ => hn i

private theorem sum_cut_bonds_le (hL : Odd F.blockSide) (S S₁ : Finset F.Cell) (y : F.Cell)
    {j : ℕ} (hj : j ≤ F.top) (e : ℕ) (he : e ≠ 0) (u : F.Site j → Fin 4 → imaginaryQuaternions) :
    ∑ b ∈ bondsOver S (cellBall S y 3) j, ‖cutoff (S \ S₁) (baseSite b.1) • u b.1 b.2‖ ^ e ≤
      ∑ b ∈ bondsOver S₁ (cellBall S₁ y 3) j, ‖cutoff (S \ S₁) (baseSite b.1) • u b.1 b.2‖ ^ e := by
  refine sum_supported_le (fun _ => by positivity) (@fun b hb hn => ?_)
  have hf : FarFrom (S \ S₁) 200 (enclosingCell b.1) := by
    by_contra h; exact hn (by rw [cutoff_baseSite_eq_zero hL hj b.1 h, zero_smul, norm_zero, zero_pow he])
  simp only [bondsOver, BlockAverages.cellBall, Finset.mem_filter] at hb
  have hfar := far_bond (m := 199) hL hj hb.1 hf
  exact ⟨Finset.mem_filter.2 ⟨BlockLines.innerBonds_mono farCells_subset j hfar,
    Finset.mem_filter.2 ⟨mem_of_farFrom_sdiff hb.2.1 hf, hb.2.2⟩⟩, rfl⟩

private theorem localNormSq_cut_le (hL : Odd F.blockSide) {R R₁ : F.FieldChain}
    (hR : SameReference (farCells S S₁ 198) R R₁) (U : ChainChart F) (y : F.Cell) :
    let W := Offsets.chartSmul (fun _ x => cutoff (S \ S₁) (baseSite x)) U
    localNormSq S (cellBall S y 3) R W (constOneWeights F) ≤
      localNormSq S₁ (cellBall S₁ y 3) R₁ W (constOneWeights F) := by
  intro W; simp only [localNormSq, constOneWeights, one_mul]
  refine add_le_add (add_le_add (Real.sqrt_le_sqrt
    (sum_cut_bonds_le hL S S₁ y (Nat.zero_le _) 4 (by decide) U.fine)) ?_) ?_
  · refine sum_supported_le (fun _ => by positivity) ?_; rintro ⟨x, μ, ν⟩ hp hn
    have z := Nat.zero_le F.top
    have hf : FarFrom (S \ S₁) 199 (enclosingCell x) := by
      by_contra h
      have vanishes (w : F.Site 0) (hw : cellSupDist (enclosingCell x) (enclosingCell w) ≤ 1) (i) : W.fine w i = 0 := by
        have hn' : ¬ FarFrom (S \ S₁) 200 (enclosingCell w) := fun he =>
          h (FarFrom.of_dist_le (show FarFrom (S \ S₁) (199 + 1) _ from he)
            (by rw [BlockLines.cellSupDist_comm]; exact hw))
        simp only [W, Offsets.chartSmul, cutoff_baseSite_eq_zero hL z w hn', zero_smul]
      have hx := vanishes x (by rw [BlockLines.cellSupDist_self]; decide)
      have step (i) := vanishes _ (cellSupDist_enclosingCell_step_le z hL x i); apply hn
      simp only [linearizedCurl, hx, step]; simp [adjointAction]
    simp only [plaquettesOver, BlockAverages.cellBall, Finset.mem_filter] at hp
    have hfar := far_plaquette (m := 198) hL hp.1 hf
    refine ⟨Finset.mem_filter.2 ⟨plaquettes_mono farCells_subset hfar,
      Finset.mem_filter.2 ⟨mem_of_farFrom_sdiff hp.2.1 hf, hp.2.2⟩⟩, ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := NearCellNorms.corners_mem_sitesOfCells hfar; simp only at h0 h1 h2 h3
    have same := hR 0 (Nat.succ_pos _); simp only [linearizedCurl]
    rw [same x μ h0 h1, same x ν h0 h2, same _ ν h1 h3,
        same _ μ h2 (by rw [add_right_comm]; exact h3)]
  · refine Finset.sum_le_sum fun j hj => ?_; have := Finset.mem_range.1 hj
    exact sum_cut_bonds_le hL S S₁ y (show j + 1 ≤ F.top by omega) 2 (by decide) (U.coarse j)

-- Small
def expCellCount (del : ℝ) : ℝ := CellDistanceSums.expCellCount del
theorem supWeightedNorm_le {del : ℝ} (hdel : 0 < del) {S : Finset F.Cell} {R : F.FieldChain} {U : ChainChart F}
    {B : ℝ} (hB : 0 ≤ B) (hN : ∀ z ∈ S, localNorm S R U (fun _ _ => 1) z ≤ B) :
    supWeightedNorm S del R U ≤ Real.exp (3 * del) * Real.sqrt (expCellCount del) * B := by
  refine Real.iSup_le (fun y => ?_) (by positivity)
  exact (AgreeingPairs.weightedNorm_of_local hdel R U hB hN y (CellDistanceSums.sum_exp_cellSupDist_le hdel S y)).trans_eq
    (by unfold expCellCount; ring)
theorem isCold_of_subset {S S₁ : Finset F.Cell} (h : S₁ ⊆ S) {j : ℕ} {r : ℝ} {V : F.GaugeField j}
    (hc : IsCold S j r V) : IsCold S₁ j r V := fun p hp => hc p (plaquettes_mono h hp)
theorem sum_le_sum_far_add_near (S S₁ : Finset F.Cell) (f f₁ : F.Cell → ℝ) (B : ℝ) (hf₁ : ∀ z, 0 ≤ f₁ z)
    (hfar : ∀ z ∈ S, FarFrom (S \ S₁) 330 z → f z = f₁ z) (hnear : ∀ z ∈ S, f z ≤ B) :
    ∑ z ∈ S, f z ≤ ∑ z ∈ S₁, f₁ z + B * (cellsNear S (S \ S₁) 330).card := by
  rw [← Finset.sum_filter_add_sum_filter_not S (FarFrom (S \ S₁) 330)]; refine add_le_add ?_ ?_
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (farCells_subset (S := S) (m := 330)) (fun z _ _ => hf₁ z))
    exact (Finset.sum_congr rfl fun z hz => hfar z (Finset.mem_filter.1 hz).1 (Finset.mem_filter.1 hz).2).le
  · have e : (S.filter fun z => ¬ FarFrom (S \ S₁) 330 z) = cellsNear S (S \ S₁) 330 := by
      ext z; simp [cellsNear, FarFrom, and_assoc]
    rw [e]
    simpa only [nsmul_eq_mul, mul_comm] using Finset.sum_le_card_nsmul (cellsNear S (S \ S₁) 330) f B
      (fun z hz => hnear z (Finset.mem_filter.1 hz).1)
/-- Beyond the cutoff, all bonds and plaquettes contributing to a cell lie
in the region where the two charts agree. -/
private theorem chartCellTerms_eq_of_far (hL : Odd F.blockSide) (hs : S₁ ⊆ S)
    {R R' : F.FieldChain} {U U' : ChainChart F} (a : ℝ) (V : F.GaugeField F.top)
    (hR : SameReference (farCells S S₁ m) R R') (hU : ChartEqOnBonds (farCells S S₁ m) U U')
    {z : F.Cell} (hf : FarFrom (S \ S₁) (m + 1) z) : chartCellTerms a S R U V z = chartCellTerms a S₁ R' U' V z := by
  let C := farCells S S₁ m
  have hC : C ⊆ S₁ := farCells_subset
  have far {y} (hy : y ∈ ({z} : Finset F.Cell)) : FarFrom (S \ S₁) (m + 1) y := by rwa [Finset.mem_singleton.1 hy]
  have hP : plaquettesOver S {z} 0 ⊆ innerPlaquettes C 0 := fun _ hp =>
    far_plaquette (S := S) (m := m) hL (Finset.mem_filter.1 hp).1 (far (Finset.mem_filter.1 hp).2)
  have hB (j) (hj : j < F.top) : bondsOver S {z} (j + 1) ⊆ innerBonds C (j + 1) := fun _ hb =>
    far_bond (S := S) (m := m) hL hj (Finset.mem_filter.1 hb).1 (far (Finset.mem_filter.1 hb).2)
  obtain ⟨hpEq, hbEq⟩ := ChartCoordinates.chartTerms_congr (S := C) hL R R' V hR hU
  refine congrArg₂ (· + ·) (Finset.sum_congr ?_ (fun p hp => ?_)) (congrArg (a * ·) ?_)
  · exact Finset.Subset.antisymm (fun p hp => Finset.mem_filter.2 ⟨plaquettes_mono hC (hP hp),
      (Finset.mem_filter.1 hp).2⟩) (Finset.filter_subset_filter _ (plaquettes_mono hs))
  · have hpS : p ∈ plaquettesOver S {z} 0 := Finset.filter_subset_filter _ (plaquettes_mono hs) hp
    simp only [plaquetteEnergy, hpEq p (hP hpS)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < F.top := Finset.mem_range.1 hj
    refine Finset.sum_congr (Finset.Subset.antisymm ?_ ?_) (fun c hc => ?_)
    · exact fun b hb => Finset.mem_filter.2 ⟨BlockLines.innerBonds_mono hC _ (hB j hj' hb), (Finset.mem_filter.1 hb).2⟩
    · exact Finset.filter_subset_filter _ (BlockLines.innerBonds_mono hs _)
    · exact hbEq j hj' c (hB j hj' (Finset.filter_subset_filter _ (BlockLines.innerBonds_mono hs _) hc))
end Reinsertion
open BlockAverages LumpContours CellTerms Reinsertion
/-- A single cutoff serves both the restricted and unrestricted variational
problems. The cost per boundary cell is uniform in the block size. -/
theorem Reinsertion.chartEstimate (hM2 : CellTerms.smallCellTermsStatement) (a : ℝ) (ha0 : 0 < a) :
    ∃ L₀ : ℕ, ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, Odd L → L₀ ≤ L → ∃ σ : ℝ, 0 < σ ∧
        ∀ (F : BlockFrame) (S S₁ : Finset F.Cell) (V : F.GaugeField F.top) (r : ℝ),
          F.blockSide = L → IsAdmissibleAmbient F → IsOrthantRegular S 1024 → IsOrthantRegular S₁ 1024 →
          S₁ ⊆ S → 0 < r → r ≤ σ → IsCold S F.top r V →
          ∀ U₁ : ChainChart F, (∀ y ∈ S₁, unweightedLocalNorm S₁ (referenceFieldChain S₁ V) U₁ y ≤ A * r) →
          ∃ U : ChainChart F, (∀ z ∈ S, chartCellTerms a S (referenceFieldChain S V) U V z ≤ B * r ^ 2) ∧
            chartAction a S (referenceFieldChain S V) U V ≤ chartAction a S₁ (referenceFieldChain S₁ V) U₁ V +
              B * r ^ 2 * (cellsNear S (S \ S₁) 330).card := by
  obtain ⟨Ca2, hCa2, L₂, hM2⟩ := hM2 a ha0; refine ⟨L₂, fun A hA => ?_⟩
  set K : ℝ := 11700 * A with hKdef; let B := Ca2 * (1 + K) ^ 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, fun L hodd hL => ?_⟩
  let del : ℝ := 1; have hdel : 0 < del := one_pos
  obtain ⟨c2, hc2, hM2⟩ := hM2 L hodd (by omega) del hdel
  set D0 : ℝ := Real.exp (3 * del) * Real.sqrt (expCellCount del) with hD0
  set T : ℝ := D0 * K + 1 with hT; have hTp : 0 < T := by positivity
  refine ⟨min c2 (c2 / T), by positivity, ?_⟩
  intro F S S₁ V r hFL hamb hreg hreg₁ hsub hr hr0 hcold U₁ hN₁; obtain ⟨b2, bT2⟩ := le_min_iff.1 hr0
  have hoddF : Odd F.blockSide := hFL.symm ▸ hodd
  set R₁ := referenceFieldChain S₁ V; set R' := referenceFieldChain S V
  have same (m : ℕ) (hm : 100 ≤ m) : SameReference (farCells S S₁ m) R' R₁ := by
    refine ReferenceLocality.sameReference_of_agreeNear V hoddF ?_
    refine @fun z hz w hw => ⟨fun h => mem_of_farFrom_sdiff (m := 0) h ?_, fun h => hsub h⟩
    exact FarFrom.of_dist_le (m := 0) (k := 100) ((mem_farCells.1 hz).2.mono hm) hw
  let χ : F.SiteWeights := fun _ x => cutoff (S \ S₁) (baseSite x); let U' := Offsets.chartSmul χ U₁
  have hnear (y) : localNorm S R' U' (fun _ _ => 1) y ≤ K * r := by
    have hχ : CoordinateCutoffs.IsCutoff χ := cutoff_isCutoff hoddF _
    have h1 := CoordinateCutoffs.localNormSq_chartSmul_le hoddF S₁ R₁ hχ U₁ y
    rw [hKdef, mul_assoc]
    exact Real.sqrt_le_iff.2 ⟨by positivity, (localNormSq_cut_le hoddF (same 198 (by decide)) U₁ y).trans
      (h1.trans (AgreeingPairs.localNormSq_cutoff_bound S₁ R₁ U₁ y hN₁))⟩
  have hKr : 0 ≤ K * r := by positivity
  have hsmall : supWeightedNorm S del R' U' ≤ D0 * (K * r) := supWeightedNorm_le hdel hKr fun z _ => hnear z
  have le_T {c : ℝ} (hc : r ≤ c / T) : D0 * (K * r) ≤ c := by
    rw [le_div_iff₀ hTp] at hc; nlinarith [(hr.le : 0 ≤ r)]
  have hagree : ChartEqOnBonds (farCells S S₁ 299) U' U₁ := by
    have one {j} (hj : j ≤ F.top) {b : F.Site j × Fin 4} (hb : b ∈ innerBonds (farCells S S₁ 299) j) : χ j b.1 = 1 :=
      cutoff_baseSite_eq_one hoddF hj b.1
        (mem_farCells.1 (BlockLines.enclosingCell_mem hoddF (ChartCoordinates.innerBonds_ends hb).1)).2
    refine ⟨@fun b hb => ?_, @fun j hj b hb => ?_⟩
    · simp only [U', Offsets.chartSmul, one (Nat.zero_le _) hb, one_smul]
    · simp only [U', Offsets.chartSmul, one hj.le hb, one_smul]
  have hnear' (z) (hz : z ∈ S) : chartCellTerms a S R' U' V z ≤ B * r^2 := by
    have h1 := hM2 F 1024 S hFL hamb le_rfl hreg r V hr b2 hcold U' (hsmall.trans (le_T bT2)) (K*r) z hz
      hKr (fun y _ => hnear y)
    exact h1.trans (le_of_eq (by unfold B; ring))
  have he (Z : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) :
      chartAction a Z R U V = ∑ z ∈ Z, chartCellTerms a Z R U V z :=
    (ChainTerms.chainActionEqSumTerms F a Z ha0.le hoddF (chartChain R U V) (chartGauge R U)).2
  refine ⟨U', hnear', ?_⟩; rw [he, he]
  exact sum_le_sum_far_add_near S S₁ (fun z => chartCellTerms a S R' U' V z)
      (fun z => chartCellTerms a S₁ R₁ U₁ V z) (B * r^2)
      (fun z => (ChainTerms.chainActionEqSumTerms F a S₁ ha0.le hoddF (chartChain R₁ U₁ V) (chartGauge R₁ U₁)).1 z)
      (fun z _ hf => chartCellTerms_eq_of_far (m := 299) hoddF hsub a V
        (same 299 (by decide)) hagree (hf.mono (by decide)))
      hnear'

theorem LumpContours.reinsertionCostEstimate_proof (hM1 : BlockAverages.minimalChartSizesStatement)
    (hM2 : CellTerms.smallCellTermsStatement)
    (hCost : gaugedChainLowerBoundStatement) (hWhole : LumpContours.WholeCellCostEqualsMinimalAction) :
    LumpContours.ReinsertionCostEstimate := fun a ha => by
  obtain ⟨Ca, hCa, L₁, hM⟩ := hM1 a ha
  obtain ⟨L₂, hc⟩ := chartEstimate hM2 a ha
  obtain ⟨B, hB, hcut⟩ := hc Ca hCa; refine ⟨B, hB, max L₁ L₂, fun L hodd hL => ?_⟩
  obtain ⟨τ, hτ, hmin⟩ := hM L hodd (le_of_max_le_left hL)
  obtain ⟨σ, hσ, hc⟩ := hcut L hodd (le_of_max_le_right hL)
  refine ⟨min τ σ, lt_min hτ hσ, fun F S S₁ hFL hamb hsub hreg hreg₁ r V hr hsmall hcold => ?_⟩
  have hoddF : Odd F.blockSide := hFL.symm ▸ hodd
  obtain ⟨U₁, hU⟩ := hmin F 1024 S₁ hFL hamb le_rfl hreg₁ r V hr (le_of_le_min_left hsmall)
    (isCold_of_subset hsub hcold)
  obtain ⟨U, -, h⟩ := hc F S S₁ V r hFL hamb hreg hreg₁ hsub hr (le_of_le_min_right hsmall) hcold U₁ hU.2
  have hAct (X : Finset F.Cell) : cutEffectiveAction a F.top X V = minimalAction a X F.top V := by
    have h1 := (hWhole F a X hoddF ha.le).2.1 F.top le_rfl V
    rwa [(hWhole F a X hoddF ha.le).1 F.top le_rfl, BlockAverages.sitesOfCells_at_top] at h1
  rw [reinsertionBound, hAct, hAct, ← hU.1]; refine le_trans ?_ h
  have ht := (hCost F a S ha.le hoddF.pos).1
    (chartChain (referenceFieldChain S V) U V) (chartGauge (referenceFieldChain S V) U)
  simpa only [chartAction, chartChain, Function.update_self] using ht
end YangMills.Construction
end
