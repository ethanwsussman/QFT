import YangMills.Minimizers.Chains.PotentialsInAPatch
import YangMills.Gibbs.Coordinates.WilsonMeasureIsometryInvarianceProof
open scoped Quaternion
namespace YangMills.Construction.BlockAverages.PatchLocality
open GaugeMap LatticeFractionalIntegration
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
theorem cellSupDist_comm (y z : F.Cell) : cellSupDist y z = cellSupDist z y := by apply BlockLines.cellSupDist_comm
theorem cellSupDist_triangle (x y z : F.Cell) : cellSupDist x z ≤ cellSupDist x y + cellSupDist y z :=
  BlockLines.cellSupDist_le_add x y z
theorem cellSupDist_self (z : F.Cell) : cellSupDist z z = 0 := by apply BlockLines.cellSupDist_self
theorem add_siteOfCoords_cellDisplacement (z y : F.Cell) : z + siteOfCoords F.top (cellDisplacement z y) = y :=
  (PatchPoints.eq_add_siteOfCoords_cellDisplacement z y).symm
theorem abs_cellDisplacement_le {z y : F.Cell} (i : Fin 4) : |cellDisplacement z y i| ≤ cellSupDist y z := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast PatchPoints.natAbs_valMinAbs_le_cellSupDist y z i

theorem abs_offset_sub_le_of_near {r d : ℕ}
    (hs : ∀ i, F.extent i = 0 ∨ 2 * r + 2 < F.extent i) {Y : F.Cell} {h p : Lattice4}
    (hh : ∀ i, |h i| + d ≤ (r : ℤ)) (hp : WithinRadius r p)
    (hd : cellSupDist (Y + siteOfCoords F.top h) (Y + siteOfCoords F.top p) ≤ d) (i : Fin 4) :
    |(p - h) i| ≤ (d : ℤ) := by
  let x := Y + siteOfCoords F.top h; let y := Y + siteOfCoords F.top p
  have hw (j) : |cellDisplacement x y j| ≤ (d : ℤ) := by
    apply (abs_cellDisplacement_le j).trans; rw [cellSupDist_comm]; exact_mod_cast hd
  have hb : WithinRadius r (h + cellDisplacement x y) := fun j =>
    (abs_add_le _ _).trans ((add_le_add le_rfl (hw j)).trans (hh j))
  have he := AnalyticChart.displacement_of_withinRadius hs Y hb; rw [siteOfCoords_add, ← add_assoc] at he
  change cellDisplacement Y (x + siteOfCoords F.top (cellDisplacement x y)) = _ at he
  rw [add_siteOfCoords_cellDisplacement] at he
  simpa only [(AnalyticChart.displacement_of_withinRadius hs Y hp).symm.trans he, add_sub_cancel_left] using hw i
theorem abs_basisVector_le (μ i : Fin 4) : |basisVector μ i| ≤ 1 := by apply PeriodicLattice.IsometryInvariance.abs_single_one_le
theorem cellPartition_nonneg (x : F.Site 0) (y : F.Cell) : 0 ≤ cellPartition S x y :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem cellPartition_le_one (x : F.Site 0) {y : F.Cell} (hy : y ∈ S) : cellPartition S x y ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun y => cellCutoff x y ^ 2) (fun _ _ => sq_nonneg _) hy)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem sum_cellPartition (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {x : F.Site 0}
    (hx : x ∈ sitesOfCells S 0) : ∑ y ∈ S, cellPartition S x y = 1 := by
  have hpos := zero_lt_one.trans_le (LocalPartition.one_le_sum_sq_cellCutoff hamb hodd hx)
  simp only [cellPartition, ← Finset.sum_div, div_self hpos.ne']
theorem gaugedBlockFit_nonneg {j : ℕ} (X : F.GaugeField j) (k : F.Site (j + 1) → UnitQuaternion)
    (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) : 0 ≤ gaugedBlockFit X k X' c := by
  unfold gaugedBlockFit
  have h1 := quaternion_re_le_norm (gaugedContourAverage X k c * (((X' c.1 c.2)⁻¹ : UnitQuaternion) : ℍ[ℝ]))
  rw [norm_mul, norm_coe_unitQuaternion, mul_one] at h1; linarith
variable {F' : BlockFrame} {S' : Finset F'.Cell} {Y : F.Cell} {Y' : F'.Cell} {r : ℕ}
theorem isOrthantClosedNear_of_agree
    (hS : ∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S'))
    {d e : Lattice4} (hd : ∀ i, |d i| + 64 ≤ (r : ℤ)) (hc : IsOrthantClosedNear S (Y + siteOfCoords F.top d) e) :
    IsOrthantClosedNear S' (Y' + siteOfCoords F'.top d) e := fun q hq hdist h hh hb => by
  let u := cellDisplacement (Y' + siteOfCoords F'.top d) q
  have hu32 (i) : |u i| ≤ 32 := (abs_cellDisplacement_le i).trans (by exact_mod_cast hdist)
  have hq' : q = Y' + siteOfCoords F'.top (d + u) := by
    rw [siteOfCoords_add, ← add_assoc]; exact PatchPoints.eq_add_siteOfCoords_cellDisplacement _ _
  have hbox : ∀ (a : Lattice4), (∀ i, |a i| ≤ 32) → WithinRadius r (d + a) := fun a ha i => by
    have := abs_add_le (d i) (a i)
    simp only [Pi.add_apply]; linarith [hd i, ha i]
  have hm : Y + siteOfCoords F.top (d + u) ∈ S := (hS _ (hbox u hu32)).2 (hq' ▸ hq)
  have hdist' : cellSupDist (Y + siteOfCoords F.top (d + u)) (Y + siteOfCoords F.top d) ≤ 32 := by
    rw [siteOfCoords_add, ← add_assoc]; exact BlockWeights.cellSupDist_add_siteOfCoords_le _ _ hu32
  have h1 := hc _ hm hdist' h hh hb; rw [add_assoc, ← siteOfCoords_add] at h1
  have hb2 : WithinRadius r (d + u + h) := fun i => by
    have a1 := abs_add_le (d i + u i) (h i); have a2 := abs_add_le (d i) (u i)
    simp only [Pi.add_apply]; linarith [hd i, hu32 i, hb i]
  have h2 := (hS _ hb2).1 h1; rwa [hq', add_assoc, ← siteOfCoords_add]
open scoped Classical in
theorem closedOrthant_eq_of_agree
    (hS : ∀ h, WithinRadius r h → (Y + siteOfCoords F.top h ∈ S ↔ Y' + siteOfCoords F'.top h ∈ S'))
    {d : Lattice4} (hd : ∀ i, |d i| + 64 ≤ (r : ℤ)) :
    closedOrthant S (Y + siteOfCoords F.top d) = closedOrthant S' (Y' + siteOfCoords F'.top d) := by
  have : (fun e => decide (IsOrthantClosedNear S (Y + siteOfCoords F.top d) e)) =
      fun e => decide (IsOrthantClosedNear S' (Y' + siteOfCoords F'.top d) e) := funext fun e =>
    decide_eq_decide.2 ⟨isOrthantClosedNear_of_agree hS hd,
      isOrthantClosedNear_of_agree (fun h hh => (hS h hh).symm) hd⟩
  simp only [closedOrthant, this]
end YangMills.Construction.BlockAverages.PatchLocality

namespace YangMills.Construction.GaugeRemainderBounds
open scoped Classical
-- Basics
open BlockAverages GaugeMap PatchPoints PatchFrames PatchDifferences BondShares LatticeFractionalIntegration
variable {F : BlockFrame} {S : Finset F.Cell}
variable {V : F.GaugeField F.top}
theorem cellSupDist_step_endpoints (hodd : Odd F.blockSide) {s : F.Site 0} {i : Fin 4} (hs : s ∈ sitesOfCells S 0)
    {z : F.Cell} {r : ℕ} (h : cellSupDist (enclosingCell (s + unitStep 0 i)) z ≤ r ∨ cellSupDist (enclosingCell s) z ≤
    r) : cellSupDist (enclosingCell s) z ≤ r + 1 ∧ cellSupDist (enclosingCell (s + unitStep 0 i)) z ≤ r + 1 := by
  have hstep : cellSupDist (enclosingCell (s + unitStep 0 i)) (enclosingCell s) ≤ 1 := by
    obtain ⟨y, _, hOff, hh, rfl⟩ := mem_sitesOfCells.1 hs
    rw [BlockLines.enclosingCell_cellCentre_add hodd y hOff hh]
    exact cellSupDist_enclosingCell_step hodd (y := y) (h := hOff) (by simpa using hh) (i, true)
  have hrev := cellSupDist_symm (enclosingCell s) (enclosingCell (s + unitStep 0 i))
  have h₁ := BlockAverages.PatchLocality.cellSupDist_triangle (enclosingCell s) (enclosingCell (s + unitStep 0 i)) z
  have h₂ := BlockAverages.PatchLocality.cellSupDist_triangle (enclosingCell (s + unitStep 0 i)) (enclosingCell s) z
  rcases h with h | h <;> constructor <;> omega

theorem frame_bounds_on_patch_step (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {z : F.Cell} {Cs : ℝ} (hF : IsPatchFrame S V z Cs) {s : F.Site 0} {i : Fin 4}
    (hs : s ∈ sitesOfCells S 0) (hs' : s + unitStep 0 i ∈ sitesOfCells S 0) (hd : cellSupDist (enclosingCell s) z ≤ 2) :
    ∃ T : UnitQuaternion, ‖(T : ℍ[ℝ]) - 1‖ ≤ Cs / (cellSideLength F : ℝ) ∧ leadingTransport S V s (s + unitStep 0 i) =
        frameChange S V z s * T * (frameChange S V z (s + unitStep 0 i))⁻¹ := by
  have mem {x} (hx : x ∈ sitesOfCells S 0) (h : cellSupDist (enclosingCell x) z ≤ 3) : x ∈ patchSiteSet S z :=
    Finset.mem_image.mpr ⟨_, patchChart_mem_patchDomain_of_near hamb hodd (S := S) (z := z) hx (h.trans (by decide)),
      patchSite_patchChart (S := S) (z := z) x⟩
  have near := cellSupDist_step_endpoints (i := i) (z := z) (r := 2) hodd hs (Or.inr hd)
  exact exists_leadingTransport_near_one hF (mem hs near.1) (mem hs' near.2)

/-- Only cells within one more step of the source can contribute to a difference
of sums with localized weights. -/
theorem sum_step_eq {E : Type*} [AddCommMonoid E] (hodd : Odd F.blockSide) {s : F.Site 0} {i : Fin 4}
    (hs : s ∈ sitesOfCells S 0) (ρ : ℕ) (χ : F.Site 0 → F.Cell → ℝ) (f : F.Cell → E)
    (hχ : ∀ x y, χ x y ≠ 0 → cellSupDist (enclosingCell x) y ≤ ρ) (hf : ∀ y, χ s y =
    0 → χ (s + unitStep 0 i) y = 0 → f y = 0) : ∑ y ∈ S, f y = ∑ y ∈ cellBall S (enclosingCell s) (ρ + 1), f y := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun y hy hn => ?_).symm
  have far (h : cellSupDist (enclosingCell (s + unitStep 0 i)) y ≤ ρ ∨ cellSupDist (enclosingCell s) y ≤ ρ) : False :=
    hn (Finset.mem_filter.mpr ⟨hy, (cellSupDist_step_endpoints hodd hs h).1⟩)
  have h1 : χ s y = 0 := Classical.byContradiction fun h => far (Or.inr (hχ s y h))
  have h2 : χ (s + unitStep 0 i) y = 0 := Classical.byContradiction fun h => far (Or.inl (hχ _ y h))
  exact hf y h1 h2

/-- The normalization changes only through cutoffs in the two-cell neighborhood. -/
theorem cellPartition_abs_sub_le (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide)
    {s : F.Site 0} {i : Fin 4} (hs : s ∈ sitesOfCells S 0) (ht : s + unitStep 0 i ∈ sitesOfCells S 0)
    {y : F.Cell} (hy : y ∈ S) :
    |cellPartition S s y - cellPartition S (s + unitStep 0 i) y| ≤ weightConstant / (cellSideLength F : ℝ) := by
  let t := s + unitStep 0 i
  let Q (x : F.Site 0) := ∑ v ∈ S, cellCutoff x v ^ 2
  let d := 2 * cutoffBound / (cellSideLength F : ℝ)
  have hN : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have hC := one_le_cutoffBound
  have hd : 0 ≤ d := by unfold d; positivity
  have sqstep (v : F.Cell) : |cellCutoff s v ^ 2 - cellCutoff t v ^ 2| ≤ d := by
    have step : |cellCutoff s v - cellCutoff t v| ≤ cutoffBound / (cellSideLength F : ℝ) := by
      rw [abs_sub_comm]
      simpa only [t, cellCutoff, one_mul, mul_one_div, PatchPotentials.cellSideLength_cast] using
        CellBumps.scaled_cutoff_step hodd s i v (c := 1) zero_lt_one
    have bound (x : F.Site 0) : |cellCutoff x v| ≤ 1 := by
      have hp : 0 ≤ cellCutoff x v := Finset.prod_nonneg fun _ _ => cutoffProfile_nonneg _; rw [abs_of_nonneg hp]
      exact Finset.prod_le_one₀ (fun _ _ => cutoffProfile_nonneg _) fun _ _ => cutoffProfile_le_one _
    rw [sq_sub_sq, abs_mul]
    have hsum := (abs_add_le _ _).trans (add_le_add (bound s) (bound t))
    exact (mul_le_mul hsum step (abs_nonneg _) (by norm_num)).trans_eq (by unfold d; ring)
  have hQ : |Q t - Q s| ≤ 625 * d := by
    unfold Q
    rw [abs_sub_comm, ← Finset.sum_sub_distrib, sum_step_eq (i := i) hodd hs 1 cellCutoff
      (fun v => cellCutoff s v ^ 2 - cellCutoff t v ^ 2)
      (fun _ _ => cellSupDist_le_one_of_cellCutoff hodd) (fun y ha hb => by simp [t, ha, hb])]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (BlockLines.sum_cellBall_le (by norm_num) hd (fun v _ => sqstep v))
  have hsQ : 1 ≤ Q s := LocalPartition.one_le_sum_sq_cellCutoff hamb hodd hs
  have hs0 := zero_lt_one.trans_le hsQ
  have ht0 : 0 < Q t := zero_lt_one.trans_le (LocalPartition.one_le_sum_sq_cellCutoff hamb hodd ht)
  have e : cellPartition S s y - cellPartition S t y =
      (cellCutoff s y ^ 2 - cellCutoff t y ^ 2 + cellPartition S t y * (Q t - Q s)) / Q s := by
    change cellCutoff s y ^ 2 / Q s - cellCutoff t y ^ 2 / Q t = (_ + cellCutoff t y ^ 2 / Q t * (Q t - Q s)) / Q s
    field_simp; ring
  rw [e, abs_div, abs_of_pos hs0]; refine (div_le_self (abs_nonneg _) hsQ).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_of_nonneg (PatchLocality.cellPartition_nonneg _ _)]
  exact (add_le_add (sqstep y) ((mul_le_of_le_one_left (abs_nonneg _)
    (PatchLocality.cellPartition_le_one t hy)).trans hQ)).trans_eq (by unfold d weightConstant; ring)

theorem norm_bumpSum_sub_le (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {Cs : ℝ}
    (hF : ∀ y ∈ S, IsPatchFrame S V y Cs) {s : F.Site 0} {i : Fin 4}
    (hs : s ∈ sitesOfCells S 0) (hs' : s + unitStep 0 i ∈ sitesOfCells S 0) (q : F.Cell → ℍ[ℝ]) :
    ‖adjointAction (leadingTransport S V s (s + unitStep 0 i))
        (∑ y ∈ S, normalizedBump S (s + unitStep 0 i) y • adjointAction (frameChange S V y (s + unitStep 0 i)) (q y)) -
      ∑ y ∈ S, normalizedBump S s y • adjointAction (frameChange S V y s) (q y)‖ ≤
      ∑ y ∈ cellBall S (enclosingCell s) 1, (162 * Cs + 625 * cutoffBound) / (cellSideLength F : ℝ) * ‖q y‖ := by
  rw [BlockAverages.adjointAction_sum, ← Finset.sum_sub_distrib]; simp only [BlockAverages.adjointAction_smul]
  have hb (x y) (h : normalizedBump S x y ≠ 0) : cellSupDist (enclosingCell x) y ≤ 0 := by
    simp [CellBumps.enclosingCell_eq_of_normalizedBump_ne_zero hodd h, cellSupDist]
  rw [sum_step_eq (i := i) hodd hs 0 (normalizedBump S) _ hb]
  · refine norm_sum_le_of_le _ fun y hy => ?_
    obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hnr, hlink⟩ := frame_bounds_on_patch_step hamb hodd (hF y hy) hs hs' (hd.trans (by decide))
    rw [hlink]; have hψ := CellBumps.normalizedBump_mem_Icc S hodd (s + unitStep 0 i) y
    have hM := (abs_of_nonneg hψ.1).le.trans hψ.2
    have hD := CellBumps.normalizedBump_step S hodd s i y; rw [abs_sub_comm] at hD
    exact (CellBumps.norm_weighted_frame_step_le (frameChange S V y s)
      (frameChange S V y (s + unitStep 0 i)) _ (q y) (q y) _ _ hnr (d := 0) (by simp) hM hD).trans_eq (by ring)
  · intro y h1 h2; simp [h1, h2]
theorem cellSupDist_le_one_of_cellPartition_ne_zero (hodd : Odd F.blockSide) {x : F.Site 0} {z : F.Cell}
    (h : cellPartition S x z ≠ 0) : cellSupDist (enclosingCell x) z ≤ 1 := by
  exact cellSupDist_le_one_of_cellCutoff hodd fun h0 => h (by simp [cellPartition, h0])
theorem patchSite_mem_cellSites (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S)
    {x : Lattice4} (hx : x ∈ cellOffsets F) : patchSite S y x ∈ cellSites S y :=
  mem_cellSites_of_centredCube hodd hy (CellBumps.signed_offset_mem_centredCube S hodd y x hx)
theorem norm_partition_sum_le (hodd : Odd F.blockSide) {y : F.Cell} {t : F.Site 0}
    (ht : t ∈ cellSites S y) (g : F.Cell → ℍ[ℝ]) (M : F.Cell → ℝ) (hM : ∀ z ∈ cellBall S y 1, ‖g z‖ ≤ M z) :
    ‖∑ z ∈ S, cellPartition S t z • g z‖ ≤ ∑ z ∈ cellBall S y 1, M z := by
  have hsub : cellBall S y 1 ⊆ S := Finset.filter_subset _ _; rw [← Finset.sum_subset hsub]
  · refine norm_sum_le_of_le _ fun z hz => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (PatchLocality.cellPartition_nonneg _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PatchLocality.cellPartition_le_one _ (hsub hz))).trans (hM z hz)
  · intro z hz hn
    suffices hzero : cellPartition S t z = 0 by rw [hzero, zero_smul]
    by_contra h; have hd := cellSupDist_le_one_of_cellPartition_ne_zero hodd h
    rw [(Finset.mem_filter.mp ht).2] at hd; exact hn (Finset.mem_filter.mpr ⟨hz, hd⟩)

variable {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
/-- A cutoff derivative costs one inverse cell length, exactly offset by the norm of a constant. -/
theorem cutoff_mean_le (hN : CellNormFamily S Md Lf Sr σ K) (hK : 0 ≤ K) {z : F.Cell}
    {m : F.Cell → ℝ} {c C B : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (hcC : c * (cellSideLength F : ℝ) ≤ C)
    (hB : 0 ≤ B) (hm : ∀ y, 0 ≤ m y) (hmean : ∀ y ∈ cellBall S z 1, σ y * m y ≤ B) :
    (∑ y ∈ cellBall S z 1, c * m y) * Lf (fun _ => 1) z ≤ 81 * (C * (K * (K * B))) := by
  rw [Finset.sum_mul]; refine BlockLines.sum_cellBall_le (by norm_num) (by positivity) fun y hy => ?_
  have hs := hN.scale_le_of_near z y ((Finset.mem_filter.mp hy).2.trans (by decide))
  have ht := mul_le_mul_of_nonneg_right hs (hm y); rw [mul_assoc] at ht
  have hu := ht.trans (mul_le_mul_of_nonneg_left (hmean y hy) hK)
  refine (mul_le_mul_of_nonneg_left (hN.const_le z) (mul_nonneg hc (hm y))).trans ?_
  calc
    _ = c * (cellSideLength F : ℝ) * (K * (σ z * m y)) := by ring
    _ ≤ _ := mul_le_mul hcC (mul_le_mul_of_nonneg_left hu hK)
      (mul_nonneg hK (mul_nonneg (hN.scale_pos z).le (hm y))) hC

end YangMills.Construction.GaugeRemainderBounds

namespace YangMills.Construction.PatchFrameComparison
open BlockAverages PatchPoints GaugeMap PatchFrames LatticeFractionalIntegration FiniteDifferences
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
theorem norm_sub_le_of_mul_eq {A B P Q : UnitQuaternion} (h : A * P = Q * B) :
    ‖(A : ℍ[ℝ]) - (B : ℍ[ℝ])‖ ≤ ‖(P : ℍ[ℝ]) - 1‖ + ‖(Q : ℍ[ℝ]) - 1‖ := by
  have h' : (A : ℍ[ℝ]) * (P : ℍ[ℝ]) = (Q : ℍ[ℝ]) * (B : ℍ[ℝ]) := congrArg (fun g : UnitQuaternion => (g : ℍ[ℝ])) h
  have e : (A : ℍ[ℝ]) - (B : ℍ[ℝ]) = - ((A : ℍ[ℝ]) * ((P : ℍ[ℝ]) - 1)) + ((Q : ℍ[ℝ]) - 1) * (B : ℍ[ℝ]) := by
    rw [mul_sub, sub_mul, h']; simp only [mul_one, one_mul]; abel
  refine e.symm ▸ (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, one_mul, mul_one]
/-- Only the oscillation on one cell enters the mean estimate. Compare
the two frames along monotone coordinate paths inside that cell. -/
theorem on_cell {V : F.GaugeField F.top} {Cs : ℝ} (hamb : IsAdmissibleAmbient F)
    (hodd : Odd F.blockSide) (hCs : 0 ≤ Cs) (hf : ∀ z ∈ S, IsPatchFrame S V z Cs)
    {y z b : F.Cell} (hy : y ∈ S) (hz : z ∈ cellBall S y 2) (hb : b ∈ cellBall S y 2) :
    ∃ g : UnitQuaternion, ∀ x ∈ cellSites S y, ‖(patchFrameTransition S V z b x : ℍ[ℝ]) - g‖ ≤ 8 * Cs := by
  let X (a : Lattice4) := cellCentre (F := F) 0 y + siteOfCoords 0 a
  let M (a : Lattice4) : ℍ[ℝ] := patchFrameTransition S V z b (X a)
  refine ⟨patchFrameTransition S V z b (X 0), fun x hx => ?_⟩
  obtain ⟨_, v, hv, rfl⟩ := mem_cellSites_iff_exists hodd hx
  obtain ⟨hzS, hdz⟩ := Finset.mem_filter.mp hz; obtain ⟨hbS, hdb⟩ := Finset.mem_filter.mp hb
  let Good := fun a => a ∈ centredCube (F.blockSide ^ F.top)
  have step (a : Lattice4) (i : Fin 4) (ha : Good a) (ha' : Good (a + basisVector i)) :
      ‖M a - M (a + basisVector i)‖ ≤ 2 * (Cs / cellSideLength F) := by
    have hX : X (a + basisVector i) = X a + unitStep 0 i := by
      simp only [X, siteOfCoords_add, unitStep_eq, add_assoc]
    have hs : X a ∈ sitesOfCells S 0 := mem_sitesOfCells.mpr ⟨y, hy, a, ha, rfl⟩
    have hs' : X a + unitStep 0 i ∈ sitesOfCells S 0 :=
      by rw [← hX]; exact mem_sitesOfCells.mpr ⟨y, hy, a + basisVector i, ha', rfl⟩
    have e : enclosingCell (X a) = y := BlockLines.enclosingCell_cellCentre_add hodd y a ha
    obtain ⟨P, nz, hz'⟩ := GaugeRemainderBounds.frame_bounds_on_patch_step hamb hodd
      (hf z hzS) hs hs' (by rw [e]; exact hdz)
    obtain ⟨Q, nb, hb'⟩ := GaugeRemainderBounds.frame_bounds_on_patch_step hamb hodd
      (hf b hbS) hs hs' (by rw [e]; exact hdb)
    have eq := congrArg (fun T => (frameChange S V b (X a))⁻¹ * T * frameChange S V z (X a + unitStep 0 i))
      (hz'.symm.trans hb')
    simp only [mul_assoc, inv_mul_cancel, inv_mul_cancel_left, mul_one] at eq
    unfold M; rw [hX, two_mul]
    refine (norm_sub_le_of_mul_eq (P := P) (Q := Q) ?_).trans (add_le_add nz nb)
    simpa only [patchFrameTransition, mul_assoc] using eq
  have hN : 0 < (cellSideLength F : ℝ) := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have ht : (0 : Lattice4) ∈ centredCube (F.blockSide ^ F.top) :=
    LatticePaths.mem_centredCube_of_betweenOrigin hv fun _ => ⟨min_le_left _ _, le_max_left _ _⟩
  rw [norm_sub_rev]
  refine (norm_sub_le_in_cube M (by positivity : 0 ≤ 2 * (Cs / cellSideLength F)) ht hv Good step
    (fun w hw => LatticePaths.mem_centredCube_of_betweenOrigin hv hw)).trans_eq ?_
  rw [show ((F.blockSide ^ F.top : ℕ) : ℝ) = cellSideLength F by simp [cellSideLength]]
  field_simp <;> ring
end YangMills.Construction.PatchFrameComparison
