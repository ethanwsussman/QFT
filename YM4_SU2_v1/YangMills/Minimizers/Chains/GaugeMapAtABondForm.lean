import YangMills.Minimizers.Chains.MeansOfAPotential
open scoped Quaternion Classical
noncomputable section
namespace YangMills.Construction.BondGauge
open BlockAverages GaugeMap PatchPoints PatchForms PatchPotentials PotentialMeans PatchGaps BondShares
  LatticeFractionalIntegration
section
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {Cs Ch : ℝ}

-- Split
def gluedOfForm (S : Finset F.Cell) (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    F.Site 0 → ℍ[ℝ] := gluedPotential S V (referenceFieldChain S V 0) (toQuaternionForm u)
def cutoffPart (S : Finset F.Cell) (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (s : F.Site 0) : ℍ[ℝ] :=
  ∑ y ∈ S, normalizedBump S s y • adjointAction (frameChange S V y s) (frameCellMean S V y (gluedOfForm S V u))
theorem formPlusGaugeDiff_eq (h : PotentialSetting S V Cs Ch) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (z₀ : F.Cell) {s : F.Site 0} {i : Fin 4} (hs : s ∈ sitesOfCells S 0) (hs' : s + unitStep 0 i ∈ sitesOfCells S 0) :
    formPlusGaugeDiff S V u s i = ∑ z ∈ S, cellPartition S s z • primitiveDefect S V z u s i +
      ∑ z ∈ S, (cellPartition S (s + unitStep 0 i) z - cellPartition S s z) •
        adjointAction (referenceFieldChain S V 0 s i) (potentialGap S V z z₀ u (s + unitStep 0 i)) -
      covariantDiff (referenceFieldChain S V 0) (cutoffPart S V u) s i := by
  have h₀ := PatchLocality.sum_cellPartition h.ambient h.odd_side hs
  have h₁ := PatchLocality.sum_cellPartition h.ambient h.odd_side hs'
  change toQuaternionForm u s i + covariantDiff (referenceFieldChain S V 0)
    (fun t => (∑ z ∈ S, cellPartition S t z • potentialSection S V z u t) - cutoffPart S V u t) s i = _
  simp only [primitiveDefect, covariantDiff,
    potentialGap, BlockLines.adjointAction_sub, BlockAverages.adjointAction_sum, BlockAverages.adjointAction_smul,
    smul_add, smul_sub, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, h₀, h₁, one_smul]
  abel
/-- At each endpoint, charge both the primitive defect and the variation of
the partition to the same site function before taking the shifted norm. -/
def gluingError (Cs Ch : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (z₀ z : F.Cell) (u : F.Site 0 →
    Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℝ := defectBound (Cs / (cellSideLength F : ℝ)) Ch S V z u t +
    weightConstant / (cellSideLength F : ℝ) * PatchDifferences.sectionNormOn S (potentialGap S V z z₀ u) t

theorem zero_le_weightConstant : 0 ≤ weightConstant := by
  have := one_le_cutoffBound
  unfold weightConstant; positivity
theorem norm_sum_gluing_le (h : PotentialSetting S V Cs Ch) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {z₀ : F.Cell} {s : F.Site 0} {i : Fin 4}
    (hs : s ∈ cellSites S z₀) (hs' : s + unitStep 0 i ∈ sitesOfCells S 0) (A : UnitQuaternion) :
    ‖∑ z ∈ S, cellPartition S s z • primitiveDefect S V z u s i +
      ∑ z ∈ S, (cellPartition S (s + unitStep 0 i) z - cellPartition S s z) •
        adjointAction A (potentialGap S V z z₀ u (s + unitStep 0 i))‖ ≤
      ∑ z ∈ cellBall S z₀ 2, gluingError Cs Ch S V z₀ z u s +
      ∑ z ∈ cellBall S z₀ 2, gluingError Cs Ch S V z₀ z u (s + unitStep 0 i) := by
  have hs₀ := (Finset.mem_filter.mp hs).1
  have hnear (x : F.Site 0) (y : F.Cell) (hxy : cellPartition S x y ≠ 0) :=
    GaugeRemainderBounds.cellSupDist_le_one_of_cellPartition_ne_zero h.odd_side hxy
  rw [← Finset.sum_add_distrib, GaugeRemainderBounds.sum_step_eq (i := i) h.odd_side hs₀ 1
    (cellPartition S) _ hnear, (Finset.mem_filter.mp hs).2, ← Finset.sum_add_distrib]
  · refine norm_sum_le_of_le _ fun z hz => ?_
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.1 hz
    set y' := enclosingCell (s + unitStep 0 i)
    have hy' : y' ∈ cellBall S z₀ 1 := by
      have hst : stepDisplacement (F := F) 0 ((i, true) : PathStep) = unitStep 0 i := by simp [stepDisplacement]
      unfold y'; rw [← hst]
      exact mem_cellBall_of_step (st := (i, true)) h.odd_side hs (by rwa [hst])
    have hsy : s + unitStep 0 i ∈ cellSites S y' := Finset.mem_filter.2 ⟨hs', rfl⟩
    obtain ⟨hy'S, hy'd⟩ := Finset.mem_filter.1 hy'
    have hz₀ : z₀ ∈ S := (mem_cellSites_iff_exists h.odd_side hs).1
    have p0 := h.mem_patchSiteSet_of_cellSupDist_le (z := z) hz₀ (by rw [cellSupDist_symm]; omega) hs
    have p1 : s + unitStep 0 i ∈ patchSiteSet S z := by
      refine h.mem_patchSiteSet_of_cellSupDist_le hy'S ?_ hsy
      have := BlockAverages.PatchLocality.cellSupDist_triangle z z₀ y'
      rw [cellSupDist_symm z z₀] at this; omega
    have hc := GaugeRemainderBounds.cellPartition_abs_sub_le h.ambient h.odd_side hs₀ hs' hzS
    rw [abs_sub_comm] at hc; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, BlockLines.norm_adjointAction,
      abs_of_nonneg (PatchLocality.cellPartition_nonneg _ _)]
    unfold gluingError; rw [← add_assoc, add_right_comm (defectBound _ _ _ _ _ _ s)]
    refine add_le_add ?_ ?_
    · refine (mul_le_of_le_one_left (norm_nonneg _) (PatchLocality.cellPartition_le_one _ hzS)).trans ?_
      refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg
        (div_nonneg zero_le_weightConstant h.cellSideLength_pos.le) (PatchDifferences.sectionNormOn_nonneg _ _)))
      refine le_trans (le_add_of_nonneg_right ?_) (norm_primitiveDefect_le (i := i) (x := s) h hzS u p0 p1 (Or.inl rfl))
      exact mul_nonneg (mul_nonneg (by norm_num) h.coldnessRatio_nonneg) (potentialNorm_nonneg u _)
    · simpa [PatchDifferences.sectionNormOn, hs'] using mul_le_mul_of_nonneg_right hc
        (norm_nonneg (potentialGap S V z z₀ u (s + unitStep 0 i)))
  · intro y h1 h2; simp [h1, h2]
def cutoffConstant : ℝ := 625 * cutoffBound + 162
theorem cutoffConstant_nonneg : 0 ≤ cutoffConstant := by
  have := one_le_cutoffBound
  unfold cutoffConstant; positivity
theorem norm_covariantDiff_cutoffPart_le (h : PotentialSetting S V Cs Ch)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {z₀ : F.Cell} {s : F.Site 0} {i : Fin 4} (hs : s ∈ cellSites S z₀)
    (hs' : s + unitStep 0 i ∈ sitesOfCells S 0) : ‖covariantDiff (referenceFieldChain S V 0) (cutoffPart S V u) s i‖ ≤
    ∑ y ∈ cellBall S z₀ 1, cutoffConstant / (cellSideLength F : ℝ) * ‖frameCellMean S V y (gluedOfForm S V u)‖ := by
  obtain ⟨hs₀, hcell⟩ := Finset.mem_filter.mp hs
  rw [covariantDiff, PatchDifferences.referenceFieldChain_zero_apply, ← hcell]
  refine (GaugeRemainderBounds.norm_bumpSum_sub_le h.ambient h.odd_side
    h.frames hs₀ hs' (fun y => frameCellMean S V y (gluedOfForm S V u))).trans ?_
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact div_le_div_of_nonneg_right (by unfold cutoffConstant; linarith [h.coldness_le_one])
    h.cellSideLength_pos.le
theorem norm_frameCellMean_gluedOfForm_le' {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
    (hN : CellNormFamily S Md Lf Sr σ K) (h : PotentialSetting S V Cs Ch)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {y : F.Cell} (hy : y ∈ S) :
    σ y * ‖frameCellMean S V y (gluedOfForm S V u)‖ ≤ K / (cellSideLength F : ℝ) *
      ∑ z ∈ cellBall S y 1, Md (PatchDifferences.sectionNormOn S (potentialGap S V z y u)) y := by
  let M z := PatchDifferences.sectionNormOn S (potentialGap S V z y u)
  let ψ := inFrame S V (gluedOfForm S V u) y
  have hterm (t) (ht : t ∈ cellSites S y) : ‖ψ t - sitePotential S V y u t‖ ≤ ∑ z ∈ cellBall S y 1, M z t := by
    have hts := (Finset.mem_filter.1 ht).1
    have hsum := GaugeRemainderBounds.norm_partition_sum_le h.odd_side ht (fun z => potentialGap S V z y u t)
      (fun z => M z t) (fun _ _ => by simp [M, PatchDifferences.sectionNormOn, hts])
    simp only [potentialGap, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      PatchLocality.sum_cellPartition h.ambient h.odd_side hts, one_smul] at hsum
    have e : adjointAction (frameChange S V y t)⁻¹ (potentialSection S V y u t) = sitePotential S V y u t :=
      CellBumps.adjointAction_inv_adjointAction _ _
    rw [← e, show ψ t = adjointAction (frameChange S V y t)⁻¹ (gluedOfForm S V u t) from rfl,
      ← BlockLines.adjointAction_sub, BlockLines.norm_adjointAction]
    exact hsum
  rw [← siteMean_inFrame h.odd_side, ← sub_zero (siteMean ψ y), ← siteMean_self_eq_zero h hy u,
    siteMean, siteMean, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ ha => hterm _ (mem_cellSites_of_centredCube h.odd_side hy ha)))
    (by positivity)) (hN.scale_pos y).le).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ =>
    (scale_mul_cellMean_le hN h.odd_side hy (M z)).trans_eq (by unfold M; ring)
end
-- Cell
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
def localBound (Md Sr : (F.Site 0 → ℝ) → F.Cell → ℝ) (Cs : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (T : F.Cell → ℝ) (z₀ : F.Cell) : ℝ :=
  ∑ x ∈ cellBall S z₀ 22, (Sr (curlNorm S V u) x + T x + Cs * Md (PatchDifferences.formNormOn S (toQuaternionForm u)) x)
def bondCellConstant (K Ch : ℝ) : ℝ :=
  4 * ((1 + K * 81) * (625 * (defectConstant K Ch + weightConstant * (2 * gapConstant K Ch))) +
    81 * (cutoffConstant * (K * (K * (81 * (K * (2 * gapConstant K Ch)))))))
theorem bondCellConstant_nonneg (hK : 0 ≤ K) (hCh : 0 ≤ Ch) : 0 ≤ bondCellConstant K Ch := by
  have h1 := defectConstant_nonneg hK hCh; have h2 := gapConstant_nonneg hK hCh
  have h3 := zero_le_weightConstant; have h4 := cutoffConstant_nonneg
  unfold bondCellConstant; positivity
theorem target_formPlusGaugeDiff_le (h : PotentialSetting S V Cs Ch) (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K)
    (hFT : ∀ b ∈ S, ∀ z ∈ cellBall S b 2, ∃ g : UnitQuaternion, ∀ x ∈ cellSites S b,
      ‖((patchFrameTransition S V z b x : UnitQuaternion) : ℍ[ℝ]) - (g : ℍ[ℝ])‖ ≤ Cs)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {T : F.Cell → ℝ} (hT0 : ∀ y, 0 ≤ T y)
    {z₀ : F.Cell} (hT : ∀ c ∈ innerBonds S F.top,
      σ c.1 * ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top c.1 c.2‖ ≤ T c.1)
    (hTop : ∀ z ∈ S, ∀ c ∈ innerBonds S F.top, enclosingCell c.1 ∈ cellBall S z 10 →
      enclosingCell (c.1 + unitStep F.top c.2) ∈ cellBall S z 10 →
      ‖BlockAverages.patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) c.1 c.2 -
        nestedAverage (BlockAverages.patchFrameForm S V z (toQuaternionForm u)) F.top c.1 c.2‖ ≤
      Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top c.1 c.2) (hz₀ : z₀ ∈ S) :
    Lf (PatchDifferences.formNormOn S (formPlusGaugeDiff S V u)) z₀ ≤
      bondCellConstant K Ch * localBound Md Sr Cs S V u T z₀ := by
  have hCh := h.kernelConst_nonneg
  have hc0 := h.coldness_nonneg
  have hNp := h.cellSideLength_pos
  set B := localBound Md Sr Cs S V u T z₀ with hB
  have total {z : F.Cell} (hd : cellSupDist z₀ z ≤ 2) : ∑ x ∈ cellBall S z 2, T x + nearTotal Md Sr Cs S V u z ≤ B := by
    have extend {d : ℕ} (hd' : d ≤ 20) {f : F.Cell → ℝ} (hf : ∀ x, 0 ≤ f x) :
        ∑ x ∈ cellBall S z d, f x ≤ ∑ x ∈ cellBall S z₀ 22, f x := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hf x)
      obtain ⟨hx, hdx⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hx, by have := BlockAverages.PatchLocality.cellSupDist_triangle z₀ z x; omega⟩
    rw [hB, localBound, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      nearTotal, curlTotal, formTotal, ← add_assoc, add_comm (∑ x ∈ cellBall S z 2, T x)]
    exact add_le_add (add_le_add (extend le_rfl (hN.isSeminorm_source.nonneg _))
      (extend (by decide) hT0)) (mul_le_mul_of_nonneg_left (extend le_rfl (hN.isSeminorm_base.nonneg _)) hc0)
  have near {z : F.Cell} (hd : cellSupDist z₀ z ≤ 2) : nearTotal Md Sr Cs S V u z ≤ B :=
    (le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => hT0 x)).trans (total hd)
  have hB0 : 0 ≤ B := (nearTotal_nonneg hc0 hN u z₀).trans (near (by simp [cellSupDist]))
  let cD := defectConstant K Ch; let cG := gapConstant K Ch
  have hcD0 : 0 ≤ cD := defectConstant_nonneg hK hCh
  have hcG0 : 0 ≤ cG := gapConstant_nonneg hK hCh
  have hsh := zero_le_weightConstant
  have hbu := cutoffConstant_nonneg
  have gapB {b z y : F.Cell} : b ∈ cellBall S z₀ 2 → z ∈ cellBall S z₀ 2 → cellSupDist z b ≤ 2 →
      y ∈ cellBall S b 2 → Lf (PatchDifferences.sectionNormOn S (potentialGap S V z b u)) y ≤
        (cellSideLength F : ℝ) * (cG * (2 * B)) := fun hb hz hd hy => by
    obtain ⟨hbS, hbd⟩ := Finset.mem_filter.1 hb
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.1 hz
    obtain ⟨g, hg⟩ := hFT b hbS z (Finset.mem_filter.2 ⟨hzS, by rw [cellSupDist_symm]; exact hd⟩)
    have h1 := target_sectionNormOn_potentialGap_le h hK hN hbS hzS hd u hg hT0 hT (hTop z hzS) hy
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((add_le_add (total hzd) (near hbd)).trans_eq (two_mul B).symm) hcG0) hNp.le)
  have hbox12 {x : F.Cell} (hx : x ∈ cellBall S z₀ 1) : x ∈ cellBall S z₀ 2 :=
    BlockLines.cellBall_mono S z₀ (by decide) hx
  have hself : z₀ ∈ cellBall S z₀ 2 := Finset.mem_filter.2 ⟨hz₀, by simp [cellSupDist]⟩
  let Y (t) := ∑ z ∈ cellBall S z₀ 2, gluingError Cs Ch S V z₀ z u t
  have hY0 (t) : 0 ≤ Y t := Finset.sum_nonneg fun z _ =>
    add_nonneg (defectBound_nonneg h.coldnessRatio_nonneg hCh u t)
      (mul_nonneg (div_nonneg hsh hNp.le) (PatchDifferences.sectionNormOn_nonneg _ t))
  have hYoff (t) (ht : t ∉ sitesOfCells S 0) : Y t = 0 := Finset.sum_eq_zero fun z _ => by
    have hn : t ∉ patchSiteSet S z := fun h2 => ht (h.patchSiteSet_subset z h2)
    unfold gluingError; simp [defectBound_of_not_mem u hn, PatchDifferences.sectionNormOn, ht]
  let E := 625 * (cD * B + weightConstant * (cG * (2 * B)))
  have hE : 0 ≤ E := by unfold E; positivity
  have bY (y) (hy : y ∈ cellBall S z₀ 2) : Lf Y y ≤ E := by
    refine (hN.isSeminorm_target.sum_le _ (fun z => gluingError Cs Ch S V z₀ z u) y).trans ?_
    unfold E; refine BlockLines.sum_cellBall_le (by norm_num) (by positivity) fun z hz => ?_
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.1 hz
    unfold gluingError; refine (hN.isSeminorm_target.add_le _ _ y).trans (add_le_add ?_ ?_)
    · exact (target_defectBound_le h hK hN hzS u y).trans (mul_le_mul_of_nonneg_left (near hzd) hcD0)
    · rw [hN.isSeminorm_target.smul, abs_of_nonneg (div_nonneg hsh hNp.le)]
      have hgap := gapB hself hz (by rwa [cellSupDist_symm]) hy
      exact (mul_le_mul_of_nonneg_left hgap (div_nonneg hsh hNp.le)).trans_eq (by field_simp)
  have shift (i : Fin 4) : Lf (fun t => Y t + Y (t + unitStep 0 i)) z₀ ≤ (1 + K * 81) * E := by
    refine (hN.isSeminorm_target.add_le _ _ z₀).trans ?_; rw [add_mul, one_mul, mul_assoc]
    refine add_le_add (bY _ hself) ((hN.target_shift_le (i, true) Y z₀ hYoff).trans ?_)
    exact mul_le_mul_of_nonneg_left (BlockLines.sum_cellBall_le (by norm_num) hE fun y hy => bY y (hbox12 hy)) hK
  let m (y : F.Cell) := ‖frameCellMean S V y (gluedOfForm S V u)‖
  have hm0 (y) : 0 ≤ m y := norm_nonneg _
  let c2 := cutoffConstant / (cellSideLength F : ℝ)
  have hc20 : 0 ≤ c2 := div_nonneg hbu hNp.le
  let W (_ : F.Site 0) := ∑ y ∈ cellBall S z₀ 1, c2 * m y * 1
  have hW0 (t) : 0 ≤ W t := Finset.sum_nonneg fun z _ => by positivity [hm0 z]
  have hpt (t) (ht : t ∈ cellSites S z₀) : |PatchDifferences.formNormOn S (formPlusGaugeDiff S V u) t| ≤
      |∑ i, (Y t + Y (t + unitStep 0 i) + W t)| := by
    have hts : t ∈ sitesOfCells S 0 := (Finset.mem_filter.1 ht).1
    rw [abs_of_nonneg (zero_le_formNormOn _ t), abs_of_nonneg (Finset.sum_nonneg fun i _ =>
      add_nonneg (add_nonneg (hY0 t) (hY0 _)) (hW0 t))]
    refine Finset.sum_le_sum fun i _ => ?_; split_ifs with hb
    · have hs' : t + unitStep 0 i ∈ sitesOfCells S 0 := (Finset.mem_filter.1 hb).2
      rw [formPlusGaugeDiff_eq h u z₀ hts hs']
      refine (norm_sub_le _ _).trans (add_le_add (norm_sum_gluing_le h u ht hs' _) ?_)
      simpa [W, m, c2] using norm_covariantDiff_cutoffPart_le h u ht hs'
    · exact add_nonneg (add_nonneg (hY0 t) (hY0 _)) (hW0 t)
  have bM (y) (hy : y ∈ cellBall S z₀ 1) : σ y * m y ≤ 81 * (K * (cG * (2 * B))) := by
    obtain ⟨hyS, hyd⟩ := Finset.mem_filter.1 hy; have hy2 := hbox12 hy
    refine (norm_frameCellMean_gluedOfForm_le' hN h u hyS).trans ?_; rw [Finset.mul_sum]
    refine BlockLines.sum_cellBall_le (by norm_num) (by positivity) fun z hz => ?_
    obtain ⟨hzS, hzd⟩ := Finset.mem_filter.1 hz
    have hz2 : z ∈ cellBall S z₀ 2 := Finset.mem_filter.2 ⟨hzS, by
      have := BlockAverages.PatchLocality.cellSupDist_triangle z₀ y z
      omega⟩
    have a2 := (hN.base_le_target (PatchDifferences.sectionNormOn S (potentialGap S V z y u)) y).trans
      (gapB hy2 hz2 (by rw [cellSupDist_symm]; omega) (Finset.mem_filter.2 ⟨hyS, by simp [cellSupDist]⟩))
    exact (mul_le_mul_of_nonneg_left a2 (div_nonneg hK hNp.le)).trans_eq (by field_simp)
  have bW : Lf W z₀ ≤ 81 * (cutoffConstant * (K * (K * (81 * (K * (cG * (2 * B))))))) := by
    simp only [W, ← Finset.sum_mul]
    rw [hN.isSeminorm_target.smul, abs_of_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg hc20 (hm0 y))]
    exact GaugeRemainderBounds.cutoff_mean_le hN hK hc20 hbu (div_mul_cancel₀ cutoffConstant hNp.ne').le
      (by positivity) hm0 bM
  refine (hN.isSeminorm_target.mono_abs _ _ _ hpt).trans
    ((hN.isSeminorm_target.sum_le Finset.univ (fun i t => Y t + Y (t + unitStep 0 i) + W t) z₀).trans ?_)
  have per (i : Fin 4) := (hN.isSeminorm_target.add_le (fun t => Y t + Y (t + unitStep 0 i)) W z₀).trans
    (add_le_add (shift i) bW)
  refine (Finset.sum_le_sum (fun i _ => per i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold bondCellConstant E cD cG
  push_cast; ring
end YangMills.Construction.BondGauge
end

namespace YangMills.Construction.GaugeCurlBound
open BlockAverages PatchForms PatchPotentials PotentialMeans BondGauge PatchDifferences PatchFrames PatchPoints GaugeMap
  LatticeFractionalIntegration FiniteDifferences
section Forms
variable {F : BlockFrame} {S : Finset F.Cell}
theorem curlNorm_le_cellPlaquetteNorm {q : ℝ} (hq : 1 ≤ q) {w : F.Site 0 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (V : F.GaugeField F.top) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (z : F.Cell) : weightedLpNormOnCell q S w
    (curlNorm S V u) z ≤ 16 * cellPlaquetteNorm q S w (linearizedCurl (referenceFieldChain S V 0) u) z := by
  have h := (BondSiteNorms.weightedLpNormOnCell_sum_indexSlice_bounds hq (S := S)
    (Bd := innerPlaquettes S 0) (z := z) (fun _ hp => (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1)
    (g := fun p => ‖linearizedCurl (referenceFieldChain S V 0) u p‖) (fun _ => norm_nonneg _) hw).2
  simpa only [curlNorm, BondSiteNorms.indexSlice, Fintype.sum_prod_type, cellPlaquetteNorm,
    Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat] using! h
theorem cellPlaquetteNorm_nonneg (q : ℝ) {w : F.Site 0 → ℝ} (hw : ∀ x, 0 ≤ w x)
    (g : F.Site 0 × Fin 4 × Fin 4 → ℍ[ℝ]) (z : F.Cell) : 0 ≤ cellPlaquetteNorm q S w g z :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (hw _) (norm_nonneg _)) _) _
end Forms
section Tops
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
theorem classWeight_top (F : BlockFrame) (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0)
    (c : F.Cell) : classWeight F φ θ p F.top c = Real.exp (φ c) := by
  have hN := BlockAverages.blockScale_pos F hL
  have e : scaleRadius F F.top p c = (F.blockSide : ℝ) ^ F.top := by
    simp only [scaleRadius]; exact min_eq_left (le_max_left _ _)
  simp only [e, div_self hN.ne', Real.one_rpow, mul_one, enclosingCell_self, classWeight]
theorem exp_mul_norm_le_cellTopNorm (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0)
    (f : F.Cell → Fin 4 → ℍ[ℝ]) {c : F.Cell × Fin 4} (hc : c ∈ innerBonds S F.top) :
    Real.exp (φ c.1) * ‖f c.1 c.2‖ ≤ cellTopNorm S (classWeight F φ θ p F.top) f c.1 := by
  have hm : c ∈ bondsOver S {c.1} F.top := by simp [bondsOver, hc, enclosingCell_self]
  rw [← classWeight_top F hL φ θ p]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun c' : F.Cell × Fin 4 =>
    (classWeight F φ θ p F.top c'.1 * ‖f c'.1 c'.2‖) ^ 2) (fun _ _ => sq_nonneg _) hm)
end Tops
theorem edgeBounds {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
    {Cs : ℝ} {m : ℕ} (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hm : 32 ≤ m)
    (hreg : IsOrthantRegular S m) (hp : ReferencePatchBound S V Cs) (hz : z ∈ S) : IsPatchFrame S V z Cs := by
  have mem {x : F.Site 0} (hx : x ∈ patchSiteSet S z) : patchChart S z (baseSite x) ∈ patchLocalSites S z := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    rw [CellBumps.baseSite_zero, patchChart_patchSite hamb hodd (S := S) (z := z) (patchDomain_coord_bounds ha)]
    exact ⟨patchDomain_coord_bounds ha, (enclosingCell_patchSite hodd hreg hm ha).1⟩
  intro t i ht ht'; have h := hp 0 (Nat.succ_pos _) z hz t i (mem ht) (mem ht')
  simpa only [unitDeviation, referenceInPatchFrame, gaugeTransform, CellBumps.baseSite_zero,
    referenceFieldChain_zero_apply, inv_inv, framedTransport, levelScale, Nat.sub_zero, cellSideLength,
    Int.cast_pow, Int.cast_natCast, one_div, one_mul, inv_pow, div_eq_mul_inv] using h

structure GaugeFrameBounds {F : BlockFrame} (S : Finset F.Cell) (V : F.GaugeField F.top) (Cs Ch : ℝ) : Prop where
  context : PotentialSetting S V Cs Ch
  transition : ∀ y ∈ S, ∀ z ∈ cellBall S y 2, ∀ b ∈ cellBall S y 2, ∃ g : UnitQuaternion,
    ∀ x ∈ cellSites S y, ‖(patchFrameTransition S V z b x : ℍ[ℝ]) - g‖ ≤ Cs
  top : ∀ u : F.Site 0 → Fin 4 → imaginaryQuaternions, ∀ z ∈ S, ∀ c ∈ innerBonds S F.top,
    enclosingCell c.1 ∈ cellBall S z 10 → enclosingCell (c.1 + unitStep F.top c.2) ∈ cellBall S z 10 →
    ‖patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) c.1 c.2 -
      nestedAverage (BlockAverages.patchFrameForm S V z (toQuaternionForm u)) F.top c.1 c.2‖ ≤
      Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top c.1 c.2
  curvature : ∀ p ∈ innerPlaquettes S 0, plaquetteDefect (referenceFieldChain S V 0) p ≤ Cs * levelScale F 0 ^ 2

def gaugeFrameBoundsStatement : Prop := ∃ (C c Ch : ℝ) (L₀ : ℕ), 0 < C ∧ 0 < c ∧ 0 < Ch ∧
    OnLargeColdTopFields L₀ c fun F S s V => GaugeFrameBounds S V (C * s) Ch

theorem gaugeFrameBounds (hHo : randomStaircaseHomotopyStatement)
    (hTA : patchNestedAverageStatement) (hRef : referenceBoundsStatement) : gaugeFrameBoundsStatement := by
  obtain ⟨Ch, hCh, hHom⟩ := hHo
  obtain ⟨C4, c4, L4, hC4, hc4, hRef⟩ := hRef
  obtain ⟨C3, c3, L3, hC3, hc3, hTop⟩ := hTA
  let Cc := 8 * C4 + C3
  have hCc0 : 0 < Cc := by unfold Cc; positivity
  refine ⟨Cc, min c3 (min c4 (1 / Cc)), Ch, max L3 L4, hCc0, by positivity, hCh, ?_⟩
  intro F m S hodd hL1 hamb hm hreg s V hs0 hsc hcold
  obtain ⟨hsc3, hsc4, hs⟩ := (le_min_iff.mp hsc).imp id le_min_iff.mp; obtain ⟨hL3, hL4⟩ := max_le_iff.mp hL1
  obtain ⟨href, hcurv, -⟩ := hRef F m S hodd hL4 hamb hm hreg s V hs0 hsc4 hcold
  have hframe (z) (hz : z ∈ S) : IsPatchFrame S V z (C4 * s) := edgeBounds hamb hodd (by omega : 32 ≤ m) hreg href hz
  have hle2 : 8 * (C4 * s) ≤ Cc * s := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC3.le) hs0.le
  have hle3 : C3 * s ≤ Cc * s := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs0.le
  have hle4 : C4 * s ≤ Cc * s := by linarith [mul_nonneg hC4.le hs0.le]
  refine ⟨⟨hamb, hodd, ⟨m, by omega, hreg⟩, ?_, by positivity, ?_, hCh.le, hHom⟩, ?_, ?_, ?_⟩
  · exact @fun z hz t i ht ht' => (hframe z hz ht ht').trans (div_le_div_of_nonneg_right hle4
      (by exact_mod_cast (cellSideLength_pos (F := F) hodd.pos).le))
  · rwa [mul_comm, ← le_div_iff₀ hCc0]
  · intro y hy z hz b hb
    obtain ⟨g, h⟩ := PatchFrameComparison.on_cell hamb hodd (by positivity) hframe hy hz hb
    exact ⟨g, fun x hx => (h x hx).trans hle2⟩
  · intro u z hz c hc h1 h2
    have t := hTop F m S hodd hL3 hamb hm hreg s V hs0 hsc3 hcold z hz u F.top le_rfl c hc h1 h2
    simp only [Nat.sub_self, pow_zero, mul_one] at t
    exact t.trans (mul_le_mul_of_nonneg_right hle3
      (nestedAverage_nonneg (g0 := fun x i => ‖(u x i : ℍ[ℝ])‖) (fun _ _ => norm_nonneg _) F.top c.1 c.2))
  · exact fun p hp => (hcurv 0 (Nat.succ_pos _) p hp).trans (mul_le_mul_of_nonneg_right hle4 (sq_nonneg _))

theorem gaugeMapCurlBound (hFrames : gaugeFrameBoundsStatement) (hKe : cellKernelBoundsStatement) :
    gaugeMapCurlBoundStatement := by
  obtain ⟨K, hK, hKer⟩ := hKe
  obtain ⟨Cc, c, Ch, L₀, hCc0, hc, hCh, hData⟩ := hFrames
  let cC := bondCellConstant K Ch
  have hcC0 : 0 ≤ cC := bondCellConstant_nonneg hK.le hCh.le
  let Cf := max (4 * cC * 16) (4 * cC * 4 * Cc) + 1
  have hCf1 : 0 < Cf := by unfold Cf; positivity
  refine ⟨c, Cf, L₀, hc, hCf1, ?_⟩; intro F m S hodd hL1 hamb hm hreg s V hs0 hsc hcold u
  have data := hData F m S hodd hL1 hamb hm hreg s V hs0 hsc hcold; have hCs0 := data.context.coldness_nonneg
  intro φ θ del p hθ hdel hlip z₀ hz₀; have hN := hKer F m S hodd hamb hm hreg φ θ del p hθ hdel hlip
  obtain ⟨hw0, hρ⟩ := BondSiteNorms.classWeights_nonneg φ θ p 0
  let T := cellTopNorm S (classWeight F φ θ p F.top) (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top)
  have hT0 (y) : 0 ≤ T y := Real.sqrt_nonneg _
  have key := target_formPlusGaugeDiff_le data.context hK.le hN
    (fun b hb z hz => data.transition b hb z hz b (Finset.mem_filter.2 ⟨hb, by simp [cellSupDist]⟩))
    u hT0 (fun _ hc => exp_mul_norm_le_cellTopNorm hodd.pos φ θ p _ hc) (data.top u) hz₀
  have e1 := BondSiteNorms.cellBondNorm_bounds (S := S) (by norm_num : (1 : ℝ) ≤ 4) hw0 (formPlusGaugeDiff S V u) z₀
  have e2 := BondSiteNorms.cellBondNorm_bounds (S := S) (by norm_num : (1 : ℝ) ≤ 2) hρ (formPlusGaugeDiff S V u) z₀
  have hLHS := add_le_add e1.1 e2.1; rw [← mul_add] at hLHS
  refine (hLHS.trans (mul_le_mul_of_nonneg_left key (by norm_num))).trans ?_
  change 4 * (cC * localBound _ _ _ _ _ _ T z₀) ≤ _
  rw [← mul_assoc, localBound, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_; rw [mul_add]
  have h4 : 0 ≤ 4 * cC := by positivity
  refine add_le_add ?_ ?_
  · have b1 : 4 * cC * 16 ≤ Cf := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have a1 := curlNorm_le_cellPlaquetteNorm (S := S) (by norm_num : (1 : ℝ) ≤ 2) hw0 V u x
    have a2 := hT0 x; unfold T at a2 ⊢
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b1 (add_nonneg (cellPlaquetteNorm_nonneg _ hw0 _ x) a2))
    rw [mul_assoc (4 * cC)]; exact mul_le_mul_of_nonneg_left (by linarith only [a1, a2]) h4
  · have b2 : 4 * cC * 4 * Cc ≤ Cf := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have a1 := BondSiteNorms.weightedLpNormOnCell_formNormOn_le (S := S)
      (by norm_num : (1 : ℝ) ≤ 4) hw0 (toQuaternionForm u) x
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 hCs0) h4).trans ?_
    exact le_of_eq_of_le (by unfold toQuaternionForm; ring) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right b2 hs0.le)
      (BondSiteNorms.cellBondNorm_nonneg (S := S) 4 hw0 (toQuaternionForm u) x))
end YangMills.Construction.GaugeCurlBound
