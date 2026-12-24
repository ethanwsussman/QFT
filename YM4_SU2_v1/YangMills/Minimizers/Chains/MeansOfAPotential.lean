import YangMills.Minimizers.Chains.SitesOfAPatch
import YangMills.Minimizers.Chains.SliceNormAgainstTheForm
open scoped Quaternion Classical
noncomputable section
open YangMills.Construction.PatchDifferences (HomotopyKernels sectionNormOn_nonneg
  restrictToPatch_of_mem cellMean cellMean_const cellMean_congr)
namespace YangMills.Construction.PotentialMeans
open BlockAverages GaugeMap PatchFrames PatchPoints PatchForms PatchPotentials LatticeFractionalIntegration BondShares
section Flat
theorem sum_range_mul {E : Type} [AddCommMonoid E] (L M : ℕ) (G : ℕ → E) :
    ∑ r ∈ Finset.range L, ∑ r' ∈ Finset.range M, G (M * r + r') = ∑ R ∈ Finset.range (L * M), G R := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add, mul_comm M L]
variable {F : BlockFrame}
theorem baseSite_refineSite_add_line {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) (h h' : Lattice4)
    (r r' : ℕ) (i : Fin 4) : baseSite (refineSite y + siteOfCoords j h + (r : ℤ) • unitStep j i) +
    siteOfCoords 0 h' + (r' : ℤ) • unitStep 0 i = baseSite y + siteOfCoords 0
    (fun k => ((F.blockSide ^ j : ℕ) : ℤ) * h k + h' k) + ((F.blockSide ^ j * r + r' : ℕ) : ℤ) • unitStep 0 i := by
  have e1 : refineSite y + siteOfCoords j h + (r : ℤ) • unitStep j i =
      refineSite y + siteOfCoords j (h + (r : ℤ) • basisVector i) := by
    rw [siteOfCoords_add, LocalQuarticNorms.siteOfCoords_zsmul, unitStep_eq, add_assoc]
  rw [e1, baseSite_add j (by omega), baseSite_refineSite j hj]
  simp only [unitStep_eq, ← LocalQuarticNorms.siteOfCoords_zsmul]; simp only [add_assoc, ← siteOfCoords_add]
  congr 2; funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
theorem nestedAverage_eq_flat {E : Type} [AddCommMonoid E] [Module ℝ E] (hodd : Odd F.blockSide)
    (f : F.Site 0 → Fin 4 → E) (j : ℕ) (hj : j ≤ F.top) (y : F.Site j) (i : Fin 4) :
    nestedAverage f j y i = (1 / ((F.blockSide : ℝ) ^ j) ^ 4) • ∑ h ∈ centredCube (F.blockSide ^ j), ∑ r ∈
    Finset.range (F.blockSide ^ j), f (baseSite y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i) i := by
  induction j with
  | zero =>
    simp only [pow_zero, centredCube_one, Finset.sum_singleton, Finset.range_one]
    simp [nestedAverage, CellBumps.baseSite_zero, siteOfCoords_zero]
  | succ j ih =>
    have hj' : j ≤ F.top := by omega
    have hM : Odd (F.blockSide ^ j) := hodd.pow
    show bondLineAverage (nestedAverage f j) (y, i) = _
    simp only [bondLineAverage]; simp only [ih hj', baseSite_refineSite_add_line hj]
    rw [pow_succ' (F.blockSide : ℝ) j, mul_pow, pow_succ F.blockSide j,
      centredCube_sum_digits hM hodd, mul_comm (F.blockSide ^ j) F.blockSide]
    simp only [← Finset.smul_sum]; rw [smul_smul, div_mul_div_comm, one_mul]; congr 1
    refine Finset.sum_congr rfl fun h _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    exact sum_range_mul F.blockSide (F.blockSide ^ j) (fun R =>
      f (baseSite y + siteOfCoords 0 (fun k => ((F.blockSide ^ j : ℕ) : ℤ) * h k + h' k) + (R : ℤ) • unitStep 0 i) i)
theorem nestedAverage_top_eq {E : Type} [AddCommMonoid E] [Module ℝ E] (hodd : Odd F.blockSide)
    (f : F.Site 0 → Fin 4 → E) (y : F.Cell) (i : Fin 4) : nestedAverage f F.top y i = (1 / (cellSideLength F : ℝ) ^ 4) •
      ∑ h ∈ centredCube (F.blockSide ^ F.top), ∑ r ∈ Finset.range (F.blockSide ^ F.top),
        f (cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i) i := by
  rw [nestedAverage_eq_flat hodd f F.top le_rfl y i, cellSideLength_cast, ReferenceBounds.baseSite_cell]
def siteMean (ψ : F.Site 0 → ℍ[ℝ]) (y : F.Cell) : ℍ[ℝ] :=
  (1 / (cellSideLength F : ℝ) ^ 4) • ∑ h ∈ centredCube (F.blockSide ^ F.top), ψ (cellCentre 0 y + siteOfCoords 0 h)
theorem cellCentre_add_unitStep (y : F.Cell) (i : Fin 4) : cellCentre (F := F) 0 (y + unitStep F.top i) =
      cellCentre 0 y + ((F.blockSide ^ F.top : ℕ) : ℤ) • unitStep 0 i := by
  rw [unitStep_eq, cellCentre_add 0 (Nat.zero_le _), unitStep_eq, ← LocalQuarticNorms.siteOfCoords_zsmul]
  congr 2
private theorem line_step (x v : F.Site 0) (r : ℕ) : x + (r : ℤ) • v + v = x + ((r + 1 : ℕ) : ℤ) • v := by
  push_cast; rw [add_smul, one_smul, add_assoc]
theorem sum_lines_eq_siteMean_sub (ψ : F.Site 0 → ℍ[ℝ]) (y : F.Cell) (i : Fin 4) :
    (1 / (cellSideLength F : ℝ) ^ 4) • ∑ h ∈ centredCube (F.blockSide ^ F.top), ∑ r ∈ Finset.range (F.blockSide ^ F.top),
        (ψ (cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i + unitStep 0 i) -
          ψ (cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i)) =
      siteMean ψ (y + unitStep F.top i) - siteMean ψ y := by
  simp only [siteMean]; rw [← smul_sub, ← Finset.sum_sub_distrib]; congr 1
  refine Finset.sum_congr rfl fun h _ => ?_; simp only [line_step]
  rw [Finset.sum_range_sub (fun r : ℕ => ψ (cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i))]
  rw [cellCentre_add_unitStep, add_right_comm]; simp
variable {S : Finset F.Cell}
theorem mem_cellSites_union_of_line (hodd : Odd F.blockSide) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) {h : Lattice4} (hh : h ∈ centredCube (F.blockSide ^ F.top))
    {r : ℕ} (hr : r ≤ F.blockSide ^ F.top) : cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i ∈
    cellSites S y ∪ cellSites S (y + unitStep F.top i) := by
  rw [unitStep_eq 0, add_assoc, ← LocalQuarticNorms.siteOfCoords_zsmul, ← siteOfCoords_add]
  rcases LocalQuarticNorms.twoBlockHull_split hodd.pow
    (BlockLines.add_smul_basisVector_mem_twoBlockHull hh i hr) with hleft | hright
  · exact Finset.mem_union_left _ (mem_cellSites_of_centredCube hodd hy hleft)
  · refine Finset.mem_union_right _ ?_; have hm := mem_cellSites_of_centredCube hodd hy' hright
    rw [cellCentre_add_unitStep, unitStep_eq 0, ← LocalQuarticNorms.siteOfCoords_zsmul,
      add_assoc, ← siteOfCoords_add, add_comm (((F.blockSide ^ F.top : ℕ) : ℤ) • basisVector i), sub_add_cancel] at hm
    exact hm
theorem sum_line_le (hodd : Odd F.blockSide) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) (g : F.Site 0 → ℝ) (hg : ∀ t, 0 ≤ g t) {r : ℕ} (hr : r ≤ F.blockSide ^ F.top) :
    ∑ h ∈ centredCube (F.blockSide ^ F.top), g (cellCentre 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i) ≤
      ∑ t ∈ cellSites S y, g t + ∑ t ∈ cellSites S (y + unitStep F.top i), g t := by
  have hinj : Set.InjOn (fun h : Lattice4 => cellCentre (F := F) 0 y + siteOfCoords 0 h + (r : ℤ) • unitStep 0 i)
      (centredCube (F.blockSide ^ F.top) : Set Lattice4) := fun ⦃h⦄ hh ⦃h'⦄ hh' e =>
    siteOfCoords_injOn_centredCube hodd hh hh' (add_left_cancel (add_right_cancel e))
  refine (FinitePowerEstimates.sum_comp_le_of_injOn (g := g) hinj
    (fun _ hh => mem_cellSites_union_of_line hodd hy hy' hh hr) (fun x _ => hg x)).trans ?_
  rw [← Finset.sum_union_inter]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hg t)
theorem scale_mul_flatMean_le {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
    (hN : CellNormFamily S Md Lf Sr σ K) (hodd : Odd F.blockSide) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S)
    (hd : cellSupDist y (y + unitStep F.top i) ≤ 22) (g : F.Site 0 → ℝ) (hg : ∀ t, 0 ≤ g t) (ρ : ℕ → ℕ)
    (hρ : ∀ r, r < F.blockSide ^ F.top → ρ r ≤ F.blockSide ^ F.top) :
    σ y * ((1 / (cellSideLength F : ℝ) ^ 4) * ∑ h ∈ centredCube (F.blockSide ^ F.top),
        ∑ r ∈ Finset.range (F.blockSide ^ F.top), g (cellCentre 0 y + siteOfCoords 0 h + (ρ r : ℤ) • unitStep 0 i)) ≤
      K * Md g y + K * (K * Md g (y + unitStep F.top i)) := by
  have hNp : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  let b := y + unitStep F.top i; let T z := ∑ t ∈ cellSites S z, g t
  have hσ := hN.scale_pos y
  have hK := nonneg_of_mul_nonneg_left (hσ.le.trans (hN.scale_le_of_near y y (by simp [cellSupDist]))) hσ
  rw [Finset.sum_comm]
  have hs := Finset.sum_le_card_nsmul (Finset.range (F.blockSide ^ F.top)) (fun r => ∑ h ∈ centredCube
    (F.blockSide ^ F.top), g (cellCentre 0 y + siteOfCoords 0 h + (ρ r : ℤ) • unitStep 0 i)) (T y + T b)
    (fun r hr => sum_line_le hodd hy hy' g hg (hρ r (Finset.mem_range.1 hr)))
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_pow, ← cellSideLength_cast F] at hs
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hσ.le).trans ?_
  have h1 : σ y * T b ≤ K * σ b * T b :=
    mul_le_mul_of_nonneg_right (hN.scale_le_of_near y b hd) (Finset.sum_nonneg fun t _ => hg t)
  have h2 := mul_le_mul_of_nonneg_left (hN.mean_le g b) hK
  rw [show 1 / (cellSideLength F : ℝ) ^ 4 * ((cellSideLength F : ℝ) * (T y + T b)) =
    (T y + T b) / (cellSideLength F : ℝ) ^ 3 by field_simp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold T b at *
  linarith only [hN.mean_le g y, h1, h2]
end Flat
section Top
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
open PatchDifferences in
theorem scale_mul_nestedAverage_norm_le (hodd : Odd F.blockSide) (hN : CellNormFamily S Md Lf Sr σ K)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {y : F.Cell}
    {i : Fin 4} (hy : y ∈ S) (hy' : y + unitStep F.top i ∈ S) (hd : cellSupDist y (y + unitStep F.top i) ≤ 22) :
    σ y * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top y i ≤ K * Md (formNormOn S (toQuaternionForm u)) y +
        K * (K * Md (formNormOn S (toQuaternionForm u)) (y + unitStep F.top i)) := by
  have hNp : (0 : ℝ) < cellSideLength F := by exact_mod_cast cellSideLength_pos (F := F) hodd.pos
  have hsite : ∀ {g : Lattice4}, g ∈ centredCube (F.blockSide ^ F.top) → ∀ {r : ℕ}, r ≤ F.blockSide ^ F.top →
      cellCentre 0 y + siteOfCoords 0 g + (r : ℤ) • unitStep 0 i ∈ sitesOfCells S 0 := fun {g} hg {r} hr => by
    rcases Finset.mem_union.1 (mem_cellSites_union_of_line hodd hy hy' hg hr) with h2 | h2 <;> exact (Finset.mem_filter.1 h2).1
  have h2 := scale_mul_flatMean_le hN hodd hy hy' hd (formNormOn S (toQuaternionForm u))
    (zero_le_formNormOn _) (fun r => r) (fun r hr => hr.le)
  refine (mul_le_mul_of_nonneg_left ?_ (hN.scale_pos y).le).trans h2; rw [nestedAverage_top_eq hodd, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun r hr => ?_) (by positivity)
  have hr' := Finset.mem_range.1 hr
  have p0 := hsite hg (r := r) hr'.le; have p1 := hsite hg (r := r + 1) hr'
  exact PatchForms.norm_le_formNormOn (S := S) (toQuaternionForm u) (PatchForms.mem_innerBonds_of_step p0 p1 (line_step _ _ r))
/-- A line telescopes up to the accumulated endpoint errors. -/
theorem telescope_endpoints (hN : CellNormFamily S Md Lf Sr σ K) (hodd : Odd F.blockSide) {y : F.Cell} {i : Fin 4} (hy : y ∈ S)
    (hy' : y + unitStep F.top i ∈ S) (hd : cellSupDist y (y + unitStep F.top i) ≤ 22)
    (f : F.Site 0 → Fin 4 → ℍ[ℝ]) (ψ : F.Site 0 → ℍ[ℝ])
    (P Q : F.Site 0 → ℝ) (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ x ∈ cellSites S y ∪ cellSites S (y + unitStep F.top i),
      x + unitStep 0 i ∈ cellSites S y ∪ cellSites S (y + unitStep F.top i) →
      ‖f x i - (ψ (x + unitStep 0 i) - ψ x)‖ ≤ a * P x + b * Q (x + unitStep 0 i)) :
    σ y * ‖nestedAverage f F.top y i - (siteMean ψ (y + unitStep F.top i) - siteMean ψ y)‖ ≤
      a * (K * Md P y + K * (K * Md P (y + unitStep F.top i))) +
      b * (K * Md Q y + K * (K * Md Q (y + unitStep F.top i))) := by
  have hp := scale_mul_flatMean_le hN hodd hy hy' hd P hP (fun r => r) (fun r hr => hr.le)
  have hq := scale_mul_flatMean_le hN hodd hy hy' hd Q hQ (fun r => r + 1) (fun _ hr => hr)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, mul_left_comm a, mul_left_comm b, ← mul_add,
    nestedAverage_top_eq hodd, ← sum_lines_eq_siteMean_sub, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity))
    (hN.scale_pos _).le
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t ht => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun r hr => ?_; have hr' := Finset.mem_range.mp hr
  have e := line_step (cellCentre (F := F) 0 y + siteOfCoords 0 t) (unitStep 0 i) r; rw [← e]
  exact hstep _ (mem_cellSites_union_of_line hodd hy hy' ht hr'.le)
    (by rw [e]; exact mem_cellSites_union_of_line hodd hy hy' ht (r := r + 1) hr')
def sitePotential (S : Finset F.Cell) (V : F.GaugeField F.top) (z : F.Cell)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℍ[ℝ] := centredPotential S V z u (patchChart S z t)
theorem patchFrameForm_base_eq (f : F.Site 0 → Fin 4 → ℍ[ℝ]) :
    BlockAverages.patchFrameForm S V z f = PatchForms.patchFrameForm S V z f := funext fun x => funext fun i => by
  simp only [BlockAverages.patchFrameForm, PatchForms.patchFrameForm, CellBumps.baseSite_zero]
def inFrame (S : Finset F.Cell) (V : F.GaugeField F.top) (ξ : F.Site 0 → ℍ[ℝ]) (y : F.Cell) (x : F.Site 0) :=
  adjointAction (frameChange S V y x)⁻¹ (ξ x)
/-- Ordinary and covariant differences in a patch have the same error estimate
for the local primitive and for a general gauge direction. -/
theorem norm_step_add_form_le (hF : IsPatchFrame S V z Cs) (ξ : F.Site 0 → ℍ[ℝ]) (u : F.Site 0 → Fin 4 → ℍ[ℝ])
    {t : F.Site 0} {i : Fin 4} (ht : t ∈ patchSiteSet S z) (ht' : t + unitStep 0 i ∈ patchSiteSet S z) :
    ‖(inFrame S V ξ z (t + unitStep 0 i) - inFrame S V ξ z t) + PatchForms.patchFrameForm S V z u t i‖ ≤
      ‖u t i + covariantDiff (referenceFieldChain S V 0) ξ t i‖ +
        2 * (Cs / (cellSideLength F : ℝ)) * ‖ξ (t + unitStep 0 i)‖ := by
  obtain ⟨T, hT, hl⟩ := exists_leadingTransport_near_one hF ht ht'
  let f := frameChange S V z t
  let p := inFrame S V ξ z (t + unitStep 0 i)
  have e : adjointAction f⁻¹ (u t i + covariantDiff (referenceFieldChain S V 0) ξ t i) =
      PatchForms.patchFrameForm S V z u t i + (adjointAction T p - inFrame S V ξ z t) := by
    rw [covariantDiff, PatchDifferences.referenceFieldChain_zero_apply, hl,
      BlockAverages.adjointAction_add, BlockLines.adjointAction_sub, ← BlockAverages.adjointAction_mul]
    unfold f
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, BlockAverages.adjointAction_mul] <;> rfl
  refine le_trans (le_of_eq (congrArg Norm.norm ?_))
    ((norm_sub_le (adjointAction f⁻¹ (u t i + covariantDiff (referenceFieldChain S V 0) ξ t i))
      (adjointAction T p - p)).trans ?_)
  · rw [e]; unfold p; abel
  rw [BlockLines.norm_adjointAction]; refine add_le_add le_rfl ((norm_adjointAction_apply_sub_le _ _).trans ?_)
  rw [show ‖p‖ = ‖ξ (t + unitStep 0 i)‖ from BlockLines.norm_adjointAction _ _]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num)) (norm_nonneg _)
def meanStepConstant (K Ch : ℝ) : ℝ := (K + K ^ 2) * (1 + 2 * defectConstant K Ch)
theorem meanStepConstant_nonneg (hK : 0 ≤ K) (hCh : 0 ≤ Ch) : 0 ≤ meanStepConstant K Ch := by
  have h1 := defectConstant_nonneg hK hCh
  unfold meanStepConstant; positivity
theorem norm_siteMean_step_le (h : PotentialSetting S V Cs Ch)
    (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K) (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {y : F.Cell} {i : Fin 4} (hy : y ∈ cellBall S z 10) (hy' : y + unitStep F.top i ∈ cellBall S z 10)
    (hTop : ‖BlockAverages.patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) y i -
        nestedAverage (BlockAverages.patchFrameForm S V z (toQuaternionForm u)) F.top y i‖ ≤
      Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top y i) :
    σ y * ‖siteMean (sitePotential S V z u) (y + unitStep F.top i) - siteMean (sitePotential S V z u) y‖ ≤
      σ y * ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top y i‖ +
        meanStepConstant K Ch * (curlTotal Sr S V u z + Cs * formTotal Md S u z) := by
  have hF := h.frames z hz; have hCh := h.kernelConst_nonneg
  have hκ := h.coldnessRatio_nonneg
  have hc0 := h.coldness_nonneg; have hodd := h.odd_side
  obtain ⟨hyS, d1⟩ := Finset.mem_filter.1 hy
  obtain ⟨hyS', d2⟩ := Finset.mem_filter.1 hy'
  have hd : cellSupDist y (y + unitStep F.top i) ≤ 22 := by
    have h1 := BlockAverages.PatchLocality.cellSupDist_triangle y z (y + unitStep F.top i)
    rw [cellSupDist_symm y z] at h1; omega
  let κ := Cs / (cellSideLength F : ℝ)
  let A := defectBound κ Ch S V z u; let ψ := sitePotential S V z u
  let f := BlockAverages.patchFrameForm S V z (toQuaternionForm u)
  let U := nearTotal Md Sr Cs S V u z
  have hA (t) : 0 ≤ A t := defectBound_nonneg hκ hCh u t
  have mem {x} (hx : x ∈ cellSites S y ∪ cellSites S (y + unitStep F.top i)) : x ∈ patchSiteSet S z :=
    (Finset.mem_union.mp hx).elim (h.mem_patchSiteSet_of_cellSupDist_le hyS d1)
      (h.mem_patchSiteSet_of_cellSupDist_le hyS' d2)
  have step (x) (hx : x ∈ cellSites S y ∪ cellSites S (y + unitStep F.top i))
      (hx' : x + unitStep 0 i ∈ cellSites S y ∪ cellSites S (y + unitStep F.top i)) :
      ‖f x i - (-ψ (x + unitStep 0 i) - -ψ x)‖ ≤ 1 * A x + 1 * A (x + unitStep 0 i) := by
    have h₁ := norm_step_add_form_le hF (potentialSection S V z u) (toQuaternionForm u) (mem hx) (mem hx')
    have hf (t) : inFrame S V (potentialSection S V z u) z t = sitePotential S V z u t :=
      CellBumps.adjointAction_inv_adjointAction _ _
    rw [hf, hf, show ‖potentialSection S V z u (x + unitStep 0 i)‖ =
      ‖sitePotential S V z u (x + unitStep 0 i)‖ from BlockLines.norm_adjointAction _ _] at h₁
    have h₂ := norm_primitiveDefect_le h hz u (mem hx) (mem hx') (Or.inr rfl)
    have he : ‖sitePotential S V z u (x + unitStep 0 i)‖ = potentialNorm S V z u (x + unitStep 0 i) := by
      rw [potentialNorm, restrictToPatch_of_mem (mem hx')]; rfl
    rw [he] at h₁
    have eq : f x i - (-ψ (x + unitStep 0 i) - -ψ x) = (ψ (x + unitStep 0 i) - ψ x) + f x i := by abel
    rw [eq, one_mul, one_mul]
    unfold f ψ A κ; simpa only [patchFrameForm_base_eq] using h₁.trans h₂
  have tel := telescope_endpoints hN hodd hyS hyS' hd f (fun x => -ψ x) A A hA hA zero_le_one zero_le_one step
  have hneg (x) : siteMean (fun x => -ψ x) x = -siteMean ψ x := by simp [siteMean]
  let D := siteMean ψ (y + unitStep F.top i) - siteMean ψ y
  let P := nestedAverage f F.top y i
  have err : σ y * ‖D + P‖ ≤ 2 * ((K + K ^ 2) * (defectConstant K Ch * U)) := by
    have eq : nestedAverage f F.top y i - (-siteMean ψ (y + unitStep F.top i) - -siteMean ψ y) = D + P := by unfold D P; abel
    rw [hneg, hneg, eq, one_mul] at tel
    have combine {a b t : ℝ} (ha : a ≤ t) (hb : b ≤ t) : K * a + K * (K * b) ≤ (K + K ^ 2) * t := by
      rw [add_mul, sq, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left ha hK)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hK) hK)
    have bA (x) : Md A x ≤ defectConstant K Ch * U :=
      (hN.base_le_target A x).trans (target_defectBound_le h hK hN hz u x)
    rw [two_mul]; exact tel.trans (add_le_add (combine (bA _) (bA _)) (combine (bA _) (bA _)))
  have bU {x} (hx : x ∈ cellBall S z 10) :
      Md (PatchDifferences.formNormOn S (toQuaternionForm u)) x ≤ formTotal Md S u z :=
    Finset.single_le_sum (f := fun x => Md (PatchDifferences.formNormOn S (toQuaternionForm u)) x)
      (fun _ _ => hN.isSeminorm_base.nonneg _ _) (BlockLines.cellBall_mono S z (by decide : 10 ≤ 20) hx)
  have avg := (scale_mul_nestedAverage_norm_le hodd hN u hyS hyS' hd).trans (add_le_add
    (mul_le_mul_of_nonneg_left (bU hy) hK) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bU hy') hK) hK))
  let W := BlockAverages.patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) y i
  have hp : ‖P‖ ≤ ‖W‖ + Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top y i := by
    rw [add_comm]
    exact (norm_le_norm_sub_add P W).trans (add_le_add (by rw [norm_sub_rev]; exact hTop) le_rfl)
  have hW : ‖W‖ = ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top y i‖ := BlockLines.norm_adjointAction _ _
  rw [hW] at hp
  have he := norm_sub_le (D + P) P; rw [add_sub_cancel_right] at he
  have main := mul_le_mul_of_nonneg_left (he.trans (add_le_add le_rfl hp)) (hN.scale_pos y).le
  change σ y * ‖D‖ ≤ _
  have c0 := mul_nonneg (show 0 ≤ K + K ^ 2 by positivity) (curlTotal_nonneg (V := V) hN u z)
  unfold U nearTotal at err
  unfold meanStepConstant; linarith only [main, err, mul_le_mul_of_nonneg_left avg hc0, c0]
end Top
-- Join
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
theorem cellMean_centredPotential (h : PotentialSetting S V Cs Ch) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) :
    cellMean F (centredPotential S V z u) = 0 := by
  let f := localPotential S V (referenceFieldChain S V 0) z (toQuaternionForm u)
  change cellMean F (fun a => f a - cellMean F f) = 0
  rw [cellMean_sub, cellMean_const h.odd_side.pos, sub_self]
theorem siteMean_eq_cellMean (hodd : Odd F.blockSide) (S : Finset F.Cell) (z : F.Cell) (f : F.Site 0 → ℍ[ℝ]) :
    siteMean f z = cellMean F (fun a => f (patchSite S z a)) := by
  rw [siteMean, cellMean, sum_cellOffsets_patchSite hodd (closedOrthant_signs S z) f]
theorem siteMean_inFrame (hodd : Odd F.blockSide) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (ξ : F.Site 0 → ℍ[ℝ]) (y : F.Cell) : siteMean (inFrame S V ξ y) y = frameCellMean S V y ξ :=
  siteMean_eq_cellMean hodd S y (inFrame S V ξ y)
theorem siteMean_self_eq_zero (h : PotentialSetting S V Cs Ch) (hz : z ∈ S)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) : siteMean (sitePotential S V z u) z = 0 := by
  rw [siteMean_eq_cellMean h.odd_side S, ← cellMean_centredPotential (z := z) h u]
  exact cellMean_congr fun _ ha => congrArg (centredPotential S V z u)
    (h.patchChart_patchSite (mem_patchDomain_of_mem_cellOffsets hz h.odd_side.pos ha))

/-- Change the frame of any section on a cell before taking its mean. -/
theorem siteMean_changeFrame (hodd : Odd F.blockSide) {b y : F.Cell} (hb : b ∈ S) (ξ : F.Site 0 → ℍ[ℝ])
    (f : F.Site 0 → ℝ) (hf : ∀ x ∈ cellSites S b, ‖ξ x‖ = f x) {A : ℝ} {g : UnitQuaternion}
    (hg : ∀ x ∈ cellSites S b, ‖(patchFrameTransition S V z y x : ℍ[ℝ]) - g‖ ≤ A) : ‖siteMean (inFrame S V ξ y) b -
    adjointAction g (siteMean (inFrame S V ξ z) b)‖ ≤ 2 * A * ((1 / (cellSideLength F : ℝ) ^ 4) *
    ∑ t ∈ centredCube (F.blockSide ^ F.top), f (cellCentre 0 b + siteOfCoords 0 t)) := by
  have he (x) (hx : x ∈ cellSites S b) : ‖inFrame S V ξ y x - adjointAction g (inFrame S V ξ z x)‖ ≤ 2 * A * f x := by
    have h := BlockLines.norm_adjointAction_sub_adjointAction_le (patchFrameTransition S V z y x) g (inFrame S V ξ z x)
    have e : adjointAction (patchFrameTransition S V z y x) (inFrame S V ξ z x) = inFrame S V ξ y x := by
      unfold patchFrameTransition inFrame
      rw [← BlockAverages.adjointAction_mul, mul_assoc, mul_inv_cancel, mul_one]
    rw [e, show ‖inFrame S V ξ z x‖ = ‖ξ x‖ from BlockLines.norm_adjointAction _ _] at h
    rw [← hf x hx]; exact h.trans (mul_le_mul_of_nonneg_right (by linarith [hg x hx]) (norm_nonneg _))
  rw [siteMean, siteMean, BlockAverages.adjointAction_smul, BlockAverages.adjointAction_sum,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    mul_left_comm (2 * A), Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun _ ht => he _ (mem_cellSites_of_centredCube hodd hb ht))) (by positivity)
theorem norm_siteMean_near_le (h : PotentialSetting S V Cs Ch)
    (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K) (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    {z0 : F.Cell} (hz0 : z0 ∈ S) (hd : cellSupDist z z0 ≤ 2) {T : F.Cell → ℝ} (hT0 : ∀ y, 0 ≤ T y)
    (hT : ∀ b ∈ innerBonds S F.top,
      σ b.1 * ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top b.1 b.2‖ ≤ T b.1)
    (hTop : ∀ b ∈ innerBonds S F.top, enclosingCell b.1 ∈ cellBall S z 10 →
      enclosingCell (b.1 + unitStep F.top b.2) ∈ cellBall S z 10 →
      ‖BlockAverages.patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) b.1 b.2 -
        nestedAverage (BlockAverages.patchFrameForm S V z (toQuaternionForm u)) F.top b.1 b.2‖ ≤
      Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top b.1 b.2) :
    σ z0 * ‖siteMean (sitePotential S V z u) z0‖ ≤ 24 * (K * (∑ y ∈ cellBall S z 2, T y +
        meanStepConstant K Ch * (curlTotal Sr S V u z + Cs * formTotal Md S u z))) := by
  let U := meanStepConstant K Ch * nearTotal Md Sr Cs S V u z
  let TT := ∑ y ∈ cellBall S z 2, T y; let Bd := K * (TT + U)
  let M := siteMean (sitePotential S V z u)
  have hBd0 : 0 ≤ Bd := mul_nonneg hK (add_nonneg (Finset.sum_nonneg fun y _ => hT0 y)
    (mul_nonneg (meanStepConstant_nonneg hK h.kernelConst_nonneg) (nearTotal_nonneg h.coldness_nonneg hN u z)))
  have hσ0 := (hN.scale_pos z0).le
  have bondB {y : F.Cell} {i : Fin 4} : y ∈ cellBall S z 2 → y + unitStep F.top i ∈ cellBall S z 2 →
      σ z0 * ‖M (y + unitStep F.top i) - M y‖ ≤ Bd := fun hy hy' => by
    have enlarge := BlockLines.cellBall_mono S z (show 2 ≤ 10 by decide)
    have hb : (y, i) ∈ innerBonds S F.top := ChartCoordinates.mem_innerBonds
      (mem_sitesOfCells_top.mpr (Finset.mem_filter.mp hy).1) (mem_sitesOfCells_top.mpr (Finset.mem_filter.mp hy').1)
    have top := hTop (y, i) hb (by simpa [enclosingCell_self] using enlarge hy)
      (by simpa [enclosingCell_self] using enlarge hy')
    have step := norm_siteMean_step_le h hK hN hz u (enlarge hy) (enlarge hy') top
    have s1 := hN.scale_le_of_near z0 y (show cellSupDist z0 y ≤ 22 from by
      have a1 := BlockAverages.PatchLocality.cellSupDist_triangle z0 z y; rw [cellSupDist_symm z0 z] at a1
      have d := (Finset.mem_filter.mp hy).2
      omega)
    refine (mul_le_mul_of_nonneg_right s1 (norm_nonneg _)).trans ?_; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (step.trans (add_le_add
      ((hT (y, i) hb).trans (Finset.single_le_sum (f := T) (fun y _ => hT0 y) hy)) le_rfl)) hK
  let o := cellDisplacement z z0
  have ho (i) : |o i| ≤ 2 := by simpa only [abs_mul, abs_closedOrthant, one_mul] using! abs_signedOffset S hd i
  have hend : z + siteOfCoords F.top o = z0 := (eq_add_siteOfCoords_cellDisplacement z z0).symm
  obtain ⟨m, hm, hreg⟩ := h.regular
  obtain ⟨path, last, len⟩ := LatticePaths.orthantPath_mem hz (o := o) (hend.symm ▸ hz0)
    (closedOrthant_spec hreg hm z).2 (L := 2) (by decide) ho
  have walk : LatticePaths.AllAlong (fun u => z + siteOfCoords F.top u ∈ cellBall S z 2)
      0 (LatticePaths.orthantPath (closedOrthant S z) o) := by
    refine LatticePaths.allAlong_mono ?_ path; refine @fun u hu => Finset.mem_filter.mpr ⟨hu.2, ?_⟩
    rw [cellSupDist_symm]; refine BlockWeights.cellSupDist_add_siteOfCoords_le _ _ fun i => ?_
    have := hu.1 i; have := abs_le.mp (ho i)
    rw [abs_le]; omega
  have p := norm_sub_le_of_path (fun v => M (z + siteOfCoords F.top v)) hσ0
    (Good := fun u => z + siteOfCoords F.top u ∈ cellBall S z 2) (R := Bd) (fun v i hv hv' => by
      rw [siteOfCoords_add, ← add_assoc, ← unitStep_eq] at hv' ⊢; rw [norm_sub_rev]
      exact bondB hv hv') walk
  rw [last, siteOfCoords_zero, add_zero, hend, show M z = 0 from siteMean_self_eq_zero h hz u, norm_sub_rev, sub_zero] at p
  exact p.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (len.trans (by decide : 4 * 2 ≤ 24))) hBd0)
end YangMills.Construction.PotentialMeans

namespace YangMills.Construction.PatchGaps
open BlockAverages GaugeMap PatchPoints LatticeFractionalIntegration PatchPotentials PotentialMeans BondShares PatchFrames
section Near
variable {F : BlockFrame} {S : Finset F.Cell} {z : F.Cell}
def nearCorners (S : Finset F.Cell) (z : F.Cell) : Finset Lattice4 :=
  (cellBall S z 2).image fun y i => closedOrthant S z i * cellDisplacement z y i * cellSideLength F
def nearPatch (S : Finset F.Cell) (z : F.Cell) : Finset Lattice4 := (Fintype.piFinset fun _ : Fin 4 => Finset.Icc
    (-(2 * cellSideLength F)) (6 * cellSideLength F - 1)).filter fun x => ∃ a ∈ nearCorners S z, ∀ i, a i ≤ x i
theorem nearPatch_subset_patchDomain (hL : 0 < F.blockSide) : nearPatch S z ⊆ patchDomain S z := by
  intro x hx; obtain ⟨h1, a, ha, hax⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, a, ?_, hax⟩
  · have := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h1 i); rw [Finset.mem_Icc]
    constructor <;> omega
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    exact match Finset.mem_filter.1 hy with | ⟨hy1, hy2⟩ => Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy1, by omega⟩, rfl⟩
theorem nearPatch_isFilledToward (hz : z ∈ S) (hL : 0 < F.blockSide) :
    IsFilledToward (3 * (cellSideLength F).toNat) (fun _ => 3 * cellSideLength F) (nearPatch S z) := by
  have hN := cellSideLength_pos (F := F) hL
  apply isFilledToward_of_upperCorners (3 * (cellSideLength F).toNat) (3 * cellSideLength F)
    (fun _ => -(2 * cellSideLength F)) (6 * cellSideLength F - 1) (nearCorners S z)
  · exact ⟨_, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, by simp [cellSupDist]⟩, rfl⟩⟩
  · intro a ha i; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    have hdist : cellSupDist z y ≤ 2 := (Finset.mem_filter.mp hy).2
    exact (closedOrthant_displacement_le_of_dist (S := S) (z := z) hL hdist i).trans (by norm_num <;> omega)
  all_goals intros; omega
variable {V : F.GaugeField F.top} {Cs Ch : ℝ}
theorem exists_cell_of_mem_nearPatch (h : PotentialSetting S V Cs Ch) {a : Lattice4} (ha : a ∈ nearPatch S z) :
    ∃ y ∈ S, cellSupDist z y ≤ 6 ∧ patchSite S z a ∈ cellSites S y := by
  obtain ⟨m, hm, hreg⟩ := h.regular
  have hL := h.odd_side.pos
  obtain ⟨y, g, hy, hd, hg, e⟩ := exists_cell_of_mem_patchDomain h.odd_side hreg hm
    (nearPatch_subset_patchDomain hL ha) 6 (by decide) (fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 i)
      have hN := cellSideLength_pos (F := F) hL; norm_num
      omega)
  exact ⟨y, hy, (cellSupDist_symm z y).le.trans hd, e.symm ▸ mem_cellSites_of_centredCube h.odd_side hy hg⟩
theorem patchChart_mem_nearPatch (h : PotentialSetting S V Cs Ch) {y : F.Cell} (hy : y ∈ cellBall S z 2)
    {t : F.Site 0} (ht : t ∈ cellSites S y) : patchChart S z t ∈ nearPatch S z := by
  obtain ⟨_, g, hg', rfl⟩ := mem_cellSites_iff_exists h.odd_side ht
  exact patchChart_mem_cell_patch h.ambient h.odd_side (S := S) (z := z) (R := 2) (by decide) 6 (by decide) hy hg'
theorem mem_nearPatch_of_mem_cellOffsets (h : PotentialSetting S V Cs Ch) (hz : z ∈ S) {a : Lattice4}
    (ha : a ∈ cellOffsets F) : a ∈ nearPatch S z := by
  have h1 := patchChart_mem_nearPatch (z := z) h
    (show z ∈ cellBall S z 2 from Finset.mem_filter.2 ⟨hz, by simp [cellSupDist]⟩)
    (GaugeRemainderBounds.patchSite_mem_cellSites h.odd_side hz ha)
  rwa [h.patchChart_patchSite (mem_patchDomain_of_mem_cellOffsets hz h.odd_side.pos ha)] at h1
end Near
section Gap
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z b : F.Cell} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
def potentialGap (S : Finset F.Cell) (V : F.GaugeField F.top) (z b : F.Cell) (u : F.Site 0 →
    Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℍ[ℝ] := potentialSection S V z u t - potentialSection S V b u t
def gapSource (κ Ch : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top) (z b : F.Cell) (u : F.Site 0 →
    Fin 4 → imaginaryQuaternions) (t : F.Site 0) : ℝ := defectBound κ Ch S V z u t + defectBound κ Ch S V b u t
theorem gapSource_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (hCh : 0 ≤ Ch) (u : F.Site 0 → Fin 4 → imaginaryQuaternions)
    (t : F.Site 0) : 0 ≤ gapSource κ Ch S V z b u t :=
  add_nonneg (defectBound_nonneg hκ hCh u t) (defectBound_nonneg hκ hCh u t)
theorem covariantDiff_potentialGap (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (t : F.Site 0) (i : Fin 4) :
    covariantDiff (referenceFieldChain S V 0) (potentialGap S V z b u) t i =
      primitiveDefect S V z u t i - primitiveDefect S V b u t i := by
  simp only [primitiveDefect, covariantDiff, potentialGap, BlockLines.adjointAction_sub]; abel
theorem patchSite_mem_patchSiteSet_of_nearPatch (h : PotentialSetting S V Cs Ch) (hd : cellSupDist z b ≤ 2)
    {a : Lattice4} (ha : a ∈ nearPatch S b) : patchSite S b a ∈ patchSiteSet S z := by
  obtain ⟨y, hy, h5, ht⟩ := exists_cell_of_mem_nearPatch h ha
  refine h.mem_patchSiteSet_of_cellSupDist_le hy ?_ ht
  have := BlockAverages.PatchLocality.cellSupDist_triangle z b y; omega
theorem norm_localSection_potentialGap_step_le (h : PotentialSetting S V Cs Ch) (hb : b ∈ S) (hz : z ∈ S)
    (hd : cellSupDist z b ≤ 2) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {a : Lattice4} {i : Fin 4}
    (ha : a ∈ nearPatch S b) (ha' : a + basisVector i ∈ nearPatch S b) :
    ‖PatchDifferences.localSection S V b (potentialGap S V z b u) (a + basisVector i) -
        PatchDifferences.localSection S V b (potentialGap S V z b u) a‖ ≤
      gapSource (Cs / (cellSideLength F : ℝ)) Ch S V z b u (patchSite S b a) +
        gapSource (Cs / (cellSideLength F : ℝ)) Ch S V z b u (patchSite S b (a + basisVector i)) := by
  have hFb := h.frames b hb; have hL := h.odd_side.pos
  have hκ := h.coldnessRatio_nonneg
  have he := closedOrthant_signs S b
  have ha0 := nearPatch_subset_patchDomain hL ha
  have ha0' := nearPatch_subset_patchDomain hL ha'
  have tb : patchSite S b a ∈ patchSiteSet S b := Finset.mem_image_of_mem _ ha0
  have tb' : patchSite S b (a + basisVector i) ∈ patchSiteSet S b := Finset.mem_image_of_mem _ ha0'
  have tz := patchSite_mem_patchSiteSet_of_nearPatch h hd ha
  have tz' := patchSite_mem_patchSiteSet_of_nearPatch h hd ha'
  let ξ := potentialGap S V z b u; change ‖latticeDifference (PatchDifferences.localSection S V b ξ) a i‖ ≤ _
  rw [eq_sub_of_add_eq (PatchDifferences.localForm_eq_latticeDifference_add (V := V) (S := S) (z := b) ξ a i).symm]
  have hr := PatchDifferences.norm_remainderForm_bound hFb ξ ha0 ha0'
  have hg := norm_sub_le (potentialSection S V z u (patchSite S b (a + basisVector i)))
    (potentialSection S V b u (patchSite S b (a + basisVector i)))
  rw [norm_potentialSection u tz', norm_potentialSection u tb'] at hg
  have h2 := hr.trans (mul_le_mul_of_nonneg_left hg (mul_nonneg (by norm_num) hκ))
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl h2).trans ?_)
  obtain ⟨k1, k2⟩ := PatchDifferences.patchSite_add_basisVector (S := S) (z := b) a i
  unfold gapSource ξ; rcases he i with hs | hs
  · rw [norm_localForm_of_sign_pos hs, covariantDiff_potentialGap]
    have d1 := norm_primitiveDefect_le h hz u tz (k1 hs ▸ tz') (Or.inr rfl)
    have d2 := norm_primitiveDefect_le h hb u tb (k1 hs ▸ tb') (Or.inr rfl); rw [← k1 hs] at d1 d2
    exact (add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith only [d1, d2])
  · rw [norm_localForm_of_sign_neg hs, covariantDiff_potentialGap]
    have d1 := norm_primitiveDefect_le h hz u tz' (k2 hs ▸ tz) (Or.inl rfl)
    have d2 := norm_primitiveDefect_le h hb u tb' (k2 hs ▸ tb) (Or.inl rfl); rw [← k2 hs] at d1 d2
    exact (add_le_add (norm_sub_le _ _) le_rfl).trans (by linarith only [d1, d2])
def framedGap (S : Finset F.Cell) (V : F.GaugeField F.top) (z b : F.Cell) (u : F.Site 0 →
    Fin 4 → imaginaryQuaternions) : Lattice4 → ℍ[ℝ] := PatchDifferences.localSection S V b (potentialGap S V z b u)
theorem base_gapSource_le (h : PotentialSetting S V Cs Ch) (hK : 0 ≤ K) (hN : CellNormFamily S Md Lf Sr σ K)
    (hb : b ∈ S) (hz : z ∈ S) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) (x : F.Cell) :
    Md (gapSource (Cs / (cellSideLength F : ℝ)) Ch S V z b u) x ≤ defectConstant K Ch *
    (nearTotal Md Sr Cs S V u z + nearTotal Md Sr Cs S V u b) := by
  have az := target_defectBound_le h hK hN hz u x
  have ab := target_defectBound_le h hK hN hb u x; rw [mul_add]
  let D (c) := defectBound (Cs / (cellSideLength F : ℝ)) Ch S V c u
  exact (hN.base_le_target _ x).trans ((hN.isSeminorm_target.add_le (D z) (D b) x).trans (add_le_add az ab))
-- Norm
theorem norm_cellMean_framedGap_sub_le (h : PotentialSetting S V Cs Ch) (hb : b ∈ S) (hd : cellSupDist z b ≤ 2)
    (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {g : UnitQuaternion}
    (hg : ∀ x ∈ cellSites S b, ‖((patchFrameTransition S V z b x : UnitQuaternion) : ℍ[ℝ]) - (g : ℍ[ℝ])‖ ≤ Cs) :
    ‖cellMean F (framedGap S V z b u) - adjointAction g (siteMean (sitePotential S V z u) b)‖ ≤
      2 * Cs * ((1 / (cellSideLength F : ℝ) ^ 4) * ∑ c ∈ centredCube (F.blockSide ^ F.top),
        potentialNorm S V z u (cellCentre 0 b + siteOfCoords 0 c)) := by
  let ξ := potentialSection S V z u
  have ht := siteMean_changeFrame h.odd_side hb ξ (potentialNorm S V z u)
    (fun _ hx => norm_potentialSection u (h.mem_patchSiteSet_of_cellSupDist_le hb
      (by omega : cellSupDist z b ≤ 10) hx)) hg
  have hξ : inFrame S V ξ z = sitePotential S V z u := funext fun _ => CellBumps.adjointAction_inv_adjointAction _ _
  suffices e : cellMean F (framedGap S V z b u) = siteMean (inFrame S V ξ b) b by rwa [e, ← hξ]
  rw [siteMean_eq_cellMean h.odd_side S]
  have hgap : cellMean F (framedGap S V z b u) = cellMean F (fun a =>
      inFrame S V ξ b (patchSite S b a) - centredPotential S V b u a) := cellMean_congr fun a ha => by
    simp only [framedGap, PatchDifferences.localSection, potentialGap, BlockLines.adjointAction_sub,
      inFrame, ξ, potentialSection, CellBumps.adjointAction_inv_adjointAction,
      h.patchChart_patchSite (mem_patchDomain_of_mem_cellOffsets hb h.odd_side.pos ha)]
  rw [hgap, cellMean_sub, cellMean_centredPotential h u, sub_zero]
end Gap
-- Bound
variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {z b : F.Cell} {Cs Ch : ℝ}
  {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
def gapMeanConstant (K Ch : ℝ) : ℝ := 24 * K * (1 + meanStepConstant K Ch) + 2 * K * potentialConstant K Ch
theorem gapMeanConstant_nonneg (hK : 0 ≤ K) (hCh : 0 ≤ Ch) : 0 ≤ gapMeanConstant K Ch := by
  have h2 := meanStepConstant_nonneg hK hCh; have h3 := potentialConstant_nonneg hK hCh
  unfold gapMeanConstant; positivity
def gapConstant (K Ch : ℝ) : ℝ := K ^ 2 * gapMeanConstant K Ch + 36 * Ch * (K ^ 2 + K ^ 5) * 41 ^ 4 * defectConstant K Ch
theorem gapConstant_nonneg (hK : 0 ≤ K) (hCh : 0 ≤ Ch) : 0 ≤ gapConstant K Ch := by
  have h1 := defectConstant_nonneg hK hCh; have h2 := gapMeanConstant_nonneg hK hCh
  unfold gapConstant; positivity
theorem target_sectionNormOn_potentialGap_le (h : PotentialSetting S V Cs Ch) (hK : 0 ≤ K)
    (hN : CellNormFamily S Md Lf Sr σ K) (hb : b ∈ S) (hz : z ∈ S)
    (hd : cellSupDist z b ≤ 2) (u : F.Site 0 → Fin 4 → imaginaryQuaternions) {g : UnitQuaternion}
    (hg : ∀ x ∈ cellSites S b, ‖((patchFrameTransition S V z b x : UnitQuaternion) : ℍ[ℝ]) - (g : ℍ[ℝ])‖ ≤ Cs)
    {T : F.Cell → ℝ} (hT0 : ∀ y, 0 ≤ T y) (hT : ∀ c ∈ innerBonds S F.top,
      σ c.1 * ‖linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top c.1 c.2‖ ≤ T c.1)
    (hTop : ∀ c ∈ innerBonds S F.top, enclosingCell c.1 ∈ cellBall S z 10 →
      enclosingCell (c.1 + unitStep F.top c.2) ∈ cellBall S z 10 →
      ‖patchFrameForm S V z (linearPart (referenceFieldChain S V) (baseOnlyChart u) F.top) c.1 c.2 -
        nestedAverage (patchFrameForm S V z (toQuaternionForm u)) F.top c.1 c.2‖ ≤
      Cs * nestedAverage (fun x k => ‖toQuaternionForm u x k‖) F.top c.1 c.2) {y : F.Cell}
    (hy : y ∈ cellBall S b 2) :
    Lf (PatchDifferences.sectionNormOn S (potentialGap S V z b u)) y ≤ (cellSideLength F : ℝ) * (gapConstant K Ch *
      (∑ x ∈ cellBall S z 2, T x + nearTotal Md Sr Cs S V u z + nearTotal Md Sr Cs S V u b)) := by
  have hL := h.odd_side.pos; have hNp := h.cellSideLength_pos
  have hCh := h.kernelConst_nonneg; have hc0 := h.coldness_nonneg
  have hside : 1 ≤ 3 * (cellSideLength F).toNat := by
    have := cellSideLength_pos (F := F) hL; omega
  obtain ⟨Hs, Gs, hks⟩ := h.homotopy _ _ _ hside (nearPatch_isFilledToward hb hL)
  have hy2 := (Finset.mem_filter.1 hy).2
  let φ := framedGap S V z b u; let Uz := nearTotal Md Sr Cs S V u z
  let Ub := nearTotal Md Sr Cs S V u b
  have hUz0 : 0 ≤ Uz := nearTotal_nonneg hc0 hN u z
  have hUb0 : 0 ≤ Ub := nearTotal_nonneg hc0 hN u b
  let TT := ∑ x ∈ cellBall S z 2, T x
  have hTT0 : 0 ≤ TT := Finset.sum_nonneg fun x _ => hT0 x
  have hM : σ b * ‖siteMean (sitePotential S V z u) b‖ ≤ 24 * (K * (TT + meanStepConstant K Ch * Uz)) :=
    norm_siteMean_near_le h hK hN hz u hb hd hT0 hT hTop
  have hσb := hN.scale_pos b
  have hY1 := scale_mul_cellMean_le hN h.odd_side hb (potentialNorm S V z u)
  have hY2 : Cs * (K * Md (potentialNorm S V z u) b / (cellSideLength F : ℝ)) ≤ K * (potentialConstant K Ch * Uz) := by
    have a1 := target_potentialNorm_le h hK hN hz u b
    have a2 := mul_le_mul_of_nonneg_left (hN.base_le_target (potentialNorm S V z u) b) (div_nonneg hc0 hNp.le)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (a2.trans a1) hK)
  have hmean : σ b * ‖cellMean F φ‖ ≤ gapMeanConstant K Ch * (TT + Uz + Ub) := by
    have delta := (norm_sub_norm_le (cellMean F φ) (adjointAction g (siteMean (sitePotential S V z u) b))).trans
      (norm_cellMean_framedGap_sub_le h hb hd u hg)
    rw [BlockLines.norm_adjointAction] at delta
    have hp := potentialConstant_nonneg hK hCh; have ht := meanStepConstant_nonneg hK hCh
    unfold gapMeanConstant
    have budget : 0 ≤ 24 * K * (Uz + Ub) +
        24 * K * meanStepConstant K Ch * (TT + Ub) + 2 * K * potentialConstant K Ch * (TT + Ub) := by positivity
    linear_combination σ b * delta + hM + 2 * Cs * hY1 + 2 * hY2 + budget
  have hs := defectConstant_nonneg hK hCh
  let D := gapSource (Cs / (cellSideLength F : ℝ)) Ch S V z b u
  have hsum : ∑ x ∈ cellBall S b 20, Md D x ≤ 41 ^ 4 * (defectConstant K Ch * (Uz + Ub)) :=
    BlockLines.sum_cellBall_le (by norm_num) (by positivity) (fun x _ => base_gapSource_le h hK hN hb hz u x)
  refine le_trans (target_kernel_and_mean_le h.ambient h.odd_side hK hN hb hks hCh
    (nearPatch_subset_patchDomain hL) (fun _ hx => mem_nearPatch_of_mem_cellOffsets h hb hx)
    φ (latticeDifference φ) (endpointMean (3 * (cellSideLength F).toNat) (fun _ => 3 * cellSideLength F) φ)
    (fun x hx => by rw [hks.endpoint_formula φ x hx, norm_neg]) D (gapSource_nonneg h.coldnessRatio_nonneg hCh u)
    (fun _ ha _ ha' => norm_localSection_potentialGap_step_le h hb hz hd u ha ha') hsum
    (norm_nonneg (cellMean F φ)) (y := y) (by rw [cellSupDist_symm]; omega)
    (PatchDifferences.sectionNormOn S (potentialGap S V z b u)) ?_) ?_
  · intro t ht; have he := patchSite_patchChart (S := S) (z := b) t
    refine .inr ⟨patchChart S b t, patchChart_mem_nearPatch h hy ht, he, ?_⟩
    have hts : t ∈ sitesOfCells S 0 := (Finset.mem_filter.mp ht).1
    rw [abs_of_nonneg (sectionNormOn_nonneg _ t)]
    refine le_trans ?_ (norm_le_norm_sub_add (φ (patchChart S b t)) (cellMean F φ))
    simp [PatchDifferences.sectionNormOn, hts, φ, framedGap, PatchDifferences.norm_localSection, he]
  · change _ ≤ (cellSideLength F : ℝ) * (gapConstant K Ch * (TT + Uz + Ub)); unfold gapConstant
    linear_combination K ^ 2 * (cellSideLength F : ℝ) * hmean +
      36 * Ch * (K ^ 2 + K ^ 5) * (cellSideLength F : ℝ) * 41 ^ 4 * defectConstant K Ch * hTT0
end YangMills.Construction.PatchGaps
end
