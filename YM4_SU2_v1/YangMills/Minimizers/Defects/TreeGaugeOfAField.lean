import YangMills.Minimizers.Chains.LinesOfTheBlocksOfABond
import YangMills.Minimizers.ExponentialOfTheLieAlgebraProof
import YangMills.Minimizers.UnitQuaternionIsomorphism
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.GaugeFixing
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.LatticeFractionalIntegration
theorem coe_expUnit (w : imaginaryQuaternions) :
    ((expUnit w : UnitQuaternion) : ℍ[ℝ]) = NormedSpace.exp (w : ℍ[ℝ]) := rfl
theorem coe_expUnit_eq (w : imaginaryQuaternions) :
    ((expUnit w : UnitQuaternion) : ℍ[ℝ]) = ((Real.cos ‖(w : ℍ[ℝ])‖ : ℝ) : ℍ[ℝ]) +
      (Real.sin ‖(w : ℍ[ℝ])‖ / ‖(w : ℍ[ℝ])‖) • (w : ℍ[ℝ]) := Quaternion.exp_of_re_eq_zero _ w.2
theorem re_coe_expUnit (w : imaginaryQuaternions) :
    ((expUnit w : UnitQuaternion) : ℍ[ℝ]).re = Real.cos ‖(w : ℍ[ℝ])‖ := by
  simp [coe_expUnit_eq, Quaternion.re_smul, show (w : ℍ[ℝ]).re = 0 from w.2]
theorem norm_coe_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := by apply BlockAverages.norm_coe_unitQuaternion
theorem re_sq_add_norm_im_sq (q : ℍ[ℝ]) : q.re ^ 2 + ‖q.im‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [sq ‖q.im‖, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self]
  simp [Quaternion.normSq_def', add_assoc]
theorem re_sq_add_norm_im_sq_unit (g : UnitQuaternion) : (g : ℍ[ℝ]).re ^ 2 + ‖(g : ℍ[ℝ]).im‖ ^ 2 = 1 := by
  simpa only [norm_coe_unitQuaternion, one_pow] using re_sq_add_norm_im_sq (g : ℍ[ℝ])
end YangMills.Construction.GaugeFixing

namespace YangMills.Construction.BlockAverages
theorem re_pureComponent (q : ℍ[ℝ]) : (pureComponent q).re = 0 := by simp [pureComponent]
theorem re_sq_add_norm_pureComponent_sq (g : UnitQuaternion) :
    (g : ℍ[ℝ]).re ^ 2 + ‖pureComponent (g : ℍ[ℝ])‖ ^ 2 = 1 := by
  rw [pureComponent_eq_im, GaugeFixing.re_sq_add_norm_im_sq_unit]
theorem re_coe_le_one (g : UnitQuaternion) : (g : ℍ[ℝ]).re ≤ 1 := by
  simpa [norm_coe_unitQuaternion] using quaternion_re_le_norm (g : ℍ[ℝ])
theorem neg_one_le_re_coe (g : UnitQuaternion) : -1 ≤ (g : ℍ[ℝ]).re := by
  have h := quaternion_re_le_norm (-(g : ℍ[ℝ])); change -(g : ℍ[ℝ]).re ≤ ‖-(g : ℍ[ℝ])‖ at h
  rw [norm_neg, norm_coe_unitQuaternion] at h; exact neg_le.mp h
def piImagI : ℍ[ℝ] := ⟨0, Real.pi, 0, 0⟩
theorem unitQuaternionLog_of_pure_ne_zero {g : UnitQuaternion} (h0 : pureComponent (g : ℍ[ℝ]) ≠ 0) :
    unitQuaternionLog g =
      (Real.arccos (g : ℍ[ℝ]).re / ‖pureComponent (g : ℍ[ℝ])‖) • pureComponent (g : ℍ[ℝ]) := if_neg h0
variable (g : UnitQuaternion)
theorem re_unitQuaternionLog : (unitQuaternionLog g).re = 0 := by
  unfold unitQuaternionLog
  split_ifs <;> simp [Quaternion.re_smul, re_pureComponent]
theorem norm_unitQuaternionLog : ‖unitQuaternionLog g‖ = Real.arccos (g : ℍ[ℝ]).re := by
  by_cases h0 : pureComponent (g : ℍ[ℝ]) = 0
  · have h : (g : ℍ[ℝ]).re ^ 2 = 1 := by simpa [h0] using re_sq_add_norm_pureComponent_sq g
    rcases sq_eq_one_iff.mp h with he | he
    · simp [unitQuaternionLog, h0, he]
    · norm_num [unitQuaternionLog, h0, he]
      rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
      simp [piImagI, Real.sqrt_sq Real.pi_pos.le]
  · rw [unitQuaternionLog_of_pure_ne_zero h0]
    have hn : ‖pureComponent (g : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 h0
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.arccos_nonneg _), abs_of_nonneg (norm_nonneg _)]
    field_simp
theorem sin_arccos_re_coe : Real.sin (Real.arccos (g : ℍ[ℝ]).re) = ‖pureComponent (g : ℍ[ℝ])‖ := by
  rw [Real.sin_arccos]; have hs := re_sq_add_norm_pureComponent_sq g
  rw [(show 1 - (g : ℍ[ℝ]).re ^ 2 = ‖pureComponent (g : ℍ[ℝ])‖ ^ 2 by linarith), Real.sqrt_sq (norm_nonneg _)]
theorem exp_unitQuaternionLog : NormedSpace.exp (unitQuaternionLog g) = (g : ℍ[ℝ]) := by
  rw [Quaternion.exp_of_re_eq_zero _ (re_unitQuaternionLog g), norm_unitQuaternionLog,
    Real.cos_arccos (neg_one_le_re_coe g) (re_coe_le_one g), sin_arccos_re_coe]
  by_cases h0 : pureComponent (g : ℍ[ℝ]) = 0
  · simpa only [h0, norm_zero, zero_div, zero_smul, add_zero] using re_add_pureComponent (g : ℍ[ℝ])
  · have hn : ‖pureComponent (g : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hθ : Real.arccos (g : ℍ[ℝ]).re ≠ 0 := fun h => hn ((sin_arccos_re_coe g).symm.trans (by rw [h, Real.sin_zero]))
    rw [unitQuaternionLog_of_pure_ne_zero h0, smul_smul, div_mul_div_cancel₀ hθ, div_self hn, one_smul]
    exact re_add_pureComponent _
theorem expUnit_unitQuaternionLog : expUnit ⟨unitQuaternionLog g, re_unitQuaternionLog g⟩ = g :=
  Subtype.ext (exp_unitQuaternionLog g)
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.GaugeFixing
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.LatticeFractionalIntegration
theorem minimalLog_spec (g : UnitQuaternion) : expUnit (minimalLog g) = g ∧
      ∀ w' : imaginaryQuaternions, expUnit w' = g → ‖(minimalLog g : ℍ[ℝ])‖ ≤ ‖(w' : ℍ[ℝ])‖ := by
  have h : ∃ w : imaginaryQuaternions, expUnit w = g ∧
      ∀ w' : imaginaryQuaternions, expUnit w' = g → ‖(w : ℍ[ℝ])‖ ≤ ‖(w' : ℍ[ℝ])‖ := by
    refine ⟨⟨unitQuaternionLog g, re_unitQuaternionLog g⟩, expUnit_unitQuaternionLog g, fun w hw => ?_⟩
    change ‖unitQuaternionLog g‖ ≤ _; rw [norm_unitQuaternionLog, ← hw, re_coe_expUnit]
    rcases le_total ‖(w : ℍ[ℝ])‖ Real.pi with hw' | hw'
    · exact (Real.arccos_cos (norm_nonneg _) hw').le
    · exact (Real.arccos_le_pi _).trans hw'
  simpa only [minimalLog, dif_pos h] using h.choose_spec
theorem expUnit_minimalLog (g : UnitQuaternion) : expUnit (minimalLog g) = g := (minimalLog_spec g).1
theorem norm_minimalLog_le_pi (g : UnitQuaternion) : ‖(minimalLog g : ℍ[ℝ])‖ ≤ Real.pi := by
  refine ((minimalLog_spec g).2 _ (expUnit_unitQuaternionLog g)).trans ?_
  change ‖unitQuaternionLog g‖ ≤ Real.pi
  rw [norm_unitQuaternionLog]; exact Real.arccos_le_pi _
theorem arccos_re_eq_minimalLog_norm (g : UnitQuaternion) : Real.arccos (g : ℍ[ℝ]).re = ‖(minimalLog g : ℍ[ℝ])‖ := by
  exact Real.arccos_eq_of_eq_cos (norm_nonneg _) (norm_minimalLog_le_pi g)
    (by simpa only [expUnit_minimalLog] using re_coe_expUnit (minimalLog g))
theorem expUnit_dist_one_le (w : imaginaryQuaternions) : ‖(expUnit w : ℍ[ℝ]) - 1‖ ≤ ‖w‖ := by
  have h := QuaternionExp.expUnitLipschitzInjective_holds.1 w 0
  change ‖(expUnit w : ℍ[ℝ]) - NormedSpace.exp (0 : ℍ[ℝ])‖ ≤ ‖w - 0‖ at h
  simpa only [NormedSpace.exp_zero, sub_zero] using h
theorem norm_coe_sub_one_sq (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * (g : ℍ[ℝ]).re :=
  BlockAverages.norm_unitQuaternion_sub_one_sq g
theorem norm_coe_sub_one_eq_two_mul_sin_half_minimalLog (g : UnitQuaternion) :
    ‖(g : ℍ[ℝ]) - 1‖ = 2 * Real.sin (‖(minimalLog g : ℍ[ℝ])‖ / 2) := by
  rw [Real.sin_half_eq_sqrt (norm_nonneg _) ((norm_minimalLog_le_pi g).trans (by linarith [Real.pi_pos])),
    ← re_coe_expUnit, expUnit_minimalLog, ← Real.sqrt_sq (norm_nonneg ((g : ℍ[ℝ]) - 1)),
    norm_coe_sub_one_sq, show 2 - 2 * (g : ℍ[ℝ]).re = 2 ^ 2 * ((1 - (g : ℍ[ℝ]).re) / 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
theorem norm_minimalLog_le (g : UnitQuaternion) : ‖(minimalLog g : ℍ[ℝ])‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ := by
  rw [norm_coe_sub_one_eq_two_mul_sin_half_minimalLog]
  have hs : ‖(minimalLog g : ℍ[ℝ])‖ / Real.pi ≤ Real.sin (‖(minimalLog g : ℍ[ℝ])‖ / 2) := by
    simpa using Real.mul_le_sin (x := ‖(minimalLog g : ℍ[ℝ])‖ / 2) (by positivity)
      (div_le_div_of_nonneg_right (norm_minimalLog_le_pi g) (by norm_num))
  linarith [div_le_div_of_nonneg_left (norm_nonneg (minimalLog g : ℍ[ℝ])) Real.pi_pos Real.pi_le_four]
theorem minimalLog_expUnit (w : imaginaryQuaternions) (hw : ‖(w : ℍ[ℝ])‖ < Real.pi) : minimalLog (expUnit w) = w := by
  obtain ⟨hexp, hleast⟩ := minimalLog_spec (expUnit w)
  exact QuaternionExp.expUnitLipschitzInjective_holds.2 _ _ ((hleast w rfl).trans_lt hw) hw hexp

-- Cells
theorem top_sub_depth (F : BlockFrame) : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem period_top (F : BlockFrame) (i : Fin 4) : F.period F.top i = F.extent i := F.top_period_eq_extent i
def halfSide (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
theorem blockSide_eq_two_mul_halfSide_add_one (hL : Odd F.blockSide) :
    (F.blockSide : ℤ) = 2 * halfSide F.blockSide + 1 := by
  obtain ⟨k, hk⟩ := hL; simp only [halfSide, hk]
  push_cast; omega
theorem mem_centredCube {M : ℕ} {o : Fin 4 → ℤ} :
    o ∈ centredCube M ↔ ∀ i, -halfSide M ≤ o i ∧ o i ≤ halfSide M := by apply LatticePaths.mem_centredCube_iff
theorem mem_centredCube_iff_abs_le {M : ℕ} {o : Fin 4 → ℤ} : o ∈ centredCube M ↔ ∀ i, |o i| ≤ halfSide M :=
  Iff.trans mem_centredCube (forall_congr' fun i => abs_le.symm)
theorem enclosingCell_cellCentre_add (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (y : F.Cell) (o : Fin 4 → ℤ)
    (ho : o ∈ centredCube F.blockSide) : enclosingCell (cellCentre F.depth y + siteOfCoords F.depth o) = y := by
  apply BlockLines.enclosingCell_cellCentre_add hL; simpa only [top_sub_depth, pow_one] using ho
theorem cellOffset_cellCentre_add (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (y : F.Cell) (o : Fin 4 → ℤ)
    (ho : o ∈ centredCube F.blockSide) : cellOffset (cellCentre F.depth y + siteOfCoords F.depth o) = o := by
  apply cellOffset_of_centered_decomposition ho; rw [enclosingCell_cellCentre_add hs hL y o ho]
theorem cellOffset_mem_and_eq (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth) : cellOffset x ∈
    centredCube F.blockSide ∧ cellCentre F.depth (enclosingCell x) + siteOfCoords F.depth (cellOffset x) = x := by
  obtain ⟨o, ho, he⟩ := exists_offset_from_enclosingCell hL x; rw [top_sub_depth, pow_one] at ho
  rw [cellOffset_of_centered_decomposition ho he]; exact ⟨ho, he.symm⟩
theorem _root_.YangMills.Construction.LumpContours.BlockLevels.sitesBelow_cell_eq (i : ℕ) (z : F.Cell) :
    sitesBelow i z = (centredCube (F.blockSide ^ (F.top - i))).image fun h => cellCentre i z + siteOfCoords i h :=
  Finset.image_congr fun h _ => funext fun k => by simp [cellCentre, siteOfCoords]
theorem _root_.YangMills.Construction.LumpContours.BlockLevels.cutBelow_eq_sitesOfCells (i : ℕ) (S : Finset F.Cell) :
    cutBelow i S = sitesOfCells S i := by
  simp only [cutBelow, sitesOfCells]
  exact Finset.biUnion_congr rfl fun z _ => BlockLevels.sitesBelow_cell_eq i z
theorem sitesBelow_depth (y : F.Cell) : sitesBelow F.depth y =
      (centredCube F.blockSide).image fun h => cellCentre F.depth y + siteOfCoords F.depth h := by
  rw [BlockLevels.sitesBelow_cell_eq, top_sub_depth, pow_one]
theorem mem_sitesBelow_depth (hL : Odd F.blockSide) (y : F.Cell) (x : F.Site F.depth) :
    x ∈ sitesBelow F.depth y ↔ enclosingCell x = y := by
  rw [BlockLevels.sitesBelow_cell_eq]
  simpa only [sitesOfCells, Finset.singleton_biUnion, Finset.mem_singleton] using
    BlockLines.sitesOfCells_iff_enclosingCell_mem hL (S := {y}) (x := x)
theorem mem_cutBelow_depth (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (x : F.Site F.depth) : x ∈ cutBelow F.depth S ↔ enclosingCell x ∈ S := by
  simpa only [BlockLevels.cutBelow_eq_sitesOfCells] using! BlockLines.sitesOfCells_iff_enclosingCell_mem hL
-- Paths
def pathDisplacement (j : ℕ) (l : List PathStep) : F.Site j := (l.map (stepDisplacement j)).sum
private theorem shift_cons {j : ℕ} (x : F.Site j) (st : PathStep) (r : List PathStep) :
    x + pathDisplacement j (st :: r) = x + stepDisplacement j st + pathDisplacement j r := by
  simp [pathDisplacement, add_assoc]
theorem pathHolonomy_append {j : ℕ} (X : F.GaugeField j) (l l' : List PathStep) :
    ∀ x, pathHolonomy X x (l ++ l') = pathHolonomy X x l * pathHolonomy X (x + pathDisplacement j l) l' := by
  induction l with
  | nil => intro x; simp [pathHolonomy, pathDisplacement]
  | cons st r ih =>
    intro x; simp only [List.cons_append, pathHolonomy]; rw [ih, mul_assoc, shift_cons]
theorem pathDisplacement_append (j : ℕ) (l l' : List PathStep) :
    pathDisplacement (F := F) j (l ++ l') = pathDisplacement j l + pathDisplacement j l' := by
  simp [pathDisplacement]
theorem pathDisplacement_reversePath (j : ℕ) (l : List PathStep) :
    pathDisplacement (F := F) j (reversePath l) = - pathDisplacement j l := by
  induction l with
  | nil => simp [pathDisplacement, reversePath]
  | cons st r ih =>
    rw [LatticePaths.reversePath_cons, pathDisplacement_append, ih]; obtain ⟨i, b⟩ := st
    cases b <;> simp [pathDisplacement, stepDisplacement, add_comm]
theorem linkValue_reverse {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (st : PathStep) :
    linkValue X (x + stepDisplacement j st) (st.1, !st.2) = (linkValue X x st)⁻¹ := by
  cases h : st.2 <;> simp [linkValue, stepDisplacement, h, sub_eq_add_neg]
theorem pathHolonomy_reversePath {j : ℕ} (X : F.GaugeField j) (l : List PathStep) :
    ∀ x, pathHolonomy X (x + pathDisplacement j l) (reversePath l) = (pathHolonomy X x l)⁻¹ := by
  induction l with
  | nil => intro x; simp [pathHolonomy, pathDisplacement, reversePath]
  | cons st r ih =>
    intro x
    rw [LatticePaths.reversePath_cons, pathHolonomy_append, shift_cons, ih, pathDisplacement_reversePath]
    simp only [pathHolonomy, add_neg_cancel_right, mul_one, mul_inv_rev]; rw [linkValue_reverse]
theorem linkValue_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j)
    (x : F.Site j) (st : PathStep) :
    linkValue (gaugeTransform γ X) x st = γ x * linkValue X x st * (γ (x + stepDisplacement j st))⁻¹ := by
  cases h : st.2 <;> simp [linkValue, stepDisplacement, h, gaugeTransform, sub_eq_add_neg, mul_assoc]
theorem pathHolonomy_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) (l : List PathStep) :
    ∀ x, pathHolonomy (gaugeTransform γ X) x l = γ x * pathHolonomy X x l * (γ (x + pathDisplacement j l))⁻¹ := by
  induction l with
  | nil => intro x; simp [pathHolonomy, pathDisplacement]
  | cons st r ih =>
    intro x; simp only [pathHolonomy, ih, linkValue_gaugeTransform, shift_cons, mul_assoc, inv_mul_cancel_left]
def PathWithin {j : ℕ} (Q : Finset (F.Site j)) : F.Site j → List PathStep → Prop
  | x, [] => x ∈ Q
  | x, st :: r => x ∈ Q ∧ PathWithin Q (x + stepDisplacement j st) r
theorem PathWithin.head_mem {j : ℕ} {Q : Finset (F.Site j)} {x : F.Site j} {l : List PathStep}
    (h : PathWithin Q x l) : x ∈ Q := by
  cases l with
  | nil => exact h
  | cons st r => exact h.1
theorem pathWithin_plaquette {j : ℕ} {Q : Finset (F.Site j)} (p : F.Site j × Fin 4 × Fin 4)
    (h : plaquetteCorners p ⊆ Q) : PathWithin Q p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] := by
  obtain ⟨x, μ, ν⟩ := p
  have bend : x + unitStep j μ + unitStep j ν + - unitStep j μ = x + unitStep j ν := by abel
  simp only [PathWithin, stepDisplacement, if_true, Bool.false_eq_true, if_false, bend, add_neg_cancel_right]
  exact ⟨h (by simp [plaquetteCorners]), h (by simp [plaquetteCorners]),
    h (by simp [plaquetteCorners]), h (by simp [plaquetteCorners]), h (by simp [plaquetteCorners])⟩
theorem linkValue_congr {j : ℕ} {Q : Finset (F.Site j)} {X X' : F.GaugeField j}
    (h : ∀ b ∈ cutBonds Q, X b.1 b.2 = X' b.1 b.2) {x : F.Site j} {st : PathStep} (hx : x ∈ Q)
    (hx' : x + stepDisplacement j st ∈ Q) : linkValue X x st = linkValue X' x st := by
  have edge (y : F.Site j) (hy : y ∈ Q) (hy' : y + unitStep j st.1 ∈ Q) :
      X y st.1 = X' y st.1 := h (y, st.1) (by simp [cutBonds, hy, hy'])
  unfold linkValue; split_ifs with hd
  · exact edge x hx (by simpa [stepDisplacement, hd] using hx')
  · exact congrArg Inv.inv (edge (x - unitStep j st.1) (by simpa [stepDisplacement, hd, sub_eq_add_neg] using hx')
      (by simpa using hx))
theorem pathHolonomy_congr {j : ℕ} {Q : Finset (F.Site j)} {X X' : F.GaugeField j} (h : ∀ b ∈ cutBonds Q, X b.1 b.2 =
    X' b.1 b.2) (l : List PathStep) : ∀ x, PathWithin Q x l → pathHolonomy X x l = pathHolonomy X' x l := by
  induction l with
  | nil => intro x _; rfl
  | cons st r ih =>
    intro x hp; simp only [linkValue_congr h hp.1 hp.2.head_mem, ih _ hp.2, pathHolonomy]
theorem pathWithin_append {j : ℕ} {Q : Finset (F.Site j)} (l l' : List PathStep) :
    ∀ x, PathWithin Q x l → PathWithin Q (x + pathDisplacement j l) l' → PathWithin Q x (l ++ l') := by
  induction l with
  | nil => intro x _ h; simpa [pathDisplacement] using h
  | cons st r ih =>
    intro x h h'; rw [shift_cons] at h'; exact ⟨h.1, ih _ h.2 h'⟩
theorem pathWithin_reversePath {j : ℕ} {Q : Finset (F.Site j)} (l : List PathStep) :
    ∀ x, PathWithin Q x l → PathWithin Q (x + pathDisplacement j l) (reversePath l) := by
  induction l with
  | nil =>
    intro x h
    simpa only [pathDisplacement, reversePath, List.reverse_nil, List.map_nil, List.sum_nil, add_zero] using h
  | cons st r ih =>
    intro x h; rw [LatticePaths.reversePath_cons, shift_cons]
    refine pathWithin_append _ _ _ (ih _ h.2) ?_
    rw [pathDisplacement_reversePath, add_neg_cancel_right]; refine ⟨h.2.head_mem, ?_⟩
    obtain ⟨i, b⟩ := st
    cases b <;> simpa [PathWithin, stepDisplacement] using h.1
theorem pathDisplacement_replicate (j n : ℕ) (st : PathStep) :
    pathDisplacement (F := F) j (List.replicate n st) = n • stepDisplacement j st := by
  simp [pathDisplacement, List.map_replicate, List.sum_replicate]
theorem pathWithin_replicate {j : ℕ} {Q : Finset (F.Site j)} (st : PathStep) (n : ℕ) :
    ∀ x, (∀ k ≤ n, x + k • stepDisplacement j st ∈ Q) → PathWithin Q x (List.replicate n st) := by
  induction n with
  | zero => intro x h; simpa [PathWithin] using h 0 le_rfl
  | succ n ih =>
    refine @fun x h => ⟨by simpa using h 0 (Nat.zero_le _), ih _ fun k hk => ?_⟩
    rw [add_right_comm]; simpa only [add_nsmul, one_nsmul, ← add_assoc] using h (k + 1) (by omega)
theorem siteOfCoords_add (j : ℕ) (a b : Fin 4 → ℤ) :
    siteOfCoords (F := F) j (a + b) = siteOfCoords j a + siteOfCoords j b := by apply BlockAverages.siteOfCoords_add
theorem siteOfCoords_single (j : ℕ) (c : ℤ) (i : Fin 4) :
    siteOfCoords (F := F) j (c • Pi.single i 1) = c • unitStep j i := funext fun k => by
  simp [siteOfCoords, unitStep]
theorem siteOfCoords_zero (j : ℕ) : siteOfCoords (F := F) j 0 = 0 := by apply BlockAverages.siteOfCoords_zero
theorem siteOfCoords_endpoint (j : ℕ) (u : Lattice4) (l : List PathStep) :
    siteOfCoords (F := F) j (LatticePaths.endpoint u l) = siteOfCoords j u + pathDisplacement j l := by
  induction l generalizing u with
  | nil => simp [LatticePaths.endpoint, pathDisplacement]
  | cons st r ih =>
    rw [LatticePaths.endpoint, ih, siteOfCoords_add, add_assoc, ← ChartCoordinates.stepDisplacement_eq_siteOfCoords]
    simp [pathDisplacement]
theorem pathDisplacement_replicate_axis (j : ℕ) (c : ℤ) (i : Fin 4) :
    pathDisplacement (F := F) j (List.replicate c.natAbs (i, decide (0 ≤ c))) = c • unitStep j i := by
  have h := siteOfCoords_endpoint (F := F) j 0 (LatticePaths.axisBondPath (fun _ => c) i)
  rw [LatticePaths.endpoint_axisBondPath, zero_add, siteOfCoords_zero, zero_add, basisVector, siteOfCoords_single] at h
  exact h.symm
theorem axisPath_eq_append (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : axisPath h π =
      List.replicate (h (π 0)).natAbs (π 0, decide (0 ≤ h (π 0))) ++
      (List.replicate (h (π 1)).natAbs (π 1, decide (0 ≤ h (π 1))) ++
      (List.replicate (h (π 2)).natAbs (π 2, decide (0 ≤ h (π 2))) ++
      (List.replicate (h (π 3)).natAbs (π 3, decide (0 ≤ h (π 3))) ++ []))) := by
  simp [axisPath, List.finRange_succ]
theorem pathDisplacement_axisPath (j : ℕ) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) :
    pathDisplacement (F := F) j (axisPath h π) = siteOfCoords j h := by
  simpa only [(LatticePaths.axisPath_spec h π).2, siteOfCoords_zero, zero_add] using
    (siteOfCoords_endpoint (F := F) j 0 (axisPath h π)).symm
theorem pathWithin_iff {j : ℕ} {Q : Finset (F.Site j)} {l : List PathStep} {x : F.Site j} :
    PathWithin Q x l ↔ ∀ z ∈ pathSites x l, z ∈ Q := by
  induction l generalizing x with
  | nil => simp [PathWithin, pathSites]
  | cons st r ih => simp [PathWithin, pathSites, ih]
theorem pathSites_of_allAlong {j : ℕ} (z : F.Site j) {P : Lattice4 → Prop} {Q : F.Site j → Prop} {l : List PathStep}
    (hQ : ∀ o, P o → Q (z + siteOfCoords j o)) (hl : LatticePaths.AllAlong P 0 l) : ∀ v ∈ pathSites z l, Q v := by
  have stay (l : List PathStep) : ∀ o : Lattice4, LatticePaths.AllAlong P o l →
      ∀ v ∈ pathSites (z + siteOfCoords j o) l, Q v := by
    induction l with
    | nil => exact fun o ho => by simpa [pathSites] using hQ o ho
    | cons s r ih =>
      intro o hs; simp only [pathSites, List.forall_mem_cons]; refine ⟨hQ o hs.1, ?_⟩
      rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, add_assoc, ← siteOfCoords_add]; exact ih _ hs.2
  simpa only [siteOfCoords_zero, add_zero] using stay l 0 hl
theorem pathWithin_of_allAlong {j : ℕ} {Q : Finset (F.Site j)} (z : F.Site j) {P : Lattice4 → Prop}
    {l : List PathStep} (hQ : ∀ o, P o → z + siteOfCoords j o ∈ Q) (hl : LatticePaths.AllAlong P 0 l) :
    PathWithin Q z l := pathWithin_iff.mpr (pathSites_of_allAlong z (Q := fun v => v ∈ Q) hQ hl)
theorem pathWithin_axisPath {j : ℕ} {Q : Finset (F.Site j)} (z : F.Site j) {L : ℕ}
    (hQ : ∀ o ∈ centredCube L, z + siteOfCoords j o ∈ Q)
    (h : Fin 4 → ℤ) (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) : PathWithin Q z (axisPath h π) := by
  exact pathWithin_of_allAlong z hQ (LatticePaths.allAlong_axisPath_in_centredCube hh π)
-- Tree
theorem zero_mem_centredCube (hL : Odd F.blockSide) : (0 : Fin 4 → ℤ) ∈ centredCube F.blockSide :=
  YangMills.Construction.BlockAverages.centredCube_origin hL.pos
theorem mem_sitesOfCells_depth (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell)
    (x : F.Site F.depth) : x ∈ sitesOfCells S F.depth ↔ enclosingCell x ∈ S :=
  BlockLines.sitesOfCells_iff_enclosingCell_mem hL
theorem refineSite_eq_cellCentre (y : F.Cell) : refineSite (j := F.depth) y = cellCentre F.depth y := by
  funext i; simp [refineSite, cellCentre, siteOfCoords, top_sub_depth F]
theorem axialGauge_cellCentre_add (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (π : Equiv.Perm (Fin 4))
    (W : F.GaugeField F.depth) (y : F.Cell) (o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) : axialGauge π W
    (cellCentre F.depth y + siteOfCoords F.depth o) = pathHolonomy W (cellCentre F.depth y) (axisPath o π) := by
  simp only [axialGauge, enclosingCell_cellCentre_add hs hL y o ho, cellOffset_cellCentre_add hs hL y o ho]
theorem axisPath_zero (π : Equiv.Perm (Fin 4)) : axisPath 0 π = [] := by simp [axisPath]
theorem axialGauge_cellCentre (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (π : Equiv.Perm (Fin 4))
    (W : F.GaugeField F.depth) (y : F.Cell) : axialGauge π W (cellCentre F.depth y) = 1 := by
  have := axialGauge_cellCentre_add hs hL π W y 0 (zero_mem_centredCube hL)
  rw [siteOfCoords_zero, add_zero, axisPath_zero] at this; simpa [pathHolonomy] using this
def straightPath (k : ℤ) (d : Fin 4) : List PathStep := List.replicate k.natAbs (d, decide (0 ≤ k))
def coordsBelow (o : Fin 4 → ℤ) (d : Fin 4) : Fin 4 → ℤ := fun m => if m < d then o m else 0
def coordsAbove (o : Fin 4 → ℤ) (d : Fin 4) : Fin 4 → ℤ := fun m => if d < m then o m else 0

theorem axisPath_shift (o : Fin 4 → ℤ) (i : Fin 4) (k : ℤ) : axisPath (o + k • Pi.single i 1) 1 =
      axisPath (coordsBelow o i) 1 ++ (straightPath (o i + k) i ++ axisPath (coordsAbove o i) 1) := by
  rw [axisPath_eq_append, axisPath_eq_append, axisPath_eq_append]
  fin_cases i <;> simp [straightPath, coordsBelow, coordsAbove, Pi.single_apply] <;> rfl


theorem pathHolonomy_last {j : ℕ} (X : F.GaugeField j) (c : F.Site j) (o : Fin 4 → ℤ) (i : Fin 4)
    (hz : ∀ l, i < l → o l = 0) : pathHolonomy X c (axisPath (o + Pi.single i 1) 1) =
      pathHolonomy X c (axisPath o 1) * X (c + siteOfCoords j o) i := by
  have hz' : coordsAbove o i = 0 := funext fun m => by
    by_cases hm : i < m <;> simp [coordsAbove, hm, hz]
  have last := axisPath_shift o i 0; have nextStep := axisPath_shift o i 1
  simp only [one_smul, zero_smul, add_zero, hz', axisPath_zero, List.append_nil] at last nextStep
  by_cases h0 : 0 ≤ o i
  · have he : axisPath (o + Pi.single i 1) 1 = axisPath o 1 ++ [(i, true)] := by
      rw [nextStep, last]; have hn : (o i + 1).natAbs = (o i).natAbs + 1 := by omega
      simp [straightPath, hn, h0, show 0 ≤ o i + 1 by omega, List.replicate_succ']
    rw [he, pathHolonomy_append, pathDisplacement_axisPath]; simp [pathHolonomy, linkValue]
  · have he : axisPath o 1 = axisPath (o + Pi.single i 1) 1 ++ [(i, false)] := by
      rw [last, nextStep]; have hn : (o i).natAbs = (o i + 1).natAbs + 1 := by omega
      by_cases hz : o i + 1 = 0
      · simp [straightPath, hn, hz, h0, List.replicate_succ']
      · simp [straightPath, hn, h0, show ¬ 0 ≤ o i + 1 by omega, List.replicate_succ']
    have e : c + siteOfCoords j (o + Pi.single i 1) - unitStep j i = c + siteOfCoords j o := by
      rw [siteOfCoords_add, ← add_assoc]; exact add_sub_cancel_right _ _
    rw [he, pathHolonomy_append, pathDisplacement_axisPath]; simp [pathHolonomy, linkValue, e, mul_assoc]

theorem cellCentre_add_siteOfCoords_add_unitStep (y : F.Cell) (o : Fin 4 → ℤ) (i : Fin 4) :
    cellCentre F.depth y + siteOfCoords F.depth o + unitStep F.depth i =
      cellCentre F.depth y + siteOfCoords F.depth (o + Pi.single i 1) := by
  rw [siteOfCoords_add, add_assoc]; rfl
theorem cellCentre_add_unitStep (y : F.Cell) (i : Fin 4) :
    cellCentre F.depth (y + unitStep F.top i) = cellCentre F.depth y + (F.blockSide : ℤ) • unitStep F.depth i := by
  rw [unitStep_eq, cellCentre_add F.depth (Nat.le_succ _)]; congr 1
  funext k; simp [siteOfCoords, unitStep, basisVector]
theorem cellCentre_add_siteOfCoords_add_unitStep_crossing (y : F.Cell) (o : Fin 4 → ℤ) (i : Fin 4) :
    cellCentre F.depth y + siteOfCoords F.depth o + unitStep F.depth i = cellCentre F.depth (y + unitStep F.top i) +
        siteOfCoords F.depth (o + (1 - (F.blockSide : ℤ)) • Pi.single i 1) := by
  rw [cellCentre_add_unitStep, siteOfCoords_add, siteOfCoords_single, sub_smul, one_smul]; abel
theorem unitStep_ne_zero_of_extent_ne_one {i : Fin 4} (hs : F.extent i ≠ 1) :
    (unitStep F.top i : F.Cell) ≠ 0 := fun h => by
  have h0 : (1 : ZMod (F.period F.top i)) = 0 := by simpa [unitStep, siteOfCoords] using congrFun h i
  exact hs ((period_top F i).symm.trans (ZMod.one_eq_zero_iff.mp h0))
theorem unitStep_top_ne_zero (hs : ∀ i, 2 ≤ F.extent i) (i : Fin 4) : (unitStep F.top i : F.Cell) ≠ 0 :=
  unitStep_ne_zero_of_extent_ne_one (by have := hs i; omega)

private theorem mem_centredCube_add_single {L : ℕ} {o : Lattice4} (ho : o ∈ centredCube L) (i : Fin 4) (r : ℤ) :
    o + Pi.single i r ∈ centredCube L ↔ -halfSide L ≤ o i + r ∧ o i + r ≤ halfSide L := by
  rw [mem_centredCube]; refine ⟨fun h => by simpa using h i, fun h k => ?_⟩
  by_cases hk : k = i
  · simpa [hk] using h
  · simpa [hk] using mem_centredCube.1 ho k

theorem mem_centredCube_step_iff {L : ℕ} {o : Lattice4} (ho : o ∈ centredCube L) (i : Fin 4) :
    o + Pi.single i 1 ∈ centredCube L ↔ o i < halfSide L := by
  rw [mem_centredCube_add_single ho]
  have := mem_centredCube.1 ho i; omega

theorem crossedOffset_mem (hL : Odd F.blockSide) {o : Lattice4} (ho : o ∈ centredCube F.blockSide) {i : Fin 4}
    (hi : o i = halfSide F.blockSide) : o + (1 - (F.blockSide : ℤ)) • Pi.single i 1 ∈ centredCube F.blockSide := by
  rw [← Pi.single_smul', smul_eq_mul, mul_one, mem_centredCube_add_single ho, hi]
  have := blockSide_eq_two_mul_halfSide_add_one hL
  have := hL.pos; omega

theorem crossingBond_at_offset (hL : Odd F.blockSide) (y : F.Cell) {o : Lattice4}
    (ho : o ∈ centredCube F.blockSide) {i : Fin 4} (hne : (unitStep F.top i : F.Cell) ≠ 0) :
    IsCrossingBond (cellCentre F.depth y + siteOfCoords F.depth o, i) ↔ o i = halfSide F.blockSide := by
  have centre (z : F.Cell) {a : Lattice4} (ha : a ∈ centredCube F.blockSide) :
      enclosingCell (cellCentre F.depth z + siteOfCoords F.depth a) = z :=
    BlockLines.enclosingCell_cellCentre_add hL z a (by simpa only [top_sub_depth, pow_one] using ha)
  simp only [IsCrossingBond, centre y ho]; refine ⟨fun h => ?_, fun hi => ?_⟩
  · by_contra hne'; have hi := lt_of_le_of_ne (mem_centredCube.1 ho i).2 hne'
    exact h (by rw [cellCentre_add_siteOfCoords_add_unitStep, centre y ((mem_centredCube_step_iff ho i).2 hi)])
  · rw [cellCentre_add_siteOfCoords_add_unitStep_crossing, centre _ (crossedOffset_mem hL ho hi)]
    exact fun h => hne (add_eq_left.mp h)

theorem isCrossingBond_iff (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth) (i : Fin 4) :
    IsCrossingBond (x, i) ↔ cellOffset x i = halfSide F.blockSide := by
  obtain ⟨ho, hx⟩ := cellOffset_mem_and_eq (fun k => by have := hs k; omega) hL x
  simpa only [hx] using! crossingBond_at_offset hL (enclosingCell x) ho (unitStep_top_ne_zero hs i)
theorem cellOffset_lt_of_not_isCrossingBond (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide)
    (x : F.Site F.depth) (i : Fin 4) (h : ¬ IsCrossingBond (x, i)) : cellOffset x i < halfSide F.blockSide := by
  have ho := (cellOffset_mem_and_eq (fun k => by have := hs k; omega) hL x).1
  exact lt_of_le_of_ne (mem_centredCube.1 ho i).2 (mt (isCrossingBond_iff hs hL x i).2 h)
theorem axialGauge_step (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide)
    (W : F.GaugeField F.depth) (x : F.Site F.depth) (i : Fin 4) (hb : IsAxialTreeBond (x, i)) :
    axialGauge 1 W (x + unitStep F.depth i) = axialGauge 1 W x * W x i := by
  have hs' : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  obtain ⟨ho, hx⟩ := cellOffset_mem_and_eq hs' hL x
  have hmem := (mem_centredCube_step_iff ho i).2 (cellOffset_lt_of_not_isCrossingBond hs hL x i hb.1)
  conv_lhs => rw [← hx, cellCentre_add_siteOfCoords_add_unitStep]
  rw [axialGauge_cellCentre_add hs' hL 1 W _ _ hmem, pathHolonomy_last W _ _ i hb.2, hx]; rfl

theorem gaugeTransform_axialGauge_of_isAxialTreeBond (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide)
    (W : F.GaugeField F.depth) (x : F.Site F.depth) (i : Fin 4)
    (hb : IsAxialTreeBond (x, i)) : gaugeTransform (axialGauge 1 W) W x i = 1 := by
  rw [gaugeTransform, axialGauge_step hs hL W x i hb, mul_inv_cancel]
-- Units
theorem coe_mul_unitQuaternion (g g' : UnitQuaternion) :
    ((g * g' : UnitQuaternion) : ℍ[ℝ]) = (g : ℍ[ℝ]) * (g' : ℍ[ℝ]) := rfl
theorem coe_inv_mul_coe (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 :=
  (Unitary.mem_iff.1 g.2).1
theorem coe_mul_coe_inv (g : UnitQuaternion) : (g : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = 1 :=
  (Unitary.mem_iff.1 g.2).2
theorem norm_coe_mul (g : UnitQuaternion) (q : ℍ[ℝ]) : ‖(g : ℍ[ℝ]) * q‖ = ‖q‖ := by
  rw [norm_mul, norm_coe_unitQuaternion, one_mul]
theorem norm_mul_coe (g : UnitQuaternion) (q : ℍ[ℝ]) : ‖q * (g : ℍ[ℝ])‖ = ‖q‖ := by
  rw [norm_mul, norm_coe_unitQuaternion, mul_one]
theorem norm_mul_inv_sub_one (a b : UnitQuaternion) : ‖((a * b⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ = ‖(a : ℍ[ℝ]) - b‖ := by
  rw [← norm_mul_coe b (((a * b⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1), sub_mul,
    coe_mul_unitQuaternion, mul_assoc, coe_inv_mul_coe, mul_one, one_mul]
-- Gauged
theorem pathDisplacement_plaquette (j : ℕ) (μ ν : Fin 4) :
    pathDisplacement (F := F) j [(μ, true), (ν, true), (μ, false), (ν, false)] = 0 := by
  simp [pathDisplacement, stepDisplacement]
theorem plaquetteDefect_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j)
    (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (gaugeTransform γ X) p = plaquetteDefect X p := by
  unfold plaquetteDefect plaquetteHolonomy
  rw [pathHolonomy_gaugeTransform, pathDisplacement_plaquette, add_zero]
  exact BlockAverages.norm_coe_conj_sub_one _ _
end YangMills.Construction.GaugeFixing
end
