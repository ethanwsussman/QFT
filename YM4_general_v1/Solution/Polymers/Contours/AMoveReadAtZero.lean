import Solution.Lattice.GaugeGroup.SpecialUnitaryMatrixCalculus  import Solution.Minimizers.AxialLadder  import Solution.Minimizers.Defects.SquareGoesDown  set_option autoImplicit false
noncomputable section  open scoped Quaternion  namespace YangMills.Construction.UnitQuaternions
noncomputable abbrev quatMatrix := SoftAverages.quaternionToMatrix
theorem quatMatrix_star (q : ℍ[ℝ]) : quatMatrix (star q) = star (quatMatrix q) := Matrix.ext (by simp [Fin.forall_fin_two, Complex.ext_iff, quatMatrix, SoftAverages.quaternionToMatrix])
theorem det_quatMatrix (q : ℍ[ℝ]) : (quatMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by rw [Matrix.det_fin_two, Quaternion.normSq_def']; apply Complex.ext <;> simp [quatMatrix, SoftAverages.quaternionToMatrix, pow_two] <;> ring
theorem quatMatrix_mem_specialUnitary (u : BlockAverages.UnitQuaternion) : quatMatrix (u : ℍ[ℝ]) ∈ Matrices.ComplexMatrix2.specialUnitary := by rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, ← quatMatrix_star, det_quatMatrix, Quaternion.normSq_eq_norm_mul_self, CStarRing.norm_coe_unitary u, one_mul, quatMatrix, ← SoftAverages.quaternionToMatrix_mul, (Unitary.mem_iff.mp u.2).2, SoftAverages.quaternionToMatrix_one]; simp
noncomputable def toSpecialUnitaryHom : BlockAverages.UnitQuaternion →* Matrices.ComplexMatrix2.specialUnitary where
  toFun u := ⟨quatMatrix (u : ℍ[ℝ]), quatMatrix_mem_specialUnitary u⟩
  map_one' := Subtype.ext SoftAverages.quaternionToMatrix_one
  map_mul' _ _ := Subtype.ext (SoftAverages.quaternionToMatrix_mul _ _)
theorem toSpecialUnitaryHom_surjective : Function.Surjective toSpecialUnitaryHom := by rintro ⟨A, hA⟩; have hD : A.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hA).2; obtain ⟨c11, c10⟩ := Matrices.ComplexMatrix2.quaternion_entries_of_mem_specialUnitary hA; let q : ℍ[ℝ] := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩; have hM : quatMatrix q = A := Matrix.ext (by simp [Fin.forall_fin_two, Complex.ext_iff, q, quatMatrix, SoftAverages.quaternionToMatrix, c10, c11]); exact ⟨⟨_, mem_unitary_of_normSq_eq_one _ (show Quaternion.normSq q = 1 by have := det_quatMatrix q; rw [hM, hD] at this; exact_mod_cast this.symm)⟩, Subtype.ext hM⟩
end YangMills.Construction.UnitQuaternions  namespace YangMills.Construction.ClusterExpansionOfAStep  open BlockAverages SoftAverages Matrices
alias quaternionToMatrix_star := UnitQuaternions.quatMatrix_star
alias det_quaternionToMatrix := UnitQuaternions.det_quatMatrix
alias quaternionToMatrix_mem_specialUnitary := UnitQuaternions.quatMatrix_mem_specialUnitary
theorem quaternionToMatrix_injective : Function.Injective quaternionToMatrix := quaternionToMatrixRingHom.injective
abbrev unitQuaternionToSpecialUnitary := UnitQuaternions.toSpecialUnitaryHom
theorem unitQuaternionToSpecialUnitary_bijective : Function.Bijective unitQuaternionToSpecialUnitary := ⟨fun _ _ h => Subtype.ext (quaternionToMatrix_injective (congrArg Subtype.val h)), UnitQuaternions.toSpecialUnitaryHom_surjective⟩
def unitQuaternionEquivSpecialUnitary : UnitQuaternion ≃ₜ* ComplexMatrix2.specialUnitary := let e := MulEquiv.ofBijective unitQuaternionToSpecialUnitary unitQuaternionToSpecialUnitary_bijective
  have hc : Continuous e := by refine Continuous.subtype_mk (continuous_quaternionToMatrix.comp continuous_subtype_val) _
  { e with
    continuous_toFun := hc
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hc).symm.continuous }
theorem coe_unitQuaternionEquivSpecialUnitary (u : UnitQuaternion) : ((unitQuaternionEquivSpecialUnitary u : ComplexMatrix2.specialUnitary) : ComplexMatrix2) = quaternionToMatrix (u : ℍ[ℝ]) := rfl
end YangMills.Construction.ClusterExpansionOfAStep  section  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.GaugeFixing  open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.LatticeFractionalIntegration
theorem coe_expUnit (w : imaginaryQuaternions) : ((expUnit w : UnitQuaternion) : ℍ[ℝ]) = NormedSpace.exp (w : ℍ[ℝ]) := rfl
theorem coe_expUnit_eq (w : imaginaryQuaternions) : ((expUnit w : UnitQuaternion) : ℍ[ℝ]) = ((Real.cos ‖(w : ℍ[ℝ])‖ : ℝ) : ℍ[ℝ]) + (Real.sin ‖(w : ℍ[ℝ])‖ / ‖(w : ℍ[ℝ])‖) • (w : ℍ[ℝ]) := Quaternion.exp_of_re_eq_zero _ w.2
theorem re_coe_expUnit (w : imaginaryQuaternions) : ((expUnit w : UnitQuaternion) : ℍ[ℝ]).re = Real.cos ‖(w : ℍ[ℝ])‖ := by simp [coe_expUnit_eq, Quaternion.re_smul, show (w : ℍ[ℝ]).re = 0 from w.2]
theorem norm_coe_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := by apply BlockAverages.norm_coe_unitQuaternion
theorem re_sq_add_norm_im_sq (q : ℍ[ℝ]) : q.re ^ 2 + ‖q.im‖ ^ 2 = ‖q‖ ^ 2 := by rw [sq ‖q.im‖, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self]; simp [Quaternion.normSq_def', add_assoc]
theorem re_sq_add_norm_im_sq_unit (g : UnitQuaternion) : (g : ℍ[ℝ]).re ^ 2 + ‖(g : ℍ[ℝ]).im‖ ^ 2 = 1 := by simpa only [norm_coe_unitQuaternion, one_pow] using re_sq_add_norm_im_sq (g : ℍ[ℝ])
end YangMills.Construction.GaugeFixing  namespace YangMills.Construction.BlockAverages
theorem re_pureComponent (q : ℍ[ℝ]) : (pureComponent q).re = 0 := by simp [pureComponent]
theorem re_sq_add_norm_pureComponent_sq (g : UnitQuaternion) : (g : ℍ[ℝ]).re ^ 2 + ‖pureComponent (g : ℍ[ℝ])‖ ^ 2 = 1 := by rw [pureComponent_eq_im, GaugeFixing.re_sq_add_norm_im_sq_unit]
theorem re_coe_le_one (g : UnitQuaternion) : (g : ℍ[ℝ]).re ≤ 1 := by simpa [norm_coe_unitQuaternion] using quaternion_re_le_norm (g : ℍ[ℝ])
theorem neg_one_le_re_coe (g : UnitQuaternion) : -1 ≤ (g : ℍ[ℝ]).re := by have h := quaternion_re_le_norm (-(g : ℍ[ℝ])); change -(g : ℍ[ℝ]).re ≤ ‖-(g : ℍ[ℝ])‖ at h; rw [norm_neg, norm_coe_unitQuaternion] at h; exact neg_le.mp h
def piImagI : ℍ[ℝ] := ⟨0, Real.pi, 0, 0⟩
theorem unitQuaternionLog_of_pure_ne_zero {g : UnitQuaternion} (h0 : pureComponent (g : ℍ[ℝ]) ≠ 0) : unitQuaternionLog g = (Real.arccos (g : ℍ[ℝ]).re / ‖pureComponent (g : ℍ[ℝ])‖) • pureComponent (g : ℍ[ℝ]) := if_neg h0
variable (g : UnitQuaternion)
theorem re_unitQuaternionLog : (unitQuaternionLog g).re = 0 := by unfold unitQuaternionLog; split_ifs <;> simp [Quaternion.re_smul, re_pureComponent]
theorem norm_unitQuaternionLog : ‖unitQuaternionLog g‖ = Real.arccos (g : ℍ[ℝ]).re := by
  by_cases h0 : pureComponent (g : ℍ[ℝ]) = 0
  · rcases sq_eq_one_iff.mp (show (g : ℍ[ℝ]).re ^ 2 = 1 by simpa [h0] using re_sq_add_norm_pureComponent_sq g) with he | he
    · { simp [unitQuaternionLog, h0, he] }; · { norm_num [unitQuaternionLog, h0, he]; rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; simp [piImagI, Real.sqrt_sq Real.pi_pos.le] }
  · rw [unitQuaternionLog_of_pure_ne_zero h0]; have hn : ‖pureComponent (g : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 h0; rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.arccos_nonneg _), abs_of_nonneg (norm_nonneg _)]; field_simp
theorem sin_arccos_re_coe : Real.sin (Real.arccos (g : ℍ[ℝ]).re) = ‖pureComponent (g : ℍ[ℝ])‖ := by rw [Real.sin_arccos]; have hs := re_sq_add_norm_pureComponent_sq g; rw [(show 1 - (g : ℍ[ℝ]).re ^ 2 = ‖pureComponent (g : ℍ[ℝ])‖ ^ 2 by linarith), Real.sqrt_sq (norm_nonneg _)]
theorem exp_unitQuaternionLog : NormedSpace.exp (unitQuaternionLog g) = (g : ℍ[ℝ]) := by rw [Quaternion.exp_of_re_eq_zero _ (re_unitQuaternionLog g), norm_unitQuaternionLog, Real.cos_arccos (neg_one_le_re_coe g) (re_coe_le_one g), sin_arccos_re_coe]; open Classical in exact if h0 : pureComponent (g : ℍ[ℝ]) = 0 then (by simpa only [h0, norm_zero, zero_div, zero_smul, add_zero] using re_add_pureComponent (g : ℍ[ℝ])) else (by have hn : ‖pureComponent (g : ℍ[ℝ])‖ ≠ 0 := norm_ne_zero_iff.2 h0; have hθ : Real.arccos (g : ℍ[ℝ]).re ≠ 0 := fun h => hn ((sin_arccos_re_coe g).symm.trans (by rw [h, Real.sin_zero])); rw [unitQuaternionLog_of_pure_ne_zero h0, smul_smul, div_mul_div_cancel₀ hθ, div_self hn, one_smul]; exact re_add_pureComponent _)
theorem expUnit_unitQuaternionLog : expUnit ⟨unitQuaternionLog g, re_unitQuaternionLog g⟩ = g := Subtype.ext (exp_unitQuaternionLog g)
end YangMills.Construction.BlockAverages  namespace YangMills.Construction.GaugeFixing  open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.LatticeFractionalIntegration
theorem minimalLog_spec (g : UnitQuaternion) : expUnit (minimalLog g) = g ∧ ∀ w' : imaginaryQuaternions, expUnit w' = g → ‖(minimalLog g : ℍ[ℝ])‖ ≤ ‖(w' : ℍ[ℝ])‖ := by
  have h : ∃ w : imaginaryQuaternions, expUnit w = g ∧ ∀ w' : imaginaryQuaternions, expUnit w' = g → ‖(w : ℍ[ℝ])‖ ≤ ‖(w' : ℍ[ℝ])‖ := by refine ⟨⟨unitQuaternionLog g, re_unitQuaternionLog g⟩, expUnit_unitQuaternionLog g, fun w hw => ?_⟩; change ‖unitQuaternionLog g‖ ≤ _; rw [norm_unitQuaternionLog, ← hw, re_coe_expUnit]; rcases le_total ‖(w : ℍ[ℝ])‖ Real.pi with hw' | hw'; · { exact (Real.arccos_cos (norm_nonneg _) hw').le }; · { exact (Real.arccos_le_pi _).trans hw' }
  simpa only [minimalLog, dif_pos h] using h.choose_spec
theorem expUnit_minimalLog (g : UnitQuaternion) : expUnit (minimalLog g) = g := (minimalLog_spec g).1
theorem norm_minimalLog_le_pi (g : UnitQuaternion) : ‖(minimalLog g : ℍ[ℝ])‖ ≤ Real.pi := ((minimalLog_spec g).2 _ (expUnit_unitQuaternionLog g)).trans (by
  change ‖unitQuaternionLog g‖ ≤ Real.pi
  rw [norm_unitQuaternionLog]; exact Real.arccos_le_pi _)
theorem expUnit_dist_one_le (w : imaginaryQuaternions) : ‖(expUnit w : ℍ[ℝ]) - 1‖ ≤ ‖w‖ := by have h := QuaternionExp.expUnitLipschitzInjective_holds.1 w 0; change ‖(expUnit w : ℍ[ℝ]) - NormedSpace.exp (0 : ℍ[ℝ])‖ ≤ ‖w - 0‖ at h; simpa only [NormedSpace.exp_zero, sub_zero] using h
theorem norm_coe_sub_one_sq (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 - 2 * (g : ℍ[ℝ]).re := BlockAverages.norm_unitQuaternion_sub_one_sq g
theorem norm_coe_sub_one_eq_two_mul_sin_half_minimalLog (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ = 2 * Real.sin (‖(minimalLog g : ℍ[ℝ])‖ / 2) := by rw [Real.sin_half_eq_sqrt (norm_nonneg _) ((norm_minimalLog_le_pi g).trans (by linarith [Real.pi_pos])), ← re_coe_expUnit, expUnit_minimalLog, ← Real.sqrt_sq (norm_nonneg ((g : ℍ[ℝ]) - 1)), norm_coe_sub_one_sq, show 2 - 2 * (g : ℍ[ℝ]).re = 2 ^ 2 * ((1 - (g : ℍ[ℝ]).re) / 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
theorem norm_minimalLog_le (g : UnitQuaternion) : ‖(minimalLog g : ℍ[ℝ])‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ := by rw [norm_coe_sub_one_eq_two_mul_sin_half_minimalLog]; have hs : ‖(minimalLog g : ℍ[ℝ])‖ / Real.pi ≤ Real.sin (‖(minimalLog g : ℍ[ℝ])‖ / 2) := (by simpa using Real.mul_le_sin (x := ‖(minimalLog g : ℍ[ℝ])‖ / 2) (by positivity) (div_le_div_of_nonneg_right (norm_minimalLog_le_pi g) (by norm_num))); linarith [div_le_div_of_nonneg_left (norm_nonneg (minimalLog g : ℍ[ℝ])) Real.pi_pos Real.pi_le_four]
-- Cells
theorem top_sub_depth (F : BlockFrame) : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem period_top (F : BlockFrame) (i : Fin 4) : F.period F.top i = F.extent i := F.top_period_eq_extent i
def halfSide (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
theorem blockSide_eq_two_mul_halfSide_add_one (hL : Odd F.blockSide) : (F.blockSide : ℤ) = 2 * halfSide F.blockSide + 1 := by obtain ⟨k, hk⟩ := hL; simp only [halfSide, hk]; push_cast; omega
theorem mem_centredCube {M : ℕ} {o : Fin 4 → ℤ} : o ∈ centredCube M ↔ ∀ i, -halfSide M ≤ o i ∧ o i ≤ halfSide M := by apply LatticePaths.mem_centredCube_iff
theorem mem_centredCube_iff_abs_le {M : ℕ} {o : Fin 4 → ℤ} : o ∈ centredCube M ↔ ∀ i, |o i| ≤ halfSide M := Iff.trans mem_centredCube (forall_congr' fun i => abs_le.symm)
theorem enclosingCell_cellCentre_add (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (y : F.Cell) (o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) : enclosingCell (cellCentre F.depth y + siteOfCoords F.depth o) = y := by apply BlockLines.enclosingCell_cellCentre_add hL; simpa only [top_sub_depth, pow_one] using ho
theorem cellOffset_cellCentre_add (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (y : F.Cell) (o : Fin 4 → ℤ) (ho : o ∈ centredCube F.blockSide) : cellOffset (cellCentre F.depth y + siteOfCoords F.depth o) = o := by apply cellOffset_of_centered_decomposition ho; rw [enclosingCell_cellCentre_add hs hL y o ho]
theorem cellOffset_mem_and_eq (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth) : cellOffset x ∈ centredCube F.blockSide ∧ cellCentre F.depth (enclosingCell x) + siteOfCoords F.depth (cellOffset x) = x := by obtain ⟨o, ho, he⟩ := exists_offset_from_enclosingCell hL x; rw [top_sub_depth, pow_one] at ho; rw [cellOffset_of_centered_decomposition ho he]; exact ⟨ho, he.symm⟩
theorem _root_.YangMills.Construction.LumpContours.BlockLevels.sitesBelow_cell_eq (i : ℕ) (z : F.Cell) : sitesBelow i z = (centredCube (F.blockSide ^ (F.top - i))).image fun h => cellCentre i z + siteOfCoords i h := Finset.image_congr fun h _ => funext fun k => by simp [cellCentre, siteOfCoords]
theorem _root_.YangMills.Construction.LumpContours.BlockLevels.cutBelow_eq_sitesOfCells (i : ℕ) (S : Finset F.Cell) : cutBelow i S = sitesOfCells S i := by simp only [cutBelow, sitesOfCells]; exact Finset.biUnion_congr rfl fun z _ => BlockLevels.sitesBelow_cell_eq i z
theorem sitesBelow_depth (y : F.Cell) : sitesBelow F.depth y = (centredCube F.blockSide).image fun h => cellCentre F.depth y + siteOfCoords F.depth h := by rw [BlockLevels.sitesBelow_cell_eq, top_sub_depth, pow_one]
theorem mem_sitesBelow_depth (hL : Odd F.blockSide) (y : F.Cell) (x : F.Site F.depth) : x ∈ sitesBelow F.depth y ↔ enclosingCell x = y := by rw [BlockLevels.sitesBelow_cell_eq]; simpa only [sitesOfCells, Finset.singleton_biUnion, Finset.mem_singleton] using BlockLines.sitesOfCells_iff_enclosingCell_mem hL (S := {y}) (x := x)
theorem mem_cutBelow_depth (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell) (x : F.Site F.depth) : x ∈ cutBelow F.depth S ↔ enclosingCell x ∈ S := by simpa only [BlockLevels.cutBelow_eq_sitesOfCells] using! BlockLines.sitesOfCells_iff_enclosingCell_mem hL
-- Paths
def pathDisplacement (j : ℕ) (l : List PathStep) : F.Site j := (l.map (stepDisplacement j)).sum
private theorem shift_cons {j : ℕ} (x : F.Site j) (st : PathStep) (r : List PathStep) : x + pathDisplacement j (st :: r) = x + stepDisplacement j st + pathDisplacement j r := by simp [pathDisplacement, add_assoc]
theorem pathHolonomy_append {j : ℕ} {G : Type} [Group G] (X : F.LinkField j G) (l l' : List PathStep) : ∀ x, pathHolonomy X x (l ++ l') = pathHolonomy X x l * pathHolonomy X (x + pathDisplacement j l) l' := by
  induction l <;> intro x <;> simp_all [pathHolonomy, pathDisplacement, mul_assoc, add_assoc]
theorem pathDisplacement_append (j : ℕ) (l l' : List PathStep) : pathDisplacement (F := F) j (l ++ l') = pathDisplacement j l + pathDisplacement j l' := by simp [pathDisplacement]
theorem pathDisplacement_reversePath (j : ℕ) (l : List PathStep) : pathDisplacement (F := F) j (reversePath l) = - pathDisplacement j l := by exact LatticePaths.sum_reverse_of_flip (stepDisplacement (F := F) j) (fun s => by cases h : s.2 <;> simp [stepDisplacement, h]) l
theorem linkValue_reverse {j : ℕ} {G : Type} [Group G] (X : F.LinkField j G) (x : F.Site j) (st : PathStep) : linkValue X (x + stepDisplacement j st) (st.1, !st.2) = (linkValue X x st)⁻¹ := by cases h : st.2 <;> simp [linkValue, stepDisplacement, h, sub_eq_add_neg]
theorem pathHolonomy_reversePath {j : ℕ} {G : Type} [Group G] (X : F.LinkField j G) (l : List PathStep) : ∀ x, pathHolonomy X (x + pathDisplacement j l) (reversePath l) = (pathHolonomy X x l)⁻¹ := by
  induction l with
  | nil => intro x; simp [pathHolonomy, pathDisplacement, reversePath]
  | cons st r ih => intro x; rw [LatticePaths.reversePath_cons, pathHolonomy_append, shift_cons, ih, pathDisplacement_reversePath]; simp only [pathHolonomy, add_neg_cancel_right, mul_one, mul_inv_rev]; rw [linkValue_reverse]
theorem linkValue_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) (x : F.Site j) (st : PathStep) : linkValue (gaugeTransform γ X) x st = γ x * linkValue X x st * (γ (x + stepDisplacement j st))⁻¹ := by cases h : st.2 <;> simp [linkValue, stepDisplacement, h, gaugeTransform, sub_eq_add_neg, mul_assoc]
theorem pathHolonomy_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) (l : List PathStep) : ∀ x, pathHolonomy (gaugeTransform γ X) x l = γ x * pathHolonomy X x l * (γ (x + pathDisplacement j l))⁻¹ := by
  induction l <;> intro x <;> simp_all [pathHolonomy, pathDisplacement, linkValue_gaugeTransform, mul_assoc, add_assoc]
def PathWithin {j : ℕ} (Q : Finset (F.Site j)) : F.Site j → List PathStep → Prop
  | x, [] => x ∈ Q
  | x, st :: r => x ∈ Q ∧ PathWithin Q (x + stepDisplacement j st) r
theorem PathWithin.head_mem {j : ℕ} {Q : Finset (F.Site j)} {x : F.Site j} {l : List PathStep} (h : PathWithin Q x l) : x ∈ Q := by cases l <;> simp only [PathWithin] at h <;> tauto
theorem linkValue_congr {j : ℕ} {Q : Finset (F.Site j)} {X X' : F.GaugeField j} (h : ∀ b ∈ cutBonds Q, X b.1 b.2 = X' b.1 b.2) {x : F.Site j} {st : PathStep} (hx : x ∈ Q) (hx' : x + stepDisplacement j st ∈ Q) : linkValue X x st = linkValue X' x st := by have edge (y : F.Site j) (hy : y ∈ Q) (hy' : y + unitStep j st.1 ∈ Q) : X y st.1 = X' y st.1 := h (y, st.1) (by simp [cutBonds, hy, hy']); unfold linkValue; split_ifs with hd; · { exact edge x hx (by simpa [stepDisplacement, hd] using hx') }; · { exact congrArg Inv.inv (edge (x - unitStep j st.1) (by simpa [stepDisplacement, hd, sub_eq_add_neg] using hx') (by simpa using hx)) }
theorem pathHolonomy_congr {j : ℕ} {Q : Finset (F.Site j)} {X X' : F.GaugeField j} (h : ∀ b ∈ cutBonds Q, X b.1 b.2 = X' b.1 b.2) (l : List PathStep) : ∀ x, PathWithin Q x l → pathHolonomy X x l = pathHolonomy X' x l := by
  induction l with
  | nil => intro x _; rfl
  | cons st r ih => intro x hp; simp only [linkValue_congr h hp.1 hp.2.head_mem, ih _ hp.2, pathHolonomy]
theorem pathWithin_append {j : ℕ} {Q : Finset (F.Site j)} (l l' : List PathStep) : ∀ x, PathWithin Q x l → PathWithin Q (x + pathDisplacement j l) l' → PathWithin Q x (l ++ l') := by
  induction l with
  | nil => intro x _ h; simpa [pathDisplacement] using h
  | cons st r ih => intro x h h'; rw [shift_cons] at h'; exact ⟨h.1, ih _ h.2 h'⟩
theorem pathWithin_reversePath {j : ℕ} {Q : Finset (F.Site j)} (l : List PathStep) : ∀ x, PathWithin Q x l → PathWithin Q (x + pathDisplacement j l) (reversePath l) := by
  induction l with
  | nil => intro x h; simpa only [pathDisplacement, reversePath, List.reverse_nil, List.map_nil, List.sum_nil, add_zero] using h
  | cons st r ih =>
    intro x h; rw [LatticePaths.reversePath_cons, shift_cons]; refine pathWithin_append _ _ _ (ih _ h.2) ?_; rw [pathDisplacement_reversePath, add_neg_cancel_right]; refine ⟨h.2.head_mem, ?_⟩; obtain ⟨i, b⟩ := st
    cases b <;> simpa [PathWithin, stepDisplacement] using h.1
theorem pathDisplacement_replicate (j n : ℕ) (st : PathStep) : pathDisplacement (F := F) j (List.replicate n st) = n • stepDisplacement j st := by simp [pathDisplacement, List.map_replicate, List.sum_replicate]
theorem pathWithin_replicate {j : ℕ} {Q : Finset (F.Site j)} (st : PathStep) (n : ℕ) : ∀ x, (∀ k ≤ n, x + k • stepDisplacement j st ∈ Q) → PathWithin Q x (List.replicate n st) := by
  induction n with
  | zero => intro x h; simpa [PathWithin] using h 0 le_rfl
  | succ n ih => refine @fun x h => ⟨by simpa using h 0 (Nat.zero_le _), ih _ fun k hk => ?_⟩; rw [add_right_comm]; simpa only [add_nsmul, one_nsmul, ← add_assoc] using h (k + 1) (by omega)
theorem siteOfCoords_add (j : ℕ) (a b : Fin 4 → ℤ) : siteOfCoords (F := F) j (a + b) = siteOfCoords j a + siteOfCoords j b := by apply BlockAverages.siteOfCoords_add
theorem siteOfCoords_single (j : ℕ) (c : ℤ) (i : Fin 4) : siteOfCoords (F := F) j (c • Pi.single i 1) = c • unitStep j i := funext fun k => by simp [siteOfCoords, unitStep]
theorem siteOfCoords_zero (j : ℕ) : siteOfCoords (F := F) j 0 = 0 := by apply BlockAverages.siteOfCoords_zero
theorem siteOfCoords_endpoint (j : ℕ) (u : Lattice4) (l : List PathStep) : siteOfCoords (F := F) j (LatticePaths.endpoint u l) = siteOfCoords j u + pathDisplacement j l := by
  induction l generalizing u <;> simp_all only [LatticePaths.endpoint, siteOfCoords_add, ← ChartCoordinates.stepDisplacement_eq_siteOfCoords, pathDisplacement, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_assoc, add_zero]
theorem pathDisplacement_replicate_axis (j : ℕ) (c : ℤ) (i : Fin 4) : pathDisplacement (F := F) j (List.replicate c.natAbs (i, decide (0 ≤ c))) = c • unitStep j i := by have h := siteOfCoords_endpoint (F := F) j 0 (LatticePaths.axisBondPath (fun _ => c) i); rw [LatticePaths.endpoint_axisBondPath, zero_add, siteOfCoords_zero, zero_add, basisVector, siteOfCoords_single] at h; exact h.symm
theorem axisPath_eq_append (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : axisPath h π = List.replicate (h (π 0)).natAbs (π 0, decide (0 ≤ h (π 0))) ++ (List.replicate (h (π 1)).natAbs (π 1, decide (0 ≤ h (π 1))) ++ (List.replicate (h (π 2)).natAbs (π 2, decide (0 ≤ h (π 2))) ++ (List.replicate (h (π 3)).natAbs (π 3, decide (0 ≤ h (π 3))) ++ []))) := by simp [axisPath, List.finRange_succ]
theorem pathDisplacement_axisPath (j : ℕ) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : pathDisplacement (F := F) j (axisPath h π) = siteOfCoords j h := by simpa only [(LatticePaths.axisPath_spec h π).2, siteOfCoords_zero, zero_add] using (siteOfCoords_endpoint (F := F) j 0 (axisPath h π)).symm
theorem pathWithin_iff {j : ℕ} {Q : Finset (F.Site j)} {l : List PathStep} {x : F.Site j} : PathWithin Q x l ↔ ∀ z ∈ pathSites x l, z ∈ Q := by
  induction l generalizing x <;> simp_all [PathWithin, pathSites]
theorem pathSites_of_allAlong {j : ℕ} (z : F.Site j) {P : Lattice4 → Prop} {Q : F.Site j → Prop} {l : List PathStep} (hQ : ∀ o, P o → Q (z + siteOfCoords j o)) (hl : LatticePaths.AllAlong P 0 l) : ∀ v ∈ pathSites z l, Q v := by
  have stay (l : List PathStep) : ∀ o : Lattice4, LatticePaths.AllAlong P o l → ∀ v ∈ pathSites (z + siteOfCoords j o) l, Q v := by
    induction l with
    | nil => exact fun o ho => by simpa [pathSites] using hQ o ho
    | cons s r ih => intro o hs; simp only [pathSites, List.forall_mem_cons]; refine ⟨hQ o hs.1, ?_⟩; rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, add_assoc, ← siteOfCoords_add]; exact ih _ hs.2
  simpa only [siteOfCoords_zero, add_zero] using stay l 0 hl
theorem pathWithin_of_allAlong {j : ℕ} {Q : Finset (F.Site j)} (z : F.Site j) {P : Lattice4 → Prop} {l : List PathStep} (hQ : ∀ o, P o → z + siteOfCoords j o ∈ Q) (hl : LatticePaths.AllAlong P 0 l) : PathWithin Q z l := pathWithin_iff.mpr (pathSites_of_allAlong z (Q := fun v => v ∈ Q) hQ hl)
theorem pathWithin_axisPath {j : ℕ} {Q : Finset (F.Site j)} (z : F.Site j) {L : ℕ} (hQ : ∀ o ∈ centredCube L, z + siteOfCoords j o ∈ Q) (h : Fin 4 → ℤ) (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) : PathWithin Q z (axisPath h π) := by exact pathWithin_of_allAlong z hQ (LatticePaths.allAlong_axisPath_in_centredCube hh π)
-- Tree
theorem zero_mem_centredCube (hL : Odd F.blockSide) : (0 : Fin 4 → ℤ) ∈ centredCube F.blockSide := YangMills.Construction.BlockAverages.centredCube_origin hL.pos
theorem mem_sitesOfCells_depth (hs : ∀ i, 0 < F.extent i) (hL : Odd F.blockSide) (S : Finset F.Cell) (x : F.Site F.depth) : x ∈ sitesOfCells S F.depth ↔ enclosingCell x ∈ S := BlockLines.sitesOfCells_iff_enclosingCell_mem hL
theorem refineSite_eq_cellCentre (y : F.Cell) : refineSite (j := F.depth) y = cellCentre F.depth y := by funext i; simp [refineSite, cellCentre, siteOfCoords, top_sub_depth F]
theorem axisPath_zero (π : Equiv.Perm (Fin 4)) : axisPath 0 π = [] := by simp [axisPath]
def straightPath (k : ℤ) (d : Fin 4) : List PathStep := List.replicate k.natAbs (d, decide (0 ≤ k))
def coordsBelow (o : Fin 4 → ℤ) (d : Fin 4) : Fin 4 → ℤ := fun m => if m < d then o m else 0
def coordsAbove (o : Fin 4 → ℤ) (d : Fin 4) : Fin 4 → ℤ := fun m => if d < m then o m else 0
theorem axisPath_shift (o : Fin 4 → ℤ) (i : Fin 4) (k : ℤ) : axisPath (o + k • Pi.single i 1) 1 = axisPath (coordsBelow o i) 1 ++ (straightPath (o i + k) i ++ axisPath (coordsAbove o i) 1) := by rw [axisPath_eq_append, axisPath_eq_append, axisPath_eq_append]; fin_cases i <;> simp [straightPath, coordsBelow, coordsAbove, Pi.single_apply] <;> rfl
theorem cellCentre_add_siteOfCoords_add_unitStep (y : F.Cell) (o : Fin 4 → ℤ) (i : Fin 4) : cellCentre F.depth y + siteOfCoords F.depth o + unitStep F.depth i = cellCentre F.depth y + siteOfCoords F.depth (o + Pi.single i 1) := by rw [siteOfCoords_add, add_assoc]; rfl
theorem cellCentre_add_unitStep (y : F.Cell) (i : Fin 4) : cellCentre F.depth (y + unitStep F.top i) = cellCentre F.depth y + (F.blockSide : ℤ) • unitStep F.depth i := by rw [unitStep_eq, cellCentre_add F.depth (Nat.le_succ _)]; congr 1; funext k; simp [siteOfCoords, unitStep, basisVector]
theorem cellCentre_add_siteOfCoords_add_unitStep_crossing (y : F.Cell) (o : Fin 4 → ℤ) (i : Fin 4) : cellCentre F.depth y + siteOfCoords F.depth o + unitStep F.depth i = cellCentre F.depth (y + unitStep F.top i) + siteOfCoords F.depth (o + (1 - (F.blockSide : ℤ)) • Pi.single i 1) := by rw [cellCentre_add_unitStep, siteOfCoords_add, siteOfCoords_single, sub_smul, one_smul]; abel
theorem unitStep_ne_zero_of_extent_ne_one {i : Fin 4} (hs : F.extent i ≠ 1) : (unitStep F.top i : F.Cell) ≠ 0 := fun h => by exact hs ((period_top F i).symm.trans (ZMod.one_eq_zero_iff.mp (show (1 : ZMod (F.period F.top i)) = 0 by simpa [unitStep, siteOfCoords] using congrFun h i)))
theorem unitStep_top_ne_zero (hs : ∀ i, 2 ≤ F.extent i) (i : Fin 4) : (unitStep F.top i : F.Cell) ≠ 0 := unitStep_ne_zero_of_extent_ne_one (by have := hs i; omega)
private theorem mem_centredCube_add_single {L : ℕ} {o : Lattice4} (ho : o ∈ centredCube L) (i : Fin 4) (r : ℤ) : o + Pi.single i r ∈ centredCube L ↔ -halfSide L ≤ o i + r ∧ o i + r ≤ halfSide L := by rw [mem_centredCube]; refine ⟨fun h => by simpa using h i, fun h k => ?_⟩; open Classical in exact if hk : k = i then (by simpa [hk] using h) else (by simpa [hk] using mem_centredCube.1 ho k)
theorem mem_centredCube_step_iff {L : ℕ} {o : Lattice4} (ho : o ∈ centredCube L) (i : Fin 4) : o + Pi.single i 1 ∈ centredCube L ↔ o i < halfSide L := by rw [mem_centredCube_add_single ho]; have := mem_centredCube.1 ho i; omega
theorem crossedOffset_mem (hL : Odd F.blockSide) {o : Lattice4} (ho : o ∈ centredCube F.blockSide) {i : Fin 4} (hi : o i = halfSide F.blockSide) : o + (1 - (F.blockSide : ℤ)) • Pi.single i 1 ∈ centredCube F.blockSide := by rw [← Pi.single_smul', smul_eq_mul, mul_one, mem_centredCube_add_single ho, hi]; have := blockSide_eq_two_mul_halfSide_add_one hL; have := hL.pos; omega
theorem crossingBond_at_offset (hL : Odd F.blockSide) (y : F.Cell) {o : Lattice4} (ho : o ∈ centredCube F.blockSide) {i : Fin 4} (hne : (unitStep F.top i : F.Cell) ≠ 0) : IsCrossingBond (cellCentre F.depth y + siteOfCoords F.depth o, i) ↔ o i = halfSide F.blockSide := by have centre (z : F.Cell) {a : Lattice4} (ha : a ∈ centredCube F.blockSide) : enclosingCell (cellCentre F.depth z + siteOfCoords F.depth a) = z := BlockLines.enclosingCell_cellCentre_add hL z a (by simpa only [top_sub_depth, pow_one] using ha); simp only [IsCrossingBond, centre y ho]; exact ⟨fun h => (by by_contra hne'; have hi := lt_of_le_of_ne (mem_centredCube.1 ho i).2 hne'; exact h (by rw [cellCentre_add_siteOfCoords_add_unitStep, centre y ((mem_centredCube_step_iff ho i).2 hi)])), fun hi => (by rw [cellCentre_add_siteOfCoords_add_unitStep_crossing, centre _ (crossedOffset_mem hL ho hi)]; exact fun h => hne (add_eq_left.mp h))⟩
theorem isCrossingBond_iff (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth) (i : Fin 4) : IsCrossingBond (x, i) ↔ cellOffset x i = halfSide F.blockSide := by obtain ⟨ho, hx⟩ := cellOffset_mem_and_eq (fun k => by have := hs k; omega) hL x; simpa only [hx] using! crossingBond_at_offset hL (enclosingCell x) ho (unitStep_top_ne_zero hs i)
theorem cellOffset_lt_of_not_isCrossingBond (hs : ∀ i, 2 ≤ F.extent i) (hL : Odd F.blockSide) (x : F.Site F.depth) (i : Fin 4) (h : ¬ IsCrossingBond (x, i)) : cellOffset x i < halfSide F.blockSide := by exact lt_of_le_of_ne (mem_centredCube.1 ((cellOffset_mem_and_eq (fun k => by have := hs k; omega) hL x).1) i).2 (mt (isCrossingBond_iff hs hL x i).2 h)
-- Units
theorem coe_mul_unitQuaternion (g g' : UnitQuaternion) : ((g * g' : UnitQuaternion) : ℍ[ℝ]) = (g : ℍ[ℝ]) * (g' : ℍ[ℝ]) := rfl
theorem coe_inv_mul_coe (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 := (Unitary.mem_iff.1 g.2).1
theorem coe_mul_coe_inv (g : UnitQuaternion) : (g : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = 1 := (Unitary.mem_iff.1 g.2).2
theorem norm_coe_mul (g : UnitQuaternion) (q : ℍ[ℝ]) : ‖(g : ℍ[ℝ]) * q‖ = ‖q‖ := by rw [norm_mul, norm_coe_unitQuaternion, one_mul]
theorem norm_mul_coe (g : UnitQuaternion) (q : ℍ[ℝ]) : ‖q * (g : ℍ[ℝ])‖ = ‖q‖ := by rw [norm_mul, norm_coe_unitQuaternion, mul_one]
theorem norm_mul_inv_sub_one (a b : UnitQuaternion) : ‖((a * b⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ = ‖(a : ℍ[ℝ]) - b‖ := by rw [← norm_mul_coe b (((a * b⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1), sub_mul, coe_mul_unitQuaternion, mul_assoc, coe_inv_mul_coe, mul_one, one_mul]
-- Gauged
theorem pathDisplacement_plaquette (j : ℕ) (μ ν : Fin 4) : pathDisplacement (F := F) j [(μ, true), (ν, true), (μ, false), (ν, false)] = 0 := by simp [pathDisplacement, stepDisplacement]
theorem plaquetteDefect_gaugeTransform {j : ℕ} (γ : F.Site j → UnitQuaternion) (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (gaugeTransform γ X) p = plaquetteDefect X p := by unfold plaquetteDefect plaquetteHolonomy; rw [pathHolonomy_gaugeTransform, pathDisplacement_plaquette, add_zero]; exact BlockAverages.norm_coe_conj_sub_one _ _
end YangMills.Construction.GaugeFixing  end  namespace YangMills.Construction.BondMoves  open BlockAverages
def imaginaryBasis : Fin 3 → imaginaryQuaternions := ![⟨⟨0, 1, 0, 0⟩, rfl⟩, ⟨⟨0, 0, 1, 0⟩, rfl⟩, ⟨⟨0, 0, 0, 1⟩, rfl⟩]
namespace LocalReparametrization
def imaginaryCoord (i : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun q => ![q.imI, q.imJ, q.imK] i, map_add' := fun p q => by fin_cases i <;> simp, map_smul' := fun c q => by fin_cases i <;> simp }
theorem imaginaryCoord_apply (i : Fin 3) (q : ℍ[ℝ]) : imaginaryCoord i q = ![q.imI, q.imJ, q.imK] i := rfl
theorem sum_imaginaryCoord_smul_basis (w : imaginaryQuaternions) : ∑ i, imaginaryCoord i (w : ℍ[ℝ]) • imaginaryBasis i = w := by have hre : (w : ℍ[ℝ]).re = 0 := w.2; apply Subtype.ext; ext <;> simp [Fin.sum_univ_three, imaginaryCoord_apply, imaginaryBasis, hre]
theorem sum_coordinateFiber {β ι E : Type} [Fintype β] [Fintype ι] [DecidableEq β] [AddCommMonoid E] {q : ℕ} (e : Fin q ≃ β × ι) (v : β → ι → E) (b : β) : (∑ l, if (e l).1 = b then v (e l).1 (e l).2 else 0) = ∑ i, v b i := by rw [e.sum_comp (fun p : β × ι => if p.1 = b then v p.1 p.2 else 0), Fintype.sum_prod_type_right]; simp
def coordinatesForEquiv {β : Type} [Fintype β] {q : ℕ} (e : Fin q ≃ β × Fin 3) : (β → ℍ[ℝ]) →L[ℝ] (Fin q → ℝ) := ContinuousLinearMap.pi fun l => (imaginaryCoord (e l).2).comp (ContinuousLinearMap.proj (e l).1)
theorem sum_coordinatesForEquiv_smul {β : Type} [Fintype β] [DecidableEq β] {q : ℕ} (e : Fin q ≃ β × Fin 3) (w : β → imaginaryQuaternions) (b : β) : (∑ l, if (e l).1 = b then
      coordinatesForEquiv e (fun b => (w b : ℍ[ℝ])) l • imaginaryBasis (e l).2 else 0) = w b := (sum_coordinateFiber e (fun x i => imaginaryCoord i (w x : ℍ[ℝ]) • imaginaryBasis i) b).trans (sum_imaginaryCoord_smul_basis (w b))
/-- Enumerate the bonds and a basis of the tangent space simultaneously. -/ theorem exists_coordinateSection (β : Type) [Fintype β] [DecidableEq β] {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (L : V →L[ℝ] W) : ∃ (q : ℕ) (c : Fin q → β) (X : Fin q → W) (Λ : (β → V) →L[ℝ] (Fin q → ℝ)), ∀ (w : β → V) (b : β), (∑ l, if c l = b then Λ w l • X l else 0) = L (w b) := by let B := Module.finBasis ℝ W; let e := (Fintype.equivFin (β × Fin (Module.finrank ℝ W))).symm; let Λ : (β → V) →L[ℝ] (Fin _ → ℝ) := ContinuousLinearMap.pi fun l => (B.coord (e l).2).toContinuousLinearMap.comp (L.comp (ContinuousLinearMap.proj (e l).1)); exact ⟨_, fun l => (e l).1, fun l => B (e l).2, Λ, fun w b => (sum_coordinateFiber e (fun x i => B.repr (L (w x)) i • B i) b).trans (B.sum_repr _)⟩
end LocalReparametrization  end YangMills.Construction.BondMoves  namespace YangMills.Construction.FiniteBondPerturbations  open BlockAverages LumpContours GaugeFixing
abbrev Field (ι : Type) := ι → Fin 4 → UnitQuaternion
def spread {ι W : Type} [DecidableEq ι] [AddCommMonoid W] [Module ℝ W] {k : ℕ} (c : Fin k → ι × Fin 4) (X : Fin k → W) (σ : Fin k → ℝ) (y : ι) (i : Fin 4) : W := ∑ l, if c l = (y, i) then σ l • X l else 0
def rotate {ι : Type} (v : ι → Fin 4 → imaginaryQuaternions) (V : Field ι) : Field ι := fun y i => expUnit (v y i) * V y i
def imaginaryCoord (e : Fin 3) (w : imaginaryQuaternions) : ℝ := ![(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK] e
theorem abs_imaginaryCoord_le (e : Fin 3) (w : imaginaryQuaternions) : |imaginaryCoord e w| ≤ ‖(w : ℍ[ℝ])‖ := by
  have h : ‖(w : ℍ[ℝ])‖ ^ 2 = (w : ℍ[ℝ]).re ^ 2 + (w : ℍ[ℝ]).imI ^ 2 + (w : ℍ[ℝ]).imJ ^ 2 + (w : ℍ[ℝ]).imK ^ 2 := (by rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']); refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  fin_cases e <;> simp [imaginaryCoord] <;>
    nlinarith [sq_nonneg (w : ℍ[ℝ]).re, sq_nonneg (w : ℍ[ℝ]).imI, sq_nonneg (w : ℍ[ℝ]).imJ, sq_nonneg (w : ℍ[ℝ]).imK]
/-- A logarithm continuous at the identity suffices to test continuity using finite lists of Lie algebra directions. -/ theorem continuousAt_of_local_log {ι E K W : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace E] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (exp : W → K) (log : K → W) (hlog : Filter.Tendsto log (nhds 1) (nhds 0)) (h0 : log 1 = 0) (hinv : ∀ᶠ g in nhds (1 : K), exp (log g) = g) {G : (ι → Fin 4 → K) → E} {V : ι → Fin 4 → K}
    (hG : ∀ (k : ℕ) (c : Fin k → ι × Fin 4) (X : Fin k → W), ContinuousAt (fun σ : Fin k → ℝ => G (fun y i => exp (spread c X σ y i) * V y i)) 0) : ContinuousAt G V := by
  let : Fintype ι := Fintype.ofFinite _; obtain ⟨N,c,X,Λ,hs⟩ := BondMoves.LocalReparametrization.exists_coordinateSection (ι × Fin 4) (ContinuousLinearMap.id ℝ W); let rel (b : ι × Fin 4) (U : ι → Fin 4 → K) := U b.1 b.2 * (V b.1 b.2)⁻¹; have hr (b) : Filter.Tendsto (rel b) (nhds V) (nhds 1) := (by simpa [rel] using ((show Continuous (rel b) by unfold rel; fun_prop).continuousAt (x := V)).tendsto); let w := fun U b => log (rel b U); have hw : ContinuousAt w V := continuousAt_pi.mpr fun b => by simpa [ContinuousAt, w, rel, h0, Function.comp_def] using hlog.comp (hr b)
  exact ((hG N c X).comp_of_eq (Λ.continuous.continuousAt.comp hw) (by rw [Function.comp_apply, show w V = 0 from funext fun b => by simp [w, rel, h0], map_zero])).congr (by filter_upwards [Filter.eventually_all.mpr fun b => (hr b).eventually hinv] with U hu; apply congrArg G; funext y i; change exp (spread c X (Λ (w U)) y i) * V y i = U y i; rw [(show spread c X (Λ (w U)) y i = w U (y,i) from hs _ (y,i)), show w U (y,i) = log (rel (y,i) U) from rfl, hu]; simp [rel])
theorem continuousAt_of_perturbations {ι E : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace E] {G : Field ι → E} {V : Field ι} (hG : ∀ (k : ℕ) (c : Fin k → ι × Fin 4) (X : Fin k → imaginaryQuaternions), ContinuousAt (fun σ : Fin k → ℝ => G (rotate (spread c X σ) V)) 0) : ContinuousAt G V := by have h (g : UnitQuaternion) : ‖minimalLog g‖ ≤ 2 * ‖(g : ℍ[ℝ]) - 1‖ := norm_minimalLog_le g; refine continuousAt_of_local_log expUnit minimalLog ?_ (norm_le_zero_iff.mp (by simpa using h 1)) (Filter.Eventually.of_forall expUnit_minimalLog) hG; have hc : Continuous fun g : UnitQuaternion => ‖(g : ℍ[ℝ]) - 1‖ := (continuous_subtypeVal.sub continuous_const).norm; exact squeeze_zero_norm h (by simpa using (hc.continuousAt (x := 1)).tendsto.const_mul 2)
end YangMills.Construction.FiniteBondPerturbations  section  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.NearlyConstantKernel  end YangMills.Construction.NearlyConstantKernel  open scoped Classical  namespace YangMills.Construction.BlockAverages
theorem star_eq_neg_of_re_eq_zero {q : ℍ[ℝ]} (hq : q.re = 0) : star q = -q := by ext <;> simp [hq]
theorem GaugedChains.quaternion_re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by simp only [Quaternion.re_mul]; ring
theorem CoordinateStep.re_finset_sum {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum (AddMonoidHom.mk' (fun q : ℍ[ℝ] => q.re) (fun a b => by simp)) f s
theorem _root_.YangMills.Construction.GaugedCriticality.gaugeTransform_one {F : BlockFrame} {j : ℕ} (X : F.GaugeField j) : gaugeTransform (fun _ => (1 : UnitQuaternion)) X = X := by funext x i; simp [gaugeTransform]
namespace GaugedChains
theorem coe_inv_mul_coe_mul (g : UnitQuaternion) (x : ℍ[ℝ]) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) * ((g : ℍ[ℝ]) * x) = x := by rw [← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul]
theorem norm_sub_re_conj (g g' : UnitQuaternion) (Q : ℍ[ℝ]) (X : UnitQuaternion) : ‖(g : ℍ[ℝ]) * Q * ((g'⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ - ((g : ℍ[ℝ]) * Q * ((g'⁻¹ : UnitQuaternion) : ℍ[ℝ]) * (((g * X * g'⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = ‖Q‖ - (Q * ((X⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by rw [norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, one_mul, mul_one]; congr 1; simp only [mul_inv_rev, inv_inv, Submonoid.coe_mul, mul_assoc, coe_inv_mul_coe_mul]; rw [quaternion_re_mul_comm, mul_assoc, mul_assoc, GaugeFixing.coe_inv_mul_coe, mul_one]
end GaugedChains  open FiniteDifferences LatticeFractionalIntegration GaugeMap LatticePaths  section Partition  variable {S : Finset F.Cell} {z : F.Cell}
def cellScaleNorm (F : BlockFrame) (a : Lattice4) : ℝ := 1 / (cellSideLength F : ℝ) * supNorm a
theorem cellScaleNorm_nonneg (hL : 0 < F.blockSide) (a : Lattice4) : 0 ≤ cellScaleNorm F a := by unfold cellScaleNorm; positivity [(cellSideLength_pos (F := F) hL)]
theorem abs_coord_le_supNorm (u : Lattice4) (μ : Fin 4) : |(u μ : ℝ)| ≤ supNorm u := by simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr (natAbs_le_supNorm u μ)
theorem localCutoff_factor_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) (i : Fin 4) : FiniteDiffBound (cellScaleNorm F) 3 D cutoffBound (fun x : Lattice4 => cutoffProfile (((x i - (cellSideLength F - 1) / 2 - cellSideLength F * v i : ℤ) : ℝ) / (F.blockSide : ℝ) ^ F.top)) := by
  have hN' : (0 : ℝ) < cellSideLength F := (by exact_mod_cast cellSideLength_pos (F := F) hL); have hcs : (cellSideLength F : ℝ) = (F.blockSide : ℝ) ^ F.top := (by simp [cellSideLength]); set l : Lattice4 →+ ℝ := AddMonoidHom.mk' (fun x => (x i : ℝ) / (F.blockSide : ℝ) ^ F.top) (fun a b => by simp only [Pi.add_apply, Int.cast_add, add_div]) with hl
  refine (DerivBound.finiteDiffBound (S := D) (cellScaleNorm_nonneg hL) l (fun a => show |l a| ≤ cellScaleNorm F a by
    show |(a i : ℝ) / (F.blockSide : ℝ) ^ F.top| ≤ 1 / (cellSideLength F : ℝ) * supNorm a
    rw [← hcs, abs_div, abs_of_pos hN', div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_supNorm a i) (by positivity))
    ((-((cellSideLength F - 1) / 2) - cellSideLength F * v i : ℤ) / (F.blockSide : ℝ) ^ F.top)
    cutoffProfile_derivBound).congr fun x => ?_; congr 1
  show (x i : ℝ) / (F.blockSide : ℝ) ^ F.top + _ = _; rw [← add_div]; congr 1
  push_cast; ring
theorem localCutoff_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) : FiniteDiffBound (cellScaleNorm F) 3 D (512 * cutoffBound ^ 4) (localCutoff F v) := by have hl := cellScaleNorm_nonneg (F := F) hL; have hM : 0 ≤ cutoffBound := (by linarith [one_le_cutoffBound]); have factor := localCutoff_factor_diffBound hL D v; have m1 := FiniteDiffBound.mul hl hM hM (factor 0) (factor 1); have m2 := FiniteDiffBound.mul hl (by positivity) hM m1 (factor 2); exact FiniteDiffBound.changeBound ((FiniteDiffBound.mul hl (by positivity) hM m2 (factor 3)).congr fun x => (by simp only [localCutoff, Fin.prod_univ_four])) (by ring)
def cutoffSqBound : ℝ := 2 ^ 3 * (512 * cutoffBound ^ 4) * (512 * cutoffBound ^ 4)
def cutoffSqSumBound : ℝ := 33 ^ 4 * cutoffSqBound
theorem cutoffSqBound_nonneg : 0 ≤ cutoffSqBound := by unfold cutoffSqBound; positivity
theorem localCutoff_nonneg (v x : Lattice4) : 0 ≤ localCutoff F v x := Finset.prod_nonneg fun _ _ => cutoffProfile_nonneg _
theorem localCutoff_sq_diffBound (hL : 0 < F.blockSide) (D : Set Lattice4) (v : Lattice4) : FiniteDiffBound (cellScaleNorm F) 3 D cutoffSqBound (fun x => localCutoff F v x ^ 2) := by have b := localCutoff_diffBound (F := F) hL D v; exact (FiniteDiffBound.mul (cellScaleNorm_nonneg hL) (by positivity) (by positivity) b b).congr fun x => by rw [sq]
end Partition  namespace Anchored  end Anchored  section Kernel  variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem supNorm_sub_le_of_localCutoff_ne_zero (hL : 0 < F.blockSide) {x v v' : Lattice4} (h1 : localCutoff F v x ≠ 0) (h2 : localCutoff F v' x ≠ 0) : supNorm (v' - v) ≤ 3 := by rw [LatticePaths.supNorm_le_iff]; intro i; exact_mod_cast (show (((v' i - v i).natAbs : ℕ) : ℤ) ≤ 3 by rw [← Int.abs_eq_natAbs]; exact (LocalPartition.abs_sub_lt_two_of_localCutoff_ne_zero hL h1 h2 i).le.trans (by decide : (2 : ℤ) ≤ 3))
end Kernel  section Centres  variable {S : Finset F.Cell} {V : F.GaugeField F.top} {z : F.Cell}
theorem cellCutoff_eq_zero_at_cellCentre (hL : 0 < F.blockSide) {y y' : F.Cell} (hy' : y' ≠ y) : cellCutoff (cellCentre 0 y) y' = 0 := by by_contra h; apply hy'; symm; funext i; have hlt := cellCutoff_displacement_lt hL h i; rw [Pi.sub_apply, Int.abs_eq_natAbs, natAbs_valMinAbs_cellCentre_sub hL, Nat.sub_zero, cellSideLength] at hlt; have hsmall : F.blockSide ^ F.top * (y i - y' i).valMinAbs.natAbs < F.blockSide ^ F.top := (by exact_mod_cast hlt); apply sub_eq_zero.mp; apply (ZMod.valMinAbs_eq_zero _).mp; by_contra hne; exact hsmall.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne))
theorem cellPartition_eq_one_at_cellCentre (hL : 0 < F.blockSide) {y : F.Cell} (hy : y ∈ S) : cellPartition S (cellCentre 0 y) y = 1 := by
  have hown : cellCutoff (cellCentre 0 y) y = 1 := by exact Finset.prod_eq_one fun i _ => cutoffProfile_eq_one (by simp <;> norm_num)
  rw [cellPartition, Finset.sum_eq_single_of_mem y hy]
  · { simp [hown] }; · { intro b _ hb; simp [cellCutoff_eq_zero_at_cellCentre hL hb] }
-- Pairings
end Centres
-- Conclusion
end YangMills.Construction.BlockAverages  end  namespace YangMills.Construction.BlockAverages.SignedPlaquette  variable {F : BlockFrame} {j : ℕ}
def loop (s t : PathStep) : List PathStep := [s, t, (s.1, !s.2), (t.1, !t.2)]
def offset (j : ℕ) (s : PathStep) : F.Site j := if s.2 then 0 else -unitStep j s.1
def ordered (x : F.Site j) (s t : PathStep) : F.Site j × Fin 4 × Fin 4 := (x + offset j s + offset j t, min s.1 t.1, max s.1 t.1)
/-- Any quantity invariant under reversal and rotation of a square can be evaluated at the lower corner, with both directions positive and sorted. -/ theorem canonical {α : Type} (f : F.Site j → PathStep → PathStep → α) (swap : ∀ x s t, f x s t = f x t s) (turn : ∀ x s t, f x s t = f (x + stepDisplacement j s) t (s.1, !s.2)) (x : F.Site j) (s t : PathStep) : f x s t = f (ordered x s t).1 ((ordered x s t).2.1, true) ((ordered x s t).2.2, true) := by
  have first (x : F.Site j) (s t : PathStep) : f x s t = f (x + offset j s) (s.1, true) t := by
    obtain ⟨i, b⟩ := s
    cases b; · { exact (turn x (i, false) t).trans (swap _ _ _) }; · { simp [offset] }
  rw [first x s t, swap, first _ t, swap]; unfold ordered; rcases le_total s.1 t.1 with h | h
  · { rw [min_eq_left h, max_eq_right h] }; · { rw [min_eq_right h, max_eq_left h, swap] }
theorem opposite (s : PathStep) : stepDisplacement (F := F) j (s.1, !s.2) = -stepDisplacement j s := by rcases s with ⟨i, _ | _⟩ <;> simp [stepDisplacement]
theorem corners (x : F.Site j) (s t : PathStep) : plaquetteCorners (ordered x s t) = {x, x + stepDisplacement j s, x + stepDisplacement j t, x + stepDisplacement j s + stepDisplacement j t} := by
  symm; apply canonical (fun x s t => ({x, x + stepDisplacement j s, x + stepDisplacement j t, x + stepDisplacement j s + stepDisplacement j t} : Finset (F.Site j)))
  · intro y a b; rw [add_right_comm y (stepDisplacement j a)]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · intro y a b; rw [opposite, add_neg_cancel_right, add_right_comm _ (stepDisplacement j b) (-stepDisplacement j a), add_neg_cancel_right]
    ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
variable (X : F.GaugeField j) (x : F.Site j) (s t : PathStep)
theorem holonomy : pathHolonomy X x (loop s t) = linkValue X x s * linkValue X (x + stepDisplacement j s) t * (linkValue X (x + stepDisplacement j t) s)⁻¹ * (linkValue X x t)⁻¹ := by simp only [loop, pathHolonomy, mul_one, opposite]; rw [add_right_comm x (stepDisplacement j s), add_neg_cancel_right, GaugeFixing.linkValue_reverse, GaugeFixing.linkValue_reverse]; simp only [mul_assoc]
theorem defect : ‖(pathHolonomy X x (loop s t) : ℍ[ℝ]) - 1‖ = plaquetteDefect X (ordered x s t) := by
  apply canonical (fun x s t => ‖(pathHolonomy X x (loop s t) : ℍ[ℝ]) - 1‖)
  · intro y a b; rw [show pathHolonomy X y (loop a b) = (pathHolonomy X y (loop b a))⁻¹ by rw [holonomy, holonomy]; group, norm_coe_inv_sub_one]
  · intro y a b; let u := linkValue X y a
    rw [(show pathHolonomy X y (loop a b) = u * pathHolonomy X (y + stepDisplacement j a) (loop b (a.1, !a.2)) * u⁻¹ by rw [holonomy, holonomy, opposite, add_neg_cancel_right, add_right_comm y (stepDisplacement j a), GaugeFixing.linkValue_reverse, GaugeFixing.linkValue_reverse]; unfold u; group), norm_coe_conj_sub_one]
end YangMills.Construction.BlockAverages.SignedPlaquette  end  namespace YangMills.Construction.BlockAverages.ChartFloor  open GaugeFixing  variable {F : BlockFrame}
noncomputable abbrev basisOffset (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
theorem add_basisOffset_mem {a : Fin 4 → ℤ} (ha : a ∈ centredCube F.blockSide) {i : Fin 4} (hi : a i < halfSide F.blockSide) : a + basisOffset i ∈ centredCube F.blockSide := by exact (mem_centredCube_step_iff ha i).2 hi
variable {S : Finset F.Cell}
noncomputable abbrev axialSite (y : F.Cell) (u : Fin 4 → ℤ) : F.Site F.depth := cellCentre F.depth y + siteOfCoords F.depth u
/-- Apply the axial ladder bound in the centred cube of a block. The same argument controls a link relative to one and its variation relative to zero. -/ theorem norm_le_of_tree_steps {α E : Type} [NormedAddCommGroup E] (X : F.Site F.depth → Fin 4 → α) (f : α → E) (w : α) {R : ℝ} (hR0 : 0 ≤ R) (hodd : Odd F.blockSide) {y : F.Cell} (hy : y ∈ S) (tree : ∀ {a i}, a ∈ centredCube F.blockSide → a + basisOffset i ∈ centredCube F.blockSide → (∀ l, i < l → a l = 0) → X (axialSite y a) i = w) (step : ∀ x i l, (x, i, l) ∈ innerPlaquettes S F.depth → enclosingCell x = y → X x l = w → X (x + unitStep F.depth i) l = w → ‖f (X x i) - f (X (x + unitStep F.depth l) i)‖ ≤ R) (a : Fin 4 → ℤ) (i : Fin 4) (ha : a ∈ centredCube F.blockSide) (ha' : a + basisOffset i ∈ centredCube F.blockSide) : ‖f (X (axialSite y a) i) - f w‖ ≤ 2 * F.blockSide * R := by
  let r := F.blockSide / 2; have hside := blockSide_eq_two_mul_halfSide_add_one hodd; have box (b) : b ∈ centredCube F.blockSide ↔ TorusFields.OffsetInBox r b := (by rw [mem_centredCube_iff_abs_le, show halfSide F.blockSide = (r : ℤ) by unfold r; omega]; rfl); have loc {b} (hb : TorusFields.OffsetInBox r b) : axialSite y b ∈ sitesOfCells S F.depth ∧ enclosingCell (axialSite y b) = y := (by have hb' : b ∈ centredCube (F.blockSide ^ (F.top - F.depth)) := (by simpa only [top_sub_depth, pow_one] using (box _).2 hb); exact ⟨mem_sitesOfCells.2 ⟨y, hy, b, hb', rfl⟩, BlockLines.enclosingCell_cellCentre_add hodd y b hb'⟩); have shift b j : axialSite y b + unitStep F.depth j = axialSite y (b + basisOffset j) := cellCentre_add_siteOfCoords_add_unitStep y b j; refine (TorusFields.AxialLadder.norm_sub_le (fun b j => f (X (axialSite y b) j)) (f w) hR0 (fun b i hb hb' hz => congrArg f (tree ((box _).2 hb) ((box _).2 hb') hz)) ?_ a i ((box _).1 ha) ((box _).1 ha')).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 3 * r ≤ 2 * F.blockSide by unfold r; omega)) hR0); intro b j l hj h1 h2 h3 h4 hz; rw [← shift]; exact step _ _ _ (mem_innerPlaquettes_of_corners hj (loc h1).1 (by rw [shift]; exact (loc h2).1) (by rw [shift]; exact (loc h3).1) (by rw [shift, shift]; exact (loc h4).1)) (loc h1).2 (tree ((box _).2 h1) ((box _).2 h3) hz) (by rw [shift]; exact tree ((box _).2 h2) ((box _).2 h4) fun k hk => by simp [Pi.single_eq_of_ne (hj.trans hk).ne', hz k hk])
end YangMills.Construction.BlockAverages.ChartFloor  noncomputable section  open scoped Quaternion  namespace YangMills.Construction.BlockAverages
def imaginaryComponent (e : Fin 3) (w : imaginaryQuaternions) : ℝ := ![(w : ℍ[ℝ]).imI, (w : ℍ[ℝ]).imJ, (w : ℍ[ℝ]).imK] e
theorem abs_imaginaryComponent_le (e : Fin 3) (w : imaginaryQuaternions) : |imaginaryComponent e w| ≤ ‖(w : Quaternion ℝ)‖ := FiniteBondPerturbations.abs_imaginaryCoord_le e w
namespace CriticalChainFirstOrder
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def imaginaryUnitI : imaginaryQuaternions := ⟨quaternionI, rfl⟩
theorem norm_imaginaryUnitI : ‖imaginaryUnitI‖ = 1 := show ‖quaternionI‖ = 1 by
  suffices h : ‖quaternionI‖ ^ 2 = 1 by nlinarith [norm_nonneg quaternionI]
  · rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp [quaternionI]
end CriticalChainFirstOrder
def mixedDerivConstant (Ck Dk : ℕ → ℝ) (M : ℝ) (m : ℕ) : ℝ := ∑ c : OrderedFinpartition m, Ck c.length * ∏ i, (Dk (c.partSize i) + M)
def partEmbedding {k m : ℕ} (e : Fin m ↪ Fin k) (cP : OrderedFinpartition m) (i : Fin cP.length) : Fin (cP.partSize i) ↪ Fin k := ⟨fun l => e (cP.emb i l), e.injective.comp (cP.emb_strictMono i).injective⟩
end YangMills.Construction.BlockAverages  end  section  open scoped Quaternion Topology  namespace YangMills.Construction.BondMoves  open BlockAverages TorusFields  variable {n : ℕ}
theorem norm_imaginaryBasis (i : Fin 3) : ‖imaginaryBasis i‖ = 1 := show ‖((imaginaryBasis i : imaginaryQuaternions) : ℍ[ℝ])‖ = 1 by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, (show Quaternion.normSq ((imaginaryBasis i : imaginaryQuaternions) : ℍ[ℝ]) = 1 by
    fin_cases i <;> (rw [Quaternion.normSq_def']; simp [imaginaryBasis])), Real.sqrt_one]
-- A list of directions can repeat a bond. Sum its contributions before exponentiating.
section Directions  variable {β V : Type} [Fintype β] [DecidableEq β] [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}
noncomputable def directions (c : Fin r → β) (X : Fin r → V) : (Fin r → ℝ) →L[ℝ] (β → V) := ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) j).smulRight (Pi.single (c j) (X j))
theorem directions_single (c : Fin r → β) (X : Fin r → V) (l : Fin r) : directions c X (Pi.single l 1) = Pi.single (c l) (X l) := by simp [directions, Pi.single_apply, ite_smul]
theorem directions_apply (c : Fin r → β) (X : Fin r → V) (σ : Fin r → ℝ) (b : β) : directions c X σ b = ∑ j, if c j = b then σ j • X j else 0 := by simp only [directions, _root_.sum_apply, Finset.sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, eq_comm (a := b)]
/-- The coordinate section lets one test smoothness on lists of individual bonds. -/ theorem contDiffAt_of_directions {order : WithTop ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : (β → imaginaryQuaternions) → E} (h : ∀ q (c : Fin q → β) (X : Fin q → imaginaryQuaternions), ContDiffAt ℝ order (f ∘ directions c X) 0) : ContDiffAt ℝ order f 0 := by obtain ⟨q, c, X, s, hs⟩ := LocalReparametrization.exists_coordinateSection β (ContinuousLinearMap.id ℝ imaginaryQuaternions); have key (A) : directions c X (s A) = A := funext fun b => (directions_apply c X (s A) b).trans (hs A b); have hc : ContDiffAt ℝ order (f ∘ directions c X) (s 0) := (by rw [map_zero]; exact h q c X); rw [(show f = (f ∘ directions c X) ∘ s from funext fun A => congrArg f (key A).symm)]; exact hc.comp 0 (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := order) (E := β → imaginaryQuaternions) (F := Fin q → ℝ) s).contDiffAt
end Directions
noncomputable def bondMoveLinear {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (β : TorusBond n) : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions := ∑ l, if c l = β then (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) l).smulRight (X l) else 0
theorem bondMoveLinear_apply {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (β : TorusBond n) (τ : Fin k → ℝ) : bondMoveLinear c X β τ = ∑ l, if c l = β then τ l • X l else 0 := by simp only [bondMoveLinear, FunLike.coe_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
theorem norm_bondMoveLinear_le {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (β : TorusBond n) : ‖bondMoveLinear c X β‖ ≤ ∑ l, ‖X l‖ := by refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun τ => ?_; rw [bondMoveLinear_apply, Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_); split_ifs; · { rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm τ l) (norm_nonneg _) }; · { rw [norm_zero]; positivity }
theorem contDiff_exp_imaginary : ContDiff ℝ ⊤ fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ]) := by exact (show AnalyticOnNhd ℝ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) Set.univ from fun x _ => NormedSpace.exp_analytic x).contDiff.comp imaginaryQuaternions.subtypeL.contDiff
theorem norm_iteratedFDeriv_exp_comp_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ξ : E →L[ℝ] imaginaryQuaternions) {j : ℕ} {C : ℝ} (τ : E) (hC : ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) (Ξ τ)‖ ≤ C) : ‖iteratedFDeriv ℝ j (fun σ => NormedSpace.exp ((Ξ σ : imaginaryQuaternions) : ℍ[ℝ])) τ‖ ≤ C * ‖Ξ‖ ^ j := by exact (ScaleDerivatives.norm_iteratedFDeriv_affine_le_mul (x := τ) (n := j) Ξ.toContinuousAffineMap (R := ‖Ξ‖) le_rfl (contDiff_exp_imaginary.of_le le_top).contDiffAt le_rfl).trans (mul_le_mul_of_nonneg_right hC (by positivity))
theorem norm_iteratedFDeriv_moved_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℍ[ℝ] →L[ℝ] F) (hL : ‖L‖ ≤ 1) (Ξ : E →L[ℝ] imaginaryQuaternions) {j : ℕ} {C : ℝ} (τ : E) (hC : ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) (Ξ τ)‖ ≤ C) : ‖iteratedFDeriv ℝ j (fun σ => L (NormedSpace.exp ((Ξ σ : imaginaryQuaternions) : ℍ[ℝ]))) τ‖ ≤ C * ‖Ξ‖ ^ j := by have hd := (contDiff_exp_imaginary.comp Ξ.contDiff).contDiffAt (x := τ); exact (L.norm_iteratedFDeriv_comp_left hd (n := j) le_top).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (norm_iteratedFDeriv_exp_comp_le Ξ τ hC))
/-- Bound a finite jet of a composition using only smoothness at the two points. -/ theorem norm_iteratedFDeriv_comp_at {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E} {j N : ℕ} {C D : ℝ} (hj : j ≤ N) (hg : ContDiffAt ℝ N g (f x)) (hf : ContDiffAt ℝ N f x) (hC : 0 ≤ C) (hD : 1 ≤ D) (hb : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) (hd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) : ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ (Nat.factorial N : ℝ) * C * D ^ N := by obtain ⟨u, hu, hgu⟩ := hg.contDiffOn (m := N) le_rfl (by simp); obtain ⟨t, htu, ht, ht'⟩ := mem_nhds_iff.mp hu; obtain ⟨⟨v, hv, hfv⟩, hpre⟩ := hf.contDiffOn (m := N) le_rfl (by simp), hf.continuousAt.preimage_mem_nhds (ht.mem_nhds ht'); obtain ⟨s, hsub, hs, hs'⟩ := mem_nhds_iff.mp (Filter.inter_mem hv hpre); have hfs : ContDiffOn ℝ N f s := hfv.mono fun _ hw => (hsub hw).1; have hm := norm_iteratedFDerivWithin_comp_le (n := j) (C := C) (D := D) (hgu.mono htu) hfs (by exact_mod_cast hj) ht.uniqueDiffOn hs.uniqueDiffOn (fun _ hw => (hsub hw).2) hs' (fun i hi => by simpa only [iteratedFDerivWithin_of_isOpen i ht ht'] using hb i hi) (fun i h1 hi => by simpa only [iteratedFDerivWithin_of_isOpen i hs hs'] using hd i h1 hi); rw [iteratedFDerivWithin_of_isOpen j hs hs'] at hm; have hfac : (Nat.factorial j : ℝ) ≤ Nat.factorial N := (by exact_mod_cast Nat.factorial_le hj); exact hm.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac hC) (pow_le_pow_right₀ hD hj) (by positivity) (by positivity))
theorem perturb_eq_expUnit_mul {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ) (W : TorusField n) (x : TorusSite n) (i : Fin 4) : perturb c X σ W x i = expUnit (bondMoveLinear c X (x, i) σ) * W x i := by rw [bondMoveLinear_apply]; rfl
end YangMills.Construction.BondMoves  end  namespace YangMills.Construction.QuaternionExponential  open scoped Quaternion  open BlockAverages BondMoves
def IteratedDerivBounded : Prop := ∀ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ N, ∀ v : imaginaryQuaternions, ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ C ^ j
noncomputable def expImaginary : imaginaryQuaternions → ℍ[ℝ] := fun w => NormedSpace.exp (w : ℍ[ℝ])
noncomputable def halveImaginary : imaginaryQuaternions →L[ℝ] imaginaryQuaternions := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ imaginaryQuaternions
theorem expImaginary_eq_sq_halve (v : imaginaryQuaternions) : expImaginary v = (expImaginary ∘ halveImaginary) v * (expImaginary ∘ halveImaginary) v := by unfold expImaginary; have hr := NormedSpace.expSeries_radius_eq_top ℝ ℍ[ℝ]; rw [Function.comp_apply, ← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _) (by rw [hr]; simp) (by rw [hr]; simp)]; simp only [halveImaginary, _root_.smul_apply, ContinuousLinearMap.id_apply, Submodule.coe_smul, ← add_smul]; norm_num
theorem norm_halveImaginary_le : ‖halveImaginary‖ ≤ 1 / 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by simp [halveImaginary, norm_smul]
/-- A geometric bound on the jets survives doubling the ball. Halving the argument gives rate C/2, and Leibniz's formula adds the two rates. -/ theorem iteratedDerivBounded_holds : IteratedDerivBounded := fun N => by
  have hs : ContDiff ℝ ⊤ expImaginary := contDiff_exp_imaginary; obtain ⟨M, hM, hb⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := N) (F := expImaginary) (isCompact_closedBall (0 : imaginaryQuaternions) 1) fun _ _ => (hs.of_le le_top).contDiffAt; let C := 1 + M; have hC : 1 ≤ C := le_add_of_nonneg_right hM.le; have hstep (m : ℕ) : ∀ v : imaginaryQuaternions, ‖v‖ ≤ 2 ^ m → ∀ j ≤ N, ‖iteratedFDeriv ℝ j expImaginary v‖ ≤ C ^ j := by
    induction m with
    | zero =>
      intro v hv j hj; by_cases h : j = 0
      · subst j; simp [norm_iteratedFDeriv_zero, expImaginary, CStarRing.norm_of_mem_unitary (exp_imaginary_mem_unitary v)]
      exact (hb j hj v (by simpa using hv)).trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hC (by omega)))
    | succ m ih => intro v hv j hj; have hu : ‖halveImaginary v‖ ≤ 2 ^ m := (by rw [pow_succ] at hv; exact (halveImaginary.le_of_opNorm_le_of_le norm_halveImaginary_le hv).trans_eq (by ring)); have bound (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (expImaginary ∘ halveImaginary) v‖ ≤ (C * (1/2)) ^ i * 1 := (by rw [mul_one, mul_pow]; exact (norm_iteratedFDeriv_exp_comp_le halveImaginary v (ih _ hu i (hi.trans hj))).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg halveImaginary) norm_halveImaginary_le i) (pow_nonneg (zero_le_one.trans hC) i))); have hd := hs.comp halveImaginary.contDiff; have h := FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add hd hd v (n := j) (by exact_mod_cast le_top) (p := C * (1/2)) (q := C * (1/2)) (F := 1) (G := 1) bound bound; rwa [← funext expImaginary_eq_sq_halve, show C * (1/2) + C * (1/2) = C by ring, one_mul, mul_one] at h
  refine ⟨C, hC, fun j hj v => ?_⟩; obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_two : (1 : ℝ) < 2); exact hstep m v hm.le j hj
