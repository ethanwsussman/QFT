import Solution.Polymers.LowOrderPartitionSums  set_option autoImplicit false
noncomputable section  section  open scoped Quaternion  namespace YangMills.Construction.BlockAverages
abbrev UnitQuaternion : Type := unitary ℍ[ℝ]
def imaginaryQuaternions : Submodule ℝ ℍ[ℝ] := LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
instance : SecondCountableTopology UnitQuaternion := TopologicalSpace.Subtype.secondCountableTopology _
instance : FiniteDimensional ℝ imaginaryQuaternions := FiniteDimensional.finiteDimensional_submodule _
instance : CompleteSpace imaginaryQuaternions := FiniteDimensional.complete ℝ imaginaryQuaternions
theorem _root_.YangMills.Construction.UnitQuaternions.mem_unitary_of_normSq_eq_one (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) : q ∈ unitary ℍ[ℝ] := Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, h]; simp, by rw [Quaternion.self_mul_star, h]; simp⟩
theorem exp_imaginary_mem_unitary (w : imaginaryQuaternions) : NormedSpace.exp (w : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by apply UnitQuaternions.mem_unitary_of_normSq_eq_one; simp [Quaternion.normSq_eq_norm_mul_self, Quaternion.norm_exp, show (w : ℍ[ℝ]).re = 0 from w.2]
def expUnit (w : imaginaryQuaternions) : UnitQuaternion := ⟨NormedSpace.exp (w : ℍ[ℝ]), exp_imaginary_mem_unitary w⟩
theorem expUnit_at_zero : expUnit (0 : imaginaryQuaternions) = 1 := Subtype.ext (by simp [expUnit])
theorem expUnit_of_commuting_add {a b : imaginaryQuaternions} (h : Commute (a : ℍ[ℝ]) (b : ℍ[ℝ])) : expUnit (a + b) = expUnit a * expUnit b := by letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]; exact Subtype.ext (NormedSpace.exp_add_of_commute h)
theorem expUnit_line_add (w : imaginaryQuaternions) (s t : ℝ) : expUnit ((s + t) • w) = expUnit (s • w) * expUnit (t • w) := by rw [add_smul]; exact expUnit_of_commuting_add (((Commute.refl (w : ℍ[ℝ])).smul_left s).smul_right t)
theorem expUnit_line_neg (w : imaginaryQuaternions) : expUnit (-w) = (expUnit w)⁻¹ := by exact eq_inv_of_mul_eq_one_left (by rw [← neg_one_smul ℝ w]; simpa only [one_smul, neg_add_cancel, zero_smul, expUnit_at_zero] using (expUnit_line_add w (-1) 1).symm)
theorem expUnit_conjugation {g : UnitQuaternion} {w w' : imaginaryQuaternions} (h : (w' : ℍ[ℝ]) = (g : ℍ[ℝ]) * (w : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])) : expUnit w' = g * expUnit w * g⁻¹ := by apply Subtype.ext; change NormedSpace.exp (w' : ℍ[ℝ]) = (g : ℍ[ℝ]) * NormedSpace.exp (w : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]); rw [h]; letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]; exact NormedSpace.exp_units_conj (Unitary.toUnits g) (w : ℍ[ℝ])
structure BlockFrame where
  blockSide : ℕ
  depth : ℕ
  extent : Fin 4 → ℕ
variable (F : BlockFrame)
abbrev BlockFrame.top : ℕ := F.depth + 1
def BlockFrame.period (j : ℕ) (i : Fin 4) : ℕ := F.extent i * F.blockSide ^ (F.top - j)
abbrev BlockFrame.Site (j : ℕ) : Type := (i : Fin 4) → ZMod (F.period j i)
abbrev BlockFrame.Cell : Type := F.Site F.top
theorem BlockFrame.extent_ge_of_constant {n m : ℕ} (h : ∀ i, F.extent i = n) (hm : m ≤ n) (i : Fin 4) : m ≤ F.extent i := (h i).symm ▸ hm
theorem BlockFrame.extent_ge_of_lower {n m : ℕ} (h : ∀ i, n ≤ F.extent i) (hm : m ≤ n) (i : Fin 4) : m ≤ F.extent i := hm.trans (h i)
theorem BlockFrame.top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]
theorem BlockFrame.lt_depth_iff {j : ℕ} : j < F.depth ↔ j + 1 < F.top := Nat.succ_lt_succ_iff.symm
theorem BlockFrame.depth_le_top : F.depth ≤ F.top := Nat.le_succ _
theorem BlockFrame.top_period_eq_extent (i : Fin 4) : F.period F.top i = F.extent i := by simp [BlockFrame.period]
theorem BlockFrame.depth_period_eq_extent_mul_side (i : Fin 4) : F.period F.depth i = F.extent i * F.blockSide := by simp [BlockFrame.period, BlockFrame.top]
theorem BlockFrame.neZero_top_period {i : Fin 4} (h : F.extent i ≠ 0) : NeZero (F.period F.top i) := ⟨by simpa only [F.top_period_eq_extent] using h⟩
theorem BlockFrame.finite_site_of_neZero_period {j : ℕ} (h : ∀ i, NeZero (F.period j i)) : Finite (F.Site j) := by letI : ∀ i, NeZero (F.period j i) := h; exact Pi.finite
theorem BlockFrame.finite_cell_of_extent_ne_zero (h : ∀ i, F.extent i ≠ 0) : Finite F.Cell := F.finite_site_of_neZero_period (j := F.top) fun i => F.neZero_top_period (h i)
theorem BlockFrame.period_pos_of_pos (hL : 0 < F.blockSide) {i : Fin 4} (hi : 0 < F.extent i) (j : ℕ) : 0 < F.period j i := Nat.mul_pos hi (pow_pos hL _)
def BlockFrame.siteFintypeOfPos (hL : 0 < F.blockSide) (hs : ∀ i, 0 < F.extent i) (j : ℕ) : Fintype (F.Site j) := haveI : ∀ i, NeZero (F.period j i) := fun i => ⟨(F.period_pos_of_pos hL (hs i) j).ne'⟩
  inferInstance
abbrev BlockFrame.LinkField (j : ℕ) (G : Type*) := F.Site j → Fin 4 → G
abbrev BlockFrame.GaugeField (j : ℕ) : Type := F.LinkField j UnitQuaternion
variable {F}
def siteOfCoords (j : ℕ) (z : Fin 4 → ℤ) : F.Site j := fun i => (z i : ZMod (F.period j i))
def siteCoords {j : ℕ} (x : F.Site j) : Fin 4 → ℤ := fun i => ZMod.cast (x i)
def unitStep (j : ℕ) (i : Fin 4) : F.Site j := siteOfCoords j (Pi.single i 1)
abbrev PathStep : Type := Fin 4 × Bool
def stepDisplacement (j : ℕ) (st : PathStep) : F.Site j := if st.2 then unitStep j st.1 else - unitStep j st.1
section Paths  variable {G : Type*} [Group G]
def linkValue {j : ℕ} (X : F.LinkField j G) (x : F.Site j) (st : PathStep) : G := if st.2 then X x st.1 else (X (x - unitStep j st.1) st.1)⁻¹
def pathHolonomy {j : ℕ} (X : F.LinkField j G) : F.Site j → List PathStep → G
  | _, [] => 1
  | x, st :: r => linkValue X x st * pathHolonomy X (x + stepDisplacement j st) r
theorem pathHolonomy_continuous_of_links [TopologicalSpace G] [IsTopologicalGroup G] {A : Type*} [TopologicalSpace A] {j : ℕ} (W : A → F.LinkField j G) (hW : ∀ x i, Continuous fun a => W a x i) (l : List PathStep) (x : F.Site j) : Continuous fun a => pathHolonomy (W a) x l := by
  induction l generalizing x with
  | nil => exact continuous_const
  | cons st r ih =>
    simp only [pathHolonomy, linkValue]; refine Continuous.mul ?_ (ih _)
    open Classical in exact if h : st.2 = true then (by simpa only [if_pos h] using hW x st.1) else (by simpa only [if_neg h] using! (hW (x - unitStep j st.1) st.1).inv)
def plaquetteHolonomy {j : ℕ} (X : F.LinkField j G) (p : F.Site j × Fin 4 × Fin 4) : G := pathHolonomy X p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
theorem plaquetteHolonomy_eq_four_edges {j : ℕ} (X : F.LinkField j G) (x : F.Site j) (μ ν : Fin 4) : plaquetteHolonomy X (x, μ, ν) = X x μ * X (x + unitStep j μ) ν * (X (x + unitStep j ν) μ)⁻¹ * (X x ν)⁻¹ := by have h₃ : x + unitStep j μ + unitStep j ν - unitStep j μ = x + unitStep j ν := (by abel); have h₄ : x + unitStep j μ + unitStep j ν + -unitStep j μ - unitStep j ν = x := (by abel); simp only [plaquetteHolonomy, pathHolonomy, linkValue, stepDisplacement, if_true, Bool.false_eq_true, if_false, h₃, h₄, mul_one, mul_assoc]
end Paths
-- Infer the group from the field before coercing a unitary product into the ambient algebra.
attribute [elab_without_expected_type] linkValue pathHolonomy plaquetteHolonomy
def centredCube (M : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(((M : ℤ) - 1) / 2)) (((M : ℤ) - 1) / 2)
theorem centredCube_mem_abs {M : ℕ} {x : Fin 4 → ℤ} : x ∈ centredCube M ↔ ∀ i, |x i| ≤ ((M : ℤ) - 1) / 2 := by simp only [centredCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
theorem centredCube_neg_mem {M : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ centredCube M) : -x ∈ centredCube M := by simpa only [centredCube_mem_abs, Pi.neg_apply, abs_neg] using hx
theorem sum_centredCube_congr_neg {E : Type*} [AddCommMonoid E] (M : ℕ) {f g : (Fin 4 → ℤ) → E} (h : ∀ x ∈ centredCube M, f x = g (-x)) : ∑ x ∈ centredCube M, f x = ∑ x ∈ centredCube M, g x := Finset.sum_nbij' Neg.neg Neg.neg (fun _ hx => centredCube_neg_mem hx) (fun _ hx => centredCube_neg_mem hx) (fun x _ => neg_neg x) (fun x _ => neg_neg x) h
theorem centredCube_halfWidth {M : ℕ} (r : ℕ) (hr : M = 2 * r + 1) : ((M : ℤ) - 1) / 2 = r := by subst M; push_cast; omega
theorem centredCube_mem_of_side_eq {M r : ℕ} (hr : M = 2 * r + 1) {x : Fin 4 → ℤ} : x ∈ centredCube M ↔ ∀ i, |x i| ≤ r := by rw [centredCube_mem_abs, centredCube_halfWidth r hr]
theorem centredCube_card_of_odd {L : ℕ} (hL : Odd L) : (centredCube L).card = L ^ 4 := by obtain ⟨m, rfl⟩ := hL; have hk := BlockAverages.centredCube_halfWidth m rfl; simp only [centredCube, hk, Fintype.card_piFinset, Int.card_Icc, (show (((m : ℤ) + 1 - -(m : ℤ))).toNat = 2 * m + 1 by omega)]; simp
theorem centredCube_origin {M : ℕ} (hM : 0 < M) : (0 : Fin 4 → ℤ) ∈ centredCube M := by refine centredCube_mem_abs.2 fun i => ?_; simp only [Pi.zero_apply, abs_zero]; omega
theorem centredCube_join_digits {A B : ℕ} (hA : 0 < A) {q r : Fin 4 → ℤ} (hq : q ∈ centredCube B) (hr : r ∈ centredCube A) : (fun i => (A : ℤ) * q i + r i) ∈ centredCube (A * B) := centredCube_mem_abs.2 fun i => by have hq' := centredCube_mem_abs.1 hq i; have hr' := centredCube_mem_abs.1 hr i; have e := OddRadixDigits.combine (by exact_mod_cast hA : 0 < (A : ℤ)) (by omega : 2 * |q i| ≤ (B : ℤ) - 1) (by omega : 2 * |r i| ≤ (A : ℤ) - 1); rw [mul_comm (B : ℤ) (A : ℤ)] at e; change |(A : ℤ) * q i + r i| ≤ (((A * B : ℕ) : ℤ) - 1) / 2; push_cast; omega
theorem centredCube_scale_pow {L m : ℕ} (hL : 0 < L) (k : ℕ) {a : Fin 4 → ℤ} (ha : a ∈ centredCube (L ^ m)) : (fun i => (L : ℤ) ^ k * a i) ∈ centredCube (L ^ (k + m)) := by have hscale : 0 < L ^ k := pow_pos hL _; simpa only [Nat.cast_pow, Pi.zero_apply, add_zero, pow_add] using centredCube_join_digits hscale ha (centredCube_origin hscale)
theorem centredCube_exists_digits {A B : ℕ} (hA : Odd A) (hB : Odd B) {x : Fin 4 → ℤ} (hx : x ∈ centredCube (A * B)) : ∃ q ∈ centredCube B, ∃ r ∈ centredCube A, x = fun i => (A : ℤ) * q i + r i := by choose q r he hq hr using fun i => OddRadixDigits.split_abs hA hB (centredCube_mem_abs.1 hx i); exact ⟨q, centredCube_mem_abs.2 hq, r, centredCube_mem_abs.2 hr, funext he⟩
theorem centredCube_exists_remainder {A : ℕ} (hA : Odd A) (x : Fin 4 → ℤ) : ∃ q r : Fin 4 → ℤ, r ∈ centredCube A ∧ ∀ i, x i = (A : ℤ) * q i + r i := by choose q r he hr using fun i => OddRadixDigits.divide hA (x i); exact ⟨q, r, centredCube_mem_abs.2 (fun i => by have := hr i; omega), he⟩
theorem centredCube_sum_digits {E : Type*} [AddCommMonoid E] {A B : ℕ} (hA : Odd A) (hB : Odd B) (f : (Fin 4 → ℤ) → E) : ∑ x ∈ centredCube (A * B), f x = ∑ q ∈ centredCube B, ∑ r ∈ centredCube A, f (fun i => (A : ℤ) * q i + r i) := by
  rw [← Finset.sum_product']; symm; have hpos : 0 < (A : ℤ) := (by exact_mod_cast hA.pos); refine Finset.sum_nbij (fun p => fun i => (A : ℤ) * p.1 i + p.2 i) (by rintro ⟨q, r⟩ hp; obtain ⟨hq, hr⟩ := Finset.mem_product.1 hp; exact centredCube_join_digits hA.pos hq hr) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q, r⟩ hp ⟨q', r'⟩ hp' he; have hq : q = q' := funext fun i => by obtain ⟨hr, hr'⟩ := centredCube_mem_abs.1 (Finset.mem_product.1 hp).2 i, centredCube_mem_abs.1 (Finset.mem_product.1 hp').2 i; change |r i| ≤ _ at hr; change |r' i| ≤ _ at hr'; exact OddRadixDigits.uniqueQuotient hpos (by omega : 2 * |r i| ≤ (A : ℤ) - 1) (by omega : 2 * |r' i| ≤ (A : ℤ) - 1) (congrFun he i)
    subst q'; exact Prod.ext rfl (funext fun i => add_left_cancel (congrFun he i))
  · intro x hx; obtain ⟨q, hq, r, hr, he⟩ := centredCube_exists_digits hA hB hx; exact ⟨(q, r), Finset.mem_product.2 ⟨hq, hr⟩, he.symm⟩
def cellCentre (j : ℕ) (z : F.Cell) : F.Site j := siteOfCoords j fun i => (F.blockSide : ℤ) ^ (F.top - j) * siteCoords z i
def refineSite {j : ℕ} (y : F.Site (j + 1)) : F.Site j := siteOfCoords j fun i => (F.blockSide : ℤ) * siteCoords y i
def enclosingCell {j : ℕ} (x : F.Site j) : F.Cell := siteOfCoords F.top fun i => (siteCoords x i + ((F.blockSide : ℤ) ^ (F.top - j) - 1) / 2) / (F.blockSide : ℤ) ^ (F.top - j)
def cellSupDist (y z : F.Cell) : ℕ := Finset.univ.sup fun i => ((y i - z i).valMinAbs).natAbs
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_self (z : F.Cell) : cellSupDist z z = 0 := by simp [cellSupDist]
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_comm (y z : F.Cell) : cellSupDist y z = cellSupDist z y := by unfold cellSupDist; congr 1; funext i; rw [← neg_sub (z i) (y i), ZMod.natAbs_valMinAbs_neg]
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_le_add (x y z : F.Cell) : cellSupDist x z ≤ cellSupDist x y + cellSupDist y z := Finset.sup_le fun i hi => by have h := ZMod.natAbs_valMinAbs_add_le (x i - y i) (y i - z i); rw [sub_add_sub_cancel] at h; exact (h.trans (Int.natAbs_add_le _ _)).trans (Nat.add_le_add (Finset.le_sup (f := fun j => (x j - y j).valMinAbs.natAbs) hi) (Finset.le_sup (f := fun j => (y j - z j).valMinAbs.natAbs) hi))
def sitesOfCells (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j) := S.biUnion fun z => (centredCube (F.blockSide ^ (F.top - j))).image fun h => cellCentre j z + siteOfCoords j h
def innerBonds (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4) := (sitesOfCells S j ×ˢ Finset.univ).filter fun b => b.1 + unitStep j b.2 ∈ sitesOfCells S j
def plaquetteCorners {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) : Finset (F.Site j) := {p.1, p.1 + unitStep j p.2.1, p.1 + unitStep j p.2.2, p.1 + unitStep j p.2.1 + unitStep j p.2.2}
theorem unitStep_apply_atLevel (j : ℕ) (μ i : Fin 4) : (unitStep (F := F) j μ) i = if i = μ then 1 else 0 := by simp [unitStep, siteOfCoords, Pi.single_apply, Int.cast_ite]
theorem sum_plaquetteCorners_of_nonzero_axes {M : Type*} [AddCommMonoid M] {j : ℕ} (x : F.Site j) {μ ν : Fin 4} (hμν : μ ≠ ν) (h1 : (1 : ZMod (F.period j μ)) ≠ 0) (h2 : (1 : ZMod (F.period j ν)) ≠ 0) (f : F.Site j → M) : ∑ z ∈ plaquetteCorners (x, μ, ν), f z = f x + f (x + unitStep j μ) + f (x + unitStep j ν) + f (x + unitStep j μ + unitStep j ν) := by
  have a0 : unitStep (F := F) j μ ≠ 0 := fun h => h1 (by simpa [unitStep_apply_atLevel] using congrFun h μ); have b0 : unitStep (F := F) j ν ≠ 0 := fun h => h2 (by simpa [unitStep_apply_atLevel] using congrFun h ν); have ab0 : unitStep (F := F) j μ + unitStep j ν ≠ 0 := fun h => h1 (by simpa [unitStep_apply_atLevel, hμν] using congrFun h μ); have ab : unitStep (F := F) j μ ≠ unitStep j ν := fun h => h1 (by simpa [unitStep_apply_atLevel, hμν] using congrFun h μ); simp only [plaquetteCorners]; rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ac_rfl
  · { rw [add_right_comm]; simp [a0] }; · { simp [add_left_cancel_iff, ab, b0] }; · { simp [add_assoc, a0, b0, ab0] }
theorem card_plaquetteCorners_of_nonzero_axes {j : ℕ} (x : F.Site j) {μ ν : Fin 4} (hμν : μ ≠ ν) (h1 : (1 : ZMod (F.period j μ)) ≠ 0) (h2 : (1 : ZMod (F.period j ν)) ≠ 0) : (plaquetteCorners (x, μ, ν)).card = 4 := by simpa using sum_plaquetteCorners_of_nonzero_axes x hμν h1 h2 (fun _ => (1 : ℕ))
def innerPlaquettes (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4 × Fin 4) := (sitesOfCells S j ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p => p.2.1 < p.2.2 ∧ plaquetteCorners p ⊆ sitesOfCells S j
def axisPath (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : List PathStep := (List.finRange 4).flatMap fun k => List.replicate (h (π k)).natAbs (π k, decide (0 ≤ h (π k)))
def reversePath (l : List PathStep) : List PathStep := (l.reverse).map fun st => (st.1, !st.2)
def bondContour (L : ℕ) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) : List PathStep := axisPath h π ++ List.replicate L (i, true) ++ reversePath (axisPath h π)
def contourAverage {A : Type*} [Ring A] [StarRing A] [Module ℝ A] {j : ℕ} (X : F.LinkField j (unitary A)) (c : F.Site (j + 1) × Fin 4) : A := (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4), (pathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) : A)
def blockFit {j : ℕ} (X : F.GaugeField j) (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) : ℝ := ‖contourAverage X c‖ - (contourAverage X c * ((X' c.1 c.2)⁻¹ : UnitQuaternion)).re
def wilsonAction (S : Finset F.Cell) (U : F.GaugeField 0) : ℝ := ∑ p ∈ innerPlaquettes S 0, (1 - ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]).re)
def minimalAction (a : ℝ) (S : Finset F.Cell) : (j : ℕ) → F.GaugeField j → ℝ
  | 0, U => wilsonAction S U
  | j + 1, V => ⨅ W : F.GaugeField j,
      (minimalAction a S j W + a * ∑ c ∈ innerBonds S (j + 1), blockFit W V c)
def blockEnergy (a : ℝ) (S : Finset F.Cell) (t : ℕ) (W : F.GaugeField t) (V : F.GaugeField (t + 1)) : ℝ := minimalAction a S t W + a * ∑ c ∈ innerBonds S (t + 1), blockFit W V c
theorem _root_.YangMills.Construction.TorusFields.continuous_expUnit : Continuous expUnit := by apply Continuous.subtype_mk; exact (show Continuous (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) from (show AnalyticOnNhd ℝ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) Set.univ from fun x _ => NormedSpace.exp_analytic x).continuous).comp continuous_subtype_val
end YangMills.Construction.BlockAverages  end  namespace YangMills.Construction.LatticeFractionalIntegration
abbrev Lattice4 : Type := Fin 4 → ℤ
def supNorm (v : Lattice4) : ℕ := Finset.univ.sup fun i => (v i).natAbs
def cubicKernel (v : Lattice4) : ℝ := 1 / ((max 1 (supNorm v) : ℕ) : ℝ) ^ 3
/-- Sites, bonds and oriented plaquettes all have at most sixteen labels over a lattice site. Count them directly in the potential inequality. -/ def BoundedMultiplicity {α : Type} (D : Finset α) (q : α → Lattice4) : Prop := ∃ S : Finset Lattice4, ∀ f : Lattice4 → ℝ, (∀ x, 0 ≤ f x) → ∑ y ∈ D, f (q y) ≤ 16 * ∑ z ∈ S, f z
def CubicPotentialBound (C : ℝ) : Prop := ∀ {α β : Type} {D : Finset α} {E : Finset β} {u : α → Lattice4} {v : β → Lattice4}, BoundedMultiplicity D u → BoundedMultiplicity E v → ∀ g : α → ℝ, (∀ y, 0 ≤ g y) → ∑ x ∈ E, (∑ y ∈ D, cubicKernel (v x - u y) * g y) ^ 4 ≤ C * (∑ y ∈ D, g y ^ 2) ^ 2
def hardyLittlewoodSobolevStatement : Prop := ∃ C : ℝ, 0 < C ∧ CubicPotentialBound C
section  open scoped Classical
def basisVector (i : Fin 4) : Lattice4 := Pi.single i 1
section Forms  variable {E : Type*} [AddCommGroup E]
def lineSum (w : Lattice4 → Fin 4 → E) (y : Lattice4) (i : Fin 4) (n : ℤ) : E := ∑ r ∈ Finset.Ico (0 : ℤ) n, w (y + r • basisVector i) i - ∑ r ∈ Finset.Ico n (0 : ℤ), w (y + r • basisVector i) i
def staircasePoint (u v : Lattice4) (s : ℕ) : Lattice4 := fun i => if (i : ℕ) < s then v i else u i
def staircaseSum (w : Lattice4 → Fin 4 → E) (u v : Lattice4) : E := ∑ s : Fin 4, lineSum w (staircasePoint u v s) s (v s - u s)
def plaquetteCurl (w : Lattice4 → Fin 4 → E) (y : Lattice4) (μ ν : Fin 4) : E := w y μ + w (y + basisVector μ) ν - w (y + basisVector ν) μ - w y ν
def latticeDifference (φ : Lattice4 → E) : Lattice4 → Fin 4 → E := fun y i => φ (y + basisVector i) - φ y
end Forms
def cornerCube (l : ℕ) (c : Lattice4) : Finset Lattice4 := Fintype.piFinset fun i => Finset.Ico (c i) (c i + l)
def dyadicDepth (l : ℕ) : ℕ := Nat.clog 2 (81 * l)
/-- Choose only the endpoint at random. Each stage rounds the displacement toward it using a dyadic divisor, which is one at the last stage. -/ def dyadicPathPoint (K : ℕ) (x ω : Lattice4) : ℕ → Lattice4
  | 0 => x
  | m + 1 => fun i => x i + (ω i - x i) / 2 ^ (K - m)
section Means  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def dyadicPathSum (K : ℕ) (w : Lattice4 → Fin 4 → E) (x ω : Lattice4) : E := ∑ m ∈ Finset.range (K + 1), staircaseSum w (dyadicPathPoint K x ω m) (dyadicPathPoint K x ω (m + 1))
def randomPathMean (l : ℕ) (c : Lattice4) (w : Lattice4 → Fin 4 → E) (x : Lattice4) : E := (1 / ((cornerCube l c).card : ℝ)) • ∑ ω ∈ cornerCube l c, dyadicPathSum (dyadicDepth l) w x ω
def endpointMean (l : ℕ) (c : Lattice4) (φ : Lattice4 → E) : E := (1 / ((cornerCube l c).card : ℝ)) • ∑ ω ∈ cornerCube l c, φ ω
end Means
def IsFilledToward (l : ℕ) (c : Lattice4) (P : Finset Lattice4) : Prop := (∀ q ∈ cornerCube l c, q ∈ P) ∧ (∀ x ∈ P, ∀ i, |x i - c i| ≤ 40 * (l : ℤ)) ∧ ∀ x ∈ P, ∀ q ∈ cornerCube l c, ∀ y : Lattice4, (∀ i, min (x i) (q i) ≤ y i ∧ y i ≤ max (x i) (q i)) → y ∈ P
theorem isFilledToward_of_upperCorners (l : ℕ) (c : ℤ) (lo : Lattice4) (hi : ℤ) (A : Finset Lattice4) (hne : A.Nonempty) (hA : ∀ a ∈ A, ∀ i, a i ≤ c) (hl : ∀ i, lo i ≤ c) (hu : c + (l : ℤ) - 1 ≤ hi) (hmin : ∀ i, c - 40 * (l : ℤ) ≤ lo i) (hmax : hi ≤ c + 40 * (l : ℤ)) : IsFilledToward l (fun _ => c) ((Fintype.piFinset fun i => Finset.Icc (lo i) hi).filter fun x => ∃ a ∈ A, ∀ i, a i ≤ x i) := by
  have hqcoord {q : Lattice4} (hq : q ∈ cornerCube l (fun _ => c)) (i : Fin 4) : c ≤ q i ∧ q i ≤ hi := (by have h : c ≤ q i ∧ q i < c + (l : ℤ) := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq i); exact ⟨h.1, by omega⟩); refine ⟨fun q hq => (by obtain ⟨a, ha⟩ := hne; exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨(hl i).trans (hqcoord hq i).1, (hqcoord hq i).2⟩, a, ha, fun i => (hA a ha i).trans (hqcoord hq i).1⟩), fun x hx i => (by obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1 i); change |x i - c| ≤ 40 * (l : ℤ); have := hmin i; exact abs_le.mpr ⟨by omega, by omega⟩), fun x hx q hq y hy => ?_⟩
  · obtain ⟨hb, a, ha, hax⟩ := Finset.mem_filter.mp hx; refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, a, ha, fun i => ?_⟩
    · { obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb i); exact Finset.mem_Icc.mpr ⟨(le_min hlo ((hl i).trans (hqcoord hq i).1)).trans (hy i).1, (hy i).2.trans (max_le hhi (hqcoord hq i).2)⟩ }; · { exact (le_min (hax i) ((hA a ha i).trans (hqcoord hq i).1)).trans (hy i).1 }
def bondsOf (P : Finset Lattice4) : Finset (Lattice4 × Fin 4) := (P ×ˢ Finset.univ).filter fun b => b.1 + basisVector b.2 ∈ P
def orientedPlaquettesOf (P : Finset Lattice4) : Finset (Lattice4 × Fin 4 × Fin 4) := (P ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p => p.2.1 ≠ p.2.2 ∧ p.1 + basisVector p.2.1 ∈ P ∧ p.1 + basisVector p.2.2 ∈ P ∧ p.1 + basisVector p.2.1 + basisVector p.2.2 ∈ P
end
def clippedRadius (N : ℕ) (p x : Lattice4) : ℕ := min N (max 1 (supNorm (x - p)))
def radialPowerWeight (N : ℕ) (p : Lattice4) (θ : ℝ) (x : Lattice4) : ℝ := ((clippedRadius N p x : ℝ) / N) ^ (-θ)
/-- The radial weight may be multiplied by any factor whose oscillation between input and output is bounded by A. -/
def PowerWeightKernelBound (R : ℕ) (C : ℝ) : Prop := ∀ (N : ℕ) (p : Lattice4) (θ : ℝ) (D E : Finset Lattice4) (w f : Lattice4 → ℝ) (A : ℝ), 1 ≤ N → |θ| ≤ 1 / 8 → 0 < A → (∀ x ∈ E, ∀ y ∈ D, supNorm (x - y) ≤ R * N) → (∀ x ∈ E, ∀ y ∈ D, |w x| * radialPowerWeight N p θ y ≤ A * radialPowerWeight N p θ x * |w y|) → let T x := ∑ y ∈ D, cubicKernel (x - y) * f y
    (∑ x ∈ E, |w x * T x| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) + (∑ x ∈ E, |w x / (clippedRadius N p x : ℝ) * T x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 2 * (A * C) * (∑ y ∈ D, |w y * f y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
def powerWeightKernelStatement : Prop := ∀ R : ℕ, ∃ C : ℝ, 0 < C ∧ PowerWeightKernelBound R C
open scoped Quaternion
def latticePlaquette (A : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) (y : Lattice4) (μ ν : Fin 4) : BlockAverages.UnitQuaternion := A y μ * A (y + basisVector μ) ν * (A (y + basisVector ν) μ)⁻¹ * (A y ν)⁻¹
def latticeGaugeTransform (g : Lattice4 → BlockAverages.UnitQuaternion) (A : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) : Lattice4 → Fin 4 → BlockAverages.UnitQuaternion := fun y i => g y * A y i * (g (y + basisVector i))⁻¹
end YangMills.Construction.LatticeFractionalIntegration  namespace YangMills.Construction.LatticeFractionalIntegration.StaircaseHomotopy
/-- On the integer line, a chosen value at the origin fixes a discrete primitive. -/ theorem eq_of_successive_sub_eq {A : Type*} [AddCommGroup A] (f g : ℤ → A) (h0 : f 0 = g 0) (hs : ∀ n, f (n + 1) - f n = g (n + 1) - g n) (n : ℤ) : f n = g n := by
  have per : Function.Periodic (fun k => f k - g k) 1 := fun k => by dsimp only; rw [sub_eq_iff_eq_add.mp (hs k)]; abel
  simpa [h0, sub_eq_zero] using per.int_mul_eq n
section Lines  variable {E : Type*} [AddCommGroup E] (w : Lattice4 → Fin 4 → E) (y : Lattice4) (i : Fin 4)
theorem lineSum_zero : lineSum w y i 0 = 0 := by simp [lineSum]
theorem lineSum_add_one (n : ℤ) : lineSum w y i (n + 1) = lineSum w y i n + w (y + n • basisVector i) i := by unfold lineSum; rcases le_or_gt 0 n with hn | hn; · { rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le (by omega : n ≥ 0), Finset.Ico_eq_empty_of_le (by omega : n + 1 ≥ 0)]; simp [add_comm] }; · { rw [← Finset.insert_Ico_add_one_left_eq_Ico hn, Finset.sum_insert (by simp), Finset.Ico_eq_empty_of_le hn.le, Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ 0)]; simp only [Finset.sum_empty]; abel }
theorem lineSum_add (n m : ℤ) : lineSum w y i (n + m) = lineSum w y i n + lineSum w (y + n • basisVector i) i m := by refine eq_of_successive_sub_eq (fun t => lineSum w y i (n + t)) (fun t => lineSum w y i n + lineSum w (y + n • basisVector i) i t) (by simp [lineSum_zero]) ?_ m; intro t; rw [← add_assoc, lineSum_add_one, lineSum_add_one w (y + n • basisVector i), add_smul, ← add_assoc y]; abel
theorem lineSum_one : lineSum w y i 1 = w y i := by simpa [lineSum_zero] using (lineSum_add_one w y i 0)
theorem lineSum_latticeDifference (φ : Lattice4 → E) (n : ℤ) : lineSum (latticeDifference φ) y i n = φ (y + n • basisVector i) - φ y := by refine eq_of_successive_sub_eq (lineSum (latticeDifference φ) y i) (fun t => φ (y + t • basisVector i) - φ y) (by simp [lineSum_zero]) ?_ n; intro t; rw [lineSum_add_one, latticeDifference, add_smul, one_smul, ← add_assoc y]; abel
theorem plaquetteCurl_strip (k s : Fin 4) (n : ℤ) : w y k + lineSum w (y + basisVector k) s n - lineSum w y s n - w (y + n • basisVector s) k = - lineSum (fun z _ => plaquetteCurl w z s k) y s n := by refine eq_of_successive_sub_eq (fun t => w y k + lineSum w (y + basisVector k) s t - lineSum w y s t - w (y + t • basisVector s) k) (fun t => - lineSum (fun z _ => plaquetteCurl w z s k) y s t) (by simp [lineSum_zero]) ?_ n; intro t; rw [lineSum_add_one, lineSum_add_one, lineSum_add_one, plaquetteCurl, add_smul, one_smul, ← add_assoc y, add_right_comm y (basisVector k)]; abel
theorem lineSum_segment_ends (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) (k : Fin 4) (n : ℤ) : ε • w y k + lineSum w (y + ε • basisVector k) k (n + ε' - ε) - lineSum w y k n - ε' • w (y + n • basisVector k) k = 0 := by
  have small (z : Lattice4) (e : ℤ) (he : e = 0 ∨ e = 1) : lineSum w z k e = e • w z k := by rcases he with rfl | rfl <;> simp [lineSum_zero, lineSum_one]
  rw [← small _ _ h, ← small _ _ h', ← lineSum_add, add_sub_cancel, lineSum_add w y k n]; abel
end Lines
-- Stairs
theorem basisVector_apply (s i : Fin 4) : basisVector s i = if i = s then 1 else 0 := by simp [basisVector, Pi.single_apply]
theorem staircasePoint_zero (u v : Lattice4) : staircasePoint u v 0 = u := funext fun i => by simp [staircasePoint]
theorem staircasePoint_four (u v : Lattice4) : staircasePoint u v 4 = v := funext fun i => by simp [staircasePoint, i.isLt]
theorem staircasePoint_succ (u v : Lattice4) (s : Fin 4) : staircasePoint u v ((s : ℕ) + 1) = staircasePoint u v s + (v s - u s) • basisVector s := funext fun i => by
  simp only [staircasePoint, Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul]
  open Classical in rcases Decidable.em (i = s) with rfl | h
  · { simp }; · { have hne : (i : ℕ) ≠ s := fun e => h (Fin.ext e); simp only [h, if_false, mul_zero, add_zero, show (i : ℕ) < s.val + 1 ↔ i.val < s.val by omega] }
def stageOffset (k : Fin 4) (ε ε' : ℤ) (s : ℕ) : ℤ := if s ≤ k then ε else ε'
theorem stageOffset_mem (k : Fin 4) (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) (s : ℕ) : stageOffset k ε ε' s = 0 ∨ stageOffset k ε ε' s = 1 := by unfold stageOffset; split_ifs; · { exact h }; · { exact h' }
theorem staircasePoint_add_basisVector (u v : Lattice4) (ε ε' : ℤ) (k : Fin 4) (s : ℕ) : staircasePoint (u + ε • basisVector k) (v + ε' • basisVector k) s = staircasePoint u v s + stageOffset k ε ε' s • basisVector k := funext fun i => by
  simp only [staircasePoint, stageOffset, Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul]
  if h : i = k then ?pos else simp only [h, if_false, mul_zero, add_zero]
  · subst h; simp only [if_true, mul_one, ← not_lt, ite_not]
    split_ifs <;> rfl
variable {E : Type*} [AddCommGroup E] (w : Lattice4 → Fin 4 → E)
theorem staircaseSum_strip (ε ε' : ℤ) (h : ε = 0 ∨ ε = 1) (h' : ε' = 0 ∨ ε' = 1) (k : Fin 4) (u v : Lattice4) : ε • w u k + staircaseSum w (u + ε • basisVector k) (v + ε' • basisVector k) - staircaseSum w u v - ε' • w v k = ∑ s : Fin 4, if s = k then 0 else
        - stageOffset k ε ε' s • lineSum (fun z _ => plaquetteCurl w z s k) (staircasePoint u v s) s (v s - u s) := by
  set S : ℕ → E := fun s => stageOffset k ε ε' s • w (staircasePoint u v s) k with hS
  have A (s : Fin 4) : S s + lineSum w
        (staircasePoint (u + ε • basisVector k) (v + ε' • basisVector k) s) s ((v + ε' • basisVector k) s - (u + ε • basisVector k) s) - lineSum w (staircasePoint u v s) s (v s - u s) - S ((s : ℕ) + 1) = if s = k then 0 else - stageOffset k ε ε' s • lineSum (fun z _ => plaquetteCurl w z s k) (staircasePoint u v s) s (v s - u s) := by
    simp only [hS]; rw [staircasePoint_add_basisVector, staircasePoint_succ]; rcases (open Classical in Decidable.em (s = k)) with rfl | hs
    · have e3 : (v + ε' • basisVector s) s - (u + ε • basisVector s) s = (v s - u s) + ε' - ε := (by simp only [Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul, if_true]; ring); rw [e3]; simpa [stageOffset] using lineSum_segment_ends w (staircasePoint u v s) ε ε' h h' s (v s - u s)
    · have hne : (s : ℕ) ≠ k := fun e => hs (Fin.ext e); rw [(show stageOffset k ε ε' ((s : ℕ) + 1) = stageOffset k ε ε' s by simp only [stageOffset, show s.val + 1 ≤ k.val ↔ s.val ≤ k.val by omega]), if_neg hs]; simp only [Pi.add_apply, Pi.smul_apply, basisVector_apply, smul_eq_mul, if_neg hs, mul_zero, add_zero]; rcases stageOffset_mem k ε ε' h h' s with hc | hc
      · { simp [hc] }; · { simpa only [hc, one_smul, neg_smul] using plaquetteCurl_strip w (staircasePoint u v s) k s (v s - u s) }
  have e0 : S 0 = ε • w u k := (by simp [hS, staircasePoint_zero, stageOffset]); rw [← e0, ← (show S 4 = ε' • w v k by simp [hS, staircasePoint_four, stageOffset, not_le.mpr k.isLt]), ← Finset.sum_congr rfl fun s _ => A s]; have ht := Finset.sum_range_sub' S 4; rw [← Fin.sum_univ_eq_sum_range, Finset.sum_sub_distrib] at ht; simp only [staircaseSum, Finset.sum_sub_distrib, Finset.sum_add_distrib]; rw [sub_eq_iff_eq_add.mp ht]; abel
theorem staircaseSum_latticeDifference (φ : Lattice4 → E) (u v : Lattice4) : staircaseSum (latticeDifference φ) u v = φ v - φ u := by have ht := Finset.sum_range_sub (fun s => φ (staircasePoint u v s)) 4; rw [← Fin.sum_univ_eq_sum_range, staircasePoint_zero, staircasePoint_four] at ht; simpa only [staircaseSum, lineSum_latticeDifference, ← staircasePoint_succ] using ht
end YangMills.Construction.LatticeFractionalIntegration.StaircaseHomotopy  end  namespace YangMills.Construction.CellDistanceSums  open BlockAverages  variable {F : BlockFrame}
theorem sum_comp_le_mul_sum_of_fibres {α β : Type} [DecidableEq β] (P : Finset α) (T : Finset β) (φ : α → β) (f : β → ℝ) (m : ℕ) (hf : ∀ b, 0 ≤ f b) (hφ : ∀ p ∈ P, φ p ∈ T) (hfib : ∀ b ∈ T, (P.filter fun p => φ p = b).card ≤ m) : ∑ p ∈ P, f (φ p) ≤ m * ∑ b ∈ T, f b := by rw [← Finset.sum_fiberwise_of_maps_to' hφ f, Finset.mul_sum]; refine Finset.sum_le_sum fun b hb => ?_; rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hfib b hb)) (hf b)
theorem sum_exp_neg_abs_le {c : ℝ} (hc : 0 < c) (U : Finset ℤ) : ∑ k ∈ U, Real.exp (-c * |(k : ℝ)|) ≤ 2 / (1 - Real.exp (-c)) := by
  let q := Real.exp (-c); obtain ⟨hq, hq1⟩ := (Real.exp_pos _ : 0 < q), (Real.exp_lt_one_iff.2 (neg_neg_of_pos hc) : q < 1); have hs := hasSum_geometric_of_lt_one hq.le hq1; have hz : HasSum (fun k : ℤ => q ^ k.natAbs) ((1 - q)⁻¹ + (1 - q)⁻¹ * q) := by apply HasSum.of_nat_of_neg_add_one; · { simpa using hs }; · { simpa only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast, pow_succ] using hs.mul_right q }
  simp_rw [(fun (k : ℤ) => show Real.exp (-c * |(k : ℝ)|) = q ^ k.natAbs by rw [show |(k : ℝ)| = (k.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs], mul_comm, Real.exp_nat_mul])]; refine (hz.summable.sum_le_tsum _ fun _ _ => by positivity).trans ?_; rw [hz.tsum_eq, ← mul_one_add, ← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (by linarith) (sub_nonneg.2 hq1.le)
noncomputable def expCellCount (del : ℝ) : ℝ := (2 / (1 - Real.exp (-(del / 2)))) ^ 4
theorem expCellCount_pos {del : ℝ} (h : 0 < del) : 0 < expCellCount del := pow_pos (div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (half_pos h))))) 4
theorem sum_exp_coordinateSupDist_le {period : Fin 4 → ℕ} {rate bound : ℝ} (hrate : 0 < rate) (S : Finset (∀ i, ZMod (period i))) (centre : ∀ i, ZMod (period i)) (hline : ∀ U : Finset ℤ, ∑ k ∈ U, Real.exp (-(rate / 4) * |(k : ℝ)|) ≤ bound) : ∑ z ∈ S, Real.exp (-rate * (Finset.univ.sup fun i => ((z i - centre i).valMinAbs).natAbs : ℕ)) ≤ bound ^ 4 := by
  classical
  let offsets (z : ∀ i, ZMod (period i)) : Fin 4 → ℤ := fun i => (z i - centre i).valMinAbs; let distance (z : ∀ i, ZMod (period i)) : ℕ := Finset.univ.sup fun i => (offsets z i).natAbs; have hinj : Set.InjOn offsets (S : Set (∀ i, ZMod (period i))) := (by intro z _ z' _ h; funext i; simpa [offsets, ZMod.coe_valMinAbs] using congrArg (fun v : Fin 4 → ℤ => (v i : ZMod (period i))) h); have hterm (z : ∀ i, ZMod (period i)) : Real.exp (-rate * (distance z : ℝ)) ≤ ∏ i, Real.exp (-(rate / 4) * |(offsets z i : ℝ)|) := by
    rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr; rw [← Finset.mul_sum]
    suffices hsum : ∑ i, |(offsets z i : ℝ)| ≤ 4 * (distance z : ℝ) by nlinarith
    have hb (i : Fin 4) (_ : i ∈ Finset.univ) : |(offsets z i : ℝ)| ≤ (distance z : ℝ) := (by simpa [distance, Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr (Finset.le_sup (f := fun j => (offsets z j).natAbs) (Finset.mem_univ i))); simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hb
  refine LatticeProductSums.sum_le_pow_of_le_coordinate_product (e := offsets) hinj (fun _ k => Real.exp (-(rate / 4) * |(k : ℝ)|)) (fun _ _ => (Real.exp_pos _).le) (fun _ => hline) (fun z _ => hterm z)
theorem sum_exp_cellSupDist_le {del : ℝ} (hdel : 0 < del) (S : Finset F.Cell) (y0 : F.Cell) : ∑ z ∈ S, Real.exp (-(2 * del) * (cellSupDist z y0 : ℝ)) ≤ expCellCount del := by apply sum_exp_coordinateSupDist_le (by positivity : 0 < 2 * del) S y0; simpa only [show 2 * del / 4 = del / 2 by ring] using sum_exp_neg_abs_le (half_pos hdel)
theorem sum_exp_neg_dist_le {ε : ℝ} (hε : 0 < ε) (S : Finset F.Cell) (y : F.Cell) : ∑ z ∈ S, Real.exp (-ε * cellSupDist z y) ≤ expCellCount (ε / 2) := by simpa only [show 2 * (ε / 2) = ε by ring] using sum_exp_cellSupDist_le (half_pos hε) S y
end YangMills.Construction.CellDistanceSums  namespace YangMills.Construction.AbelianSecondOrder  variable {A : Type*} [AddCommGroup A]
def primitive (f : ℤ → A) : ℤ → A
  | Int.ofNat m => ∑ s ∈ Finset.range m, f s
  | Int.negSucc m => - ∑ s ∈ Finset.range (m + 1), f (-(s : ℤ) - 1)
theorem primitive_succ (f : ℤ → A) (a : ℤ) : primitive f (a + 1) = primitive f a + f a := by
  cases a with
  | ofNat m => show primitive f (Int.ofNat (m + 1)) = _; simp [primitive, Finset.sum_range_succ]
  | negSucc m =>
    cases m with
    | zero => rw [(rfl : Int.negSucc 0 + 1 = Int.ofNat 0)]; simp [primitive]
    | succ k => rw [show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega]; simp only [primitive]; rw [Finset.sum_range_succ _ (k + 1), show -((k + 1 : ℕ) : ℤ) - 1 = Int.negSucc (k + 1) by omega]; abel
theorem primitive_zero (f : ℤ → A) : primitive f 0 = 0 := by simp [primitive]
theorem primitive_pred (f : ℤ → A) (t : ℤ) : primitive f (t - 1) = primitive f t - f (t - 1) := by have h := primitive_succ f (t - 1); rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
theorem primitive_telescope (f : ℤ → A) (t : ℤ) : primitive (fun s => f (s + 1) - f s) t = f t - f 0 := by exact LatticeFractionalIntegration.StaircaseHomotopy.eq_of_successive_sub_eq (primitive fun s => f (s+1) - f s) (fun n => f n - f 0) (by simp [primitive_zero]) (fun i => by rw [primitive_succ]; abel) t
end YangMills.Construction.AbelianSecondOrder  noncomputable section  namespace YangMills.Construction.AxialIntegration  open LatticeFractionalIntegration StaircaseHomotopy AbelianSecondOrder
/- Integrate along the axes in increasing order. Subtracting the resulting gradient
leaves just the curl on the coordinate strips crossed by the bond. -/
def stepStart (m : ℤ) (s : ℕ) : ℤ := if 0 ≤ m then (s : ℤ) else -((s : ℤ) + 1)
abbrev segmentSum := @AbelianSecondOrder.primitive ℝ _
theorem segmentSum_telescope (f : ℤ → ℝ) (m : ℤ) : segmentSum (fun j => f (j + 1) - f j) m = f m - f 0 := primitive_telescope f m
theorem segmentSum_const (c : ℝ) (m : ℤ) : segmentSum (fun _ => c) m = (m : ℝ) * c := by cases m <;> simp [segmentSum, primitive, nsmul_eq_mul, Int.cast_negSucc]; ring
theorem segmentSum_sub (g h : ℤ → ℝ) (m : ℤ) : segmentSum (fun j => g j - h j) m = segmentSum g m - segmentSum h m := by cases m <;> simp [segmentSum, primitive, Finset.sum_sub_distrib] <;> abel
theorem abs_segmentSum_le (g : ℤ → ℝ) (m : ℤ) : |segmentSum g m| ≤ ∑ s ∈ Finset.range m.natAbs, |g (stepStart m s)| := by
  cases m with
  | ofNat n => simp only [segmentSum, primitive, stepStart, Int.ofNat_eq_natCast, Int.natAbs_natCast, Int.natCast_nonneg, if_true]; exact Finset.abs_sum_le_sum_abs _ _
  | negSucc n => simp only [segmentSum, primitive, stepStart, if_neg (not_le.mpr (Int.negSucc_lt_zero n)), Int.natAbs_negSucc, abs_neg, sub_eq_add_neg, neg_add]; exact Finset.abs_sum_le_sum_abs _ _
def axisVec (k : Fin 4) (j : ℤ) : Fin 4 → ℤ := Pi.single k j
theorem axisVec_zero (k : Fin 4) : axisVec k 0 = 0 := by simp [axisVec]
theorem axisVec_add (k : Fin 4) (j j' : ℤ) : axisVec k j + axisVec k j' = axisVec k (j + j') := by simp only [axisVec, Pi.single_add]
def leadingCoords (o : Fin 4 → ℤ) (k : ℕ) : Fin 4 → ℤ := fun j => if j.val < k then o j else 0
theorem leadingCoords_succ (o : Fin 4 → ℤ) (k : Fin 4) : leadingCoords o (k.val + 1) = leadingCoords o k.val + axisVec k (o k) := funext fun j => by by_cases h : j = k; · { subst j; simp [leadingCoords, axisVec] }; · { have hne : j.val ≠ k.val := mt Fin.ext h; simp [leadingCoords, axisVec, h, show j.val < k.val + 1 ↔ j.val < k.val by omega] }
theorem leadingCoords_four (o : Fin 4 → ℤ) : leadingCoords o 4 = o := funext fun j => by simp [leadingCoords, j.isLt]
def latticePathSum (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ) : ℝ := ∑ k : Fin 4, segmentSum (fun j => A (leadingCoords o k.val + axisVec k j) k) (o k)
def latticeCurl (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (v : Fin 4 → ℤ) (μ ν : Fin 4) : ℝ := A v μ + A (v + axisVec μ 1) ν - A (v + axisVec ν 1) μ - A v ν
private theorem lineSum_eq_segmentSum (A : Lattice4 → Fin 4 → ℝ) (y : Lattice4) (i : Fin 4) (n : ℤ) : lineSum A y i n = segmentSum (fun j => A (y + axisVec i j) i) n := by
  refine eq_of_successive_sub_eq (lineSum A y i) (segmentSum fun j => A (y + axisVec i j) i) (by rw [lineSum_zero, segmentSum, primitive_zero]) ?_ n; intro t; have e : t • basisVector i = axisVec i t := funext fun j => by simp [basisVector, axisVec, Pi.single_apply]
  unfold segmentSum; rw [lineSum_add_one, primitive_succ, e, add_sub_cancel_left, add_sub_cancel_left]
theorem latticePathSum_eq_staircaseSum (A : Lattice4 → Fin 4 → ℝ) (o : Lattice4) : latticePathSum A o = staircaseSum A 0 o := by simp only [staircaseSum, lineSum_eq_segmentSum, Pi.zero_apply, sub_zero]; rfl
theorem bond_add_latticePathSum_sub (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ) (i : Fin 4) : A o i + latticePathSum A o - latticePathSum A (o + axisVec i 1) = ∑ k : Fin 4, if i < k then
        segmentSum (fun j => latticeCurl A (leadingCoords o k.val + axisVec k j) k i) (o k) else 0 := by
  have h := staircaseSum_strip A 0 1 (Or.inl rfl) (Or.inr rfl) i 0 o; simp only [zero_smul, one_smul, zero_add, add_zero, Pi.zero_apply, sub_zero] at h
  rw [latticePathSum_eq_staircaseSum, latticePathSum_eq_staircaseSum, show axisVec i 1 = basisVector i from rfl, show A o i + staircaseSum A 0 o - staircaseSum A 0 (o + basisVector i) = -(staircaseSum A 0 (o + basisVector i) - staircaseSum A 0 o - A o i) by ring, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_; by_cases hik : i < k
  · { simp only [if_neg (ne_of_gt hik), stageOffset, if_neg (not_le.mpr (show i.val < k.val from hik)), neg_smul, one_smul, neg_neg, if_pos hik, lineSum_eq_segmentSum]; rfl }; · { simp [hik, stageOffset, show k.val ≤ i.val from le_of_not_gt hik] }
def stripSite (o : Fin 4 → ℤ) (k : Fin 4) (s : ℕ) : Fin 4 → ℤ := leadingCoords o k.val + axisVec k (stepStart (o k) s)
theorem abs_stepStart_le (m : ℤ) (s : ℕ) (hs : s < m.natAbs) : |stepStart m s| ≤ |m| := by rw [abs_le, ← Int.natCast_natAbs]; unfold stepStart; split <;> omega
theorem abs_stripSite_le (o : Fin 4 → ℤ) (k : Fin 4) (s : ℕ) (hs : s < (o k).natAbs) (D : ℕ) (hD : ∀ l, |o l| ≤ D) (l : Fin 4) : |stripSite o k s l| ≤ D := by
  unfold stripSite; rcases (open Classical in Decidable.em (l = k)) with rfl | hl
  · simp only [Pi.add_apply, leadingCoords, lt_self_iff_false, if_false, zero_add, axisVec, Pi.single_eq_same]; exact (abs_stepStart_le _ _ hs).trans (hD _)
  · simp only [Pi.add_apply, axisVec, Pi.single_apply, hl, if_false, add_zero, leadingCoords]; split_ifs
    · { exact hD l }; · { simp }
/-- Each of the four coordinate segments visits at most `D` bonds. -/ theorem abs_latticePathSum_le (A : (Fin 4 → ℤ) → Fin 4 → ℝ) (o : Fin 4 → ℤ) {D : ℕ} {M : ℝ} (hM : 0 ≤ M) (ho : ∀ i, (o i).natAbs ≤ D) (hb : ∀ k s, s < (o k).natAbs → |A (stripSite o k s) k| ≤ M) : |latticePathSum A o| ≤ 4 * D * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _k : Fin 4, (D : ℝ) * M) (Finset.sum_le_sum fun k _ => ?_) (by simp; exact le_of_eq (by ring))); exact (abs_segmentSum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun s hs => hb k s (Finset.mem_range.mp hs)).trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ho k) : ((o k).natAbs : ℝ) ≤ D) hM))
end YangMills.Construction.AxialIntegration  end  section  open scoped Quaternion  noncomputable section  namespace YangMills.Construction.ShellFilling  open BlockAverages LatticeFractionalIntegration
def IsWithinSupDist (o : Fin 4 → ℝ) (r : ℝ) (x : LatticeFractionalIntegration.Lattice4) : Prop := ∀ i, |(x i : ℝ) - o i| ≤ r
def IsBeyondSupDist (o : Fin 4 → ℝ) (r : ℝ) (x : LatticeFractionalIntegration.Lattice4) : Prop := ∃ i, r ≤ |(x i : ℝ) - o i|
end YangMills.Construction.ShellFilling  namespace YangMills.Construction.ShellOrthant  open BlockAverages LatticeFractionalIntegration
/-- An axis in `s` has both sides glued. Each other axis still has just the positive side, including half a shell radius of overlap. -/ def orthantLower (l : ℝ) (s : Finset (Fin 4)) (i : Fin 4) : ℝ := if i ∈ s then -(1.9 * l) else -(l / 2)
def IsInShellOrthant (l : ℝ) (s : Finset (Fin 4)) (x : Lattice4) : Prop := (∀ k, orthantLower l s k ≤ x k ∧ (x k : ℝ) ≤ 1.9 * l) ∧ ∃ k, 1.1 * l ≤ |(x k : ℝ)|
end YangMills.Construction.ShellOrthant  end  namespace YangMills.Construction.ShellSlices  open LatticeFractionalIntegration ShellOrthant
def shellSliceOscillationStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ) (σ : Finset (Fin 4)) (i : Fin 4) (τ : ℤ) (Y : Finset Lattice4) (f : Lattice4 → ℍ[ℝ]) (w : Lattice4 → ℝ) (E : ℝ), 100 ≤ l → |(τ : ℝ)| ≤ l / 2 → (∀ x, x ∈ Y ↔ IsInShellOrthant l σ x ∧ x i = τ) → 0 ≤ E → (∀ x, 0 ≤ w x) → (∀ x ∈ Y, ∀ j, x + basisVector j ∈ Y → ‖f (x + basisVector j) - f x‖ ≤ w x) → ∑ x ∈ Y, w x ^ 4 ≤ E ^ 4 → ∀ x ∈ Y, ∀ y ∈ Y, ‖f x - f y‖ ^ 4 ≤ C * l * E ^ 4
end YangMills.Construction.ShellSlices  namespace YangMills.Construction.FlatBoxes  open LatticeFractionalIntegration
noncomputable def boxBetween (lo hi : LatticeFractionalIntegration.Lattice4) : Finset LatticeFractionalIntegration.Lattice4 := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)
theorem mem_boxBetween_iff {lo hi x : Lattice4} : x ∈ boxBetween lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by simp [boxBetween, Fintype.mem_piFinset]
def flatBoxOscillationStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (n : ℕ) (lo hi : LatticeFractionalIntegration.Lattice4) (f : LatticeFractionalIntegration.Lattice4 → ℍ[ℝ]) (w : LatticeFractionalIntegration.Lattice4 → ℝ) (E : ℝ), 2 ≤ n → lo i = hi i → (∀ j, j ≠ i → (n : ℤ) ≤ hi j - lo j + 1 ∧ hi j - lo j + 1 ≤ 8 * n) → 0 ≤ E → (∀ x, 0 ≤ w x) → (∀ x ∈ boxBetween lo hi, ∀ j, x + basisVector j ∈ boxBetween lo hi → ‖f (x + basisVector j) - f x‖ ≤ w x) → ∑ x ∈ boxBetween lo hi, w x ^ 4 ≤ E ^ 4 → ∀ x ∈ boxBetween lo hi, ∀ y ∈ boxBetween lo hi, ‖f x - f y‖ ^ 4 ≤ C * n * E ^ 4
