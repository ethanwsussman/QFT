import YangMills.Lattice.Coordinates.OddRadixDigits
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.BlockAverages
abbrev UnitQuaternion : Type := unitary ℍ[ℝ]
def imaginaryQuaternions : Submodule ℝ ℍ[ℝ] := LinearMap.ker (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1))
instance : SecondCountableTopology UnitQuaternion := TopologicalSpace.Subtype.secondCountableTopology _
instance : FiniteDimensional ℝ imaginaryQuaternions := FiniteDimensional.finiteDimensional_submodule _
instance : CompleteSpace imaginaryQuaternions := FiniteDimensional.complete ℝ imaginaryQuaternions
theorem _root_.YangMills.Construction.UnitQuaternions.mem_unitary_of_normSq_eq_one (q : ℍ[ℝ]) (h : Quaternion.normSq q = 1) : q ∈ unitary ℍ[ℝ] :=
  Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, h]; simp, by rw [Quaternion.self_mul_star, h]; simp⟩
theorem exp_imaginary_mem_unitary (w : imaginaryQuaternions) : NormedSpace.exp (w : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  apply UnitQuaternions.mem_unitary_of_normSq_eq_one
  simp [Quaternion.normSq_eq_norm_mul_self, Quaternion.norm_exp, show (w : ℍ[ℝ]).re = 0 from w.2]
def expUnit (w : imaginaryQuaternions) : UnitQuaternion := ⟨NormedSpace.exp (w : ℍ[ℝ]), exp_imaginary_mem_unitary w⟩
theorem expUnit_at_zero : expUnit (0 : imaginaryQuaternions) = 1 := Subtype.ext (by simp [expUnit])
theorem expUnit_of_commuting_add {a b : imaginaryQuaternions} (h : Commute (a : ℍ[ℝ]) (b : ℍ[ℝ])) :
    expUnit (a + b) = expUnit a * expUnit b := by
  letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  exact Subtype.ext (NormedSpace.exp_add_of_commute h)

theorem expUnit_line_add (w : imaginaryQuaternions) (s t : ℝ) :
    expUnit ((s + t) • w) = expUnit (s • w) * expUnit (t • w) := by
  rw [add_smul]; exact expUnit_of_commuting_add (((Commute.refl (w : ℍ[ℝ])).smul_left s).smul_right t)

theorem expUnit_line_neg (w : imaginaryQuaternions) : expUnit (-w) = (expUnit w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← neg_one_smul ℝ w]
  simpa only [one_smul, neg_add_cancel, zero_smul, expUnit_at_zero] using (expUnit_line_add w (-1) 1).symm

theorem expUnit_conjugation {g : UnitQuaternion} {w w' : imaginaryQuaternions} (h : (w' : ℍ[ℝ]) =
    (g : ℍ[ℝ]) * (w : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])) : expUnit w' = g * expUnit w * g⁻¹ := by
  apply Subtype.ext
  change NormedSpace.exp (w' : ℍ[ℝ]) = (g : ℍ[ℝ]) * NormedSpace.exp (w : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])
  rw [h]; letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  exact NormedSpace.exp_units_conj (Unitary.toUnits g) (w : ℍ[ℝ])

structure BlockFrame where
  blockSide : ℕ
  depth : ℕ
  extent : Fin 4 → ℕ
variable (F : BlockFrame)
abbrev BlockFrame.top : ℕ := F.depth + 1
def BlockFrame.period (j : ℕ) (i : Fin 4) : ℕ := F.extent i * F.blockSide ^ (F.top - j)
abbrev BlockFrame.Site (j : ℕ) : Type := (i : Fin 4) → ZMod (F.period j i)
abbrev BlockFrame.Cell : Type := F.Site F.top
theorem BlockFrame.extent_ge_of_constant {n m : ℕ} (h : ∀ i, F.extent i = n) (hm : m ≤ n) (i : Fin 4) :
    m ≤ F.extent i := (h i).symm ▸ hm

theorem BlockFrame.extent_ge_of_lower {n m : ℕ} (h : ∀ i, n ≤ F.extent i) (hm : m ≤ n) (i : Fin 4) :
    m ≤ F.extent i := hm.trans (h i)

theorem BlockFrame.top_sub_depth : F.top - F.depth = 1 := by simp [BlockFrame.top]

theorem BlockFrame.lt_depth_iff {j : ℕ} : j < F.depth ↔ j + 1 < F.top := Nat.succ_lt_succ_iff.symm

theorem BlockFrame.depth_le_top : F.depth ≤ F.top := Nat.le_succ _
theorem BlockFrame.top_period_eq_extent (i : Fin 4) : F.period F.top i = F.extent i := by simp [BlockFrame.period]
theorem BlockFrame.depth_period_eq_extent_mul_side (i : Fin 4) :
    F.period F.depth i = F.extent i * F.blockSide := by simp [BlockFrame.period, BlockFrame.top]
theorem BlockFrame.neZero_top_period {i : Fin 4} (h : F.extent i ≠ 0) : NeZero (F.period F.top i) :=
  ⟨by simpa only [F.top_period_eq_extent] using h⟩
theorem BlockFrame.finite_site_of_neZero_period {j : ℕ} (h : ∀ i, NeZero (F.period j i)) : Finite (F.Site j) := by
  letI : ∀ i, NeZero (F.period j i) := h; exact Pi.finite
theorem BlockFrame.finite_cell_of_extent_ne_zero (h : ∀ i, F.extent i ≠ 0) : Finite F.Cell :=
  F.finite_site_of_neZero_period (j := F.top) fun i => F.neZero_top_period (h i)
theorem BlockFrame.period_pos_of_pos (hL : 0 < F.blockSide) {i : Fin 4} (hi : 0 < F.extent i) (j : ℕ) :
    0 < F.period j i := Nat.mul_pos hi (pow_pos hL _)
def BlockFrame.siteFintypeOfPos (hL : 0 < F.blockSide) (hs : ∀ i, 0 < F.extent i) (j : ℕ) : Fintype (F.Site j) :=
  haveI : ∀ i, NeZero (F.period j i) := fun i => ⟨(F.period_pos_of_pos hL (hs i) j).ne'⟩
  inferInstance
abbrev BlockFrame.GaugeField (j : ℕ) : Type := F.Site j → Fin 4 → UnitQuaternion
variable {F}
def siteOfCoords (j : ℕ) (z : Fin 4 → ℤ) : F.Site j := fun i => (z i : ZMod (F.period j i))
def siteCoords {j : ℕ} (x : F.Site j) : Fin 4 → ℤ := fun i => ZMod.cast (x i)
def unitStep (j : ℕ) (i : Fin 4) : F.Site j := siteOfCoords j (Pi.single i 1)
abbrev PathStep : Type := Fin 4 × Bool
def stepDisplacement (j : ℕ) (st : PathStep) : F.Site j :=
  if st.2 then unitStep j st.1 else - unitStep j st.1
def linkValue {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (st : PathStep) : UnitQuaternion :=
  if st.2 then X x st.1 else (X (x - unitStep j st.1) st.1)⁻¹
def pathHolonomy {j : ℕ} (X : F.GaugeField j) : F.Site j → List PathStep → UnitQuaternion
  | _, [] => 1
  | x, st :: r => linkValue X x st * pathHolonomy X (x + stepDisplacement j st) r
theorem pathHolonomy_continuous_of_links {A : Type*} [TopologicalSpace A] {j : ℕ}
    (W : A → F.GaugeField j) (hW : ∀ x i, Continuous fun a => W a x i) (l : List PathStep) (x : F.Site j) :
    Continuous fun a => pathHolonomy (W a) x l := by
  induction l generalizing x with
  | nil => exact continuous_const
  | cons st r ih =>
    simp only [pathHolonomy, linkValue]; refine Continuous.mul ?_ (ih _)
    by_cases h : st.2 = true
    · simpa only [if_pos h] using hW x st.1
    · simpa only [if_neg h] using! (hW (x - unitStep j st.1) st.1).inv
def plaquetteHolonomy {j : ℕ} (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) : UnitQuaternion :=
  pathHolonomy X p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
theorem plaquetteHolonomy_eq_four_edges {j : ℕ} (X : F.GaugeField j) (x : F.Site j) (μ ν : Fin 4) :
    plaquetteHolonomy X (x, μ, ν) = X x μ * X (x + unitStep j μ) ν * (X (x + unitStep j ν) μ)⁻¹ * (X x ν)⁻¹ := by
  have h₃ : x + unitStep j μ + unitStep j ν - unitStep j μ = x + unitStep j ν := by abel
  have h₄ : x + unitStep j μ + unitStep j ν + -unitStep j μ - unitStep j ν = x := by abel
  simp only [plaquetteHolonomy, pathHolonomy, linkValue, stepDisplacement, if_true, Bool.false_eq_true, if_false,
    h₃, h₄, mul_one, mul_assoc]
def centredCube (M : ℕ) : Finset (Fin 4 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(((M : ℤ) - 1) / 2)) (((M : ℤ) - 1) / 2)

theorem centredCube_mem_abs {M : ℕ} {x : Fin 4 → ℤ} : x ∈ centredCube M ↔ ∀ i, |x i| ≤ ((M : ℤ) - 1) / 2 := by
  simp only [centredCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem centredCube_neg_mem {M : ℕ} {x : Fin 4 → ℤ} (hx : x ∈ centredCube M) : -x ∈ centredCube M := by
  simpa only [centredCube_mem_abs, Pi.neg_apply, abs_neg] using hx

theorem sum_centredCube_congr_neg {E : Type*} [AddCommMonoid E] (M : ℕ)
    {f g : (Fin 4 → ℤ) → E} (h : ∀ x ∈ centredCube M, f x = g (-x)) : ∑ x ∈ centredCube M, f x =
    ∑ x ∈ centredCube M, g x := Finset.sum_nbij' Neg.neg Neg.neg (fun _ hx => centredCube_neg_mem hx)
    (fun _ hx => centredCube_neg_mem hx) (fun x _ => neg_neg x) (fun x _ => neg_neg x) h


theorem sum_centredCube_eq_zero_of_odd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ) (f : (Fin 4 → ℤ) → E) (h : ∀ x, f (-x) = -f x) : ∑ x ∈ centredCube M, f x = 0 := by
  letI := HasUniqueDiv.of_isTorsionFree ℝ E
  simpa only [Finset.sum_neg_distrib, neg_eq_self] using
    sum_centredCube_congr_neg M (f := fun x => -f x) (g := f) (fun x _ => (h x).symm)

theorem centredCube_halfWidth {M : ℕ} (r : ℕ) (hr : M = 2 * r + 1) : ((M : ℤ) - 1) / 2 = r := by
  subst M; push_cast; omega

theorem centredCube_mem_of_side_eq {M r : ℕ} (hr : M = 2 * r + 1) {x : Fin 4 → ℤ} :
    x ∈ centredCube M ↔ ∀ i, |x i| ≤ r := by rw [centredCube_mem_abs, centredCube_halfWidth r hr]

theorem centredCube_card_of_odd {L : ℕ} (hL : Odd L) : (centredCube L).card = L ^ 4 := by
  obtain ⟨m, rfl⟩ := hL; have hk := BlockAverages.centredCube_halfWidth m rfl
  have h2 : (((m : ℤ) + 1 - -(m : ℤ))).toNat = 2 * m + 1 := by omega
  simp only [centredCube, hk, Fintype.card_piFinset, Int.card_Icc, h2]; simp

theorem centredCube_origin {M : ℕ} (hM : 0 < M) : (0 : Fin 4 → ℤ) ∈ centredCube M := by
  refine centredCube_mem_abs.2 fun i => ?_; simp only [Pi.zero_apply, abs_zero]; omega

theorem centredCube_join_digits {A B : ℕ} (hA : 0 < A) {q r : Fin 4 → ℤ}
    (hq : q ∈ centredCube B) (hr : r ∈ centredCube A) : (fun i => (A : ℤ) * q i + r i) ∈ centredCube (A * B) := by
  refine centredCube_mem_abs.2 fun i => ?_
  have hq' := centredCube_mem_abs.1 hq i; have hr' := centredCube_mem_abs.1 hr i
  have e := OddRadixDigits.combine (by exact_mod_cast hA : 0 < (A : ℤ))
    (by omega : 2 * |q i| ≤ (B : ℤ) - 1) (by omega : 2 * |r i| ≤ (A : ℤ) - 1)
  rw [mul_comm (B : ℤ) (A : ℤ)] at e
  change |(A : ℤ) * q i + r i| ≤ (((A * B : ℕ) : ℤ) - 1) / 2; push_cast; omega

theorem centredCube_scale_pow {L m : ℕ} (hL : 0 < L) (k : ℕ) {a : Fin 4 → ℤ}
    (ha : a ∈ centredCube (L ^ m)) : (fun i => (L : ℤ) ^ k * a i) ∈ centredCube (L ^ (k + m)) := by
  have hscale : 0 < L ^ k := pow_pos hL _
  simpa only [Nat.cast_pow, Pi.zero_apply, add_zero, pow_add] using
    centredCube_join_digits hscale ha (centredCube_origin hscale)
theorem centredCube_exists_digits {A B : ℕ} (hA : Odd A) (hB : Odd B) {x : Fin 4 → ℤ} (hx : x ∈ centredCube (A * B)) :
    ∃ q ∈ centredCube B, ∃ r ∈ centredCube A, x = fun i => (A : ℤ) * q i + r i := by
  choose q r he hq hr using fun i => OddRadixDigits.split_abs hA hB (centredCube_mem_abs.1 hx i)
  exact ⟨q, centredCube_mem_abs.2 hq, r, centredCube_mem_abs.2 hr, funext he⟩

theorem centredCube_exists_remainder {A : ℕ} (hA : Odd A) (x : Fin 4 → ℤ) :
    ∃ q r : Fin 4 → ℤ, r ∈ centredCube A ∧ ∀ i, x i = (A : ℤ) * q i + r i := by
  choose q r he hr using fun i => OddRadixDigits.divide hA (x i)
  exact ⟨q, r, centredCube_mem_abs.2 (fun i => by have := hr i; omega), he⟩

theorem centredCube_sum_digits {E : Type*} [AddCommMonoid E] {A B : ℕ} (hA : Odd A) (hB : Odd B)
    (f : (Fin 4 → ℤ) → E) : ∑ x ∈ centredCube (A * B), f x =
      ∑ q ∈ centredCube B, ∑ r ∈ centredCube A, f (fun i => (A : ℤ) * q i + r i) := by
  rw [← Finset.sum_product']; symm; have hpos : 0 < (A : ℤ) := by exact_mod_cast hA.pos
  refine Finset.sum_nbij (fun p => fun i => (A : ℤ) * p.1 i + p.2 i) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨q, r⟩ hp; obtain ⟨hq, hr⟩ := Finset.mem_product.1 hp
    exact centredCube_join_digits hA.pos hq hr
  · rintro ⟨q, r⟩ hp ⟨q', r'⟩ hp' he
    have hq : q = q' := funext fun i => by
      have hr := centredCube_mem_abs.1 (Finset.mem_product.1 hp).2 i
      have hr' := centredCube_mem_abs.1 (Finset.mem_product.1 hp').2 i
      change |r i| ≤ _ at hr; change |r' i| ≤ _ at hr'
      exact OddRadixDigits.uniqueQuotient hpos (by omega : 2 * |r i| ≤ (A : ℤ) - 1)
        (by omega : 2 * |r' i| ≤ (A : ℤ) - 1) (congrFun he i)
    subst q'; exact Prod.ext rfl (funext fun i => add_left_cancel (congrFun he i))
  · intro x hx; obtain ⟨q, hq, r, hr, he⟩ := centredCube_exists_digits hA hB hx
    exact ⟨(q, r), Finset.mem_product.2 ⟨hq, hr⟩, he.symm⟩
def cellCentre (j : ℕ) (z : F.Cell) : F.Site j :=
  siteOfCoords j fun i => (F.blockSide : ℤ) ^ (F.top - j) * siteCoords z i
def refineSite {j : ℕ} (y : F.Site (j + 1)) : F.Site j := siteOfCoords j fun i => (F.blockSide : ℤ) * siteCoords y i
def enclosingCell {j : ℕ} (x : F.Site j) : F.Cell := siteOfCoords F.top fun i =>
    (siteCoords x i + ((F.blockSide : ℤ) ^ (F.top - j) - 1) / 2) / (F.blockSide : ℤ) ^ (F.top - j)
def cellSupDist (y z : F.Cell) : ℕ := Finset.univ.sup fun i => ((y i - z i).valMinAbs).natAbs
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_self (z : F.Cell) : cellSupDist z z = 0 := by simp [cellSupDist]
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_comm (y z : F.Cell) : cellSupDist y z = cellSupDist z y := by
  unfold cellSupDist; congr 1
  funext i; rw [← neg_sub (z i) (y i), ZMod.natAbs_valMinAbs_neg]
theorem _root_.YangMills.Construction.BlockLines.cellSupDist_le_add (x y z : F.Cell) :
    cellSupDist x z ≤ cellSupDist x y + cellSupDist y z := Finset.sup_le fun i hi => by
  have h := ZMod.natAbs_valMinAbs_add_le (x i - y i) (y i - z i); rw [sub_add_sub_cancel] at h
  exact (h.trans (Int.natAbs_add_le _ _)).trans (Nat.add_le_add
    (Finset.le_sup (f := fun j => (x j - y j).valMinAbs.natAbs) hi)
    (Finset.le_sup (f := fun j => (y j - z j).valMinAbs.natAbs) hi))
def sitesOfCells (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j) :=
  S.biUnion fun z => (centredCube (F.blockSide ^ (F.top - j))).image fun h => cellCentre j z + siteOfCoords j h
def innerBonds (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4) :=
  (sitesOfCells S j ×ˢ Finset.univ).filter fun b => b.1 + unitStep j b.2 ∈ sitesOfCells S j
def plaquetteCorners {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) : Finset (F.Site j) :=
  {p.1, p.1 + unitStep j p.2.1, p.1 + unitStep j p.2.2, p.1 + unitStep j p.2.1 + unitStep j p.2.2}
theorem unitStep_apply_atLevel (j : ℕ) (μ i : Fin 4) : (unitStep (F := F) j μ) i = if i = μ then 1 else 0 := by
  simp [unitStep, siteOfCoords, Pi.single_apply, Int.cast_ite]

theorem sum_plaquetteCorners_of_nonzero_axes {M : Type*} [AddCommMonoid M] {j : ℕ}
    (x : F.Site j) {μ ν : Fin 4} (hμν : μ ≠ ν) (h1 : (1 : ZMod (F.period j μ)) ≠ 0)
    (h2 : (1 : ZMod (F.period j ν)) ≠ 0) (f : F.Site j → M) : ∑ z ∈ plaquetteCorners (x, μ, ν), f z =
    f x + f (x + unitStep j μ) + f (x + unitStep j ν) + f (x + unitStep j μ + unitStep j ν) := by
  have a0 : unitStep (F := F) j μ ≠ 0 := fun h => h1 (by simpa [unitStep_apply_atLevel] using congrFun h μ)
  have b0 : unitStep (F := F) j ν ≠ 0 := fun h => h2 (by simpa [unitStep_apply_atLevel] using congrFun h ν)
  have ab0 : unitStep (F := F) j μ + unitStep j ν ≠ 0 := fun h => h1 (by
    simpa [unitStep_apply_atLevel, hμν] using congrFun h μ)
  have ab : unitStep (F := F) j μ ≠ unitStep j ν := fun h => h1 (by
    simpa [unitStep_apply_atLevel, hμν] using congrFun h μ)
  simp only [plaquetteCorners]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ac_rfl
  · rw [add_right_comm]; simp [a0]
  · simp [add_left_cancel_iff, ab, b0]
  · simp [add_assoc, a0, b0, ab0]

theorem card_plaquetteCorners_of_nonzero_axes {j : ℕ} (x : F.Site j) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (h1 : (1 : ZMod (F.period j μ)) ≠ 0) (h2 : (1 : ZMod (F.period j ν)) ≠ 0) :
    (plaquetteCorners (x, μ, ν)).card = 4 := by
  simpa using sum_plaquetteCorners_of_nonzero_axes x hμν h1 h2 (fun _ => (1 : ℕ))

def innerPlaquettes (S : Finset F.Cell) (j : ℕ) : Finset (F.Site j × Fin 4 × Fin 4) :=
  (sitesOfCells S j ×ˢ Finset.univ ×ˢ Finset.univ).filter fun p => p.2.1 < p.2.2 ∧ plaquetteCorners p ⊆ sitesOfCells S j
def axisPath (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : List PathStep :=
  (List.finRange 4).flatMap fun k => List.replicate (h (π k)).natAbs (π k, decide (0 ≤ h (π k)))
def reversePath (l : List PathStep) : List PathStep := (l.reverse).map fun st => (st.1, !st.2)
def bondContour (L : ℕ) (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (i : Fin 4) : List PathStep :=
  axisPath h π ++ List.replicate L (i, true) ++ reversePath (axisPath h π)
def contourAverage {j : ℕ} (X : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  (1 / (24 * (F.blockSide : ℝ) ^ 4)) • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4),
    ((pathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) : UnitQuaternion) : ℍ[ℝ])
def blockFit {j : ℕ} (X : F.GaugeField j) (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) : ℝ :=
  ‖contourAverage X c‖ - (contourAverage X c * ((X' c.1 c.2)⁻¹ : UnitQuaternion)).re
def wilsonAction (S : Finset F.Cell) (U : F.GaugeField 0) : ℝ :=
  ∑ p ∈ innerPlaquettes S 0, (1 - ((plaquetteHolonomy U p : UnitQuaternion) : ℍ[ℝ]).re)
def minimalAction (a : ℝ) (S : Finset F.Cell) : (j : ℕ) → F.GaugeField j → ℝ
  | 0, U => wilsonAction S U
  | j + 1, V => ⨅ W : F.GaugeField j,
      (minimalAction a S j W + a * ∑ c ∈ innerBonds S (j + 1), blockFit W V c)
def blockEnergy (a : ℝ) (S : Finset F.Cell) (t : ℕ) (W : F.GaugeField t) (V : F.GaugeField (t + 1)) : ℝ :=
  minimalAction a S t W + a * ∑ c ∈ innerBonds S (t + 1), blockFit W V c
theorem _root_.YangMills.Construction.TorusFields.continuous_expUnit : Continuous expUnit := by
  apply Continuous.subtype_mk
  suffices hexp : Continuous (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) from hexp.comp continuous_subtype_val
  · exact (show AnalyticOnNhd ℝ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) Set.univ from
      fun x _ => NormedSpace.exp_analytic x).continuous

end YangMills.Construction.BlockAverages
end
