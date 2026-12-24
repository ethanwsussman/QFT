import YangMills.Minimizers.ActionsNearTheFlatField
import Mathlib.Analysis.Analytic.Constructions
import YangMills.Minimizers.Chains.LinesOfTheBlocksOfABond
noncomputable section
open scoped Quaternion
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction
open BlockAverages
variable {j : ℕ}
def ComplexContours.crossedBond (x : F.Site j) (st : PathStep) : F.Site j := if st.2 then x else x - unitStep j st.1
namespace ComplexRemainders
open ComplexContours
def PathBondsSatisfy (Q : F.Site j → Fin 4 → Prop) : F.Site j → List PathStep → Prop
  | _, [] => True
  | x, st :: r => Q (crossedBond x st) st.1 ∧ PathBondsSatisfy Q (x + BlockAverages.stepDisplacement j st) r
end ComplexRemainders
end YangMills.Construction
namespace YangMills.Construction.BlockAverages
open LatticePaths LatticeFractionalIntegration
def ChartIsRegular {F : BlockFrame} (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) : Prop :=
  ∀ j, j < F.top → (∀ y ∈ sitesOfCells S (j + 1), relativePathAverage (chartField R U j) (R j) y ≠ 0) ∧
    ∀ c ∈ innerBonds S (j + 1), gaugedContourAverage (chartField R U j) (balancingGauge (chartField R U j) (R j)) c ≠ 0
namespace ChartOverTop
theorem coe_mul_sub_mul_le (a a' b b' : UnitQuaternion) : ‖((a * b : UnitQuaternion) : ℍ[ℝ]) -
    ((a' * b' : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖(a : ℍ[ℝ]) - a'‖ + ‖(b : ℍ[ℝ]) - b'‖ := by
  simp only [Submonoid.coe_mul]; refine (norm_sub_le_norm_sub_add_norm_sub _ ((a' : ℍ[ℝ]) * b) _).trans_eq ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, mul_one, one_mul]
theorem pathHolonomy_one {j : ℕ} (l : List PathStep) (x : F.Site j) :
    pathHolonomy (fun _ _ => (1 : UnitQuaternion) : F.GaugeField j) x l = 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons st r ih => simp [pathHolonomy, linkValue, ih]
end ChartOverTop
namespace ChartCoordinates
theorem framedPathHolonomy_comparison {G : BlockFrame} {j k : ℕ} (site : Lattice4 → F.Site j) (refSite : Lattice4 → G.Site k)
    (hsite : ∀ a st, site (a + FlatPairing.stepDisplacement st) = site a + stepDisplacement j st)
    (href : ∀ a st, refSite (a + FlatPairing.stepDisplacement st) = refSite a + stepDisplacement k st)
    (f : Lattice4 → UnitQuaternion) (X : F.GaugeField j) (R : G.GaugeField k) {good : Lattice4 → Prop} {ε : ℝ}
    (hlink : ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) →
      ‖(((f a)⁻¹ * linkValue X (site a) st * f (a + FlatPairing.stepDisplacement st) : UnitQuaternion) : ℍ[ℝ]) -
        (linkValue R (refSite a) st : ℍ[ℝ])‖ ≤ ε)
    {a : Lattice4} {l : List PathStep} (hp : AllAlong good a l) :
    ‖(((f a)⁻¹ * pathHolonomy X (site a) l * f (endpoint a l) : UnitQuaternion) : ℍ[ℝ]) -
      (pathHolonomy R (refSite a) l : ℍ[ℝ])‖ ≤ l.length * ε := by
  induction l generalizing a with
  | nil => simp [pathHolonomy, endpoint]
  | cons st r ih =>
    let a' := a + FlatPairing.stepDisplacement st
    have hX : (f a)⁻¹ * pathHolonomy X (site a) (st :: r) * f (endpoint a (st :: r)) =
        ((f a)⁻¹ * linkValue X (site a) st * f a') * ((f a')⁻¹ * pathHolonomy X (site a') r * f (endpoint a' r)) := by
      simp only [pathHolonomy, endpoint, a', hsite, mul_assoc, mul_inv_cancel_left]
    rw [hX]; simp only [pathHolonomy, ← href a st]; refine (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans ?_
    calc _ ≤ ε + r.length * ε := add_le_add (hlink _ _ hp.1 (allAlong_head hp.2)) (ih hp.2)
         _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
theorem framedPathHolonomy_sub_one {j : ℕ} (site : Lattice4 → F.Site j)
    (hsite : ∀ a st, site (a + FlatPairing.stepDisplacement st) = site a + stepDisplacement j st)
    (f : Lattice4 → UnitQuaternion) (X : F.GaugeField j) {good : Lattice4 → Prop} {ε : ℝ}
    (hlink : ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) →
      ‖(((f a)⁻¹ * linkValue X (site a) st * f (a + FlatPairing.stepDisplacement st) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    {a : Lattice4} {l : List PathStep} (hp : AllAlong good a l) :
    ‖(((f a)⁻¹ * pathHolonomy X (site a) l * f (endpoint a l) : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ l.length * ε := by
  simpa only [ChartOverTop.pathHolonomy_one, Submonoid.coe_one] using
    framedPathHolonomy_comparison site site hsite hsite f X (fun _ _ => 1)
      (fun a st ha hb => by simpa [linkValue] using hlink a st ha hb) hp
theorem pathHolonomy_comparison_of_offset_edges {F' : BlockFrame} {j k : ℕ} (X : F.GaugeField j)
    (X' : F'.GaugeField k) (a : F.Site j) (b : F'.Site k) {P : Lattice4 → Prop} {ε : ℝ} (h : ∀ v i, P v →
    P (v + basisVector i) → ‖(X (a + siteOfCoords j v) i : ℍ[ℝ]) - (X' (b + siteOfCoords k v) i : ℍ[ℝ])‖ ≤ ε) :
    ∀ (l : List PathStep) (v : Lattice4), AllAlong P v l → ‖(pathHolonomy X (a + siteOfCoords j v) l : ℍ[ℝ]) -
    (pathHolonomy X' (b + siteOfCoords k v) l : ℍ[ℝ])‖ ≤ l.length * ε := by
  have back {G : BlockFrame} {n : ℕ} (c : G.Site n) (v : Lattice4) (i : Fin 4) :
      c + siteOfCoords n v - unitStep n i = c + siteOfCoords n (v - basisVector i) := by
    rw [siteOfCoords_sub, unitStep_eq, add_sub_assoc]
  intro l v hp
  have cmp := framedPathHolonomy_comparison (F := F) (G := F') (j := j) (k := k) (good := P) (ε := ε)
    (fun u => a + siteOfCoords j u) (fun u => b + siteOfCoords k u)
    (fun u st => by rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc])
    (fun u st => by rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc])
    (fun _ => 1) X X'
  simp only [inv_one, one_mul, mul_one] at cmp; refine cmp ?_ hp; rintro w ⟨i, d⟩ hw hn
  cases d with
  | false =>
    have hm : P (w - basisVector i) := by simpa [FlatPairing.stepDisplacement, sub_eq_add_neg] using hn
    simp only [linkValue, Bool.false_eq_true, if_false, back a, back b]
    rw [coe_unitQuaternion_inv, coe_unitQuaternion_inv, ← star_sub, norm_star]
    exact h _ i hm (by simpa using hw)
  | true =>
    simp only [linkValue, if_true]; exact h _ i hw (by simpa [FlatPairing.stepDisplacement] using hn)
theorem pathHolonomy_congr_of_offset_edges {F' : BlockFrame} {j k : ℕ}
    (X : F.GaugeField j) (X' : F'.GaugeField k) (a : F.Site j) (b : F'.Site k) {P : Lattice4 → Prop}
    (h : ∀ v i, P v → P (v + basisVector i) → X (a + siteOfCoords j v) i = X' (b + siteOfCoords k v) i) :
    ∀ (l : List PathStep) (v : Lattice4), AllAlong P v l →
      pathHolonomy X (a + siteOfCoords j v) l = pathHolonomy X' (b + siteOfCoords k v) l := fun l v hp => by
  apply Subtype.ext
  simpa only [mul_zero, norm_le_zero_iff, sub_eq_zero] using
    pathHolonomy_comparison_of_offset_edges X X' a b (ε := 0)
      (fun w i hw hn => by simp [h w i hw hn]) l v hp
theorem pathHolonomy_congr {j : ℕ} {D : Set (F.Site j)} {X X' : F.GaugeField j}
    (h : ∀ x i, x ∈ D → x + unitStep j i ∈ D → X x i = X' x i)
    (x0 : F.Site j) : ∀ (l : List PathStep) (v : Lattice4), AllAlong (fun v => x0 + siteOfCoords j v ∈ D) v l →
      pathHolonomy X (x0 + siteOfCoords j v) l = pathHolonomy X' (x0 + siteOfCoords j v) l := by
  apply pathHolonomy_congr_of_offset_edges X X' x0 x0; intro v i hv hw
  apply h _ i hv; simpa only [siteOfCoords_add, ← add_assoc, unitStep_eq] using hw
section Reads
variable {S : Finset F.Cell}
def GaugeAgreeOnBonds (S : Finset F.Cell) (j : ℕ) (X X' : F.GaugeField j) : Prop :=
  ∀ x i, x ∈ sitesOfCells S j → x + unitStep j i ∈ sitesOfCells S j → X x i = X' x i
theorem allAlong_axisPath {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {y : F.Site (j + 1)}
    (hy : y ∈ sitesOfCells S (j + 1)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    AllAlong (fun v => refineSite y + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 (axisPath h π) :=
  allAlong_mono (fun _ hv => LocalQuarticNorms.refineSite_add_mem_sitesOfCells hodd hj hy hv)
    (LatticePaths.allAlong_axisPath_in_centredCube hh π)
theorem allAlong_bondContour {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {c : F.Site (j + 1) × Fin 4}
    (hc : c ∈ innerBonds S (j + 1)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    AllAlong (fun v => refineSite c.1 + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0
      (bondContour F.blockSide h π c.2) :=
  allAlong_mono (BlockLines.refineSite_add_mem_of_mem_twoBlockHull hj hodd c.1 c.2
    (innerBonds_ends hc).1 (innerBonds_ends hc).2)
    (bondContour_spec π c.2 hodd.pos hh).1
theorem add_siteOfCoords_zero {j : ℕ} (x : F.Site j) : x + siteOfCoords j (0 : Lattice4) = x := by
  rw [siteOfCoords_zero, add_zero]
theorem gaugeAgree_self (S : Finset F.Cell) {j : ℕ} (R : F.GaugeField j) : GaugeAgreeOnBonds S j R R :=
  fun _ _ _ _ => rfl

private theorem GaugeAgreeOnBonds.holonomy {j : ℕ} {X X' : F.GaugeField j} (h : GaugeAgreeOnBonds S j X X')
    (x : F.Site j) {l : List PathStep}
    (hp : AllAlong (fun v => x + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 l) :
    pathHolonomy X x l = pathHolonomy X' x l := by
  simpa only [add_siteOfCoords_zero] using
    pathHolonomy_congr (D := (sitesOfCells S j : Set (F.Site j))) (X := X) (X' := X') h x l 0 hp
theorem relativePathAverage_congr {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X X' : F.GaugeField j}
    {R R' : F.GaugeField j} (hr : GaugeAgreeOnBonds S j R R') (h : GaugeAgreeOnBonds S j X X') {y : F.Site (j + 1)}
    (hy : y ∈ sitesOfCells S (j + 1)) : relativePathAverage X R y = relativePathAverage X' R' y := by
  unfold relativePathAverage
  apply congrArg ((1 / (24 * (F.blockSide : ℝ) ^ 4)) • · : ℍ[ℝ] → ℍ[ℝ])
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun π _ => ?_
  have hp := allAlong_axisPath hodd hj hy ha π; rw [h.holonomy (refineSite y) hp, hr.holonomy (refineSite y) hp]
theorem balancingGauge_congr {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X X' : F.GaugeField j}
    {R R' : F.GaugeField j} (hr : GaugeAgreeOnBonds S j R R') (h : GaugeAgreeOnBonds S j X X')
    {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells S (j + 1)) : balancingGauge X R y = balancingGauge X' R' y := by
  simp only [balancingGauge, relativePathAverage_congr hodd hj hr h hy]
theorem contourAverage_congr {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X X' : F.GaugeField j}
    (h : GaugeAgreeOnBonds S j X X') {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) :
    contourAverage X c = contourAverage X' c := by
  unfold contourAverage; congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun π _ => ?_
  rw [h.holonomy (refineSite c.1) (allAlong_bondContour hodd hj hc ha π)]
theorem gaugedContourAverage_congr {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X X' : F.GaugeField j}
    {R R' : F.GaugeField j} (hr : GaugeAgreeOnBonds S j R R') (h : GaugeAgreeOnBonds S j X X')
    {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) :
    gaugedContourAverage X (balancingGauge X R) c = gaugedContourAverage X' (balancingGauge X' R') c := by
  unfold gaugedContourAverage
  rw [contourAverage_congr hodd hj h hc, balancingGauge_congr hodd hj hr h (innerBonds_ends hc).1,
    balancingGauge_congr hodd hj hr h (innerBonds_ends hc).2]
theorem chartField_congr (hodd : Odd F.blockSide) {R R' : F.FieldChain} {U U' : ChainChart F}
    (hr : ∀ j, j < F.top → GaugeAgreeOnBonds S j (R j) (R' j)) (h : ChartEqOnBonds S U U') : ∀ j, j < F.top →
    GaugeAgreeOnBonds S j (chartField R U j) (chartField R' U' j) := fun j => by
  induction j with
  | zero =>
    intro hj x i hx hx'
    simp only [chartField]; rw [h.1 (x, i) (mem_innerBonds hx hx'), hr 0 hj x i hx hx']
  | succ j ih =>
    intro hj x i hx hx'; have hb := mem_innerBonds hx hx'
    have hj' : j < F.top := by omega
    simp only [chartField, referenceDefect]
    rw [h.2 j hj (x, i) hb, hr (j + 1) hj x i hx hx', contourAverage_congr hodd hj' (hr j hj') hb,
      gaugedContourAverage_congr hodd hj' (hr j hj') (ih hj') hb]
/-- A plaquette visits just the four corners, then returns to its origin. -/
theorem allAlong_plaquette_iff {P : Lattice4 → Prop} {μ ν : Fin 4} : AllAlong P 0 [(μ, true), (ν, true),
    (μ, false), (ν, false)] ↔ P 0 ∧ P (basisVector μ) ∧ P (basisVector ν) ∧ P (basisVector μ + basisVector ν) := by
  simp [AllAlong, FlatPairing.stepDisplacement, and_assoc, and_left_comm, and_comm]

theorem allAlong_plaquette_of_corners {p : F.Site 0 × Fin 4 × Fin 4} (hc : plaquetteCorners p ⊆ sitesOfCells S 0) :
    AllAlong (fun v => p.1 + siteOfCoords 0 v ∈ (sitesOfCells S 0 : Set (F.Site 0))) 0
      [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] := by
  rw [allAlong_plaquette_iff]
  simpa [plaquetteCorners, Finset.insert_subset_iff, unitStep_eq, siteOfCoords_add, add_assoc,
    add_siteOfCoords_zero] using hc

theorem allAlong_plaquette {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) :
    AllAlong (fun v => p.1 + siteOfCoords 0 v ∈ (sitesOfCells S 0 : Set (F.Site 0))) 0
      [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] := by
  exact allAlong_plaquette_of_corners (Finset.mem_filter.1 hp).2.2
theorem wilsonAction_congr {X X' : F.GaugeField 0} (h : GaugeAgreeOnBonds S 0 X X') :
    wilsonAction S X = wilsonAction S X' := Finset.sum_congr rfl fun p hp => by
  unfold plaquetteHolonomy; rw [h.holonomy p.1 (allAlong_plaquette hp)]
theorem chartChain_of_lt (R : F.FieldChain) (U : ChainChart F) (W : F.GaugeField F.top) {j : ℕ} (hj : j < F.top) :
    chartChain R U W j = chartField R U j := by rw [chartChain, Function.update_of_ne (by omega)]
theorem chartChain_top (R : F.FieldChain) (U : ChainChart F) (W : F.GaugeField F.top) : chartChain R U W F.top = W := by
  rw [chartChain, Function.update_self]
/-- Agreement on the inner bonds identifies each summand, so it can be
used before restricting to a cell or weighting by a local share. -/
theorem chartTerms_congr (hodd : Odd F.blockSide) (R R' : F.FieldChain) (W : F.GaugeField F.top)
    {U U' : ChainChart F} (hr : ∀ j, j < F.top → GaugeAgreeOnBonds S j (R j) (R' j)) (h : ChartEqOnBonds S U U') :
    (∀ p ∈ innerPlaquettes S 0, plaquetteHolonomy (chartChain R U W 0) p = plaquetteHolonomy (chartChain R' U' W 0) p) ∧
    ∀ j, j < F.top → ∀ c ∈ innerBonds S (j + 1),
      gaugedBlockFit (chartChain R U W j) (chartGauge R U (j + 1)) (chartChain R U W (j + 1)) c =
      gaugedBlockFit (chartChain R' U' W j) (chartGauge R' U' (j + 1)) (chartChain R' U' W (j + 1)) c := by
  have hf := chartField_congr hodd (R := R) (R' := R') hr h
  constructor
  · intro p hp
    have h0 : 0 < F.top := Nat.succ_pos _; rw [chartChain_of_lt R U W h0, chartChain_of_lt R' U' W h0]
    exact (hf 0 h0).holonomy p.1 (allAlong_plaquette hp)
  intro j hj c hc; rw [chartChain_of_lt R U W hj, chartChain_of_lt R' U' W hj]
  unfold gaugedBlockFit chartGauge; rw [gaugedContourAverage_congr hodd hj (hr j hj) (hf j hj) hc]
  by_cases htop : j + 1 < F.top
  · rw [chartChain_of_lt R U W htop, chartChain_of_lt R' U' W htop,
      hf (j + 1) htop c.1 c.2 (innerBonds_ends hc).1 (innerBonds_ends hc).2]
  · obtain rfl : j = F.depth := by
      have hn : F.top = F.depth + 1 := rfl; omega
    rw [chartChain_top R U W, chartChain_top R' U' W]

theorem chartAction_congr (hodd : Odd F.blockSide) (a : ℝ) (R : F.FieldChain) (W : F.GaugeField F.top)
    {U U' : ChainChart F} (h : ChartEqOnBonds S U U') : chartAction a S R U W = chartAction a S R U' W := by
  obtain ⟨hp, hb⟩ := chartTerms_congr hodd R R W (fun j _ => gaugeAgree_self S (R j)) h
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p h => by rw [hp p h]) (congrArg (a * ·) ?_)
  exact Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (hb j (Finset.mem_range.1 hj))
end Reads
open ComplexContours ComplexRemainders
theorem pathBondsSatisfy_of_allAlong {j : ℕ} {Q : F.Site j → Fin 4 → Prop} (x : F.Site j) {P : Lattice4 → Prop}
    (hb : ∀ v k, P v → P (v + basisVector k) → Q (x + siteOfCoords j v) k) {l : List PathStep} {v : Lattice4}
    (hp : AllAlong P v l) : PathBondsSatisfy Q (x + siteOfCoords j v) l := by
  induction l generalizing v with
  | nil => trivial
  | cons st r ih =>
    have hnext : P (v + FlatPairing.stepDisplacement st) := allAlong_head hp.2
    have hstep : x + siteOfCoords j v + BlockAverages.stepDisplacement j st =
        x + siteOfCoords j (v + FlatPairing.stepDisplacement st) := by
      rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc]
    refine ⟨?_, hstep.symm ▸ ih hp.2⟩
    · rcases hs : st.2 with _ | _
      · have e1 : v + FlatPairing.stepDisplacement st = v - basisVector st.1 := by
          simp [FlatPairing.stepDisplacement, hs, sub_eq_add_neg]
        have e2 : crossedBond (x + siteOfCoords j v) st = x + siteOfCoords j (v + FlatPairing.stepDisplacement st) := by
          simp only [crossedBond, hs, Bool.false_eq_true, if_false]
          rw [e1, siteOfCoords_sub, unitStep_eq]; abel
        rw [e2]
        exact hb (v + FlatPairing.stepDisplacement st) st.1 hnext (by
          rw [e1, sub_add_cancel]
          exact hp.1)
      · have e1 : v + FlatPairing.stepDisplacement st = v + basisVector st.1 := by
          simp [FlatPairing.stepDisplacement, hs]
        have e2 : crossedBond (x + siteOfCoords j v) st = x + siteOfCoords j v := by simp [crossedBond, hs]
        exact e2.symm ▸ (hb v st.1 hp.1 (e1 ▸ hnext))
theorem pathBondsSatisfy_of_sites {j : ℕ} {D : Set (F.Site j)} {Q : F.Site j → Fin 4 → Prop}
    (h : ∀ x i, x ∈ D → x + unitStep j i ∈ D → Q x i) (x₀ : F.Site j) {l : List PathStep} {v : Lattice4}
    (hp : AllAlong (fun u => x₀ + siteOfCoords j u ∈ D) v l) : PathBondsSatisfy Q (x₀ + siteOfCoords j v) l :=
  pathBondsSatisfy_of_allAlong x₀ (P := fun u => x₀ + siteOfCoords j u ∈ D)
    (fun u i hu hu' => h _ i hu (by simpa only [siteOfCoords_add, ← add_assoc, unitStep_eq] using hu')) hp
def starCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := RunningCouplingSlope.quatStarCLM
def reCLM : ℍ[ℝ] →L[ℝ] ℝ := RunningCouplingSlope.quatReCLM
-- Read
abbrev ChartValues (S : Finset F.Cell) : Type :=
  (↥(innerBonds S 0) → imaginaryQuaternions) × ((j : Fin F.depth) → ↥(innerBonds S (j.val + 1)) → imaginaryQuaternions)
def chartValues (S : Finset F.Cell) (A : ChainChart F) : ChartValues S :=
  (fun b => A.fine b.1.1 b.1.2, fun j b => A.coarse j.val b.1.1 b.1.2)
open Classical in
def chartOfValues (S : Finset F.Cell) (U : ChainChart F) (e : ChartValues S) : ChainChart F :=
  ⟨fun x i => if h : (x, i) ∈ innerBonds S 0 then e.1 ⟨(x, i), h⟩ else U.fine x i,
    fun j y i => if hj : j < F.depth then
        if h : (y, i) ∈ innerBonds S (j + 1) then e.2 ⟨j, hj⟩ ⟨(y, i), h⟩ else U.coarse j y i
      else U.coarse j y i⟩
variable {S : Finset F.Cell}
theorem chartOfValues_agreeOn (U : ChainChart F) (A : ChainChart F) :
    ChartEqOnBonds S (chartOfValues S U (chartValues S A)) A := by
  refine ⟨fun b hb => ?_, fun j hj b hb => ?_⟩
  · simp only [dif_pos (show (b.1, b.2) ∈ innerBonds S 0 from hb), chartOfValues, chartValues]
  · have hj' : j < F.depth := F.lt_depth_iff.2 (by omega)
    simp only [chartOfValues, chartValues]
    rw [dif_pos hj', dif_pos (show (b.1, b.2) ∈ innerBonds S (j + 1) from hb)]
theorem chartOfValues_chartValues (U : ChainChart F) : chartOfValues S U (chartValues S U) = U := by
  obtain ⟨u, mu⟩ := U
  simp only [chartOfValues, chartValues]; congr 1
  · funext x i
    split_ifs <;> rfl
  · funext j y i
    split_ifs <;> rfl
theorem chartValues_congr {A B : ChainChart F} (h : ChartEqOnBonds S A B) : chartValues S A = chartValues S B := by
  refine Prod.ext ?_ ?_
  · exact funext fun b => h.1 b.1 b.2
  · funext j b
    suffices hj : j.val + 1 < F.top from h.2 j.val hj b.1 b.2
    · have hn : F.top = F.depth + 1 := rfl
      have := j.2; omega
theorem chartValues_chartOfValues (S : Finset F.Cell) (U : ChainChart F) (e : ChartValues S) :
    chartValues S (chartOfValues S U e) = e := by
  refine Prod.ext ?_ ?_
  · funext b; simp only [dif_pos (show (b.1.1, b.1.2) ∈ innerBonds S 0 from b.2), chartOfValues, chartValues]
  · funext j b; simp only [chartOfValues, chartValues]
    rw [dif_pos j.2, dif_pos (show (b.1.1, b.1.2) ∈ innerBonds S (j.val + 1) from b.2)]
theorem chartValues_chartMove (S : Finset F.Cell) (A B : ChainChart F) (t : ℝ) :
    chartValues S (chartMove A B t) = chartValues S A + t • chartValues S B := rfl
theorem analyticAt_chartOfValues_fine (S : Finset F.Cell) (U : ChainChart F) (e₀ : ChartValues S)
    {b : F.Site 0 × Fin 4} (hb : b ∈ innerBonds S 0) :
    AnalyticAt ℝ (fun e : ChartValues S => (chartOfValues S U e).fine b.1 b.2) e₀ := by
  have e : (fun e : ChartValues S => (chartOfValues S U e).fine b.1 b.2) = fun e => e.1 ⟨b, hb⟩ := funext fun e => by
    simp only [dif_pos (show (b.1, b.2) ∈ innerBonds S 0 from hb), chartOfValues]
  rw [e]; exact (analyticAt_pi_iff.1 (analyticAt_fst : AnalyticAt ℝ (fun e : ChartValues S => e.1) e₀)) ⟨b, hb⟩
theorem analyticAt_chartOfValues_coarse (S : Finset F.Cell) (U : ChainChart F) (e₀ : ChartValues S) {j : ℕ}
    (hj : j + 1 < F.top) {b : F.Site (j + 1) × Fin 4} (hb : b ∈ innerBonds S (j + 1)) :
    AnalyticAt ℝ (fun e : ChartValues S => (chartOfValues S U e).coarse j b.1 b.2) e₀ := by
  have hj' : j < F.depth := F.lt_depth_iff.2 (by omega)
  have e : (fun e : ChartValues S => (chartOfValues S U e).coarse j b.1 b.2) =
      fun e => e.2 ⟨j, hj'⟩ ⟨b, hb⟩ := funext fun e => by
    simp only [dif_pos hj', dif_pos (show (b.1, b.2) ∈ innerBonds S (j + 1) from hb), chartOfValues]
  rw [e]
  have h2 := (analyticAt_pi_iff.1 (analyticAt_snd : AnalyticAt ℝ (fun e : ChartValues S => e.2) e₀)) ⟨j, hj'⟩
  exact (analyticAt_pi_iff.1 h2) ⟨b, hb⟩
end ChartCoordinates
end YangMills.Construction.BlockAverages
namespace YangMills.Construction.BlockAverages.RotatedTopAction
open ChartCoordinates LatticePaths
open RunningCouplingSlope (analyticAt_quat_re analyticAt_quat_star analyticAt_quat_norm
  analyticAt_normalize)
-- Analytic
variable {S : Finset F.Cell} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P}
theorem analyticAt_inv_unit {g : P → UnitQuaternion} (hg : AnalyticAt ℝ (fun p => ((g p : UnitQuaternion) : ℍ[ℝ])) p₀) :
    AnalyticAt ℝ (fun p => (((g p)⁻¹ : UnitQuaternion) : ℍ[ℝ])) p₀ := by
  simpa only [coe_unitQuaternion_inv] using analyticAt_quat_star hg
theorem analyticAt_mul_unit {g g' : P → UnitQuaternion}
    (hg : AnalyticAt ℝ (fun p => ((g p : UnitQuaternion) : ℍ[ℝ])) p₀)
    (hg' : AnalyticAt ℝ (fun p => ((g' p : UnitQuaternion) : ℍ[ℝ])) p₀) :
    AnalyticAt ℝ (fun p => ((g p * g' p : UnitQuaternion) : ℍ[ℝ])) p₀ := hg.mul hg'
variable {j : ℕ}
def AnalyticOnBonds (X : P → F.GaugeField j) (p₀ : P) (D : Set (F.Site j)) : Prop :=
  ∀ x i, x ∈ D → x + unitStep j i ∈ D → AnalyticAt ℝ (fun p => ((X p x i : UnitQuaternion) : ℍ[ℝ])) p₀
open ComplexContours ComplexRemainders in
theorem analyticAt_pathHolonomy_of_bonds {X : P → F.GaugeField j} {x : F.Site j} {l : List PathStep}
    (h : PathBondsSatisfy (fun y i => AnalyticAt ℝ (fun p => (X p y i : ℍ[ℝ])) p₀) x l) :
    AnalyticAt ℝ (fun p => (pathHolonomy (X p) x l : ℍ[ℝ])) p₀ := by
  induction l generalizing x with
  | nil => exact analyticAt_const
  | cons st l ih =>
    simp only [pathHolonomy]; refine analyticAt_mul_unit ?_ (ih h.2)
    have hfirst := h.1
    cases hs : st.2 <;> simp only [crossedBond, linkValue, hs, Bool.false_eq_true, if_false, if_true] at hfirst ⊢
    · exact analyticAt_inv_unit hfirst
    · exact hfirst
private theorem analyticAt_pathHolonomy {D : Set (F.Site j)} {X : P → F.GaugeField j} (h : AnalyticOnBonds X p₀ D)
    (x0 : F.Site j) {l : List PathStep} (hp : AllAlong (fun v => x0 + siteOfCoords j v ∈ D) 0 l) :
    AnalyticAt ℝ (fun p => (pathHolonomy (X p) x0 l : ℍ[ℝ])) p₀ := by
  simpa only [add_siteOfCoords_zero] using
    analyticAt_pathHolonomy_of_bonds (X := X) (pathBondsSatisfy_of_sites h x0 hp)
theorem analyticAt_relativePathAverage (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X : P → F.GaugeField j}
    (R : F.GaugeField j) (h : AnalyticOnBonds X p₀ (sitesOfCells S j : Set (F.Site j))) {y : F.Site (j + 1)}
    (hy : y ∈ sitesOfCells S (j + 1)) : AnalyticAt ℝ (fun p => relativePathAverage (X p) R y) p₀ := by
  refine (analyticAt_const (v := (1 / (24 * (F.blockSide : ℝ) ^ 4) : ℝ))).smul ?_
  refine Finset.analyticAt_fun_sum _ fun a ha => Finset.analyticAt_fun_sum _ fun π _ => ?_
  exact analyticAt_mul_unit (analyticAt_pathHolonomy h (refineSite y) (allAlong_axisPath hodd hj hy ha π))
    analyticAt_const
private theorem analyticAt_balancingGauge (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    {X : P → F.GaugeField j} (R : F.GaugeField j) (h : AnalyticOnBonds X p₀ (sitesOfCells S j : Set (F.Site j)))
    {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells S (j + 1)) (hne : relativePathAverage (X p₀) R y ≠ 0) :
    AnalyticAt ℝ (fun p => ((balancingGauge (X p) R y : UnitQuaternion) : ℍ[ℝ])) p₀ :=
  analyticAt_inv_unit (analyticAt_normalize (analyticAt_relativePathAverage hodd hj R h hy) hne)
private theorem analyticAt_contourAverage (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X : P → F.GaugeField j}
    (h : AnalyticOnBonds X p₀ (sitesOfCells S j : Set (F.Site j))) {c : F.Site (j + 1) × Fin 4}
    (hc : c ∈ innerBonds S (j + 1)) : AnalyticAt ℝ (fun p => contourAverage (X p) c) p₀ := by
  refine (analyticAt_const (v := (1 / (24 * (F.blockSide : ℝ) ^ 4) : ℝ))).smul ?_
  refine Finset.analyticAt_fun_sum _ fun a ha => Finset.analyticAt_fun_sum _ fun π _ => ?_
  exact analyticAt_pathHolonomy h (refineSite c.1) (allAlong_bondContour hodd hj hc ha π)
theorem analyticAt_gaugedContourAverage (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top)
    {X : P → F.GaugeField j} (R : F.GaugeField j) (h : AnalyticOnBonds X p₀ (sitesOfCells S j : Set (F.Site j)))
    {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) (h1 : relativePathAverage (X p₀) R c.1 ≠ 0)
    (h2 : relativePathAverage (X p₀) R (c.1 + unitStep (j + 1) c.2) ≠ 0) :
    AnalyticAt ℝ (fun p => gaugedContourAverage (X p) (balancingGauge (X p) R) c) p₀ := by
  exact ((analyticAt_balancingGauge hodd hj R h (innerBonds_ends hc).1 h1).mul
    (analyticAt_contourAverage hodd hj h hc)).mul
    (analyticAt_inv_unit (analyticAt_balancingGauge hodd hj R h (innerBonds_ends hc).2 h2))
theorem analyticOnBonds_chartField (hodd : Odd F.blockSide) (R : F.FieldChain) {C : P → ChainChart F}
    (hu : ∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun p => (C p).fine b.1 b.2) p₀)
    (hmu : ∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), AnalyticAt ℝ (fun p => (C p).coarse j b.1 b.2) p₀)
    (hreg : ChartIsRegular S R (C p₀)) : ∀ j, j < F.top →
    AnalyticOnBonds (fun p => chartField R (C p) j) p₀ (sitesOfCells S j : Set (F.Site j)) := fun j => by
  induction j with
  | zero =>
    intro _ x i hx hx'; have hb := mem_innerBonds hx hx'
    simp only [chartField]
    exact analyticAt_mul_unit (analyticAt_expUnit_of_analyticAt (hu _ hb)) analyticAt_const
  | succ j ih =>
    intro hj x i hx hx'; have hb := mem_innerBonds hx hx'
    have hj' : j < F.top := by omega
    have hfr := analyticAt_gaugedContourAverage hodd hj' (R j) (ih hj') hb ((hreg j hj').1 _ hx) ((hreg j hj').1 _ hx')
    simp only [chartField]
    exact analyticAt_mul_unit (analyticAt_mul_unit (analyticAt_expUnit_of_analyticAt (hmu j hj _ hb)) analyticAt_const)
      (analyticAt_normalize hfr ((hreg j hj').2 _ hb))
private theorem analyticAt_wilsonAction {X : P → F.GaugeField 0}
    (h : AnalyticOnBonds X p₀ (sitesOfCells S 0 : Set (F.Site 0))) :
    AnalyticAt ℝ (fun p => wilsonAction S (X p)) p₀ := Finset.analyticAt_fun_sum _ fun q hq => by
  refine analyticAt_const.sub (analyticAt_quat_re ?_)
  exact analyticAt_pathHolonomy h q.1 (allAlong_plaquette hq)
theorem analyticAt_gaugedBondAverage (hodd : Odd F.blockSide) (R : F.FieldChain) {C : P → ChainChart F}
    (hu : ∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun p => (C p).fine b.1 b.2) p₀)
    (hmu : ∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), AnalyticAt ℝ (fun p => (C p).coarse j b.1 b.2) p₀)
    (hreg : ChartIsRegular S R (C p₀)) {k : ℕ} (hk : k < F.top) {c : F.Site (k + 1) × Fin 4}
    (hc : c ∈ innerBonds S (k + 1)) : AnalyticAt ℝ (fun p => gaugedBondAverage R (C p) k c) p₀ := by
  have hf := analyticOnBonds_chartField hodd R hu hmu hreg
  exact analyticAt_gaugedContourAverage hodd hk (R k) (hf k hk) hc ((hreg k hk).1 _ (innerBonds_ends hc).1)
    ((hreg k hk).1 _ (innerBonds_ends hc).2)
theorem analyticAt_chartAction_vary (hodd : Odd F.blockSide) (a : ℝ) (R : F.FieldChain) (W : P → F.GaugeField F.top)
    (hW : ∀ b ∈ innerBonds S F.top, AnalyticAt ℝ (fun p => (W p b.1 b.2 : ℍ[ℝ])) p₀) {C : P → ChainChart F}
    (hu : ∀ b ∈ innerBonds S 0, AnalyticAt ℝ (fun p => (C p).fine b.1 b.2) p₀)
    (hmu : ∀ j, j + 1 < F.top → ∀ b ∈ innerBonds S (j + 1), AnalyticAt ℝ (fun p => (C p).coarse j b.1 b.2) p₀)
    (hreg : ChartIsRegular S R (C p₀)) : AnalyticAt ℝ (fun p => chartAction a S R (C p) (W p)) p₀ := by
  have hf := analyticOnBonds_chartField hodd R hu hmu hreg
  unfold chartAction gaugedChainAction; refine AnalyticAt.add ?_ (analyticAt_const.mul ?_)
  · have h0 : 0 < F.top := Nat.succ_pos _
    simpa only [chartChain_of_lt R _ _ h0] using! analyticAt_wilsonAction (hf 0 h0)
  refine Finset.analyticAt_fun_sum (Finset.range F.top) fun k hk =>
    Finset.analyticAt_fun_sum (innerBonds S (k + 1)) fun c hc => ?_
  have hjn := Finset.mem_range.1 hk
  simp only [chartChain_of_lt R _ _ hjn]; unfold gaugedBlockFit chartGauge
  have hfr := analyticAt_gaugedBondAverage hodd R hu hmu hreg hjn hc
  refine (analyticAt_quat_norm hfr ((hreg k hjn).2 _ hc)).sub (analyticAt_quat_re (hfr.mul ?_))
  by_cases htop : k + 1 < F.top
  · simp only [chartChain_of_lt R _ _ htop]
    exact analyticAt_inv_unit (hf (k + 1) htop _ _ (innerBonds_ends hc).1 (innerBonds_ends hc).2)
  · obtain rfl : k = F.depth := by
      have hn : F.top = F.depth + 1 := rfl; omega
    simpa only [chartChain_top R _ _] using! analyticAt_inv_unit (hW c hc)
theorem analyticAt_chartAction_ofValues (hodd : Odd F.blockSide) (a : ℝ) {R : F.FieldChain}
    (W : F.GaugeField F.top) {U : ChainChart F} (hreg : ChartIsRegular S R U) :
    AnalyticAt ℝ (fun e => chartAction a S R (chartOfValues S U e) W) (chartValues S U) :=
  analyticAt_chartAction_vary hodd a R (fun _ => W) (fun _ _ => analyticAt_const)
    (C := chartOfValues S U) (p₀ := chartValues S U) (fun b hb => analyticAt_chartOfValues_fine S U _ hb)
    (fun j hj b hb => analyticAt_chartOfValues_coarse S U _ hj hb) (by rwa [chartOfValues_chartValues])
end YangMills.Construction.BlockAverages.RotatedTopAction
end
