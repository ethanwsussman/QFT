import Solution.Minimizers.Defects.SquareGoesDown  import Mathlib.Analysis.Analytic.Constructions  set_option autoImplicit false
section  open Filter  open scoped Quaternion  noncomputable section  namespace YangMills.Construction.RunningCouplingSlope  open BlockAverages
theorem analyticAt_component {F : BlockFrame} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ} [Fintype (F.Site k)] {q : X → F.Site k → Fin 4 → ℍ[ℝ]} {e : X} (h : AnalyticAt ℝ q e) (x : F.Site k) (i : Fin 4) : AnalyticAt ℝ (fun y => q y x i) e := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h x) i
-- Normalization
def normalize : ℍ[ℝ] → UnitQuaternion := polarUnit
def quatReCLM : ℍ[ℝ] →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
def quatStarCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ⟨{ toFun := star, map_add' := star_add, map_smul' := fun r q => Quaternion.star_smul r q }, continuous_star⟩
@[simp] theorem quatStarCLM_apply (q : ℍ[ℝ]) : quatStarCLM q = star q := rfl
theorem coe_inv_unitQuaternion (g : UnitQuaternion) : ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = star (g : ℍ[ℝ]) := rfl
section Analyticity  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem analyticAt_quat_star {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) : AnalyticAt ℝ (fun x => star (f x)) e := (quatStarCLM.analyticAt _).comp hf
theorem analyticAt_quat_re {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) : AnalyticAt ℝ (fun x => (f x).re) e := (quatReCLM.analyticAt _).comp hf
theorem analyticAt_quat_norm {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) (h0 : f e ≠ 0) : AnalyticAt ℝ (fun x => ‖f x‖) e := by
  have hlog := (analyticAt_log (pow_pos (norm_pos_iff.2 h0) 2)).comp (f := fun x => ‖f x‖ ^ 2) (show AnalyticAt ℝ (fun x => ‖f x‖ ^ 2) e by
    simpa only [Pi.mul_apply, Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self, sq]
      using analyticAt_quat_re (hf.mul (analyticAt_quat_star hf)))
  have hl : AnalyticAt ℝ (fun x => Real.exp (Real.log (‖f x‖ ^ 2) * (1 / 2))) e := analyticAt_rexp.comp (hlog.mul analyticAt_const); refine hl.congr ?_; filter_upwards [hf.continuousAt.eventually_ne h0] with x hx; rw [Real.log_pow]; push_cast; rw [show (2 : ℝ) * Real.log ‖f x‖ * (1 / 2) = Real.log ‖f x‖ by ring, Real.exp_log (norm_pos_iff.2 hx)]
theorem analyticAt_normalize {f : E → ℍ[ℝ]} {e : E} (hf : AnalyticAt ℝ f e) (h0 : f e ≠ 0) : AnalyticAt ℝ (fun x => ((normalize (f x) : UnitQuaternion) : ℍ[ℝ])) e := (((analyticAt_quat_norm hf h0).inv (norm_ne_zero_iff.2 h0)).smul hf).congr (by filter_upwards [hf.continuousAt.eventually_ne h0] with x hx using (coe_polarUnit hx).symm)
end Analyticity  variable {F : BlockFrame} {k : ℕ}
def trivialBlockField (F : BlockFrame) (k : ℕ) : F.GaugeField k := fun _ _ => 1
def fieldOfQuaternions (Y : F.Site k → Fin 4 → ℍ[ℝ]) : F.GaugeField k := fun x i => normalize (Y x i)
def quaternionsOfField (W : F.GaugeField k) : F.Site k → Fin 4 → ℍ[ℝ] := fun x i => (W x i : ℍ[ℝ])
theorem fieldOfQuaternions_quaternionsOfField (W : F.GaugeField k) : fieldOfQuaternions (quaternionsOfField W) = W := funext fun x => funext fun i => BlockLines.polarUnit_coe _
def IsAnalyticFieldFamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → F.GaugeField k) (e : E) : Prop := ∀ x i, AnalyticAt ℝ (fun y => ((φ y x i : UnitQuaternion) : ℍ[ℝ])) e
end YangMills.Construction.RunningCouplingSlope  end  end  noncomputable section  open scoped Quaternion  section  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction  open BlockAverages  variable {j : ℕ}
def ComplexContours.crossedBond (x : F.Site j) (st : PathStep) : F.Site j := if st.2 then x else x - unitStep j st.1
namespace ComplexRemainders  open ComplexContours
def PathBondsSatisfy (Q : F.Site j → Fin 4 → Prop) : F.Site j → List PathStep → Prop
  | _, [] => True
  | x, st :: r => Q (crossedBond x st) st.1 ∧ PathBondsSatisfy Q (x + BlockAverages.stepDisplacement j st) r
end ComplexRemainders  end YangMills.Construction  namespace YangMills.Construction.BlockAverages  open LatticePaths LatticeFractionalIntegration
def ChartIsRegular {F : BlockFrame} (S : Finset F.Cell) (R : F.FieldChain) (U : ChainChart F) : Prop := ∀ j, j < F.top → (∀ y ∈ sitesOfCells S (j + 1), relativePathAverage (chartField R U j) (R j) y ≠ 0) ∧ ∀ c ∈ innerBonds S (j + 1), gaugedContourAverage (chartField R U j) (balancingGauge (chartField R U j) (R j)) c ≠ 0
namespace ChartOverTop
theorem coe_mul_sub_mul_le (a a' b b' : UnitQuaternion) : ‖((a * b : UnitQuaternion) : ℍ[ℝ]) - ((a' * b' : UnitQuaternion) : ℍ[ℝ])‖ ≤ ‖(a : ℍ[ℝ]) - a'‖ + ‖(b : ℍ[ℝ]) - b'‖ := by simp only [Submonoid.coe_mul]; refine (norm_sub_le_norm_sub_add_norm_sub _ ((a' : ℍ[ℝ]) * b) _).trans_eq ?_; rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_coe_unitQuaternion, norm_coe_unitQuaternion, mul_one, one_mul]
theorem pathHolonomy_one {j : ℕ} (l : List PathStep) (x : F.Site j) : pathHolonomy (fun _ _ => (1 : UnitQuaternion) : F.GaugeField j) x l = 1 := by
  induction l generalizing x <;> simp_all [pathHolonomy, linkValue]
end ChartOverTop  namespace ChartCoordinates
theorem framedPathHolonomy_comparison {G : BlockFrame} {j k : ℕ} (site : Lattice4 → F.Site j) (refSite : Lattice4 → G.Site k) (hsite : ∀ a st, site (a + FlatPairing.stepDisplacement st) = site a + stepDisplacement j st) (href : ∀ a st, refSite (a + FlatPairing.stepDisplacement st) = refSite a + stepDisplacement k st) (f : Lattice4 → UnitQuaternion) (X : F.GaugeField j) (R : G.GaugeField k) {good : Lattice4 → Prop} {ε : ℝ} (hlink : ∀ a st, good a → good (a + FlatPairing.stepDisplacement st) → ‖(((f a)⁻¹ * linkValue X (site a) st * f (a + FlatPairing.stepDisplacement st) : UnitQuaternion) : ℍ[ℝ]) - (linkValue R (refSite a) st : ℍ[ℝ])‖ ≤ ε) {a : Lattice4} {l : List PathStep} (hp : AllAlong good a l) : ‖(((f a)⁻¹ * pathHolonomy X (site a) l * f (endpoint a l) : UnitQuaternion) : ℍ[ℝ]) - (pathHolonomy R (refSite a) l : ℍ[ℝ])‖ ≤ l.length * ε := by
  induction l generalizing a with
  | nil => simp [pathHolonomy, endpoint]
  | cons st r ih =>
    let a' := a + FlatPairing.stepDisplacement st; have hX : (f a)⁻¹ * pathHolonomy X (site a) (st :: r) * f (endpoint a (st :: r)) = ((f a)⁻¹ * linkValue X (site a) st * f a') * ((f a')⁻¹ * pathHolonomy X (site a') r * f (endpoint a' r)) := (by simp only [pathHolonomy, endpoint, a', hsite, mul_assoc, mul_inv_cancel_left]); rw [hX]; simp only [pathHolonomy, ← href a st]; refine (ChartOverTop.coe_mul_sub_mul_le _ _ _ _).trans ?_
    calc _ ≤ ε + r.length * ε := add_le_add (hlink _ _ hp.1 (allAlong_head hp.2)) (ih hp.2)
         _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
theorem pathHolonomy_comparison_of_offset_edges {F' : BlockFrame} {j k : ℕ} (X : F.GaugeField j) (X' : F'.GaugeField k) (a : F.Site j) (b : F'.Site k) {P : Lattice4 → Prop} {ε : ℝ} (h : ∀ v i, P v → P (v + basisVector i) → ‖(X (a + siteOfCoords j v) i : ℍ[ℝ]) - (X' (b + siteOfCoords k v) i : ℍ[ℝ])‖ ≤ ε) : ∀ (l : List PathStep) (v : Lattice4), AllAlong P v l → ‖(pathHolonomy X (a + siteOfCoords j v) l : ℍ[ℝ]) - (pathHolonomy X' (b + siteOfCoords k v) l : ℍ[ℝ])‖ ≤ l.length * ε := by
  have back {G : BlockFrame} {n : ℕ} (c : G.Site n) (v : Lattice4) (i : Fin 4) : c + siteOfCoords n v - unitStep n i = c + siteOfCoords n (v - basisVector i) := (by rw [siteOfCoords_sub, unitStep_eq, add_sub_assoc]); intro l v hp; have cmp := framedPathHolonomy_comparison (F := F) (G := F') (j := j) (k := k) (good := P) (ε := ε) (fun u => a + siteOfCoords j u) (fun u => b + siteOfCoords k u) (fun u st => by rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc]) (fun u st => by rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc]) (fun _ => 1) X X'; simp only [inv_one, one_mul, mul_one] at cmp; refine cmp ?_ hp; rintro w ⟨i, d⟩ hw hn
  cases d with
  | false => have hm : P (w - basisVector i) := (by simpa [FlatPairing.stepDisplacement, sub_eq_add_neg] using hn); simp only [linkValue, Bool.false_eq_true, if_false, back a, back b]; rw [coe_unitQuaternion_inv, coe_unitQuaternion_inv, ← star_sub, norm_star]; exact h _ i hm (by simpa using hw)
  | true => simp only [linkValue, if_true]; exact h _ i hw (by simpa [FlatPairing.stepDisplacement] using hn)
theorem pathHolonomy_congr_of_offset_edges {F' : BlockFrame} {j k : ℕ} (X : F.GaugeField j) (X' : F'.GaugeField k) (a : F.Site j) (b : F'.Site k) {P : Lattice4 → Prop} (h : ∀ v i, P v → P (v + basisVector i) → X (a + siteOfCoords j v) i = X' (b + siteOfCoords k v) i) : ∀ (l : List PathStep) (v : Lattice4), AllAlong P v l → pathHolonomy X (a + siteOfCoords j v) l = pathHolonomy X' (b + siteOfCoords k v) l := fun l v hp => by
  apply Subtype.ext
  simpa only [mul_zero, norm_le_zero_iff, sub_eq_zero] using pathHolonomy_comparison_of_offset_edges X X' a b (ε := 0) (fun w i hw hn => by simp [h w i hw hn]) l v hp
theorem pathHolonomy_congr {j : ℕ} {D : Set (F.Site j)} {X X' : F.GaugeField j} (h : ∀ x i, x ∈ D → x + unitStep j i ∈ D → X x i = X' x i) (x0 : F.Site j) : ∀ (l : List PathStep) (v : Lattice4), AllAlong (fun v => x0 + siteOfCoords j v ∈ D) v l → pathHolonomy X (x0 + siteOfCoords j v) l = pathHolonomy X' (x0 + siteOfCoords j v) l := by apply pathHolonomy_congr_of_offset_edges X X' x0 x0; intro v i hv hw; apply h _ i hv; simpa only [siteOfCoords_add, ← add_assoc, unitStep_eq] using hw
section Reads  variable {S : Finset F.Cell}
def GaugeAgreeOnBonds (S : Finset F.Cell) (j : ℕ) (X X' : F.GaugeField j) : Prop := ∀ x i, x ∈ sitesOfCells S j → x + unitStep j i ∈ sitesOfCells S j → X x i = X' x i
theorem allAlong_axisPath {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {y : F.Site (j + 1)} (hy : y ∈ sitesOfCells S (j + 1)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : AllAlong (fun v => refineSite y + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 (axisPath h π) := allAlong_mono (fun _ hv => LocalQuarticNorms.refineSite_add_mem_sitesOfCells hodd hj hy hv) (LatticePaths.allAlong_axisPath_in_centredCube hh π)
theorem allAlong_bondContour {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) {h : Lattice4} (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) : AllAlong (fun v => refineSite c.1 + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 (bondContour F.blockSide h π c.2) := allAlong_mono (BlockLines.refineSite_add_mem_of_mem_twoBlockHull hj hodd c.1 c.2 (innerBonds_ends hc).1 (innerBonds_ends hc).2) (bondContour_spec π c.2 hodd.pos hh).1
theorem add_siteOfCoords_zero {j : ℕ} (x : F.Site j) : x + siteOfCoords j (0 : Lattice4) = x := by rw [siteOfCoords_zero, add_zero]
private theorem GaugeAgreeOnBonds.holonomy {j : ℕ} {X X' : F.GaugeField j} (h : GaugeAgreeOnBonds S j X X') (x : F.Site j) {l : List PathStep} (hp : AllAlong (fun v => x + siteOfCoords j v ∈ (sitesOfCells S j : Set (F.Site j))) 0 l) : pathHolonomy X x l = pathHolonomy X' x l := by simpa only [add_siteOfCoords_zero] using pathHolonomy_congr (D := (sitesOfCells S j : Set (F.Site j))) (X := X) (X' := X') h x l 0 hp
theorem contourAverage_congr {j : ℕ} (hodd : Odd F.blockSide) (hj : j + 1 ≤ F.top) {X X' : F.GaugeField j} (h : GaugeAgreeOnBonds S j X X') {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds S (j + 1)) : contourAverage X c = contourAverage X' c := by unfold contourAverage; congr 1; exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun π _ => by rw [h.holonomy (refineSite c.1) (allAlong_bondContour hodd hj hc ha π)]
/-- A plaquette visits just the four corners, then returns to its origin. -/ theorem allAlong_plaquette_iff {P : Lattice4 → Prop} {μ ν : Fin 4} : AllAlong P 0 [(μ, true), (ν, true), (μ, false), (ν, false)] ↔ P 0 ∧ P (basisVector μ) ∧ P (basisVector ν) ∧ P (basisVector μ + basisVector ν) := by simp [AllAlong, FlatPairing.stepDisplacement, and_assoc, and_left_comm, and_comm]
theorem allAlong_plaquette_of_corners {p : F.Site 0 × Fin 4 × Fin 4} (hc : plaquetteCorners p ⊆ sitesOfCells S 0) : AllAlong (fun v => p.1 + siteOfCoords 0 v ∈ (sitesOfCells S 0 : Set (F.Site 0))) 0 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] := by rw [allAlong_plaquette_iff]; simpa [plaquetteCorners, Finset.insert_subset_iff, unitStep_eq, siteOfCoords_add, add_assoc, add_siteOfCoords_zero] using hc
theorem allAlong_plaquette {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) : AllAlong (fun v => p.1 + siteOfCoords 0 v ∈ (sitesOfCells S 0 : Set (F.Site 0))) 0 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] := by exact allAlong_plaquette_of_corners (Finset.mem_filter.1 hp).2.2
end Reads  open ComplexContours ComplexRemainders
theorem pathBondsSatisfy_of_allAlong {j : ℕ} {Q : F.Site j → Fin 4 → Prop} (x : F.Site j) {P : Lattice4 → Prop} (hb : ∀ v k, P v → P (v + basisVector k) → Q (x + siteOfCoords j v) k) {l : List PathStep} {v : Lattice4} (hp : AllAlong P v l) : PathBondsSatisfy Q (x + siteOfCoords j v) l := by
  induction l generalizing v with
  | nil => trivial
  | cons st r ih =>
    have hnext : P (v + FlatPairing.stepDisplacement st) := allAlong_head hp.2; refine ⟨?_, (show x + siteOfCoords j v + BlockAverages.stepDisplacement j st = x + siteOfCoords j (v + FlatPairing.stepDisplacement st) by rw [siteOfCoords_add, ← stepDisplacement_eq_siteOfCoords, add_assoc]).symm ▸ ih hp.2⟩
    · rcases hs : st.2 with _ | _
      · { have e1 : v + FlatPairing.stepDisplacement st = v - basisVector st.1 := (by simp [FlatPairing.stepDisplacement, hs, sub_eq_add_neg]); rw [(show crossedBond (x + siteOfCoords j v) st = x + siteOfCoords j (v + FlatPairing.stepDisplacement st) by simp only [crossedBond, hs, Bool.false_eq_true, if_false]; rw [e1, siteOfCoords_sub, unitStep_eq]; abel)]; exact hb (v + FlatPairing.stepDisplacement st) st.1 hnext (by rw [e1, sub_add_cancel]; exact hp.1) }; · { have e1 : v + FlatPairing.stepDisplacement st = v + basisVector st.1 := (by simp [FlatPairing.stepDisplacement, hs]); exact (show crossedBond (x + siteOfCoords j v) st = x + siteOfCoords j v by simp [crossedBond, hs]).symm ▸ (hb v st.1 hp.1 (e1 ▸ hnext)) }
def starCLM : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := RunningCouplingSlope.quatStarCLM
def reCLM : ℍ[ℝ] →L[ℝ] ℝ := RunningCouplingSlope.quatReCLM
-- Read
abbrev ChartValues (S : Finset F.Cell) : Type := (↥(innerBonds S 0) → imaginaryQuaternions) × ((j : Fin F.depth) → ↥(innerBonds S (j.val + 1)) → imaginaryQuaternions)
def chartValues (S : Finset F.Cell) (A : ChainChart F) : ChartValues S := (fun b => A.fine b.1.1 b.1.2, fun j b => A.coarse j.val b.1.1 b.1.2)
variable {S : Finset F.Cell}  end ChartCoordinates  end YangMills.Construction.BlockAverages  namespace YangMills.Construction.BlockAverages.RotatedTopAction  open ChartCoordinates LatticePaths RunningCouplingSlope
-- Analytic
variable {S : Finset F.Cell} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P}
theorem analyticAt_inv_unit {g : P → UnitQuaternion} (hg : AnalyticAt ℝ (fun p => ((g p : UnitQuaternion) : ℍ[ℝ])) p₀) : AnalyticAt ℝ (fun p => (((g p)⁻¹ : UnitQuaternion) : ℍ[ℝ])) p₀ := by simpa only [coe_unitQuaternion_inv] using analyticAt_quat_star hg
theorem analyticAt_mul_unit {g g' : P → UnitQuaternion} (hg : AnalyticAt ℝ (fun p => ((g p : UnitQuaternion) : ℍ[ℝ])) p₀) (hg' : AnalyticAt ℝ (fun p => ((g' p : UnitQuaternion) : ℍ[ℝ])) p₀) : AnalyticAt ℝ (fun p => ((g p * g' p : UnitQuaternion) : ℍ[ℝ])) p₀ := hg.mul hg'
variable {j : ℕ}
open ComplexContours ComplexRemainders in
theorem analyticAt_pathHolonomy_of_bonds {X : P → F.GaugeField j} {x : F.Site j} {l : List PathStep} (h : PathBondsSatisfy (fun y i => AnalyticAt ℝ (fun p => (X p y i : ℍ[ℝ])) p₀) x l) : AnalyticAt ℝ (fun p => (pathHolonomy (X p) x l : ℍ[ℝ])) p₀ := by
  induction l generalizing x with
  | nil => exact analyticAt_const
  | cons st l ih =>
    simp only [pathHolonomy]; refine analyticAt_mul_unit ?_ (ih h.2); have hfirst := h.1
    cases hs : st.2 <;> simp only [crossedBond, linkValue, hs, Bool.false_eq_true, if_false, if_true] at hfirst ⊢
    · { exact analyticAt_inv_unit hfirst }; · { exact hfirst }
end YangMills.Construction.BlockAverages.RotatedTopAction  end  namespace YangMills.Construction.BlockAverages  variable {F : BlockFrame}  section Plain  variable {E : Type} [AddCommMonoid E] [Module ℝ E]
def bondLineAverage {j : ℕ} (f : F.Site j → Fin 4 → E) (c : F.Site (j + 1) × Fin 4) : E := (1 / (F.blockSide : ℝ) ^ 4) • ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide, f (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2
def nestedAverage (f : F.Site 0 → Fin 4 → E) : (j : ℕ) → F.Site j → Fin 4 → E
  | 0 => f
  | j + 1 => fun y i => bondLineAverage (nestedAverage f j) (y, i)
end Plain
theorem nestedAverage_nonneg {g0 : F.Site 0 → Fin 4 → ℝ} (h : ∀ x i, 0 ≤ g0 x i) : ∀ j x i, 0 ≤ nestedAverage g0 j x i := fun j => by
  induction j with
  | zero => exact h
  | succ j ih => exact fun y i => lineBlockAverage_nonneg ih (y, i)
open YangMills.Construction.GaugeMap  open scoped Matrix.Norms.L2Operator
structure ComplexChainChart (F : BlockFrame) where
  re : ChainChart F
  im : ChainChart F
def contourWeight (F : BlockFrame) : ℂ := ((1 / (24 * (F.blockSide : ℝ) ^ 4) : ℝ) : ℂ)
def complexSpan {m : ℕ} (A : Fin m → ChainChart F) (t : Fin m → ℂ) : ComplexChainChart F := ⟨chartShiftAlong (zeroChart F) A fun l => (t l).re, chartShiftAlong (zeroChart F) A fun l => (t l).im⟩
def complexChartSub (W W' : ComplexChainChart F) : ComplexChainChart F := ⟨chartMove W.re W'.re (-1), chartMove W.im W'.im (-1)⟩
def complexWeightedNorm (S : Finset F.Cell) (R : F.FieldChain) (W : ComplexChainChart F) (w : F.SiteWeights) : ℝ := weightedNorm S R W.re w + weightedNorm S R W.im w
def IsInnerOffset (L n : ℕ) (r : ℕ) (j : ℕ) (p : Fin 4 → ℤ) : Prop := ∀ i, (L : ℤ) ^ j * |p i| ≤ ((r : ℤ) - 100) * (L : ℤ) ^ n
end YangMills.Construction.BlockAverages  namespace YangMills.Construction.ComplexLevels  end YangMills.Construction.ComplexLevels  end  section  open scoped Quaternion Classical  noncomputable section  variable {F : YangMills.Construction.BlockAverages.BlockFrame}  namespace YangMills.Construction.PatchPoints  open BlockAverages GaugeMap LatticeFractionalIntegration  variable {S : Finset F.Cell} {z : F.Cell}
theorem cellSupDist_symm (y y' : F.Cell) : cellSupDist y y' = cellSupDist y' y := by apply BlockLines.cellSupDist_comm
theorem natAbs_valMinAbs_le_cellSupDist (y y' : F.Cell) (i : Fin 4) : ((y i - y' i).valMinAbs).natAbs ≤ cellSupDist y y' := Finset.le_sup (f := fun i => ((y i - y' i).valMinAbs).natAbs) (Finset.mem_univ i)
theorem mem_centredCube_iff (h : Lattice4) : h ∈ centredCube (F.blockSide ^ F.top) ↔ ∀ i, -((cellSideLength F - 1) / 2) ≤ h i ∧ h i ≤ (cellSideLength F - 1) / 2 := by simp only [LatticePaths.mem_centredCube_iff, Nat.cast_pow, cellSideLength]
theorem abs_signedOffset (S : Finset F.Cell) {r : ℕ} {y : F.Cell} (hd : cellSupDist z y ≤ r) (i : Fin 4) : |closedOrthant S z i * cellDisplacement z y i| ≤ r := by rw [abs_mul, abs_closedOrthant, one_mul, Int.abs_eq_natAbs]; rw [cellSupDist_symm] at hd; exact_mod_cast (natAbs_valMinAbs_le_cellSupDist y z i).trans hd
theorem patchChart_cell_interval (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) {R : ℕ} (hR : R ≤ 30) {y : F.Cell} (hd : cellSupDist z y ≤ R) {h : Lattice4} (hh : h ∈ centredCube (F.blockSide ^ F.top)) (i : Fin 4) : let a := closedOrthant S z i * cellDisplacement z y i; let x := patchChart S z (cellCentre 0 y + siteOfCoords 0 h) i
    |a| ≤ (R : ℤ) ∧ a * cellSideLength F ≤ x ∧ x ≤ a * cellSideLength F + (cellSideLength F - 1) := by
  obtain ⟨hN, ⟨h0, h1⟩⟩ := cellSideLength_pos (F := F) hodd.pos, cellSideLength_half (F := F) hodd; obtain ⟨ha, hi⟩ := abs_signedOffset S hd i, (mem_centredCube_iff h).1 hh i; have center := patchChart_cellCentre hodd.pos S z y i; have hb : |closedOrthant S z i * cellDisplacement z y i * cellSideLength F| ≤ 30 * cellSideLength F := (by rw [abs_mul, abs_of_pos hN]; exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hR)) hN.le); have := abs_le.1 hb; have eq := patchChart_shift hamb hodd (S := S) (z := z) (s := cellCentre 0 y) (t := cellCentre 0 y + siteOfCoords 0 h) (u := h i) i (by constructor <;> omega) (by rw [abs_le]; omega) rfl; dsimp only; refine ⟨ha, ?_⟩; rw [eq, center]
  rcases closedOrthant_signs S z i with hs | hs <;> rw [hs] <;> constructor <;> omega
end YangMills.Construction.PatchPoints  namespace YangMills.Construction.ReferenceBounds  open YangMills.Construction.BlockAverages YangMills.Construction.LatticePaths YangMills.Construction.LatticeFractionalIntegration YangMills.Construction.FiniteDifferences  section Averages  variable {L : ℕ}
theorem card_perm_fin_four : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
end Averages
-- Factoring
section Charts  variable {S : Finset F.Cell} {z : F.Cell}
def chartSite (S : Finset F.Cell) (z : F.Cell) (j : ℕ) (x0 a : Lattice4) : Lattice4 := fun i => (F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i) + x0 i
theorem patchSite_chartSite (j : ℕ) (x0 a : Lattice4) : GaugeMap.patchSite S z (chartSite S z j x0 a) = GaugeMap.patchSite S z x0 + siteOfCoords 0 (fun i => (F.blockSide : ℤ) ^ j * a i) := by unfold GaugeMap.patchSite; rw [add_assoc, ← siteOfCoords_add]; congr 2; funext i; simp only [chartSite, Pi.add_apply]; linear_combination ((F.blockSide : ℤ) ^ j * a i) * (closedOrthant_mul_self (S := S) (z := z) i)
theorem baseSite_chartSite {j : ℕ} (hj : j ≤ F.top) {w0 : F.Site j} {x0 : Lattice4} (hw : baseSite w0 = GaugeMap.patchSite S z x0) (a : Lattice4) : baseSite (w0 + siteOfCoords j a) = GaugeMap.patchSite S z (chartSite S z j x0 a) := by rw [baseSite_add j hj, hw, patchSite_chartSite]
def chartScaleHom (S : Finset F.Cell) (z : F.Cell) (j : ℕ) : Lattice4 →+ Lattice4 := AddMonoidHom.mk' (fun a i => (F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i)) (fun a b => funext fun i => by
    simp only [Pi.add_apply]
    ring)
theorem inv_cellSideLength_mul_pow (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) : 1 / (GaugeMap.cellSideLength F : ℝ) * (F.blockSide : ℝ) ^ j = levelScale F j := by
  have hc : (GaugeMap.cellSideLength F : ℝ) = (F.blockSide : ℝ) ^ F.top := (by simp [GaugeMap.cellSideLength]); have e : F.top = (F.top - j) + j := (by omega); unfold levelScale; rw [hc]
  nth_rewrite 1 [e]
  rw [pow_add, one_div_pow]; field_simp
theorem zero_le_levelScale (j : ℕ) : 0 ≤ levelScale F j := by unfold levelScale; positivity
theorem supNorm_chartScaleHom_le (j : ℕ) (a : Lattice4) : (supNorm (chartScaleHom S z j a) : ℝ) ≤ (F.blockSide : ℝ) ^ j * supNorm a := by
  suffices supNorm (chartScaleHom S z j a) ≤ F.blockSide ^ j * supNorm a by exact_mod_cast this
  · rw [supNorm_le_iff]; intro i
    show ((F.blockSide : ℤ) ^ j * (closedOrthant S z i * a i)).natAbs ≤ _; rw [Int.natAbs_mul, Int.natAbs_mul]
    rw [(show (closedOrthant S z i).natAbs = 1 by
      rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> rfl), one_mul]
    exact (show ((F.blockSide : ℤ) ^ j).natAbs = F.blockSide ^ j by simp [Int.natAbs_pow]).symm ▸ Nat.mul_le_mul_left _ (natAbs_le_supNorm a i)
theorem finiteDiffBound_chartSite (hL : 0 < F.blockSide) {j : ℕ} (hj : j ≤ F.top) {x0 : Lattice4} {D : Set Lattice4} {W : Type} [NormedAddCommGroup W] {Bf : ℝ} {f : Lattice4 × Lattice4 → W} (hB : 0 ≤ Bf) (h : FiniteDiffBound (FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ))) 3 (D ×ˢ D) Bf f) : FiniteDiffBound (FlatPairing.scaledPairNorm (levelScale F j)) 3 ({a | chartSite S z j x0 a ∈ D} ×ˢ {a | chartSite S z j x0 a ∈ D}) Bf (fun q => f (chartSite S z j x0 q.1, chartSite S z j x0 q.2)) := by
  have hN' : (0 : ℝ) < GaugeMap.cellSideLength F := (by exact_mod_cast cellSideLength_pos (F := F) hL); have hlen (a) : 0 ≤ FlatPairing.scaledPairNorm (1 / (GaugeMap.cellSideLength F : ℝ)) a := (by unfold FlatPairing.scaledPairNorm; positivity); let π := AddMonoidHom.prodMap (chartScaleHom S z j) (chartScaleHom S z j); refine h.pullback hlen (fun q => π q + (x0, x0)) π (@fun x y => (by rw [map_add, add_right_comm])) (fun a => ?_) hB ?_
  · show 1 / (GaugeMap.cellSideLength F : ℝ) * ((supNorm (chartScaleHom S z j a.1) : ℝ) + supNorm (chartScaleHom S z j a.2)) ≤ levelScale F j * ((supNorm a.1 : ℝ) + supNorm a.2)
    rw [← inv_cellSideLength_mul_pow hL hj]; have s1 := supNorm_chartScaleHom_le (S := S) (z := z) j a.1; have s2 := supNorm_chartScaleHom_le (S := S) (z := z) j a.2
    exact le_of_le_of_eq (b := 1 / (GaugeMap.cellSideLength F : ℝ) * ((F.blockSide : ℝ) ^ j * supNorm a.1 + (F.blockSide : ℝ) ^ j * supNorm a.2)) (mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity)) (by ring)
  · exact fun _ hq => ⟨hq.1, hq.2⟩
end Charts  section Sites  variable {S : Finset F.Cell}
/-- Projecting a site to level zero keeps it in its original enclosing cell. -/ theorem baseSite_offset_from_enclosingCell (hL : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) (x : F.Site j) : ∃ h ∈ centredCube (F.blockSide ^ F.top), baseSite x = cellCentre 0 (enclosingCell x) + siteOfCoords 0 h := by
  obtain ⟨o, ho, hx⟩ := exists_offset_from_enclosingCell hL x; refine ⟨fun i => (F.blockSide : ℤ) ^ j * o i, by simpa only [Nat.add_sub_cancel' hj] using BlockAverages.centredCube_scale_pow hL.pos j ho, ?_⟩
  · conv_lhs => rw [hx, baseSite_add j hj, baseSite_cellCentre j hj]
theorem baseSite_mem_sitesOfCells (hodd : Odd F.blockSide) {j : ℕ} (hj : j ≤ F.top) {w : F.Site j} (hw : w ∈ sitesOfCells S j) : baseSite w ∈ sitesOfCells S 0 := mem_sitesOfCells.2 ⟨_, BlockLines.enclosingCell_mem hodd hw, baseSite_offset_from_enclosingCell hodd hj w⟩
end Sites
-- Bounds
section Estimates  variable {S : Finset F.Cell} {z : F.Cell} {j : ℕ} {w0 : F.Site j} {D : Set Lattice4} {R : Lattice4 → Lattice4 → UnitQuaternion}
theorem chart_interval (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hj : j ≤ F.top) {w : F.Site j} {r : ℕ} (hr : r ≤ 30) (hd : cellSupDist z (enclosingCell w) ≤ r) (i : Fin 4) : -(r : ℤ) * GaugeMap.cellSideLength F ≤ GaugeMap.patchChart S z (baseSite w) i ∧ GaugeMap.patchChart S z (baseSite w) i < ((r : ℤ) + 1) * GaugeMap.cellSideLength F := by
  obtain ⟨h, hh', he⟩ := baseSite_offset_from_enclosingCell hodd hj w; obtain ⟨ha, hl, hu⟩ := PatchPoints.patchChart_cell_interval hamb hodd (S := S) (z := z) hr hd hh' i; rw [he]; have hN := (cellSideLength_pos (F := F) hodd.pos).le
  exact ⟨(mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hN).trans hl, by nlinarith only [hu, mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hN]⟩
theorem exists_patch_chart (hamb : IsAdmissibleAmbient F) (hodd : Odd F.blockSide) (hj : j ≤ F.top) {w : F.Site j} (hw : w ∈ sitesOfCells S j) : ∃ z ∈ S, enclosingCell w = z ∧ ∃ x0 : Lattice4, baseSite w = GaugeMap.patchSite S z x0 ∧ ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F := by refine ⟨_, BlockLines.enclosingCell_mem hodd hw, rfl, _, (PatchPoints.patchSite_patchChart _).symm, fun i => ?_⟩; simpa using chart_interval (S := S) (w := w) (z := enclosingCell w) hamb hodd hj (r := 0) (by decide) (BlockLines.cellSupDist_self _).le i
theorem mem_chart_of_bounded (hodd : Odd F.blockSide) (hj : j ≤ F.top) {x0 a : Lattice4} (hw : baseSite w0 = GaugeMap.patchSite S z x0) (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F) (hA : ∀ i, |(F.blockSide : ℤ) ^ j * a i| ≤ 3 * GaugeMap.cellSideLength F) (hs : w0 + siteOfCoords j a ∈ sitesOfCells S j) : a ∈ {a | chartSite S z j x0 a ∈ patchLocalSites S z} := by
  refine ⟨fun i => ?_, ?_⟩
  · have h1 := hx0 i; have h2 := abs_le.1 (hA i); simp only [chartSite]; rw [mul_left_comm _ (closedOrthant S z i)]
    rcases closedOrthant_signs S z i with h | h <;> rw [h] <;> constructor <;> omega
  · simpa only [← baseSite_chartSite hj hw] using baseSite_mem_sitesOfCells hodd hj hs
end Estimates  variable {S : Finset F.Cell} {z : F.Cell}
theorem patchDomain_coord_bounds {x : Lattice4} (hx : x ∈ GaugeMap.patchDomain S z) (i : Fin 4) : -(10 * GaugeMap.cellSideLength F) ≤ x i ∧ x i < 21 * GaugeMap.cellSideLength F := by have h2 := (Fintype.mem_piFinset.1 ((Finset.mem_filter.1 hx).1)) i; rw [Finset.mem_Icc] at h2; constructor <;> omega
theorem twoBlockHull_mem_chart (hodd : Odd F.blockSide) {j : ℕ} (hj : j + 1 ≤ F.top) {y : F.Site (j + 1)} {i : Fin 4} (hy : y ∈ sitesOfCells S (j + 1)) (hy' : y + unitStep (j + 1) i ∈ sitesOfCells S (j + 1)) {x0 : Lattice4} (hw : baseSite (refineSite y) = GaugeMap.patchSite S z x0) (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i < GaugeMap.cellSideLength F) {a : Lattice4} (ha : a ∈ FlatPairing.twoBlockHull F.blockSide i) : a ∈ {a | chartSite S z j x0 a ∈ patchLocalSites S z} := by have hL := hodd.pos; have hL1 : (1 : ℤ) ≤ F.blockSide := (by exact_mod_cast hL); refine mem_chart_of_bounded hodd (S := S) (z := z) (by omega) hw hx0 (fun k => ?_) ?_; · { rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _), Int.abs_eq_natAbs]; have hb : ((a k).natAbs : ℤ) ≤ 2 * (F.blockSide : ℤ) := (by exact_mod_cast BlockLines.natAbs_of_twoBlockHull hL ha k); have h2 : (F.blockSide : ℤ) ^ (j + 1) ≤ GaugeMap.cellSideLength F := pow_le_pow_right₀ hL1 hj; refine (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℤ) ≤ (F.blockSide : ℤ) ^ j)).trans ?_; rw [mul_left_comm, ← pow_succ]; have := cellSideLength_pos (F := F) hL; omega }; · { exact BlockLines.refineSite_add_mem_of_mem_twoBlockHull hj hodd y i hy hy' a ha }
theorem levelScale_mul_blockSide (hL : 0 < F.blockSide) {j : ℕ} (hj : j < F.top) : levelScale F j * F.blockSide = levelScale F (j + 1) := by have hL' : (F.blockSide : ℝ) ≠ 0 := (by exact_mod_cast hL.ne'); have e : F.top - j = (F.top - (j + 1)) + 1 := (by omega); unfold levelScale; rw [e, pow_succ]; field_simp
theorem levelScale_le_one (hodd : Odd F.blockSide) (j : ℕ) : levelScale F j ≤ 1 := by have h : (1 : ℝ) ≤ F.blockSide := (by exact_mod_cast hodd.pos); exact pow_le_one₀ (by positivity) (by rw [one_div]; exact inv_le_one_of_one_le₀ h)
theorem levelScale_top_eq_one : levelScale F F.top = 1 := by simp [levelScale]
theorem baseSite_cell (y : F.Cell) : baseSite y = cellCentre 0 y := rfl
