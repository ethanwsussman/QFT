import YangMills.Polymers.Chains.SeminormsOfCoordinates
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction
namespace LinearLevels
open BlockAverages
variable {j : ℕ}
theorem pureComponent_parallelAverage (A : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) :
    pureComponent (parallelAverage A f c) = parallelAverage A (fun x i => pureComponent (f x i)) c := by
  simp only [parallelAverage, pureComponent_smul, pureComponent_sum, BlockLines.pureComponent_adjointAction]
theorem pureComponent_imaginary (x : imaginaryQuaternions) : pureComponent (x : ℍ[ℝ]) = x := by
  exact BlockAverages.pureComponent_of_re_eq_zero x.2
theorem pureComponent_linearPart (A : F.FieldChain) (V : ChainChart F) (m : ℕ) (x : F.Site m) (i : Fin 4) :
    pureComponent (linearPart A V m x i) = linearPart A V m x i := by
  induction m generalizing i with
  | zero => exact pureComponent_imaginary _
  | succ m ih =>
    have h : (fun x i => pureComponent (linearPart A V m x i)) = linearPart A V m := funext fun x' => funext fun i' => ih x' i'
    simp only [linearPart]; rw [pureComponent_add, pureComponent_parallelAverage, h]; congr 1
    split_ifs with hc
    · exact pureComponent_imaginary _
    · simpa using pureComponent_coe 0
end LinearLevels

namespace CarriedCurl
open BlockAverages
open BlockLines (lineBond lineBond_fst lineBond_mem_innerBonds refineSite_add_unitStep refineSite_add_injective
  enclosingCell_mem card_innerBonds_le innerBonds_mono norm_parallelAverage_le norm_adjointAction_sub_le)
open LatticePaths (AllAlong allAlong_head endpoint endpoint_append endpoint_replicate axisPath_spec length_axisPath
  card_centredCube)
open PlaquetteExpansion (covariantCurlAt)
open LatticeFractionalIntegration (Lattice4 basisVector)
def frameForm (γ : F.Site 0 → UnitQuaternion) {j : ℕ} (f : F.Site j → Fin 4 → ℍ[ℝ]) : F.Site j → Fin 4 → ℍ[ℝ] :=
  fun x i => adjointAction (γ (baseSite x)) (f x i)
def frameField (γ : F.Site 0 → UnitQuaternion) {j : ℕ} (X : F.GaugeField j) : F.GaugeField j :=
  gaugeTransform (fun x => γ (baseSite x)) X
theorem endpoint_axisPath_append_replicate (h : Lattice4) (π : Equiv.Perm (Fin 4)) (i : Fin 4) (r : ℕ) :
    endpoint 0 (axisPath h π ++ List.replicate r (i, true)) = h + (r : ℤ) • basisVector i := by
  rw [endpoint_append, (axisPath_spec h π).2, endpoint_replicate]; simp [FlatPairing.stepDisplacement]
theorem adjointAction_conj_pair (a b g : UnitQuaternion) (w : ℍ[ℝ]) :
    adjointAction (a * g * b⁻¹) (adjointAction b w) = adjointAction a (adjointAction g w) := by
  rw [adjointAction_mul, adjointAction_mul, ← adjointAction_mul b⁻¹ b, inv_mul_cancel, adjointAction_one]
theorem parallelAverage_frameField (γ : F.Site 0 → UnitQuaternion) {j : ℕ} (hj : j < F.top) (X : F.GaugeField j)
    (f : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) : parallelAverage (frameField γ X) (frameForm γ f) c =
      adjointAction (γ (baseSite c.1)) (parallelAverage X f c) := by
  unfold parallelAverage; rw [adjointAction_smul]; congr 1
  simp only [adjointAction_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun r _ => ?_
  have e1 := GaugeMotions.pathHolonomy_gaugeTransform_of_base (fun x => γ (baseSite x)) X (refineSite c.1)
    (axisPath h π ++ List.replicate r (c.2, true))
  rw [endpoint_axisPath_append_replicate, ← lineBond_fst c h r] at e1
  unfold lineBond at e1
  unfold frameField frameForm; rw [e1, baseSite_refineSite j (by omega), adjointAction_conj_pair]
theorem covariantCurlAt_frameField (γ : F.Site 0 → UnitQuaternion) {j : ℕ} (X : F.GaugeField j)
    (f : F.Site j → Fin 4 → ℍ[ℝ]) (q : F.Site j × Fin 4 × Fin 4) : covariantCurlAt (frameField γ X) (frameForm γ f) q =
      adjointAction (γ (baseSite q.1)) (covariantCurlAt X f q) := by
  obtain ⟨x, μ, ν⟩ := q; simp only [covariantCurlAt, frameField, frameForm, gaugeTransform]
  have e : x + unitStep j ν + unitStep j μ = x + unitStep j μ + unitStep j ν := add_right_comm _ _ _
  rw [e, BlockLines.adjointAction_sub, BlockLines.adjointAction_sub, adjointAction_add]
  set a := γ (baseSite x); set b := γ (baseSite (x + unitStep j μ))
  set c := γ (baseSite (x + unitStep j ν)); set d := γ (baseSite (x + unitStep j μ + unitStep j ν))
  set r1 := X x μ; set r2 := X (x + unitStep j μ) ν
  set r3 := X (x + unitStep j ν) μ; set r4 := X x ν
  have t3 : a * r1 * b⁻¹ * (b * r2 * d⁻¹) * (c * r3 * d⁻¹)⁻¹ = a * (r1 * r2 * r3⁻¹) * c⁻¹ := by group
  have t4 : a * r1 * b⁻¹ * (b * r2 * d⁻¹) * (c * r3 * d⁻¹)⁻¹ * (a * r4 * c⁻¹)⁻¹ =
      a * (r1 * r2 * r3⁻¹ * r4⁻¹) * a⁻¹ := by group
  rw [t4, t3, adjointAction_conj_pair, adjointAction_conj_pair, adjointAction_conj_pair]
theorem norm_pathHolonomy_sub_one_le {j : ℕ} {Dset : Set (F.Site j)} {Y : F.GaugeField j} {ε : ℝ}
    (hY : ∀ x i, x ∈ Dset → x + unitStep j i ∈ Dset → ‖((Y x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (x0 : F.Site j) : ∀ (l : List PathStep) (v : Lattice4), AllAlong (fun v => x0 + siteOfCoords j v ∈ Dset) v l →
      ‖((pathHolonomy Y (x0 + siteOfCoords j v) l : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ l.length * ε :=
  by
  intro l v hv
  simpa only [BlockAverages.ChartOverTop.pathHolonomy_one, Submonoid.coe_one] using
    BlockAverages.ChartOverTop.pathHolonomy_close_of_bonds (X := Y) (Y := fun _ _ => (1 : UnitQuaternion))
      (P := fun x => x ∈ Dset) (fun x i hx hy => hY x i hx hy) x0 l v hv
theorem allAlong_of_append_left {p : Lattice4 → Prop} {u : Lattice4} {l l' : List PathStep}
    (h : AllAlong p u (l ++ l')) : AllAlong p u l := by
  induction l generalizing u with
  | nil => exact allAlong_head h
  | cons st r ih => exact ⟨h.1, ih h.2⟩
def flatAverage {j : ℕ} (g : F.Site j → Fin 4 → ℍ[ℝ]) (c : F.Site (j + 1) × Fin 4) : ℍ[ℝ] :=
  (1 / (F.blockSide : ℝ) ^ 4) • ∑ h ∈ centredCube F.blockSide, ∑ r ∈ Finset.range F.blockSide,
    g (lineBond c h r).1 (lineBond c h r).2
theorem norm_parallelAverage_sub_flatAverage_le (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top)
    {D : Finset F.Cell} {Y : F.GaugeField j} {ε : ℝ} (hε : 0 ≤ ε) (hY : ∀ x i,
    x ∈ sitesOfCells D j → x + unitStep j i ∈ sitesOfCells D j → ‖((Y x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (g : F.Site j → Fin 4 → ℍ[ℝ]) {c : F.Site (j + 1) × Fin 4} (hc : c ∈ innerBonds D (j + 1)) :
    ‖parallelAverage Y g c - flatAverage g c‖ ≤ 6 * F.blockSide * ε * lineBlockAverage (fun x i => ‖g x i‖) c := by
  rw [flatAverage, ← NearBlockMean.mean_of_offset, lineBlockAverage_eq, mul_left_comm (6 * F.blockSide * ε)]
  conv_rhs => rhs; rw [Finset.mul_sum]
  simp only [parallelAverage, NearBlockMean.cubePermMean, ← smul_sub, ← Finset.sum_sub_distrib]
  apply NearBlockMean.norm_mean_le_offset; intro h hh π; rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hr' := Finset.mem_range.1 hr
  have hpath := ChartCoordinates.allAlong_bondContour hodd hj hc hh π; unfold bondContour at hpath
  have hpref := allAlong_of_append_left hpath
  rw [show F.blockSide = r + (F.blockSide - r) by omega, List.replicate_add, ← List.append_assoc] at hpref
  have h1 := norm_pathHolonomy_sub_one_le (Dset := (sitesOfCells D j : Set (F.Site j))) (Y := Y) hY
    (refineSite c.1) _ 0 (allAlong_of_append_left hpref)
  rw [ChartCoordinates.add_siteOfCoords_zero, List.length_append, List.length_replicate] at h1
  have hlen : (axisPath h π).length + r ≤ 3 * F.blockSide := by
    have := LatticePaths.length_axisPath_le_of_mem_centredCube hh π; omega
  have h3 := h1.trans (mul_le_mul_of_nonneg_right (show (((axisPath h π).length + r : ℕ) : ℝ) ≤
      3 * (F.blockSide : ℝ) by exact_mod_cast hlen) hε)
  have h4 := norm_adjointAction_sub_le (pathHolonomy Y (refineSite c.1) (axisPath h π ++ List.replicate r (c.2, true)))
    (g (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2)
  refine h4.trans ?_
  have h5 := mul_le_mul_of_nonneg_right h3
    (norm_nonneg (g (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2))
  show _ ≤ 6 * F.blockSide * ε * ‖g (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2‖; linarith
theorem sum_nestedAverage_pow_four_le (hodd : Odd F.blockSide) (D : Finset F.Cell) {g0 : F.Site 0 → Fin 4 → ℝ}
    (h : ∀ x i, 0 ≤ g0 x i) :
    ∀ j, j ≤ F.top → ∑ b ∈ innerBonds D j, nestedAverage g0 j b.1 b.2 ^ 4 ≤ ∑ b ∈ innerBonds D 0, g0 b.1 b.2 ^ 4 := fun j => by
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    exact fun hj => (sum_lineBlockAverage_pow_four_le (by omega) hodd (innerBonds D (j + 1)) subset_rfl _
      (nestedAverage_nonneg h j)).trans (ih (by omega))
section Levels
variable (R : F.FieldChain) (γ : F.Site 0 → UnitQuaternion) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
def framedTransportedForm (j : ℕ) : F.Site j → Fin 4 → ℍ[ℝ] := frameForm γ (transportedForm R f j)
theorem framedTransportedForm_succ {j : ℕ} (hj : j < F.top) (y : F.Site (j + 1)) (i : Fin 4) :
    framedTransportedForm R γ f (j + 1) y i =
      parallelAverage (frameField γ (R j)) (framedTransportedForm R γ f j) (y, i) := by
  change adjointAction (γ (baseSite y)) (parallelAverage (R j) (transportedForm R f j) (y, i)) =
    parallelAverage (frameField γ (R j)) (frameForm γ (transportedForm R f j)) (y, i)
  exact (parallelAverage_frameField γ hj (R j) (transportedForm R f j) (y, i)).symm
theorem norm_framedTransportedForm_le (hodd : Odd F.blockSide) : ∀ j, j ≤ F.top → ∀ x i,
    ‖framedTransportedForm R γ f j x i‖ ≤
      nestedAverage (fun x i => ‖framedTransportedForm R γ f 0 x i‖) j x i := fun j => by
  induction j with
  | zero => intro _ x i; exact le_rfl
  | succ j ih =>
    intro hj y i
    refine (@framedTransportedForm_succ _ R γ f j (by omega) y i).symm ▸ (norm_parallelAverage_le _ _ (y, i)).trans ?_
    have e := lineBlockAverage_eq (fun x i => ‖framedTransportedForm R γ f j x i‖) ((y, i) : F.Site (j + 1) × Fin 4)
    exact e ▸ lineBlockAverage_mono (ih (by omega)) (y, i)
theorem norm_framedTransportedForm_sub_flat_le_through_top (hodd : Odd F.blockSide) (hL : 2 ≤ F.blockSide) {D : Finset F.Cell}
    {E : ℝ} (hE : 0 ≤ E) (hR : ∀ j, j < F.top → ∀ x i, x ∈ sitesOfCells D j → x + unitStep j i ∈ sitesOfCells D j →
      ‖((frameField γ (R j) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ E * levelScale F j) :
    ∀ j, j ≤ F.top → ∀ b ∈ innerBonds D j,
      ‖framedTransportedForm R γ f j b.1 b.2 - nestedAverage (framedTransportedForm R γ f 0) j b.1 b.2‖ ≤
        12 * E * levelScale F j * nestedAverage (fun x i => ‖framedTransportedForm R γ f 0 x i‖) j b.1 b.2 := by
  have hLpos := hodd.pos
  have hL2 : (2 : ℝ) ≤ F.blockSide := by exact_mod_cast hL
  have hl0 (j) : 0 ≤ levelScale F j := by unfold levelScale; positivity
  have hm0 := nestedAverage_nonneg (g0 := fun x i => ‖framedTransportedForm R γ f 0 x i‖) (fun _ _ => norm_nonneg _)
  intro j
  induction j with
  | zero =>
    intro _ b _; simp only [nestedAverage, sub_self, norm_zero]; positivity [hl0 0]
  | succ j ih =>
    intro hj c hc; have hjn : j < F.top := by omega
    let g := framedTransportedForm R γ f j; let P := nestedAverage (framedTransportedForm R γ f 0) j
    let m := nestedAverage (fun x i => ‖framedTransportedForm R γ f 0 x i‖) j
    change ‖framedTransportedForm R γ f (j + 1) c.1 c.2 - flatAverage P c‖ ≤
      12 * E * levelScale F (j + 1) * lineBlockAverage m c
    rw [framedTransportedForm_succ R γ f hjn]
    have a1 := norm_parallelAverage_sub_flatAverage_le hodd hjn (mul_nonneg hE (hl0 j)) (hR j hjn) g hc
    have a2 := lineBlockAverage_mono (norm_framedTransportedForm_le R γ f hodd j hjn.le) c
    have a3 : ‖flatAverage g c - flatAverage P c‖ ≤ 12 * E * levelScale F j * lineBlockAverage m c := by
      unfold flatAverage
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), lineBlockAverage_eq,
        mul_left_comm (12 * E * levelScale F j)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr =>
          ih hjn.le _ (lineBond_mem_innerBonds hjn hodd c hc h hh r (Finset.mem_range.1 hr))))
    have hpa : 0 ≤ lineBlockAverage m c := lineBlockAverage_nonneg (hm0 j) c; have hlj := hl0 j
    rw [← ReferenceBounds.levelScale_mul_blockSide hLpos hjn]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (flatAverage g c) _).trans ?_
    nlinarith only [a1, a3, mul_le_mul_of_nonneg_left a2
      (by positivity : 0 ≤ 6 * F.blockSide * (E * levelScale F j)),
      mul_le_mul_of_nonneg_right hL2 (show 0 ≤ E * levelScale F j * lineBlockAverage m c by positivity)]
end Levels
def flatCurl {j : ℕ} (f : F.Site j → Fin 4 → ℍ[ℝ]) (q : F.Site j × Fin 4 × Fin 4) : ℍ[ℝ] :=
  f q.1 q.2.1 + f (q.1 + unitStep j q.2.1) q.2.2 - f (q.1 + unitStep j q.2.2) q.2.1 - f q.1 q.2.2
def subSquareCorner {j : ℕ} (y : F.Site (j + 1)) (μ ν : Fin 4) (h : Fin 4 → ℤ) (a b : ℕ) : F.Site j :=
  refineSite y + siteOfCoords j h + (a : ℤ) • unitStep j μ + (b : ℤ) • unitStep j ν
theorem sum_sum_telescope (A B : ℕ → ℕ → ℍ[ℝ]) (L : ℕ) :
    ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ((A a b - A a (b + 1)) + (B (a + 1) b - B a b)) =
      ∑ a ∈ Finset.range L, (A a 0 - A a L) + ∑ b ∈ Finset.range L, (B L b - B 0 b) := by
  simp only [Finset.sum_add_distrib]; congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_range_sub' (fun b => A a b) L
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_range_sub (fun a => B a b) L
theorem siteOfCoords_zsmul_basisVector {j : ℕ} (k : ℤ) (μ : Fin 4) :
    siteOfCoords (F := F) j (k • basisVector μ) = k • unitStep j μ := by apply GaugeFixing.siteOfCoords_single
theorem subSquareCorner_add_unitStep_left {j : ℕ} (y : F.Site (j + 1)) (μ ν : Fin 4) (h : Fin 4 → ℤ) (a b : ℕ) :
    subSquareCorner y μ ν h a b + unitStep j μ = subSquareCorner y μ ν h (a + 1) b := by
  simp only [subSquareCorner]; push_cast
  rw [add_smul, one_smul]; abel
theorem subSquareCorner_add_unitStep_right {j : ℕ} (y : F.Site (j + 1)) (μ ν : Fin 4) (h : Fin 4 → ℤ) (a b : ℕ) :
    subSquareCorner y μ ν h a b + unitStep j ν = subSquareCorner y μ ν h a (b + 1) := by
  simp only [subSquareCorner]; push_cast
  rw [add_smul, one_smul]; abel
theorem flatCurl_flatAverage {j : ℕ} (hj : j < F.top) (g : F.Site j → Fin 4 → ℍ[ℝ]) (y : F.Site (j + 1)) (μ ν : Fin 4) :
    flatCurl (fun y' i => flatAverage g (y', i)) (y, μ, ν) = (1 / (F.blockSide : ℝ) ^ 4) •
      ∑ h ∈ centredCube F.blockSide, ∑ a ∈ Finset.range F.blockSide, ∑ b ∈ Finset.range F.blockSide,
        flatCurl g (subSquareCorner y μ ν h a b, μ, ν) := by
  simp only [flatCurl, flatAverage, lineBond]
  rw [← smul_add, ← smul_sub, ← smul_sub]; congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  let A (a b : ℕ) := g (subSquareCorner y μ ν h a b) μ
  let B (a b : ℕ) := g (subSquareCorner y μ ν h a b) ν
  refine Eq.trans ?_ ((sum_sum_telescope A B F.blockSide).symm.trans ?_)
  · have shift (i : Fin 4) : refineSite (y + unitStep (j + 1) i) + siteOfCoords j h =
        refineSite y + siteOfCoords j h + (F.blockSide : ℤ) • unitStep j i := by
      rw [refineSite_add_unitStep hj, siteOfCoords_zsmul_basisVector, add_right_comm]
    have commute (r : ℕ) : refineSite y + siteOfCoords j h + (F.blockSide : ℤ) • unitStep j ν +
        (r : ℤ) • unitStep j μ = refineSite y + siteOfCoords j h + (r : ℤ) • unitStep j μ +
        (F.blockSide : ℤ) • unitStep j ν := add_right_comm _ _ _
    simp only [shift, commute, A, B, subSquareCorner, Nat.cast_zero, zero_smul, add_zero, Finset.sum_sub_distrib]
    abel
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [A, B, subSquareCorner_add_unitStep_left, subSquareCorner_add_unitStep_right]; abel
/-- Compare the sizes in either direction. The three transports contain one, three and four factors. -/
theorem abs_norm_flatCurl_sub_le {j : ℕ} {D : Finset F.Cell} (γ : F.Site 0 → UnitQuaternion)
    (Y : F.GaugeField j) (f : F.Site j → Fin 4 → ℍ[ℝ]) {ε : ℝ}
    (hY : ∀ x i, x ∈ sitesOfCells D j → x + unitStep j i ∈ sitesOfCells D j →
      ‖((frameField γ Y x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    {q : F.Site j × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes D j) :
    |‖flatCurl (frameForm γ f) q‖ - ‖covariantCurlAt Y f q‖| ≤
      ε * (2 * ‖f (q.1 + unitStep j q.2.1) q.2.2‖ + 6 * ‖f (q.1 + unitStep j q.2.2) q.2.1‖ + 8 * ‖f q.1 q.2.2‖) := by
  have e : ‖covariantCurlAt (frameField γ Y) (frameForm γ f) q‖ = ‖covariantCurlAt Y f q‖ := by
    rw [covariantCurlAt_frameField, BlockLines.norm_adjointAction]
  have hb (b) (h : b ∈ innerBonds D j) : ‖(frameField γ Y b.1 b.2 : ℍ[ℝ]) - 1‖ ≤ ε :=
    hY _ _ (ChartCoordinates.innerBonds_ends h).1 (ChartCoordinates.innerBonds_ends h).2
  obtain ⟨b₁, b₂, b₃, b₄⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hq
  rw [← e, abs_sub_comm]
  have h := BlockLines.norm_conjugatedLoop_sub_le _ _ _ _
    (frameForm γ f q.1 q.2.1) (frameForm γ f (q.1 + unitStep j q.2.1) q.2.2)
    (frameForm γ f (q.1 + unitStep j q.2.2) q.2.1) (frameForm γ f q.1 q.2.2) (hb _ b₁) (hb _ b₂) (hb _ b₃) (hb _ b₄)
  simp only [frameForm, BlockLines.norm_adjointAction] at h; exact (abs_norm_sub_norm_le _ _).trans h
theorem subSquareCorner_mem_sitesOfCells {D : Finset F.Cell} (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top)
    {y : F.Site (j + 1)} {μ ν : Fin 4} (c1 : y ∈ sitesOfCells D (j + 1)) (c2 : y + unitStep (j + 1) μ ∈
    sitesOfCells D (j + 1)) (c3 : y + unitStep (j + 1) ν ∈ sitesOfCells D (j + 1)) (c4 : y + unitStep
    (j + 1) μ + unitStep (j + 1) ν ∈ sitesOfCells D (j + 1)) {h : Fin 4 → ℤ} (hh : h ∈ centredCube F.blockSide)
    {a b : ℕ} (ha : a ≤ F.blockSide) (hb : b ≤ F.blockSide) : subSquareCorner y μ ν h a b ∈ sitesOfCells D j := by
  -- Sweep the two adjacent blocks in each direction, first along μ, then ν.
  have row {w : F.Site (j + 1)} (hw : w ∈ sitesOfCells D (j + 1))
      (hw' : w + unitStep (j + 1) ν ∈ sitesOfCells D (j + 1)) (g) (hg : g ∈ centredCube F.blockSide) :
      refineSite w + siteOfCoords j g + (b : ℤ) • unitStep j ν ∈ sitesOfCells D j := by
    rw [← siteOfCoords_zsmul_basisVector, add_assoc, ← siteOfCoords_add]
    exact BlockLines.refineSite_add_mem_of_mem_twoBlockHull hj hodd w ν hw hw' _
      (BlockLines.add_smul_basisVector_mem_twoBlockHull hg ν hb)
  unfold subSquareCorner
  rw [← siteOfCoords_zsmul_basisVector (a : ℤ), add_assoc (refineSite y), ← siteOfCoords_add]
  exact LocalQuarticNorms.refineSite_mem_of_mem_twoBlockHull (y := y) (P := fun x => x + (b : ℤ) • unitStep j ν ∈
    sitesOfCells D j) hj hodd (BlockLines.add_smul_basisVector_mem_twoBlockHull hh μ ha) (row c1 c3) (row c2 c4)
theorem subSquare_mem_innerPlaquettes {D : Finset F.Cell} (hodd : Odd F.blockSide) {j : ℕ} (hj : j < F.top)
    {q : F.Site (j + 1) × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes D (j + 1)) {h : Fin 4 → ℤ}
    (hh : h ∈ centredCube F.blockSide) {a b : ℕ} (ha : a < F.blockSide) (hb : b < F.blockSide) :
    (subSquareCorner q.1 q.2.1 q.2.2 h a b, q.2.1, q.2.2) ∈ innerPlaquettes D j := by
  obtain ⟨h1, hlt, hc⟩ := Finset.mem_filter.1 hq
  obtain ⟨c1, c2, c3, c4⟩ := ColdBelowTop.plaquetteCorners_mem hq
  have hs : ∀ a' b' : ℕ, a' ≤ F.blockSide → b' ≤ F.blockSide → subSquareCorner q.1 q.2.1 q.2.2 h a' b' ∈
    sitesOfCells D j := fun a' b' ha' hb' => subSquareCorner_mem_sitesOfCells hodd hj c1 c2 c3 c4 hh ha' hb'
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs a b ha.le hb.le, by simp⟩, hlt, fun x hx => ?_⟩
  simp only [plaquetteCorners, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact hs a b ha.le hb.le
  · rw [subSquareCorner_add_unitStep_left]; exact hs _ _ ha hb.le
  · rw [subSquareCorner_add_unitStep_right]; exact hs _ _ ha.le hb
  · rw [subSquareCorner_add_unitStep_left, subSquareCorner_add_unitStep_right]; exact hs _ _ ha hb
theorem sum_flatCurl_flatAverage_sq_le (hodd : Odd F.blockSide) (D : Finset F.Cell)
    {j : ℕ} (hj : j < F.top) (g : F.Site j → Fin 4 → ℍ[ℝ]) : ∑ q ∈ innerPlaquettes D (j + 1),
    ‖flatCurl (fun y i => flatAverage g (y, i)) q‖ ^ 2 ≤ ∑ q ∈ innerPlaquettes D j, ‖flatCurl g q‖ ^ 2 := by
  have hLpos := hodd.pos
  set W : F.Site j × Fin 4 × Fin 4 → ℝ := fun q => ‖flatCurl g q‖ with hW
  set I : Finset ((Fin 4 → ℤ) × ℕ × ℕ) :=
    centredCube F.blockSide ×ˢ (Finset.range F.blockSide ×ˢ Finset.range F.blockSide) with hI
  have hcard : (I.card : ℝ) = (F.blockSide : ℝ) ^ 6 := by
    rw [hI, Finset.card_product, Finset.card_product, card_centredCube hodd, Finset.card_range]
    push_cast; ring
  set pt : F.Site (j + 1) × Fin 4 × Fin 4 → (Fin 4 → ℤ) × ℕ × ℕ → F.Site j × Fin 4 × Fin 4 :=
    fun q i => (subSquareCorner q.1 q.2.1 q.2.2 i.1 i.2.1 i.2.2, q.2.1, q.2.2) with hpt
  have hone (q) (_hq : q ∈ innerPlaquettes D (j + 1)) : ‖flatCurl (fun y i => flatAverage g (y, i)) q‖ ^ 2 ≤
        (1 / (F.blockSide : ℝ) ^ 2) * ∑ i ∈ I, W (pt q i) ^ 2 := by
    have hA : ‖flatCurl (fun y i => flatAverage g (y, i)) q‖ ≤ (1 / (F.blockSide : ℝ) ^ 4) * ∑ i ∈ I, W (pt q i) := by
      obtain ⟨y, μ, ν⟩ := q
      rw [flatCurl_flatAverage hj, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [hI, Finset.sum_product, hW, hpt] using norm_sum_le I (fun i => flatCurl g (pt (y, μ, ν) i))
    refine (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans ?_; rw [mul_pow]
    have h3 := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => W (pt q i)); rw [hcard] at h3
    exact (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (1 / (F.blockSide : ℝ) ^ 4) ^ 2)).trans_eq (by field_simp)
  have hab (a) (ha : a ∈ Finset.range F.blockSide) (b) (hb : b ∈ Finset.range F.blockSide) : ∑ q ∈ innerPlaquettes D
    (j + 1), ∑ h ∈ centredCube F.blockSide, W (pt q (h, a, b)) ^ 2 ≤ ∑ q ∈ innerPlaquettes D j, W q ^ 2 := by
    have ha' := Finset.mem_range.1 ha; have hb' := Finset.mem_range.1 hb
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun x : (F.Site (j + 1) × Fin 4 × Fin 4) × (Fin 4 → ℤ) => pt x.1 (x.2, a, b))
        (innerPlaquettes D (j + 1) ×ˢ centredCube F.blockSide : Finset _) := fun ⦃x⦄ hx ⦃x'⦄ hx' e => by
      have h1 := Finset.mem_product.1 (Finset.mem_coe.1 hx)
      have h2 := Finset.mem_product.1 (Finset.mem_coe.1 hx')
      simp only [hpt] at e; obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e2; simp only at e1 e3 e4
      simp only [subSquareCorner] at e1; rw [e3, e4] at e1
      have e5 := add_right_cancel (add_right_cancel e1)
      obtain ⟨i1, i2⟩ := refineSite_add_injective hj hodd x.1.1 x'.1.1 x.2 x'.2 h1.2 h2.2 e5
      exact Prod.ext (Prod.ext i1 (Prod.ext e3 e4)) i2
    refine FinitePowerEstimates.sum_comp_le_of_injOn (g := fun q => W q ^ 2) hinj ?_ (fun _ _ => sq_nonneg _)
    intro x hx; obtain ⟨hq, hh⟩ := Finset.mem_product.mp hx
    exact subSquare_mem_innerPlaquettes hodd hj hq hh ha' hb'
  refine (Finset.sum_le_sum hone).trans ?_; rw [← Finset.mul_sum]
  let J := Finset.range F.blockSide ×ˢ Finset.range F.blockSide
  have layer (i : ℕ × ℕ) (hi : i ∈ J) : ∑ q ∈ innerPlaquettes D (j + 1), ∑ h ∈ centredCube F.blockSide, W (pt q (h,
    i)) ^ 2 ≤ ∑ q ∈ innerPlaquettes D j, W q ^ 2 := hab _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2
  have hsum := Finset.sum_le_card_nsmul _ _ _ layer; rw [Finset.sum_comm] at hsum
  simp only [J, Finset.card_product, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] at hsum
  have swap (q) : ∑ i ∈ I, W (pt q i) ^ 2 = ∑ i ∈ J, ∑ h ∈ centredCube F.blockSide, W (pt q (h, i)) ^ 2 := by
    rw [hI, Finset.sum_product, Finset.sum_comm]
  simp only [swap]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (F.blockSide : ℝ) ^ 2)).trans_eq (by field_simp <;> ring)
theorem sum_flatCurl_flatTransported_sq_le_through_top (hodd : Odd F.blockSide)
    (D : Finset F.Cell) (g0 : F.Site 0 → Fin 4 → ℍ[ℝ]) : ∀ j, j ≤ F.top →
    ∑ q ∈ innerPlaquettes D j, ‖flatCurl (nestedAverage g0 j) q‖ ^ 2 ≤
      ∑ q ∈ innerPlaquettes D 0, ‖flatCurl g0 q‖ ^ 2 := fun j => by
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    exact fun hj => (sum_flatCurl_flatAverage_sq_le hodd D (by omega) (nestedAverage g0 j)).trans (ih (by omega))
/-- Each bond meets at most two plaquettes per transverse direction. -/
theorem _root_.YangMills.Construction.TopAverageCurl.sum_plaquette_edges_le_six {j : ℕ}
    (S : Finset F.Cell) (g : F.Site j × Fin 4 → ℝ) (hg : ∀ b, 0 ≤ g b) : ∑ p ∈ innerPlaquettes S j,
      (g (p.1, p.2.1) + g (p.1 + unitStep j p.2.1, p.2.2) + g (p.1 + unitStep j p.2.2, p.2.1) + g (p.1, p.2.2)) ≤
      6 * ∑ b ∈ innerBonds S j, g b := by
  have h := PlaquetteIncidence.sum_ordered_edges_le (unitStep j) (innerPlaquettes S j) (innerBonds S j)
    g hg (fun _ hp => (Finset.mem_filter.1 hp).2.1) (fun _ hp => ColdBelowTop.plaquette_edges_mem_innerBonds hp)
  norm_num at h; exact h

theorem sqrt_sum_flatCurl_frameForm_sq_le {D : Finset F.Cell}
    (γ : F.Site 0 → UnitQuaternion) (Y : F.GaugeField 0) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    {ε E A B : ℝ} (hE : 0 ≤ E) (hεN : ε * (F.blockSide : ℝ) ^ F.top = E) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hR : ∀ x i, x ∈ sitesOfCells D 0 → x + unitStep 0 i ∈ sitesOfCells D 0 →
      ‖((frameField γ Y x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (hcard : ((innerBonds D 0).card : ℝ) ≤ 324 * ((F.blockSide : ℝ) ^ F.top) ^ 4)
    (hA : ∑ q ∈ innerPlaquettes D 0, ‖covariantCurlAt Y f q‖ ^ 2 ≤ A ^ 2)
    (hB : ∑ b ∈ innerBonds D 0, ‖f b.1 b.2‖ ^ 4 ≤ B ^ 4) :
    Real.sqrt (∑ q ∈ innerPlaquettes D 0, ‖flatCurl (frameForm γ f) q‖ ^ 2) ≤ A + 106 * E * B := by
  let G (b : F.Site 0 × Fin 4) := ‖f b.1 b.2‖
  let N := (F.blockSide : ℝ) ^ F.top
  let err (q : F.Site 0 × Fin 4 × Fin 4) := ε *
    (2 * G (q.1 + unitStep 0 q.2.1, q.2.2) + 6 * G (q.1 + unitStep 0 q.2.2, q.2.1) + 8 * G (q.1, q.2.2))
  have hsum : ∑ b ∈ innerBonds D 0, G b ^ 2 ≤ 18 * N ^ 2 * B ^ 2 := by
    have h := CoordinateSeminorms.sum_sq_le_of_fourth_moment _ G (M := 18 * N ^ 2) (by positivity)
      (hcard.trans_eq (by unfold N; ring)) hB
    rwa [show B ^ 4 = (B ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
  have hedges := TopAverageCurl.sum_plaquette_edges_le_six D (fun b => G b ^ 2) (fun _ => sq_nonneg _)
  have hpoint (q : F.Site 0 × Fin 4 × Fin 4) :
      err q ^ 2 ≤ ε ^ 2 * 104 * PlaquetteIncidence.edgeSum (unitStep 0) (fun b => G b ^ 2) q := by
    have cs (a b c d : ℝ) : (2 * b + 6 * c + 8 * d) ^ 2 ≤ 104 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      linarith only [sq_nonneg a, sq_nonneg (6 * b - 2 * c), sq_nonneg (8 * b - 2 * d), sq_nonneg (8 * c - 6 * d)]
    unfold err PlaquetteIncidence.edgeSum
    rw [mul_pow, mul_assoc (ε ^ 2)]; exact mul_le_mul_of_nonneg_left (cs _ _ _ _) (sq_nonneg _)
  refine (CoordinateSeminorms.sqrt_sum_sq_le_add (innerPlaquettes D 0)
    (fun q => ‖flatCurl (frameForm γ f) q‖) (fun q => ‖covariantCurlAt Y f q‖) err
    (fun _ _ => norm_nonneg _) (fun q hq => sub_le_iff_le_add'.mp (abs_le.mp
      (abs_norm_flatCurl_sub_le γ Y f hR hq)).2)).trans (add_le_add (Real.sqrt_le_iff.mpr ⟨hA0, hA⟩) ?_)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, (Finset.sum_le_sum fun q _ => hpoint q).trans ?_⟩
  rw [← Finset.mul_sum, ← hεN]
  refine (mul_le_mul_of_nonneg_left (hedges.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))
    (by positivity)).trans ?_
  unfold N; linarith only [sq_nonneg (ε * (F.blockSide : ℝ) ^ F.top * B)]
theorem norm_covariantCurlAt_level_le (hodd : Odd F.blockSide) (hL : 2 ≤ F.blockSide)
    (R : F.FieldChain) (γ : F.Site 0 → UnitQuaternion) {D : Finset F.Cell} {E : ℝ} (hE : 0 ≤ E)
    (hR : ∀ j, j < F.top → ∀ x i, x ∈ sitesOfCells D j → x + unitStep j i ∈ sitesOfCells D j →
      ‖((frameField γ (R j) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ E * levelScale F j)
    (hcard : ((innerBonds D 0).card : ℝ) ≤ 324 * ((F.blockSide : ℝ) ^ F.top) ^ 4) (f : F.Site 0 → Fin 4 → ℍ[ℝ])
    {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∑ q ∈ innerPlaquettes D 0, ‖covariantCurlAt (R 0) f q‖ ^ 2 ≤ A ^ 2)
    (hB : ∑ b ∈ innerBonds D 0, ‖f b.1 b.2‖ ^ 4 ≤ B ^ 4) {k : ℕ} (hk : k ≤ F.top)
    (hAt : ∀ x i, x ∈ sitesOfCells D k → x + unitStep k i ∈ sitesOfCells D k →
      ‖((frameField γ (R k) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 3 * E)
    {q : F.Site k × Fin 4 × Fin 4} (hq : q ∈ innerPlaquettes D k) :
    ‖covariantCurlAt (R k) (transportedForm R f k) q‖ ≤ A + 202 * E * B := by
  have hLr : (0 : ℝ) < F.blockSide := by exact_mod_cast hodd.pos
  have hln : levelScale F 0 * (F.blockSide : ℝ) ^ F.top = 1 := by
    rw [levelScale, Nat.sub_zero, ← mul_pow, one_div, inv_mul_cancel₀ hLr.ne', one_pow]
  set G := framedTransportedForm R γ f with hG
  set P := nestedAverage (G 0) with hP
  set m := nestedAverage (fun x i => ‖G 0 x i‖) with hm
  have hGn (x i) : ‖G 0 x i‖ = ‖f x i‖ := BlockLines.norm_adjointAction _ _
  have hbot := sqrt_sum_flatCurl_frameForm_sq_le γ (R 0) f hE (ε := E * levelScale F 0)
    (by rw [mul_assoc, hln, mul_one]) hA0 hB0 (hR 0 (Nat.succ_pos _)) hcard hA hB
  have hP1 : ‖flatCurl (P k) q‖ ≤ A + 106 * E * B :=
    (Real.le_sqrt_of_sq_le ((Finset.single_le_sum (f := fun q' => ‖flatCurl (P k) q'‖ ^ 2)
      (fun _ _ => sq_nonneg _) hq).trans (sum_flatCurl_flatTransported_sq_le_through_top hodd D (G 0) k hk))).trans hbot
  obtain ⟨b1, b2, b3, b4⟩ := BlockAverages.ColdBelowTop.plaquette_edges_mem_innerBonds hq
  have hm0 := nestedAverage_nonneg (g0 := fun x i => ‖G 0 x i‖) (fun _ _ => norm_nonneg _)
  have hmB (b) (hb : b ∈ innerBonds D k) : m k b.1 b.2 ≤ B := by
    have h1 := Finset.single_le_sum (f := fun b' : F.Site k × Fin 4 => m k b'.1 b'.2 ^ 4) (fun _ _ => by positivity) hb
    have h2 := sum_nestedAverage_pow_four_le hodd D (g0 := fun x i => ‖G 0 x i‖) (fun _ _ => norm_nonneg _) k hk
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hB0 (h1.trans (h2.trans (by simpa only [hGn] using hB)))
  have hGB (b) (hb : b ∈ innerBonds D k) : ‖transportedForm R f k b.1 b.2‖ ≤ B := by
    have h := (norm_framedTransportedForm_le R γ f hodd k hk b.1 b.2).trans (hmB b hb)
    rwa [framedTransportedForm, frameForm, BlockLines.norm_adjointAction] at h
  have hGP (b) (hb : b ∈ innerBonds D k) : ‖G k b.1 b.2 - P k b.1 b.2‖ ≤ 12 * E * B := by
    refine ((norm_framedTransportedForm_sub_flat_le_through_top R γ f hodd hL hE hR k hk) b hb).trans ?_
    rw [mul_assoc (12 * E)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hm0 _ _ _)
      (ReferenceBounds.levelScale_le_one hodd k)).trans (hmB b hb)) (by positivity)
  have hflat : ‖flatCurl (G k) q‖ ≤ A + 154 * E * B := by
    have h := BlockLines.norm_circulation_le
      (G k q.1 q.2.1) (G k (q.1 + unitStep k q.2.1) q.2.2) (G k (q.1 + unitStep k q.2.2) q.2.1) (G k q.1 q.2.2)
      (P k q.1 q.2.1) (P k (q.1 + unitStep k q.2.1) q.2.2) (P k (q.1 + unitStep k q.2.2) q.2.1) (P k q.1 q.2.2)
    exact h.trans ((add_le_add (add_le_add (add_le_add (add_le_add hP1 (hGP _ b1))
      (hGP _ b2)) (hGP _ b3)) (hGP _ b4)).trans_eq (by ring))
  have he := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hGB _ b2) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (hGB _ b3) (by norm_num : (0 : ℝ) ≤ 6)))
    (mul_le_mul_of_nonneg_left (hGB _ b4) (by norm_num : (0 : ℝ) ≤ 8))) (by positivity : 0 ≤ 3 * E)
  change ‖flatCurl (frameForm γ (transportedForm R f k)) q‖ ≤ _ at hflat
  linarith only [((abs_le.mp (abs_norm_flatCurl_sub_le γ (R k) (transportedForm R f k) hAt hq)).1), he, hflat]
end CarriedCurl

namespace SmallChartBounds
open BlockAverages BlockLines BlockWeights PlaquetteExpansion
theorem chartBondMisfit_of_lt_top (R : F.FieldChain) (U : ChainChart F) (V : F.GaugeField F.top) {j : ℕ}
    (hj : j + 1 < F.top) (c : F.Site (j + 1) × Fin 4) :
    chartBondMisfit R U V j c = expUnit (U.coarse j c.1 c.2) * referenceDefect R j c := by
  rw [chartBondMisfit, ChartCoordinates.chartChain_of_lt R U V hj, ChartCoordinates.chartChain_of_lt R U V (show j < F.top by omega)]
  simp only [chartField, chartGauge]; group
end SmallChartBounds
open SmallChartBounds BlockAverages BlockLines BlockWeights PlaquetteExpansion
theorem SmallChartBounds.chartGap_le_of_local {F : BlockFrame} (hodd : Odd F.blockSide)
    {S : Finset F.Cell} {R : F.FieldChain} {U : ChainChart F} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z ∈ S, ∀ j, j < F.top → ∑ b ∈ bondsOver S {z} j, normSubOne (chartGap R U j b.1 b.2) ^ 4 ≤ B ^ 4)
    (j) (hj : j < F.top) (b) (hb : b ∈ innerBonds S j) : normSubOne (chartGap R U j b.1 b.2) ≤ B := by
  have hb' : b ∈ bondsOver S {enclosingCell b.1} j := Finset.mem_filter.2 ⟨hb, by simp⟩
  exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hB
    ((Finset.single_le_sum (f := fun c : F.Site j × Fin 4 => normSubOne (chartGap R U j c.1 c.2) ^ 4)
      (fun _ _ => by positivity) hb').trans (h _ (enclosingCell_mem hodd (ChartCoordinates.innerBonds_ends hb).1) j hj))

/-- Below the top, the polar factor cancels. The local norm bounds the coarse
coordinate directly and no stationarity assumption is needed. -/
theorem BlockAverages.twistedTopLocalBoundsStatement_holds (hB : referenceBoundsStatement)
    (hG : levelGapNearCellStatement) (hT : topMisfitNearCellStatement) : twistedTopLocalBoundsStatement := by
  intro θ δ Ca hδ hδ8 hCa; obtain ⟨D, cb, Lb, hD, hcb, href⟩ := hB
  obtain ⟨G, hG, Lg, gap⟩ := hG
  obtain ⟨T, hT, Lt, top⟩ := hT; refine ⟨Lb + Lg + Lt, fun L hL hge => ?_⟩
  obtain ⟨cg, hcg, gap⟩ := gap L hL (by omega); obtain ⟨ct, hct, top⟩ := top L hL (by omega)
  let E := 2 * Ca
  have hE : 0 < E := by unfold E; positivity
  let C := max (G * E) (max (E + D) (1 + T * (1 + E)))
  refine ⟨min cb (min (min cg ct) (min cg ct / E)), C, by positivity,
    lt_of_lt_of_le (by positivity : 0 < G * E) (le_max_left _ _), ?_⟩
  intro F m S hFL hamb hm hreg s V v hs hsc hcold hv U hw; subst L
  let R := referenceFieldChain S V
  simp only [le_min_iff] at hsc; obtain ⟨hsb, ⟨hsg, hst⟩, hsE⟩ := hsc
  have hlim : E * s ≤ min cg ct := (le_div_iff₀' hE).mp hsE
  have hN (z) (hz : z ∈ S) : localNorm S R U (oneSiteWeights F) z ≤ E * s := by
    exact WeightedChartBound.local_le hw hδ.le hδ8 hz
  refine ⟨@fun j hj b hb => ?_, @fun j hj b hb => ?_⟩
  · have h := chartGap_le_of_local (S := S) (R := R) (U := U) hL (show 0 ≤ G * (E * s) by positivity)
      (fun z hz k hk => (gap F m S rfl hamb hm hreg s V hs hsg hcold U z (E * s) hz (by positivity)
        (le_of_le_min_left hlim) (hN z hz) k hk).2) j hj b hb
    rw [← mul_assoc G E s] at h; exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
  · have hz := enclosingCell_mem hL (ChartCoordinates.innerBonds_ends hb).1
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hlow
    · have h := top F m S rfl hamb hm hreg s V hs hst hcold U (enclosingCell b.1) (E * s) hz (by positivity)
        (le_of_le_min_right hlim) (hN _ hz) b (Finset.mem_filter.2 ⟨hb, by simp⟩)
      refine (TwistedTop.topMisfit_rotatedField_le R U V v hv b).trans ((add_le_add le_rfl h).trans ?_)
      exact le_trans (le_of_eq (by ring : s + T * (s + E * s) = (1 + T * (1 + E)) * s))
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs.le)
    · have hj' : j + 1 < F.top := Nat.lt_succ_of_le hlow
      have hco := (BlockWeights.coarse_norm_le_localNorm R U (oneSiteWeights F) hj' hb hz le_rfl).trans (hN _ hz)
      have hdef := (href F m S hL (by omega) hamb hm hreg s V hs hsb hcold).2.2.1 j hj' b hb
      have hl : levelScale F (j + 1) ^ 3 ≤ 1 := by
        unfold levelScale
        exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity)
          ((div_le_one (by exact_mod_cast hL.pos)).2 (by exact_mod_cast hL.pos)))
      rw [chartBondMisfit_of_lt_top _ _ _ hj']
      refine (norm_coe_mul_sub_one_le _ _).trans ((add_le_add
        ((GaugeFixing.expUnit_dist_one_le (U.coarse j b.1 b.2)).trans hco)
        (hdef.trans (mul_le_of_le_one_right (by positivity) hl))).trans ?_)
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs.le

theorem SmallChartBounds.defect_below_top {F : BlockFrame} {S : Finset F.Cell} (hL : Odd F.blockSide)
    (R : F.FieldChain) (U : ChainChart F) {j : ℕ} (hj : j < F.top) {ε D : ℝ} (hD : 0 ≤ D)
    (hW : ∀ b ∈ innerBonds S j, normSubOne (chartGap R U j b.1 b.2) ≤ ε) {q : F.Site j × Fin 4 × Fin 4}
    (hq : q ∈ innerPlaquettes S j) (hR : plaquetteDefect (R j) q ≤ D * levelScale F j ^ 2) :
    plaquetteDefect (chartField R U j) q ≤ 4 * ε + D / (F.blockSide : ℝ) ^ 2 := by
  have hL1 : 1 ≤ F.blockSide := hL.pos
  have hside : (F.blockSide : ℝ) ≤ (F.blockSide : ℝ) ^ (F.top-j) := le_self_pow₀ (by exact_mod_cast hL1) (by omega)
  have hden := one_div_le_one_div_of_le (by positivity) hside
  let X := chartField R U j
  have hedge (b) (hb : b ∈ innerBonds S j) : normSubOne (X b.1 b.2 * (R j b.1 b.2)⁻¹) ≤ ε := hW b hb
  have he : plaquetteDefect X q ≤ 4 * ε + plaquetteDefect (R j) q := by
    obtain ⟨h1, h2, h3, h4⟩ := ColdBelowTop.plaquette_edges_mem_innerBonds hq; obtain ⟨x, i, k⟩ := q
    unfold plaquetteDefect
    rw [plaquetteHolonomy_eq_four_edges, plaquetteHolonomy_eq_four_edges,
      four_mul_eq_conj_mul _ _ _ _ (R j x i) (R j (x + unitStep j i) k) (R j (x + unitStep j k) i) (R j x k)]
    have hmul (a b : UnitQuaternion) : normSubOne (a * b) ≤ normSubOne a + normSubOne b := norm_coe_mul_sub_one_le _ _
    refine (norm_coe_mul_sub_one_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_coe_mul_sub_one_le _ _).trans ?_
    have hh := add_le_add (add_le_add (add_le_add (hedge _ h1) (hedge _ h2)) (hedge _ h3)) (hedge _ h4)
    rw [show 4 * ε = ε + ε + ε + ε by ring]; refine le_trans (b := _ + _ + _ + _) ?_ hh
    refine add_le_add ((hmul _ _).trans (add_le_add ((hmul _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_
    all_goals simp only [normSubOne, norm_coe_inv_sub_one, norm_coe_conj_sub_one, le_refl]
  refine he.trans (add_le_add le_rfl (hR.trans ?_))
  rw [levelScale, div_pow, one_pow, ← mul_one_div D]
  exact mul_le_mul_of_nonneg_left (by simpa [div_pow] using pow_le_pow_left₀ (by positivity) hden 2) hD

end YangMills.Construction

namespace YangMills.Construction.PatchAverage
open BlockAverages BlockLines CarriedCurl ChartCoordinates
theorem patchNestedAverage_holds (hB : referenceBoundsStatement) : patchNestedAverageStatement := by
  obtain ⟨C, c, L, hC, hc, hB⟩ := hB; refine ⟨12 * C, c, max L 2, by positivity, hc, ?_⟩
  intro F m S hodd hL hamb hm hreg s V hs hsc hcold z hz u k hk b hb hb1 hb2
  obtain ⟨hL₁, hL₂⟩ := max_le_iff.mp hL
  let R := referenceFieldChain S V; let γ := fun x => (GaugeMap.frameChange S V z x)⁻¹
  let f := fun x i => (u x i : ℍ[ℝ]); let D := cellBall S z 10
  have hR (j) (hj : j < F.top) (x) (i) (h1 : x ∈ sitesOfCells D j) (h2 : x + unitStep j i ∈ sitesOfCells D j) :
      ‖((frameField γ (R j) x i : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ C * s * levelScale F j :=
    ReferenceBounds.on_cellBall hamb hodd (hB F m S hodd hL₁ hamb hm hreg s V hs hsc hcold).1 j hj z hz (x, i)
      (mem_innerBonds h1 h2)
  obtain ⟨h1, h2⟩ := innerBonds_ends hb
  have h := norm_framedTransportedForm_sub_flat_le_through_top R γ f hodd hL₂ (by positivity : 0 ≤ C * s)
    hR k hk b (mem_innerBonds (mem_sitesOfCells_of_enclosingCell_mem hodd h1 hb1)
      (mem_sitesOfCells_of_enclosingCell_mem hodd h2 hb2))
  have hnorm : (fun x i => ‖framedTransportedForm R γ f 0 x i‖) = fun x i => ‖f x i‖ :=
    funext fun x => funext fun i => BlockLines.norm_adjointAction _ _
  have hlin : framedTransportedForm R γ f k = patchFrameForm S V z (linearPart R (baseOnlyChart u) k) := by
    unfold framedTransportedForm f; rw [transportedForm_eq_linearPart_of_fine]; rfl
  rwa [hnorm, hlin, ← mul_assoc (12 : ℝ) C s] at h
end YangMills.Construction.PatchAverage
end
