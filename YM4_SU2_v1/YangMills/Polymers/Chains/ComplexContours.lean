import YangMills.Polymers.Contours.MirrorOfABox
import YangMills.Polymers.Chains.RatesOfTheTerms
import YangMills.Minimizers.Chains.SliceNormAgainstTheForm
open scoped Quaternion Classical
noncomputable section
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.BlockAverages
namespace SymmetryTransport
def linearPart (g : CubicSymmetry) (h : LatticeFractionalIntegration.Lattice4) :
    LatticeFractionalIntegration.Lattice4 := fun i => g.sign i * h (g.perm i)
def symmInv (g : CubicSymmetry) : CubicSymmetry :=
  ⟨g.perm⁻¹, fun i => g.sign (g.perm⁻¹ i), fun i => - (g.sign (g.perm⁻¹ i) * g.shift (g.perm⁻¹ i))⟩
theorem intCast_eq_of_symmetry {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) (i i' : Fin 4) {a b : ℤ}
    (h : (a : ZMod (F.period j i')) = (b : ZMod (F.period j i'))) :
    (a : ZMod (F.period j i)) = (b : ZMod (F.period j i)) := by
  have e : F.period j i = F.period j i' := by simp only [hg.2 i i', BlockFrame.period]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢; rwa [e]
theorem sign_mul_self {g : CubicSymmetry} (hg : g.IsSymmetry F) (i : Fin 4) : g.sign i * g.sign i = 1 := by
  rcases hg.1 i with h | h <;> rw [h] <;> norm_num
theorem actSite_add {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) (x : F.Site j)
    (h : LatticeFractionalIntegration.Lattice4) :
    g.actSite j (x + siteOfCoords j h) = g.actSite j x + siteOfCoords j (linearPart g h) := funext fun i => by
  have e := intCast_eq_of_symmetry hg j i (g.perm i) (siteCoords_add_cast x h (g.perm i))
  simp only [CubicSymmetry.actSite, linearPart, siteOfCoords, Pi.add_apply] at e ⊢
  push_cast at e ⊢; exact e.symm ▸ (by ring)
theorem symmInv_actSite {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) (x : F.Site j) :
    (symmInv g).actSite j (g.actSite j x) = x := funext fun i => by
  have hι : g.perm (g.perm⁻¹ i) = i := by simp
  have e := intCast_eq_of_symmetry hg j i (g.perm⁻¹ i) (siteCoords_cast (F := F) (j := j)
    (fun k => g.sign k * siteCoords x (g.perm k) + (F.blockSide : ℤ) ^ (F.top - j) * g.shift k) (g.perm⁻¹ i))
  have hs : ((g.sign (g.perm⁻¹ i) : ℤ) : ZMod (F.period j i)) *
      ((g.sign (g.perm⁻¹ i) : ℤ) : ZMod (F.period j i)) = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod (F.period j i))) (sign_mul_self hg (g.perm⁻¹ i))
  simp only [CubicSymmetry.actSite, symmInv, siteOfCoords, hι] at e ⊢
  push_cast at e ⊢; rw [e, ← LumpContours.BlockLevels.siteCoords_cast x i]
  linear_combination (((siteCoords x i : ℤ) : ZMod (F.period j i))) * hs
theorem symmInv_isSymmetry {g : CubicSymmetry} (hg : g.IsSymmetry F) : (symmInv g).IsSymmetry F :=
  ⟨fun i => hg.1 _, hg.2⟩
theorem symmInv_symmInv {g : CubicSymmetry} (hg : g.IsSymmetry F) : symmInv (symmInv g) = g := by
  obtain ⟨p, s, t⟩ := g; have hs (i) : s i * s i = 1 := sign_mul_self (g := ⟨p, s, t⟩) hg i
  simp only [symmInv, _root_.inv_inv, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_apply_apply,
    mul_neg, neg_neg, ← mul_assoc, hs, one_mul]
theorem actSite_symmInv {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) (y : F.Site j) :
    g.actSite j ((symmInv g).actSite j y) = y := by
  have := symmInv_actSite (symmInv_isSymmetry hg) j y; rwa [symmInv_symmInv hg] at this
theorem actSite_injective {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) :
    Function.Injective (g.actSite (F := F) j) := Function.LeftInverse.injective (symmInv_actSite hg j)
def mapStep (g : CubicSymmetry) (st : PathStep) : PathStep :=
  (g.perm.symm st.1, if g.sign (g.perm.symm st.1) = 1 then st.2 else !st.2)
theorem linearPart_stepDisplacement {g : CubicSymmetry} (hg : g.IsSymmetry F) (st : PathStep) :
    linearPart g (FlatPairing.stepDisplacement st) = FlatPairing.stepDisplacement (mapStep g st) := by
  obtain ⟨k, b⟩ := st
  funext i; rcases (open Classical in Decidable.em (i = g.perm.symm k)) with rfl | h
  · have hp : g.perm (g.perm.symm k) = k := by simp
    rcases hg.1 (g.perm.symm k) with hs | hs <;> cases b <;>
      simp [linearPart, FlatPairing.stepDisplacement, mapStep, LatticeFractionalIntegration.basisVector, hs, hp]
  · have hp : g.perm i ≠ k := fun e => h (by rw [← e]; simp)
    cases b <;> by_cases hs : g.sign (g.perm.symm k) = 1 <;>
      simp [linearPart, FlatPairing.stepDisplacement, mapStep, LatticeFractionalIntegration.basisVector, hs,
        Pi.single_eq_of_ne hp, Pi.single_eq_of_ne h]
theorem actSite_add_stepDisplacement {g : CubicSymmetry} (hg : g.IsSymmetry F) (j : ℕ) (x : F.Site j) (st : PathStep) :
    g.actSite j (x + stepDisplacement j st) = g.actSite j x + stepDisplacement j (mapStep g st) := by
  rw [ChartCoordinates.stepDisplacement_eq_siteOfCoords, ChartCoordinates.stepDisplacement_eq_siteOfCoords,
    actSite_add hg, linearPart_stepDisplacement hg]
def transportField (g : CubicSymmetry) {j : ℕ} (X : F.GaugeField j) : F.GaugeField j :=
  fun y i => linkValue X ((symmInv g).actSite j y) (g.perm i, decide (g.sign i = 1))
theorem linkValue_transportField {g : CubicSymmetry} (hg : g.IsSymmetry F) {j : ℕ} (X : F.GaugeField j) (x : F.Site j)
    (st : PathStep) : linkValue (transportField g X) (g.actSite j x) (mapStep g st) = linkValue X x st := by
  obtain ⟨k, b⟩ := st
  have endpoint : (symmInv g).actSite j (g.actSite j x + stepDisplacement j (mapStep g (k, b))) =
      x + stepDisplacement j (k, b) := by
    rw [← actSite_add_stepDisplacement hg, symmInv_actSite hg]
  by_cases hs : g.sign (g.perm.symm k) = 1 <;> cases b <;>
    simp [mapStep, hs, stepDisplacement, sub_eq_add_neg] at endpoint <;>
    simp [mapStep, hs, transportField, linkValue, symmInv_actSite hg, sub_eq_add_neg, endpoint]
theorem pathHolonomy_transportField {g : CubicSymmetry} (hg : g.IsSymmetry F) {j : ℕ} (X : F.GaugeField j)
    (l : List PathStep) :
    ∀ x : F.Site j, pathHolonomy (transportField g X) (g.actSite j x) (l.map (mapStep g)) = pathHolonomy X x l := by
  induction l with
  | nil => intro x; rfl
  | cons st r ih =>
    intro x; simp only [List.map_cons, pathHolonomy]
    rw [linkValue_transportField hg, ← actSite_add_stepDisplacement hg, ih]
section Sites
variable {g : CubicSymmetry} (hg : g.IsSymmetry F)
include hg
private theorem actSite_scale (j k : ℕ) (c : ℤ)
    (hc : (F.blockSide : ℤ) ^ (F.top - j) = c * (F.blockSide : ℤ) ^ (F.top - k))
    (hp : ∀ i, (F.period j i : ℤ) = (F.period k i : ℤ) * c) (y : F.Site k) :
    g.actSite j (siteOfCoords (F := F) j fun i => c * siteCoords y i) =
      siteOfCoords j fun i => c * siteCoords (g.actSite k y) i := funext fun i => by
  have e := intCast_eq_of_symmetry hg j i (g.perm i)
    (siteCoords_cast (F := F) (j := j) (fun i => c * siteCoords y i) (g.perm i))
  refine Eq.trans ?_ (intCast_mul_eq_of_eq (hp i) (siteCoords_cast (F := F) (j := k)
    (fun i => g.sign i * siteCoords y (g.perm i) + (F.blockSide : ℤ) ^ (F.top - k) * g.shift i) i)).symm
  change ((g.sign i * siteCoords (siteOfCoords (F := F) j fun v => c * siteCoords y v) (g.perm i) +
    (F.blockSide : ℤ) ^ (F.top - j) * g.shift i : ℤ) : ZMod (F.period j i)) = _
  rw [hc]; push_cast at e ⊢
  rw [e]; ring
theorem actSite_cellCentre {j : ℕ} (hj : j ≤ F.top) (z : F.Cell) :
    g.actSite j (cellCentre j z) = cellCentre j (g.actSite F.top z) :=
  actSite_scale hg j F.top ((F.blockSide : ℤ) ^ (F.top - j)) (by simp) (period_eq_top_mul j hj) z
theorem actSite_refineSite {j : ℕ} (hj : j + 1 ≤ F.top) (y : F.Site (j + 1)) :
    g.actSite j (refineSite y) = refineSite (g.actSite (j + 1) y) := by
  refine actSite_scale hg j (j + 1) F.blockSide ?_ (period_eq_succ_mul j hj) y
  rw [show F.top - j = F.top - (j + 1) + 1 by omega, pow_succ']
theorem linearPart_mem_centredCube {M : ℕ} {h : LatticeFractionalIntegration.Lattice4} (hh : h ∈ centredCube M) :
    linearPart g h ∈ centredCube M := by
  rw [LatticePaths.mem_centredCube_iff] at hh ⊢; intro i; have h1 := hh (g.perm i)
  rcases hg.1 i with hs | hs <;> simp only [linearPart, hs] <;> constructor <;> linarith [h1.1, h1.2]
theorem linearPart_symmInv (h : LatticeFractionalIntegration.Lattice4) :
    linearPart (symmInv g) (linearPart g h) = h := funext fun i => by
  simp [linearPart, symmInv, ← mul_assoc, sign_mul_self hg]
theorem actSite_mem_sitesOfCells {S S' : Finset F.Cell} (hS : ∀ z ∈ S, g.actSite F.top z ∈ S') {j : ℕ}
    (hj : j ≤ F.top) {x : F.Site j} (hx : x ∈ sitesOfCells S j) : g.actSite j x ∈ sitesOfCells S' j := by
  obtain ⟨z, hz, h, hh, rfl⟩ := mem_sitesOfCells.1 hx
  refine mem_sitesOfCells.2 ⟨_, hS z hz, linearPart g h, linearPart_mem_centredCube hg hh, ?_⟩
  rw [actSite_add hg, actSite_cellCentre hg hj]
theorem enclosingCell_actSite (hodd : Odd F.blockSide) {S : Finset F.Cell} {j : ℕ} (hj : j ≤ F.top)
    {x : F.Site j} (hx : x ∈ sitesOfCells S j) : enclosingCell (g.actSite j x) = g.actSite F.top (enclosingCell x) := by
  obtain ⟨z, hz, h, hh, rfl⟩ := mem_sitesOfCells.1 hx
  rw [actSite_add hg, actSite_cellCentre hg hj, LocalPartition.enclosingCell_cellCentre_add hodd _ _
    (linearPart_mem_centredCube hg hh), LocalPartition.enclosingCell_cellCentre_add hodd _ _ hh]
end Sites
-- Paths
theorem endpoint_zero_reversePath (l : List PathStep) :
    LatticePaths.endpoint 0 (reversePath l) = - LatticePaths.endpoint 0 l := by
  have h2 := LatticePaths.endpoint_add 0 (LatticePaths.endpoint 0 l) (reversePath l)
  rw [zero_add, LatticePaths.endpoint_reversePath 0 l] at h2; exact eq_neg_iff_add_eq_zero.mpr h2.symm
section Contours
variable {g : CubicSymmetry}
theorem replicate_mapStep (hg : g.IsSymmetry F) (k : Fin 4) (x y : ℤ) (e : y = g.sign (g.perm.symm k) * x) :
    List.replicate x.natAbs (mapStep g (k, decide (0 ≤ x))) =
      List.replicate y.natAbs (g.perm.symm k, decide (0 ≤ y)) := by
  subst e; rcases (open Classical in Decidable.em (x = 0)) with rfl | h0
  · simp
  · rcases hg.1 (g.perm.symm k) with hs | hs
    · rw [hs, one_mul]; simp [mapStep, hs]
    · rw [hs, neg_one_mul, Int.natAbs_neg]
      rcases lt_or_gt_of_ne h0 with hn | hp
      · simp [mapStep, hs, hn.le, hn.not_ge]
      · simp [mapStep, hs, hp.le, hp.not_ge]
theorem map_axisPath (hg : g.IsSymmetry F) (h : LatticeFractionalIntegration.Lattice4) (π : Equiv.Perm (Fin 4)) :
    (axisPath h π).map (mapStep g) = axisPath (linearPart g h) (π.trans g.perm.symm) := by
  unfold axisPath; rw [List.map_flatMap]
  congr 1; funext k; rw [List.map_replicate]
  exact replicate_mapStep hg (π k) (h (π k)) (linearPart g h ((π.trans g.perm.symm) k)) (by simp [linearPart])
theorem map_reversePath (l : List PathStep) : (reversePath l).map (mapStep g) = reversePath (l.map (mapStep g)) := by
  simp only [reversePath, List.map_reverse, List.map_map]; congr 1
  refine List.map_congr_left fun st _ => ?_; simp only [Function.comp, mapStep]
  split_ifs <;> rfl
theorem reversePath_bondContour (L : ℕ) (h : LatticeFractionalIntegration.Lattice4) (π : Equiv.Perm (Fin 4))
    (i : Fin 4) : reversePath (bondContour L h π i) = axisPath h π ++ List.replicate L (i, false) ++
      reversePath (axisPath h π) := by
  unfold bondContour reversePath
  simp [List.reverse_append, List.map_append, List.map_reverse, List.reverse_reverse, Function.comp_def,
    List.reverse_replicate, List.map_replicate, List.append_assoc]
-- Bonds
def mapBond (g : CubicSymmetry) (j : ℕ) (c : F.Site j × Fin 4) : F.Site j × Fin 4 :=
  if g.sign (g.perm.symm c.2) = 1 then (g.actSite j c.1, g.perm.symm c.2)
  else (g.actSite j c.1 - unitStep j (g.perm.symm c.2), g.perm.symm c.2)
variable (hg : g.IsSymmetry F)
include hg
theorem actSite_add_unitStep_of_pos {j : ℕ} (y : F.Site j) {i : Fin 4} (hs : g.sign (g.perm.symm i) = 1) :
    g.actSite j (y + unitStep j i) = g.actSite j y + unitStep j (g.perm.symm i) := by
  simpa [stepDisplacement, mapStep, hs] using actSite_add_stepDisplacement hg j y (i, true)
theorem actSite_add_unitStep_of_neg {j : ℕ} (y : F.Site j) {i : Fin 4} (hs : g.sign (g.perm.symm i) = -1) :
    g.actSite j (y + unitStep j i) = g.actSite j y - unitStep j (g.perm.symm i) := by
  have := actSite_add_stepDisplacement hg j y (i, true)
  simpa [stepDisplacement, mapStep, hs, sub_eq_add_neg] using this
theorem mapBond_mem {S S' : Finset F.Cell} (hS : ∀ z ∈ S, g.actSite F.top z ∈ S') {j : ℕ} (hj : j ≤ F.top)
    {c : F.Site j × Fin 4} (hc : c ∈ innerBonds S j) : mapBond g j c ∈ innerBonds S' j := by
  obtain ⟨h1, h2⟩ := ChartCoordinates.innerBonds_ends hc
  have m1 := actSite_mem_sitesOfCells hg hS hj h1
  have m2 := actSite_mem_sitesOfCells hg hS hj h2
  unfold mapBond; rcases hg.1 (g.perm.symm c.2) with hs | hs
  · rw [if_pos hs]
    rw [actSite_add_unitStep_of_pos hg _ hs] at m2; exact ChartCoordinates.mem_innerBonds m1 m2
  · rw [if_neg (by rw [hs]; norm_num)]
    rw [actSite_add_unitStep_of_neg hg _ hs] at m2
    exact ChartCoordinates.mem_innerBonds m2 (by rwa [sub_add_cancel])
theorem symmInv_mapBond {j : ℕ} (c : F.Site j × Fin 4) : mapBond (symmInv g) j (mapBond g j c) = c := by
  obtain ⟨y, i⟩ := c
  have hp : (symmInv g).perm.symm (g.perm.symm i) = i := show g.perm (g.perm.symm i) = i by
    simp
  have hsg : (symmInv g).sign i = g.sign (g.perm.symm i) := rfl
  unfold mapBond; rcases hg.1 (g.perm.symm i) with hs | hs
  · simp only [if_pos hs, hp, hsg, symmInv_actSite hg]
  · simp only [if_neg (show ¬ g.sign (g.perm.symm i) = 1 by rw [hs]; norm_num), hp, hsg]
    rw [← actSite_add_unitStep_of_neg hg y hs, symmInv_actSite hg]; simp
theorem mapBond_symmInv {j : ℕ} (c : F.Site j × Fin 4) : mapBond g j (mapBond (symmInv g) j c) = c := by
  have := symmInv_mapBond (symmInv_isSymmetry hg) c; rwa [symmInv_symmInv hg] at this
theorem sum_centredCube_perm {M : Type} [AddCommMonoid M] (L : ℕ)
    (f : LatticeFractionalIntegration.Lattice4 → Equiv.Perm (Fin 4) → M) : ∑ h ∈ centredCube L, ∑ π : Equiv.Perm
    (Fin 4), f (linearPart g h) (π.trans g.perm.symm) = ∑ h ∈ centredCube L, ∑ π : Equiv.Perm (Fin 4), f h π := by
  refine Finset.sum_nbij' (linearPart g) (linearPart (symmInv g)) (fun h hh => linearPart_mem_centredCube hg hh)
    (fun h hh => linearPart_mem_centredCube (symmInv_isSymmetry hg) hh) (fun h _ => linearPart_symmInv hg h)
    (fun h _ => ?_) (fun h _ => ?_)
  · have := linearPart_symmInv (symmInv_isSymmetry hg) h; rwa [symmInv_symmInv hg] at this
  · exact Fintype.sum_equiv (Equiv.mulLeft g.perm.symm) _ _ fun π => rfl
theorem pathHolonomy_bondContour {j : ℕ} (hj : j + 1 ≤ F.top) (X : F.GaugeField j) (y : F.Site (j + 1))
    (L : ℕ) (h : LatticeFractionalIntegration.Lattice4) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    pathHolonomy X (refineSite y) (bondContour L h π i) = pathHolonomy (transportField g X)
    (refineSite (g.actSite (j + 1) y)) (axisPath (linearPart g h) (π.trans g.perm.symm) ++ List.replicate L
    (mapStep g (i, true)) ++ reversePath (axisPath (linearPart g h) (π.trans g.perm.symm))) := by
  rw [← pathHolonomy_transportField hg, actSite_refineSite hg hj, bondContour, List.map_append,
    List.map_append, map_reversePath, map_axisPath hg, List.map_replicate]
theorem contourAverage_transport_of_pos {j : ℕ} (hj : j + 1 ≤ F.top) (X : F.GaugeField j)
    (c : F.Site (j + 1) × Fin 4) (hs : g.sign (g.perm.symm c.2) = 1) :
    contourAverage (transportField g X) (mapBond g (j + 1) c) = contourAverage X c := by
  have hb : mapBond g (j + 1) c = (g.actSite (j + 1) c.1, g.perm.symm c.2) := by rw [mapBond, if_pos hs]
  have hst : mapStep g (c.2, true) = (g.perm.symm c.2, true) := by simp [mapStep, hs]
  rw [hb]; unfold contourAverage; congr 1
  rw [← sum_centredCube_perm hg F.blockSide (fun h π => ((pathHolonomy (transportField g X)
    (refineSite (g.actSite (j + 1) c.1)) (bondContour F.blockSide h π (g.perm.symm c.2)) : UnitQuaternion) :
      ℍ[ℝ]))]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun π _ => ?_
  rw [pathHolonomy_bondContour hg hj X c.1 F.blockSide h π c.2, hst]; rfl
theorem contourAverage_transport_of_neg {j : ℕ} (hj : j + 1 ≤ F.top) (X : F.GaugeField j)
    (c : F.Site (j + 1) × Fin 4) (hs : g.sign (g.perm.symm c.2) = -1) :
    contourAverage (transportField g X) (mapBond g (j + 1) c) = star (contourAverage X c) := by
  have hne : ¬ g.sign (g.perm.symm c.2) = 1 := hs.symm ▸ (by norm_num)
  let b := g.actSite (j + 1) c.1 - unitStep (j + 1) (g.perm.symm c.2)
  have hb : mapBond g (j + 1) c = (b, g.perm.symm c.2) := if_neg hne
  have hst : mapStep g (c.2, true) = (g.perm.symm c.2, false) := by simp [mapStep, hs]
  rw [hb]; simp only [contourAverage, quaternion_star_real_smul, star_sum]
  refine congrArg (fun z : ℍ[ℝ] => (1 / (24 * (F.blockSide : ℝ) ^ 4)) • z) ?_
  rw [← sum_centredCube_perm hg F.blockSide (fun h π => ((pathHolonomy (transportField g X) (refineSite b)
    (bondContour F.blockSide h π (g.perm.symm c.2)) : UnitQuaternion) : ℍ[ℝ]))]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun π _ => ?_
  have rev := GaugeFixing.pathHolonomy_reversePath (transportField g X)
    (bondContour F.blockSide (linearPart g h) (π.trans g.perm.symm) (g.perm.symm c.2)) (refineSite b)
  rw [GaugeCovariance.pathDisplacement_bondContour, ← GaugeCovariance.refineSite_add_unitStep j hj,
    show b + unitStep (j + 1) (g.perm.symm c.2) = g.actSite (j + 1) c.1 from sub_add_cancel _ _] at rev
  rw [pathHolonomy_bondContour hg hj X c.1 F.blockSide h π c.2, hst, ← reversePath_bondContour,
    rev, coe_unitQuaternion_inv, star_star]
theorem blockFit_transport {j : ℕ} (hj : j + 1 ≤ F.top) (X : F.GaugeField j)
    (X' : F.GaugeField (j + 1)) (c : F.Site (j + 1) × Fin 4) :
    blockFit (transportField g X) (transportField g X') (mapBond g (j + 1) c) = blockFit X X' c := by
  unfold blockFit; let d := mapBond g (j + 1) c
  have he := linkValue_transportField hg X' c.1 (c.2, true)
  rcases hg.1 (g.perm.symm c.2) with hs | hs
  · have e : transportField g X' d.1 d.2 = X' c.1 c.2 := by simpa [d, mapBond, mapStep, hs, linkValue] using he
    rw [contourAverage_transport_of_pos hg hj X c hs, e]
  · have e : transportField g X' d.1 d.2 = (X' c.1 c.2)⁻¹ := by
      simpa [d, mapBond, mapStep, hs, linkValue] using congrArg Inv.inv he
    rw [contourAverage_transport_of_neg hg hj X c hs, e, norm_star, TorusFields.re_star_mul_inv_inv]
theorem bondWeight_transport (hodd : Odd F.blockSide) {S : Finset F.Cell} {j : ℕ} (hj : j ≤ F.top)
    {c : F.Site j × Fin 4} (hc : c ∈ innerBonds S j) (Y : F.Cell) [DecidableEq F.Cell] :
    ((if enclosingCell (mapBond g j c).1 = g.actSite F.top Y then (1 / 2 : ℝ) else 0) +
        (if enclosingCell ((mapBond g j c).1 + unitStep j (mapBond g j c).2) = g.actSite F.top Y
          then (1 / 2 : ℝ) else 0)) =
      (if enclosingCell c.1 = Y then (1 / 2 : ℝ) else 0) +
        (if enclosingCell (c.1 + unitStep j c.2) = Y then (1 / 2 : ℝ) else 0) := by
  have hb := ChartCoordinates.innerBonds_ends hc
  have e1 := enclosingCell_actSite hg hodd hj hb.1
  have e2 := enclosingCell_actSite hg hodd hj hb.2
  have inj := actSite_injective hg F.top
  rcases hg.1 (g.perm.symm c.2) with hs | hs
  · rw [actSite_add_unitStep_of_pos hg _ hs] at e2; simp only [mapBond, if_pos hs, e1, e2, inj.eq_iff]
  · rw [actSite_add_unitStep_of_neg hg _ hs] at e2
    simp only [mapBond, if_neg (show g.sign (g.perm.symm c.2) ≠ 1 by rw [hs]; norm_num),
      sub_add_cancel, e1, e2, inj.eq_iff]
    rw [add_comm]
theorem sum_innerBonds_transport {M : Type} [AddCommMonoid M] {S S' : Finset F.Cell}
    (hS : ∀ z ∈ S, g.actSite F.top z ∈ S') (hS' : ∀ z ∈ S', (symmInv g).actSite F.top z ∈ S) {j : ℕ}
    (hj : j ≤ F.top) (f : F.Site j × Fin 4 → M) (f' : F.Site j × Fin 4 → M)
    (h : ∀ c ∈ innerBonds S j, f' (mapBond g j c) = f c) : ∑ c ∈ innerBonds S' j, f' c = ∑ c ∈ innerBonds S j, f c := by
  refine (Finset.sum_nbij' (mapBond g j) (mapBond (symmInv g) j) (fun c hc => mapBond_mem hg hS hj hc)
    (fun c hc => mapBond_mem (symmInv_isSymmetry hg) hS' hj hc) (fun c _ => symmInv_mapBond hg c)
    (fun c _ => mapBond_symmInv hg c) (fun c hc => (h c hc).symm)).symm
end Contours
section Plaquettes
variable {g : CubicSymmetry}
def mapPlaquette (g : CubicSymmetry) (j : ℕ) (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 × Fin 4 :=
  SignedPlaquette.ordered (g.actSite j p.1) (mapStep g (p.2.1, true)) (mapStep g (p.2.2, true))
private theorem mapStep_direction (g : CubicSymmetry) (s : PathStep) : (mapStep g s).1 = g.perm.symm s.1 := rfl

variable (hg : g.IsSymmetry F)
include hg
theorem re_plaquetteHolonomy_transport {j : ℕ} (X : F.GaugeField j) (p : F.Site j × Fin 4 × Fin 4) :
    ((plaquetteHolonomy (transportField g X) (mapPlaquette g j p) : UnitQuaternion) : ℍ[ℝ]).re =
      ((plaquetteHolonomy X p : UnitQuaternion) : ℍ[ℝ]).re := by
  obtain ⟨x, μ, ν⟩ := p
  have h := pathHolonomy_transportField hg X (SignedPlaquette.loop (μ, true) (ν, true)) x
  have hmap : (SignedPlaquette.loop (μ, true) (ν, true)).map (mapStep g) =
      SignedPlaquette.loop (mapStep g (μ, true)) (mapStep g (ν, true)) := by
    simp only [SignedPlaquette.loop, List.map_cons, List.map_nil, mapStep]
    split_ifs <;> rfl
  rw [hmap] at h
  have hd : plaquetteDefect (transportField g X) (mapPlaquette g j (x, μ, ν)) = plaquetteDefect X (x, μ, ν) := by
    rw [mapPlaquette, ← SignedPlaquette.defect, h]; rfl
  have hs := congrArg (fun t : ℝ => t ^ 2) hd
  simp only [plaquetteDefect, norm_unitQuaternion_sub_one_sq] at hs; linarith
theorem plaquetteCorners_mapPlaquette {j : ℕ} (p : F.Site j × Fin 4 × Fin 4) :
    plaquetteCorners (mapPlaquette g j p) = (plaquetteCorners p).image (g.actSite j) := by
  obtain ⟨x, μ, ν⟩ := p
  have act (y : F.Site j) (i : Fin 4) : g.actSite j (y + unitStep j i) = g.actSite j y +
    stepDisplacement j (mapStep g (i, true)) := actSite_add_stepDisplacement hg j y (i, true)
  rw [mapPlaquette, SignedPlaquette.corners]
  simp only [plaquetteCorners, Finset.image_insert, Finset.image_singleton, act]
theorem mapPlaquette_mem {S S' : Finset F.Cell} (hS : ∀ z ∈ S, g.actSite F.top z ∈ S')
    {p : F.Site 0 × Fin 4 × Fin 4} (hp : p ∈ innerPlaquettes S 0) : mapPlaquette g 0 p ∈ innerPlaquettes S' 0 := by
  have hf := Finset.mem_filter.1 hp
  have hsub : plaquetteCorners (mapPlaquette g 0 p) ⊆ sitesOfCells S' 0 := by
    rw [plaquetteCorners_mapPlaquette hg]
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact actSite_mem_sitesOfCells hg hS (Nat.zero_le _) (hf.2.2 hx)
  have h0 : (mapPlaquette g 0 p).1 ∈ sitesOfCells S' 0 := hsub (by simp [plaquetteCorners])
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h0, Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
    min_lt_max.2 (g.perm.symm.injective.ne hf.2.1.ne), hsub⟩
theorem mapPlaquette_injOn {S : Finset F.Cell} :
    Set.InjOn (mapPlaquette g 0) (innerPlaquettes S 0 : Set (F.Site 0 × Fin 4 × Fin 4)) := by
  rintro ⟨x₁, μ₁, ν₁⟩ hp ⟨x₂, μ₂, ν₂⟩ hq h; have l1 : μ₁ < ν₁ := (Finset.mem_filter.1 hp).2.1
  have l2 : μ₂ < ν₂ := (Finset.mem_filter.1 hq).2.1
  simp only [mapPlaquette, SignedPlaquette.ordered, mapStep_direction, Prod.mk.injEq, min_def, max_def] at h
  have axes : μ₁ = μ₂ ∧ ν₁ = ν₂ := by
    split_ifs at h
    all_goals
      have e1 := g.perm.symm.injective h.2.1
      have e2 := g.perm.symm.injective h.2.2; omega
  obtain ⟨rfl, rfl⟩ := axes
  rw [actSite_injective hg 0 (add_right_cancel (add_right_cancel h.1))]
theorem sum_innerPlaquettes_transport {M : Type} [AddCommMonoid M] {S S' : Finset F.Cell}
    (hS : ∀ z ∈ S, g.actSite F.top z ∈ S') (hS' : ∀ z ∈ S', (symmInv g).actSite F.top z ∈ S)
    (f f' : F.Site 0 × Fin 4 × Fin 4 → M) (h : ∀ p ∈ innerPlaquettes S 0, f' (mapPlaquette g 0 p) = f p) :
    ∑ q ∈ innerPlaquettes S' 0, f' q = ∑ p ∈ innerPlaquettes S 0, f p := by
  have himg : (innerPlaquettes S 0).image (mapPlaquette g 0) = innerPlaquettes S' 0 := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun _ hp => mapPlaquette_mem hg hS hp) ?_
    rw [Finset.card_image_of_injOn (mapPlaquette_injOn (S := S) hg)]
    exact Finset.card_le_card_of_injOn (mapPlaquette (symmInv g) 0) (fun _ hq =>
      mapPlaquette_mem (symmInv_isSymmetry hg) hS' hq) (mapPlaquette_injOn (S := S') (symmInv_isSymmetry hg))
  rw [← himg, Finset.sum_image (mapPlaquette_injOn (S := S) hg)]; exact Finset.sum_congr rfl h
theorem plaquetteWeight_transport (hodd : Odd F.blockSide) {S : Finset F.Cell} {p : F.Site 0 × Fin 4 × Fin 4}
    (hp : p ∈ innerPlaquettes S 0) (Y : F.Cell) [DecidableEq F.Cell] : (∑ x ∈ plaquetteCorners (mapPlaquette g 0 p),
        if enclosingCell x = g.actSite F.top Y then (1 / 4 : ℝ) else 0) =
      ∑ x ∈ plaquetteCorners p, if enclosingCell x = Y then (1 / 4 : ℝ) else 0 := by
  have hf := Finset.mem_filter.1 hp
  rw [plaquetteCorners_mapPlaquette hg, Finset.sum_image fun x _ y _ e => actSite_injective hg 0 e]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [enclosingCell_actSite hg hodd (Nat.zero_le _) (hf.2.2 hx)]; simp only [(actSite_injective hg F.top).eq_iff]
end Plaquettes
def transportChain (g : CubicSymmetry) (X : F.FieldChain) : F.FieldChain := fun _ => transportField g (X _)
section Chains
variable {g : CubicSymmetry} (hg : g.IsSymmetry F) (hodd : Odd F.blockSide) {S S' : Finset F.Cell}
  (hS : ∀ z ∈ S, g.actSite F.top z ∈ S') (hS' : ∀ z ∈ S', (symmInv g).actSite F.top z ∈ S)
include hg hodd hS hS'
omit hodd in
theorem chainAction_transport (a : ℝ) (X : F.FieldChain) :
    chainAction a S' (transportChain g X) = chainAction a S X := by
  refine congrArg₂ (· + ·) (sum_innerPlaquettes_transport hg hS hS' _ _ ?_) (congrArg (a * ·) (Finset.sum_congr rfl ?_))
  · exact fun p _ => congrArg (1 - ·) (re_plaquetteHolonomy_transport hg (X 0) p)
  · intro j hj; have hj' : j + 1 ≤ F.top := Finset.mem_range.1 hj
    exact sum_innerBonds_transport hg hS hS' hj' _ _ fun c _ => blockFit_transport hg hj' _ _ c
theorem cellShare_transport (a : ℝ) (Y : F.Cell) (X : F.FieldChain) :
    cellShare a S' (g.actSite F.top Y) (transportChain g X) = cellShare a S Y X := by
  refine congrArg₂ (· + ·) (sum_innerPlaquettes_transport hg hS hS' _ _ ?_) (congrArg (a * ·) (Finset.sum_congr rfl ?_))
  · exact fun p hp => congrArg₂ (· * ·) (plaquetteWeight_transport hg hodd hp Y)
      (congrArg (1 - ·) (re_plaquetteHolonomy_transport hg (X 0) p))
  · intro j hj; have hj' : j + 1 ≤ F.top := Finset.mem_range.1 hj
    exact sum_innerBonds_transport hg hS hS' hj' _ _ fun c hc =>
      congrArg₂ (· * ·) (bondWeight_transport hg hodd hj' hc Y) (blockFit_transport hg hj' (X j) (X (j+1)) c)
end Chains
theorem transportField_symmInv {g : CubicSymmetry} (hg : g.IsSymmetry F) {j : ℕ} (X : F.GaugeField j) :
    transportField (symmInv g) (transportField g X) = X := funext fun x => funext fun i => by
  have e : ((symmInv g).perm i, decide ((symmInv g).sign i = 1)) = mapStep g (i, true) := by
    by_cases hs : g.sign (g.perm.symm i) = 1 <;> simp [mapStep, symmInv, Equiv.Perm.inv_def, hs]
  change linkValue (transportField g X) ((symmInv (symmInv g)).actSite j x)
    ((symmInv g).perm i, decide ((symmInv g).sign i = 1)) = X x i
  rw [symmInv_symmInv hg, e]; exact linkValue_transportField hg X x (i, true)
end SymmetryTransport
theorem symmetryInvarianceOfShare : symmetryInvarianceOfShareStatement := by
  open SymmetryTransport in
  intro F a S S' V V' g ha hodd hg hS hC hone Y; have hgi := symmInv_isSymmetry hg
  have h1 : ∀ z ∈ S, g.actSite F.top z ∈ S' := fun z hz => (hS z).1 hz
  have h2 : ∀ z ∈ S', (symmInv g).actSite F.top z ∈ S := fun z hz => by rwa [hS, actSite_symmInv hg]
  have h4 : ∀ z ∈ S, (symmInv (symmInv g)).actSite F.top z ∈ S' := fun z hz => (symmInv_symmInv hg).symm ▸ h1 z hz
  -- Every oriented bond is in the image, including those with reversed orientation.
  have hpull : transportField (symmInv g) V' = V := funext fun x => funext fun i => by
    unfold transportField; rw [symmInv_symmInv hg]; exact hC x i
  refine minimalCellShare_eq_of_chainMap (V := V) (V' := V') (transportChain g) (transportChain (symmInv g))
    (fun X hX => ?_) (fun X hX => ?_) (fun X _ => chainAction_transport hg h1 h2 a X)
    (fun X _ => chainAction_transport hgi h2 h4 a X) (fun X _ => ?_) ?_ (fun X hX => hone X hX Y)
  · show transportField g (X F.top) = V'
    rw [hX, ← hpull]; simpa only [symmInv_symmInv hg] using transportField_symmInv hgi V'
  · exact (congrArg (transportField (symmInv g)) hX).trans hpull
  · have := cellShare_transport hgi hodd h2 h4 a (g.actSite F.top Y) X; rwa [symmInv_actSite hg] at this
  · obtain ⟨X, hX, -⟩ := (minimalChainExistence F a S' ha).2.2.2 V'; exact ⟨X, hX⟩
end YangMills.Construction.BlockAverages

namespace YangMills.Construction.ComplexContours
open scoped Matrix.Norms.L2Operator
open BlockAverages ComplexifiedQuaternions LatticePaths LatticeFractionalIntegration
theorem ofUnit_inv_mul_cancel_left (g : UnitQuaternion) (e : ComplexQuat) : ofUnit g⁻¹ * (ofUnit g * e) = e := by
  rw [← mul_assoc, ofUnit_inv_mul, one_mul]
theorem ofUnit_mul_inv_cancel_left (g : UnitQuaternion) (e : ComplexQuat) : ofUnit g * (ofUnit g⁻¹ * e) = e := by
  rw [← mul_assoc, ofUnit_mul_inv, one_mul]
theorem ofUnit_injective : Function.Injective ofUnit := fun _ _ h => Subtype.ext (ofQuatRingHom.injective h)
theorem conjByUnit_one (g : UnitQuaternion) : conjByUnit g 1 = 1 := by rw [conjByUnit, mul_one, ofUnit_mul_inv]
theorem conjByUnit_sub (g : UnitQuaternion) (a b : ComplexQuat) :
    conjByUnit g (a - b) = conjByUnit g a - conjByUnit g b := by simp only [conjByUnit, mul_sub, sub_mul]
theorem conjByUnit_add (g : UnitQuaternion) (a b : ComplexQuat) :
    conjByUnit g (a + b) = conjByUnit g a + conjByUnit g b := by simp only [conjByUnit, mul_add, add_mul]
theorem conjByUnit_conjByUnit (g h : UnitQuaternion) (e : ComplexQuat) :
    conjByUnit g (conjByUnit h e) = conjByUnit (g * h) e := by
  simp only [conjByUnit, mul_inv_rev, ofUnit_mul, mul_assoc]
theorem conjByUnit_smul (g : UnitQuaternion) (z : ℂ) (e : ComplexQuat) :
    conjByUnit g (z • e) = z • conjByUnit g e := by simp only [conjByUnit, mul_smul_comm, smul_mul_assoc]
theorem conjByUnit_sum {ι : Type} (g : UnitQuaternion) (s : Finset ι) (f : ι → ComplexQuat) :
    conjByUnit g (∑ i ∈ s, f i) = ∑ i ∈ s, conjByUnit g (f i) := by
  simp only [conjByUnit, Finset.mul_sum, Finset.sum_mul]
theorem adjugate_one_complexQuat : Matrix.adjugate (1 : ComplexQuat) = 1 := Matrix.adjugate_one
theorem det_adjugate_complexQuat (a : ComplexQuat) : (Matrix.adjugate a).det = a.det := by
  simp [Matrix.det_adjugate]
theorem adjugate_purePart (a : ComplexQuat) : Matrix.adjugate (purePart a) = - purePart a := by
  rw [purePart, adjugate_map_smul, adjugate_map_sub, adjugate_adjugate_eq_self, ← smul_neg, neg_sub]
-- Products
theorem norm_mul_sub_one_le_complexQuat (a b : ComplexQuat) : ‖a * b - 1‖ ≤ (1 + ‖a - 1‖) * (1 + ‖b - 1‖) - 1 := by
  have h := norm_mul_linear_remainder_le a b 0 0; simp only [add_zero, sub_zero] at h
  exact h.trans_eq (by ring)
/-- The same quadratic error estimate holds after multiplying two segments,
with the sum of their lengths as radius. -/
structure LinearApprox (A X : ComplexQuat) (r : ℝ) : Prop where
  slope : ‖X‖ ≤ r
  bound : r ≤ 1 / 2 → ‖A - 1 - X‖ ≤ 2 * r ^ 2
theorem LinearApprox.dist {P Q : ComplexQuat} {t : ℝ} (a : LinearApprox P Q t) (ht : t ≤ 1 / 2) : ‖P - 1‖ ≤ 2 * t :=
  (norm_le_norm_sub_add _ Q).trans (by nlinarith [a.slope, a.bound ht, (norm_nonneg _).trans a.slope])
theorem LinearApprox.mul {A B X Y : ComplexQuat} {r s : ℝ}
    (a : LinearApprox A X r) (b : LinearApprox B Y s) : LinearApprox (A * B) (X + Y) (r + s) := by
  refine ⟨norm_add_le_of_le a.slope b.slope, fun h => ?_⟩
  have hr : r ≤ 1 / 2 := by linarith [(norm_nonneg _).trans b.slope]
  have hs : s ≤ 1 / 2 := by linarith [(norm_nonneg _).trans a.slope]
  have cross := mul_le_mul (a.dist hr) (b.dist hs) (norm_nonneg _) ((norm_nonneg _).trans (a.dist hr))
  refine (norm_mul_linear_remainder_le A B X Y).trans ?_
  exact (add_le_add (add_le_add (a.bound hr) (b.bound hs)) cross).trans_eq (by ring)
theorem LinearApprox.conj {A X : ComplexQuat} {r : ℝ} (a : LinearApprox A X r) (g : UnitQuaternion) :
    LinearApprox (conjByUnit g A) (conjByUnit g X) r := by
  refine ⟨(norm_conjByUnit _ _).le.trans a.slope, fun h => ?_⟩
  simpa only [conjByUnit_sub, conjByUnit_one] using (norm_conjByUnit g _).le.trans (a.bound h)
theorem LinearApprox.adjugate {A X : ComplexQuat} {r : ℝ} (a : LinearApprox A X r) :
    LinearApprox (Matrix.adjugate A) (Matrix.adjugate X) r := by
  refine ⟨(norm_adjugate _).le.trans a.slope, fun h => ?_⟩
  simpa only [adjugate_map_sub, adjugate_one_complexQuat] using (norm_adjugate _).le.trans (a.bound h)
section
variable {j : ℕ}
-- Paths
def linkDeviation (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) (i : Fin 4) : ComplexQuat :=
  X x i * ofUnit (R x i)⁻¹ - 1
theorem norm_sub_ofUnit (A : ComplexQuat) (g : UnitQuaternion) : ‖A - ofUnit g‖ = ‖A * ofUnit g⁻¹ - 1‖ := by
  rw [← norm_mul_ofUnit g⁻¹ (A - ofUnit g), sub_mul, ofUnit_mul_inv]
def PathNearReal (X : F.ComplexField j) (R : F.GaugeField j) (t : ℝ) :=
  ComplexRemainders.PathBondsSatisfy (fun x i => ‖linkDeviation X R x i‖ ≤ t ∧ (X x i).det = 1)
def relativeHolonomy (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) (l : List PathStep) : ComplexQuat :=
  complexPathHolonomy X x l * ofUnit (pathHolonomy R x l)⁻¹
def relativeLinkValue (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) (st : PathStep) : ComplexQuat :=
  complexLinkValue X x st * ofUnit (linkValue R x st)⁻¹
theorem relativeHolonomy_nil (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) :
    relativeHolonomy X R x [] = 1 := by simp [relativeHolonomy, complexPathHolonomy, pathHolonomy, ofUnit_one]
theorem relativeHolonomy_cons (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) (st : PathStep)
    (r : List PathStep) : relativeHolonomy X R x (st :: r) =
      relativeLinkValue X R x st * conjByUnit (linkValue R x st) (relativeHolonomy X R (x + stepDisplacement j st) r) := by
  simp only [relativeHolonomy, relativeLinkValue, complexPathHolonomy, pathHolonomy, conjByUnit, mul_inv_rev,
    ofUnit_mul, mul_assoc, ofUnit_inv_mul_cancel_left]
theorem det_relativeHolonomy {X : F.ComplexField j} {R : F.GaugeField j} {t : ℝ} {x : F.Site j}
    {l : List PathStep} (h : PathNearReal X R t x l) : (relativeHolonomy X R x l).det = 1 := by
  rw [relativeHolonomy, Matrix.det_mul, det_ofUnit, mul_one]
  induction l generalizing x with
  | nil => simp [complexPathHolonomy]
  | cons st r ih =>
    rw [complexPathHolonomy, Matrix.det_mul, ih h.2, mul_one]
    have hd : (X (crossedBond x st) st.1).det = 1 := h.1.2
    cases hs : st.2 <;> simpa only [complexLinkValue, crossedBond, hs, Bool.false_eq_true, if_false,
      if_true, det_adjugate_complexQuat] using hd
def pathLinearTerm (X : F.ComplexField j) (R : F.GaugeField j) : F.Site j → List PathStep → ComplexQuat
  | _, [] => 0
  | x, st :: l => relativeLinkValue X R x st - 1 +
      conjByUnit (linkValue R x st) (pathLinearTerm X R (x + stepDisplacement j st) l)
theorem pathApprox {X : F.ComplexField j} {R : F.GaugeField j} {t : ℝ} {x : F.Site j} {l : List PathStep}
    (h : PathNearReal X R t x l) :
    LinearApprox (relativeHolonomy X R x l) (pathLinearTerm X R x l) ((l.length : ℝ) * t) := by
  induction l generalizing x with
  | nil => constructor <;> simp [relativeHolonomy_nil, pathLinearTerm]
  | cons st l ih =>
    have step : LinearApprox (relativeLinkValue X R x st) (relativeLinkValue X R x st - 1) t := by
      refine ⟨?_, fun _ => by rw [sub_self, norm_zero]; positivity⟩
      have hn : ‖linkDeviation X R (crossedBond x st) st.1‖ ≤ t := h.1.1
      rw [linkDeviation, ← norm_sub_ofUnit] at hn; rw [relativeLinkValue, ← norm_sub_ofUnit]
      cases hs : st.2 <;> simpa only [complexLinkValue, linkValue, crossedBond, hs, Bool.false_eq_true,
        if_false, if_true, ofUnit_inv, ← adjugate_map_sub, norm_adjugate] using hn
    rw [relativeHolonomy_cons, pathLinearTerm, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm (_ * t) t]
    exact step.mul ((ih h.2).conj _)
-- Holonomies
theorem complexPathHolonomy_append (X : F.ComplexField j) (x : F.Site j) (l l' : List PathStep) :
    complexPathHolonomy X x (l ++ l') =
      complexPathHolonomy X x l * complexPathHolonomy X (x + siteOfCoords j (endpoint 0 l)) l' := by
  induction l generalizing x with
  | nil => simp [complexPathHolonomy, endpoint, siteOfCoords_zero]
  | cons st r ih =>
    simp only [List.cons_append, complexPathHolonomy]
    rw [ih, ContourMean.add_stepDisplacement_add_siteOfCoords, mul_assoc]
theorem complexLinkValue_reverse (X : F.ComplexField j) (x : F.Site j) (st : PathStep) :
    complexLinkValue X (x + stepDisplacement j st) (st.1, !st.2) = Matrix.adjugate (complexLinkValue X x st) := by
  rcases hs : st.2 with _ | _
  · simp [complexLinkValue, stepDisplacement, hs, adjugate_adjugate_eq_self, sub_eq_add_neg]
  · simp [complexLinkValue, stepDisplacement, hs]
theorem complexPathHolonomy_reversePath (X : F.ComplexField j) (x : F.Site j) (l : List PathStep) :
    complexPathHolonomy X (x + siteOfCoords j (endpoint 0 l)) (reversePath l) =
      Matrix.adjugate (complexPathHolonomy X x l) := by
  induction l generalizing x with
  | nil => simp [complexPathHolonomy, endpoint, siteOfCoords_zero, reversePath]
  | cons st r ih =>
    have hr : reversePath (st :: r) = reversePath r ++ [(st.1, !st.2)] := by simp [reversePath]
    have e1 : x + siteOfCoords j (endpoint 0 (st :: r)) + siteOfCoords j (endpoint 0 (reversePath r)) =
        x + stepDisplacement j st := by
      rw [SymmetryTransport.endpoint_zero_reversePath, ← ContourMean.add_stepDisplacement_add_siteOfCoords, siteOfCoords_neg]
      abel
    rw [hr, complexPathHolonomy_append, e1, ← ContourMean.add_stepDisplacement_add_siteOfCoords, ih]
    simp only [complexPathHolonomy, mul_one, complexLinkValue_reverse, Matrix.adjugate_mul_distrib]
theorem pathLinearTerm_replicate (X : F.ComplexField j) (R : F.GaugeField j) (x : F.Site j) (i : Fin 4)
    (r : ℕ) : pathLinearTerm X R x (List.replicate r (i, true)) = ∑ q ∈ Finset.range r, conjByUnit
    (pathHolonomy R x (List.replicate q (i, true))) (linkDeviation X R (x + (q : ℤ) • unitStep j i) i) := by
  induction r generalizing x with
  | zero => simp [pathLinearTerm]
  | succ r ih =>
    rw [List.replicate_succ, pathLinearTerm,
      show relativeLinkValue X R x (i, true) - 1 = linkDeviation X R x i from rfl,
      ih, conjByUnit_sum, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun q _ => ?_
      have site : x + stepDisplacement j (i, true) + (q : ℤ) • unitStep j i = x + ((q + 1 : ℕ) : ℤ) • unitStep j i := by
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, stepDisplacement, if_true]; abel
      rw [conjByUnit_conjByUnit, List.replicate_succ, site] <;> rfl
    · simp [pathHolonomy, conjByUnit, ofUnit_one]
end
section Means
variable {E : Type} [AddCommMonoid E] [Module ℂ E]
def blockContourMean (F : BlockFrame) (f : Lattice4 → Equiv.Perm (Fin 4) → E) : E :=
  contourWeight F • ∑ h ∈ centredCube F.blockSide, ∑ π : Equiv.Perm (Fin 4), f h π
theorem blockContourMean_add (f g : Lattice4 → Equiv.Perm (Fin 4) → E) :
    blockContourMean F (fun h π => f h π + g h π) = blockContourMean F f + blockContourMean F g := by
  simp only [blockContourMean, Finset.sum_add_distrib, smul_add]
theorem map_blockContourMean {E' : Type} [AddCommMonoid E'] [Module ℂ E'] (φ : E →ₗ[ℂ] E')
    (f : Lattice4 → Equiv.Perm (Fin 4) → E) : φ (blockContourMean F f) = blockContourMean F (fun h π => φ (f h π)) := by
  simp only [blockContourMean, map_smul, map_sum]
end Means
section NormMeans
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem blockContourMean_const (hodd : Odd F.blockSide) (e : E) : blockContourMean F (fun _ _ => e) = e := by
  simpa only [NearBlockMean.cubePermMean, blockContourMean, contourWeight, Complex.coe_smul] using
    NearBlockMean.mean_const hodd e
theorem blockContourMean_sub (f g : Lattice4 → Equiv.Perm (Fin 4) → E) :
    blockContourMean F (fun h π => f h π - g h π) = blockContourMean F f - blockContourMean F g := by
  simp only [blockContourMean, Finset.sum_sub_distrib, smul_sub]
theorem norm_blockContourMean_le (hodd : Odd F.blockSide) {f : Lattice4 → Equiv.Perm (Fin 4) → E} {b : ℝ}
    (hf : ∀ h ∈ centredCube F.blockSide, ∀ π, ‖f h π‖ ≤ b) : ‖blockContourMean F f‖ ≤ b := by
  have h := _root_.YangMills.Construction.BlockAverages.NearBlockMean.norm_mean_le_const hodd hf
  simpa only [_root_.YangMills.Construction.BlockAverages.NearBlockMean.cubePermMean, blockContourMean, contourWeight, Complex.coe_smul] using h
end NormMeans
-- Contours
variable {j : ℕ}
def transportedAverage (R : F.GaugeField j) (f : F.Site j → Fin 4 → ComplexQuat) (c : F.Site (j + 1) × Fin 4) :
    ComplexQuat := blockContourMean F fun h π => ∑ r ∈ Finset.range F.blockSide,
    conjByUnit (pathHolonomy R (refineSite c.1) (axisPath h π ++ List.replicate r (c.2, true)))
    (f (refineSite c.1 + siteOfCoords j h + (r : ℤ) • unitStep j c.2) c.2)
theorem complexPathHolonomy_bondContour (hj : j + 1 ≤ F.top) (X : F.ComplexField j) (c : F.Site (j + 1) × Fin 4)
    (h : Lattice4) (π : Equiv.Perm (Fin 4)) : complexPathHolonomy X (refineSite c.1) (bondContour F.blockSide h π c.2) =
      complexPathHolonomy X (refineSite c.1) (axisPath h π) *
        complexPathHolonomy X (refineSite c.1 + siteOfCoords j h) (List.replicate F.blockSide (c.2, true)) *
        Matrix.adjugate (complexPathHolonomy X (refineSite (c.1 + unitStep (j + 1) c.2)) (axisPath h π)) := by
  have hend := (axisPath_spec h π).2
  have e1 : refineSite (c.1 + unitStep (j + 1) c.2) + siteOfCoords j h =
      refineSite c.1 + siteOfCoords j (endpoint 0 (axisPath h π ++ List.replicate F.blockSide (c.2, true))) := by
    rw [endpoint_append, hend, endpoint_replicate, unitStep_eq, refineSite_add j hj, siteOfCoords_add]
    have : (fun i => (F.blockSide : ℤ) * basisVector c.2 i) =
        (F.blockSide : ℤ) • FlatPairing.stepDisplacement (c.2, true) := funext fun i => by
      simp [FlatPairing.stepDisplacement]
    exact this.symm ▸ (by abel)
  have h2 := complexPathHolonomy_reversePath X (refineSite (c.1 + unitStep (j + 1) c.2)) (axisPath h π)
  rw [hend, e1] at h2
  unfold bondContour; rw [complexPathHolonomy_append, h2, complexPathHolonomy_append, hend]
theorem ofQuat_mul_ofUnit_polarUnit_inv (q : ℍ[ℝ]) :
    ofQuat q * ofUnit (polarUnit q)⁻¹ = ((‖q‖ : ℝ) : ℂ) • (1 : ComplexQuat) := by
  have e : ((‖q‖ : ℝ) : ℂ) • ofUnit (polarUnit q) = ofQuat q := by
    rw [ofUnit, ← ofQuat_smul, ChartFits.norm_smul_polarUnit]
  rw [← e, smul_mul_assoc, ofUnit_mul_inv]
theorem length_axisPath_le (L : ℕ) (h : Lattice4) (hh : h ∈ centredCube L) (π : Equiv.Perm (Fin 4)) :
    (axisPath h π).length ≤ 2 * L := (LatticePaths.length_axisPath_le_of_mem_centredCube hh π).trans (by omega)
/-- Every contour for this bond lies within σ of the polar average. -/
abbrev ContoursCloseAt (R : F.GaugeField j) (c : F.Site (j + 1) × Fin 4) (σ : ℝ) : Prop :=
  ∀ h ∈ centredCube F.blockSide, ∀ π, ‖ofUnit (pathHolonomy R (refineSite c.1) (bondContour F.blockSide h π c.2) *
      (polarUnit (contourAverage R c))⁻¹) - 1‖ ≤ σ
structure ContoursNearReal (X : F.ComplexField j) (R : F.GaugeField j) (t σ : ℝ) (c : F.Site (j + 1) × Fin 4) :
    Prop where
  nearLegs : ∀ h ∈ centredCube F.blockSide, ∀ π, PathNearReal X R t (refineSite c.1) (axisPath h π)
  nearLine : ∀ h ∈ centredCube F.blockSide,
    PathNearReal X R t (refineSite c.1 + siteOfCoords j h) (List.replicate F.blockSide (c.2, true))
  nearFarLegs : ∀ h ∈ centredCube F.blockSide, ∀ π,
    PathNearReal X R t (refineSite (c.1 + unitStep (j + 1) c.2)) (axisPath h π)
  realNearAverage : ContoursCloseAt R c σ
theorem norm_four_factor_sub_le (A B η D : ComplexQuat) {τ e : ℝ} (hτ : τ ≤ 1) (hA : ‖A‖ ≤ τ) (hB : ‖B‖ ≤ τ)
    (he : ‖η‖ ≤ e) (hD : ‖D‖ ≤ τ) :
    ‖(1 + A) * (1 + B) * (1 + η) * (1 + D) - (1 + η + A + B + D)‖ ≤ 4 * τ ^ 2 + 7 * e * τ := by
  have hτ0 : 0 ≤ τ := (norm_nonneg A).trans hA
  have hid : (1 + A) * (1 + B) * (1 + η) * (1 + D) - (1 + η + A + B + D) =
      A * B + (A + B + A * B) * D + η * D + (A + B + A * B) * η * (1 + D) := by noncomm_ring
  rw [hid]; have hAB := norm_mul_le_of_le hA hB
  have hP : ‖A + B + A * B‖ ≤ 3 * τ := (norm_add_le_of_le (norm_add_le_of_le hA hB) hAB).trans (by nlinarith)
  have h3 : ‖1 + D‖ ≤ 2 := (norm_add_le_of_le (norm_one (α := ComplexQuat)).le hD).trans (by linarith)
  have h12 := norm_add_le_of_le hAB (norm_mul_le_of_le hP hD)
  have h4 := norm_mul_le_of_le (norm_mul_le_of_le hP he) h3
  exact (norm_add_le_of_le (norm_add_le_of_le h12 (norm_mul_le_of_le he hD)) h4).trans (le_of_eq (by ring))
theorem norm_sandwich_sub_le (a a' Q W : ComplexQuat) (w : UnitQuaternion) {r τ σ ω : ℝ} (hτ : τ ≤ 1 / 32)
    (ha : ‖a‖ ≤ τ) (ha' : ‖a'‖ ≤ τ) (hQ : ‖Q‖ ≤ τ) (hta : ‖a.trace‖ ≤ τ ^ 2) (hta' : ‖a'.trace‖ ≤ τ ^ 2)
    (hr : |r - 1| ≤ σ) (hW : ‖W‖ ≤ ω) (hωτ : ω ≤ τ) : ‖Matrix.adjugate (unitPart (1 + a)) *
        (((r : ℝ) : ℂ) • (1 : ComplexQuat) + a + Q + conjByUnit w (Matrix.adjugate a') + W) *
        conjByUnit w (unitPart (1 + a')) - ((r : ℝ) : ℂ) • (1 : ComplexQuat) - Q‖ ≤
      200 * τ ^ 2 + 12 * σ * τ + ω := by
  have hτ0 := (norm_nonneg a).trans ha
  have hσ0 := (abs_nonneg _).trans hr
  have leg (x : ComplexQuat) (hx : ‖x‖ ≤ τ) (ht : ‖x.trace‖ ≤ τ ^ 2) :
      LinearApprox (unitPart (1 + x)) (-Matrix.adjugate x) (3 * τ) := by
    refine ⟨by rw [norm_neg, norm_adjugate]; linarith, fun _ => ?_⟩
    have he : ‖unitPart (1 + x) - 1 - purePart x‖ ≤ 17 * τ ^ 2 :=
      (norm_unitPart_one_add_sub_le (hx.trans (by linarith))).trans (by gcongr)
    rw [show unitPart (1 + x) - 1 - -Matrix.adjugate x =
        (x.trace / 2) • (1 : ComplexQuat) + (unitPart (1 + x) - 1 - purePart x) by
      rw [adjugate_eq_trace_smul_sub, purePart_eq_sub_half_trace]; module]
    refine (norm_add_le_of_le le_rfl he).trans ?_
    rw [norm_smul, norm_div, Complex.norm_ofNat, CStarRing.norm_one]; linarith [sq_nonneg τ]
  let A := Matrix.adjugate (unitPart (1 + a))
  let D := conjByUnit w (unitPart (1 + a'))
  let B := conjByUnit w (Matrix.adjugate a'); let G := a + Q + B + W
  have hA : LinearApprox A (-a) (3 * τ) := by
    have neg (x : ComplexQuat) : Matrix.adjugate (-x) = -Matrix.adjugate x := by
      rw [← neg_one_smul ℂ x, adjugate_map_smul, neg_one_smul]
    simpa only [A, neg, adjugate_adjugate_eq_self] using (leg a ha hta).adjugate
  have hD : LinearApprox D (-B) (3 * τ) := by
    simpa only [D, B, conjByUnit, mul_neg, neg_mul] using (leg a' ha' hta').conj w
  have hG : LinearApprox (1 + G) G (4 * τ) := by
    have hB : ‖B‖ ≤ τ := (norm_conjByUnit _ _).le.trans ((norm_adjugate _).le.trans ha')
    exact ⟨(norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ha hQ) hB) hW).trans
      (by linarith), fun _ => by rw [add_sub_cancel_left, sub_self, norm_zero]; positivity⟩
  have hlin := ((hA.mul hG).mul hD).bound (by linarith)
  have hprod := (hA.mul hD).dist (by linarith)
  have e : A * ((r : ℂ) • (1 : ComplexQuat) + a + Q + B + W) * D - (r : ℂ) • (1 : ComplexQuat) - Q =
      (A * (1 + G) * D - 1 - (-a + G + -B)) + W + ((r : ℂ) - 1) • (A * D - 1) := by
    simp only [G, mul_add, add_mul, smul_sub, sub_smul, one_smul, mul_smul_comm, smul_mul_assoc, mul_one]; abel
  rw [e]; refine (norm_add_le_of_le (norm_add_le_of_le hlin hW) le_rfl).trans ?_
  rw [norm_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith only [mul_le_mul hr hprod (norm_nonneg _) hσ0]
end YangMills.Construction.ComplexContours
end
