import YangMills.Polymers.Frames.FirstVariationAtAFlatField
import YangMills.Polymers.Frames.ClassicalChainAtGivenNumbersProof
import YangMills.Response.Frames.OneLeastChart
noncomputable section
open YangMills.Construction.BlockAverages
namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {F : BlockFrame}
namespace ReflectionOnBox
theorem period_reflectedFrame (m : ℕ) (l : Fin 4) :
    (reflectedFrame F m).period (reflectedFrame F m).top l = 4 * m := by simp [BlockFrame.period, reflectedFrame]
theorem sourceOffset_of_within {m : ℕ} (hm : 0 < m) {u : (Fin 4 → ℤ) × Fin 4} (hu : BondWithinRadius m u) :
    let z : (reflectedFrame F m).Cell := siteOfCoords (reflectedFrame F m).top u.1
    IsForwardOriented m z u.2 ∧ sourceOffset m z u.2 = u.1 := by
  intro z
  have hv (l) : (z l).valMinAbs = u.1 l := by
    apply valMinAbs_intCast_of_small (p := (reflectedFrame F m).period (reflectedFrame F m).top l) (A := u.1 l)
    right; rw [period_reflectedFrame]
    have := hu.1 l; omega
  have hfold (l) : reflectCoord m (u.1 l) = u.1 l := by rw [reflectCoord, if_pos (hu.1 l)]
  have hfw : IsForwardOriented m z u.2 := by
    have h := hu.2 u.2; simp only [Pi.add_apply, Pi.single_eq_same] at h
    unfold IsForwardOriented; rw [hv, hfold, reflectCoord, if_pos h]
  refine ⟨hfw, funext fun l => ?_⟩; simp only [sourceOffset, if_pos hfw, hv, hfold]
end ReflectionOnBox
open ReflectionOnBox in
theorem reflectedFieldAgreesOnBox (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top) (hm : 2 ≤ m) (hs : ∀ i, 2 * m + 2 <
    F.extent i) : AgreeOnBall (finiteCells F) V (finiteCells (reflectedFrame F m)) (reflectedField m y V) y 0 m := by
  have hm0 : 0 < m := by omega
  refine ⟨fun i => Or.inr (hs i), fun i => Or.inr ?_, fun h _ => ?_, fun b hb => ?_⟩
  · change 2 * m + 2 < 4 * m; omega
  · exact iff_of_true
      (mem_finiteCells_of_pos_extent (F := F) (fun i => by have := hs i; omega) _)
      (mem_finiteCells_of_pos_extent (F := reflectedFrame F m) (fun _ => by change 0 < 4 * m; omega) _)
  · obtain ⟨hfw, hoff⟩ := sourceOffset_of_within (F := F) hm0 hb
    rw [zero_add, reflectedField_apply, if_pos hfw, hoff]

namespace Reflection
theorem reflectedCoord_facts {m N : ℕ} (hm : 0 < m) (hN : N = 4 * m) (z : ZMod N) : (-(2 * (m : ℤ)) <
    z.valMinAbs ∧ z.valMinAbs ≤ 2 * m) ∧ reflectCoord m (z + 1).valMinAbs = reflectCoord m (z.valMinAbs + 1) := by
  subst N; exact ⟨TorusMirror.valMinAbs_mem_range hm z, TorusMirror.triangleFold_valMinAbs_add_one hm z⟩
variable (m : ℕ) (y : F.Cell) (V : F.GaugeField F.top)
def reflectedCoords (z : (reflectedFrame F m).Site (reflectedFrame F m).top) : Fin 4 → ℤ :=
  fun l => reflectCoord m (z l).valMinAbs
def orientation (z : (reflectedFrame F m).Site (reflectedFrame F m).top) (i : Fin 4) : Bool :=
  decide (reflectCoord m ((z i).valMinAbs + 1) = reflectCoord m (z i).valMinAbs + 1)
def nextCoords (z : (reflectedFrame F m).Cell) (i : Fin 4) : Fin 4 → ℤ :=
  fun l => reflectCoord m ((z l).valMinAbs + (Pi.single i 1 : Fin 4 → ℤ) l)
theorem nextCoords_eq (z : (reflectedFrame F m).Cell) (i : Fin 4) : nextCoords m z i = reflectedCoords m z +
      Pi.single i (if orientation m z i then (1 : ℤ) else -1) := funext fun l => by
  rcases eq_or_ne l i with rfl | h
  · have hd : reflectCoord m ((z l).valMinAbs + 1) = reflectCoord m (z l).valMinAbs + 1 ∨ reflectCoord m
      ((z l).valMinAbs + 1) = reflectCoord m (z l).valMinAbs - 1 := TorusMirror.triangleFold_add_one m (z l).valMinAbs
    simp only [nextCoords, reflectedCoords, orientation, Pi.add_apply, Pi.single_eq_same, decide_eq_true_eq]
    split_ifs <;> omega
  · simp [nextCoords, reflectedCoords, Pi.single_eq_of_ne h]
theorem orientation_add_unitStep (z : (reflectedFrame F m).Site (reflectedFrame F m).top)
    (μ ν : Fin 4) (h : μ ≠ ν) : orientation m (z + unitStep _ μ) ν = orientation m z ν := by
  suffices e : (z + unitStep (reflectedFrame F m).top μ :
      (reflectedFrame F m).Site (reflectedFrame F m).top) ν = z ν by simp only [orientation, e]
  · simp [unitStep, siteOfCoords, Pi.single_eq_of_ne h.symm]
def reflectedSite (z : (reflectedFrame F m).Site (reflectedFrame F m).top) : F.Cell :=
  y + siteOfCoords F.top (reflectedCoords m z)
theorem nextSite_eq (z : (reflectedFrame F m).Cell) (i : Fin 4) : y + siteOfCoords F.top (nextCoords m z i) =
      reflectedSite m y z + stepDisplacement F.top (i, orientation m z i) := by
  rw [nextCoords_eq, BlockAverages.siteOfCoords_add, reflectedSite, add_assoc]
  cases orientation m z i <;> simp [stepDisplacement, unitStep, Pi.single_neg, siteOfCoords_neg]
theorem reflectedSite_add_unitStep (hm : 0 < m) (z : (reflectedFrame F m).Site (reflectedFrame F m).top) (i : Fin 4) :
    reflectedSite m y (z + unitStep _ i) = reflectedSite m y z + stepDisplacement F.top (i, orientation m z i) := by
  rw [← nextSite_eq]; unfold reflectedSite; apply congrArg (fun w => y + siteOfCoords F.top w)
  funext l; rcases eq_or_ne l i with rfl | h
  · simp only [reflectedCoords, nextCoords, Pi.add_apply, unitStep, siteOfCoords, Pi.single_eq_same, Int.cast_one]
    exact (reflectedCoord_facts hm (ReflectionOnBox.period_reflectedFrame (F := F) m l) (z l)).2
  · simp [reflectedCoords, nextCoords, unitStep, siteOfCoords, Pi.single_eq_of_ne h]
theorem reflectedField_eq_linkValue (z : (reflectedFrame F m).Site (reflectedFrame F m).top) (i : Fin 4) :
    reflectedField m y V z i = linkValue V (reflectedSite m y z) (i, orientation m z i) := by
  unfold reflectedField linkValue
  dsimp only
  by_cases h : reflectCoord m ((z i).valMinAbs + 1) = reflectCoord m (z i).valMinAbs + 1
  · simp [orientation, h, reflectedSite, reflectedCoords] <;> rfl
  · simp only [orientation, Pi.single_eq_same, h, if_false, decide_false, Bool.false_eq_true]
    have e := nextSite_eq m y z i
    simp only [orientation, h, decide_false, stepDisplacement, Bool.false_eq_true, if_false, ← sub_eq_add_neg] at e
    exact congrArg (fun x => (V x i)⁻¹) e
end Reflection
open Reflection in
theorem reflectedField_smallCurvature : ReflectedFieldSmallCurvature := by
  rintro F m y V s hm hV ⟨z, μ, ν⟩ hp; have hne : μ ≠ ν := ne_of_lt hp
  unfold plaquetteDefect
  rw [plaquetteHolonomy_eq_four_edges, reflectedField_eq_linkValue, reflectedField_eq_linkValue,
    reflectedField_eq_linkValue, reflectedField_eq_linkValue, reflectedSite_add_unitStep m y hm,
    reflectedSite_add_unitStep m y hm, orientation_add_unitStep m z μ ν hne, orientation_add_unitStep m z ν μ hne.symm]
  rw [← SignedPlaquette.holonomy, SignedPlaquette.defect]; exact hV _ (min_lt_max.2 hne)
end YangMills.Construction.ColdStepAtMirrorFrames
end
section
namespace YangMills.Construction.ColdStepAtMirrorFrames.ChartShift
open BlockAverages
variable {F : BlockFrame}
theorem defect_bounds (V : F.GaugeField F.top) (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    {r : ℝ} (hr : 0 ≤ r) (hw : ∀ x i, ¬ IsAxialTreeBond (x, i) → ‖w x i - w' x i‖ ≤ r) :
    (∀ p, plaquetteDefect (chartedField w V) p ≤ plaquetteDefect (chartedField w' V) p + 4 * r) ∧
    ∀ c h π, h ∈ centredCube F.blockSide → ‖contourHolonomyDefect (chartedField w V) V c h π - 1‖ ≤
        ‖contourHolonomyDefect (chartedField w' V) V c h π - 1‖ + 5 * (F.blockSide : ℝ) * r := by
  have hmove := ChartOverTop.chartedField_dist_le_of_not_tree w w' V r hw hr
  refine ⟨ChartOverTop.plaquetteDefect_le_add hmove hr, fun c h π hh => ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (contourHolonomyDefect (chartedField w' V) V c h π) 1).trans ?_
  rw [add_comm]; refine add_le_add le_rfl ?_
  simp only [contourHolonomyDefect, Submonoid.coe_mul]
  rw [← sub_mul, norm_mul, norm_coe_unitQuaternion, mul_one]
  refine (ChartOverTop.norm_sub_pathHolonomy_le hmove _ _).trans (mul_le_mul_of_nonneg_right ?_ hr)
  exact_mod_cast LatticePaths.length_bondContour_le_all π c.2 hh
theorem chartShiftLipschitz_holds : ChartShiftLipschitz := fun _ V w η _ _ hη hr => by
  have hs := norm_stepCoordinates_le η hη hr
  exact ⟨hs, defect_bounds V (fun x i => w x i + stepCoordinates η x i) w hr fun x i _ => by simpa only [add_sub_cancel_left] using hs x i⟩
end YangMills.Construction.ColdStepAtMirrorFrames.ChartShift
namespace YangMills.Construction.ColdStepAtMirrorFrames.FrameDensity
open BlockAverages Interpolation
variable {F : BlockFrame}
theorem minimalCellShare_translate (hs : ∀ i, 2 ≤ F.extent i) {a : ℝ} (hcub : ∀ i j, F.extent i = F.extent j) {s δ : ℝ} {N : ℕ → ℝ}
    {V : F.GaugeField F.top} (hsh : HasRegularCellShares a δ s N (finiteCells F) V) (Y h : F.Cell) :
    minimalCellShare a (finiteCells F) (Y + h) (translateField h V) = minimalCellShare a (finiteCells F) Y V := by
  have honsite (x : F.Cell) : CubicSymmetry.actSite ⟨1, fun _ => 1, siteCoords h⟩ F.top x = x + h := by
    simp only [CubicSymmetry.actSite, Equiv.Perm.coe_one, id_eq, one_mul, Nat.sub_self, pow_zero]
    change siteOfCoords (F := F) F.top (siteCoords x + siteCoords h) = _
    rw [siteOfCoords_add, BlockAverages.siteOfCoords_siteCoords, BlockAverages.siteOfCoords_siteCoords]
  have hcar : CubicSymmetry.TransportsField ⟨1, fun _ => 1, siteCoords h⟩ V (translateField h V) := fun x k => by
    rw [honsite]; simp [CubicSymmetry.actStep, linkValue, translateField]; rfl
  have hiso := hsh.2.2.2.2.1 ⟨1, fun _ => 1, siteCoords h⟩ (finiteCells F) (translateField h V)
    ⟨fun _ => Or.inl rfl, hcub⟩ (fun z => ⟨fun _ => CellShares.mem_finiteCells hs _, fun _ => CellShares.mem_finiteCells hs _⟩) hcar Y
  rwa [honsite] at hiso
theorem framesNearAtTop_of_bounds {L : ℕ} {a σ C ω : ℝ} {c : ColdChainParameters} {m : ℕ} {V : F.GaugeField F.top}
    (hodd : Odd F.blockSide) (hs0 : ∀ i, 0 < F.extent i) (hS : ∀ star, FrameSmallness star a c.ρA c.δ₂ c.κ₂ C σ c.Kk m V)
    (hgap : ∀ b ∈ chordBonds (finiteCells F), ‖frameGap a c.ρA m b V‖ ≤ ω)
    (hdec : ∀ b ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions),
      1 ≤ k → k ≤ 3 → AreUnitVectors X →
      ‖bondDeriv (frameGap a c.ρA m b) V e X‖ ≤ ω * Real.exp (-(c.δ₂ / 4 * bondListDistance (enclosingCell b.1) e)))
    (hsize : C * σ ≤ 1 / (64 * (L : ℝ))) (hcold : 5 / 8 * σ + 4 * ω ≤ c.σA) (hω0 : 0 ≤ ω) :
    FramesNearAtTop L a σ C ω c m V := by
  refine ⟨hS, hgap, hdec, fun θ hθ => ⟨fun b hb => ?_, fun p hp => ?_⟩⟩
  · have mem (star) : stepFrame star a c.ρA m b V ∈ Metric.closedBall 0 (C * σ) :=
      mem_closedBall_zero_iff.mpr ((hS star).norm_le b hb)
    exact (mem_closedBall_zero_iff.mp ((convex_closedBall (0 : imaginaryQuaternions) (C * σ))
      (mem true) (mem false) (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel _ _))).trans hsize
  · have h1 := (ChartShift.defect_bounds V (fun z i => interpolatedFrame θ a c.ρA m (z, i) V)
      (frameCoordField true a c.ρA m V) hω0 (fun x i ht => by
        have hb := (blocksCoverLowerLevel.mem_chordBonds_iff hodd hs0 (x, i)).mpr ht
        have e : interpolatedFrame θ a c.ρA m (x, i) V - frameCoordField true a c.ρA m V x i =
            θ • frameGap a c.ρA m (x, i) V := by
          simp only [interpolatedFrame, frameCoordField, frameGap]; module
        rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hgap _ hb))).1 p
    have h2 := (hS true).small_curvature p hp; simp only [if_true] at h2; linarith
end YangMills.Construction.ColdStepAtMirrorFrames.FrameDensity
end

namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
namespace SmallFrames
theorem isSmallCurvature_gaugeTransform {j : ℕ} {s : ℝ} (γ : F.Site j → UnitQuaternion) {X : F.GaugeField j}
    (hX : IsSmallCurvature s X) : IsSmallCurvature s (gaugeTransform γ X) := fun p hp =>
  lt_of_eq_of_lt (GaugeFixing.plaquetteDefect_gaugeTransform _ _ _) (hX p hp)
theorem plaquetteDefect_translateField {j : ℕ} (u : F.Site j) (X : F.GaugeField j)
    (p : F.Site j × Fin 4 × Fin 4) : plaquetteDefect (translateField u X) p = plaquetteDefect X (p.1 - u, p.2) := by
  obtain ⟨x, μ, ν⟩ := p
  simp only [plaquetteDefect, PlaquetteExpansion.plaquetteHolonomy_eq, translateField, add_sub_right_comm]
theorem isSmallCurvature_translateField {j : ℕ} {s : ℝ} (u : F.Site j) {X : F.GaugeField j}
    (hX : IsSmallCurvature s X) : IsSmallCurvature s (translateField u X) := fun p hp =>
  lt_of_eq_of_lt (plaquetteDefect_translateField _ _ _) (hX _ hp)
theorem blockSide_odd_and_extent_ge {L : ℕ} (hL : Odd L) (hF : IsBlockTorus L F) :
    Odd F.blockSide ∧ ∀ i, 2 ≤ F.extent i := by
  obtain ⟨hFL, n, hn, hside⟩ := hF; exact ⟨hFL ▸ hL, fun i => by rw [hside]; omega⟩
theorem frameBoundConstant_pos {a : ℝ} {L : ℕ} {c : ColdChainParameters} (hc : c.Admissible a L) :
    0 < frameBoundConstant c := by
  obtain ⟨⟨-, -, -, -, -, hK, -, hKk⟩, -⟩ := hc.classical
  unfold frameBoundConstant; positivity [hKk 1, hKk 2, hKk 3]
theorem lowOrder_le_sum {K : ℕ → ℝ} (hK : ∀ k, 0 < K k) {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) : K k ≤ K 1 + K 2 + K 3 := by
  interval_cases k <;> linarith [hK 1, hK 2, hK 3]
theorem reflectedGauge_zero (m : ℕ) (y : F.Cell) (γ : F.Cell → UnitQuaternion) :
    reflectedGauge m y γ (0 : (reflectedFrame F m).Cell) = γ y := by
  unfold reflectedGauge
  have e : (fun l => reflectCoord m (((0 : (reflectedFrame F m).Cell) l).valMinAbs)) = 0 := funext fun l => by
    simp [reflectCoord]
  rw [e, BlockAverages.siteOfCoords_zero, add_zero]
theorem enclosingCell_reflectedBond (hL : Odd F.blockSide) (hs : ∀ i, 2 ≤ F.extent i) {m : ℕ} (hm : 16 ≤ m)
    (b : F.Site F.depth × Fin 4) : enclosingCell (reflectedBond m b).1 = (0 : (reflectedFrame F m).Cell) := by
  have ho := (GaugeFixing.cellOffset_mem_and_eq (fun i => zero_lt_two.trans_le (hs i)) hL b.1).1
  have hs' (i) : 2 ≤ (reflectedFrame F m).extent i := show 2 ≤ 4 * m by omega
  have h := BlockOffsets.enclosingCell_offset (F := reflectedFrame F m) hL hs' 0 _ ho
  rwa [cellCentre_zero, zero_add] at h
open Reflection in
theorem reflectedField_gaugeTransform {m : ℕ} (y : F.Cell) (V : F.GaugeField F.top)
    (γ : F.Cell → UnitQuaternion) (hm : 0 < m) :
    reflectedField m y (gaugeTransform γ V) = gaugeTransform (reflectedGauge m y γ) (reflectedField m y V) := by
  funext z i
  change reflectedField m y (gaugeTransform γ V) z i = γ (reflectedSite m y z) * reflectedField m y V z i *
      (γ (reflectedSite m y (z + unitStep _ i)))⁻¹
  rw [reflectedField_eq_linkValue, reflectedField_eq_linkValue,
    reflectedSite_add_unitStep m y hm, GaugeFixing.linkValue_gaugeTransform]
theorem reflectedField_translateField (m : ℕ) (y h : F.Cell) (V : F.GaugeField F.top) :
    reflectedField m (y + h) (translateField h V) = reflectedField m y V := by
  funext z i; simp only [reflectedField, translateField]
  have e (u : F.Cell) : y + h + u - h = y + u := by abel
  simp only [e]
end SmallFrames
open SmallFrames in
theorem frames_small (hMF : ReflectedFrameChainBounds) (hGa : MinimizingChartGaugeCovariant)
    (hTr' : TranslationOfMinimizingChart) : framesSmallStatement := by
  classical
  obtain ⟨hSh, hTr⟩ := hTr'
  intro a L c ha hL hc; obtain ⟨⟨hρ0, hρ1, hs₀, hδ, hκ, hK, hC, hKk⟩, hcl⟩ := hc.classical
  have hδκ : c.δ₂ / 4 ≤ c.κ₂ := by linarith
  have hKs0 : 0 < c.Kk 1 + c.Kk 2 + c.Kk 3 := by positivity [hKk 1, hKk 2, hKk 3]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 2 * c.C + 5 * L + 16 ^ 3 * (c.Kk 1 + c.Kk 2 + c.Kk 3) + 2 := ⟨_, rfl⟩
  have hC2 : 2 ≤ C := by
    rw [hCdef]; linarith [mul_pos (by norm_num : (0 : ℝ) < 16 ^ 3) hKs0]
  have hCpos : 0 < C := by linarith
  refine ⟨C, min (min 1 (4 / 5 * c.s₀)) (c.ρA / (2 * C)), by linarith, ?_, ?_⟩
  · refine lt_min (lt_min one_pos (by positivity)) (by positivity)
  intro σ m F V hσ hσ₁ hm hgap hF hV; obtain ⟨⟨hσ1, hσmax⟩, hσρ⟩ := (le_min_iff.mp hσ₁).imp le_min_iff.mp id
  have hσs : 5 / 4 * σ ≤ c.s₀ := by linarith only [hσmax]
  have hspos : 0 < 5 / 4 * σ := by positivity
  have hσA : 5 / 4 * σ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  obtain ⟨hOdd, hs2⟩ := blockSide_odd_and_extent_ge hL hF
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs2 i; omega
  obtain ⟨hleast, hsm, hdec, _⟩ := hcl F (5 / 4 * σ) V hF hspos hσs hV
  have hclause := hc.estimates F (5 / 4 * σ) V hF hspos hσA hV
  have hmirror : (∀ i, 4 * m + 5 < F.extent i) → ReflectedFrameBounds a σ c m V := fun hbig =>
    hMF a L c ha hL hc F m σ V hF hm hσ hσs hbig hV
  have unique {G : BlockFrame} {U : G.GaugeField G.top} (hG : IsBlockTorus L G) (hU : IsSmallCurvature (5 / 4 * σ) U) :=
    let hg := blockSide_odd_and_extent_ge hL hG
    TopLevelSites.minimizingCoordinates_cold hg.1 (show c.ρA < Real.pi by linarith [Real.pi_gt_three]) le_rfl
      (hc.estimates G _ U hG hspos hσA hU).minimizer
  have covariant {G : BlockFrame} {U : G.GaugeField G.top} (hG : IsBlockTorus L G)
      (hU : IsSmallCurvature (5 / 4 * σ) U) (γ : G.Cell → UnitQuaternion) :=
    let hg := blockSide_odd_and_extent_ge hL hG
    ((unique hG (isSmallCurvature_gaugeTransform γ hU)).2.2 _
      (hGa G a c.ρA U _ γ hg.1 hg.2 (hcl G _ U hG hspos hσs hU).1)).symm
  have hwc (p : F.Site F.depth × Fin 4 × Fin 4) (hp : p.2.1 < p.2.2) :
      plaquetteDefect (chartedField (minimizingCoordinates a (finiteCells F) V c.ρA) V) p < 5 / 4 * σ / 8 := by
    have hall := blocksCoverLowerLevel F hOdd hs0
    exact (unique hF hV).2.1 p ((FrameTorusAction.mem_innerPlaquettes_iff_of_all_sites hall p).mpr hp)
  have hmove (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (hw : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 - minimizingCoordinates a (finiteCells F) V c.ρA b.1 b.2‖ ≤ σ / 1024) :=
    ChartShift.defect_bounds V w (minimizingCoordinates a (finiteCells F) V c.ρA) (r := σ / 1024) (by positivity)
      fun x i ht => hw (x, i) ((blocksCoverLowerLevel.mem_chordBonds_iff hOdd hs0 _).mpr ht)
  have hnearcold (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (hw : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 - minimizingCoordinates a (finiteCells F) V c.ρA b.1 b.2‖ ≤ σ / 1024) :
      IsSmallCurvature (5 / 8 * σ) (chartedField w V) := fun p hp => by
    exact ((hmove w hw).1 p).trans_lt (by linarith [hwc p hp])
  intro M hCM flag
  have hcase : stepFrame (F := F) flag a c.ρA m = torusCoordinate a c.ρA ∨
      (flag = false ∧ ∀ i, 4 * m + 5 < F.extent i) := by
    cases flag
    · by_cases hbig : ∀ i, 4 * m + 5 < F.extent i
      · exact Or.inr ⟨rfl, hbig⟩
      · left; funext b V'; simp [stepFrame, bondFrameCoord, hbig, torusCoordinate]
    · exact Or.inl rfl
  have hF0 (b : F.Site F.depth × Fin 4) (V' : F.GaugeField F.top) :
      stepFrame false a c.ρA m b V' = bondFrameCoord a c.ρA m b V' := by simp [stepFrame]
  have hclose (b) (hb : b ∈ chordBonds (finiteCells F)) :
      ‖stepFrame flag a c.ρA m b V - torusCoordinate a c.ρA b V‖ ≤ σ / 1024 := by
    rcases hcase with hW | ⟨hst, hbig⟩
    · rw [hW, sub_self, norm_zero]; positivity
    · subst hst; rw [hF0, Submodule.coe_norm, Submodule.coe_sub]
      refine ((hmirror hbig).near_minimizer b hb).1.trans ?_; nlinarith [mul_le_mul_of_nonneg_right hgap hσ.le]
  have hM : IsBlockTorus L (reflectedFrame F m) := ⟨hF.1, 4 * m, by omega, fun _ => rfl⟩
  have hcell0 := enclosingCell_reflectedBond hOdd hs2 hm
  have hfc : (∀ i, 4 * m + 5 < F.extent i) → ∀ (b : F.Site F.depth × Fin 4) (V' : F.GaugeField F.top),
      bondFrameCoord a c.ρA m b V' =
        minimizingBondCoordinate a c.ρA (finiteCells (reflectedFrame F m)) (reflectedBond m b)
          (reflectedField m (enclosingCell b.1) V') := fun hbig b V' => by
    simp only [bondFrameCoord, if_pos hbig, reflectedBondCoord]
  have hsize (b) (hb : b ∈ chordBonds (finiteCells F)) : ‖stepFrame flag a c.ρA m b V‖ ≤ C * σ := by
    have hh := hsm.1 b hb
    have h2 : c.C * (5 / 4 * σ) + σ / 1024 ≤ C * σ := by
      rw [hCdef]; have h3 : 0 ≤ 5 * (L : ℝ) * σ := by positivity
      have h4 : 0 ≤ 16 ^ 3 * (c.Kk 1 + c.Kk 2 + c.Kk 3) * σ := by positivity
      nlinarith [(show 0 ≤ c.C * σ by positivity)]
    exact (norm_le_norm_add_norm_sub' _ (torusCoordinate a c.ρA b V)).trans ((add_le_add hh (hclose b hb)).trans h2)
  have hhigh (b) (hb : b ∈ chordBonds (finiteCells F)) (k : ℕ) (e : Fin k → F.Site F.top × Fin 4) (X : Fin k →
    imaginaryQuaternions) (hk : 1 ≤ k) (hX : AreUnitVectors X) : ‖bondDeriv (stepFrame flag a c.ρA m b) V e X‖ ≤
    16 ^ k * c.Kk k * Real.exp (-(c.κ₂ * bondListDistance (enclosingCell b.1) e)) := by
    rcases hcase with hW | ⟨hst, hbig⟩
    · rw [hW]; refine (hdec b hb k e X hk hX).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact le_mul_of_one_le_left (hKk k).le (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 16 ^ k)
    · subst hst; exact (hmirror hbig).deriv_bound b hb k e X hk hX
  refine
    { norm_le := fun b hb => (hsize b hb).trans (mul_le_mul_of_nonneg_right hCM hσ.le)
      norm_add_le := ?_
      holonomy_ratio := ?_
      small_curvature := ?_
      deriv_decay := ?_
      deriv_bound := hhigh
      analytic := ?_
      gauge_covariant := ?_
      translation_invariant := ?_ }
  · intro b hb; have h1 := hsize b hb
    suffices h2 : 2 * C * σ ≤ c.ρA by linarith [(show σ / 64 ≤ C * σ by nlinarith)]
    · linarith [(le_div_iff₀ (by positivity : 0 < 2 * C)).mp hσρ]
  · refine @fun e h π hh => ((hmove (frameCoordField flag a c.ρA m V) hclose).2 e h π hh).trans ?_
    refine (add_le_add ((hsm.2 e h π hh).1) le_rfl).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hCM hσ.le); rw [hCdef, hF.1]
    nlinarith [(show 0 ≤ c.C * σ by positivity), (show 0 ≤ 16 ^ 3 * (c.Kk 1 + c.Kk 2 + c.Kk 3) * σ by positivity)]
  · refine @fun p hp => (hnearcold (frameCoordField flag a c.ρA m V) hclose p hp).trans_le ?_
    split_ifs <;> linarith
  · refine @fun b hb k e X hk hk3 hX => (hhigh b hb k e X hk hX).trans ?_
    have h1 : (16 : ℝ) ^ k ≤ 16 ^ 3 := pow_le_pow_right₀ (by norm_num) hk3
    have h2 := lowOrder_le_sum hKk hk hk3
    have h3 : (16 : ℝ) ^ k * c.Kk k ≤ C := by
      calc (16 : ℝ) ^ k * c.Kk k ≤ 16 ^ 3 * (c.Kk 1 + c.Kk 2 + c.Kk 3) := mul_le_mul h1 h2 (hKk k).le (by norm_num)
        _ ≤ C := by
            rw [hCdef]; linarith [(show 0 ≤ c.C by linarith)]
    refine mul_le_mul (h3.trans hCM) ?_ (Real.exp_pos _).le (hCpos.le.trans hCM)
    apply Real.exp_le_exp.mpr
    have h0 : (0 : ℝ) ≤ bondListDistance (enclosingCell b.1) e := by positivity
    linarith [mul_le_mul_of_nonneg_right hδκ h0]
  · intro b hb; rcases hcase with hW | ⟨hst, hbig⟩
    · rw [hW]; exact (hclause.coordinates b hb).1
    · subst hst; exact (hmirror hbig).analytic b hb
  · intro b hb γ; rcases hcase with hW | ⟨hst, hbig⟩
    · rw [hW]; unfold torusCoordinate minimizingBondCoordinate
      rw [congrFun (congrFun (covariant hF hV γ) b.1) b.2]; rfl
    · subst hst; rw [hF0, hF0, hfc hbig, hfc hbig, reflectedField_gaugeTransform (m := m) _ V γ (by omega)]
      have hcoldM₀ := reflectedField_smallCurvature F m (enclosingCell b.1) V (5 / 4 * σ) (by omega) hV
      have e := congrFun (congrFun (covariant hM hcoldM₀
        (reflectedGauge m (enclosingCell b.1) γ)) (reflectedBond m b).1) (reflectedBond m b).2
      unfold minimizingBondCoordinate; rw [e, hcell0, reflectedGauge_zero]; rfl
  · intro b hb h; rcases hcase with hW | ⟨hst, hbig⟩
    · rw [hW]
      have ht := ((unique hF (isSmallCurvature_translateField h hV)).2.2 _ (hTr F a c.ρA V _ h hOdd hs2 hleast)).symm
      unfold torusCoordinate minimizingBondCoordinate
      rw [congrFun (congrFun ht (b.1 + cellCentre F.depth h)) b.2]; simp
    · subst hst; rw [hF0, hF0, hfc hbig, hfc hbig]
      have e1 := hSh F h b.1 hOdd hs2
      simp only [e1.1, (show reflectedBond m (b.1 + cellCentre F.depth h, b.2) = reflectedBond m b from by
        unfold reflectedBond
        simp only [e1.2])]
      rw [reflectedField_translateField m (enclosingCell b.1) h V]
end YangMills.Construction.ColdStepAtMirrorFrames
