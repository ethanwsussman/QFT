import YangMills.Polymers.Chains.DifferencesAreNearlyFlatProof
import YangMills.Flow.Coupling.LeastPointsOverAFieldAreOneOrbitProof
import YangMills.Flow.QuaternionWilsonMeasure
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages TorusFields
open FrameEdges (scaledCoords)
namespace ContourMean
section
variable {L n : ℕ}
-- Sites
private def latticeSite (d : ℤ) (z : Fin 4 → ℤ) : PeriodicLattice.Site L n d := PeriodicLattice.offsetSite 0 z
private theorem latticeSite_offset (d : ℤ) (z h : Fin 4 → ℤ) : PeriodicLattice.offsetSite (latticeSite
    (L := L) (n := n) d z) h = latticeSite d (z + h) := PeriodicLattice.BlockPaths.offsetSite_offsetSite 0 z h
private theorem latticeSite_add_single (d : ℤ) (z : Fin 4 → ℤ) (μ : Fin 4) (c : ℤ) :
    latticeSite (L := L) (n := n) d (z + Pi.single μ c) = latticeSite d z + c • PeriodicLattice.unitStep L n d μ := by
  rw [← latticeSite_offset, PeriodicLattice.BlockPaths.offsetSite_single]
-- Paths
def stepVector (st : PathStep) : Fin 4 → ℤ :=
  if st.2 then Pi.single st.1 1 else -Pi.single st.1 1
def pathDisplacement : List PathStep → Fin 4 → ℤ
  | [] => 0
  | st :: r => stepVector st + pathDisplacement r
private theorem endpoint_add_pathDisplacement (z : Fin 4 → ℤ) (p : List PathStep) :
    LatticePaths.endpoint z p = z + pathDisplacement p := by
  induction p generalizing z with
  | nil => simp [LatticePaths.endpoint, pathDisplacement]
  | cons st r ih =>
    change LatticePaths.endpoint (z + stepVector st) r = z + (stepVector st + pathDisplacement r)
    rw [ih, add_assoc]
theorem pathDisplacement_append (p q : List PathStep) :
    pathDisplacement (p ++ q) = pathDisplacement p + pathDisplacement q := by
  simpa only [endpoint_add_pathDisplacement, zero_add] using LatticePaths.endpoint_append 0 p q
theorem pathDisplacement_reverse (p : List PathStep) : pathDisplacement (reversePath p) = -pathDisplacement p := by
  apply eq_neg_of_add_eq_zero_right
  simpa only [endpoint_add_pathDisplacement, zero_add] using LatticePaths.endpoint_reversePath 0 p
private def bondOfStep (d : ℤ) (z : Fin 4 → ℤ) (st : PathStep) : PeriodicLattice.Bond L n d :=
  if st.2 then PeriodicLattice.Bond.forwardFrom (latticeSite d z) st.1
  else PeriodicLattice.Bond.backwardFrom (latticeSite d z) st.1
private def bondsOfPath (d : ℤ) : (Fin 4 → ℤ) → List PathStep → List (PeriodicLattice.Bond L n d)
  | _, [] => []
  | z, st :: r => bondOfStep d z st :: bondsOfPath d (z + stepVector st) r
private theorem bondsOfPath_append (d : ℤ) (p q : List PathStep) (z : Fin 4 → ℤ) :
    bondsOfPath (L := L) (n := n) d z (p ++ q) = bondsOfPath d z p ++ bondsOfPath d (z + pathDisplacement p) q := by
  induction p generalizing z with
  | nil => simp [bondsOfPath, pathDisplacement]
  | cons st r ih => simp [bondsOfPath, ih, pathDisplacement, add_assoc]
private theorem latticeSite_sub_unitStep (d : ℤ) (z : Fin 4 → ℤ) (μ : Fin 4) : latticeSite
    (L := L) (n := n) d z - PeriodicLattice.unitStep L n d μ = latticeSite d (z + stepVector (μ, false)) := by
  simpa [stepVector, Pi.single_neg, sub_eq_add_neg] using
    (latticeSite_add_single (L := L) (n := n) d z μ (-1)).symm
private theorem flowAlong_eq (d : ℤ) (μ : Fin 4) (c : ℤ) (z : Fin 4 → ℤ) : PeriodicLattice.flowAlong
    (latticeSite (L := L) (n := n) d z) μ c = bondsOfPath d z (List.replicate c.natAbs (μ, decide (0 ≤ c))) := by
  unfold PeriodicLattice.flowAlong; by_cases h : 0 ≤ c
  · simp only [h, if_true, decide_true, show c.toNat = c.natAbs by omega]; generalize c.natAbs = m
    induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      have hs := latticeSite_add_single (L := L) (n := n) d z μ 1; rw [one_zsmul] at hs
      simp only [List.replicate_succ, bondsOfPath, PeriodicLattice.forwardAxisPath, bondOfStep, stepVector, if_true]
      rw [← hs, ih]
  · simp only [h, if_false, decide_false, show (-c).toNat = c.natAbs by omega]; generalize c.natAbs = m
    induction m generalizing z with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, bondsOfPath, PeriodicLattice.backwardAxisPath,
        bondOfStep, Bool.false_eq_true, if_false]
      rw [latticeSite_sub_unitStep, ih]
private theorem forwardFlow_eq (d : ℤ) (μ : Fin 4) (c : ℕ) (z : Fin 4 → ℤ) : PeriodicLattice.forwardAxisPath
    (latticeSite (L := L) (n := n) d z) μ c = bondsOfPath d z (List.replicate c (μ, true)) := by
  simpa [PeriodicLattice.flowAlong] using flowAlong_eq (L := L) (n := n) d μ (c : ℤ) z
theorem pathDisplacement_replicate (μ : Fin 4) (c : ℤ) :
    pathDisplacement (List.replicate c.natAbs (μ, decide (0 ≤ c))) = Pi.single μ c := by
  have hμ : c • LatticeFractionalIntegration.basisVector μ = Pi.single μ c := by
    rw [LatticeFractionalIntegration.basisVector, ← Pi.single_smul, zsmul_eq_mul, mul_one, Int.cast_id]
  simpa only [LatticePaths.axisBondPath, Pi.single_eq_same, endpoint_add_pathDisplacement, zero_add, hμ] using
    LatticePaths.endpoint_axisBondPath (Pi.single μ c) μ 0
private def offsetPath (h : Fin 4 → ℤ) (l : List (Fin 4)) : List PathStep :=
  l.flatMap fun μ => List.replicate (h μ).natAbs (μ, decide (0 ≤ h μ))
private theorem stepsThroughAxes_eq (d : ℤ) (h : Fin 4 → ℤ) (l : List (Fin 4)) (z : Fin 4 → ℤ) :
    PeriodicLattice.stepsThroughAxes h (latticeSite (L := L) (n := n) d z) l = bondsOfPath d z (offsetPath h l) := by
  induction l generalizing z with
  | nil => rfl
  | cons μ l ih =>
    simp only [offsetPath, List.flatMap_cons] at ih ⊢
    rw [bondsOfPath_append, pathDisplacement_replicate, PeriodicLattice.stepsThroughAxes, flowAlong_eq,
      ← latticeSite_add_single, ih]
end
section FrameSide
variable {F : BlockFrame}
theorem siteOfCoords_add_stepVector (j : ℕ) (z : Fin 4 → ℤ) (st : PathStep) :
    (siteOfCoords j (z + stepVector st) : F.Site j) = siteOfCoords j z + stepDisplacement j st :=
  NearlyFlatDifferences.siteOfCoords_add_step j z st
private theorem siteOfCoords_pathDisplacement (j : ℕ) (l : List PathStep) :
    (siteOfCoords j (pathDisplacement l) : F.Site j) = GaugeFixing.pathDisplacement j l := by
  simpa only [endpoint_add_pathDisplacement, zero_add, GaugeFixing.siteOfCoords_zero] using
    (ChartOverTop.siteOfCoords_endpoint (F := F) j 0 l)
private theorem pathHolonomy_append {j : ℕ} (X : F.GaugeField j) (p q : List PathStep) (z : Fin 4 → ℤ) :
    pathHolonomy X (siteOfCoords j z) (p ++ q) =
      pathHolonomy X (siteOfCoords j z) p * pathHolonomy X (siteOfCoords j (z + pathDisplacement p)) q := by
  simpa only [GaugeFixing.siteOfCoords_add, siteOfCoords_pathDisplacement] using
    GaugeFixing.pathHolonomy_append X p q (siteOfCoords j z)
private theorem pathHolonomy_reversePath {j : ℕ} (X : F.GaugeField j) (p : List PathStep) (z : Fin 4 → ℤ) :
    pathHolonomy X (siteOfCoords j (z + pathDisplacement p)) (reversePath p) =
      (pathHolonomy X (siteOfCoords j z) p)⁻¹ := by
  simpa only [GaugeFixing.siteOfCoords_add, siteOfCoords_pathDisplacement] using
    GaugeFixing.pathHolonomy_reversePath X p (siteOfCoords j z)
end FrameSide
section EvaluationMaps
variable {L n : ℕ} {F : BlockFrame}
variable {d : ℤ} {t : ℕ} {U : PeriodicLattice.Bond L n d → Matrices.ComplexMatrix2}
    {X : F.GaugeField t} (hU : U ∈ PeriodicLattice.compactGaugeFields L n d)
    (hR : ∀ (z : Fin 4 → ℤ) (μ : Fin 4), U (PeriodicLattice.Bond.forwardFrom (latticeSite d z) μ) =
      SoftAverages.quaternionToMatrix ((X (siteOfCoords t z) μ : UnitQuaternion) : ℍ[ℝ]))
include d t U X hU hR
private theorem value_bondOfStep (z : Fin 4 → ℤ) (st : PathStep) : U (bondOfStep d z st) =
      SoftAverages.quaternionToMatrix ((linkValue X (siteOfCoords t z) st : UnitQuaternion) : ℍ[ℝ]) := by
  cases st with
  | mk μ b =>
    cases b
    · have hb : (PeriodicLattice.Bond.backwardFrom (latticeSite (L := L) (n := n) d z) μ) =
          (PeriodicLattice.Bond.forwardFrom (latticeSite d (z + stepVector (μ, false))) μ).opposite := by
        have h := latticeSite_sub_unitStep (L := L) (n := n) d z μ; refine PeriodicLattice.Bond.ext ?_ h
        · show latticeSite d z = latticeSite d (z + stepVector (μ, false)) + PeriodicLattice.unitStep L n d μ
          rw [← h]; abel
      have hv : (X (siteOfCoords t z - BlockAverages.unitStep t μ) μ) = X (siteOfCoords t (z + stepVector (μ, false))) μ := by
        rw [siteOfCoords_add_stepVector]; simp [stepDisplacement, sub_eq_add_neg]
      simp only [bondOfStep, linkValue]; simp only [Bool.false_eq_true, if_false]
      rw [hb, hU.2 _ (Set.mem_univ _), hR, hv, SharedProofs.quaternionToMatrix_inv]
    · simpa only [bondOfStep, linkValue, if_true] using hR z μ
private theorem holonomy_bondsOfPath (p : List PathStep) (z : Fin 4 → ℤ) :
    PeriodicLattice.pathHolonomy U (bondsOfPath d z p) =
      SoftAverages.quaternionToMatrix ((pathHolonomy X (siteOfCoords t z) p : UnitQuaternion) : ℍ[ℝ]) := by
  induction p generalizing z with
  | nil =>
    simp only [bondsOfPath, PeriodicLattice.pathHolonomy, pathHolonomy]
    simp [SoftAverages.quaternionToMatrix_one]
  | cons st r ih =>
    have := ih (z + stepVector st); simp only [PeriodicLattice.pathHolonomy] at this
    simp only [bondsOfPath, PeriodicLattice.pathHolonomy, pathHolonomy, List.map_cons, List.prod_cons]
    rw [this, value_bondOfStep hU hR, Submonoid.coe_mul, SoftAverages.quaternionToMatrix_mul, siteOfCoords_add_stepVector]
end EvaluationMaps
theorem pathDisplacement_axisPath (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) : pathDisplacement (axisPath h π) = h := by
  simpa only [endpoint_add_pathDisplacement, zero_add] using (LatticePaths.axisPath_spec h π).2
theorem pathDisplacement_line (i : Fin 4) (c : ℕ) :
    pathDisplacement (List.replicate c (i, true)) = (c : ℤ) • Pi.single i 1 := by
  rw [← Pi.single_smul', smul_eq_mul, mul_one]; simpa using pathDisplacement_replicate i (c : ℤ)
private theorem pathHolonomy_bondContour {F : BlockFrame} {t : ℕ} (X : F.GaugeField t) (c : ℕ) (h : Fin 4 → ℤ)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) (z : Fin 4 → ℤ) : pathHolonomy X (siteOfCoords t z) (bondContour c h π i) =
    pathHolonomy X (siteOfCoords t z) (axisPath h π) * pathHolonomy X (siteOfCoords t (z + h))
    (List.replicate c (i, true)) * (pathHolonomy X (siteOfCoords t (z + Pi.single i (c : ℤ))) (axisPath h π))⁻¹ := by
  unfold bondContour
  have e : z + pathDisplacement (axisPath h π ++ List.replicate c (i, true)) =
      (z + Pi.single i (c : ℤ)) + pathDisplacement (axisPath h π) := by
    rw [pathDisplacement_append, pathDisplacement_axisPath, pathDisplacement_line,
      ← Pi.single_smul', smul_eq_mul, mul_one]; abel
  rw [pathHolonomy_append, e, pathHolonomy_reversePath, pathHolonomy_append, pathDisplacement_axisPath]
variable {L n k j : ℕ}
-- Tower
private theorem blockBox_eq_cube (L : ℕ) : (centredCube L : Set (Fin 4 → ℤ)) = PeriodicLattice.blockIndexBox L := by
  ext h
  simp only [Finset.mem_coe, centredCube, Fintype.mem_piFinset, Finset.mem_Icc,
    PeriodicLattice.blockIndexBox, Set.mem_setOf_eq, PeriodicLattice.centreToFaceSteps]
variable (S : PeriodicLattice.BlockPaths.LevelPair L n
    (PeriodicLattice.levelDepth k (j + 1)) (PeriodicLattice.levelDepth k j))
include S
private theorem lift_centre (w : Fin 4 → ℤ) :
    (latticeSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) w).toSublattice
        (PeriodicLattice.levelDepth k j) = latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L w) := by
  exact Subtype.ext ((PeriodicLattice.ChartInvariance.coe_toSublattice S.chart.L_pos _ S.chart.level_le).trans
    (FrameEdges.coe_coarse S.chart.L_pos w))
private theorem contourLeg_eq (w h : Fin 4 → ℤ) (hb : h ∈ PeriodicLattice.blockIndexBox L) (π : Equiv.Perm (Fin 4)) :
    contourLeg (L := L) (m := n) (k := k) (j := j) (latticeSite (PeriodicLattice.levelDepth k (j + 1)) w)
        (latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L w + h)) π =
      bondsOfPath (PeriodicLattice.levelDepth k j) (scaledCoords L w) (axisPath h π) := by
  have hoff := S.blockOffset_offsetSite (latticeSite (PeriodicLattice.levelDepth k (j + 1)) w) hb
  rw [lift_centre S, latticeSite_offset] at hoff; unfold contourLeg
  rw [hoff, lift_centre S, stepsThroughAxes_eq]; congr 1
-- Final
private theorem finsum_sitesInBlock (f : PeriodicLattice.Site L n (PeriodicLattice.levelDepth k j) →
    Matrices.ComplexMatrix2) (w : Fin 4 → ℤ) : ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j)
    (latticeSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) w), f x =
    ∑ h ∈ centredCube L, f (latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L w + h)) := by
  let y := latticeSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) w
  have he : PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y =
      PeriodicLattice.offsetSite (y.toSublattice _) '' (PeriodicLattice.blockIndexBox L) := by
    ext x; simp only [S.mem_sitesInBlock, Set.mem_image, eq_comm]
  rw [← finsum_mem_coe_finset, blockBox_eq_cube, he, finsum_mem_image (S.injOn_offsetSite y)]
  refine finsum_mem_congr rfl fun p _ => ?_
  dsimp only [y]; rw [lift_centre S, latticeSite_offset]
end ContourMean
open ContourMean in
theorem contourMeanMatchesFrame_holds (hC : PeriodicLattice.CoordinateDescription) :
    ContourMeanMatchesFrame := fun L hL n k j hn hj F hFL hjF Y U hU hR z μ => by
  obtain ⟨L', t', sd⟩ := F
  obtain rfl : L = L' := hFL.symm
  have S := PeriodicLattice.BlockPaths.levelPair hC hL.1 hL.2 hn hj
  let b := PeriodicLattice.Bond.forwardFrom
    (latticeSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) z) μ
  have hs : b.source = latticeSite (PeriodicLattice.levelDepth k (j + 1)) z := rfl
  have ht : b.target = b.source + PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k (j + 1)) μ := rfl
  have hdir : b.target - b.source = PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k (j + 1)) μ := by
    rw [ht, add_sub_cancel_left]
  have hshift := S.shiftAcross_eq hdir
  have hpath := S.crossingPath_eq hdir
  have hval (h : Fin 4 → ℤ) (hb : h ∈ PeriodicLattice.blockIndexBox L) (π : Equiv.Perm (Fin 4)) : contourHolonomy U b
    (latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L z + h)) π = SoftAverages.quaternionToMatrix
    ((pathHolonomy Y (siteOfCoords j (scaledCoords L z)) (bondContour L h π μ) : UnitQuaternion) : ℍ[ℝ]) := by
    have hhead : latticeSite (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) z +
        PeriodicLattice.unitStep L n (PeriodicLattice.levelDepth k (j + 1)) μ =
        latticeSite (PeriodicLattice.levelDepth k (j + 1)) (z + Pi.single μ 1) := by
      have := latticeSite_add_single (L := L) (n := n) (PeriodicLattice.levelDepth k (j + 1)) z μ 1
      simpa using this.symm
    have hlw1 : scaledCoords L (z + Pi.single μ 1) = scaledCoords L z + Pi.single μ (L : ℤ) := funext fun i => by
      if hi : i = μ then ?pos else simp [scaledCoords, Pi.single_eq_of_ne hi]
      · subst hi; simp [scaledCoords]; ring
    have hlwe : scaledCoords L (z + Pi.single μ 1) + h = scaledCoords L z + h + Pi.single μ (L : ℤ) := by
      rw [hlw1]; abel
    have htr' : PeriodicLattice.shiftAcross b (latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L z + h)) =
      latticeSite (PeriodicLattice.levelDepth k j) (scaledCoords L (z + Pi.single μ 1) + h) := by
      rw [hshift, PeriodicLattice.blockTranslation, ← latticeSite_add_single, hlwe]
    rw [contourHolonomy, ht, hs, hhead, htr', contourLeg_eq S z h hb, contourLeg_eq S _ h hb,
      hpath, forwardFlow_eq, holonomy_bondsOfPath hU hR, holonomy_bondsOfPath hU hR,
      holonomy_bondsOfPath hU hR, _root_.YangMills.Construction.RunningCouplingSlope.ContourMean.pathHolonomy_bondContour, hlw1, Submonoid.coe_mul, Submonoid.coe_mul,
      SoftAverages.quaternionToMatrix_mul, SoftAverages.quaternionToMatrix_mul, SharedProofs.quaternionToMatrix_inv]
  have hdown : refineSite (F := (⟨L, t', sd⟩ : BlockFrame)) (siteOfCoords (j + 1) z) =
    siteOfCoords j (scaledCoords L z) := BlockLines.refineSite_siteOfCoords hjF z
  have hQ : ∀ {ι : Type} (s : Finset ι) (f : ι → ℍ[ℝ]), SoftAverages.quaternionToMatrix (∑ i ∈ s, f i) =
    ∑ i ∈ s, SoftAverages.quaternionToMatrix (f i) := fun s f => map_sum SoftAverages.quaternionToMatrixRingHom f s
  change contourMean U b = _; rw [contourMean, hs, BlockAverages.contourAverage, finsum_sitesInBlock S _ z]
  have hsmul (r : ℝ) (q : ℍ[ℝ]) : SoftAverages.quaternionToMatrix (r • q) = (r : ℂ) •
    SoftAverages.quaternionToMatrix q := MinimizersFormOneGaugeOrbit.qmat_smul r q
  have hweight : (1 / 24 : ℂ) * PeriodicLattice.inverseFourthPowerWeight L = ((1 / (24 * (L : ℝ) ^ 4) : ℝ) : ℂ) := by
    unfold PeriodicLattice.inverseFourthPowerWeight
    push_cast; simp only [zpow_neg, zpow_ofNat, one_div, mul_inv_rev, mul_comm]
  rw [hweight, hsmul, hdown]; simp only [hQ]
  refine congrArg (fun M : Matrices.ComplexMatrix2 => (((1 / (24 * (L : ℝ) ^ 4) : ℝ) : ℂ) • M)) ?_
  exact Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun π _ =>
    hval h (by rw [← blockBox_eq_cube]; exact hh) π
end YangMills.Construction.RunningCouplingSlope
end
