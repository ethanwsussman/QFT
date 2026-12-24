import YangMills.Response.Frames.DensitiesOfTheStep
import YangMills.Flow.Coupling.PlainMeanReadsAnyFrameProof
import YangMills.Polymers.Contours.WrittenFieldHasItsCurvatureProof
import YangMills.Response.Frames.ColdExpansionIsAnExpansionBelow
import YangMills.Polymers.Frames.SecondOrderOfADensityAtConstantCurvatureProof
import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
open YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps
open YangMills.Construction.TorusFields Filter
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical
open SecondOrderAtConstantCurvature
theorem flatLimitAtMinimizer (hsec : SecondOrderOnMultiplesOfSide) (hform : FlatLimitFromExpansion)
    (hfam : expansionAtFrameIsCurvatureFamily) (hlow : LocalFamilyOnTori) (hchain : ExpansionAtMinimizingChainField)
    (hlevel : ConstantCurvatureLevelOnTorus) : flatLimitAtMinimizerStatement := by
  intro T hd hL hn₀ htrans hden t x f hx hrow; obtain ⟨g⟩ := lumpGridExists T.L hL
  have hLpos : 0 < T.L := by omega
  haveI : NeZero T.L := ⟨hLpos.ne'⟩
  obtain ⟨hadm, hfam'⟩ := hfam T g hd hL hn₀
  have hcf := hfam' htrans true t x f hx hrow (hden t x f true hx hrow)
  refine hform (torusStepParameters T g) t T.energyRatio 0 _ hadm le_rfl hcf fun X μ ν hX hμν ε hε => ?_
  have hE := one_pos.trans_le hd.one_le_E
  have hEE : T.E ≤ T.energyRatio := le_div_self hE.le hd.η₃_pos hd.η₃_le_one
  obtain ⟨hcl, hsecond, hcentl⟩ :=
    hlow (torusStepParameters T g) t T.decayRate T.E T.energyRatio f hadm rfl rfl hE hEE hrow
  obtain ⟨hlim, _, _, _, hquant⟩ :=
    hsec (torusStepParameters T g) hadm T.L hLpos T.energyRatio (readOnMultiples T.L t f) hcl
  obtain ⟨q, hq1, hq2⟩ := hrow.flat_limit
  set Fm := constantPlaneCurvature X μ ν with hFmdef
  have hFm : IsAntisymmetricCurvature Fm := fun a b => by
    rw [hFmdef, ← curvatureAlong_planeUnitForm]; show planeUnitForm μ ν a b • X = - (planeUnitForm μ ν b a • X)
    rw [SecondOrderAtConstantCurvature.planeUnitForm_antisymm hμν a b, neg_smul]
  let B := TorusLumps.linearPotential Fm
  have hB : IsLinearPotential Fm B := symmetricLinearPotential_isLinearPotential hFm
  have hlimit (c) (c') (Y Y' : imaginaryQuaternions) :
      secondDerivLimitOnMultiples T.L (readOnMultiples T.L t f) c c' Y Y' = q c c' Y Y' := by
    refine tendsto_nhds_unique (hlim c c' Y Y') ((hq1 c c' Y Y').congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with m hm using (hsecond m c c' Y Y' hm).symm
  -- Apply the quantized-flux expansion at one unit of flux. Its quadratic
  -- coefficient vanishes by the flat-limit hypothesis on the lower family.
  obtain ⟨v, hv, hwide⟩ := hquant (planeUnitForm μ ν) X (planeUnitForm_antisymm hμν) hX
  rw [curvatureAlong_planeUnitForm] at hv; simp only [hlimit] at hv
  have hzero : v = 0 := hv.unique (hq2 Fm Fm B B hFm hFm hB hB); obtain ⟨n₂, hw⟩ := hwide ε hε
  obtain ⟨γ₁, hγ₁, hrc⟩ := hchain T.a T.L T.chainParams T.σ T.decayRate T.E T.energyRatio t T.n₀
    (frameRadius x) f hd.one_le_a hd.odd_L hd.chain_admissible hd.σ_pos hrow
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (unit_flux_tendsto.eventually (gt_mem_nhds (lt_min hγ₁ one_pos)))
  refine ⟨max (max 64 T.n₀) (max n₁ n₂), fun n _ hn => ?_⟩
  obtain ⟨⟨h64, hnn⟩, hn₁', hn₂⟩ := (max_le_iff.mp hn).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨hl1, hl2⟩ := le_min_iff.mp (hn₁ n hn₁').le; have hnpos : 0 < n := by omega
  have hnL : T.n₀ ≤ n * T.L := hnn.trans (Nat.le_mul_of_pos_right n hLpos)
  set F := torusFrame T.L t n with hF; have hoddF : Odd F.blockSide := hd.odd_L
  have hMpos : 0 < n * T.L := Nat.mul_pos hnpos hLpos; haveI : NeZero (n * T.L) := ⟨hMpos.ne'⟩
  have hM : ∀ i, F.period F.depth i = n * T.L := F.depth_period_eq_extent_mul_side
  have hMn : ∀ i, F.period F.top i = n := F.top_period_eq_extent
  set U := constantCurvatureChain F X μ ν 1 F.depth with hU
  set V := constantCurvatureChain F X μ ν 1 F.top with hV
  have hab := hlevel F X μ ν n 1 F.depth (n * T.L) hoddF (fun _ => rfl) hnpos hX hμν hl2
    (by simp [BlockFrame.top]) hM hMpos
  set γ' : ℝ := 2 * Real.pi * ((1 : ℕ) : ℝ) / (((n * T.L : ℕ) : ℝ)) ^ 2 with hγ'
  have hbound (y : F.Site F.depth) : |subtractTrivial f F y U| ≤ ε * γ' ^ 2 := by
    have h1 := hw (n * T.L) (hn₂.trans (Nat.le_mul_of_pos_right n hLpos)) (Dvd.intro_left n rfl)
      (restrictToTorus (n * T.L) U) hab (toTorusSite (n * T.L) y)
    have h2 : centered (readOnMultiples T.L t f) (n * T.L) (toTorusSite (n * T.L) y)
        (restrictToTorus (n * T.L) U) = subtractTrivial f F y U := hcentl n y U hnpos
    rwa [hzero, mul_zero, sub_zero, h2] at h1
  have hrow0 (y : F.Site F.depth) :
      centredExpansion true T.a T.chainParams.ρA (frameRadius x) f y 0 (uniformField F F.top) = 0 := by
    have hz := torusCoordinate_uniformField_zero (F := F) hd.chain_admissible rfl ⟨n, h64, fun _ => rfl⟩
    rw [centredExpansion, fieldAboveFrame_uniform (F := F) true T.a T.chainParams.ρA (frameRadius x) hz]
    exact sub_self _
  set Y₀ : F.Cell := siteOfCoords _ fun k => (((0 : TorusSite n) k).cast : ℤ) with hY₀
  have hval : centered (densityOfTopFamily (torusStepParameters T g).side t (expansionAtFrameFamily T true x f)) n 0
      (constantCurvatureTop (torusStepParameters T g).side t n X μ ν) =
      ∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y₀), subtractTrivial f F y U := by
    show cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y₀ 0 (readAtLevel F F.top (restrictToTorus n V)) -
      cellCentredExpansion true T.a T.chainParams.ρA (frameRadius x) f Y₀ 0 (uniformField F F.top) = _
    rw [RunningCouplingSlope.TorusComparison.readAtLevel_restrictToTorus hMn]; unfold cellCentredExpansion
    rw [Finset.sum_eq_zero (s := (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y₀))
      (f := fun y => centredExpansion true T.a T.chainParams.ρA (frameRadius x) f y 0 (uniformField F F.top))
      (fun y _ => hrow0 y), sub_zero]
    exact Finset.sum_congr rfl fun y _ => hrc X μ ν n 1 h64 hnL hX hμν hl1 y
  rw [hval]
  have hsum : |∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y₀),
      subtractTrivial f F y U| ≤ (T.L : ℝ) ^ 4 * (ε * γ' ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ => hbound y).trans ?_)
    rw [nsmul_eq_mul]
    have hcard : ((blockFineSites Y₀).card : ℝ) ≤ (F.blockSide : ℝ) ^ 4 := by
      exact_mod_cast card_blockFineSites_le_of_odd hoddF Y₀
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine hsum.trans (le_of_eq ?_); have hn' : (n : ℝ) ≠ 0 := by positivity
  have hL' : (T.L : ℝ) ≠ 0 := by positivity
  rw [hγ']; push_cast
  field_simp; ring

theorem flatLimit_of_expansion (hsec : SecondOrderOnMultiplesOfSide)
    (htop : ConstantCurvatureTopOnTorus) (hread : TopFamilyOnTori) :
    FlatLimitFromExpansion := fun ℓ t C e g hfits he hcf hexp => by
  set h := densityOfTopFamily ℓ.side t g with hh
  obtain ⟨hlim, _, _, _, hquant⟩ := hsec ℓ hfits 1 one_pos C h hcf
  have hflat := (hread ℓ.side t 1 0 g one_pos).2.2.2
  refine ⟨secondDerivLimitOnMultiples 1 h, @fun b b' X X' => ?_, @fun X μ ν hX hμν => ?_⟩
  · have h1 := hlim b b' X X'; simp only [one_mul] at h1
    refine h1.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
    have : NeZero n := ⟨hn.ne'⟩
    exact (hflat n b b' X X').symm
  · obtain ⟨v, hv, hwide⟩ := hquant (planeUnitForm μ ν) X (planeUnitForm_antisymm hμν) hX
    rw [curvatureAlong_planeUnitForm] at hv; refine ⟨v, hv, ?_⟩
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨n₁, hn₁⟩ := hexp X μ ν hX hμν (ε / 4) (by positivity)
    obtain ⟨n₂, hw⟩ := hwide (ε / 4) (by positivity)
    obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (unit_flux_tendsto.eventually (gt_mem_nhds one_pos))
    let n := max n₁ (max n₂ n₃) + 1; have hn : 0 < n := by omega
    have : NeZero n := ⟨hn.ne'⟩
    have hab := htop (torusFrame ℓ.side t n) X μ ν n 1 hfits.L_odd (fun _ => rfl) hn hX hμν (hn₃ n (by omega)).le
    have h1 := hw n (by omega) (one_dvd n) (constantCurvatureTop ℓ.side t n X μ ν) hab 0
    have h2 := hn₁ n (by omega)
    rw [abs_sub_comm] at h1; have h3 := (abs_sub_abs_le_abs_sub _ _).trans h1
    have hγ : 0 < (2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) ^ 2 / 2 := by positivity
    rw [hh, abs_mul, abs_of_nonneg hγ.le] at h3
    apply le_of_mul_le_mul_left _ hγ; linarith only [h2, h3]
end YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open RunningCouplingSlope.ContourMean (stepVector pathDisplacement pathDisplacement_append
  pathDisplacement_replicate pathDisplacement_line pathDisplacement_axisPath pathDisplacement_reverse siteOfCoords_add_stepVector)
variable {F : BlockFrame}
private theorem polarUnit_smul_pos (g : UnitQuaternion) {ρ : ℝ} (hρ : 0 < ρ) :
    polarUnit (ρ • (g : Quaternion ℝ)) = g := by
  have h := ChartFits.norm_smul_polarUnit (ρ • (g : Quaternion ℝ))
  rw [norm_smul, norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs, abs_of_pos hρ] at h
  exact Subtype.ext (smul_right_injective _ hρ.ne' h)
private abbrev IntPoint : Type := Fin 4 → ℤ
private def linkPhase (a : IntPoint → Fin 4 → ℝ) (z : IntPoint) (st : PathStep) : ℝ :=
  if st.2 then a z st.1 else - a (z - Pi.single st.1 1) st.1
private def pathPhase (a : IntPoint → Fin 4 → ℝ) : IntPoint → List PathStep → ℝ
  | _, [] => 0
  | z, st :: r => linkPhase a z st + pathPhase a (z + stepVector st) r
private theorem pathHolonomy_eq_expUnit {j : ℕ} {U : F.GaugeField j} {X : imaginaryQuaternions}
    {a : IntPoint → Fin 4 → ℝ} (h : ∀ z i, U (siteOfCoords j z) i = expUnit (a z i • X)) :
    ∀ (p : List PathStep) (z : IntPoint), pathHolonomy U (siteOfCoords j z) p = expUnit (pathPhase a z p • X)
  | [], z => by
    simp only [pathHolonomy, pathPhase]
    exact (_root_.YangMills.Construction.BlockAverages.VariationRates.expUnit_zero_smul X).symm
  | st :: r, z => by
    rw [pathHolonomy, pathPhase, ← siteOfCoords_add_stepVector, pathHolonomy_eq_expUnit h r, expUnit_line_add]
    congr 1
    by_cases hb : st.2 = true <;>
      simp only [linkValue, linkPhase, hb, Bool.false_eq_true, if_true, if_false, BlockAverages.unitStep,
        ← BlockAverages.siteOfCoords_sub, h]
    exact SharedProofs.expUnit_smul_inv X _
private theorem pathPhase_append (a : IntPoint → Fin 4 → ℝ) (p q : List PathStep) (z : IntPoint) :
    pathPhase a z (p ++ q) = pathPhase a z p + pathPhase a (z + pathDisplacement p) q := by
  induction p generalizing z with
  | nil => simp [pathPhase, pathDisplacement]
  | cons st r ih => simp only [List.cons_append, pathPhase, pathDisplacement, ih]; ring
private theorem linkPhase_flip (a : IntPoint → Fin 4 → ℝ) (w : IntPoint) (st : PathStep) :
    linkPhase a w (st.1, !st.2) = - linkPhase a (w - stepVector st) st := by
  unfold linkPhase stepVector
  by_cases h : st.2 = true <;> simp [h]
private theorem pathPhase_reversePath (a : IntPoint → Fin 4 → ℝ) (p : List PathStep) (z : IntPoint) :
    pathPhase a z (reversePath p) = - pathPhase a (z - pathDisplacement p) p := by
  induction p generalizing z with
  | nil => simp [reversePath, pathPhase]
  | cons st r ih =>
    rw [LatticePaths.reversePath_cons, pathPhase_append, ih, pathDisplacement_reverse]
    simp only [pathPhase, pathDisplacement, linkPhase_flip, add_zero]
    have h1 : z + - pathDisplacement r - stepVector st = z - (stepVector st + pathDisplacement r) := by abel
    have h2 : z - (stepVector st + pathDisplacement r) + stepVector st = z - pathDisplacement r := by abel
    rw [h1, h2, sub_eq_add_neg z (pathDisplacement r)]; ring
private theorem linkPhase_linear (g : ℝ) (μ ν : Fin 4) (φ : IntPoint → ℝ) (z : IntPoint)
    (st : PathStep) : linkPhase (linearFluxAngle g μ ν φ) z st =
      φ (z + stepVector st) - φ z + linkPhase (linearFluxAngle g μ ν fun _ => 0) z st := by
  unfold linkPhase stepVector linearFluxAngle
  if h : st.2 = true then simp [h] else ?neg
  · simp only [h, Bool.false_eq_true, if_false, sub_add_cancel, sub_self, zero_add, sub_zero]
    rw [← sub_eq_add_neg z]; ring
private theorem pathPhase_linear (g : ℝ) (μ ν : Fin 4) (φ : IntPoint → ℝ) (p : List PathStep)
    (z : IntPoint) : pathPhase (linearFluxAngle g μ ν φ) z p =
      φ (z + pathDisplacement p) - φ z + pathPhase (linearFluxAngle g μ ν fun _ => 0) z p := by
  induction p generalizing z with
  | nil => simp [pathPhase, pathDisplacement]
  | cons st r ih =>
    simp only [pathPhase, pathDisplacement, ih, linkPhase_linear g μ ν φ z st]
    rw [add_assoc z]; ring
private theorem linkPhase_translate (g : ℝ) (μ ν : Fin 4) (z w : IntPoint) (st : PathStep) :
    linkPhase (linearFluxAngle g μ ν fun _ => 0) (z + w) st =
      linkPhase (linearFluxAngle g μ ν fun _ => 0) z st + g * (w μ : ℝ) * (stepVector st ν : ℝ) := by
  by_cases hi : st.1 = ν
  · cases hd : st.2 <;> simp [linkPhase, stepVector, linearFluxAngle, hi, hd] <;> ring
  · cases hd : st.2 <;> simp [linkPhase, stepVector, linearFluxAngle, hi, hd, Ne.symm hi]
private theorem pathPhase_translate (g : ℝ) (μ ν : Fin 4) (p : List PathStep) (z w : IntPoint) :
    pathPhase (linearFluxAngle g μ ν fun _ => 0) (z + w) p =
      pathPhase (linearFluxAngle g μ ν fun _ => 0) z p + g * (w μ : ℝ) * (pathDisplacement p ν : ℝ) := by
  induction p generalizing z with
  | nil => simp [pathPhase, pathDisplacement]
  | cons st r ih =>
    simp only [pathPhase, pathDisplacement]; rw [add_right_comm z w, ih, linkPhase_translate]
    simp only [Pi.add_apply, Int.cast_add]; ring
private theorem pathPhase_replicate (g : ℝ) (μ ν : Fin 4) (hμν : μ ≠ ν) (i : Fin 4) (m : ℕ)
    (d : Bool) (z : IntPoint) : pathPhase (linearFluxAngle g μ ν fun _ => 0) z (List.replicate m (i, d)) =
      if i = ν then (if d then (m : ℝ) else -(m : ℝ)) * (g * (z μ : ℝ)) else 0 := by
  induction m generalizing z with
  | zero => simp [pathPhase]
  | succ m ih =>
    rw [List.replicate_succ, pathPhase, ih]; by_cases hi : i = ν
    · subst i
      cases d <;> simp [linkPhase, stepVector, linearFluxAngle, hμν] <;> ring
    · simp [linkPhase, linearFluxAngle, hi]
private theorem pathPhase_axis_segment (g : ℝ) (μ ν : Fin 4) (hμν : μ ≠ ν) (k : Fin 4) (c : ℤ) (z : IntPoint) :
    pathPhase (linearFluxAngle g μ ν fun _ => 0) z (List.replicate c.natAbs (k, decide (0 ≤ c))) =
      if k = ν then (c : ℝ) * (g * (z μ : ℝ)) else 0 := by
  rw [pathPhase_replicate g μ ν hμν]; by_cases h0 : 0 ≤ c
  · simp [h0, abs_of_nonneg h0]
  · simp [h0, abs_of_neg (not_le.mp h0)]
private theorem pathPhase_axisPath (g : ℝ) (μ ν : Fin 4) (hμν : μ < ν) (z h : IntPoint) :
    pathPhase (linearFluxAngle g μ ν fun _ => 0) z (axisPath h 1) = g * ((z μ : ℝ) + (h μ : ℝ)) * (h ν : ℝ) := by
  have hl : axisPath h (1 : Equiv.Perm (Fin 4)) =
      List.replicate (h 0).natAbs (0, decide (0 ≤ h 0)) ++
      (List.replicate (h 1).natAbs (1, decide (0 ≤ h 1)) ++
      (List.replicate (h 2).natAbs (2, decide (0 ≤ h 2)) ++
      (List.replicate (h 3).natAbs (3, decide (0 ≤ h 3))))) := LatticePaths.axisPath_eq h 1
  have hs (k : Fin 4) : pathDisplacement (List.replicate (h k).natAbs (k, decide (0 ≤ h k))) =
      Pi.single k (h k) := pathDisplacement_replicate k (h k)
  have hne : μ ≠ ν := hμν.ne
  rw [hl, pathPhase_append, pathPhase_append, pathPhase_append, hs, hs, hs]
  simp only [pathPhase_axis_segment g μ ν hne]
  revert hμν hne
  fin_cases μ <;> fin_cases ν <;> intro hμν hne <;>
    simp_all [Pi.single_apply] <;> ring
private def contourPhase (g : ℝ) (μ ν : Fin 4) (L : ℕ) (h : IntPoint) (i : Fin 4) : ℝ :=
  (L : ℝ) * g * ((if i = ν then (h μ : ℝ) else 0) - (if i = μ then (h ν : ℝ) else 0))
private theorem pathOffset_bondContour (L : ℕ) (h : IntPoint) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    pathDisplacement (bondContour L h π i) = (L : ℤ) • Pi.single i 1 := by
  unfold bondContour
  rw [pathDisplacement_append, pathDisplacement_append, pathDisplacement_reverse, pathDisplacement_axisPath,
    pathDisplacement_line]
  simp
private theorem pathPhase_bondContour (g : ℝ) (μ ν : Fin 4) (hμν : μ ≠ ν) (φ : IntPoint → ℝ) (L : ℕ)
    (h : IntPoint) (π : Equiv.Perm (Fin 4)) (i : Fin 4) (z : IntPoint) :
    pathPhase (linearFluxAngle g μ ν φ) z (bondContour L h π i) =
      φ (z + (L : ℤ) • Pi.single i 1) - φ z + (if i = ν then (L : ℝ) * (g * (z μ : ℝ)) else 0) +
        contourPhase g μ ν L h i := by
  rw [pathPhase_linear, pathOffset_bondContour]; unfold bondContour
  rw [pathPhase_append, pathPhase_append, pathDisplacement_append, pathDisplacement_axisPath, pathDisplacement_line,
    pathPhase_reversePath, pathDisplacement_axisPath, pathPhase_replicate g μ ν hμν, if_pos rfl]
  have hw : z + (h + (L : ℤ) • (Pi.single i 1 : IntPoint)) - h = z + (L : ℤ) • Pi.single i 1 := by abel
  have hwμ : ((((L : ℤ) • Pi.single i 1 : IntPoint) μ : ℤ) : ℝ) = if i = μ then (L : ℝ) else 0 := by
    if hm : i = μ then ?pos else simp [hm, Ne.symm hm]
    · subst hm; simp
  rw [hw, pathPhase_translate, pathDisplacement_axisPath, hwμ]
  simp only [contourPhase, Pi.add_apply, Int.cast_add]
  split_ifs <;> ring
theorem two_mul_abs_real_le_of_mem_centredCube {M : ℕ} {h : Fin 4 → ℤ} (hh : h ∈ centredCube M)
    (k : Fin 4) : 2 * |(h k : ℝ)| ≤ M := by
  exact_mod_cast (CellSums.two_mul_abs_le_of_mem_centredCube hh k).trans (sub_le_self _ (by decide : (0 : ℤ) ≤ 1))
private theorem sum_sin_contourPhase (g : ℝ) (μ ν : Fin 4) (L : ℕ) (i : Fin 4) :
    ∑ h ∈ centredCube L, Real.sin (contourPhase g μ ν L h i) = 0 := by
  apply BlockAverages.sum_centredCube_eq_zero_of_odd; intro h; rw [← Real.sin_neg]
  congr 1; simp only [contourPhase, Pi.neg_apply, Int.cast_neg]
  split_ifs <;> ring
private theorem cos_contourPhase_pos (g : ℝ) (μ ν : Fin 4) (L : ℕ)
    (hg : (L : ℝ) ^ 2 * |g| ≤ 1) {h : IntPoint} (hh : h ∈ centredCube L) (i : Fin 4) :
    0 < Real.cos (contourPhase g μ ν L h i) := by
  have hA : |(if i = ν then (h μ : ℝ) else 0) - (if i = μ then (h ν : ℝ) else 0)| ≤ L := by
    refine (abs_sub _ _).trans ?_
    split_ifs <;> (try simp only [abs_zero]) <;>
      linarith [two_mul_abs_real_le_of_mem_centredCube hh μ, two_mul_abs_real_le_of_mem_centredCube hh ν]
  have hb : |contourPhase g μ ν L h i| ≤ 1 := by
    rw [contourPhase, abs_mul, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (L : ℝ) * |g|)).trans ?_
    rwa [mul_right_comm, ← sq]
  apply Real.cos_pos_of_mem_Ioo
  have hp := Real.pi_gt_three; rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]
private theorem contourAverage_of_linear {j : ℕ} (hj : j < F.top) (hL : 0 < F.blockSide)
    {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {g : ℝ}
    {μ ν : Fin 4} (hμν : μ ≠ ν) {φ : IntPoint → ℝ} {U : F.GaugeField j}
    (hU : ∀ z i, U (siteOfCoords j z) i = expUnit (linearFluxAngle g μ ν φ z i • X)) (z : IntPoint) (i : Fin 4) :
    _root_.YangMills.Construction.BlockAverages.contourAverage U (siteOfCoords (j + 1) z, i) =
      ((1 / (F.blockSide : ℝ) ^ 4) * ∑ h ∈ centredCube F.blockSide, Real.cos (contourPhase g μ ν F.blockSide h i)) •
        ((expUnit ((φ ((fun k => (F.blockSide : ℤ) * z k) + (F.blockSide : ℤ) • Pi.single i 1) -
            φ (fun k => (F.blockSide : ℤ) * z k) +
            (if i = ν then (F.blockSide : ℝ) * (g * (((F.blockSide : ℤ) * z μ : ℤ) : ℝ)) else 0)) • X) :
            UnitQuaternion) :
          Quaternion ℝ) := by
  set S : ℝ := φ ((fun k => (F.blockSide : ℤ) * z k) + (F.blockSide : ℤ) • Pi.single i 1) -
    φ (fun k => (F.blockSide : ℤ) * z k) +
    (if i = ν then (F.blockSide : ℝ) * (g * (((F.blockSide : ℤ) * z μ : ℤ) : ℝ)) else 0) with hS
  have hol (h : IntPoint) (π : Equiv.Perm (Fin 4)) :
      ((pathHolonomy U (_root_.YangMills.Construction.BlockAverages.refineSite (siteOfCoords (j + 1) z : F.Site (j + 1)))
          (bondContour F.blockSide h π i) : UnitQuaternion) : Quaternion ℝ) =
      ((expUnit (S • X) : UnitQuaternion) : Quaternion ℝ) *
        (((Real.cos (contourPhase g μ ν F.blockSide h i) : ℝ) : Quaternion ℝ) +
          Real.sin (contourPhase g μ ν F.blockSide h i) • (X : Quaternion ℝ)) := by
    rw [BlockLines.refineSite_siteOfCoords hj, pathHolonomy_eq_expUnit hU, pathPhase_bondContour g μ ν hμν,
      ← hS, expUnit_line_add]
    show ((expUnit (S • X) : UnitQuaternion) : Quaternion ℝ) *
      ((expUnit (contourPhase g μ ν F.blockSide h i • X) : UnitQuaternion) : Quaternion ℝ) = _
    rw [coe_expUnit_smul hX (contourPhase g μ ν F.blockSide h i)]
  have hπ (h : IntPoint) : ∑ π : Equiv.Perm (Fin 4),
      ((pathHolonomy U (_root_.YangMills.Construction.BlockAverages.refineSite (siteOfCoords (j + 1) z : F.Site (j + 1)))
          (bondContour F.blockSide h π i) : UnitQuaternion) : Quaternion ℝ) =
      (24 * Real.cos (contourPhase g μ ν F.blockSide h i)) • ((expUnit (S • X) : UnitQuaternion) : Quaternion ℝ) +
        (24 * Real.sin (contourPhase g μ ν F.blockSide h i)) •
          (((expUnit (S • X) : UnitQuaternion) : Quaternion ℝ) * (X : Quaternion ℝ)) := by
    rw [Finset.sum_congr rfl (fun π _ => hol h π), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, show Nat.factorial 4 = 24 from rfl,
      ← Nat.cast_smul_eq_nsmul ℝ, mul_add, Quaternion.mul_coe_eq_smul, mul_smul_comm, smul_add, smul_smul, smul_smul]
    norm_num
  unfold _root_.YangMills.Construction.BlockAverages.contourAverage
  dsimp only
  rw [Finset.sum_congr rfl (fun h _ => hπ h), Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_sin_contourPhase, mul_zero, zero_smul, add_zero, smul_smul]
  congr 1
  have : (F.blockSide : ℝ) ≠ 0 := by positivity
  field_simp
private theorem contourWeight_pos {g : ℝ} (μ ν : Fin 4) {L : ℕ} (hL : 0 < L) (hg : (L : ℝ) ^ 2 * |g| ≤ 1) (i : Fin 4) :
    0 < (1 / (L : ℝ) ^ 4) * ∑ h ∈ centredCube L, Real.cos (contourPhase g μ ν L h i) := by
  apply mul_pos (by positivity)
  exact Finset.sum_pos (fun h hh => cos_contourPhase_pos g μ ν L hg hh i)
    ⟨0, BlockAverages.GaugeChange.zero_mem_centredCube hL⟩
private theorem curvedChain_period_pos (hL : 0 < F.blockSide) {n : ℕ} (hn : ∀ i, F.extent i = n) (h0 : 0 < n)
    (j : ℕ) (i : Fin 4) : 0 < F.period j i := F.period_pos_of_pos (i := i) hL (by simpa only [hn i] using h0) j
private theorem levelFlux_succ {j : ℕ} (hj : j < F.top) (hL : 0 < F.blockSide) {n : ℕ} (hn : ∀ i, F.extent i = n)
    (h0 : 0 < n) (μ : Fin 4) (l : ℕ) : levelFlux F μ l (j + 1) = (F.blockSide : ℝ) ^ 2 * levelFlux F μ l j := by
  unfold levelFlux; rw [LumpContours.BlockLevels.period_succ j hj μ]
  have h1 : ((F.period (j + 1) μ : ℕ) : ℝ) ≠ 0 := by positivity [curvedChain_period_pos hL hn h0 (j + 1) μ]
  have h2 : (F.blockSide : ℝ) ≠ 0 := by positivity
  push_cast; field_simp
private theorem abs_levelFlux_le_one {j : ℕ} (hL : 0 < F.blockSide) {n : ℕ} (hn : ∀ i, F.extent i = n)
    (h0 : 0 < n) (μ : Fin 4) (l : ℕ) (hl : 2 * Real.pi * l / (n : ℝ) ^ 2 ≤ 1) : |levelFlux F μ l j| ≤ 1 := by
  unfold levelFlux; have hp : (0 : ℝ) ≤ 2 * Real.pi * l := by positivity
  rw [abs_of_nonneg (by positivity)]; refine le_trans ?_ hl
  apply div_le_div_of_nonneg_left hp (by positivity)
  have h1 : n ≤ F.period j μ := by rw [BlockFrame.period, hn]; exact Nat.le_mul_of_pos_right n (by positivity)
  nlinarith [(show (n : ℝ) ≤ F.period j μ by exact_mod_cast h1)]
private theorem linear_blockStep {j : ℕ} (hj : j < F.top) (hL : 0 < F.blockSide) {n : ℕ} (hn : ∀ i, F.extent i = n)
    (h0 : 0 < n) {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {μ ν : Fin 4} (hμν : μ ≠ ν) {l : ℕ}
    (hl : 2 * Real.pi * l / (n : ℝ) ^ 2 ≤ 1) {U : F.GaugeField j} {U' : F.GaugeField (j + 1)}
    (hU' : ∀ y i, U' y i = polarUnit (_root_.YangMills.Construction.BlockAverages.contourAverage U (y, i)))
    (hU : IsAbelianLinearAlong X (levelFlux F μ l j) μ ν U) : IsAbelianLinearAlong X (levelFlux F μ l (j + 1)) μ ν U' ∧
      IsAbelianLinearPair X (levelFlux F μ l j) μ ν U U' := by
  obtain ⟨φ, hφ⟩ := hU
  have hg : (F.blockSide : ℝ) ^ 2 * |levelFlux F μ l j| ≤ 1 := by
    have h1 := abs_levelFlux_le_one (j := j + 1) hL hn h0 μ l hl
    rw [levelFlux_succ hj hL hn h0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (F.blockSide : ℝ) ^ 2)] at h1
    exact h1
  have hlin (z) (i) : U' (siteOfCoords (j + 1) z) i = expUnit (linearFluxAngle (levelFlux F μ l (j + 1)) μ ν
        (fun z => φ (fun k => (F.blockSide : ℤ) * z k)) z i • X) := by
    rw [hU', contourAverage_of_linear hj hL hX hμν hφ z i, polarUnit_smul_pos _ (contourWeight_pos μ ν hL hg i)]
    congr 2; unfold linearFluxAngle
    dsimp only
    have hs := RunningCouplingSlope.blockCoords_add_single F.blockSide z i
    unfold RunningCouplingSlope.blockCoords LatticeFractionalIntegration.basisVector at hs
    rw [hs, levelFlux_succ hj hL hn h0]
    if hi : i = ν then ?pos else simp only [if_neg hi]
    · simp only [if_pos hi]; push_cast; ring
  refine ⟨⟨_, hlin⟩, φ, hφ, fun z i => ?_⟩; rw [hlin, levelFlux_succ hj hL hn h0]
private theorem linear_constantCurvatureField (hL : 0 < F.blockSide) {n : ℕ} (hn : ∀ i, F.extent i = n)
    (h0 : 0 < n) {X : imaginaryQuaternions} (hX : ‖X‖ = 1) {μ ν : Fin 4} (hμν : μ ≠ ν) (l : ℕ) :
    IsAbelianLinearAlong X (levelFlux F μ l 0) μ ν (constantCurvatureField F X μ ν l) := by
  set M : ℕ := F.period 0 μ with hM
  have hMpos : 0 < M := curvedChain_period_pos hL hn h0 0 μ
  have hper (j) : F.period 0 j = M := by simp only [hM, BlockFrame.period, hn]
  have hMz : (0 : ℤ) < M := by exact_mod_cast hMpos
  set γ : ℝ := 2 * Real.pi * l / (M : ℝ) ^ 2 with hγ
  have hγM : γ * (M : ℝ) ^ 2 = 2 * Real.pi * l := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun z => - γ * (M : ℝ) * (((z μ / (M : ℤ) : ℤ)) : ℝ) * (z ν : ℝ), fun z i => ?_⟩
  have coords (j) : siteCoords (siteOfCoords 0 z : F.Site 0) j = z j % (M : ℤ) := by
    unfold siteCoords siteOfCoords; rw [ZMod.coe_intCast, hper]
  have decomp (j) : (z j : ℝ) = (M : ℝ) * ((z j / (M : ℤ) : ℤ) : ℝ) + ((z j % (M : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (z j) (M : ℤ)).symm
  rw [(rfl : levelFlux F μ l 0 = γ)]; unfold constantCurvatureField finestSide linearFluxAngle
  dsimp only; rw [← hM, ← hγ, coords μ, coords ν]
  rcases (open Classical in Decidable.em (i = ν)) with rfl | hi
  · rw [if_pos rfl, if_pos rfl]; congr 2
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν]
    simp only [add_zero]; push_cast
    rw [show levelFlux F μ l 0 = γ from rfl, decomp μ]; ring
  · rw [if_neg hi, if_neg hi]; rcases (open Classical in Decidable.em (i = μ)) with rfl | hm
    · have hq : (z i + 1) / (M : ℤ) =
          if z i % (M : ℤ) + 1 = (M : ℤ) then z i / (M : ℤ) + 1 else z i / (M : ℤ) := by
        have hrem := Int.emod_nonneg (z i) hMz.ne'
        have hlt := Int.emod_lt_of_pos (z i) hMz
        rw [show z i + 1 = (z i % (M : ℤ) + 1) + (M : ℤ) * (z i / (M : ℤ)) by
          linarith [Int.mul_ediv_add_emod (z i) (M : ℤ)], Int.add_mul_ediv_left _ _ hMz.ne']
        split_ifs with hc
        · rw [hc, Int.ediv_self hMz.ne', add_comm]
        · rw [Int.ediv_eq_zero_of_lt (by omega) (show z i % (M : ℤ) + 1 < (M : ℤ) by omega), zero_add]
      by_cases hc : z i % (M : ℤ) + 1 = (M : ℤ)
      · rw [if_pos ⟨rfl, hc⟩]; rw [if_pos hc] at hq
        have hB : (- γ * (M : ℝ) * ((((z + Pi.single i 1 : IntPoint) i / (M : ℤ) : ℤ)) : ℝ) *
              (((z + Pi.single i 1 : IntPoint) ν : ℤ) : ℝ) -
            - γ * (M : ℝ) * (((z i / (M : ℤ) : ℤ)) : ℝ) * (z ν : ℝ) + 0) = (- γ * (M : ℝ) * ((z ν % (M : ℤ) : ℤ) : ℝ)) +
              2 * Real.pi * (((- (l : ℤ) * (z ν / (M : ℤ)) : ℤ)) : ℝ) := by
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hμν), add_zero]
          rw [hq]; push_cast
          rw [decomp ν]; linear_combination - ((z ν / (M : ℤ) : ℤ) : ℝ) * hγM
        rw [hB, expUnit_line_add, _root_.YangMills.Construction.TorusFields.expUnit_two_pi_int_smul X hX, mul_one]
      · rw [if_neg hc] at hq; rw [if_neg (fun hh => hc hh.2)]
        simp only [Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne (Ne.symm hμν), add_zero, hq, sub_self, VariationRates.expUnit_zero_smul]
    · rw [if_neg (fun hh => hm hh.1)]
      simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi),
        Pi.single_eq_of_ne (Ne.symm hm), add_zero, sub_self, VariationRates.expUnit_zero_smul]
theorem constantCurvatureChain_abelian : ConstantCurvatureChainAbelian := fun F X μ ν n l hodd hn h0 hX hμν hl => by
  have hL : 0 < F.blockSide := hodd.pos; have hne : μ ≠ ν := hμν.ne
  have key (j) : j ≤ F.top → IsAbelianLinearAlong X (levelFlux F μ l j) μ ν (constantCurvatureChain F X μ ν l j) := by
    induction j with
    | zero => intro _; exact linear_constantCurvatureField hL hn h0 hX hne l
    | succ j ih =>
      exact fun hj => (linear_blockStep (by omega) hL hn h0 hX hne hl (fun _ _ => rfl) (ih (by omega))).1
  exact fun j hj => ⟨key j hj, fun hlt => (linear_blockStep hlt hL hn h0 hX hne hl (fun _ _ => rfl) (key j hj)).2⟩
open YangMills.Construction.BlockOffsets (blockPoint enclosingCell_blockPoint_depth cellOffset_blockPoint_depth)
private abbrev IntVec : Type := Fin 4 → ℤ
private theorem exists_blockPoint {F : BlockFrame} (hodd : Odd F.blockSide) (x : F.Site F.depth) :
    ∃ q h : IntVec, h ∈ centredCube F.blockSide ∧ x = siteOfCoords F.depth (blockPoint F.blockSide q h) := by
  obtain ⟨h, hh, he⟩ := BlockAverages.exists_offset_from_enclosingCell hodd x
  refine ⟨siteCoords (enclosingCell x), h, by simpa [BlockFrame.top] using hh, ?_⟩
  rwa [Construction.BlockOffsets.siteOfCoords_blockPoint_depth, BlockAverages.siteOfCoords_siteCoords]
theorem linearFieldChartGauge_holds : LinearFieldChartGauge := by
  classical
  rintro F X g μ ν n hodd hn hn3 hX hμν U V ⟨φ, hU, hV⟩
  have hext (i) : 2 ≤ F.extent i := by rw [hn]; omega
  have hpos (i) : 0 < F.extent i := by have := hext i; omega
  have hne : μ ≠ ν := hμν.ne
  set L : ℕ := F.blockSide with hLdef; let m := GaugeFixing.halfSide L
  let γ : F.Site F.depth → UnitQuaternion := fun x =>
    pathHolonomy U (cellCentre F.depth (enclosingCell x)) (axisPath (cellOffset x) 1)
  let α : IntVec → IntVec → ℝ := fun q h => φ (blockPoint L q h) - φ (fun k => (L : ℤ) * q k) +
    g * ((((L : ℤ) * q μ : ℤ) : ℝ) + (h μ : ℝ)) * (h ν : ℝ)
  -- Along the ordered axis path, the gauge contribution telescopes to the two endpoints.
  have hγ (q h : IntVec) (hh : h ∈ centredCube L) :
      γ (siteOfCoords F.depth (blockPoint L q h)) = expUnit (α q h • X) := by
    unfold γ
    rw [enclosingCell_blockPoint_depth hodd q h hh, cellOffset_blockPoint_depth hodd q h hh,
      Construction.BlockOffsets.cellCentre_depth_siteOfCoords, pathHolonomy_eq_expUnit hU,
      pathPhase_linear, pathDisplacement_axisPath, pathPhase_axisPath g μ ν hμν] <;> rfl
  let w : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i =>
    (if i = μ then -(g * (cellOffset x ν : ℝ))
      else if i = ν ∧ IsCrossingBond (x, i) then g * (L : ℝ) * (cellOffset x μ : ℝ) else 0) • X
  have htree : ∀ b, IsAxialTreeBond b → w b.1 b.2 = 0 := by
    rintro ⟨x, i⟩ ⟨hnc, hl⟩
    show (if i = μ then -(g * (cellOffset x ν : ℝ))
      else if i = ν ∧ IsCrossingBond (x, i) then g * (L : ℝ) * (cellOffset x μ : ℝ) else 0) • X = 0
    if hi : i = μ then ?pos else rw [if_neg hi, if_neg (fun hh => hnc hh.2), zero_smul]
    · have := hl ν (by show i < ν; rw [hi]; exact hμν)
      rw [if_pos hi, this]; simp
  have hgauge (x) (i) : BlockAverages.gaugeTransform γ U x i = chartedField w V x i := by
    obtain ⟨q, h, hh, rfl⟩ := exists_blockPoint hodd x; set z : IntVec := blockPoint L q h with hz
    have hoff := cellOffset_blockPoint_depth hodd q h hh
    have hcell := enclosingCell_blockPoint_depth hodd q h hh
    unfold BlockAverages.gaugeTransform; rw [hγ q h hh, hU z i]
    -- Carry the unit step into the next block precisely at the upper face.
    let q' := if h i = m then q + Pi.single i 1 else q
    let h' := if h i = m then h + (1 - (L : ℤ)) • Pi.single i 1 else h + Pi.single i 1
    have hh' : h' ∈ centredCube L := by
      unfold h'; split_ifs with hc
      · exact GaugeFixing.crossedOffset_mem hodd hh hc
      · exact (GaugeFixing.mem_centredCube_step_iff hh i).2 (lt_of_le_of_ne (GaugeFixing.mem_centredCube.mp hh i).2 hc)
    have hpt : blockPoint L q' h' = z + Pi.single i 1 := funext fun k => by
      unfold q' h'
      split_ifs <;> simp only [hz, blockPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
    have hx' : (siteOfCoords F.depth z : F.Site F.depth) + BlockAverages.unitStep F.depth i =
        siteOfCoords F.depth (blockPoint L q' h') := by
      rw [hpt, BlockAverages.siteOfCoords_add]; rfl
    have hcross : IsCrossingBond (siteOfCoords F.depth z, i) ↔ h i = m := by
      have e := GaugeFixing.crossingBond_at_offset hodd (siteOfCoords F.top q) hh
        (GaugeFixing.unitStep_top_ne_zero hext i)
      rwa [← Construction.BlockOffsets.siteOfCoords_blockPoint_depth] at e
    let β := linearFluxAngle ((L : ℝ) ^ 2 * g) μ ν (fun t => φ fun k => (L : ℤ) * t k) q i
    have hw : chartedField w V (siteOfCoords F.depth z) i =
        expUnit (w (siteOfCoords F.depth z) i) * expUnit ((if h i = m then β else 0) • X) := by
      unfold chartedField; by_cases hc : h i = m
      · rw [if_pos (hcross.mpr hc), if_pos hc, hcell, hV q i]
      rw [if_neg (mt hcross.mp hc), if_neg hc, VariationRates.expUnit_zero_smul, mul_one]
      split_ifs with ht
      · rw [show w (siteOfCoords F.depth z) i = 0 from htree _ ht, expUnit_at_zero]
      · rfl
    rw [hx', hγ q' h' hh', hw, SharedProofs.expUnit_smul_inv, ← expUnit_line_add, ← expUnit_line_add]; unfold w
    rw [hoff, ← expUnit_line_add]; congr 2; simp only [α, hpt, β, linearFluxAngle, hcross]
    by_cases hc : h i = m <;> simp only [q', h', hc, eq_self, if_true, if_false]
    all_goals
      by_cases hi : i = μ
      · subst i
        simp [hne, hne.symm, hz, blockPoint, Pi.single_apply] <;> ring
      by_cases hj : i = ν
      · subst i
        simp [hne, hne.symm, hz, blockPoint, Pi.single_apply] <;> ring
      simp [hi, hj, Ne.symm hi, Ne.symm hj, hz, blockPoint, Pi.single_apply] <;> ring
  refine ⟨γ, w, GaugeFixing.axialGauge_cellCentre hpos hodd 1 U, fun x => ?_, hgauge, htree, ?_⟩
  · obtain ⟨q, h, hh, rfl⟩ := exists_blockPoint hodd x; exact ⟨_, hγ q h hh⟩
  · intro x i; have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.succ_le_of_lt hodd.pos
    have hoffb (k : Fin 4) : |(cellOffset x k : ℝ)| ≤ L := by
      have ho := (GaugeFixing.cellOffset_mem_and_eq hpos hodd x).1
      linarith [two_mul_abs_real_le_of_mem_centredCube ho k, abs_nonneg (cellOffset x k : ℝ)]
    unfold w; rw [norm_smul, hX, mul_one, Real.norm_eq_abs, sq, mul_comm _ |g|, ← mul_assoc]
    split_ifs
    · rw [abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hoffb ν) (abs_nonneg g)).trans (le_mul_of_one_le_right (by positivity) hL)
    · rw [abs_mul, abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hoffb μ) (by positivity)
    · rw [abs_zero]; positivity
end YangMills.Construction.ColdStepAtMirrorFrames
end
