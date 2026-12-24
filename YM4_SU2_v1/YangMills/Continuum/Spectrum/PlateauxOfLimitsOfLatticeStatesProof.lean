import YangMills.Gibbs.Reflection.SymmetriesAndMirrorsOfTheLimitProof
import YangMills.Continuum.Spectrum.LatticeRepresentativesAndPlateaux
open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ComplexOrder NNReal
namespace YangMills.Construction.ReflectionPositivity.LimitPlateaux
open YangMills.Construction.ReflectionPositivity
open YangMills.Construction.InfiniteLattice (scaledCube mem_centeredCube regionObservables regionSigma_mono)
open YangMills.Construction.SmearingFilter (spectralRateConst spectralRateFn)
open YangMills.Construction.ReflectionPositivity.EuclidIsometry (translate)
theorem continuous_maxNorm : Continuous maxNorm := by
  have h : maxNorm = fun x => ‖x‖ := funext maxNorm_eq_norm; exact h.symm ▸ continuous_norm
theorem abs_apply_le_maxNorm (x : Space) (μ : Fin 4) : |x μ| ≤ maxNorm x :=
  Finset.le_sup' (fun μ => |x μ|) (Finset.mem_univ μ)
section Spacing
variable {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (A : LatticeSequence L)
include hL
theorem mesh_pos (j : ℕ+) : 0 < A.mesh j := meshSize_pos hL _
theorem tendsto_mesh_zero : Tendsto (fun j => A.mesh j) atTop (𝓝 0) := by
  exact LimitSymmetryArgument.tendsto_refinedSpacing_scale A.toApprox hL.two_le
theorem eventually_int_mul_mesh {x : ℝ} (hx : x ∈ PeriodicLattice.adicGridPoints L) :
    ∀ᶠ j in atTop, ∃ q : ℤ, x = (q : ℝ) * A.mesh j := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
  exact LimitSymmetryArgument.eventually_int_mul_refinedSpacing_scale A.toApprox hL.two_le (k := k) hk
end Spacing
theorem isCompact_iUnion_tsupport (X : Tuple) : IsCompact (⋃ f ∈ X.1, tsupport f) :=
  (List.finite_toSet X.1).isCompact_biUnion fun f hf => (X.2.1 f hf).2
section Cube
variable {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (A : LatticeSequence L)
  (hr : RepresentativeCovariance.RepresentativesCovariantAndLocal)
theorem eventually_cubeIndex_mul_mesh {ϖ : ℝ} (hϖ : ϖ ∈ posAdicGridPoints L)
    (hL : Conventions.IsAdmissibleBlockingFactor L) : ∀ᶠ j in atTop, ((A.cubeIndex ϖ j : ℕ) : ℝ) * A.mesh j = ϖ := by
  filter_upwards [eventually_int_mul_mesh hL A hϖ.1] with j hj
  obtain ⟨q, hq⟩ := hj; have hpos := mesh_pos hL A j
  have hq' : 0 < q := by
    have hf : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_left (hq ▸ (show 0 < ϖ from hϖ.2)) hpos.le; exact_mod_cast hf
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq'.le; have hn : 0 < n := by omega
  rw [LatticeSequence.cubeIndex, hq, Int.cast_natCast, mul_div_cancel_right₀ _ hpos.ne',
    Nat.floor_natCast, PNat.toPNat'_coe hn]
include hL hr in
theorem eventually_inCubeAt {ϖ : ℝ} (hϖ : ϖ ∈ posAdicGridPoints L) {X : Tuple}
    (hX : X ∈ tuplesSupportedIn (centredCube ϖ)) : ∀ᶠ j in atTop, A.InCubeAt ϖ j X := by
  obtain ⟨δ, hδ, hm⟩ := (isCompact_iUnion_tsupport X).exists_cthickening_subset_open
    (show IsOpen (centredCube ϖ) from isOpen_lt continuous_maxNorm continuous_const)
    (iUnion₂_subset fun f hf => hX f hf)
  filter_upwards [eventually_cubeIndex_mul_mesh A hϖ hL,
    (tendsto_mesh_zero hL A).eventually (gt_mem_nhds hδ)] with j h1 h2
  have hloc := ((hr L hL A.toApprox j).2.2.1 X).2.1
  refine ⟨h1, hloc.1, Measurable.mono hloc.2 (regionSigma_mono fun x hx => ?_) le_rfl⟩
  have hpos := mesh_pos hL A j
  change LimitConventions.supDist x (⋃ f ∈ X.1, tsupport f) ≤ ENNReal.ofReal (A.mesh j / 2) at hx
  have hx' : x ∈ Metric.cthickening (A.mesh j / 2) (⋃ f ∈ X.1, tsupport f) := by
    simpa only [Metric.mem_cthickening_iff, Metric.infEDist, edist_dist, dist_eq_norm,
      LimitConventions.supDist, LatticeConventions.supNorm_eq_norm] using hx
  have hb : maxNorm x < ϖ := hm (Metric.cthickening_mono (by linarith) _ hx')
  rw [mem_centeredCube hpos]
  intro μ; simpa only [h1] using! abs_le.1 ((abs_apply_le_maxNorm x μ).trans hb.le)
end Cube
theorem latticeSymmetryToEuclid_shift {a : ℝ} (v : InfiniteLattice.LatticePoint a) :
    latticeSymmetryToEuclid (InfiniteLattice.shift v) = EuclidIsometry.translate (v : Space) := rfl
theorem coe_nsmul_axisStep {a ϖ : ℝ} {r : ℕ} (h : (r : ℝ) * a = ϖ) (μ : Fin 4) :
    (((2 * r) • InfiniteLattice.axisStep a μ : InfiniteLattice.LatticePoint a) : Space) =
      (2 * ϖ) • PeriodicLattice.coordVec μ := funext fun ν => by
  rcases (open Classical in Decidable.em (ν = μ)) with rfl | hν
  · simp [InfiniteLattice.axisStep, PeriodicLattice.coordVec, ← h]; ring
  · simp [InfiniteLattice.axisStep, PeriodicLattice.coordVec, Pi.single_eq_of_ne hν]
theorem maxNorm_reflectionGroup_apply (γ : DirectionPictures.axisReflectionGroup) (x : Space) :
    maxNorm (γ.1 x) = maxNorm x := by
  obtain ⟨s, hs⟩ := DirectionPictures.exists_signs_of_mem_axisReflectionGroup γ.2
  refine Finset.sup'_congr _ rfl fun μ _ => ?_
  suffices h : |((s μ : ℤ) : ℝ)| = 1 by rw [hs, abs_mul, h, one_mul]
  · rcases Int.units_eq_one_or (s μ) with h | h <;> simp [h]
theorem push_reflectionGroup_mem {ϖ : ℝ} {X : Tuple} (hX : X ∈ tuplesSupportedIn (centredCube ϖ))
    (γ : DirectionPictures.axisReflectionGroup) : push (reflectionGroupIsometry γ) X ∈ tuplesSupportedIn (centredCube ϖ) := fun g hg => by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; rw [tsupport_pushFn]
  intro y hy; have h := maxNorm_reflectionGroup_apply γ ((reflectionGroupIsometry γ).symm.toFun y)
  change maxNorm ((reflectionGroupIsometry γ).toFun _) = _ at h
  rw [(reflectionGroupIsometry γ).toFun_symm] at h; exact h.trans_lt (hX f hf hy)
theorem concatenable_push_of_far {ϖ : ℝ} {X Y : Tuple}
    (hX : X ∈ tuplesSupportedIn (centredCube ϖ)) (hY : Y ∈ tuplesSupportedIn (centredCube ϖ))
    {v : Space} (hv : 2 * ϖ ≤ maxNorm v) : Concatenable X (push (translate v) Y) := by
  have h₂ : push (translate v) Y ∈ tuplesSupportedIn {x | maxNorm (x - v) < ϖ} := fun g hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    rw [tsupport_pushFn]; intro y hy
    have := hY f hf hy; rwa [EuclidIsometry.symm_translate] at this
  refine concatenable_of_disjoint (Set.disjoint_left.2 fun x hx hx' => ?_) hX h₂
  have h₁ : maxNorm x < ϖ := hx; have h₃ : maxNorm (x - v) < ϖ := hx'
  suffices h₄ : maxNorm v ≤ maxNorm x + maxNorm (x - v) by linarith
  · simp only [maxNorm_eq_norm]; simpa using norm_sub_le x (x - v)
theorem concatenable_mirror_translated {ϖ : ℝ} {X : Tuple} (hX : X ∈ tuplesSupportedIn (centredCube ϖ)) (μ : Fin 4)
    (γ : DirectionPictures.axisReflectionGroup) : Concatenable (mirrorTuple μ γ X) (translatedTuple ϖ μ γ X) := by
  have hγ := push_reflectionGroup_mem hX γ
  refine concatenable_push_of_far (push_reflectionGroup_mem hγ (axisReflectionElem μ)) hγ
    (v := (2 * ϖ) • PeriodicLattice.coordVec μ) ?_
  refine le_trans ?_ (abs_apply_le_maxNorm _ μ); simpa [PeriodicLattice.coordVec] using le_abs_self (2 * ϖ)
section Representatives
variable {L : ℕ} (A : LatticeSequence L)
variable {A}
theorem actOn_complexRep {j : ℕ+} (h : RepresentativeCovariance.RepsCompatible A.toApprox j)
    (r : InfiniteLattice.LatticeSymmetry (A.mesh j)) (X : Tuple) :
    r.actOn (A.complexRep j X) = A.complexRep j (push (latticeSymmetryToEuclid r) X) := by
  have hv := LimitSymmetryArgument.actOn_tupleRep A.toApprox h r X
  have he : SeparatedTuples.push r.toFun X = push (latticeSymmetryToEuclid r) X := push_eq (latticeSymmetryToEuclid r) X
  rwa [he] at hv
theorem expect_conj_mul_complexRep {j : ℕ+} (X Y : Tuple) (hXY : Concatenable X Y) : (A.measure j).integral
    (fun U => conj (A.complexRep j X U) * A.complexRep j Y U) = ((A.mean j (concat X Y hXY) : ℝ) : ℂ) := by
  rw [← A.integral_rep]; congr 1; funext U
  simp [LatticeSequence.complexRep, LatticeSequence.rep, LimitConventions.ApproxTriple.tupleRep,
    ApproximatingSequences.LatticeApproximation.latticeProduct, concat, SeparatedTuples.SepTuple.glue]
end Representatives
theorem spectralRateFn_le_of_far {ϖ e m : ℝ} (hϖ : 0 < ϖ) (he : 8 * ϖ ≤ e) (hm : e ≤ 2 * m) :
    spectralRateFn (ϖ / (m - 2 * ϖ)) ≤ 16 * spectralRateConst * (ϖ / e) ^ 2 := by
  have hepos : 0 < e := by linarith
  have ht : e / 4 ≤ m - 2 * ϖ := by linarith
  have htpos : 0 < m - 2 * ϖ := by linarith
  have hu := div_le_div_of_nonneg_left hϖ.le (by positivity) ht; rw [div_div_eq_mul_div] at hu
  calc
    _ ≤ spectralRateConst * (ϖ * 4 / e) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
        (by unfold spectralRateConst; positivity)
    _ = _ := by ring
section Limits
variable {L : ℕ} (hL : Conventions.IsAdmissibleBlockingFactor L) (A : LatticeSequence L)
  (hr : RepresentativeCovariance.RepresentativesCovariantAndLocal)
  (ho : DirectionPictures.singleLatticeInputs) (hm : MovingTests.TranslatesTendsto) (hRP : A.IsRP)
  {σ : Tuple → ℝ} (hcont : IsAdmissiblyContinuous σ) (hlim : A.HasLimit σ) (hErg : A.IsErgodicSeq)
include hL hr hlim
theorem tendsto_sizeAt {ϖ : ℝ} (hϖ : ϖ ∈ posAdicGridPoints L) {X : Tuple} (hX : X ∈ tuplesSupportedIn (centredCube ϖ)) :
    Tendsto (fun j => A.sizeAt hL ϖ j X) atTop (𝓝 (functionalSize σ ϖ X)) := by
  let _ := Fintype.ofFinite DirectionPictures.axisReflectionGroup
  let c (p : Fin 4 × DirectionPictures.axisReflectionGroup) (j : ℕ+) :=
    A.mean j (concat _ _ (concatenable_mirror_translated hX p.1 p.2))
  have hc (p) : Tendsto (c p) atTop (𝓝 (mirrorCorrelation σ ϖ X p)) := by
    rw [mirrorCorrelation, dif_pos (concatenable_mirror_translated hX p.1 p.2)]; exact hlim.2 _
  have ht := Tendsto.finset_sup'_nhds_apply Finset.univ_nonempty (fun p _ => hc p)
  simp only [Finset.sup'_univ_eq_ciSup] at ht; apply ht.congr'
  filter_upwards [eventually_cubeIndex_mul_mesh A hϖ hL] with j hj
  unfold LatticeSequence.sizeAt DirectionPictures.scaledCubeReflectionSize
    DirectionPictures.scaledCubeVectorNormsSq iSup
  apply congrArg sSup
  apply congrArg Set.range; funext p
  let F := (DirectionPictures.axisReflectionGroup.toLatticeSymmetry _ p.2).actOn (A.complexRep j X)
  change c p j = (DirectionPictures.reflCorr (A.measure j) p.1 F
    ((InfiniteLattice.shift ((2 * (A.cubeIndex ϖ j : ℕ)) • InfiniteLattice.axisStep _ p.1)).actOn F)).re
  have hcom := (hr L hL A.toApprox j).2.1; unfold DirectionPictures.reflCorr F
  rw [actOn_complexRep hcom, actOn_complexRep hcom, actOn_complexRep hcom,
    latticeSymmetryToEuclid_shift, coe_nsmul_axisStep hj]
  exact (congrArg Complex.re (expect_conj_mul_complexRep (A := A) (j := j) _ _
    (concatenable_mirror_translated hX p.1 p.2))).symm
include ho hRP hErg
variable {ϖ : ℝ} (hϖ : ϖ ∈ posAdicGridPoints L) {X Y : Tuple}
    (hX : X ∈ tuplesSupportedIn (centredCube ϖ)) (hY : Y ∈ tuplesSupportedIn (centredCube ϖ))
include ϖ hϖ X Y hX hY
theorem ergodicCorrelation_bound_of_adic
    {v : Space} (hv : ∀ μ, v μ ∈ PeriodicLattice.adicGridPoints L) (hbig : 2 * ϖ < maxNorm v)
    (hd : Concatenable X (push (translate v) Y)) : |σ (concat X _ hd) - σ X * σ Y| ≤
      spectralRateFn (ϖ / (maxNorm v - 2 * ϖ)) * √(functionalSize σ ϖ X) * √(functionalSize σ ϖ Y) := by
  have hcov := ((hlim.2 (concat X _ hd)).sub ((hlim.2 X).mul (hlim.2 Y))).abs
  have hsize := ((tendsto_sizeAt hL A hr hlim hϖ hX).sqrt.const_mul
    (spectralRateFn (ϖ / (maxNorm v - 2 * ϖ)))).mul (tendsto_sizeAt hL A hr hlim hϖ hY).sqrt
  refine le_of_tendsto_of_tendsto hcov hsize ?_
  have hon : ∀ᶠ j in atTop, ∀ μ, ∃ q : ℤ, v μ = (q : ℝ) * A.mesh j :=
    eventually_all.2 fun μ => eventually_int_mul_mesh hL A (hv μ)
  filter_upwards [eventually_inCubeAt hL A hr hϖ hX, eventually_inCubeAt hL A hr hϖ hY,
    hon, (tendsto_mesh_zero hL A).eventually_le_const (sub_pos.2 hbig)] with j hXj hYj h1 h2
  have ha := mesh_pos hL A j; have hd' := ho _ ha (A.measure j) (hRP j) (hErg.2 j) (A.cubeIndex ϖ j) _ hXj.2
  have hcom := (hr L hL A.toApprox j).2.1
  let y : InfiniteLattice.LatticePoint (A.mesh j) := ⟨v, Classical.skolem.mp h1⟩
  have hr' : (((A.cubeIndex ϖ j : ℕ+) : ℕ) : ℝ) = ϖ / A.mesh j := eq_div_of_mul_eq ha.ne' hXj.1
  have hsep : DirectionPictures.scaledCubeSeparation (A.cubeIndex ϖ j) y = (maxNorm v - 2 * ϖ) / A.mesh j := by
    have e : GibbsAtFixedSpacing.linfNorm (y : InfiniteLattice.AmbientSpace) = maxNorm v := rfl
    rw [DirectionPictures.scaledCubeSeparation, e, hr']; field_simp
  have hlaw := hd' _ hYj.2 y (by
    rw [hsep]
    exact (one_le_div ha).2 h2)
  rw [hsep, hr', div_div_div_cancel_right₀ ha.ne'] at hlaw
  have e : ((A.measure j).integral fun U => conj (A.complexRep j X U) *
      (InfiniteLattice.shift y).actOn (A.complexRep j Y) U) = ((A.mean j (concat X _ hd) : ℝ) : ℂ) := by
    rw [actOn_complexRep hcom, latticeSymmetryToEuclid_shift]
    exact expect_conj_mul_complexRep (A := A) (j := j) X _ hd
  have em (Z) : (A.measure j).integral (A.complexRep j Z) = ((A.mean j Z : ℝ) : ℂ) := A.integral_rep j Z
  rw [e, em, em, Complex.conj_ofReal] at hlaw
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.sqrt_eq_rpow] using! hlaw

include hm hcont
theorem ergodicCorrelation_bound {v : Space} (hbig : 2 * ϖ < maxNorm v) (hd : Concatenable X (push (translate v) Y)) :
    |σ (concat X _ hd) - σ X * σ Y| ≤
      spectralRateFn (ϖ / (maxNorm v - 2 * ϖ)) * √(functionalSize σ ϖ X) * √(functionalSize σ ϖ Y) := by
  choose x hx1 _ hx2 using fun μ => LimitSymmetryArgument.exists_tendsto_int_mul_refinedSpacing_le hL.two_le (v μ)
  let w : ℕ → Space := fun n μ => x μ n; have hw : Tendsto w atTop (𝓝 v) := tendsto_pi_nhds.2 hx2
  have hsup : Tendsto (fun n => maxNorm (w n)) atTop (𝓝 (maxNorm v)) := (continuous_maxNorm.tendsto v).comp hw
  have hmove := hm Y w v hw X (by rwa [push_translate_eq]); simp only [push_translate_eq] at hmove
  obtain ⟨n₀, hconv⟩ := hmove; have hσ := hcont n₀ _ _ hconv
  rw [show SeparatedTuples.SepTuple.juxt X (push (translate v) Y) = concat X _ hd from dif_pos hd] at hσ
  have hbigw : ∀ᶠ n in atTop, 2 * ϖ < maxNorm (w n) := hsup.eventually (lt_mem_nhds hbig)
  have hratio : Tendsto (fun n => ϖ / (maxNorm (w n) - 2 * ϖ)) atTop (𝓝 (ϖ / (maxNorm v - 2 * ϖ))) :=
    tendsto_const_nhds.div (hsup.sub_const _) (sub_pos.2 hbig).ne'
  have hrate : Continuous spectralRateFn := by unfold spectralRateFn; fun_prop
  have hrate := (hrate.tendsto _).comp hratio
  refine le_of_tendsto_of_tendsto ((hσ.sub_const _).abs) ((hrate.mul_const _).mul_const _) ?_
  filter_upwards [hbigw] with n hn
  have hdn := concatenable_push_of_far hX hY hn.le
  have e : SeparatedTuples.SepTuple.juxt X (push (translate (w n)) Y) = concat X _ hdn := dif_pos hdn
  exact e.symm ▸ ergodicCorrelation_bound_of_adic hL A hr ho hRP hlim hErg hϖ hX hY (fun μ => Set.mem_iUnion.2 ⟨n, hx1 μ n⟩) hn hdn
end Limits
theorem limitPlateauxTheorem_holds (h₁ : DirectionPictures.singleLatticeInputs)
    (h₂ : RepresentativeCovariance.RepresentativesCovariantAndLocal)
    (h₄ : MovingTests.TranslatesTendsto) : LimitPlateauxTheorem := fun L hL A σ hcont hRP hlim hErg => by
  refine @fun ϖ hϖ X hX Y hY => ⟨fun μ γ => concatenable_mirror_translated hX μ γ, fun v hv => ?_⟩
  have hϖpos : 0 < ϖ := hϖ.2
  have hle := Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm v; rw [← maxNorm_eq_norm] at hle
  have hv' : 2 * ϖ < maxNorm v := by linarith
  have hd := concatenable_push_of_far hX hY hv'.le
  refine ⟨hd, (ergodicCorrelation_bound hL A h₂ h₁ h₄ hRP hcont hlim hErg hϖ hX hY hv' hd).trans ?_⟩
  have h := spectralRateFn_le_of_far hϖpos hv hle
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Real.sqrt_nonneg (functionalSize σ ϖ X))) (Real.sqrt_nonneg (functionalSize σ ϖ Y))).trans_eq ?_
  ring
end YangMills.Construction.ReflectionPositivity.LimitPlateaux
