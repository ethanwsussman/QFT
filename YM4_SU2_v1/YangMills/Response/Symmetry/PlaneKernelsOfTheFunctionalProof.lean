import YangMills.Lattice.Analysis.MontelSeveralVariablesProof
import YangMills.Response.Symmetry.OneFunctionOnAllTubesProof
import YangMills.Response.Schwinger.InvarianceOfTheMomentsAndReductionToTheTimePlaneProof
namespace YangMills.Construction.EuclideanFunctionals.PlaneKernelProps
open MeasureTheory Filter Set Topology RealPlane ForwardTube
theorem continuous_embed_successiveDifferences (q : ℕ) :
    Continuous fun y : Fin (q + 1) → RealPlane => embedPlaneTuple (successiveDifferences y) :=
  (HarmonicDensity.continuous_embedPlaneTuple _).comp (ProductIntegralDetermination.continuous_successiveDifferences _)
variable {p : ℕ} {U U' : Set (Fin p → ℂ × ℂ)} {f g : (Fin p → ℂ × ℂ) → ℂ}
open Coordinates.ComplexCoordinates.HolomorphicDifferentiable in
theorem montel_holomorphicOnTuples (hU : IsOpen U) (F : ℕ → (Fin p → ℂ × ℂ) → ℂ)
    (hF : ∀ j, HolomorphicOnTuples U (F j)) {B : ℝ} (hB : ∀ j, ∀ v ∈ U, ‖F j v‖ ≤ B) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ G : (Fin p → ℂ × ℂ) → ℂ, HolomorphicOnTuples U G ∧ ∀ v ∈ U, Tendsto (fun l => F (ψ l) v) atTop (𝓝 (G v)) := by
  let e := pairTupleCLE p
  have hopen := hU.preimage e.symm.continuous
  obtain ⟨ψ, hψ, g, hg, hu⟩ := ComplexAnalysis.Montel.exists_holomorphic_subseq
    hopen (fun j => F j ∘ e.symm) (fun j => holomorphicIn_scalar_iff.2
      ⟨hopen, (holomorphicOnTuples_iff_differentiableOn.1 (hF j)).2.comp
        e.symm.differentiable.differentiableOn (mapsTo_preimage _ _)⟩)
    (M := B) (fun j _ hz => hB j _ hz)
  have hmaps : MapsTo e U (e.symm ⁻¹' U) := fun v hv => by simpa using hv
  refine ⟨ψ, hψ, g ∘ e, holomorphicOnTuples_iff_differentiableOn.2
    ⟨hU, (holomorphicIn_scalar_iff.1 hg).2.comp e.differentiable.differentiableOn hmaps⟩, ?_⟩
  exact fun v hv => by simpa using hu (e v) (hmaps hv)
section OneLength
variable {m : SharpScale} {S : ConnFamily} {q : ℕ}
def IsKernelAtLength (S : ConnFamily) (φ : Fin (q + 1) → realLabels) (η : ℝ) (K : (Fin q → ℂ × ℂ) → ℂ) : Prop :=
  ∀ b : Fin (q + 1) → RealPlane → ℂ, (∀ i, b i ∈ complexProfiles) → ProfilesWithGap η b →
    centeredFnAtProducts S b φ = differenceIntegral b K
theorem eq_of_isKernelAtLength (φ : Fin (q + 1) → realLabels) {η : ℝ} {D : Set (Fin q → ℂ × ℂ)}
    (hDc : IsPreconnected D) (hU : ∀ v ∈ realTuplesTimeAbove q η, embedPlaneTuple v ∈ D)
    {K K' : (Fin q → ℂ × ℂ) → ℂ} (hK : HolomorphicOnTuples D K) (hK' : HolomorphicOnTuples D K')
    (hd : IsKernelAtLength S φ η K) (hd' : IsKernelAtLength S φ η K') : ∀ v ∈ D, K v = K' v := by
  have hc {L : (Fin q → ℂ × ℂ) → ℂ} (hL : HolomorphicOnTuples D L) : ContinuousOn (fun y : Fin (q + 1) → RealPlane =>
    L (embedPlaneTuple (successiveDifferences y))) (ProductIntegralDetermination.timeSeparatedTuples (q + 1) η) :=
    (HarmonicRotationCovariance.continuousOn_of_holomorphicOnTuples hL).comp
    (continuous_embed_successiveDifferences q).continuousOn fun _ hy => hU _ hy
  have hzero := HarmonicDensity.sub_eq_zero_of_profile_integrals
    (ProductIntegralDetermination.isOpen_timeSeparatedTuples (q + 1) η) (hc hK) (hc hK')
    (fun b hb hne hs => (hd b hb ⟨hne, hs⟩).symm.trans (hd' b hb ⟨hne, hs⟩))
  intro v hv
  refine sub_eq_zero.1 (eq_zero_of_eq_zero_on_real_slice (HolomorphicOnTuples.sub hK hK') hDc
    (ProductIntegralDetermination.isOpen_realTuplesTimeAbove q η)
    ⟨fun _ => !₂[η + 1, 0], fun i => by simp⟩ hU ?_ v hv)
  intro w hw; obtain ⟨y, rfl⟩ := ProductIntegralDetermination.exists_successiveDifferences_eq (n := q + 1) w
  exact hzero y hw
noncomputable def kernelBound (d : PlaneDataWithAperture m S) (φ : Fin (q + 1) → realLabels) (η : ℝ) : ℝ :=
  (∏ i, d.base.labelConst (φ i)) * η ^ (-(d.base.expo * ((q + 1 : ℕ) : ℝ)))
variable (d : PlaneDataWithAperture m S) (φ : Fin (q + 1) → realLabels)
theorem mollifiedKernel_holomorphic_bound (hP : PlateVectorsProduct.Holds) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) {δ : ℕ+ → RealPlane → ℝ} (hδ : d.IsRadialMollifier η δ) (j : ℕ+) : HolomorphicOnTuples
    (shiftedForwardTubePow q η) (d.mollifiedKernel η δ (fun i => (φ i : RealPlane → ℝ)) j) ∧ ∀ v ∈
    shiftedForwardTubePow q η, ‖d.mollifiedKernel η δ (fun i => (φ i : RealPlane → ℝ)) j v‖ ≤ kernelBound d φ η := by
  have hPF := (hP m S d η hη0 hη1 δ hδ j).2 q φ; refine ⟨hPF.1, fun v hv => (hPF.2.1 v hv).trans (le_of_eq ?_)⟩
  have hCφ (a) : PlateVectorsProduct.labelConstExt d (φ a).1 = d.base.labelConst (φ a) := by
    simp only [PlateVectorsProduct.labelConstExt, dif_pos (φ a).2]
  simp only [PlateVectorsProduct.plateFactorProduct, kernelBound, hδ.profile_norm j, mul_one, hCφ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← neg_mul, Real.rpow_mul_natCast hη0.le]
theorem shiftedForwardTubePow_props {η : ℝ} (hη : 0 < η) : IsOpen (shiftedForwardTubePow q η) ∧ IsPreconnected
    (shiftedForwardTubePow q η) ∧ ∀ v ∈ realTuplesTimeAbove q η, embedPlaneTuple v ∈ shiftedForwardTubePow q η := by
  obtain ⟨ho, hc⟩ := TubeSemigroup.forwardTube_open_convex
  have hcv : Convex ℝ (shiftedForwardTubePow q η) := convex_pi fun _ _ => hc.translate (timeTranslate (η/2))
  refine ⟨isOpen_set_pi Set.finite_univ
    (fun _ _ => (isOpenMap_add_left (timeTranslate (η/2))) forwardTube ho), hcv.isPreconnected, @fun v hv => ?_⟩
  rw [ShiftedTubeCoords.shiftedForwardTubePow_eq]; intro i
  have hi : η/2 < v i 0 := (half_lt_self hη).trans (hv i)
  simpa only [embedPlaneTuple, ShiftedTubeCoords.re_lightConePlus_embedPlane,
    ShiftedTubeCoords.re_lightConeMinus_embedPlane] using And.intro hi hi

theorem forwardTubePow_props : IsOpen (forwardTubePow q) ∧ IsPreconnected (forwardTubePow q) ∧
      ∀ v ∈ realTuplesTimeAbove q 0, embedPlaneTuple v ∈ forwardTubePow q := by
  obtain ⟨ho, hc⟩ := TubeSemigroup.forwardTube_open_convex
  have hcv : Convex ℝ (forwardTubePow q) := convex_pi fun _ _ => hc
  exact ⟨isOpen_set_pi Set.finite_univ (fun _ _ => ho), hcv.isPreconnected,
    fun v hv i _ => (GramKernelArgs.embedPlane_mem_iff _).2 (hv i)⟩
variable (hP : PlateVectorsProduct.Holds)
variable (hS : PlateSmearing.PlateSmearingStatement) (hMol : RadialMollifiers.ExistAndConvergeC1)
variable (hMom : Moments.MomentBoundsTheorem)
variable (hq : 1 ≤ q) {η : ℝ}
include hq
include hP hS hMol hMom η in
theorem exists_convergent_subseq (hη0 : 0 < η) (hη1 : η ≤ 1) {δ : ℕ+ → RealPlane → ℝ}
    (hδ : d.IsRadialMollifier η δ) {ψ₀ : ℕ → ℕ} (hψ₀ : Tendsto ψ₀ atTop atTop) : ∃ ψ : ℕ → ℕ,
    ∃ G : (Fin q → ℂ × ℂ) → ℂ, HolomorphicOnTuples (shiftedForwardTubePow q η) G ∧ IsKernelAtLength S φ η G ∧
    (∀ v ∈ shiftedForwardTubePow q η, ‖G v‖ ≤ kernelBound d φ η) ∧ ∀ v ∈ shiftedForwardTubePow q η, Tendsto
    (fun l => d.mollifiedKernel η δ (fun i => (φ i : RealPlane → ℝ)) (ψ₀ (ψ l)).succPNat v) atTop (𝓝 (G v)) := by
  have hfacts := fun j => mollifiedKernel_holomorphic_bound d φ hP hη0 hη1 hδ j
  obtain ⟨σ, hσ, G, hG, hconv⟩ := montel_holomorphicOnTuples (shiftedForwardTubePow_props (q := q) hη0).1
    (fun j => d.mollifiedKernel η δ (fun i => (φ i : RealPlane → ℝ)) (ψ₀ j).succPNat)
    (fun j => (hfacts _).1) (fun j => (hfacts _).2)
  refine ⟨σ, G, hG, ?_, fun v hv =>
    le_of_tendsto' (hconv v hv).norm (fun l => (hfacts _).2 v hv), hconv⟩
  -- The profile integrals determine the kernel represented by the Montel limit.
  intro b hb hgap
  let ψ := ψ₀ ∘ σ; have hψ : Tendsto ψ atTop atTop := hψ₀.comp hσ.tendsto_atTop
  obtain ⟨⟨A, hAc, hAd, hAs⟩, hidx⟩ := hS m S d q hq (fun i => (φ i : RealPlane → ℝ))
    (fun i => (φ i).2) η hη0 hη1 δ hδ b hb hgap
  have hent : Moments.EntriesSupportedIn A fun i => productFunction (b i) (φ i) :=
    fun l => ⟨(ProductMotions.productFunctionsCompactC1 (b l) (hb l) (φ l) (φ l).2).1, (hAs l).1⟩
  have hmc := hMom m S d.base.sigma (q + 1) (by omega) A hAc hAd _ hent
  have hlim := hmc (fun k => PlateSmearing.mollifiedProducts b δ (fun i => (φ i : RealPlane → ℝ)) k.succPNat)
    (fun k _ l => ⟨(ProductMotions.productFunctionsCompactC1 _ ((hidx k.succPNat).1 l) (φ l) (φ l).2).1, (hAs l).2 _⟩)
    (fun l => ((hMol m S d η ⟨hη0, hη1⟩).2 δ hδ (b l) (hb l) (φ l) (φ l).2).2)
  have hV : ∀ y ∈ Set.univ.pi (fun i => tsupport (b i)),
      embedPlaneTuple (successiveDifferences y) ∈ shiftedForwardTubePow q η := fun y hy =>
    (shiftedForwardTubePow_props hη0).2.2 _ (hgap.2 y fun i => hy i (mem_univ i))
  -- Restrict to the common compact support, where every kernel has the same bound.
  have hC : IsCompact (Set.univ.pi fun i => tsupport (b i)) := isCompact_univ_pi fun i => (hb i).2
  have hw : Continuous fun y : Fin (q+1) → RealPlane => ∏ i, b i (y i) :=
    continuous_finsetProd _ fun i _ => (hb i).1.continuous.comp (continuous_apply i)
  have hint : Tendsto (fun l => differenceIntegral b
    (d.mollifiedKernel η δ (fun i => (φ i : RealPlane → ℝ)) (ψ l).succPNat)) atTop (𝓝 (differenceIntegral b G)) := by
    simp only [differenceIntegral, profileIntegral, profileIntegrand, integral_indicator hC.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖∏ i, b i (y i)‖ * kernelBound d φ η)
      (fun l => ?_) ((hw.norm.mul continuous_const).continuousOn.integrableOn_compact hC) (fun l => ?_) ?_
    · have hcont := HarmonicRotationCovariance.continuousOn_of_holomorphicOnTuples (hfacts (ψ l).succPNat).1
      exact (hw.continuousOn.mul (hcont.comp (continuous_embed_successiveDifferences q).continuousOn hV)).aestronglyMeasurable
        hC.measurableSet
    · filter_upwards [ae_restrict_mem hC.measurableSet] with y hy
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hfacts _).2 _ (hV y hy)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hC.measurableSet] with y hy
      exact (hconv _ (hV y hy)).const_mul _
  exact tendsto_nhds_unique ((hlim.comp hψ).congr (fun l => (hidx (ψ l).succPNat).2) :) hint
end OneLength
theorem exists_positive_time_gap {q : ℕ} {α : Fin (q + 1) → RealPlane → ℂ}
    (hα : ∀ i, α i ∈ complexProfiles) (h : ProfilesWithGap 0 α) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ProfilesWithGap η α := by
  let C := Set.univ.pi fun i => tsupport (α i)
  have hc : IsCompact C := isCompact_univ_pi fun i => (hα i).2.isCompact
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ y ∈ C, ∀ i : Fin q, η < successiveDifferences y i 0 := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => Filter.eventually_all.2 fun i => ?_
    have hd : Continuous fun p : ℝ × (Fin (q + 1) → RealPlane) => successiveDifferences p.2 i 0 := by
      unfold successiveDifferences; fun_prop
    exact continuous_fst.continuousAt.eventually_lt hd.continuousAt (h.2 y (fun j => hy j (mem_univ j)) i)
  have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨η, hη, hg⟩ := (h2.and (h1.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η, hη.1, hη.2.le, h.1, fun y hy => hg y fun j _ => hy j⟩
section AllLengths
variable {m : SharpScale} {S : ConnFamily} {q : ℕ}
variable (d : PlaneDataWithAperture m S) (φ : Fin (q + 1) → realLabels)
theorem im_eq_zero_at_real {K : (Fin q → ℂ × ℂ) → ℂ} (hK : IsPlaneKernel S φ K) :
    ∀ v ∈ realTuplesTimeAbove q 0, (K (embedPlaneTuple v)).im = 0 := fun v hv => by
  obtain ⟨y, rfl⟩ := ProductIntegralDetermination.exists_successiveDifferences_eq (n := q + 1) v
  refine HarmonicDensity.mem_of_profile_integrals (ProductIntegralDetermination.isOpen_timeSeparatedTuples (q + 1) 0)
    ((HarmonicRotationCovariance.continuousOn_of_holomorphicOnTuples hK.holomorphic).comp
      (continuous_embed_successiveDifferences q).continuousOn fun _ hy => ((forwardTubePow_props (q := q)).2.2) _ hy)
    (K := {z | z.im = 0}) (isClosed_eq Complex.continuous_im continuous_const) ?_ y hv
  intro b hb hne hs
  have hreal : ∀ l, IsRealValued (productFunction (complexifyProfiles b l) (φ l)) := fun l x => by
    simp [productFunction, complexifyProfiles]
  change (differenceIntegral (complexifyProfiles b) K).im = 0
  rw [← (hK.integral_eq _ hb ⟨hne, hs⟩), centeredFnAtProducts, complexTuple_of_real _ hreal,
    TensorComponents.centeredFnFree_toFree, Complex.ofReal_im]
theorem holomorphicOnTuples_unrotate {K : (Fin q → ℂ × ℂ) → ℂ} (hK : HolomorphicOnTuples (forwardTubePow q) K)
    (υ : rightAngleMultiples) : HolomorphicOnTuples (rotatedTubePow υ q) fun v => K (unrotate υ v) := by
  have hEq : rotatedTubePow υ q = unrotate υ ⁻¹' forwardTubePow q := by
    ext v
    simp only [rotatedTubePow, RotationRules.rotatedForwardTube_eq_preimage, Set.mem_pi,
      Set.mem_preimage, forwardTubePow, unrotate]
  exact hEq.symm ▸ hK.comp_linearMap (DistinctHarmonics.boostTupleLinear ((-(υ : ℝ) : ℝ) : ℂ) q)
include d in
theorem integral_identity_rotated (hI : MomentSymmetry.ReductionHolds)
    {K : (Fin q → ℂ × ℂ) → ℂ} (hK : IsPlaneKernel S φ K) (υ : rightAngleMultiples)
    {α : Fin (q + 1) → RealPlane → ℂ} (hα : ∀ i, α i ∈ complexProfiles) (hord : FunsDirectionSeparated υ α) :
    centeredFnAtProducts S α φ = differenceIntegral α fun v => K (unrotate υ v) := by
  obtain ⟨k, hk⟩ := υ.2
  let β : Fin (q + 1) → RealPlane → ℂ := fun i => α i ∘ RealPlane.rotate υ
  have hβ (i) : β i ∈ complexProfiles := by
    exact ProductMotions.comp_mem_complexProfiles (hα i) (rotateIsometry (υ : ℝ)).toHomeomorph
      (ProductMotions.contDiff_rotate (υ : ℝ))
  have hβord : ProfilesWithGap 0 β := by
    let R := rotateIsometry (υ : ℝ)
    refine ⟨fun i => R.surjective.injective_comp_right.ne (hord.1 i), fun y hy i => ?_⟩
    have h := hord.2 (fun j => R (y j)) (fun j => tsupport_comp_subset_preimage (α j) R.continuous (hy j)) i
    rw [rotatedDirection_eq_rotate_unitX] at h
    change inner ℝ (R unitX) (R (y i.castSucc)) < inner ℝ (R unitX) (R (y i.succ)) at h
    rw [R.inner_map_map, R.inner_map_map, RotationRules.inner_unitX, RotationRules.inner_unitX] at h
    change 0 < (y i.succ - y i.castSucc) 0; rwa [PiLp.sub_apply, sub_pos]
  have hw : rotateMotion (υ : ℝ) ∈ hyperoctahedral := hk.symm ▸ ProductMotions.rightAngleRotationsHyperoctahedral k
  have hσ : centeredFnAtProducts S α φ = centeredFnAtProducts S β φ := by
    have hinv := ((hI m S d.base.sigma).2
      (complexTuple fun i => productFunction (α i) (φ i))).2 _ (hyperoctahedral.inv_mem hw)
    simpa only [centeredFnAtProducts, TupleRules.actFree_complexTuple, ProductMotions.rotateMotion_inv,
      ProductMotions.rotate_product, neg_neg, β] using hinv.symm
  rw [hσ, hK.integral_eq β hβ hβord]; unfold differenceIntegral
  have hβ' : β = fun i => α i ∘ RealPlane.rotate (-(-(υ : ℝ))) := by simp only [neg_neg, β]
  rw [hβ', HarmonicDensity.profileIntegral_rotate]
  refine HarmonicDensity.profileIntegral_congr fun y _ => congrArg K (funext fun i => ?_)
  show embedPlane (RealPlane.rotate (-(υ : ℝ)) _ - RealPlane.rotate (-(υ : ℝ)) _) =
    complexBoost (((-(υ : ℝ)) : ℝ) : ℂ) (embedPlane (_ - _))
  rw [RotationRules.complexBoost_ofReal_embedPlane]
  exact congrArg embedPlane (map_sub (rotateIsometry (-(υ : ℝ))) (y i.succ) (y i.castSucc)).symm
end AllLengths
theorem holds_of_cited (hP : PlateVectorsProduct.Holds) (hS : PlateSmearing.PlateSmearingStatement)
    (hMol : RadialMollifiers.ExistAndConvergeC1) (hMom : Moments.MomentBoundsTheorem)
    (hI : MomentSymmetry.ReductionHolds) : Holds := fun m S d q hq φ => by
  choose! _ Kf hKh hKd hKb _ using fun (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) =>
    exists_convergent_subseq d φ hP hS hMol hMom hq h0 h1 (hMol m S d η ⟨h0, h1⟩).1.choose_spec tendsto_id
  have hnest (η' η : ℝ) (h0 : 0 < η') (hle : η' ≤ η) (h1 : η ≤ 1) (v) (hv : v ∈ shiftedForwardTubePow q η) :
      Kf η' v = Kf η v := by
    have h0' : 0 < η := h0.trans_le hle
    obtain ⟨hVo, hVc, hVU⟩ := shiftedForwardTubePow_props (q := q) h0'
    have hsub : shiftedForwardTubePow q η ⊆ shiftedForwardTubePow q η' := ShiftedTubeCoords.shifted_subset hle
    have hd' : IsKernelAtLength S φ η (Kf η') := fun b hb hg =>
      hKd η' h0 (hle.trans h1) b hb ⟨hg.1, fun y hy i => hle.trans_lt (hg.2 y hy i)⟩
    exact eq_of_isKernelAtLength φ hVc hVU ((hKh η' h0 (hle.trans h1)).comp hVo (F := id) differentiable_id hsub)
      (hKh η h0' h1) hd' (hKd η h0' h1) v hv
  have hagree (η : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) (v) (hv : v ∈ shiftedForwardTubePow q η) :
      Kf (tubeMargin v) v = Kf η v := by
    obtain ⟨⟨hm0, hm1⟩, hmv⟩ := ShiftedTubeCoords.margin_mem hq v (ShiftedTubeCoords.shifted_subset_forward h0.le hv)
    exact (le_total (tubeMargin v) η).elim (fun h => hnest _ _ hm0 h h1 v hv) (fun h => (hnest _ _ h0 h hm1 v hmv).symm)
  obtain ⟨hTo, hTc, hTU⟩ := forwardTubePow_props (q := q)
  let K₀ := fun v => Kf (tubeMargin v) v
  have hK₀ : IsPlaneKernel S φ K₀ := by
    refine ⟨?_, @fun α hα hord => ?_⟩
    · refine HolomorphicOnTuples.of_locally hTo fun a ha => ?_
      obtain ⟨⟨hm0, hm1⟩, hmv⟩ := ShiftedTubeCoords.margin_mem hq a ha
      exact ⟨shiftedForwardTubePow q (tubeMargin a), Kf (tubeMargin a),
        hmv, hKh _ hm0 hm1, fun v hv => hagree _ hm0 hm1 v hv⟩
    · obtain ⟨η, h0, h1, hg⟩ := exists_positive_time_gap hα hord; rw [hKd η h0 h1 α hα hg]
      refine HarmonicDensity.profileIntegral_congr fun y hy => (hagree η h0 h1 _ ?_).symm
      exact (shiftedForwardTubePow_props h0).2.2 _ (hg.2 y fun i => hy i (mem_univ i))
  have hspec : IsPlaneKernel S φ (planeKernel S φ) := Classical.epsilon_spec (p := IsPlaneKernel S φ) ⟨K₀, hK₀⟩
  have huniq := eq_of_isKernelAtLength φ hTc hTU hK₀.holomorphic hspec.holomorphic hK₀.integral_eq hspec.integral_eq
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun η h0 h1 δ hδ v hv => ?_,
    fun υ => ⟨holomorphicOnTuples_unrotate hspec.holomorphic υ, fun α hα hord =>
      integral_identity_rotated d φ hI hspec υ hα hord⟩⟩
  · obtain ⟨⟨hm0, hm1⟩, hmv⟩ := ShiftedTubeCoords.margin_mem hq v hv
    rw [← huniq v hv]; exact hKb _ hm0 hm1 v hmv
  · obtain ⟨ht, y, hy⟩ := hv; obtain rfl : v = embedPlaneTuple y := funext hy
    exact im_eq_zero_at_real φ hspec y fun i => (GramKernelArgs.embedPlane_mem_iff _).1 (ht i (mem_univ i))
  · rw [← huniq v (ShiftedTubeCoords.shifted_subset_forward h0.le hv), show K₀ v = Kf η v from hagree η h0 h1 v hv]
    refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
    have hm : Tendsto PNat.natPred atTop atTop := (tendsto_sub_atTop_nat 1).comp tendsto_PNat_val_atTop_atTop
    obtain ⟨ψ, G, hG, hGd, -, hGu⟩ := exists_convergent_subseq d φ hP hS hMol hMom hq h0 h1 hδ (hm.comp hns)
    obtain ⟨-, hVc, hVU⟩ := shiftedForwardTubePow_props (q := q) h0
    have hKG := eq_of_isKernelAtLength φ hVc hVU (hKh η h0 h1) hG (hKd η h0 h1) hGd v hv
    refine ⟨ψ, ?_⟩; simpa only [hKG, Function.comp_apply, PNat.succPNat_natPred] using hGu v hv
end YangMills.Construction.EuclideanFunctionals.PlaneKernelProps

namespace YangMills.Construction.EuclideanFunctionals.MollifierInnerAtComplexPoints
open YangMills.Construction.RealPlane YangMills.Construction.ForwardTube YangMills.Construction.Coordinates Set
open scoped InnerProductSpace ComplexConjugate
theorem conjTuple_realTuple {p : ℕ} (a : Fin p → RealPlane) :
    conjTuple (realTuple a) = realTuple a := funext fun i => by
  simp [conjTuple, conjPair, realTuple, embedPlane]
theorem eq_zero_of_eq_zero_on_realTuples {p : ℕ} {η : ℝ} (hη0 : 0 < η) (hconv : Convex ℝ (shiftedForwardTube p η))
    {g : (Fin p → ℂ × ℂ) → ℂ} (hg : HolomorphicOnTuples (shiftedForwardTube p η) g)
    (h0 : ∀ a ∈ orderedTimeTuples p η, g (realTuple a) = 0) : ∀ x ∈ shiftedForwardTube p η, g x = 0 := by
  have hne := ForwardTube.ShiftedTubeCoords.orderedTimeTuples_nonempty p hη0
  refine eq_zero_of_eq_zero_on_real_slice hg hconv.isPreconnected ?_ hne
    (fun _ ha => (ForwardTube.ShiftedTubeCoords.embedPlaneTuple_mem_iff p η _).mpr ha) h0
  rw [show orderedTimeTuples p η = embedPlaneTuple ⁻¹' shiftedForwardTube p η from
    Set.ext fun y => (ForwardTube.ShiftedTubeCoords.embedPlaneTuple_mem_iff p η y).symm]
  exact (holomorphicOnTuples_iff_differentiableOn.1 hg).1.preimage
    (show Continuous (embedPlaneTuple (q := p)) from (embedPlaneTupleCLM p).continuous)

variable {m : SharpScale} {S : ConnFamily} {d : PlaneDataWithAperture m S} in
theorem mollifierGramValue_holomorphic (hArgs : YangMills.Construction.ForwardTube.GramArgsInShiftedTubes.Holds)
    (hProd : PlateVectorsProduct.Holds) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {δ : ℕ+ → RealPlane → ℝ}
    (hδ : d.IsRadialMollifier η δ) (j : ℕ+) {n n' : ℕ} (φ : Fin n → realLabels)
    (φ' : Fin n' → realLabels) {p : ℕ} {D : Set (Fin p → ℂ × ℂ)}
    (h : 2 ≤ n + n') (hD : IsOpen D) {X : (Fin p → ℂ × ℂ) → Fin n → ℂ × ℂ} {Y : (Fin p → ℂ × ℂ) → Fin n' → ℂ × ℂ}
    (hstar : ∀ i, Differentiable ℂ fun w => tubeStar (X w i)) (hdiff : Differentiable ℂ Y)
    (hX : MapsTo X D (shiftedForwardTube n η)) (hY : MapsTo Y D (shiftedForwardTube n' η)) :
    HolomorphicOnTuples D fun w => d.mollifierGramValue η δ j φ φ' (X w) (Y w) := by
  simp only [PlaneDataWithAperture.mollifierGramValue, dif_pos h]
  have hk := (hProd m S d η hη0 hη1 δ hδ j).2 (n + n' - 1) (fun k => gramLabelOrder φ φ' (Fin.cast (by omega) k))
  have hd (i : Fin (n+n')) : Differentiable ℂ fun w => gramPath (X w) (Y w) i := by
    by_cases h : (i : ℕ) < n
    · simp only [gramPath, dif_pos h]; exact (hstar _).neg
    · simp only [gramPath, dif_neg h]; exact differentiable_pi.1 hdiff _
  refine hk.1.comp hD (F := fun w => gramKernelArgs (X w) (Y w))
    (differentiable_pi.2 fun k => (hd ⟨k+1, by omega⟩).sub (hd ⟨k, by omega⟩)) ?_
  exact fun _ hw => hArgs n n' η hη0 hη1 h _ (hX hw) _ (hY hw)

theorem holomorphicOnTuples_inner_conj_left {p : ℕ} {D : Set (Fin p → ℂ × ℂ)} (hconj : MapsTo conjTuple D D)
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Φ : (Fin p → ℂ × ℂ) → K} (hD : IsOpen D)
    (hΦ : DifferentiableOn ℂ Φ D) (ψ : K) : HolomorphicOnTuples D fun w => inner ℂ (Φ (conjTuple w)) ψ := by
  refine holomorphicOnTuples_iff_differentiableOn.2 ⟨hD, fun w hw => ?_⟩
  have hd : DifferentiableAt ℂ (fun z => inner ℂ ψ (Φ z)) (star w) :=
    (innerSL ℂ ψ).differentiable.differentiableAt.comp _ (hΦ.differentiableAt (hD.mem_nhds (hconj hw)))
  have he := hd.star_star; rw [star_star] at he
  change DifferentiableWithinAt ℂ (fun z => inner ℂ (Φ (star z)) ψ) D w
  simpa only [Function.comp_def, Complex.star_def, inner_conj_symm] using he.differentiableWithinAt (s := D)
theorem holds (hReal : MollifierInnerAtRealPoints.Holds)
    (hArgs : YangMills.Construction.ForwardTube.GramArgsInShiftedTubes.Holds)
    (hProd : PlateVectorsProduct.Holds) : Holds := by
  rintro m S d η ⟨hη0, hη1⟩ δ hδ j n n' hN φ φ'
  have hVec := (hProd m S d η hη0 hη1 δ hδ j).1
  have hV := hVec n φ; have hV' := hVec n' φ'
  let err x y := ⟪d.mollifierVector η δ j φ x, d.mollifierVector η δ j φ' y⟫_ℂ - d.mollifierGramValue η δ j φ φ' x y
  intro x hx y hy
  have hconjMaps : MapsTo conjTuple (shiftedForwardTube n η) (shiftedForwardTube n η) :=
    fun _ hw => ForwardTube.ShiftedTubeCoords.conjTuple_mem_shiftedForwardTube hw
  have hstar (i : Fin n) : Differentiable ℂ fun w : Fin n → ℂ × ℂ => tubeStar (conjTuple w i) := by
    simp only [tubeStar, conjTuple, conjPair, starRingEnd_self_apply]
    exact (differentiable_fst.comp (differentiable_apply i)).prodMk
      (differentiable_snd.comp (differentiable_apply i)).neg
  rw [← sub_eq_zero]; change err x y = 0
  rw [← ForwardTube.ShiftedTubeCoords.conjTuple_conjTuple x]
  refine eq_zero_of_eq_zero_on_realTuples hη0 hV.2.1 (g := fun w => err (conjTuple w) y)
    (HolomorphicOnTuples.sub (holomorphicOnTuples_inner_conj_left hconjMaps hV.1 hV.2.2.1 _)
      (mollifierGramValue_holomorphic hArgs hProd hη0 hη1 hδ j φ φ' hN hV.1
        (X := conjTuple) (Y := fun _ => y) hstar (differentiable_const _)
        hconjMaps (fun _ _ => hy)))
    ?_ (conjTuple x) (hconjMaps hx)
  intro a ha; rw [conjTuple_realTuple]
  refine eq_zero_of_eq_zero_on_realTuples hη0 hV'.2.1 (g := err (realTuple a)) ?_
    (fun b hb => sub_eq_zero.2 (hReal m S d η ⟨hη0, hη1⟩ δ hδ j n n' hN φ φ' a ha b hb)) y hy
  refine HolomorphicOnTuples.sub (f := fun w => ⟪d.mollifierVector η δ j φ (realTuple a),
    d.mollifierVector η δ j φ' w⟫_ℂ) (holomorphicOnTuples_iff_differentiableOn.2 ⟨hV'.1, ?_⟩) ?_
  · exact (innerSL ℂ (d.mollifierVector η δ j φ (realTuple a))).differentiable.differentiableOn.comp
      hV'.2.2.1 (mapsTo_univ _ _)
  exact mollifierGramValue_holomorphic hArgs hProd hη0 hη1 hδ j φ φ' hN hV'.1
    (X := fun _ => realTuple a) (Y := id) (fun _ => differentiable_const _) differentiable_id
    (fun _ _ => (ForwardTube.ShiftedTubeCoords.embedPlaneTuple_mem_iff n η a).mpr ha) (fun _ h => h)
end YangMills.Construction.EuclideanFunctionals.MollifierInnerAtComplexPoints
