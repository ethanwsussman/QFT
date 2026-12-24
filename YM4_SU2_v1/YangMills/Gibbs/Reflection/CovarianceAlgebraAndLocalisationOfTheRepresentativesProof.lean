import YangMills.Gibbs.Fields.LatticeIsometriesOfFourSpaceAsBijections
import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof
import YangMills.Gibbs.Fields.MovesOfBondsSupportsAndPlaquettes
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentatives
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.ReflectionPositivity.RepresentativeCovariance
open InfiniteLattice (Link GaugeField LatticeSymmetry ElementaryPlaquette AmbientSpace refinedSpacing
  latticeMotion affineHyperoctahedralMaps faceEnergy)
open LimitConventions (ApproxTriple supDist)
open SeparatedTuples (FormalSpan TupleFunctional IsC1c IsDisjointlySupported RealValued SepTuple
  push pushSpan pushList conjugation linearExtend invMap basisVec)
open FieldsAtSpacing.LinkFunctions
section Plaquettes
variable {a : ℝ}
theorem finite_center_support (ha : 0 < a) {f : AmbientSpace → ℝ} (hf : HasCompactSupport f) :
    {p : ElementaryPlaquette a | f p.center ≠ 0}.Finite :=
  (finite_plaquettes_center_mem ha (Q := tsupport f) hf.isCompact.isBounded).subset fun _ hp => subset_tsupport f hp
end Plaquettes
section Smearing
variable {a : ℝ}
def plaquetteSmearing (c : ℝ) (f : AmbientSpace → ℝ) (U : GaugeField a) : ℝ :=
  ∑ᶠ p : ElementaryPlaquette a, f p.center * (faceEnergy U p - c)
theorem plaquetteSmearing_linear (ha : 0 < a) (c : ℝ) {f f' : AmbientSpace → ℝ}
    (hf : HasCompactSupport f) (hf' : HasCompactSupport f') (α α' : ℝ) (U : GaugeField a) :
    plaquetteSmearing c (α • f + α' • f') U = α * plaquetteSmearing c f U + α' * plaquetteSmearing c f' U := by
  have hfin (g : AmbientSpace → ℝ) (hg : HasCompactSupport g) (t : ℝ) :
      (Function.support fun p : ElementaryPlaquette a => t * (g p.center * (faceEnergy U p - c))).Finite :=
    (finite_center_support ha hg).subset fun p hp h0 => hp (by simp [h0])
  unfold plaquetteSmearing; rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hfin f hf α) (hfin f' hf' α')]
  refine finsum_congr fun p => ?_; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem plaquetteSmearing_pullbackField (c : ℝ) (r : LatticeSymmetry a) (hbij : Function.Bijective r.plaquetteMap)
    (hbar : ∀ p : ElementaryPlaquette a, (r.plaquetteMap p).center = r.toFun p.center)
    (hact : ∀ p : ElementaryPlaquette a, r.actOn (fun U : GaugeField a => faceEnergy U p) = fun U : GaugeField a =>
    faceEnergy U (r.plaquetteMap p)) (f : AmbientSpace → ℝ) (U : GaugeField a) :
    plaquetteSmearing c f (r.pullbackField U) = plaquetteSmearing c (r.pushforwardFun f) U := by
  unfold plaquetteSmearing
  rw [← finsum_comp_equiv (Equiv.ofBijective _ hbij)
    (f := fun q => r.pushforwardFun f q.center * (faceEnergy U q - c))]
  refine finsum_congr fun p => ?_; simp only [Equiv.ofBijective_apply]
  rw [hbar, LatticeSymmetry.pushforwardFun_apply_toFun, ← congrFun (hact p) U]; rfl
theorem exists_homeomorph_contDiff_symm (r : LatticeSymmetry a) (hr : r.toFun ∈ affineHyperoctahedralMaps a) :
    ∃ e : AmbientSpace ≃ₜ AmbientSpace, (∀ x, e x = r.toFun x) ∧ ContDiff ℝ 1 e.symm := by
  obtain ⟨w, -, v, h⟩ := hr
  refine ⟨w.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.subRight (v : AmbientSpace)).symm,
    fun x => by rw [h]; rfl, ?_⟩
  exact (w.symm.toLinearMap.toContinuousLinearMap).contDiff.comp (contDiff_id.sub contDiff_const)
theorem isDisjointlySupported_map_comp (e : AmbientSpace ≃ₜ AmbientSpace) (he : ContDiff ℝ 1 e.symm)
    {X : List RealValued} (hX : IsDisjointlySupported X) : IsDisjointlySupported (X.map fun f => f ∘ e.symm) := by
  refine ⟨@fun g hg => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; obtain ⟨h1, h2⟩ := hX.1 f hf
    exact ⟨(show ContDiff ℝ 1 f from h1).comp he, h2.comp_homeomorph e.symm⟩
  · rw [List.pairwise_map]; refine hX.2.imp (@fun f h hfh => ?_)
    rw [tsupport_comp_eq_preimage, tsupport_comp_eq_preimage]; exact hfh.preimage _
theorem containsCorners_supportHalo (ha : 0 < a) {X : SepTuple} {f : RealValued} (hf : f ∈ X.1)
    (p : ElementaryPlaquette a) (hp : f p.center ≠ 0) : FieldsAtSpacing.ContainsCorners (supportHalo a X) p := by
  intro y hy
  have hmem : p.center ∈ ⋃ f ∈ X.1, tsupport f := Set.mem_iUnion₂.2 ⟨f, hf, subset_tsupport f hp⟩
  refine le_trans (iInf₂_le (f := fun z _ => ENNReal.ofReal
    (LatticeConventions.supNorm ((y : AmbientSpace) - z))) p.center hmem) (ENNReal.ofReal_le_ofReal ?_)
  exact Finset.sup'_le _ _ fun μ _ => ElementaryPlaquette.corner_sub_center_le ha p hy μ
theorem isBounded_supportHalo (a : ℝ) (X : SepTuple) : Bornology.IsBounded (supportHalo a X) := by
  rw [supportHalo_eq_cthickening]; exact (SepTuple.isCompact_union_tsupport X).isBounded.cthickening
end Smearing
section Representatives
variable {L : ℕ} (T : ApproxTriple L) (j : ℕ+)
theorem tupleRep_apply_eq (X : SepTuple) (U : InfiniteLattice.RefinedGaugeField L (T.cutoff j)) :
    T.tupleRep j X U = (X.1.map fun f => plaquetteSmearing (T.offset j) f U).prod := rfl
theorem compatible_tupleRep (ha : 0 < refinedSpacing L (T.cutoff j))
    (hD : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes (refinedSpacing L (T.cutoff j))) :
    RepsCompatible T j := by
  refine ⟨@fun r Z => ?_, ?_, ?_⟩
  · obtain ⟨-, hbij, -, hact, hbar⟩ := hD r
    obtain ⟨e, he, hcd⟩ := exists_homeomorph_contDiff_symm r (r.toFun_mem_latticeMotions ha.ne')
    have hX (X : SepTuple) (U : InfiniteLattice.RefinedGaugeField L (T.cutoff j)) :
        T.tupleRep j X (r.pullbackField U) = T.tupleRep j (push r.toFun X) U := by
      have hsep : IsDisjointlySupported (pushList r.toFun X.1) := by
        rw [pushList, ← funext he, invMap,
          Function.invFun_eq_of_injective_of_rightInverse (g := e.symm) e.injective e.apply_symm_apply]
        exact isDisjointlySupported_map_comp e hcd X.2
      have hpush : (push r.toFun X).1 = pushList r.toFun X.1 := by rw [push, dite_eq_left hsep]
      rw [tupleRep_apply_eq, tupleRep_apply_eq, hpush, pushList, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun f _ =>
        plaquetteSmearing_pullbackField (T.offset j) r hbij hbar hact f U)
    funext U; rw [SeparatedTuples.formalSpan_eq_sum Z]
    simp only [InfiniteLattice.LatticeSymmetry.actOn, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, ApproxTriple.spanRep, pushSpan, SeparatedTuples.linearExtend_basisVec, hX]
  · intro X Y h; funext U
    rw [Pi.mul_apply, tupleRep_apply_eq, tupleRep_apply_eq, tupleRep_apply_eq,
      SepTuple.juxt_val h, List.map_append, List.prod_append]
  · intro Z; funext U; rw [SeparatedTuples.formalSpan_eq_sum Z]
    simp [ApproxTriple.spanRep, SeparatedTuples.linearExtend_basisVec, SeparatedTuples.conjugation_basisVec]
theorem continuous_tupleRep (ha : 0 < refinedSpacing L (T.cutoff j)) (X : SepTuple) : Continuous (T.tupleRep j X) := by
  refine continuous_list_prod (f := fun f => plaquetteSmearing (T.offset j) f) X.1 fun f hf => ?_
  refine continuous_finsum (f := fun (p : ElementaryPlaquette (refinedSpacing L (T.cutoff j))) (U : GaugeField _) =>
    f p.center * (faceEnergy U p - T.offset j)) (fun p =>
    continuous_const.mul ((InfiniteLattice.continuous_faceEnergy p).sub continuous_const)) ?_
  refine fun _ => ⟨Set.univ, Filter.univ_mem, (finite_center_support ha (X.2.1 f hf).2).subset ?_⟩
  rintro p ⟨U, hU, -⟩ h0; exact hU (by simp [h0])
theorem localized_tupleRep (ha : 0 < refinedSpacing L (T.cutoff j)) : RepsLocalized T j := fun X => by
  have hc := continuous_tupleRep T j ha X
  refine ⟨hc, mem_regionObservables_of_dependsOnlyOnLinks ha
    (InfiniteLattice.IsBoundedObservable.of_continuous (Complex.continuous_ofReal.comp hc)) ?_,
    isBounded_supportHalo _ X⟩
  refine @fun U V hUV => congrArg (fun l : List ℝ => (l.prod : ℂ)) (List.map_congr_left fun f hf => ?_)
  refine finsum_congr fun p => ?_; by_cases hp : f p.center = 0
  · simp [hp]
  have h := containsCorners_supportHalo ha (X := X) hf p hp
  rw [InfiniteLattice.WilsonOperator.faceEnergy_congr p fun b hb =>
    hUV b (mem_positiveLinksWithin_of_mem_edgeList h hb)]
theorem integrable_tupleRep (ha : 0 < refinedSpacing L (T.cutoff j)) (X : SepTuple) :
    Integrable (T.tupleRep j X) (T.state j) := by
  exact (continuous_tupleRep T j ha X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def expectationFunctional : TupleFunctional where
  toFun X := ∫ U, T.tupleRep j X U ∂T.state j
  map_nil := by
    have h (U) : T.tupleRep j SepTuple.nil U = 1 := rfl; simp [h]
theorem isPermInvariant_expectationFunctional : (expectationFunctional T j).IsPermInvariant := fun X ς => by
  change ∫ U, T.tupleRep j (X.reorder ς) U ∂T.state j = ∫ U, T.tupleRep j X U ∂T.state j
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  suffices hp : (X.reorder ς).1.Perm X.1 from (hp.map _).prod_eq
  · simpa [SepTuple.reorder] using Equiv.Perm.ofFn_comp_perm ς X.1.get
theorem isEntrywiseLinear_expectationFunctional (ha : 0 < refinedSpacing L (T.cutoff j)) :
    (expectationFunctional T j).IsEntrywiseLinear := by
  intro k i a b f g h hf hg hh hfg hi hhf
  let X : SepTuple := ⟨_, hf⟩; let X' : SepTuple := ⟨_, hg⟩
  let Z : SepTuple := ⟨_, hh⟩
  have hpt (U) : T.tupleRep j Z U = a * T.tupleRep j X U + b * T.tupleRep j X' U := by
    let P (p : RealValued) := plaquetteSmearing (T.offset j) p U
    have split (w : Fin k → RealValued) (hw : IsDisjointlySupported (List.ofFn w))
        (he : ∀ l, l ≠ i → w l = f l) : T.tupleRep j ⟨_,hw⟩ U = P (w i) * ∏ l ∈ Finset.univ.erase i, P (f l) := by
      rw [tupleRep_apply_eq, List.map_ofFn, List.prod_ofFn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact congrArg (P (w i) * ·) (Finset.prod_congr rfl fun l hl => congrArg P (he l (Finset.mem_erase.mp hl).1))
    rw [split h hh hhf, split f hf (fun _ _ => rfl), split g hg (fun l hl => (hfg l hl).symm), hi]; unfold P
    rw [plaquetteSmearing_linear ha _ (hf.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
      (hg.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2, add_mul, mul_assoc, mul_assoc]
  change ∫ U, T.tupleRep j Z U ∂T.state j = a * ∫ U, T.tupleRep j X U ∂T.state j + b * ∫ U, T.tupleRep j X' U ∂T.state j
  simp only [hpt]
  rw [integral_add ((integrable_tupleRep T j ha X).const_mul a)
    ((integrable_tupleRep T j ha X').const_mul b), integral_const_mul, integral_const_mul]
end Representatives
theorem representativesCovariantAndLocal_holds (H : GibbsAtFixedSpacing.SymmetriesTransportLinksSupportsAndPlaquettes) :
    RepresentativesCovariantAndLocal := fun L hL T j => by
  have ha : 0 < refinedSpacing L (T.cutoff j) := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hL.2 : 0 < L)
    exact zpow_pos hL0 _
  exact ⟨fun r => r.toFun_mem_latticeMotions ha.ne', compatible_tupleRep T j ha (H _ ha),
    localized_tupleRep T j ha, expectationFunctional T j, fun X => rfl,
    isPermInvariant_expectationFunctional T j, isEntrywiseLinear_expectationFunctional T j ha⟩
end YangMills.Construction.ReflectionPositivity.RepresentativeCovariance
end
