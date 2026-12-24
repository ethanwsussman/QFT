import YangMills.Continuum.Fields.CalculusOfTheLatticeRepresentatives
import YangMills.Expansion.SpaceOfConfigurationsAndLatticeIsometriesProof
import YangMills.Continuum.Spectrum.LatticeRepresentativesAndPlateaux
import YangMills.Response.Reflection.FactsOnSeparatedTuplesOfFourSpaceProof
import YangMills.Response.IsometriesAreOrthogonalMotionsProof
import YangMills.Gibbs.Chessboard.ObservablesMeasurableInASetAndTheirRestrictionToATorusProof
open MeasureTheory
open scoped ComplexConjugate
namespace YangMills.Construction.InfiniteLattice.CutoffRepresentative
namespace CentredCalculus
open YangMills.Construction.InfiniteLattice YangMills.Construction.CutoffLattice YangMills.Construction.TupleLists YangMills.Construction.SeparatedTuples
open YangMills.Construction.InfiniteLattice.SmearedEnergyAndSymmetryAction (SmearedEnergyReal)
theorem isBoundedBorelCompactlySupported_of_isC1c {f : RealValued}
    (hf : SeparatedTuples.IsC1c f) : IsBoundedBorelCompactlySupported f := by
  have hc : Continuous f := (show ContDiff ℝ 1 f from hf.1).continuous
  exact ⟨hc.measurable, hc.bounded_above_of_compact_support hf.2, hf.2⟩
section ProductOverEntries
variable {L K : ℕ} (μ : Measure (FieldsAt L K))
theorem centredProduct_ofList (X : SepTuple) (A : FieldsAt L K) :
    centredProduct L K μ (ofList X) A = (X.1.map fun g => centredSmearedField μ g A).prod := by
  simp only [centredProduct, ofList]; exact Fin.prod_univ_fun_getElem X.1 fun g => centredSmearedField μ g A
theorem centredProductLinear_basisVec (X : SepTuple) :
    centredProductLinear L K μ (basisVec X) = fun A => ((centredProduct L K μ (ofList X) A : ℝ) : ℂ) := by
  simp [centredProductLinear, SeparatedTuples.linearExtend_basisVec]
theorem centredProductLinear_apply (Φ : FormalSpan) (A : FieldsAt L K) :
    centredProductLinear L K μ Φ A = ∑ X ∈ Φ.support, Φ X * ((centredProduct L K μ (ofList X) A : ℝ) : ℂ) := by
  simp only [centredProductLinear, SeparatedTuples.linearExtend,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
theorem centredProductLinear_singleTuple (g : RealValued) (hg : SeparatedTuples.IsC1c g) (A : FieldsAt L K) :
    centredProductLinear L K μ (basisVec (R4TupleForms.singleTuple g hg)) A =
      ((centredSmearedField μ g A : ℝ) : ℂ) := by
  simp [centredProductLinear_basisVec, centredProduct_ofList, R4TupleForms.singleTuple]
end ProductOverEntries
section
variable {a : ℝ}
-- Symmetry
theorem push_val (σ : LatticeSymmetry a) (X : SepTuple) : (push σ.toFun X).1 = X.1.map σ.pushforwardFun :=
  BasicFacts.push_val (BasicFacts.isRigidMotion_of_isEuclidIsometry
    Tower.OrthogonalMotions.isometryOfSpace_affine σ.preservesDist) X
theorem actOn_smearedEnergy (hMoves : GibbsAtFixedSpacing.SymmetriesTransportPlaquettes a)
    (r : LatticeSymmetry a) (f : AmbientSpace → ℝ) :
    r.actOn (smearedEnergy f) = smearedEnergy (r.pushforwardFun f) := funext fun U => by
  obtain ⟨-, hbij, -, hact, hctr⟩ := hMoves r
  change (∑ᶠ p : ElementaryPlaquette a, faceEnergy (r.pullbackField U) p • f p.center) =
    ∑ᶠ p : ElementaryPlaquette a, faceEnergy U p • r.pushforwardFun f p.center
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.ofBijective r.plaquetteMap hbij)
    (f := fun p : ElementaryPlaquette a => faceEnergy U p • r.pushforwardFun f p.center))
  refine finsum_congr fun p => ?_
  have he : faceEnergy (r.pullbackField U) p = faceEnergy U (r.plaquetteMap p) := congrFun (hact p) U
  rw [Equiv.ofBijective_apply, he, hctr, LatticeSymmetry.pushforwardFun_apply_toFun]
theorem centredSmearedField_pullbackField (hE : SmearedEnergyReal a) {μ : Measure (GaugeField a)}
    (σ : LatticeSymmetry a) (hcov : ∀ g : AmbientSpace → ℝ, IsBoundedBorelCompactlySupported g → σ.actOn
    (smearedEnergy g) = (smearedEnergy (σ.pushforwardFun g) : GaugeField a → ℝ)) (hinv : IsSymmetricUnder μ σ)
    {g : AmbientSpace → ℝ} (hg : IsBoundedBorelCompactlySupported g) (A : GaugeField a) :
    centredSmearedField μ g (σ.pullbackField A) = centredSmearedField μ (σ.pushforwardFun g) A := by
  have h1 (B) : smearedEnergy g (σ.pullbackField B) =
      smearedEnergy (σ.pushforwardFun g) B := congrFun (hcov g hg) B
  obtain ⟨-, -, hobs⟩ := hE g hg
  have h2 := hinv _ hobs
  have h3 : (fun B => σ.actOn
      (fun W : GaugeField a => ((smearedEnergy g W : ℝ) : ℂ)) B) =
      fun B => ((smearedEnergy (σ.pushforwardFun g) B : ℝ) : ℂ) :=
    funext fun B => congrArg (fun x : ℝ => (x : ℂ)) (h1 B)
  rw [h3, integral_complex_ofReal, integral_complex_ofReal] at h2
  have h4 : ∫ B, smearedEnergy (σ.pushforwardFun g) B ∂μ = ∫ B, smearedEnergy g B ∂μ := by exact_mod_cast h2
  unfold centredSmearedField; rw [h1, h4]
-- Upper Half
theorem const_mem_localObsAbove (t : halfSpacingTimes a) (c : ℂ) : (fun _ : GaugeField a => c) ∈ localObsAbove t :=
  ⟨⟨measurable_const, ‖c‖, fun _ => le_rfl⟩, ∅, Set.empty_subset _, Bornology.isBounded_empty, measurable_const⟩
private theorem localObsAbove_of_pair {t : halfSpacingTimes a} {F G H : GaugeField a → ℂ} (hF : F ∈ localObsAbove t)
    (hG : G ∈ localObsAbove t) (hH : IsBoundedObservable H) (h : ∀ R, Measurable[regionSigma R] F →
    Measurable[regionSigma R] G → Measurable[regionSigma R] H) : H ∈ localObsAbove t := by
  obtain ⟨R, hR, bR, sF⟩ := hF.2
  obtain ⟨S, hS, bS, sG⟩ := hG.2
  exact ⟨hH, R ∪ S, Set.union_subset hR hS, bR.union bS, h _
    (Measurable.mono sF (regionSigma_mono Set.subset_union_left) le_rfl)
    (Measurable.mono sG (regionSigma_mono Set.subset_union_right) le_rfl)⟩
theorem add_mem_localObsAbove {t : halfSpacingTimes a} {F G : GaugeField a → ℂ}
    (hF : F ∈ localObsAbove t) (hG : G ∈ localObsAbove t) : F + G ∈ localObsAbove t :=
  localObsAbove_of_pair hF hG (IsBoundedObservable.add hF.1 hG.1) fun _ f g => f.add g
theorem mul_mem_localObsAbove {t : halfSpacingTimes a} {F G : GaugeField a → ℂ}
    (hF : F ∈ localObsAbove t) (hG : G ∈ localObsAbove t) : F * G ∈ localObsAbove t :=
  localObsAbove_of_pair hF hG (IsBoundedObservable.mul hF.1 hG.1) fun _ f g => f.mul g
end
variable {L K : ℕ}
-- Readout Above
theorem smearedEnergy_mem_localObsAbove
    (hE : SmearedEnergyReal (CutoffLattice.spacingAt L K)) (ha : 0 < CutoffLattice.spacingAt L K)
    (t : halfSpacingTimes (CutoffLattice.spacingAt L K)) {δ : ℝ} (hδ : CutoffLattice.spacingAt L K / 2 < δ)
    {g : AmbientSpace → ℝ} (hg : IsBoundedBorelCompactlySupported g)
    (hsupp : tsupport g ⊆ {x : AmbientSpace | (t : ℝ) + δ ≤ x timeAxis}) :
    (fun A : FieldsAt L K => ((smearedEnergy g A : ℝ) : ℂ)) ∈ localObsAbove t := by
  obtain ⟨h, hs, hobs⟩ := hE g hg
  set R : Set AmbientSpace := ⋃ p ∈ h.toFinset, ((↑) '' p.cornerSet : Set AmbientSpace) with hR
  have hfin : R.Finite := by
    refine Set.Finite.biUnion h.toFinset.finite_toSet fun p _ => Set.Finite.image _ ?_
    simp [ElementaryPlaquette.cornerSet]
  have hsub : R ⊆ abovePlane t := fun ⦃x⦄ hx => by
    obtain ⟨p, hp, y, hy, rfl⟩ : ∃ p ∈ h.toFinset, ∃ y ∈ p.cornerSet, (y : AmbientSpace) = x := by
      simpa [hR] using hx
    have hp' : g p.center ≠ 0 := by simpa using hp
    have h1 : (t : ℝ) + δ ≤ p.center timeAxis := hsupp (subset_tsupport g hp')
    have h2 := (abs_le.mp (ElementaryPlaquette.corner_sub_center_le ha p hy timeAxis)).1
    show (t : ℝ) < (y : AmbientSpace) timeAxis; linarith
  have hmem : ∀ p ∈ h.toFinset, ∀ y ∈ p.cornerSet, (y : AmbientSpace) ∈ R := fun p hp y hy =>
    Set.mem_biUnion (Finset.mem_coe.2 hp) ⟨y, hy, rfl⟩
  have hreads (A A' : GaugeFieldAtScale L K) (hAA : ∀ ℓ : Link (PeriodicLattice.meshSize L (K : ℤ)),
    ℓ.LiesIn R → A ℓ = A' ℓ) : ((smearedEnergy g A : ℝ) : ℂ) = ((smearedEnergy g A' : ℝ) : ℂ) := by
    rw [hs A, hs A']; refine congrArg Complex.ofReal ?_
    refine Finset.sum_congr rfl fun p hp => congrArg (fun a : ℝ => a • g p.center) ?_
    refine WilsonOperator.faceEnergy_congr p fun e he => hAA e ?_
    obtain ⟨_, hi, ht⟩ := mem_edgesOf_of_mem_edges p he; exact ⟨hmem p hp _ hi, hmem p hp _ ht⟩
  refine ⟨hobs, R, hsub, hfin.isBounded, ?_⟩
  exact (FieldsAtSpacing.LinkFunctions.mem_regionObservables_of_dependsOnlyOnLinks ha
    (S := R) hobs (fun U V hUV => hreads U V (ChessboardTori.MeasurableObservables.eq_on_linksWithin hUV))).2
-- Calculus
theorem conj_centredProductLinear (μ : Measure (FieldsAt L K)) (Φ : FormalSpan) (A : FieldsAt L K) :
    conj (centredProductLinear L K μ Φ A) = centredProductLinear L K μ (SeparatedTuples.conjugation Φ) A := by
  rw [formalSpan_eq_sum Φ]; simp [centredProductLinear_basisVec, conjugation_basisVec]
theorem centredProductLinear_formalMul (μ : Measure (FieldsAt L K)) {Φ Ψ : FormalSpan}
    (h : R4TupleForms.FormalMulDefined Φ Ψ) :
    centredProductLinear L K μ (formalMul Φ Ψ) = centredProductLinear L K μ Φ * centredProductLinear L K μ Ψ := by
  funext A
  rw [Pi.mul_apply, centredProductLinear_apply μ Φ, centredProductLinear_apply μ Ψ,
    Finset.sum_mul_sum, formalMul_eq_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun Y hY => ?_
  rw [map_smul, Pi.smul_apply, centredProductLinear_basisVec, smul_eq_mul]
  simp only [centredProduct_ofList, SepTuple.juxt_val (h X hX Y hY), List.map_append, List.prod_append]
  push_cast; ring
theorem actOn_centredProductLinear (hE : SmearedEnergyReal (CutoffLattice.spacingAt L K))
    (μ : Measure (FieldsAt L K)) (σ : LatticeSymmetry (CutoffLattice.spacingAt L K))
    (hcov : ∀ g : AmbientSpace → ℝ, IsBoundedBorelCompactlySupported g → σ.actOn (smearedEnergy g) =
    (smearedEnergy (σ.pushforwardFun g) : GaugeField (CutoffLattice.spacingAt L K) → ℝ)) (hinv : IsSymmetricUnder μ σ)
    (Φ : FormalSpan) : σ.actOn (centredProductLinear L K μ Φ) = centredProductLinear L K μ (pushSpan σ.toFun Φ) := by
  funext A
  have hX (X : SepTuple) : centredProduct L K μ (ofList X) (σ.pullbackField A) =
      centredProduct L K μ (ofList (push σ.toFun X)) A := by
    rw [centredProduct_ofList, centredProduct_ofList, push_val, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun g hg =>
      centredSmearedField_pullbackField hE σ hcov hinv (isBoundedBorelCompactlySupported_of_isC1c (X.2.1 g hg)) A)
  rw [formalSpan_eq_sum Φ]
  simp only [LatticeSymmetry.actOn, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    pushSpan, linearExtend_basisVec, centredProductLinear_basisVec, hX]
theorem centredProductLinear_mem_localObsAbove
    (hE : SmearedEnergyReal (CutoffLattice.spacingAt L K)) (ha : 0 < CutoffLattice.spacingAt L K)
    (μ : Measure (FieldsAt L K)) (t : halfSpacingTimes (CutoffLattice.spacingAt L K)) {δ : ℝ}
    (hδ : CutoffLattice.spacingAt L K / 2 < δ) {Φ : FormalSpan}
    (hΦ : Φ ∈ spanIn {x : AmbientSpace | (t : ℝ) + δ ≤ x timeAxis}) :
    centredProductLinear L K μ Φ ∈ localObsAbove t := by
  have hlist (l : List RealValued) : (∀ g ∈ l, IsBoundedBorelCompactlySupported g ∧
      tsupport g ⊆ {x : AmbientSpace | (t : ℝ) + δ ≤ x timeAxis}) →
      (fun A : FieldsAt L K =>
        (((l.map fun g => centredSmearedField μ g A).prod : ℝ) : ℂ)) ∈ localObsAbove t := by
    induction l with
    | nil => intro _; simpa using const_mem_localObsAbove t 1
    | cons g l ih =>
      intro hl; obtain ⟨hg, hsupp⟩ := hl g (List.mem_cons_self ..)
      have h2 := add_mem_localObsAbove (smearedEnergy_mem_localObsAbove hE ha t hδ hg hsupp)
        (const_mem_localObsAbove t (-((∫ B, smearedEnergy g B ∂μ : ℝ) : ℂ)))
      have h3 := mul_mem_localObsAbove h2 (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))
      convert h3 using 1
      funext A; simp only [List.map_cons, List.prod_cons, Pi.mul_apply, Pi.add_apply, centredSmearedField]
      push_cast; ring
  induction hΦ using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨⟨X, hX⟩, rfl⟩ := hG
    rw [centredProductLinear_basisVec]; simp only [centredProduct_ofList]
    exact hlist X.1 fun g hg => ⟨isBoundedBorelCompactlySupported_of_isC1c (X.2.1 g hg), hX g hg⟩
  | zero => simpa only [map_zero] using! const_mem_localObsAbove t 0
  | add F G _ _ hF hG => simpa only [map_add] using! add_mem_localObsAbove hF hG
  | smul c F _ hF => simpa only [map_smul] using! mul_mem_localObsAbove (const_mem_localObsAbove t c) hF
end CentredCalculus
theorem centredProductCalculus_holds (hMoves : GibbsAtFixedSpacing.SymmetriesTransportLinksSupportsAndPlaquettes)
    (hObs : SmearedEnergyAndSymmetryAction.Main) :
    CentredProductCalculus := fun s μ => by
  have ha : 0 < CutoffLattice.spacingAt s.L s.K := CutoffLattice.spacingAt_pos s.isAdmissible s.K
  have hE := hObs _ ha
  exact ⟨⟨fun Φ Ψ h => CentredCalculus.centredProductLinear_formalMul μ h,
      fun Φ A => CentredCalculus.conj_centredProductLinear μ Φ A⟩,
    fun σ hinv Φ => CentredCalculus.actOn_centredProductLinear hE μ σ
      (fun f _ => CentredCalculus.actOn_smearedEnergy (hMoves _ ha) σ f) hinv Φ,
    fun t δ hδ Φ hΦ => CentredCalculus.centredProductLinear_mem_localObsAbove hE ha μ t hδ hΦ⟩
end YangMills.Construction.InfiniteLattice.CutoffRepresentative
