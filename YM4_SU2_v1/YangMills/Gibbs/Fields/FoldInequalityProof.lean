import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndSpaceOfMeasures
import YangMills.Gibbs.Fields.PeriodGroupsAndCompactness
open scoped Topology ComplexOrder Matrix NNReal
open MeasureTheory Filter
namespace YangMills.Construction.NormalFamilies.FoldedStateBoundProof
open InfiniteLattice
theorem exists_bound_dotProduct {𝓜 : Set (Link 1)} (h : 𝓜.Finite) (n : AmbientSpace) :
    ∃ B : ℝ, ∀ b ∈ 𝓜, n ⬝ᵥ (b.initial : AmbientSpace) ≤ B ∧ n ⬝ᵥ (b.terminal : AmbientSpace) ≤ B := by
  obtain ⟨B, hB⟩ := (h.image fun b : Link 1 => max (n ⬝ᵥ (b.initial : AmbientSpace))
    (n ⬝ᵥ (b.terminal : AmbientSpace))).bddAbove
  exact ⟨B, fun b hb => ⟨(le_max_left _ _).trans (hB ⟨b, hb, rfl⟩), (le_max_right _ _).trans (hB ⟨b, hb, rfl⟩)⟩⟩
end YangMills.Construction.NormalFamilies.FoldedStateBoundProof
namespace YangMills.Construction.InfiniteLattice.MirrorDomination
open NormalFamilies GibbsAtFixedSpacing FoldedStateBoundProof
theorem mem_of_dominates {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {K : Set (WeakDual ℂ H)} (hconv' : Convex ℝ K) (hc : IsCompact K)
    (p : WeakDual ℂ H) (hdom : ∀ x : H, ∃ q ∈ K, (p x).re ≤ (q x).re) : p ∈ K := by
  have hcv : LocallyConvexSpace ℝ (WeakDual ℂ H) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℂ H)))
  have hTower : IsScalarTower ℝ ℂ (WeakDual ℂ H) := inferInstanceAs (IsScalarTower ℝ ℂ (WeakBilin (topDualPairing ℂ H)))
  refine (@RCLike.iInter_halfSpaces_eq ℂ (WeakDual ℂ H) inferInstance inferInstance inferInstance _
    inferInstance inferInstance hTower inferInstance inferInstance hcv hconv' hc.isClosed).subset ?_
  refine Set.mem_iInter.mpr fun f => ?_
  obtain ⟨x, rfl⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ H) f; exact hdom x
theorem exists_matching (H : Submodule ℂ C(GaugeField 1, ℂ)) {R : Set (Measure (GaugeField 1))} (hconv : Convex ℝ≥0 R)
    (hcompact : IsWeakCompact R) {ν : Measure (GaugeField 1)} (hνp : IsProbabilityMeasure ν) (hdom : ∀ F : H, ∃ ρ ∈ R,
    (stateEval ν F.val).re ≤ (stateEval ρ F.val).re) : ∃ ρ ∈ R, ∀ F : H, stateEval ν F.val = stateEval ρ F.val := by
  let ν' : ProbabilityMeasure (GaugeField 1) := ⟨ν, hνp⟩
  let Φ (ρ : ProbabilityMeasure (GaugeField 1)) : WeakDual ℂ H :=
    StrongDual.toWeakDual ((continuousExpectation (ρ : Measure (GaugeField 1))).comp H.subtypeL)
  have hΦ : Continuous Φ := WeakDual.continuous_of_continuous_eval fun F =>
    PeriodicGibbsFoldAndCompactness.continuous_integral_weakTopology F.val F.val.continuous
  have hc : IsCompact (Φ '' asProbabilityMeasures R) := hcompact.2.image hΦ
  have hconv' : Convex ℝ (Φ '' asProbabilityMeasures R) := by
    rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨τ, hτ, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
    let μ : Measure (GaugeField 1) := a' • (ρ : Measure _) + b' • (τ : Measure _)
    have hμ : μ ∈ R := hconv hρ hτ zero_le zero_le (NNReal.eq hab)
    refine ⟨⟨μ, hcompact.1 μ hμ⟩, hμ, ContinuousLinearMap.ext fun F => ?_⟩
    exact PeriodicGibbsFoldAndCompactness.stateEval_add_smul
      (IsBoundedObservable.of_continuous F.val.continuous) ρ τ a' b'
  suffices hmem : Φ ν' ∈ Φ '' asProbabilityMeasures R by
    obtain ⟨ρ, hρ, he⟩ := hmem; exact ⟨ρ, hρ, fun F => congrArg (fun g : WeakDual ℂ H => g F) he.symm⟩
  refine mem_of_dominates hconv' hc _ fun F => ?_
  obtain ⟨ρ, hρ, hle⟩ := hdom F; exact ⟨_, ⟨⟨ρ, hcompact.1 _ hρ⟩, hρ, rfl⟩, hle⟩
noncomputable def positiveGibbs (β : ℝ) (P : NormalLevelPair 1) : Set (Measure (GaugeField 1)) :=
  {ρ | ρ ∈ gibbsClass one_pos β ∧ ∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1,
    0 ≤ stateEval ρ (P.conjReflectObservable F * F)}
open PeriodicGibbsFoldAndCompactness in
theorem positiveGibbs_properties (hf : BasicStructure.Statement) {β : ℝ} (hβ : 0 < β) (P : NormalLevelPair 1) :
    Convex ℝ≥0 (positiveGibbs β P) ∧ IsWeakCompact (positiveGibbs β P) := by
  have facts := hf.1 1 one_pos β hβ
  have hconv := convex_gibbsClass (ha := one_pos) (β := β) fun W F hF => (facts.specification W).1 F hF
  have hcont (F) (hF : F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1) : Continuous (P.conjReflectObservable F *
    F) := (Complex.continuous_conj.comp (hF.2.2.2.comp P.reflectSymmetry.continuous_pullbackField)).mul hF.2.2.2
  refine ⟨?_, fun ρ h => h.1.1, ?_⟩
  · intro ρ hρ τ hτ s t hs ht hst; have : IsProbabilityMeasure ρ := hρ.1.1
    have : IsProbabilityMeasure τ := hτ.1.1
    refine ⟨hconv hρ.1 hτ.1 hs ht hst, fun F hF => ?_⟩
    rw [PeriodicGibbsFoldAndCompactness.stateEval_add_smul (IsBoundedObservable.of_continuous (hcont F hF))]
    have hr (u : ℝ≥0) : (0 : ℂ) ≤ ((u : ℝ) : ℂ) := by exact_mod_cast u.2
    exact add_nonneg (mul_nonneg (hr s) (hρ.2 F hF)) (mul_nonneg (hr t) (hτ.2 F hF))
  · -- Local DLR equations and reflection positivity are closed in the same topology.
    let := facts.states.2.1
    let S := asProbabilityMeasures (positiveGibbs β P)
    refine IsClosed.isCompact (isClosed_of_closure_subset fun ρ hρ => ?_)
    refine ⟨⟨ρ.2,fun W F hF => ?_⟩,fun F hF => ?_⟩
    · exact Set.EqOn.closure (s := S) (fun ν hν => hν.1.2 W F hF) (continuous_integral_weakTopology _
        ((facts.specification W).2.2.1 F hF).2.2) (continuous_integral_weakTopology _ hF.2.2) hρ
    · have h := continuous_integral_weakTopology _ (hcont F hF)
      exact closure_minimal (s := S) (fun ν hν => hν.2 F hF) (isClosed_le (continuous_const (y := (0:ℂ))) h) hρ
theorem upperSymmetry {β : ℝ} {ν : Measure (GaugeField 1)} (hν : ν ∈ gibbsClassOf β evenLattice) (L : MirrorLadder)
    (hθ : IsSymmetricUnder ν L.firstRung.reflectSymmetry) :
    IsSymmetricUnder ν L.upperWallOfSlabZero.reflectSymmetry := by
  have hw := L.two_mul_spacing_smul_dualVector_mem
  let v : LatticePoint 1 := ⟨_, evenLattice_le_latticeSubgroup hw⟩
  have he : L.upperWallOfSlabZero.reflectSymmetry = (shift v).comp L.firstRung.reflectSymmetry := by
    refine UnitMeshReflectionPositivity.latticeSymmetry_ext_toFun (funext fun x => ?_)
    change reflectAcross L.normal (L.offset + (L.spacing : ℝ)) x =
      reflectAcross L.normal L.offset x + (2 * (L.spacing : ℝ)) • dualVector L.normal
    unfold reflectAcross; module
  intro F hF; exact he.symm ▸ (hν.2 v (AddSubgroup.mem_addSubgroupOf.mpr hw) _ (hF.actOn _)).trans (hθ F hF)
theorem shiftToPlus (hf : BasicStructure.Statement)
    {β : ℝ} (hβ : 0 < β) (P : NormalLevelPair 1) (A : GaugeField 1 → ℂ) (hA : A ∈ continuousLocalFunctions 1)
    (hside : PeriodicGibbsFoldAndCompactness.SinglePeriodGroup β ∨
      IsRegionMeasurable (NormalFamilies.closedHalfSpace P.normal P.level 1) A) :
    ∃ B ∈ continuousLocalFunctions 1,
      LinksLieIn (observableSupport B) (NormalFamilies.closedHalfSpace P.normal P.level 1) ∧
      (∀ ρ ∈ gibbsClassOf β evenLattice, stateEval ρ B = stateEval ρ A) ∧
      ∀ ρ ∈ periodicGibbsClass one_pos β, stateEval ρ B = stateEval ρ A := by
  have facts := hf.1 1 one_pos β hβ
  rcases hside with hper | hm
  · obtain ⟨M, hM⟩ := exists_bound_dotProduct (facts.support.1 A hA.1 hA.2.1).1 (-P.normal)
    let k := ⌈(P.level + M) / 2⌉
    have hk : P.level + M ≤ 2 * (k : ℝ) := by linarith [Int.le_ceil ((P.level + M) / 2)]
    have hv := intCast_two_mul_smul_firstNonzeroBasisVec_mem P.normal k
    let v : LatticePoint 1 := ⟨_, evenLattice_le_latticeSubgroup hv⟩
    have he (ρ) (hρ : ρ ∈ gibbsClassOf β evenLattice) : stateEval ρ ((shift v).actOn A) = stateEval ρ A :=
      hρ.2 v (AddSubgroup.mem_addSubgroupOf.mpr hv) _ hA.1
    obtain ⟨hloc, hsup⟩ := facts.support.2 A hA v; refine ⟨_, hloc, ?_, he, fun ρ hρ => he ρ (hper hρ)⟩
    have hin (y : AmbientSpace) (hy : -P.normal ⬝ᵥ y ≤ M) :
        y + (v : AmbientSpace) ∈ NormalFamilies.closedHalfSpace P.normal P.level 1 := by
      change 0 ≤ ((↑(1 : ℤˣ) : ℤ) : ℝ) * (P.normal ⬝ᵥ (y + ((2 * k : ℤ) : ℝ) • firstNonzeroBasisVec P.normal) - P.level)
      rw [neg_dotProduct] at hy
      rw [dotProduct_add, dotProduct_smul, dotProduct_firstNonzeroBasisVec P.normal_mem]
      simp only [Units.val_one, Int.cast_one, Int.cast_mul, Int.cast_ofNat, smul_eq_mul]; linarith
    intro b hb; obtain ⟨e, he, rfl⟩ := hsup hb; have h := hM e he
    beta_reduce
    unfold Link.orientedRepresentative; split
    · exact ⟨hin _ h.1, hin _ h.2⟩
    · exact ⟨hin _ h.2, hin _ h.1⟩
  · refine ⟨A, hA, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    let S := NormalFamilies.closedHalfSpace P.normal P.level 1
    have hL : IsLinkSet (positiveLinksWithin 1 S) := fun _ hb => mem_positiveLinks_iff.mp hb.1
    exact fun b hb => ((facts.support.1 A hA.1 hA.2.1).2.2 _ hL ((facts.sigma S A hm).2) hb).2
theorem matchRegion (hf : BasicStructure.Statement) (hFold : SymmetricFoldedStateBound)
    {β : ℝ} (hβ : 0 < β) (P : NormalLevelPair 1) {ν : Measure (GaugeField 1)} (hν : ν ∈ gibbsClassOf β evenLattice)
    (hθ : IsSymmetricUnder ν P.reflectSymmetry) : ∃ ρ ∈ positiveGibbs β P, ∀ F ∈ continuousLocalFunctions 1,
      (PeriodicGibbsFoldAndCompactness.SinglePeriodGroup β ∨
        IsRegionMeasurable (NormalFamilies.closedHalfSpace P.normal P.level 1) F) → stateEval ν F = stateEval ρ F := by
  obtain ⟨hadd, hsmul, hconst, -⟩ := (hf.1 1 one_pos β hβ).localFunctions
  let H : Submodule ℂ C(GaugeField 1, ℂ) :=
    { carrier := {F | ⇑F ∈ continuousLocalFunctions 1 ∧ (PeriodicGibbsFoldAndCompactness.SinglePeriodGroup β ∨
          IsRegionMeasurable (NormalFamilies.closedHalfSpace P.normal P.level 1) F)}
      zero_mem' := ⟨hconst 0, Or.inr measurable_const⟩
      add_mem' := fun {F G} hF hG =>
        ⟨(hadd F hF.1 G hG.1).1, or_iff_not_imp_left.mpr fun h =>
          Measurable.add (hF.2.resolve_left h) (hG.2.resolve_left h)⟩
      smul_mem' := by
        rintro z F ⟨hF, hF'⟩
        exact ⟨hsmul z _ hF, hF'.imp_right fun h => Measurable.const_smul h z⟩ }
  obtain ⟨hcv, hcp⟩ := positiveGibbs_properties hf hβ P
  suffices hdom : ∀ F : H, ∃ ρ ∈ positiveGibbs β P, (stateEval ν F.val).re ≤ (stateEval ρ F.val).re by
    obtain ⟨ρ, hρ, he⟩ := exists_matching H hcv hcp hν.1.1 hdom
    exact ⟨ρ, hρ, fun F hF hs' => he ⟨⟨F, hF.2.2⟩, hF, hs'⟩⟩
  intro F; obtain ⟨hF, hside⟩ := F.property
  obtain ⟨B, hB, hplus, hsame, hper⟩ := shiftToPlus hf hβ P F.val hF hside
  have facts := hf.1 1 one_pos β hβ
  obtain ⟨M, hM⟩ := exists_bound_dotProduct (facts.support.1 B hB.1 hB.2.1).1 P.normal
  let h : ℤ := 2 * (⌈(M - P.level) / 2⌉₊ + 1 : ℕ)
  have hh : M ≤ P.level + (h : ℝ) := by
    unfold h; push_cast; linarith [Nat.le_ceil ((M - P.level) / 2)]
  let L : MirrorLadder := ⟨P.normal, P.normal_mem, P.level, P.allowed, h,
    even_two_mul _, by unfold h; omega⟩
  have hp : L.firstRung = P := by cases P; rfl
  have hb : LinksLieIn (observableSupport B) (L.slab 0) := by
    simp only [MirrorLadder.slab, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul]
    intro b hb; have h1 := hplus b hb
    simp only [NormalFamilies.closedHalfSpace, Set.mem_ofPred_eq, Units.val_one, Int.cast_one, one_mul,
      sub_nonneg] at h1
    exact ⟨⟨h1.1, (hM b hb).1.trans hh⟩, ⟨h1.2, (hM b hb).2.trans hh⟩⟩
  let X : L.SlabZeroGenerator := ⟨B, hB, hb⟩; have hm := (facts.localFunctions.1 _ hB _ X.reflected_mem).1
  have hQP := hf.2 L
  have hνL : ν ∈ subgroupInvariantGibbsClass one_pos β L.normalSublattice :=
    ⟨hν.1, fun x hx => hν.2 x (AddSubgroup.mem_addSubgroupOf.2 (hQP (AddSubgroup.mem_addSubgroupOf.1 hx)))⟩
  obtain ⟨ρ, hρ, hpos, hle⟩ := hFold β hβ L X hm ν hνL (upperSymmetry hν L (hp.symm ▸ hθ)); rw [hp] at hpos
  refine ⟨ρ, ⟨hρ.1, hpos⟩, ?_⟩
  have hpρ : ρ ∈ periodicGibbsClass one_pos β := Set.mem_iUnion₂.2
    ⟨L.normalSublattice, L.finiteIndex_normalSublattice, hρ⟩
  rwa [← hsame ν hν, ← hper ρ hpρ]
theorem foldedComparison (hf : BasicStructure.Statement) (hFold : SymmetricFoldedStateBound)
    : FoldedComparison ∧ FoldedComparisonFull := by
  refine ⟨@fun β hβ P ν hν hθ => ?_, ?_⟩
  · obtain ⟨ρ, ⟨hρ, hpos⟩, he⟩ := matchRegion hf hFold hβ P hν hθ
    exact ⟨ρ, hρ, hpos, fun F hF => he F hF.2 (.inr hF.1.2)⟩
  · intro β hβ hper P ν hν hθ; obtain ⟨ρ, ⟨hρ, hpos⟩, he⟩ := matchRegion hf hFold hβ P hν hθ
    have h := (hf.1 1 one_pos β hβ).states.1 ν ρ hν.1.1 hρ.1 fun F hF => he F hF (.inl hper); rwa [h]
end YangMills.Construction.InfiniteLattice.MirrorDomination
