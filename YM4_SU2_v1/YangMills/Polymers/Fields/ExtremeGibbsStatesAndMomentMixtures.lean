import YangMills.Polymers.Reflection.PeriodicGibbsStatesAreInvariantUnderLinkMirrorsProof
import YangMills.Gibbs.Fields.AllMirrorsOfPeriodicGibbsStates
open MeasureTheory Filter Set
open scoped Topology NNReal ComplexConjugate
namespace YangMills.Construction.InfiniteLattice.ErgodicMixtures
open PeriodicGibbsFoldAndCompactness
section
variable {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
theorem convex_integrals {S : Set (Measure X)} (hc : Convex ℝ≥0 S) (hp : ∀ μ ∈ S, IsProbabilityMeasure μ)
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) : Convex ℝ ((fun μ i => ∫ x, f i x ∂μ) '' S) := by
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ν,hν,rfl⟩ a b ha hb hab; have := hp _ hμ
  have := hp _ hν
  let s : ℝ≥0 := ⟨a,ha⟩; let t : ℝ≥0 := ⟨b,hb⟩
  refine ⟨_, hc hμ hν (show 0 ≤ s from bot_le) (show 0 ≤ t from bot_le) (NNReal.eq hab), funext fun i => ?_⟩
  have hint (m : Measure X) [IsFiniteMeasure m] : Integrable (f i) m :=
    (hf i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, f i x ∂(s • μ + t • ν)) = _
  rw [integral_add_measure (hint _) (hint _), integral_smul_nnreal_measure, integral_smul_nnreal_measure]; rfl

/-- A barycenter with support in the closure of the chosen points. -/
theorem represent [T2Space X] [TopologicalSpace.MetrizableSpace X] (s : Set X) (f : I → X → ℝ) (hf : ∀ i, Continuous
    (f i)) (z : I → ℝ) (hz : z ∈ closure (convexHull ℝ ((fun x i => f i x) '' s))) : ∃ μ : ProbabilityMeasure X,
    (∀ i, ∫ x, f i x ∂(μ : Measure X) = z i) ∧ ∀ O : Set X, IsOpen O → 0 < (μ : Measure X) O → ∃ x ∈ s, x ∈ O := by
  let Y := ↥(closure s)
  have : CompactSpace Y := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  let := TopologicalSpace.metrizableSpaceMetric X
  let g (i) (y : Y) := f i y
  have hg (i) : Continuous (g i) := (hf i).comp continuous_subtypeVal
  let S := {μ : Measure Y | IsProbabilityMeasure μ}
  have hc : Convex ℝ≥0 S := by
    intro μ hμ ν hν a b _ _ hab; have : IsProbabilityMeasure μ := hμ
    have : IsProbabilityMeasure ν := hν
    constructor; simp only [Measure.add_apply, Measure.smul_apply, measure_univ]
    simp [ENNReal.smul_def, ← ENNReal.coe_add, hab]
  let T (μ : Measure Y) i := ∫ x, g i x ∂μ
  have hk : IsCompact (T '' S) := by
    rw [Set.image_eq_range]
    exact isCompact_range (f := fun μ : ProbabilityMeasure Y => T μ) (continuous_pi fun i =>
      ProbabilityMeasure.continuous_integral_continuousMap (⟨g i, hg i⟩ : C(Y,ℝ)))
  have hz' : z ∈ T '' S := by
    refine closure_minimal (convexHull_min ?_ (convex_integrals hc (fun _ h => h) g hg)) hk.isClosed hz
    rintro _ ⟨x,hx,rfl⟩; let y : Y := ⟨x,subset_closure hx⟩
    exact ⟨Measure.dirac y, show IsProbabilityMeasure _ by infer_instance, funext fun i =>
      integral_dirac' _ y (hg i).stronglyMeasurable⟩
  obtain ⟨μ,hμ,rfl⟩ := hz'
  have : IsProbabilityMeasure μ := hμ
  refine ⟨⟨μ.map Subtype.val, inferInstance⟩,
    fun i => integral_map measurable_subtype_coe.aemeasurable (hf i).aestronglyMeasurable, @fun O hO hp => ?_⟩
  change 0 < μ.map Subtype.val O at hp; rw [Measure.map_apply measurable_subtype_coe hO.measurableSet] at hp
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.1 x.2 O hO hx; exact ⟨y,hy',hy⟩
end
variable {a β : ℝ} {μ ν : Measure (GaugeField a)}
/-- A shift-invariant probability dominated by a Gibbs law inherits its window equations.
Distant translates of a window residual are pairwise orthogonal under the Gibbs law. -/
theorem gibbs_of_dominated (hf : BasicStructure.Statement) (ha : 0 < a) (hβ : 0 < β)
    (hμ : μ ∈ subgroupInvariantGibbsClass ha β ⊤) [IsProbabilityMeasure ν] (hs : IsShiftInvariant ν)
    {c : ℝ≥0} (hdom : ν ≤ c • μ) : ν ∈ subgroupInvariantGibbsClass ha β ⊤ := by
  refine ⟨⟨inferInstance, fun W F hF => ?_⟩, fun v _ => hs v⟩
  have : IsProbabilityMeasure μ := hμ.1.1
  have facts := hf.1 a ha β hβ; obtain ⟨hadd, hsmul, -, hconj, -⟩ := facts.localFunctions
  let G := W.conditionalExpectation ha β F
  have hk := facts.specification W; have hG := hk.2.2.1 F hF
  let H := G - F
  have hH : H ∈ continuousLocalFunctions a := by
    simpa only [H, G, sub_eq_add_neg, neg_one_smul] using (hadd _ hG _ (hsmul (-1) _ hF)).1
  obtain ⟨S, hb, hS⟩ := hH.2.1
  let T := (fun b : Link a => (b.initial : AmbientSpace)) '' (W.links : Set (Link a))
  have ht : T.Finite := (Finset.finite_toSet _).image _
  obtain ⟨r, hr⟩ := (hb.union ht.isBounded).subset_closedBall (0 : AmbientSpace)
  have hr' (x) (hx : x ∈ S ∪ T) : |x 0| ≤ r := by
    have h := hr hx; rw [mem_closedBall_zero_iff] at h; exact (norm_le_pi_norm x 0).trans h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * r / a); have hm' := (div_lt_iff₀ ha).mp hm
  let v := m • axisStep a 0
  rw [← sub_eq_zero, ← integral_sub (IsBoundedObservable.integrable hG.1 _)
    (IsBoundedObservable.integrable hF.1 _)]
  refine PeriodicReflection.mean_zero_of_translates (μ := μ) (fun u => hμ.2 u trivial)
    hdom (v := v) (hs v) hH fun i j hij => ⟨-(j • v), ?_⟩
  rw [neg_add_cancel, shift_actOn_zero]
  let w := -(j • v) + i • v; let A := (shift w).actOn H
  have hdep : DependsOnlyOn {b | b.IsPositivelyOriented ∧ b ∉ W.links} A := by
    have h := (facts.action (shift w)).1 S H ⟨hH.1,hS⟩
    intro U V he
    refine (facts.sigma _ _ h.2).2 U V fun b hb => he b ⟨mem_positiveLinks_iff.mp hb.1, fun hw => ?_⟩
    obtain ⟨x, hx, e⟩ := hb.2.1; have h₀ := abs_le.mp (hr' x (.inl hx))
    have h₁ := abs_le.mp (hr' (b.initial : AmbientSpace) (.inr ⟨b,hw,rfl⟩)); rw [← e] at h₁
    have eq : (shift w).toFun x 0 = x 0 - (j - i : ℝ) * (m * a) := by simp [w, v, shift, axisStep]; ring
    rw [eq] at h₁
    have hji : (1 : ℝ) ≤ (j : ℝ) - i := by rw [le_sub_iff_add_le, add_comm]; exact_mod_cast hij
    linarith [le_mul_of_one_le_left (show 0 ≤ (m : ℝ) * a by positivity) hji]
  let B := fun U => conj (A U); have hB := hconj A ((facts.action (shift w)).2 _ hH)
  suffices hzero : (∫ U, B U * H U ∂μ) = 0 from le_of_eq (congrArg Complex.re hzero)
  have he := hμ.1.2 W _ (hadd B hB F hF).2
  have hmul := hk.2.1 F B fun U V h => congrArg (fun z : ℂ => conj z) (hdep U V h); rw [mul_comm F B] at hmul
  rw [hmul] at he; simp only [H, G, Pi.sub_apply, mul_sub]
  change (∫ U, (B * G) U - (B * F) U ∂μ) = 0
  rw [integral_sub (IsBoundedObservable.integrable (hadd B hB G hG).2.1 _)
    (IsBoundedObservable.integrable (hadd B hB F hF).2.1 _)]
  exact sub_eq_zero.mpr he
open ProbabilityTheory

theorem gibbs_cond (hf : BasicStructure.Statement) (ha : 0 < a) (hβ : 0 < β)
    (hμ : μ ∈ subgroupInvariantGibbsClass ha β ⊤)
    {S : Set (GaugeField a)} (hS : MeasurableSet[shiftInvariantSigma a] S) (hp : μ S ≠ 0) :
    μ[|S] ∈ subgroupInvariantGibbsClass ha β ⊤ := by
  have : IsProbabilityMeasure μ := hμ.1.1
  have := cond_isProbabilityMeasure hp
  refine gibbs_of_dominated hf ha hβ hμ (@fun v B hB => ?_) (c := ((μ S)⁻¹).toNNReal) ?_
  · rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure, ← integral_indicator hS.1,
      ← integral_indicator hS.1]
    have h : IsBoundedObservable (S.indicator B) := by
      obtain ⟨hm,C,hC⟩ := hB
      exact ⟨hm.indicator hS.1, C, fun U => (norm_indicator_le_norm_self _ _).trans (hC U)⟩
    have he : (shift v).actOn (S.indicator B) = S.indicator ((shift v).actOn B) := by
      change (S.indicator B) ∘ (shift v).pullbackField = _; funext U
      rw [Function.comp_apply, ← Set.indicator_comp_right, ((shift v).actOn_indicator_eq_iff S).mp (hS.2 v)]; rfl
    rw [← he, hμ.2 v trivial _ h]
  · rw [← Measure.coe_nnreal_smul, ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hp)]
    intro s; exact mul_le_mul_right (Measure.restrict_le_self s) _

noncomputable def eval (μ : Measure (GaugeField a)) (f : C(GaugeField a,ℝ)) : ℝ := ∫ U, f U ∂μ

theorem eval_compact {S : Set (Measure (GaugeField a))} (h : IsWeakCompact S) : IsCompact (eval '' S) := by
  have ht : eval '' S = (fun μ : ProbabilityMeasure (GaugeField a) => eval μ) ''
      asProbabilityMeasures S := by
    ext x; exact ⟨fun ⟨μ,hμ,e⟩ => ⟨⟨μ,h.1 _ hμ⟩,hμ,e⟩, fun ⟨μ,hμ,e⟩ => ⟨_,hμ,e⟩⟩
  rw [ht]; exact h.2.image (continuous_pi fun f => continuous_integral_weakTopology f f.continuous)

theorem extreme_ergodic (hf : BasicStructure.Statement) (ha : 0 < a) (hβ : 0 < β)
    (hμ : μ ∈ subgroupInvariantGibbsClass ha β ⊤)
    (he : eval μ ∈ (eval '' subgroupInvariantGibbsClass ha β ⊤).extremePoints ℝ) : IsShiftErgodic μ := by
  have : IsProbabilityMeasure μ := hμ.1.1
  refine ⟨this, fun v => hμ.2 v trivial, fun S hS => ?_⟩; by_cases hp : μ S = 0
  · exact .inl hp
  right; by_contra hn
  have hq : μ Sᶜ ≠ 0 := mt (prob_compl_eq_zero_iff hS.1).mp hn
  have hp' := gibbs_cond hf ha hβ hμ hS hp
  have hq' := gibbs_cond hf ha hβ hμ (MeasurableSet.compl hS) hq
  have : IsProbabilityMeasure μ[|S] := hp'.1.1
  have hs := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have ht := ENNReal.toReal_pos hq (measure_ne_top _ _)
  have heq : eval μ[|S] = eval μ := by
    refine he.2 (mem_image_of_mem _ hp') (mem_image_of_mem _ hq') ⟨_, _, hs, ht, ?_, ?_⟩
    · rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hS.1, measure_univ, ENNReal.toReal_one]
    · funext f
      simp only [Pi.add_apply, Pi.smul_apply, eval, ProbabilityTheory.cond, integral_smul_measure,
        ENNReal.toReal_inv, smul_inv_smul₀ hs.ne', smul_inv_smul₀ ht.ne']
      exact integral_add_compl hS.1 (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hm : μ[|S] = μ := by
    let := TopologicalSpace.metrizableSpaceMetric (GaugeField a)
    exact Measure.ext_of_integral_eq_on_compactlySupported fun f => congrFun heq f.toContinuousMap
  exact hn ((congrArg (fun m : Measure _ => m S) hm.symm).trans (cond_apply_self hp (measure_ne_top _ _)))

open BasicStructure in
private theorem invariantGibbs_properties (hf : BasicStructure.Statement) (ha : 0 < a) (hβ : 0 < β) :
    Convex ℝ≥0 (subgroupInvariantGibbsClass ha β ⊤) ∧ IsWeakCompact (subgroupInvariantGibbsClass ha β ⊤) := by
  have facts := hf.1 a ha β hβ
  let := facts.states.2.1; refine ⟨?_, fun ν hν => hν.1.1, IsClosed.isCompact ?_⟩
  · intro μ hμ ν hν s t hs ht hst; have := hμ.1.1
    have := hν.1.1
    refine ⟨convex_gibbsClass (fun W => (facts.specification W).1) hμ.1 hν.1 hs ht hst, fun v hv F hF => ?_⟩
    change stateEval _ ((shift v).actOn F) = stateEval _ F
    rw [stateEval_add_smul (hF.actOn _), stateEval_add_smul hF]
    simp only [stateEval, hμ.2 v hv F hF, hν.2 v hv F hF]
  apply isClosed_of_closure_subset; intro ρ hρ
  have pass {F G : GaugeField a → ℂ} (hF : Continuous F) (hG : Continuous G) (he : ∀ μ ∈
    subgroupInvariantGibbsClass ha β ⊤, stateEval μ F = stateEval μ G) : stateEval (ρ : Measure (GaugeField a)) F =
    stateEval ρ G := Set.EqOn.closure (s := asProbabilityMeasures (subgroupInvariantGibbsClass ha β ⊤))
    (fun μ hμ => he _ hμ) (continuous_integral_weakTopology F hF) (continuous_integral_weakTopology G hG) hρ
  refine ⟨⟨ρ.2, fun W F hF => ?_⟩, fun v hv => ?_⟩
  · exact pass ((facts.specification W).2.2.1 F hF).2.2 hF.2.2 (fun μ hμ => hμ.1.2 W F hF)
  · have inv := fun ν => facts.states.2.2.1 ν (shift v); refine (inv _ ρ.2).2 fun F hF => ?_
    exact pass ((show Continuous F from hF).comp (shift v).continuous_pullbackField) hF
      (fun μ hμ => (inv μ hμ.1.1).1 (hμ.2 v hv) F hF)

/-- Use only the closed convex hull of the extremal states. Thus points in the
support of the representing measure can always be approximated by actual phases. -/
theorem moment_mixture (hf : BasicStructure.Statement) (hp : PeriodicGibbsSymmetries.Statement)
    {L K : ℕ} (ha : 0 < PeriodicLattice.meshSize L (K : ℤ)) (hβ : 0 < β) {ν} (hν : ν ∈ periodicGibbsSet L K β)
    {X I : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace.MetrizableSpace X] (s : Set X) (f : I → X → ℝ) (hf' : ∀ i, Continuous (f i))
    (G : I → GaugeField (PeriodicLattice.meshSize L (K : ℤ)) → ℝ) (hG : ∀ i, Continuous (G i))
    (hs : ∀ μ ∈ extremalPhases L K β, ∃ x ∈ s, ∀ i, f i x = ∫ U, G i U ∂μ) :
    ∃ m : ProbabilityMeasure X, (∀ i, ∫ x, f i x ∂(m : Measure X) = ∫ U, G i U ∂ν) ∧
      ∀ O : Set X, IsOpen O → 0 < (m : Measure X) O → ∃ x ∈ s, x ∈ O := by
  let a := PeriodicLattice.meshSize L (K : ℤ)
  let P := subgroupInvariantGibbsClass ha β ⊤
  have he : P = periodicGibbsSet L K β := by
    refine (hf.1 a ha β hβ).invariant.trans ?_; ext μ
    refine ⟨fun ⟨hg,hshift⟩ => ?_, fun hμ => ?_⟩
    · exact ⟨hg, ⊤, inferInstance, fun v _ => hshift v⟩
    · have : IsProbabilityMeasure μ := hμ.1.1
      exact ⟨hμ.1, (hp a ha β hβ μ hμ).1⟩
  obtain ⟨hc,hk⟩ := invariantGibbs_properties hf ha hβ
  have hconv : Convex ℝ (eval '' P) := convex_integrals hc (fun μ h => h.1.1) (fun g : C(GaugeField a,ℝ) => ⇑g)
      (fun g : C(GaugeField a,ℝ) => g.continuous)
  let T (v : C(GaugeField a,ℝ) → ℝ) (i : I) := v ⟨G i,hG i⟩
  let C := closure (convexHull ℝ ((fun x i => f i x) '' s))
  have hcl : IsClosed (T ⁻¹' C) := isClosed_closure.preimage (continuous_pi fun _ => continuous_apply _)
  have hcv : Convex ℝ (T ⁻¹' C) := fun _ hx _ hy _ _ hu hv heq => (convex_convexHull ℝ _).closure hx hy hu hv heq
  have hsub : eval '' P ⊆ T ⁻¹' C := by
    rw [← closure_convexHull_extremePoints (eval_compact hk) hconv]
    refine closure_minimal (convexHull_min (@fun x hx => ?_) hcv) hcl
    obtain ⟨μ,hμ,rfl⟩ := hx.1; have hE := extreme_ergodic hf ha hβ hμ hx
    obtain ⟨y,hy,hy'⟩ := hs μ ⟨(show μ ∈ periodicGibbsSet L K β from he ▸ hμ),hE.2.1,hE⟩
    exact subset_closure (subset_convexHull ℝ _ ⟨y,hy,funext hy'⟩)
  apply represent s f hf'; exact hsub (mem_image_of_mem eval (show ν ∈ P from he.symm ▸ hν))

end YangMills.Construction.InfiniteLattice.ErgodicMixtures
