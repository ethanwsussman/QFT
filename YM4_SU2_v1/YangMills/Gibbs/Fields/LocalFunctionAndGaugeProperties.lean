import YangMills.Gibbs.Fields.BondsAndCutPlaquettesAtAMirror
import YangMills.Gibbs.Fields.LocalGibbsEquations
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
import YangMills.Gibbs.Chessboard.AssertionsOfTheTransferPictureProof
import YangMills.Gibbs.Reflection.CovarianceAlgebraAndLocalisationOfTheRepresentativesProof
import YangMills.Gibbs.Fields.ApproximationInTheQuadraticMeanByFunctionsOfFinitelyManyBondsProof
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace YangMills.Construction.InfiniteLattice
namespace LocalFunctions
open scoped Classical
variable {a : ℝ}
theorem mem_of_continuous {F : GaugeField a → ℂ} (hcont : Continuous F) (hloc : IsLocalObservable F) :
    F ∈ continuousLocalFunctions a := ⟨IsBoundedObservable.of_continuous hcont, hloc, hcont⟩
theorem binary_mem {F G : GaugeField a → ℂ} (hF : F ∈ continuousLocalFunctions a) (hG : G ∈ continuousLocalFunctions a)
    {op : ℂ × ℂ → ℂ} (hop : Continuous op) : (fun U => op (F U, G U)) ∈ continuousLocalFunctions a := by
  obtain ⟨S, bS, mS⟩ := hF.2.1
  obtain ⟨T, bT, mT⟩ := hG.2.1
  refine mem_of_continuous (hop.comp (hF.2.2.prodMk hG.2.2)) ⟨S ∪ T, bS.union bT, ?_⟩
  exact hop.measurable.comp ((mS.mono (regionSigma_mono subset_union_left) le_rfl).prodMk
    (mT.mono (regionSigma_mono subset_union_right) le_rfl))
theorem const_mem (c : ℂ) : (fun _ => c) ∈ continuousLocalFunctions a :=
  mem_of_continuous continuous_const ⟨∅, Bornology.isBounded_empty, measurable_const⟩
def localMaps (a : ℝ) := {f : C(GaugeField a, ℂ) | ⇑f ∈ continuousLocalFunctions a}
open GibbsAtFixedSpacing.QuadraticMeanApproximation in
/-- Truncate the same positive link coordinates as for quadratic-mean approximation. -/
theorem dense_local (hres : IsHomeomorph (restrictToPositive (a := a)))
    (hM : MeasurableIffDependsOnly a) : Dense (localMaps a) := by
  refine fun f => Metric.mem_closure_iff.mpr fun ε hε => ?_; let e := hres.homeomorph _
  obtain ⟨g, ⟨I, hI, hdep⟩, hcut⟩ := Metric.mem_closure_iff.mp
    (dense_finite _ (f.comp e.symm.toContinuousMap)) ε hε
  let G := g.comp e.toContinuousMap
  refine ⟨G, mem_of_continuous G.continuous ?_, (ContinuousMap.dist_lt_iff hε).mpr fun U => ?_⟩
  · refine (hM.2.2.2 G (IsBoundedObservable.of_continuous G.continuous)).mpr
      ⟨Subtype.val '' I, ?_, hI.image _, fun U V he => hdep (e U) (e V) fun b hb => he b.1 ⟨b,hb,rfl⟩⟩
    rintro _ ⟨b, _, rfl⟩; exact b.2
  · simpa [G] using (ContinuousMap.dist_lt_iff hε).mp hcut (e U)
theorem dependsOnlyOn_inter (hres : IsHomeomorph (restrictToPositive (a := a)))
    {F : GaugeField a → ℂ} {S T : Set (Link a)} (hS : IsLinkSet S) (hT : IsLinkSet T)
    (dS : DependsOnlyOn S F) (dT : DependsOnlyOn T F) : DependsOnlyOn (S ∩ T) F := by
  intro U V hUV
  obtain ⟨W, hW⟩ := hres.bijective.2 fun ℓ : positiveLinks a =>
    if ℓ.1 ∈ S then U ℓ.1 else V ℓ.1
  have hWval (ℓ) (hℓ : ℓ ∈ positiveLinks a) : W ℓ = if ℓ ∈ S then U ℓ else V ℓ := congrFun hW ⟨ℓ, hℓ⟩
  refine (dS U W fun ℓ hℓ => by rw [hWval ℓ (hS hℓ), ite_eq_left hℓ]).trans ?_
  refine dT W V fun ℓ hℓ => ?_; rw [hWval ℓ (hT hℓ)]
  split
  · exact hUV ℓ ⟨by assumption, hℓ⟩
  · rfl
theorem observableSupport_properties (hres : IsHomeomorph (restrictToPositive (a := a)))
    {F : GaugeField a → ℂ} (hloc : ∃ S : Set (Link a), IsLinkSet S ∧ S.Finite ∧ DependsOnlyOn S F) :
    DependsOnlyOn (observableSupport F) F ∧ IsLinkSet (observableSupport F) ∧ (observableSupport F).Finite ∧
      ∀ S : Set (Link a), IsLinkSet S → S.Finite → DependsOnlyOn S F → observableSupport F ⊆ S := by
  obtain ⟨M, hM, hmin⟩ := exists_minimalFor_of_wellFoundedLT _ Set.ncard hloc
  have hleast (S : Set (Link a)) (hS : IsLinkSet S) (hSf : S.Finite) (hSd : DependsOnlyOn S F) : M ⊆ S := by
    have hinter : IsLinkSet (M ∩ S) ∧ (M ∩ S).Finite ∧ DependsOnlyOn (M ∩ S) F :=
      ⟨inter_subset_left.trans hM.1, hM.2.1.inter_of_left _, dependsOnlyOn_inter hres hM.1 hS hM.2.2 hSd⟩
    have hle : M.ncard ≤ (M ∩ S).ncard := hmin hinter (ncard_le_ncard inter_subset_left hM.2.1)
    exact inter_eq_left.mp (eq_of_subset_of_ncard_le inter_subset_left hle hM.2.1)
  rw [(show observableSupport F = M from Subset.antisymm (sInter_subset_of_mem hM)
      (subset_sInter fun S hS => hleast S hS.1 hS.2.1 hS.2.2))]
  exact ⟨hM.2.2, hM.1, hM.2.1, hleast⟩
end LocalFunctions
open LocalFunctions in
theorem localFunctionProperties_of {a : ℝ} (ha : 0 < a) (hfields : GaugeFieldsAreLinkFamilies ha)
    (hM : MeasurableIffDependsOnly a) : LocalFunctionProperties a := by
  have hres := hfields.1; have hd := dense_local hres hM
  unfold LocalFunctionProperties
  refine ⟨fun F hF G hG => ⟨binary_mem hF hG continuous_add, binary_mem hF hG continuous_mul⟩,
    fun c F hF => binary_mem (const_mem c) hF continuous_mul,
    const_mem, fun F hF => binary_mem hF hF (Complex.continuous_conj.comp continuous_fst),
    fun f ε hε => ?_, fun μ ν _ _ hint => ?_, fun F S T _ _ hS hT dS dT => dependsOnlyOn_inter hres hS hT dS dT,
    fun F hO hL => observableSupport_properties hres ((hM.2.2.2 F hO).1 hL)⟩
  · obtain ⟨G, hG, hdist⟩ := Metric.mem_closure_iff.mp (hd f) ε hε
    refine ⟨G, hG, fun U => ?_⟩; simpa [dist_eq_norm] using (ContinuousMap.dist_lt_iff hε).mp hdist U
  · refine GaugeField.measure_ext fun f hf => ?_
    exact Set.EqOn.closure (s := localMaps a) (fun F hF => hint F hF)
      (NormalFamilies.continuousExpectation μ).continuous
      (NormalFamilies.continuousExpectation ν).continuous (hd ⟨f, hf⟩)

open YangMills.Construction.Matrices
namespace GaugeTransformFacts
variable {a : ℝ}
theorem act_apply (g : GaugeTransform a) (U : GaugeField a) (ℓ : Link a) :
    g.act U ℓ = g.toFun ℓ.initial * U ℓ * (g.toFun ℓ.terminal)⁻¹ := rfl
theorem continuous_act (g : GaugeTransform a) : Continuous g.act := continuous_induced_rng.2
    (continuous_pi fun ℓ => (continuous_const.mul (GaugeField.continuous_link ℓ)).mul continuous_const)
theorem faceEnergy_act (g : GaugeTransform a) (U : GaugeField a)
    (p : ElementaryPlaquette a) : faceEnergy (g.act U) p = faceEnergy U p := by
  let h := g.toFun p.corner
  have he : faceHolonomy (g.act U) p = h * faceHolonomy U p * h⁻¹ := by
    simp only [h, faceHolonomy, act_apply, Link.forwardFrom]
    rw [congrArg g.toFun (add_right_comm p.corner (axisStep a p.lowAxis) (axisStep a p.highAxis))]; group
  have ht := Matrix.trace_mul_comm ((h * faceHolonomy U p : ComplexMatrix2.specialUnitary) : ComplexMatrix2)
    ((h⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2)
  change ComplexMatrix2.fullTrace ((h * faceHolonomy U p * h⁻¹ : ComplexMatrix2.specialUnitary) : ComplexMatrix2) =
    ComplexMatrix2.fullTrace ((h⁻¹ * (h * faceHolonomy U p) : ComplexMatrix2.specialUnitary) : ComplexMatrix2) at ht
  rw [inv_mul_cancel_left] at ht; rw [faceEnergy, faceEnergy, he, ht]
end GaugeTransformFacts
open GaugeTransformFacts in
theorem gaugeTransformProperties_holds (a : ℝ) : GaugeTransformProperties a := by
  exact fun g => ⟨faceEnergy_act g, fun _ hF => hF.comp_measurable (continuous_act g).measurable⟩
end YangMills.Construction.InfiniteLattice
