import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
import YangMills.Gibbs.Fields.StatesFunctionsAndTheWeakTopologyOfOneLattice
import YangMills.Gibbs.Fields.LocalGibbsEquations
import YangMills.Gibbs.Fields.TwoWaysOfNamingALatticeMirror
import YangMills.Gibbs.Fields.LimitsAndPeriodicStates
import YangMills.Gibbs.Fields.BoxRepresentsTheTorusAndItsThinBoundaryLayerProof
open scoped ComplexOrder NNReal Matrix

namespace YangMills.Construction
open MeasureTheory GibbsAtFixedSpacing NormalFamilies LatticeConventions
open scoped ComplexConjugate Matrix
namespace InfiniteLattice
def BasicStructure.StateFacts (a : ℝ) : Prop := (∀ ν ν' : Measure (GaugeField a), IsLatticeState ν → IsLatticeState ν' →
    (∀ F ∈ continuousLocalFunctions a, stateEval ν F = stateEval ν' F) → ν = ν') ∧
  CompactSpace (ProbabilityMeasure (GaugeField a)) ∧
  (∀ (ν : Measure (GaugeField a)) (r : LatticeSymmetry a), IsLatticeState ν → (IsSymmetricUnder ν r ↔
      ∀ F ∈ continuousFns a, stateEval ν (r.actOn F) = stateEval ν F)) ∧
  ∀ ν : Measure (GaugeField a), IsLatticeState ν → ∀ r s : LatticeSymmetry a,
    IsSymmetricUnder ν r → IsSymmetricUnder ν s → IsSymmetricUnder ν (r.comp s)
def WeakCompactnessAndSymmetryOfStates : Prop := ∀ a : ℝ, 0 < a → BasicStructure.StateFacts a

namespace BasicStructure
def SymmetryActionFacts (a : ℝ) : Prop := ∀ r : LatticeSymmetry a, (∀ (S : Set AmbientSpace)
    (F : GaugeField a → ℂ), F ∈ regionObservables a S → r.actOn F ∈ regionObservables a (r.imageSet S)) ∧
    (∀ F ∈ InfiniteLattice.continuousLocalFunctions a, r.actOn F ∈ InfiniteLattice.continuousLocalFunctions a)
def SigmaAlgebraFacts (a : ℝ) : Prop := ∀ (S : Set AmbientSpace) (F : GaugeField a → ℂ), IsRegionMeasurable S F →
    Measurable[linkSigma (positiveLinksWithin a S)] F ∧ DependsOnlyOn (positiveLinksWithin a S) F
def SupportFacts (a : ℝ) : Prop :=
  (∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsLocalObservable F → (observableSupport F).Finite ∧
    DependsOnlyOn (observableSupport F) F ∧ ∀ M : Set (Link a), IsLinkSet M → DependsOnlyOn M F →
      observableSupport F ⊆ M) ∧
  ∀ F ∈ InfiniteLattice.continuousLocalFunctions a, ∀ v : LatticePoint a,
    (shift v).actOn F ∈ InfiniteLattice.continuousLocalFunctions a ∧
    observableSupport ((shift v).actOn F) ⊆ shiftLinks (observableSupport F) v
structure Facts {a : ℝ} (ha : 0 < a) (β : ℝ) : Prop where
  localFunctions : LocalFunctionProperties a
  action : SymmetryActionFacts a
  states : StateFacts a
  sigma : SigmaAlgebraFacts a
  support : SupportFacts a
  specification : SpecificationProperties ha β
  periodic : periodicGibbsClass ha β = {μ | IsPeriodicGibbs β μ}
  invariant : subgroupInvariantGibbsClass ha β ⊤ = {μ | IsGibbs β μ ∧ IsShiftInvariant μ}
  mirrors : LatticeMirrorNaming.DescriptionsAgree a
def Statement : Prop := (∀ (a : ℝ) (ha : 0 < a) (β : ℝ), 0 < β → Facts ha β) ∧ PeriodLatticeProperties
end BasicStructure
def UnitMeshReflectionPositivity.Statement : Prop := ∀ β : ℝ, 0 < β →
    ∀ ν : Measure (GaugeField 1), ν ∈ periodicGibbsClass one_pos β → (∀ P : NormalLevelPair 1,
        (∀ F : GaugeField 1 → ℂ, IsBoundedObservable F → stateEval ν (P.reflectObservable F) = stateEval ν F) ∧
        ∀ F : GaugeField 1 → ℂ,
          (F ∈ halfSpaceObservables 1 P.normal P.level 1 ∨ F ∈ halfSpaceObservables 1 P.normal P.level (-1)) →
          0 ≤ stateEval ν (P.conjReflectObservable F * F)) ∧
      IsShiftInvariant ν

namespace PeriodicGibbsFoldAndCompactness
def SinglePeriodGroup (β : ℝ) : Prop := periodicGibbsClass one_pos β ⊆
    subgroupInvariantGibbsClass one_pos β (evenLattice.addSubgroupOf (latticeSubgroup 1))
end PeriodicGibbsFoldAndCompactness

namespace MirrorDomination
noncomputable abbrev gibbsClassOf (β : ℝ) (Q : AddSubgroup AmbientSpace) : Set (Measure (GaugeField 1)) :=
  subgroupInvariantGibbsClass one_pos β (Q.addSubgroupOf (latticeSubgroup 1))
end MirrorDomination
def FoldedComparison : Prop := ∀ β : ℝ, 0 < β → ∀ (P : NormalLevelPair 1) (ν : Measure (GaugeField 1)),
    ν ∈ MirrorDomination.gibbsClassOf β evenLattice → IsSymmetricUnder ν P.reflectSymmetry → ∃ ρ ∈ gibbsClass one_pos β,
        (∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1, 0 ≤ stateEval ρ (P.conjReflectObservable F * F)) ∧
        ∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1, stateEval ν F = stateEval ρ F
def FoldedComparisonFull : Prop := ∀ β : ℝ, 0 < β → PeriodicGibbsFoldAndCompactness.SinglePeriodGroup β →
    ∀ (P : NormalLevelPair 1) (ν : Measure (GaugeField 1)),
      ν ∈ MirrorDomination.gibbsClassOf β evenLattice → IsSymmetricUnder ν P.reflectSymmetry →
        ∀ F ∈ halfSpaceContinuousLocal 1 P.normal P.level 1, 0 ≤ stateEval ν (P.conjReflectObservable F * F)
end InfiniteLattice
end YangMills.Construction

namespace YangMills.Construction
open MeasureTheory NormalFamilies GibbsAtFixedSpacing
namespace InfiniteLattice.UnitMeshReflectionPositivity
theorem latticeSymmetry_ext_toFun {r r' : LatticeSymmetry 1} (h : r.toFun = r'.toFun) : r = r' :=
  _root_.YangMills.Construction.ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext (a := (1 : ℝ)) h
theorem mem_of_coordinate_steps {R : AddSubgroup (LatticePoint 1)} {c : ℝ}
    (h : ∀ μ : Fin 4, ∃ w : LatticePoint 1, (w : AmbientSpace) = c • PeriodicLattice.coordVec μ ∧ w ∈ R)
    (x : LatticePoint 1) (hx : (x : AmbientSpace) ∈ latticeSubgroup c) : x ∈ R := by
  choose w hw hmem using h
  obtain ⟨n, hn⟩ := hx
  suffices hx' : x = ∑ μ, n μ • w μ from hx'.symm ▸ sum_mem fun μ _ => zsmul_mem (hmem μ) _
  apply Subtype.ext; funext κ; rw [hn κ, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  simp [hw, PeriodicLattice.coordVec, Pi.single_apply]
theorem shift_invariant_of_reflections (hT : NormalFamilies.ReflectionPairShift.ReflectionPairsGiveShift)
    {ν : Measure (GaugeField 1)} (hmul : ∀ r s : LatticeSymmetry 1,
      IsSymmetricUnder ν r → IsSymmetricUnder ν s → IsSymmetricUnder ν (r.comp s))
    (hrefl : ∀ P : NormalLevelPair 1, IsSymmetricUnder ν P.reflectSymmetry) : IsShiftInvariant ν := by
  have hstep (μ) : axisStep 1 μ ∈ periodSubgroup ν := by
    obtain ⟨P, P', -, -, -, -, -, hcomp, -⟩ := hT μ
    have heq : P'.reflectSymmetry.comp P.reflectSymmetry = shift (axisStep 1 μ) := latticeSymmetry_ext_toFun hcomp
    change IsSymmetricUnder ν (shift (axisStep 1 μ)); exact heq ▸ hmul _ _ (hrefl P') (hrefl P)
  exact fun v => mem_of_coordinate_steps (R := periodSubgroup ν)
    (fun μ => ⟨axisStep 1 μ, by rw [one_smul]; rfl, hstep μ⟩) v v.2
end InfiniteLattice.UnitMeshReflectionPositivity

namespace InfiniteLattice.PeriodicGibbsFoldAndCompactness
open Filter BasicStructure
variable {a : ℝ}
theorem stateEval_add_smul {G : GaugeField a → ℂ} (hG : IsBoundedObservable G)
    (ρ₁ ρ₂ : Measure (GaugeField a)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (s t : ℝ≥0) :
    stateEval (s • ρ₁ + t • ρ₂) G = ((s : ℝ) : ℂ) * stateEval ρ₁ G + ((t : ℝ) : ℂ) * stateEval ρ₂ G := by
  simp only [stateEval]
  rw [integral_add_measure (hG.integrable _) (hG.integrable _), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, Complex.real_smul, Complex.real_smul]
theorem convex_gibbsClass {ha : 0 < a} {β : ℝ} (hBound : ∀ (W : LinkWindow a) (F : GaugeField a → ℂ),
    IsBoundedObservable F → IsBoundedObservable (W.conditionalExpectation ha β F)) :
    Convex ℝ≥0 (gibbsClass ha β) := by
  intro μ hμ μ' hμ' s t _ _ hst; obtain ⟨h₁, h₂⟩ := hμ; obtain ⟨h₁', h₂'⟩ := hμ'
  refine ⟨⟨?_⟩, fun W F hF => ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ]
    simp [ENNReal.smul_def, ← ENNReal.coe_add, hst]
  · change stateEval (s • μ + t • μ') (W.conditionalExpectation ha β F) = stateEval (s • μ + t • μ') F
    rw [stateEval_add_smul (hBound W F hF.1),stateEval_add_smul hF.1]; simp only [stateEval,h₂ W F hF,h₂' W F hF]
theorem continuous_integral_weakTopology {𝕜 : Type} [RCLike 𝕜] (F : GaugeField a → 𝕜) (hF : Continuous F) :
    Continuous (fun μ : ProbabilityMeasure (GaugeField a) => ∫ U, F U ∂(μ : Measure (GaugeField a))) := by
  exact WeakIntegralConvergence.continuous_probability_integral
    (BoundedContinuousFunction.mkOfCompact (⟨F,hF⟩ : C(GaugeField a,𝕜)))
end InfiniteLattice.PeriodicGibbsFoldAndCompactness

namespace InfiniteLattice.MirrorDomination
open Filter
theorem intCast_two_mul_smul_firstNonzeroBasisVec_mem (n : AmbientSpace) (k : ℤ) :
    ((2 * k : ℤ) : ℝ) • firstNonzeroBasisVec n ∈ evenLattice := by
  rw [Int.cast_mul, Int.cast_ofNat]; exact two_mul_smul_mem_evenLattice k (axisStep 1 (firstNonzeroIndex n)).2
end InfiniteLattice.MirrorDomination
end YangMills.Construction

namespace YangMills.Construction.NormalFamilies.PeriodLatticeProof
open InfiniteLattice
theorem periodLatticeProperties_holds : PeriodLatticeProperties :=
  fun L => sup_le inf_le_left (AddSubgroup.zmultiples_le.mpr L.two_mul_spacing_smul_dualVector_mem)
end YangMills.Construction.NormalFamilies.PeriodLatticeProof
