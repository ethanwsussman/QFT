import YangMills.Gibbs.Fields.LatticeMotionsAndHalfSpaces
import YangMills.Gibbs.Fields.WilsonWindowsAndGibbsStates
import YangMills.Gibbs.Coordinates.ActionOnBondsAndPlaquettes
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ComplexConjugate ComplexOrder
open scoped NNReal Classical

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
def linksInside (a : ℝ) (S : Set AmbientSpace) : Set (Link a) := {b | b ∈ positiveLinks a ∧ LinksLieIn {b} S}
def GaugeFieldsAreLinkFamilies (ha : 0 < a) : Prop :=
  IsHomeomorph (restrictToPositive (a := a)) ∧ IsProbabilityMeasure (gaugeFieldHaarMeasure ha) ∧
    ∀ W : LinkWindow a, Continuous fun q : W.Assignments × GaugeField a => W.glue ha q.1 q.2
def PlaquetteProperties (a : ℝ) : Prop :=
  (∀ (p : ElementaryPlaquette a) (U : GaugeField a), faceEnergy U p ∈ Icc (0 : ℝ) 2) ∧
  (∀ (p : ElementaryPlaquette a) (U : GaugeField a) (e₀ e₁ e₂ e₃ : Link a),
    ({e₀.initial, e₁.initial, e₂.initial, e₃.initial} : Set (LatticePoint a)) = p.cornerSet →
    e₀.terminal = e₁.initial → e₁.terminal = e₂.initial → e₂.terminal = e₃.initial → e₃.terminal = e₀.initial →
    (1 / 2) * (Matrices.ComplexMatrix2.fullTrace ((U e₀ * U e₁ * U e₂ * U e₃ : Matrices.ComplexMatrix2.specialUnitary) :
        Matrices.ComplexMatrix2)).re =
      (1 / 2) * (Matrices.ComplexMatrix2.fullTrace (faceHolonomy U p : Matrices.ComplexMatrix2)).re) ∧
  (∀ (p : ElementaryPlaquette a) (e : Link a),
    e ∈ p.linkSet ↔ e.IsPositivelyOriented ∧ e.initial ∈ p.cornerSet ∧ e.terminal ∈ p.cornerSet) ∧
  (∀ (p : ElementaryPlaquette a), ∀ x ∈ p.cornerSet, ∃ e ∈ p.linkSet, x = e.initial ∨ x = e.terminal) ∧
  (∀ p : ElementaryPlaquette a,
    (fun U : GaugeField a => (faceEnergy U p : ℂ)) ∈ continuousLocalFunctions a ∧
      DependsOnlyOn p.linkSet fun U : GaugeField a => (faceEnergy U p : ℂ)) ∧
  (∀ W : LinkWindow a, (facesMeeting (W.links : Set (Link a))).Finite)
def SpecificationProperties (ha : 0 < a) (β : ℝ) : Prop := ∀ W : LinkWindow a,
    (∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsBoundedObservable (W.conditionalExpectation ha β F)) ∧
    (∀ F H : GaugeField a → ℂ,
      DependsOnlyOn {b | b.IsPositivelyOriented ∧ b ∉ W.links} H →
      W.conditionalExpectation ha β (F * H) = H * W.conditionalExpectation ha β F) ∧
    (∀ F ∈ continuousLocalFunctions a, W.conditionalExpectation ha β F ∈ continuousLocalFunctions a) ∧
    (∀ ν : Measure (GaugeField a), IsProbabilityMeasure ν →
      ∃ ν' : Measure (GaugeField a), IsProbabilityMeasure ν' ∧ ∀ F : GaugeField a → ℂ, IsBoundedObservable F →
          stateEval ν' F = stateEval ν (W.conditionalExpectation ha β F))
def LocalFunctionProperties (a : ℝ) : Prop := (∀ F ∈ continuousLocalFunctions a, ∀ H ∈ continuousLocalFunctions a,
    F + H ∈ continuousLocalFunctions a ∧ F * H ∈ continuousLocalFunctions a) ∧
  (∀ (c : ℂ), ∀ F ∈ continuousLocalFunctions a, c • F ∈ continuousLocalFunctions a) ∧
  (∀ c : ℂ, (fun _ => c) ∈ continuousLocalFunctions a) ∧ (∀ F ∈ continuousLocalFunctions a,
    (fun U => conj (F U)) ∈ continuousLocalFunctions a) ∧
  (∀ (f : C(GaugeField a, ℂ)) (ε : ℝ), 0 < ε → ∃ F ∈ continuousLocalFunctions a, ∀ U, ‖f U - F U‖ < ε) ∧
  (∀ ν ν' : Measure (GaugeField a), IsProbabilityMeasure ν → IsProbabilityMeasure ν' →
    (∀ F ∈ continuousLocalFunctions a, stateEval ν F = stateEval ν' F) → ν = ν') ∧
  (∀ (F : GaugeField a → ℂ) (L₁ L₂ : Set (Link a)), IsBoundedObservable F →
    IsLocalObservable F → IsLinkSet L₁ → IsLinkSet L₂ → DependsOnlyOn L₁ F →
    DependsOnlyOn L₂ F → DependsOnlyOn (L₁ ∩ L₂) F) ∧
  (∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsLocalObservable F → DependsOnlyOn (observableSupport F) F ∧
      IsLinkSet (observableSupport F) ∧ (observableSupport F).Finite ∧
      ∀ M : Set (Link a), IsLinkSet M → M.Finite → DependsOnlyOn M F → observableSupport F ⊆ M)
def GaugeTransformProperties (a : ℝ) : Prop := ∀ g : GaugeTransform a,
    (∀ (U : GaugeField a) (p : ElementaryPlaquette a), faceEnergy (g.act U) p = faceEnergy U p) ∧
    ∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsBoundedObservable (g.pullback F)
def PeriodicMeasuresCubicInvariance (ha : 0 < a) (β : ℝ) : Prop :=
  (∀ Q : AddSubgroup (LatticePoint a), Q.FiniteIndex → ∀ v : LatticePoint a, Q.index • v ∈ Q) ∧
  ∀ ν ∈ periodicGibbsClass ha β, ∃ k : ℕ, 1 ≤ k ∧ ∀ v : LatticePoint a, IsSymmetricUnder ν (shift (k • v))
def MeasurableIffDependsOnly (a : ℝ) : Prop :=
  (∀ (M : Set (Link a)) (F : GaugeField a → ℂ), IsLinkSet M → IsBoundedObservable F →
    (Measurable[linkSigma M] F ↔ DependsOnlyOn M F)) ∧
  (∀ S : Set AmbientSpace, (regionSigma S : MeasurableSpace (GaugeField a)) = linkSigma (linksInside a S)) ∧
  (∀ S : Set AmbientSpace, regionObservables a S =
    {F | IsBoundedObservable F ∧ DependsOnlyOn (linksInside a S) F}) ∧
  ∀ F : GaugeField a → ℂ, IsBoundedObservable F →
    (IsLocalObservable F ↔ ∃ M : Set (Link a), IsLinkSet M ∧ M.Finite ∧ DependsOnlyOn M F)
def LatticeSymmetryProperties (a : ℝ) : Prop := ∀ r : LatticeSymmetry a,
    InjOn (fun e => (r.linkMap e).orientedRepresentative) (positiveLinks a) ∧
    r.actOn '' continuousLocalFunctions a = continuousLocalFunctions a ∧
    (∀ F : GaugeField a → ℂ, IsBoundedObservable F → IsLocalObservable F →
      observableSupport (r.actOn F) ⊆ r.linkImage (observableSupport F)) ∧
    ∀ ν : Measure (GaugeField a), IsProbabilityMeasure ν → IsProbabilityMeasure (ν.map r.pullbackField) ∧
      (∀ F : GaugeField a → ℂ, IsBoundedObservable F → stateEval (ν.map r.pullbackField) F = stateEval ν (r.actOn F)) ∧
      (IsSymmetricUnder ν r ↔ ∀ F ∈ continuousLocalFunctions a, stateEval ν (r.actOn F) = stateEval ν F)

theorem Link.orientedRepresentative_isPositivelyOriented (ℓ : Link a) :
    ℓ.orientedRepresentative.IsPositivelyOriented := by
  if hpos : ℓ.IsPositivelyOriented then simp [Link.orientedRepresentative, hpos] else ?neg
  · simp only [Link.orientedRepresentative, hpos, if_false]; obtain ⟨μ, e | e⟩ := ℓ.isAdjacent
    · exact (hpos ⟨μ, e⟩).elim
    · refine ⟨μ, show ℓ.initial - ℓ.terminal = axisStep a μ from ?_⟩; rw [← neg_sub, e, neg_neg]
def LinkWindow.image (W : LinkWindow a) (r : LatticeSymmetry a) : LinkWindow a where
  links := W.links.image fun ℓ => (r.linkMap ℓ).orientedRepresentative
  isPositive ℓ hℓ := by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hℓ
    exact Link.orientedRepresentative_isPositivelyOriented _
def GibbsClassStructure : Prop := ∀ (a : ℝ) (ha : 0 < a) (β : ℝ), 0 < β →
    (∀ W : LinkWindow a, ∀ F : GaugeField a → ℂ, IsBoundedObservable F → ∀ ν ∈ gibbsClass ha β,
      ∫ U, W.conditionalExpectation ha β F U ∂ν = ∫ U, F U ∂ν) ∧
    (∀ ν ∈ gibbsClass ha β, ∀ F : GaugeField a → ℂ, IsBoundedObservable F →
      ∀ g : GaugeTransform a, ∫ U, g.pullback F U ∂ν = ∫ U, F U ∂ν) ∧
    ∀ (r : LatticeSymmetry a) (ν : Measure (GaugeField a)), ν ∈ gibbsClass ha β →
      ν.map r.pullbackField ∈ gibbsClass ha β
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
def ElementaryLatticeFacts : Prop := ∀ (a β : ℝ) (ha : 0 < a), 0 < β → GaugeFieldsAreLinkFamilies ha ∧
    PlaquetteProperties a ∧ SpecificationProperties ha β ∧ LocalFunctionProperties a ∧ GaugeTransformProperties a ∧
    PeriodicMeasuresCubicInvariance ha β ∧ MeasurableIffDependsOnly a ∧ LatticeSymmetryProperties a

def LocalFunctionPropertiesForAllSpacings : Prop := ∀ a : ℝ, 0 < a → LocalFunctionProperties a

def SpecificationPropertiesAtEveryMesh : Prop := ∀ (a β : ℝ) (ha : 0 < a), SpecificationProperties ha β

theorem periodicMeasuresCubicInvariance_holds {a β : ℝ} (ha : 0 < a) : PeriodicMeasuresCubicInvariance ha β := by
  have lagrange (Q : AddSubgroup (LatticePoint a)) : Q.FiniteIndex →
      ∀ v : LatticePoint a, Q.index • v ∈ Q := fun _ v => Q.nsmul_index_mem v
  refine ⟨lagrange, fun ν hν => ?_⟩
  simp only [periodicGibbsClass, Set.mem_iUnion] at hν; obtain ⟨Q, hQ, hν⟩ := hν
  exact ⟨Q.index, Nat.one_le_iff_ne_zero.mpr hQ.index_ne_zero, fun v => hν.2 _ (lagrange Q hQ v)⟩
end YangMills.Construction.InfiniteLattice
