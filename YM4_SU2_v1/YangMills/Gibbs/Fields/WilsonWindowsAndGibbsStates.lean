import YangMills.Gibbs.Fields.GaugeFieldsAndStates
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
open scoped ENNReal ComplexConjugate

namespace YangMills.Construction.InfiniteLattice
variable {a : ℝ}
abbrev GaugeFieldAtScale (L K : ℕ) : Type := GaugeField (PeriodicLattice.meshSize L (K : ℤ))
theorem Link.opposite_opposite (b : Link a) : b.opposite.opposite = b := rfl
def positiveLinkSet (a : ℝ) : Set (Link a) := {b | ∃ (x : LatticePoint a) (κ : Fin 4), b = Link.forwardFrom x κ}
theorem mem_positiveLinks_iff {b : Link a} : b ∈ positiveLinkSet a ↔ b.IsPositivelyOriented := by
  refine ⟨?_, fun ⟨κ, h⟩ => ?_⟩
  · rintro ⟨x, κ, rfl⟩; exact ⟨κ, by simp [Link.forwardFrom]⟩
  · exact ⟨b.initial, κ, Link.ext rfl (eq_add_of_sub_eq' h)⟩
theorem mem_positiveLinks_or_opposite_mem (b : Link a) : b ∈ positiveLinkSet a ∨ b.opposite ∈ positiveLinkSet a := by
  simp only [mem_positiveLinks_iff]; by_cases h : b.IsPositivelyOriented
  exacts [Or.inl h, Or.inr (Link.opposite_positive_of_not h)]
theorem opposite_notMem_positiveLinks (ha : 0 < a) {b : Link a}
    (hb : b ∈ positiveLinkSet a) : b.opposite ∉ positiveLinkSet a := by
  rw [mem_positiveLinks_iff] at hb ⊢; exact Link.opposite_not_positive_of_ne_zero ha.ne' hb
abbrev LinkVariables (ι : Type) : Type := ι → Matrices.ComplexMatrix2.specialUnitary
def LinkVariables.haarMeasure (ι : Type) [Countable ι] : Measure (LinkVariables ι) := Matrices.ComplexMatrix2.haarPi ι
instance LinkVariables.prob_haarMeasure (ι : Type) [Countable ι] : IsProbabilityMeasure (LinkVariables.haarMeasure ι) :=
  Matrices.ComplexMatrix2.probPi ι
def restrictField (U : GaugeField a) (S : Set (Link a)) : LinkVariables S := fun b => U b
def trivialField (a : ℝ) : GaugeField a := ⟨fun _ => 1, fun _ => by simp⟩
open Classical in
theorem continuous_linkReplacement {X : Type*} [TopologicalSpace X] {S : Set (Link a)}
    {V : X → LinkVariables S} {U : X → GaugeField a} (hV : Continuous V) (hU : Continuous U) :
    Continuous fun x => fun b : Link a =>
      if hb : b ∈ S then V x ⟨b, hb⟩
      else if hr : b.opposite ∈ S then (V x ⟨b.opposite, hr⟩)⁻¹ else U x b := continuous_pi fun b => by
  by_cases hb : b ∈ S
  · simp only [dif_pos hb]; exact (continuous_apply _).comp hV
  by_cases hr : b.opposite ∈ S
  · simp only [dif_neg hb, dif_pos hr]; exact ((continuous_apply _).comp hV).inv
  simpa only [dif_neg hb, dif_neg hr] using! (continuous_apply b).comp (continuous_subtype_val.comp hU)
open Classical in
theorem linkReplacement_opposite {S : Set (Link a)} (hS : ∀ e ∈ S, e.opposite ∉ S)
    (V : LinkVariables S) (U : GaugeField a) :
    let f := fun e : Link a => if he : e ∈ S then V ⟨e, he⟩
      else if ho : e.opposite ∈ S then (V ⟨e.opposite, ho⟩)⁻¹ else U e
    ∀ e : Link a, f e.opposite = (f e)⁻¹ := by
  intro f e; by_cases he : e ∈ S
  · have ho : e.opposite.opposite ∈ S := he
    simp only [f, dif_pos he, dif_neg (hS e he), dif_pos ho]; rfl
  have hoo : e.opposite.opposite ∉ S := he
  by_cases ho : e.opposite ∈ S <;> simp [f, he, ho, hoo, U.2]
def gluedField (ha : 0 < a) {S : Set (Link a)} (hS : S ⊆ positiveLinkSet a)
    (V : LinkVariables S) (ω : GaugeField a) : GaugeField a :=
  open Classical in
  ⟨fun b => if h : b ∈ S then V ⟨b, h⟩ else
      if h' : b.opposite ∈ S then (V ⟨b.opposite, h'⟩)⁻¹ else ω b,
    linkReplacement_opposite (S := S) (fun _ h h' => opposite_notMem_positiveLinks ha (hS h) (hS h')) V ω⟩
theorem continuous_fillLinks (ha : 0 < a) {S : Set (Link a)} (hS : S ⊆ positiveLinkSet a) :
    Continuous fun V => gluedField ha hS V (trivialField a) := Continuous.subtype_mk
    (continuous_linkReplacement (S := S) (U := fun _ => trivialField a) continuous_id continuous_const) _
theorem gluedField_apply_of_mem (ha : 0 < a) {S : Set (Link a)} (hS : S ⊆ positiveLinkSet a)
    (V : LinkVariables S) (ω : GaugeField a) (b : S) : gluedField ha hS V ω b = V b := dif_pos b.2
theorem gluedField_apply_of_notMem (ha : 0 < a) {S : Set (Link a)} (hS : S ⊆ positiveLinkSet a) (V : LinkVariables S)
    (ω : GaugeField a) {b : Link a} (hb : b ∈ positiveLinkSet a \ S) : gluedField ha hS V ω b = ω b := by
  have h' : b.opposite ∉ S := fun h' => opposite_notMem_positiveLinks ha hb.1 (hS h')
  classical
  exact (dite_eq_right hb.2).trans (dite_eq_right h')
theorem eq_gluedField (ha : 0 < a) {S : Set (Link a)}
    (hS : S ⊆ positiveLinkSet a) (V : LinkVariables S) (ω U : GaugeField a)
    (h₁ : ∀ b : S, U b = V b) (h₂ : ∀ b ∈ positiveLinkSet a \ S, U b = ω b) :
    U = gluedField ha hS V ω := GaugeField.ext_of_positive fun b hb => by
  by_cases h : b ∈ S
  · exact (h₁ ⟨b, h⟩).trans (gluedField_apply_of_mem ha hS V ω ⟨b, h⟩).symm
  · have hout : b ∈ positiveLinkSet a \ S := ⟨mem_positiveLinks_iff.mpr hb, h⟩
    exact (h₂ b hout).trans (gluedField_apply_of_notMem ha hS V ω hout).symm
def DependsOnlyOnLinks {E : Type*} (S : Set (Link a)) (F : GaugeField a → E) : Prop :=
  ∀ U U' : GaugeField a, restrictField U S = restrictField U' S → F U = F U'
def DependsOnCoords {ι : Type} {E : Type*} (I : Set ι) (Φ : LinkVariables ι → E) : Prop :=
  ∀ V V' : LinkVariables ι, (∀ b ∈ I, V b = V' b) → Φ V = Φ V'
def positiveLinksWithin (a : ℝ) (S : Set AmbientSpace) : Set (Link a) := positiveLinkSet a ∩ linksWithin S

structure LinkWindow (a : ℝ) where
  links : Finset (Link a)
  isPositive : ∀ b ∈ links, b.IsPositivelyOriented
namespace LinkWindow
variable (W : LinkWindow a)
def faces : Set (ElementaryPlaquette a) := facesTouching W.links
def windowAction (U : GaugeField a) : ℝ := ∑ᶠ p ∈ W.faces, faceEnergy U p
theorem continuous_windowAction (hf : W.faces.Finite) : Continuous W.windowAction := by
  rw [show W.windowAction = fun U : GaugeField a => ∑ p ∈ hf.toFinset, faceEnergy U p from
    funext fun U => finsum_mem_eq_finite_toFinset_sum _ hf]
  exact continuous_finsetSum _ fun p _ => continuous_faceEnergy p
abbrev Assignments : Type := W.links → Matrices.ComplexMatrix2.specialUnitary
def haarProd : Measure W.Assignments := Matrices.ComplexMatrix2.haarPi W.links
instance prob_haarProd : IsProbabilityMeasure W.haarProd := Matrices.ComplexMatrix2.probPi W.links
def glue (ha : 0 < a) (V : W.Assignments) (U : GaugeField a) : GaugeField a :=
  gluedField ha (S := W.links) (fun _ hb => mem_positiveLinks_iff.mpr (W.isPositive _ hb)) V U
end LinkWindow

def positiveLinks (a : ℝ) : Set (Link a) := {b | b.IsPositivelyOriented}
def Link.orientedRepresentative (b : Link a) : Link a :=
  open Classical in if b.IsPositivelyOriented then b else b.opposite
def restrictToPositive (U : GaugeField a) : positiveLinks a → Matrices.ComplexMatrix2.specialUnitary := fun b => U b.1
def extendFromPositive (g : positiveLinks a → Matrices.ComplexMatrix2.specialUnitary) (b : Link a) :
    Matrices.ComplexMatrix2.specialUnitary :=
  open Classical in
  if h : b ∈ positiveLinks a then g ⟨b, h⟩ else
    if h' : b.opposite ∈ positiveLinks a then (g ⟨b.opposite, h'⟩)⁻¹ else 1
def gaugeFieldOfPositive (ha : 0 < a) (g : positiveLinks a → Matrices.ComplexMatrix2.specialUnitary) : GaugeField a :=
  ⟨extendFromPositive g, linkReplacement_opposite
    (S := positiveLinks a) (fun _ h => Link.opposite_not_positive_of_ne_zero ha.ne' h) g (trivialField a)⟩
def gaugeFieldHaarMeasure (ha : 0 < a) : Measure (GaugeField a) :=
  (Matrices.ComplexMatrix2.haarPi (positiveLinks a)).map (gaugeFieldOfPositive ha)
def IsLinkSet (𝓜 : Set (Link a)) : Prop := 𝓜 ⊆ positiveLinks a
def LinksLieIn (𝓜 : Set (Link a)) (S : Set AmbientSpace) : Prop :=
  ∀ b ∈ 𝓜, (b.initial : AmbientSpace) ∈ S ∧ (b.terminal : AmbientSpace) ∈ S
def LatticeSymmetry.linkImage (s : LatticeSymmetry a) (𝓜 : Set (Link a)) : Set (Link a) :=
  (fun b => (s.linkMap b).orientedRepresentative) '' 𝓜
def shiftLinks (𝓜 : Set (Link a)) (v : LatticePoint a) : Set (Link a) := (shift v).linkImage 𝓜
def ElementaryPlaquette.linkSet (p : ElementaryPlaquette a) : Set (Link a) := {b | b ∈ p.edges}
def facesMeeting (𝓛 : Set (Link a)) : Set (ElementaryPlaquette a) := {p | ∃ b ∈ p.linkSet, b ∈ 𝓛}
namespace LinkWindow
variable (W : LinkWindow a)
def localWeight (β : ℝ) (U : GaugeField a) : ℝ :=
  Real.exp (-β * ∑ᶠ p ∈ facesMeeting (W.links : Set (Link a)), faceEnergy U p)
def conditionalExpectation (ha : 0 < a) (β : ℝ) (F : GaugeField a → ℂ) (U : GaugeField a) : ℂ :=
  (∫ V, F (W.glue ha V U) * (W.localWeight β (W.glue ha V U) : ℂ) ∂W.haarProd) /
    ((∫ V, W.localWeight β (W.glue ha V U) ∂W.haarProd : ℝ) : ℂ)
end LinkWindow

/-- The DLR equation says that resampling any finite window from its Wilson
kernel leaves the law unchanged. -/
def IsGibbs (β : ℝ) (ν : Measure (GaugeField a)) : Prop := IsProbabilityMeasure ν ∧ ∃ ha : 0 < a, ∀ (W : LinkWindow a)
    (F : GaugeField a → ℂ), IsBoundedObservable F → ∫ U, W.conditionalExpectation ha β F U ∂ν = ∫ U, F U ∂ν

def IsPeriodicGibbs (β : ℝ) (ν : Measure (GaugeField a)) : Prop := IsGibbs β ν ∧ IsPeriodicMeasure ν

def continuousLocalFunctions (a : ℝ) : Set (GaugeField a → ℂ) :=
  {F | IsBoundedObservable F ∧ IsLocalObservable F ∧ Continuous F}
theorem LatticeSymmetry.actOn_mem_continuousLocalFunctions (r : LatticeSymmetry a)
    (hr : Continuous r.toFun) {F : GaugeField a → ℂ} (hF : F ∈ continuousLocalFunctions a) : r.actOn F ∈
    continuousLocalFunctions a := ⟨hF.1.actOn r, hF.2.1.actOn r hr, hF.2.2.comp r.continuous_pullbackField⟩
def DependsOnlyOn (𝓜 : Set (Link a)) (F : GaugeField a → ℂ) : Prop :=
  ∀ U U' : GaugeField a, (∀ b ∈ 𝓜, U b = U' b) → F U = F U'
def observableSupport (F : GaugeField a → ℂ) : Set (Link a) := ⋂₀ {𝓜 | IsLinkSet 𝓜 ∧ 𝓜.Finite ∧ DependsOnlyOn 𝓜 F}
structure GaugeTransform (a : ℝ) where
  toFun : LatticePoint a → Matrices.ComplexMatrix2.specialUnitary
  finite_ne_one : {x | toFun x ≠ 1}.Finite
namespace GaugeTransform
def act (h : GaugeTransform a) (U : GaugeField a) : GaugeField a :=
  ⟨fun b => h.toFun b.initial * U b * (h.toFun b.terminal)⁻¹, fun b => by
    change h.toFun b.terminal * U b.opposite * (h.toFun b.initial)⁻¹ =
      (h.toFun b.initial * U b * (h.toFun b.terminal)⁻¹)⁻¹
    rw [U.2 b]
    simp only [mul_inv_rev, inv_inv, mul_assoc]⟩
def pullback {E : Type*} (h : GaugeTransform a) (F : GaugeField a → E) : GaugeField a → E := fun U => F (h.act U)
end GaugeTransform
def gibbsClass (ha : 0 < a) (β : ℝ) : Set (Measure (GaugeField a)) :=
  {ν | IsProbabilityMeasure ν ∧ ∀ W : LinkWindow a, ∀ F ∈ continuousLocalFunctions a,
    ∫ U, W.conditionalExpectation ha β F U ∂ν = ∫ U, F U ∂ν}
def subgroupInvariantGibbsClass (ha : 0 < a) (β : ℝ) (Q : AddSubgroup (LatticePoint a)) :
    Set (Measure (GaugeField a)) := {ν | ν ∈ gibbsClass ha β ∧ ∀ v ∈ Q, IsSymmetricUnder ν (shift v)}
def periodicGibbsClass (ha : 0 < a) (β : ℝ) : Set (Measure (GaugeField a)) :=
  ⋃ (Q : AddSubgroup (LatticePoint a)) (_ : Q.FiniteIndex), subgroupInvariantGibbsClass ha β Q

def IsShiftErgodic (ν : Measure (GaugeField a)) : Prop := IsProbabilityMeasure ν ∧ IsShiftInvariant ν ∧
    ∀ I : Set (GaugeField a), MeasurableSet[shiftInvariantSigma a] I → ν I = 0 ∨ ν I = 1
def extremalPhases (L K : ℕ) (β : ℝ) : Set (Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ)))) :=
  {ν | IsPeriodicGibbs β ν ∧ IsShiftInvariant ν ∧ IsShiftErgodic ν}
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice
def periodicGibbsSet (L K : ℕ) (β : ℝ) : Set (Measure (GaugeField (PeriodicLattice.meshSize L (K : ℤ)))) :=
  {ν | IsPeriodicGibbs β ν}
end YangMills.Construction.InfiniteLattice

namespace YangMills.Construction.InfiniteLattice.LinkWindow
/-- A change of link variables transports a Wilson kernel if it preserves product
Haar measure, commutes with gluing and preserves the local weight. -/
theorem conditionalExpectation_transport {a a' β : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (W : LinkWindow a) (W' : LinkWindow a') (p : GaugeField a' → GaugeField a) (e : W'.Assignments → W.Assignments)
    (he : MeasurableEmbedding e) (hm : W'.haarProd.map e = W.haarProd)
    (hg : ∀ V U, p (W'.glue ha' V U) = W.glue ha (e V) (p U))
    (hw : ∀ U, W'.localWeight β U = W.localWeight β (p U)) (F : GaugeField a → ℂ) :
    W'.conditionalExpectation ha' β (F ∘ p) = W.conditionalExpectation ha β F ∘ p := funext fun U => by
  simp only [Function.comp_apply, conditionalExpectation, hw, hg]; rw [← hm, he.integral_map, he.integral_map]
end YangMills.Construction.InfiniteLattice.LinkWindow
