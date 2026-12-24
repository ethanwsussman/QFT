import YangMills.Gibbs.Fields.FactsOfTheBondsConfigurationsAndMotionsAtOneSpacing
import YangMills.Gibbs.Fields.FactsOfTheSpecificationAtEverySpacingProof
import YangMills.Gibbs.Fields.PlaquetteSymmetries
import YangMills.Gibbs.Fields.PeriodicExtensionOfTheWilsonMeasureIsInvariantUnderMotionsKeepingThePeriodsProof
import YangMills.Gibbs.Fields.SpaceOfConfigurationsAndLatticeIsometries
import YangMills.Lattice.GaugeGroup.FiniteProductOfSpecialUnitary
import YangMills.Gibbs.Reflection.SpaceOfConfigurationsAndPlaquetteEnergiesAtOneCutoff
open MeasureTheory Set
namespace YangMills.Construction.InfiniteLattice.GaugeFieldLinkFamilies
theorem linkFamilies_holds {a : ℝ} (ha : 0 < a) : GaugeFieldsAreLinkFamilies ha := by
  refine ⟨?_, ?_, fun W => Continuous.subtype_mk
    (continuous_linkReplacement (S := (W.links : Set (Link a))) continuous_fst continuous_snd) _⟩
  · change IsHomeomorph fun U : GaugeField a => restrictField U (positiveLinks a)
    rw [show positiveLinks a = positiveLinkSet a from Set.ext fun _ => mem_positiveLinks_iff.symm]
    exact (WilsonOperator.gaugeFieldHomeomorph ha).isHomeomorph
  · unfold gaugeFieldHaarMeasure Matrices.ComplexMatrix2.haarPi; infer_instance
end YangMills.Construction.InfiniteLattice.GaugeFieldLinkFamilies

open scoped NNReal Topology Classical
open MeasureTheory Set Filter
noncomputable section
namespace YangMills.Construction.InfiniteLattice.GibbsClassProof
variable {a : ℝ}
theorem integral_conditionalExpectation {ha : 0 < a} {β : ℝ} (hspec : SpecificationProperties ha β)
    (hloc : LocalFunctionProperties a) {ν : Measure (GaugeField a)}
    (hν : ν ∈ gibbsClass ha β) (W : LinkWindow a) {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) :
    ∫ U, W.conditionalExpectation ha β F U ∂ν = ∫ U, F U ∂ν := by
  obtain ⟨-, -, -, hlast⟩ := hspec W
  obtain ⟨μ', hprob, hint⟩ := hlast ν hν.1
  have hsep := hloc.2.2.2.2.2.1 μ' ν hprob hν.1 fun G hG => (hint G hG.1).trans (hν.2 W G hG)
  subst hsep; exact (hint F hF).symm
theorem glue_apply_of_mem (W : LinkWindow a) (ha : 0 < a) (V : W.Assignments) (U : GaugeField a)
    {b : Link a} (hb : b ∈ W.links) : W.glue ha V U b = V ⟨b, hb⟩ := dite_eq_left hb
theorem glue_apply_of_not_mem (W : LinkWindow a) (ha : 0 < a) (V : W.Assignments)
    (U : GaugeField a) {b : Link a} (hp : b.IsPositivelyOriented) (hb : b ∉ W.links) : W.glue ha V U b = U b :=
  gluedField_apply_of_notMem ha (GibbsEquivalences.links_subset_positiveLinks W) V U ⟨mem_positiveLinks_iff.mpr hp, hb⟩
def supportWindow (h : GaugeTransform a) : LinkWindow a where
  links := (h.finite_ne_one.toFinset ×ˢ (Finset.univ : Finset (Fin 4))).image (fun q => Link.forwardFrom q.1 q.2) ∪
    (h.finite_ne_one.toFinset ×ˢ (Finset.univ : Finset (Fin 4))).image
      (fun q => Link.forwardFrom (q.1 - axisStep a q.2) q.2)
  isPositive b hb := by
    rcases Finset.mem_union.mp hb with hb | hb <;>
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb; exact ⟨q.2, by simp [Link.forwardFrom]⟩
theorem toFun_eq_one_of_not_mem_supportWindow (h : GaugeTransform a) {b : Link a} (hp : b.IsPositivelyOriented)
    (hb : b ∉ (supportWindow h).links) : h.toFun b.initial = 1 ∧ h.toFun b.terminal = 1 := by
  obtain ⟨x, μ, rfl⟩ := mem_positiveLinks_iff.mpr hp
  constructor
  · by_contra hne
    exact hb (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, μ), by simpa [Link.forwardFrom] using hne, rfl⟩))
  · by_contra hne
    exact hb (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x + axisStep a μ, μ), by simpa [Link.forwardFrom] using hne, by simp⟩))
section Gauge
variable {ha : 0 < a} {β : ℝ}
theorem act_glue (W : LinkWindow a) (ha : 0 < a) (h : GaugeTransform a)
    (hW : ∀ b : Link a, b.IsPositivelyOriented → b ∉ W.links → h.toFun b.initial = 1 ∧ h.toFun b.terminal = 1)
    (V : W.Assignments) (U : GaugeField a) : h.act (W.glue ha V U) = W.glue ha
      ((fun b : W.links => h.toFun b.1.initial) * V * fun b : W.links => (h.toFun b.1.terminal)⁻¹) U := by
  refine PeriodicGibbsInvariance.gaugeField_ext fun b hb => ?_
  change h.toFun b.initial * W.glue ha V U b * (h.toFun b.terminal)⁻¹ = _
  by_cases hbW : b ∈ W.links
  · rw [glue_apply_of_mem _ _ _ _ hbW, glue_apply_of_mem _ _ _ _ hbW]; rfl
  · obtain ⟨h₁, h₂⟩ := hW b hb hbW
    rw [glue_apply_of_not_mem _ _ _ _ hb hbW, glue_apply_of_not_mem _ _ _ _ hb hbW, h₁, h₂]; simp
theorem integral_mul_mul_haarPi (S : Type) [Finite S] (f : (S → Matrices.ComplexMatrix2.specialUnitary) → ℂ)
    (l r : S → Matrices.ComplexMatrix2.specialUnitary) :
    ∫ V, f (l * V * r) ∂Matrices.ComplexMatrix2.haarPi S = ∫ V, f V ∂Matrices.ComplexMatrix2.haarPi S := by
  have := Matrices.ComplexMatrix2.pi_haar S
  have := Matrices.ComplexMatrix2.haarPi_isMulRightInvariant S
  exact (integral_mul_left_eq_self (μ := Matrices.ComplexMatrix2.haarPi S) (fun V => f (V * r)) l).trans
    (integral_mul_right_eq_self (μ := Matrices.ComplexMatrix2.haarPi S) f r)
theorem integral_pullback (hspec : SpecificationProperties ha β) (hloc : LocalFunctionProperties a)
    (hgauge : GaugeTransformProperties a) {ν : Measure (GaugeField a)} (hν : ν ∈ gibbsClass ha β) {F : GaugeField a →
    ℂ} (hF : IsBoundedObservable F) (h : GaugeTransform a) : ∫ U, h.pullback F U ∂ν = ∫ U, F U ∂ν := by
  let W := supportWindow h
  rw [← integral_conditionalExpectation hspec hloc hν W ((hgauge h).2 F hF),
    ← integral_conditionalExpectation hspec hloc hν W hF]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  unfold LinkWindow.conditionalExpectation; congr 1
  refine Eq.trans ?_ (integral_mul_mul_haarPi W.links
    (fun V => F (W.glue ha V U) * (W.localWeight β (W.glue ha V U) : ℂ))
    (fun b : W.links => h.toFun b.1.initial) (fun b : W.links => (h.toFun b.1.terminal)⁻¹))
  refine integral_congr_ae (ae_of_all _ fun V => ?_); change F (h.act (W.glue ha V U)) * _ = _
  have hw (X : GaugeField a) : W.localWeight β (h.act X) = W.localWeight β X := by
    simp only [LinkWindow.localWeight, (hgauge h).1]
  rw [← hw (W.glue ha V U), act_glue W ha h (fun _ => toFun_eq_one_of_not_mem_supportWindow h) V U]
end Gauge
section Covariance
variable (r : LatticeSymmetry a)
def linkOrientationSign (c : Link a) : ℤˣ := if c.IsPositivelyOriented then 1 else -1
theorem apply_eq_zpow_orientedRepresentative (X : GaugeField a) (c : Link a) :
    X c = X c.orientedRepresentative ^ ((linkOrientationSign c : ℤˣ) : ℤ) := by
  by_cases h : c.IsPositivelyOriented <;>
    simp [linkOrientationSign, Link.orientedRepresentative, h, X.2 c]
theorem orientedRepresentative_endpoints_mem_iff (c : Link a) (S : Set (LatticePoint a)) :
    (c.orientedRepresentative.initial ∈ S ∧ c.orientedRepresentative.terminal ∈ S) ↔
      (c.initial ∈ S ∧ c.terminal ∈ S) := by
  by_cases h : c.IsPositivelyOriented <;> simp [Link.orientedRepresentative, h, Link.opposite, and_comm]
variable {r}
def imageLinkEquiv (hinj : InjOn (fun b => (r.linkMap b).orientedRepresentative) (positiveLinks a))
    (W : LinkWindow a) : W.links ≃ (W.image r).links := (Equiv.Set.imageOfInjOn _ (W.links : Set (Link a))
    (hinj.mono fun b hb => W.isPositive b hb)).trans (Equiv.subtypeEquivRight fun _ => Finset.mem_image.symm)
def transportAssignments (hinj : InjOn (fun b => (r.linkMap b).orientedRepresentative) (positiveLinks a))
    (W : LinkWindow a) : (W.image r).Assignments → W.Assignments := ReflectionPositivity.CutoffMirrors.relabelInvert
    (imageLinkEquiv hinj W) fun b => linkOrientationSign (r.linkMap b.1)
theorem pullbackField_glue (ha : 0 < a) (hinj : InjOn (fun b => (r.linkMap b).orientedRepresentative) (positiveLinks a))
    (W : LinkWindow a) (V : (W.image r).Assignments) (U : GaugeField a) :
    r.pullbackField ((W.image r).glue ha V U) = W.glue ha (transportAssignments hinj W V) (r.pullbackField U) := by
  refine PeriodicGibbsInvariance.gaugeField_ext fun b hb => ?_
  change ((W.image r).glue ha V U) (r.linkMap b) = _
  rw [apply_eq_zpow_orientedRepresentative _ (r.linkMap b)]
  by_cases hbW : b ∈ W.links
  · have hm : (r.linkMap b).orientedRepresentative ∈ (W.image r).links := Finset.mem_image_of_mem _ hbW
    rw [glue_apply_of_mem _ _ _ _ hm, glue_apply_of_mem _ _ _ _ hbW]; rfl
  · have hm : (r.linkMap b).orientedRepresentative ∉ (W.image r).links := fun h => by
      obtain ⟨c, hc, e⟩ := Finset.mem_image.mp h; exact hbW ((hinj (W.isPositive c hc) hb e : c = b) ▸ hc)
    rw [glue_apply_of_not_mem _ _ _ _ (Link.orientedRepresentative_isPositivelyOriented _) hm,
      glue_apply_of_not_mem _ _ _ _ hb hbW]
    exact (apply_eq_zpow_orientedRepresentative U (r.linkMap b)).symm
end Covariance
theorem gibbsClassStructure
    (hR : ReflectionPositivity.CutoffMirrors.FieldSpaceAndFaceEnergies.Statement) (hE : ElementaryLatticeFacts)
    (hS : FieldSpace.SymmetryProperties) : GibbsClassStructure := fun a ha β hβ => by
  obtain ⟨-, hpl, hspec, hloc, hgauge, -, -, hsym⟩ := hE a β ha hβ
  refine ⟨fun W _ hF _ hν => integral_conditionalExpectation hspec hloc hν W hF,
    fun _ hν _ hF => integral_pullback hspec hloc hgauge hν hF, fun r ν hν => ?_⟩
  obtain ⟨-, hpt, -, hplaq⟩ := hS a ha; obtain ⟨hcor, hbij⟩ := hplaq r
  obtain ⟨-, -, hlinks, -, -, -⟩ := hpl
  have htrace := GibbsAtFixedSpacing.FaceEnergyInvariance.faceEnergyIndependent_of_plaquetteProperties
    (fun a ha => (hE a β ha hβ).2.1)
  have hact (p : ElementaryPlaquette a) (U : GaugeField a) :
      faceEnergy U (r.plaquetteMap p) = faceEnergy (r.pullbackField U) p :=
    (GibbsAtFixedSpacing.SymmetryTransport.faceEnergy_pullbackField_of_cycleTrace (htrace a ha).1 r (hcor p) U).symm
  obtain ⟨hpm, hstate, -⟩ := (hsym r).2.2.2 ν hν.1
  have hrC (F) (hF : F ∈ continuousLocalFunctions a) : r.actOn F ∈ continuousLocalFunctions a := by
    rw [← (hsym r).2.1]; exact Set.mem_image_of_mem _ hF
  refine ⟨hpm, fun W F hF => ?_⟩
  have hiff {c : Link a} (hc : c.IsPositivelyOriented) (p : ElementaryPlaquette a) :
      (r.linkMap c).orientedRepresentative ∈ (r.plaquetteMap p).linkSet ↔ c ∈ p.linkSet := by
    rw [hlinks, hlinks, hcor, orientedRepresentative_endpoints_mem_iff]
    change _ ∧ (r.pointMap c.initial ∈ _ ∧ r.pointMap c.terminal ∈ _) ↔ _
    rw [(hpt r).mem_set_image, (hpt r).mem_set_image]
    exact ⟨fun h => ⟨hc, h.2⟩, fun h => ⟨Link.orientedRepresentative_isPositivelyOriented _, h.2⟩⟩
  have hP : facesMeeting ((W.image r).links : Set (Link a)) =
      r.plaquetteMap '' facesMeeting (W.links : Set (Link a)) := by
    ext q; refine ⟨fun ⟨b', hb', hW'⟩ => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := hbij.surjective q; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW')
      exact ⟨p, ⟨c, (hiff (W.isPositive c hc) p).mp hb', Finset.mem_coe.mpr hc⟩, rfl⟩
    · rintro ⟨p, ⟨c, hc, hcW⟩, rfl⟩
      exact ⟨_, (hiff (W.isPositive c hcW) p).mpr hc, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hcW)⟩
  have hi := (hsym r).1
  obtain ⟨hhom, hmap⟩ := hR.1 _ _ (imageLinkEquiv hi W) (fun b => linkOrientationSign (r.linkMap b.1))
  have cov : (W.image r).conditionalExpectation ha β (r.actOn F) = r.actOn (W.conditionalExpectation ha β F) :=
    LinkWindow.conditionalExpectation_transport ha ha W (W.image r) r.pullbackField
      (transportAssignments hi W) (hhom.homeomorph _).measurableEmbedding hmap
      (pullbackField_glue ha hi W) (fun X => by
        unfold LinkWindow.localWeight; rw [hP, finsum_mem_image hbij.injective.injOn]
        simp only [hact]) F
  refine (hstate _ ((hspec W).1 F hF.1)).trans ?_
  rw [← cov]; exact (hν.2 _ _ (hrC F hF)).trans (hstate F hF.1).symm
end YangMills.Construction.InfiniteLattice.GibbsClassProof
