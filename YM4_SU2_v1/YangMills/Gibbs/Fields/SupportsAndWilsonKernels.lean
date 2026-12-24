import YangMills.Lattice.GaugeGroup.HaarCoordinatesAndInversion
import YangMills.Gibbs.Fields.FunctionsOfSomeOfTheBondsAndClassesStableUnderBoundedLimitsProof
noncomputable section
open scoped ComplexOrder
open MeasureTheory Set
open scoped Classical

namespace YangMills.Construction.GibbsAtFixedSpacing
open InfiniteLattice
variable {a : ℝ}
theorem hasNoOppositePairs_of_subset_positiveLinks (ha : 0 < a) {L : Set (Link a)} (hL : L ⊆ positiveLinkSet a) :
    HasNoOppositePairs L := fun _ hmem hopp => opposite_notMem_positiveLinks ha (hL hmem) (hL hopp)
theorem factorThroughLinks (ha : 0 < a) {E : Set (Link a)} (hS : E ⊆ positiveLinkSet a)
    {F : GaugeField a → ℂ} (hb : ∃ C : ℝ, ∀ U, ‖F U‖ ≤ C) (hF : Measurable[linkSigma E] F) :
    ∃ f : LinkVariables E → ℂ, Measurable f ∧ (∃ C : ℝ, ∀ V, ‖f V‖ ≤ C) ∧ ∀ U, F U = f (restrictField U E) := by
  exact FieldsAtSpacing.LinkFunctions.factor_of_dependsOnlyOnLinks ha hS
    ⟨hF.mono (FieldsAtSpacing.LinkFunctions.linkSigma_le_borel E) le_rfl, hb⟩
    (FieldsAtSpacing.LinkFunctions.dependsOnlyOnLinks_of_isLinkMeasurable hF)

def kernelNumerator (Λ : Finset (Link a)) (hΛ : HasNoOppositePairs (Λ : Set (Link a)))
    (W : GaugeField a → ℝ) (F : GaugeField a → ℂ) (U : GaugeField a) : ℂ := ∫ V, F (overwriteLinks hΛ V U) *
    (Real.exp (-W (overwriteLinks hΛ V U)) : ℂ) ∂LinkVariables.haarMeasure (Λ : Set (Link a))
def kernelDenominator (Λ : Finset (Link a)) (hΛ : HasNoOppositePairs (Λ : Set (Link a))) (W : GaugeField a → ℝ)
    (U : GaugeField a) : ℝ := ∫ V, Real.exp (-W (overwriteLinks hΛ V U)) ∂LinkVariables.haarMeasure (Λ : Set (Link a))
namespace LinkKernels
open Filter
instance instNonemptyGaugeField : Nonempty (GaugeField a) := ⟨trivialField a⟩
section FixedSet
variable {𝓛 : Finset (Link a)} {h : HasNoOppositePairs (𝓛 : Set (Link a))} {W : GaugeField a → ℝ}
theorem overwriteLinks_overwriteLinks (V V' : LinkVariables (𝓛 : Set (Link a))) (U : GaugeField a) :
    overwriteLinks h V (overwriteLinks h V' U) = overwriteLinks h V U := by
  apply Subtype.ext; funext b; simp only [overwriteLinks]
  split_ifs <;> rfl
theorem continuous_overwrite (h : HasNoOppositePairs (𝓛 : Set (Link a))) :
    Continuous fun q : GaugeField a × LinkVariables (𝓛 : Set (Link a)) => overwriteLinks h q.2 q.1 :=
  Continuous.subtype_mk (continuous_linkReplacement (S := (𝓛 : Set (Link a))) continuous_snd continuous_fst) _
theorem integrable_boltzmann (hW : Continuous W) (U : GaugeField a) : Integrable
    (fun V => Real.exp (-W (overwriteLinks h V U))) (LinkVariables.haarMeasure (𝓛 : Set (Link a))) := by
  have hs : Continuous fun V => overwriteLinks h V U :=
    Continuous.comp (continuous_overwrite h) (continuous_const.prodMk continuous_id)
  exact (Real.continuous_exp.comp (hW.comp hs).neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem kernelDenominator_pos (hW : Continuous W) (U : GaugeField a) : 0 < kernelDenominator 𝓛 h W U :=
  integral_exp_pos (integrable_boltzmann (h := h) hW U)
theorem norm_linkKernel_le (hW : Continuous W) {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) (U : GaugeField a) :
    ‖linkKernel 𝓛 h W F U‖ ≤ observableSupNorm F := by
  have hden := kernelDenominator_pos (h := h) hW U; unfold kernelDenominator at hden
  rw [linkKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le, div_le_iff₀ hden, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_boltzmann (h := h) hW U).const_mul _) (ae_of_all _ fun V => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (hF.norm_le_observableSupNorm _) (Real.exp_pos _).le
theorem isBoundedObservable_linkKernel (hW : Continuous W) {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) :
    IsBoundedObservable (linkKernel 𝓛 h W F) := by
  let μ := LinkVariables.haarMeasure (𝓛 : Set (Link a))
  have hm := (continuous_overwrite h).measurable
  have weight := Real.measurable_exp.comp (hW.measurable.comp hm).neg
  have weighted := (hF.1.comp hm).mul (Complex.measurable_ofReal.comp weight)
  have num := (weighted.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have den := (weight.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  exact ⟨num.div (Complex.measurable_ofReal.comp den), observableSupNorm F, norm_linkKernel_le (h := h) hW hF⟩
theorem isIndependentOfLinks_linkKernel (F : GaugeField a → ℂ) :
    IsIndependentOfLinks h (linkKernel 𝓛 h W F) := fun V' U => by
  simp only [linkKernel, overwriteLinks_overwriteLinks]
theorem dependsOnlyOnLinks_linkKernel {S : Set (Link a)} {F : GaugeField a → ℂ}
    (hW : DependsOnlyOnLinks S W) (hF : DependsOnlyOnLinks S F) :
    DependsOnlyOnLinks S (linkKernel 𝓛 h W F) := fun U U' hUU => by
  have key (V : LinkVariables (𝓛 : Set (Link a))) :
      restrictField (overwriteLinks h V U) S = restrictField (overwriteLinks h V U') S := funext fun b => by
    change (overwriteLinks h V U) b.1 = (overwriteLinks h V U') b.1; simp only [overwriteLinks]
    split_ifs <;> first | rfl | exact congrFun hUU b
  have e1 (V) : F (overwriteLinks h V U) = F (overwriteLinks h V U') := hF _ _ (key V)
  have e2 (V) : W (overwriteLinks h V U) = W (overwriteLinks h V U') := hW _ _ (key V)
  simp only [linkKernel, e1, e2]
theorem linkKernel_one (hW : Continuous W) : linkKernel 𝓛 h W (fun _ => 1) = fun _ => 1 := funext fun U => by
  simp only [linkKernel, one_mul, integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr (kernelDenominator_pos (h := h) hW U).ne')
end FixedSet
end LinkKernels
end YangMills.Construction.GibbsAtFixedSpacing

namespace YangMills.Construction.InfiniteLattice.GibbsEquivalences
open GibbsAtFixedSpacing
variable {a : ℝ}
noncomputable def specKernel (ha : 0 < a) (β : ℝ) (L : Finset (Link a))
    (hL : (L : Set (Link a)) ⊆ positiveLinkSet a) (F : GaugeField a → ℂ) : GaugeField a → ℂ :=
  wilsonLinkKernel β L (hasNoOppositePairs_of_subset_positiveLinks ha hL) F
end YangMills.Construction.InfiniteLattice.GibbsEquivalences
open YangMills.Construction.GibbsAtFixedSpacing YangMills.Construction.InfiniteLattice.GibbsEquivalences
namespace YangMills.Construction.InfiniteLattice.CutoffStates
variable {a : ℝ}
theorem plaquettesTouching_eq_facesTouching (ha : 0 < a) {W : Finset (Link a)}
    (hW : (W : Set (Link a)) ⊆ positiveLinkSet a) : plaquettesTouching W = facesTouching W := by
  ext p; simp only [plaquettesTouching, mem_ofPred_eq, mem_edgesOf_iff_mem_edges ha]
  constructor
  · rintro ⟨b, hb, h | h⟩
    · exact ⟨b, hb, h⟩
    · exact absurd (hW h) (opposite_notMem_positiveLinks ha (WilsonOperator.mem_positiveLinks_of_mem_edgeList p hb))
  · exact fun ⟨b, hb, h⟩ => ⟨b, hb, Or.inl h⟩
end YangMills.Construction.InfiniteLattice.CutoffStates

namespace YangMills.Construction.InfiniteLattice.GibbsEquivalences
variable {a : ℝ}
theorem links_subset_positiveLinks (W : LinkWindow a) : (W.links : Set (Link a)) ⊆ positiveLinkSet a :=
  fun b hb => mem_positiveLinks_iff.2 (W.isPositive b hb)
theorem overwriteLinks_eq_glue (ha : 0 < a) (W : LinkWindow a) (h : HasNoOppositePairs (W.links : Set (Link a)))
    (V : LinkVariables (W.links : Set (Link a))) (U : GaugeField a) : overwriteLinks h V U = W.glue ha V U := rfl
end YangMills.Construction.InfiniteLattice.GibbsEquivalences

open Filter
namespace YangMills.Construction.InfiniteLattice.LinkWindow
open InfiniteLattice FieldsAtSpacing Matrices GibbsAtFixedSpacing
variable {a : ℝ}
theorem noOppositeLinks (W : LinkWindow a) (ha : 0 < a) : HasNoOppositePairs (W.links : Set (Link a)) :=
  hasNoOppositePairs_of_subset_positiveLinks ha (GibbsEquivalences.links_subset_positiveLinks W)
variable (ha : 0 < a) (W : LinkWindow a)
theorem conditionalExpectation_eq_linkKernel (β : ℝ) (F : GaugeField a → ℂ) : W.conditionalExpectation ha β F =
      linkKernel W.links (W.noOppositeLinks ha) (fun U => β * W.windowAction U) F := funext fun U => by
  simp only [LinkWindow.conditionalExpectation, LinkWindow.localWeight, linkKernel,
    GibbsEquivalences.overwriteLinks_eq_glue ha W, neg_mul]
  rfl
end YangMills.Construction.InfiniteLattice.LinkWindow
