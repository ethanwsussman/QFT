import YangMills.Gibbs.Fields.LocalGibbsEquations
import YangMills.Gibbs.Fields.SupportsAndWilsonKernels
open MeasureTheory Set Filter
open scoped Topology ComplexOrder NNReal ENNReal
noncomputable section
namespace YangMills.Construction.InfiniteLattice
namespace WilsonKernelFacts
open GibbsAtFixedSpacing
variable {a : ℝ}
structure Hypotheses (ha : 0 < a) : Prop where
  links : GaugeFieldsAreLinkFamilies ha
  faces : PlaquetteProperties a
  meas : MeasurableIffDependsOnly a
variable {ha : 0 < a} (β : ℝ)
private theorem windowEnergy_continuous (S : Hypotheses ha) (W : LinkWindow a) :
    Continuous fun U => β * W.windowAction U := continuous_const.mul (W.continuous_windowAction (S.faces.2.2.2.2.2 W))
theorem continuous_localWeight (S : Hypotheses ha) (W : LinkWindow a) : Continuous (W.localWeight β) := by
  unfold LinkWindow.localWeight
  simp_rw [neg_mul]; exact Real.continuous_exp.comp (windowEnergy_continuous β S W).neg
def partitionFunction (ha : 0 < a) (β : ℝ) (W : LinkWindow a) (U : GaugeField a) : ℝ :=
  ∫ V, W.localWeight β (W.glue ha V U) ∂W.haarProd
theorem partitionFunction_pos (S : Hypotheses ha) (W : LinkWindow a) (U : GaugeField a) :
    0 < partitionFunction ha β W U := by
  simpa only [partitionFunction, LinkWindow.localWeight, kernelDenominator, LinkWindow.windowAction,
    LinkWindow.faces, GibbsEquivalences.overwriteLinks_eq_glue ha W, neg_mul] using!
    LinkKernels.kernelDenominator_pos (h := W.noOppositeLinks ha) (windowEnergy_continuous β S W) U
theorem continuous_glue_swap (S : Hypotheses ha) (W : LinkWindow a) :
    Continuous fun q : GaugeField a × W.Assignments => W.glue ha q.2 q.1 := (S.links.2.2 W).comp continuous_swap
private theorem continuous_window_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : LinkWindow a) {f : GaugeField a → W.Assignments → E} (hf : Continuous f.uncurry) :
    Continuous fun U => ∫ V, f U V ∂W.haarProd := by
  simpa using continuous_parametric_integral_of_continuous (μ := W.haarProd) hf isCompact_univ
theorem continuous_partitionFunction (S : Hypotheses ha) (W : LinkWindow a) : Continuous (partitionFunction ha β W) :=
  continuous_window_integral W (f := fun U V => W.localWeight β (W.glue ha V U))
    ((continuous_localWeight β S W).comp (continuous_glue_swap S W))
theorem isBoundedObservable_conditionalExpectation (S : Hypotheses ha) (W : LinkWindow a)
    {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) : IsBoundedObservable (W.conditionalExpectation ha β F) := by
  rw [W.conditionalExpectation_eq_linkKernel ha β]
  exact LinkKernels.isBoundedObservable_linkKernel (h := W.noOppositeLinks ha) (windowEnergy_continuous β S W) hF
theorem conditionalExpectation_mem_continuousLocalFunctions (S : Hypotheses ha) (W : LinkWindow a) {F : GaugeField a →
    ℂ} (hF : F ∈ continuousLocalFunctions a) : W.conditionalExpectation ha β F ∈ continuousLocalFunctions a := by
  obtain ⟨hobs, hloc, hcont⟩ := hF
  have hbound := isBoundedObservable_conditionalExpectation β S W hobs; refine ⟨hbound, ?_, ?continuous⟩
  case continuous =>
    have hg := continuous_glue_swap S W
    exact (continuous_window_integral W (f := fun U V => F (W.glue ha V U) * (W.localWeight β (W.glue ha V U) : ℂ))
      ((hcont.comp hg).mul (Complex.continuous_ofReal.comp ((continuous_localWeight β S W).comp hg)))).div
      (Complex.continuous_ofReal.comp (continuous_partitionFunction β S W)) fun U =>
      Complex.ofReal_ne_zero.mpr (partitionFunction_pos β S W U).ne'
  obtain ⟨𝓜, hset, hfin, hdep⟩ := (S.meas.2.2.2 F hobs).mp hloc
  refine (S.meas.2.2.2 _ hbound).mpr ⟨𝓜 ∪ ⋃ p ∈ facesMeeting (W.links : Set (Link a)), p.linkSet, ?_, ?_, ?_⟩
  · exact union_subset hset (iUnion₂_subset fun p _ ℓ hℓ => ((S.faces.2.2.1 p ℓ).mp hℓ).1)
  · exact hfin.union ((S.faces.2.2.2.2.2 W).biUnion fun p _ => List.finite_toSet p.edges)
  · rw [W.conditionalExpectation_eq_linkKernel ha β]
    let L := 𝓜 ∪ ⋃ p ∈ facesMeeting (W.links : Set (Link a)), p.linkSet
    have hE : DependsOnlyOnLinks L (fun U => β * W.windowAction U) := by
      intro U U' he; unfold LinkWindow.windowAction
      refine congrArg (β * ·) (finsum_mem_congr rfl (fun p hp => ?_))
      exact WilsonOperator.faceEnergy_congr p fun b hb => congrFun he ⟨b, Or.inr (mem_iUnion₂.mpr ⟨p, hp, hb⟩)⟩
    have hF : DependsOnlyOnLinks L F := fun U U' he => hdep U U' fun b hb => congrFun he ⟨b, Or.inl hb⟩
    exact fun U U' h => LinkKernels.dependsOnlyOnLinks_linkKernel (h := W.noOppositeLinks ha) hE hF U U'
      (funext fun b => h b b.2)
def glueDensity (ha : 0 < a) (β : ℝ) (W : LinkWindow a) (q : GaugeField a × W.Assignments) : ℝ :=
  W.localWeight β (W.glue ha q.2 q.1) / partitionFunction ha β W q.1
def gluedMeasure (ha : 0 < a) (β : ℝ) (W : LinkWindow a) (ν : Measure (GaugeField a)) : Measure (GaugeField a) :=
  ((ν.prod W.haarProd).withDensity fun q => ((glueDensity ha β W q).toNNReal : ℝ≥0∞)).map fun q => W.glue ha q.2 q.1
theorem continuous_glueDensity (S : Hypotheses ha) (W : LinkWindow a) : Continuous (glueDensity ha β W) :=
  ((continuous_localWeight β S W).comp (continuous_glue_swap S W)).div
    ((continuous_partitionFunction β S W).comp continuous_fst) fun q => (partitionFunction_pos β S W q.1).ne'
theorem integral_gluedMeasure (S : Hypotheses ha) (W : LinkWindow a)
    (ν : Measure (GaugeField a)) [IsProbabilityMeasure ν] {F : GaugeField a → ℂ} (hF : IsBoundedObservable F) :
    ∫ U, F U ∂gluedMeasure ha β W ν = ∫ U, W.conditionalExpectation ha β F U ∂ν := by
  have hins := (continuous_glue_swap S W).measurable
  have hN : Measurable fun q => (glueDensity ha β W q).toNNReal :=
    (continuous_glueDensity β S W).measurable.real_toNNReal
  unfold gluedMeasure
  rw [integral_map hins.aemeasurable hF.1.aestronglyMeasurable, integral_withDensity_eq_integral_smul hN]
  have hden (q) : 0 ≤ glueDensity ha β W q := div_nonneg (Real.exp_pos _).le (partitionFunction_pos β S W _).le
  simp only [NNReal.smul_def, fun q => Real.coe_toNNReal _ (hden q), Complex.real_smul]
  obtain ⟨C, hC⟩ := hF.2
  have hint : Integrable (fun q : GaugeField a × W.Assignments =>
      (glueDensity ha β W q : ℂ) * F (W.glue ha q.2 q.1)) (ν.prod W.haarProd) :=
    ((Complex.continuous_ofReal.comp (continuous_glueDensity β S W)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_bdd (hF.1.comp hins).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  rw [integral_prod _ hint]; refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ∫ V, ((glueDensity ha β W (U, V) : ℝ) : ℂ) * F (W.glue ha V U) ∂W.haarProd = _
  rw [LinkWindow.conditionalExpectation, div_eq_mul_inv, ← integral_mul_const]
  congr 1; funext V
  simp only [glueDensity, partitionFunction]; push_cast; ring
theorem specificationProperties (S : Hypotheses ha) : SpecificationProperties ha β := fun W => by
  refine ⟨fun _ hF => isBoundedObservable_conditionalExpectation β S W hF,
    fun F H hdep => ?_, fun _ hF => conditionalExpectation_mem_continuousLocalFunctions β S W hF, fun ν hν => ?_⟩
  · funext U; have hs := GibbsEquivalences.links_subset_positiveLinks W
    have hv (V) : H (W.glue ha V U) = H U :=
      hdep _ _ fun ℓ hℓ => gluedField_apply_of_notMem ha hs V U ⟨mem_positiveLinks_iff.mpr hℓ.1, hℓ.2⟩
    simp only [Pi.mul_apply, LinkWindow.conditionalExpectation]
    rw [← mul_div_assoc, ← integral_const_mul]; simp only [hv, mul_assoc, mul_left_comm]
  refine ⟨gluedMeasure ha β W ν, ?_, fun F hF => integral_gluedMeasure β S W ν hF⟩
  · have h := integral_gluedMeasure β S W ν (F := fun _ => 1) ⟨measurable_const, 1, fun _ => by simp⟩
    rw [W.conditionalExpectation_eq_linkKernel ha β,
      LinkKernels.linkKernel_one (h := W.noOppositeLinks ha) (windowEnergy_continuous β S W),
      integral_const, integral_const, probReal_univ (μ := ν), one_smul, Complex.real_smul, mul_one] at h
    suffices hp : (gluedMeasure ha β W ν).real univ = 1 from ⟨(ENNReal.toReal_eq_one_iff _).mp hp⟩
    exact_mod_cast h
end WilsonKernelFacts
end YangMills.Construction.InfiniteLattice
