import YangMills.Lattice.Coordinates.HolomorphyInCoordinates
import YangMills.Gibbs.Reflection.AxisMirrorData
import YangMills.Gibbs.Fields.SupportsAndWilsonKernels
open scoped ENNReal Topology Classical
open MeasureTheory Set Filter YangMills.Construction.InfiniteLattice
noncomputable section
namespace YangMills.Construction.GibbsAtFixedSpacing.QuadraticMeanApproximation
variable {a : ℝ}
def RegionMeasurableApproximable (μ : BorelProb a) : Prop := ∀ R : Set AmbientSpace, ∀ F ∈ boundedMeasurableIn a R,
    ∃ Fn : ℕ → GaugeField a → ℂ, (∀ n, IsBoundedObservable (Fn n) ∧ IsLocalObservable (Fn n) ∧
    IsRegionMeasurable R (Fn n) ∧ Continuous (Fn n)) ∧ Tendsto (fun k => eLpNorm (F - Fn k) 2 μ.1) atTop (𝓝 0)

local instance t2Space_matrix : T2Space Matrices.ComplexMatrix2 := inferInstanceAs (T2Space (Fin 2 → Fin 2 → ℂ))
def unitOff {ι : Type} (I : Set ι) (V : LinkVariables ι) : LinkVariables ι := fun i => if i ∈ I then V i else 1
theorem dependsOnCoords_unitOff {ι : Type} (I : Set ι) (g : LinkVariables ι → ℂ) :
    DependsOnCoords I (fun V => g (unitOff I V)) := by
  refine @fun V W hVW => congrArg g (funext fun i => ?_); by_cases hi : i ∈ I
  · simp [unitOff, hi, hVW i hi]
  · simp [unitOff, hi]
theorem exists_finite_unitOff_close {ι : Type} (g : LinkVariables ι → ℂ) (hg : Continuous g)
    (ε : ℝ) (hε : 0 < ε) : ∃ I : Set ι, I.Finite ∧ ∀ V, ‖g V - g (unitOff I V)‖ < ε := by
  let _ : UniformSpace Matrices.ComplexMatrix2.specialUnitary := uniformSpaceOfCompactR1
  have hunif : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg
  have hmem : {p : LinkVariables ι × LinkVariables ι | dist (g p.1) (g p.2) < ε} ∈
      uniformity (LinkVariables ι) := hunif (Metric.dist_mem_uniformity hε)
  rw [Pi.uniformity, Filter.mem_iInf] at hmem
  obtain ⟨I, hI, W, hW, hEq⟩ := hmem; refine ⟨I, hI, fun V => ?_⟩
  suffices hV : (V, unitOff I V) ∈
      {p : LinkVariables ι × LinkVariables ι | dist (g p.1) (g p.2) < ε} by simpa [dist_eq_norm] using hV
  · rw [hEq]; refine mem_iInter.2 fun i => ?_
    obtain ⟨T, hT, hsub⟩ := mem_comap.1 (hW i); apply hsub
    have hi : unitOff I V i.1 = V i.1 := ite_eq_left i.2
    change (V i.1, unitOff I V i.1) ∈ T; exact hi.symm ▸ refl_mem_uniformity hT
/-- Finite-coordinate continuous functions are uniformly dense. The same dense
family works in quadratic mean by continuity and density of the map to L². -/
theorem dense_finite (ι : Type) :
    Dense {g : C(LinkVariables ι, ℂ) | ∃ I : Set ι, I.Finite ∧ DependsOnCoords I g} := by
  refine fun g => Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨I, hI, hcut⟩ := exists_finite_unitOff_close g g.continuous ε hε
  have hc : Continuous (unitOff I) := continuous_pi fun i => by
    by_cases hi : i ∈ I <;> simp only [unitOff, hi, ↓reduceIte] <;> fun_prop
  refine ⟨⟨g ∘ unitOff I, g.continuous.comp hc⟩, ⟨I, hI, dependsOnCoords_unitOff I g⟩,
    (ContinuousMap.dist_lt_iff hε).mpr fun V => ?_⟩
  simpa only [dist_eq_norm] using! hcut V

theorem exists_continuous_finitely_dependent_approx {ι : Type} [Countable ι] (μ : Measure (LinkVariables ι))
    [IsProbabilityMeasure μ] (f : LinkVariables ι → ℂ) (hf : Measurable f) (C : ℝ) (hC : ∀ V, ‖f V‖ ≤ C) :
    ∃ h : ℕ → LinkVariables ι → ℂ, (∀ k, Continuous (h k) ∧ ∃ I : Set ι, I.Finite ∧ DependsOnCoords I (h k)) ∧
    Tendsto (fun k => eLpNorm (f - h k) 2 μ) atTop (𝓝 0) := by
  have hsq : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  let := TopologicalSpace.metrizableSpaceMetric (LinkVariables ι)
  have hd := (ContinuousMap.toLp_denseRange (p := 2) ℂ μ ℂ (by simp)).dense_image
    (ContinuousMap.toLp 2 μ ℂ).continuous (dense_finite ι)
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hsq.toLp f))
  choose g hg he using hx
  refine ⟨fun n => g n, fun n => ⟨(g n).continuous, hg n⟩, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm x f hsq).mp ht).congr fun n => ?_; rw [← he n, eLpNorm_sub_comm f]
  exact eLpNorm_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (g n)).sub EventuallyEq.rfl)

theorem continuous_restrictField (𝓢 : Set (Link a)) : Continuous fun U : GaugeField a => restrictField U 𝓢 :=
  continuous_pi fun b => (continuous_apply b.1).comp continuous_subtypeVal
theorem regionMeasurableApproximable_of (ha : 0 < a) (ν : BorelProb a) : RegionMeasurableApproximable ν := by
  rintro S F ⟨hm, hb⟩
  have hm' : Measurable[linkSigma (positiveLinksWithin a S)] F := by
    rwa [← FieldsAtSpacing.LinkFunctions.regionSigma_eq_linkSigma S]
  let 𝓢 := positiveLinksWithin a S
  obtain ⟨f, hfm, ⟨C, hC⟩, hFf⟩ := factorThroughLinks ha (E := 𝓢) inter_subset_left hb hm'
  have : IsProbabilityMeasure ν.1 := ν.2; have hπ := continuous_restrictField 𝓢
  have hπm : Measurable fun U : GaugeField a => restrictField U 𝓢 := hπ.measurable
  obtain ⟨h, hh, ht⟩ := exists_continuous_finitely_dependent_approx
    (ν.1.map fun U : GaugeField a => restrictField U 𝓢) f hfm C hC
  let G (k : ℕ) (U : GaugeField a) := h k (restrictField U 𝓢); refine ⟨G, fun k => ?_, ?_⟩
  · obtain ⟨hc, I, hI, hdep⟩ := hh k; let W := Subtype.val '' I
    have hWS : W ⊆ 𝓢 := Subtype.coe_image_subset _ _
    have hcont : Continuous (G k) := hc.comp hπ; have hB := IsBoundedObservable.of_continuous hcont
    have hmeas : Measurable[linkSigma W] (G k) :=
      FieldsAtSpacing.LinkFunctions.isLinkMeasurable_of_dependsOnlyOnLinks ha (hWS.trans inter_subset_left) hB
        fun U V e => hdep (restrictField U 𝓢) (restrictField V 𝓢) fun b hb => e b.1 ⟨b, hb, rfl⟩
    have hWf : W.Finite := hI.image _
    let Y : Set AmbientSpace := (fun b : Link a => (b.initial : AmbientSpace)) '' W ∪
      (fun b : Link a => (b.terminal : AmbientSpace)) '' W
    have hY : Y.Finite := (hWf.image _).union (hWf.image _)
    have hWin : ∀ b ∈ W, b ∈ linksWithin (a := a) Y := fun b hbW => ⟨Or.inl ⟨b, hbW, rfl⟩, Or.inr ⟨b, hbW, rfl⟩⟩
    refine ⟨hB, ⟨Y, hY.isBounded, hmeas.mono (biSup_mono hWin) le_rfl⟩, ?_, hcont⟩
    exact hmeas.mono (biSup_mono fun b hbW => (hWS hbW).2) le_rfl
  · refine ht.congr fun k => ?_
    rw [eLpNorm_map_measure (hfm.sub (hh k).1.measurable).aestronglyMeasurable hπm.aemeasurable]
    have he : F = f ∘ (fun U : GaugeField a => restrictField U 𝓢) := funext hFf; rw [he]; rfl
end YangMills.Construction.GibbsAtFixedSpacing.QuadraticMeanApproximation
