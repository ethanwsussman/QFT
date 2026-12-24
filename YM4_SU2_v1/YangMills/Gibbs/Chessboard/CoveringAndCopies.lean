import YangMills.Gibbs.Chessboard.FromTheInfiniteLatticeToTheTorusProof
import YangMills.Gibbs.Chessboard.ChessboardEstimateOnMirrorGridsProof
open Set MeasureTheory

namespace YangMills.Construction.ChessboardTori
theorem ProjOnGridCells.statement_holds : ProjOnGridCells.Statement := fun D g hl k u hu v hv he => by
  apply TorusReduction.eq_of_periodic_close (p := PeriodicLattice.torusSide D.L D.m)
    ((InfiniteLattice.torusProj_eq_iff_sub_mem _ _ _).mp he)
  exact fun i => (TorusReduction.cell_span_le g hu hv i).trans_lt (by linarith [g.cellSide_pos])

namespace TorusChessboardSeminorms
variable {D : ChessboardSetup} {g : ReflectionGrid D}
noncomputable abbrev gibbs (D : ChessboardSetup) : Measure (D.PeriodicLink → Matrices.ComplexMatrix2) :=
  PeriodicLattice.wilsonGibbsMeasure D.L D.m D.K D.β
structure GridFacts (g : ReflectionGrid D) : Prop extends TorusReduction.Facts g where
  quotient : g.TorusGroupQuotient
  transportRules : g.TransportRules
  isProb : IsProbabilityMeasure (gibbs D)
  wilson : PeriodicLattice.WilsonWeightGaugeInvariance.statement
theorem signedConj_one (s : ℤˣ) : Conventions.signedConj s 1 = 1 := by
  by_cases h : s = 1 <;> simp [Conventions.signedConj, h]
theorem transport_apply (a : D.Torus → D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ)
    (U : D.PeriodicLink → Matrices.ComplexMatrix2) :
    g.torusTransport a F U = Conventions.signedConj (g.torusSign a) (F (D.pullbackField a U)) := rfl
theorem transportTo_mem (h : GridFacts g) {C C' : Set D.Torus} (hC : C ∈ g.torusCellSet)
    (hC' : C' ∈ g.torusCellSet) {F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ}
    (hF : F ∈ g.torusCellObservables C) : g.torusTransportTo C C' F ∈ g.torusCellObservables C' := by
  obtain ⟨S, hS, rfl⟩ := hC
  obtain ⟨S', hS', rfl⟩ := hC'
  obtain ⟨Ft, hFt, hsame⟩ := h.lifted_surj S hS F hF
  obtain ⟨f, hf, hb, he⟩ := h.lifted S' hS' _ ((h.transportRules S hS S' hS' S' hS' Ft hFt).1)
  refine ⟨f, hf, hb, fun U => Eq.trans ?_ (he U)⟩
  obtain ⟨U, hU⟩ := U; rw [h.transports S hS S' hS' Ft hFt U hU]
  have hc := TorusReduction.torusCarrier_spec h.quotient
    (C := D.proj '' S) (C' := D.proj '' S') ⟨S, hS, rfl⟩ ⟨S', hS', rfl⟩
  exact (TorusReduction.torusTransport_congr h.quotient hc.1 hsame U hU).symm
open ChessboardBoundOnReflectionGrids (norm_signedConj torusTransportTo_image
  torusChessboardNorm_nonneg finite_inducedTorusMaps torusChessboardNorm_le_of_prod)

theorem torusChessboardNorm_one (h : GridFacts g) : g.torusChessboardNorm (fun _ => (1 : ℂ)) = 1 := by
  have := h.isProb
  have h1 : D.periodicExpectation (fun _ => (1 : ℂ)) = 1 := by change ∫ _, (1 : ℂ) ∂(gibbs D) = 1; simp
  unfold ReflectionGrid.torusChessboardNorm ReflectionGrid.torusProduct
  simp [transport_apply, signedConj_one, h1]
private theorem torusChessboardNorm_le_const (h : GridFacts g) [Fintype g.inducedTorusMaps]
    {F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ} (c : ℝ) (hM0 : 0 ≤ c)
    (hM : ∀ U ∈ D.compactFields, ‖F U‖ ≤ c) : g.torusChessboardNorm F ≤ c := by
  have := h.isProb; refine torusChessboardNorm_le_of_prod h.quotient hM0 ?_
  have hae : ∀ᵐ U ∂(gibbs D), ‖g.torusProduct F U‖ ≤ ∏ _a : g.inducedTorusMaps, c := by
    filter_upwards [TorusReduction.ae_mem_compactFields D h.wilson] with U hU
    rw [ReflectionGrid.torusProduct, ← finprod_set_coe_eq_finprod_mem, finprod_eq_prod_of_fintype, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a ha => ?_
    rw [transport_apply, norm_signedConj]; exact hM _ (h.quotient.maps_fields a.1 a.2 hU)
  change ‖∫ U, g.torusProduct F U ∂(gibbs D)‖ ≤ _; simpa using norm_integral_le_of_norm_le_const hae
/-- Expand the entire linear combination over choices of one summand per torus cell.
The indexed chessboard bound applies to every term after taking out its scalar. -/
theorem torusChessboardNorm_sum_le (h : GridFacts g) {C : Set D.Torus} (hC : C ∈ g.torusCellSet)
    {ι : Type} [Fintype ι] (c : ι → ℂ) (F : ι → (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ)
    (hF : ∀ i, F i ∈ g.torusCellObservables C) :
    g.torusChessboardNorm (fun U => ∑ i, c i * F i U) ≤ ∑ i, ‖c i‖ * g.torusChessboardNorm (F i) := by
  classical
  have := h.isProb
  have := finite_inducedTorusMaps h.quotient; let _ := Fintype.ofFinite g.inducedTorusMaps
  refine torusChessboardNorm_le_of_prod h.quotient
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (torusChessboardNorm_nonneg _ _)) ?_
  let E := (MirrorGridsAllSides.ChessboardAllSides.image_bijOn h.quotient hC).equiv _
  let w (a : g.inducedTorusMaps) (i : ι) := Conventions.signedConj (g.torusSign a.1) (c i)
  let G (a : g.inducedTorusMaps) (i : ι) := g.torusTransport a.1 (F i)
  have hexp : g.torusProduct (fun U => ∑ i, c i * F i U) = fun U =>
      ∑ s : g.inducedTorusMaps → ι, (∏ a, w a (s a)) * ∏ a, G a (s a) U := funext fun U => by
    simp only [ReflectionGrid.torusProduct, ← finprod_set_coe_eq_finprod_mem,
      finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : g.inducedTorusMaps => ι) (fun a i => w a i * G a i U)]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h : g.torusSign a.1 = 1 <;> simp [G, w, transport_apply, Conventions.signedConj, h]
  have hG (a : g.inducedTorusMaps) (i : ι) : G a i ∈ g.torusCellObservables (E a).1 := by
    unfold G
    simpa only [← torusTransportTo_image h.quotient hC a.2] using! transportTo_mem h hC ((E a).2) (hF i)
  -- Lift the complete product for integrability. No extension of individual
  -- summands away from compact fields enters the chessboard expansion.
  have hint (s : g.inducedTorusMaps → ι) : Integrable (fun U => ∏ a, G a (s a) U) (gibbs D) := by
    have lift (a : g.inducedTorusMaps) : ∃ f : D.GaugeField → ℂ,
        InfiniteLattice.IsBoundedObservable f ∧ D.AgreeOnCompactFields (D.liftedObservable f) (G a (s a)) := by
      obtain ⟨S, hS, he⟩ := (E a).2
      obtain ⟨f, hf, he⟩ := h.lifted_surj S hS _ (he.symm ▸ hG a (s a))
      exact ⟨f, (ReflectionGrid.cellObservables_mem hf).1, he⟩
    choose f hf he using lift
    have hp := ChessboardEstimateAndSubadditivity.isBoundedObservable_finset_prod Finset.univ f fun a _ => hf a
    have hm := InfiniteLattice.measurable_liftField D.L D.m ((D.K : ℕ) : ℤ)
    refine ((hp.integrable ((gibbs D).map D.liftField)).comp_measurable hm).congr ?_
    filter_upwards [TorusReduction.ae_mem_compactFields D h.wilson] with U hU
    exact Finset.prod_congr rfl fun a _ => he a U hU
  rw [hexp, ChessboardSetup.periodicExpectation, PeriodicLattice.gibbsExpectation, integral_finsetSum _ (fun s _ =>
    (hint s).const_mul (∏ a, w a (s a)))]
  rw [Fintype.prod_sum (κ := fun _ : g.inducedTorusMaps => ι) (fun _ i => ‖c i‖ * g.torusChessboardNorm (F i))]
  refine norm_sum_le_of_le _ fun s _ => ?_
  simp only [integral_const_mul, norm_mul, norm_prod, w, norm_signedConj, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hest := h.chessboard E (fun a => G a (s a)) (fun a => hG a _)
  simp only [finprod_eq_prod_of_fintype] at hest; refine hest.trans_eq (Finset.prod_congr rfl fun a _ => ?_)
  unfold G; rw [← torusTransportTo_image h.quotient hC a.2]
  exact (h.positivity C hC _ (hF (s a))).2.2.1 _ (E a).2

end TorusChessboardSeminorms
theorem TorusChessboardSeminorms.proof (hB : TorusReduction.Statement) (hE : GridBasicProperties.Statement)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement) : TorusChessboardSeminorms.Statement := by
  open TorusChessboardSeminorms in
  intro D g hside C hC; have hEg := hE D g; obtain ⟨-, hG, -⟩ := hEg.torus hside
  have hl : 1 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  have h : GridFacts g := ⟨hB D g hside, hG, hEg.transport, (hW D.L D.m D.K D.β hl D.m.pos D.K.pos).probability, hW⟩
  have := ChessboardBoundOnReflectionGrids.finite_inducedTorusMaps hG
  let _ := Fintype.ofFinite g.inducedTorusMaps
  refine ⟨fun F hF r hr => transportTo_mem h hC (h.quotient.image_cell _ hr _ hC) hF, ?_⟩
  open MirrorGridsAllSides in
  exact ⟨fun F hF => ⟨torusChessboardNorm_le_const h, ChessboardAllSides.conj_mem hF,
    ((h.positivity C hC F hF).2.2.2).symm⟩, ChessboardAllSides.one_mem C, torusChessboardNorm_one h,
    fun c F hF => torusChessboardNorm_sum_le h hC c F hF⟩
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace CellFunctionCopies
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem continuous_of_isProductOfCoordMaps {f : AmbientSpace → AmbientSpace}
    (hf : g.IsProductOfCoordMaps f) : Continuous f := continuous_pi fun μ => by
  have e : (fun x => f x μ) = fun x => ((ReflectionGroupCoordinatesProof.diagEntry g f μ : ℤ) : ℝ) * x μ + f 0 μ :=
    funext fun x => ReflectionGroupCoordinatesProof.apply_eq_diagonal g hf x μ
  rw [e]; fun_prop
variable {g}
theorem orientationSign_one (hG : g.ReflectionGroupCoordForm) :
    orientationSign ((1 : Equiv.Perm AmbientSpace) : AmbientSpace → AmbientSpace) = 1 := by
  have h := hG.sign_mul 1 g.reflectionGroup.one_mem 1 g.reflectionGroup.one_mem
  rw [mul_one] at h; exact mul_left_cancel (h.symm.trans (mul_one _).symm)
theorem transport_apply (ρ : g.reflectionGroup) (F : D.GaugeField → ℂ) (U : D.GaugeField) :
    g.transport ρ F U = Conventions.signedConj (orientationSign ρ.1) (F ((g.toLatticeSym ρ).pullbackField U)) :=
  rfl
theorem transport_mem (hG : g.ReflectionGroupCoordForm) (ρ : g.reflectionGroup) {A B : Set AmbientSpace}
    (hAB : (ρ.1 : AmbientSpace → AmbientSpace) '' A = B) {F : D.GaugeField → ℂ} (hF : F ∈
    ReflectionGrid.cellObservables (D := D) A) : g.transport ρ F ∈ ReflectionGrid.cellObservables (D := D) B := by
  obtain ⟨φ, hφ, ⟨C, hC⟩, rfl⟩ := hF
  let equiv : AmbientSpace ≃ₜ AmbientSpace :=
    { toEquiv := ρ.1
      continuous_toFun := continuous_of_isProductOfCoordMaps g (hG.coordForm ρ.1 ρ.2)
      continuous_invFun := continuous_of_isProductOfCoordMaps g (hG.coordForm _ (inv_mem ρ.2)) }
  have hmem : MapsTo (ρ.1 : AmbientSpace → AmbientSpace) (interior A) (interior B) :=
    mapsTo_iff_image_subset.mpr ((equiv.image_interior A).trans (congrArg interior hAB)).subset
  let relabel : (ReflectionGrid.interiorLinks (D := D) B → Conventions.StandingParameters.gaugeGroup) →
      (ReflectionGrid.interiorLinks (D := D) A → Conventions.StandingParameters.gaugeGroup) :=
    fun u e => u ⟨(g.toLatticeSym ρ).linkMap e.1, ⟨hmem e.2.1, hmem e.2.2⟩⟩
  have hrelabel : Measurable relabel := Measurable.of_eval fun e => measurable_pi_apply _
  refine ⟨fun u => Conventions.signedConj (orientationSign ρ.1) (φ (relabel u)), ?_, ⟨C, fun u => ?_⟩, ?_⟩
  · exact (ChessboardBoundOnReflectionGrids.measurable_signedConj _).comp (hφ.comp hrelabel)
  · rw [ChessboardBoundOnReflectionGrids.norm_signedConj]; exact hC _
  · rfl
theorem statement_holds (h : ReflectionGroupCoordinates.Statement) : CellFunctionCopies.Statement := by
  intro D g A hA B hB C hC F hF; have hG : g.ReflectionGroupCoordForm := h D g
  obtain ⟨ρ, hρ⟩ := (hG.unique_map A hA B hB).exists
  have hm : g.mover A B = ρ := ReflectionGroupAndTransport.mover_eq hG hA hB ρ hρ
  have hone : g.mover A A = 1 := ReflectionGroupAndTransport.mover_eq hG hA hA 1 (by simp)
  obtain ⟨σ, hσ⟩ := (hG.unique_map B hB C hC).exists
  have hm' : g.mover B C = σ := ReflectionGroupAndTransport.mover_eq hG hB hC σ hσ
  have hm'' : g.mover A C = σ * ρ :=
    ReflectionGroupAndTransport.mover_eq hG hA hC (σ * ρ) (by
      change ((σ.1 * ρ.1 : Equiv.Perm AmbientSpace) : AmbientSpace → AmbientSpace) '' A = C
      rw [Equiv.Perm.coe_mul, image_comp, hρ, hσ])
  simp only [ReflectionGrid.transportTo, hm, hone, hm', hm'']
  refine ⟨transport_mem hG ρ hρ hF, ?_, ?_, ?_⟩ <;> funext U
  · rw [transport_apply]
    change Conventions.signedConj
      (orientationSign ((1 : Equiv.Perm AmbientSpace) : AmbientSpace → AmbientSpace)) (F U) = F U
    rw [orientationSign_one hG]; simp [Conventions.signedConj]
  · simp only [transport_apply]
    rw [ReflectionPeriodicWeightsAsCellFunctions.signedConj_signedConj, ← hG.sign_mul σ.1 σ.2 ρ.1 ρ.2]; rfl
  · simp only [transport_apply, MirrorGridsAllSides.TransportLaws.signedConj_starRingEnd]
end CellFunctionCopies
end YangMills.Construction.ChessboardTori
