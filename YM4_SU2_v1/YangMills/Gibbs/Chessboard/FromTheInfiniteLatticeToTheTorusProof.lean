import YangMills.Gibbs.Chessboard.LengtheningByTransfer
import YangMills.Gibbs.Chessboard.ChessboardEstimateAndSubadditivityProof
open Set MeasureTheory Function
namespace YangMills.Construction.ChessboardTori.TorusReduction
open InfiniteLattice (AmbientSpace)
theorem liftedExpectation_eq (D : ChessboardSetup) {H : D.GaugeField → ℂ} (hH : Measurable H) :
    D.liftedExpectation H = D.periodicExpectation (D.liftedObservable H) :=
  integral_map (InfiniteLattice.measurable_liftField D.L D.m ((D.K : ℕ) : ℤ)).aemeasurable hH.aestronglyMeasurable
section Links
variable {D : ChessboardSetup} (g : ReflectionGrid D)
/-- Two lifts of a torus point coincide if less than one period apart in each coordinate. -/
theorem eq_of_periodic_close {x y : AmbientSpace} {p : ℝ} (hp : x - y ∈ InfiniteLattice.latticeSubgroup p)
    (h : ∀ μ, |x μ - y μ| < p) : x = y := by
  obtain ⟨k, hk⟩ := hp
  funext μ; have he : x μ - y μ = (k μ : ℝ) * p := hk μ
  by_cases hz : k μ = 0
  · simpa [hz, sub_eq_zero] using he
  · have hm := h μ; rw [he] at hm
    exact (hm.not_ge (TorusMetric.le_abs_intCast_mul_of_ne_zero p hz)).elim
theorem cell_span_le {k : Fin 4 → ℤ} {x y : AmbientSpace}
    (hx : x ∈ g.cell k) (hy : y ∈ g.cell k) (ν : Fin 4) : |x ν - y ν| ≤ g.cellSide := by
  rw [abs_le]
  constructor <;> linarith [(hx ν).1, (hx ν).2, (hy ν).1, (hy ν).2]
theorem point_of_periodic_lift {x : AmbientSpace} {z : InfiniteLattice.LatticePoint D.mesh}
    (h : x - (z : AmbientSpace) ∈ InfiniteLattice.latticeSubgroup D.torusPeriod) : x ∈ D.gridPoints := by
  have hL : 0 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  simpa only [sub_add_cancel] using! add_mem (PeriodicExtension.periodLattice_le (m := D.m) (K := D.K) hL h) z.2
theorem two_mul_mesh_le_cellSide : 2 * D.mesh ≤ g.cellSide := by
  rw [g.cellSide_eq]; nlinarith [(show (2 : ℝ) ≤ g.cellRatio by exact_mod_cast g.two_le_cellRatio), D.mesh_pos]
theorem projLink_on_cell (hsurj : Surjective D.projLink) (hsame : g.SameTorusImageCriterion)
    (hside : 2 * g.cellSide ≤ D.torusPeriod) {S : Set AmbientSpace} (hS : S ∈ g.cellSet) :
    MapsTo D.projLink (ReflectionGrid.interiorLinks (D := D) S) (g.torusCellLinks (D.proj '' S)) ∧
    SurjOn D.projLink (ReflectionGrid.interiorLinks (D := D) S) (g.torusCellLinks (D.proj '' S)) := by
  have hopen := CellsBlocksAndSigns.torusCellInterior_image g hsame hS
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change ((D.projLink b).source : D.Torus) ∈ _ ∧ ((D.projLink b).target : D.Torus) ∈ _
    exact hopen.symm ▸ ⟨⟨_, hb.1, rfl⟩, ⟨_, hb.2, rfl⟩⟩
  · obtain ⟨b₀, rfl⟩ := hsurj b
    have hb1 : ((D.projLink b₀).source : D.Torus) ∈ D.proj '' interior S := hopen ▸ hb.1
    have hb2 : ((D.projLink b₀).target : D.Torus) ∈ D.proj '' interior S := hopen ▸ hb.2
    obtain ⟨⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := hb1, hb2
    have hx' : x - (b₀.initial : AmbientSpace) ∈ InfiniteLattice.latticeSubgroup D.torusPeriod :=
      (InfiniteLattice.torusProj_eq_iff_sub_mem _ _ _).mp hxe
    have hy' : y - (b₀.terminal : AmbientSpace) ∈ InfiniteLattice.latticeSubgroup D.torusPeriod :=
      (InfiniteLattice.torusProj_eq_iff_sub_mem _ _ _).mp hye
    let u : InfiniteLattice.LatticePoint D.mesh := ⟨x, point_of_periodic_lift (D := D) (z := b₀.initial) hx'⟩
    let v : InfiniteLattice.LatticePoint D.mesh := ⟨y, point_of_periodic_lift (D := D) (z := b₀.terminal) hy'⟩
    refine ⟨⟨u, v, ?_⟩, ⟨hx, hy⟩, PeriodicLattice.Bond.ext (Subtype.ext hxe) (Subtype.ext hye)⟩
    have he : v - u = b₀.terminal - b₀.initial := by
      refine Subtype.ext (eq_of_periodic_close (p := D.torusPeriod) ?_ ?_)
      · rw [AddSubgroup.coe_sub, AddSubgroup.coe_sub, sub_sub_sub_comm]; exact sub_mem hy' hx'
      obtain ⟨k, rfl⟩ := hS; refine fun ν => (abs_sub _ _).trans_lt ?_
      have hcell := cell_span_le g (interior_subset hy) (interior_subset hx) ν
      have hstep := InfiniteLattice.PeriodicFieldDescent.abs_terminal_sub_initial_le D.mesh_pos.le b₀ ν
      exact (add_le_add hcell hstep).trans_lt (by linarith [two_mul_mesh_le_cellSide g, D.mesh_pos])
    exact he.symm ▸ b₀.isAdjacent
end Links
section EvaluationMaps
variable {D : ChessboardSetup} (g : ReflectionGrid D)
structure GridFacts : Prop where
  free : ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∃! r : g.reflectionGroup, r.1 '' S = S'
  induced : g.DescendsToTorus
  quotient : g.TorusGroupQuotient
  respects : ∀ (r : D.LatticeSym) (r' : D.Torus → D.Torus),
    D.proj ∘ r.toFun = r' ∘ D.proj → D.InducedMapRespectsFields r r'
  blockCells : ∀ B ∈ g.blocks, g.BlockCellsRepresent B
variable {g}
theorem liftedObservable_mem {S : Set AmbientSpace} (hb : MapsTo D.projLink (ReflectionGrid.interiorLinks (D := D) S)
    (g.torusCellLinks (D.proj '' S))) {F : D.GaugeField → ℂ} (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
    D.liftedObservable F ∈ g.torusCellObservables (D.proj '' S) := by
  obtain ⟨f, hf, ⟨C, hC⟩, rfl⟩ := hF
  refine ⟨fun u => f fun b => u ⟨_, hb b.2⟩,
    hf.comp (Measurable.of_eval fun b => measurable_pi_apply _), ⟨C, fun u => hC _⟩, fun U => ?_⟩
  change f (ReflectionGrid.restrictField S (D.liftField U.1)) = f _
  congr 1; exact funext fun b => Subtype.ext (InfiniteLattice.liftField_apply_of_mem U.2 b.1)
theorem exists_liftedObservable {S : Set AmbientSpace}
    (hb : SurjOn D.projLink (ReflectionGrid.interiorLinks (D := D) S) (g.torusCellLinks (D.proj '' S)))
    {F' : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ} (hF' : F' ∈ g.torusCellObservables (D.proj '' S)) :
    ∃ F ∈ ReflectionGrid.cellObservables (D := D) S, D.AgreeOnCompactFields (D.liftedObservable F) F' := by
  obtain ⟨f', hf', ⟨C, hC⟩, hF⟩ := hF'
  choose x hx he using fun b : g.torusCellLinks (D.proj '' S) => hb b.2
  refine ⟨(fun u => f' fun b => u ⟨x b, hx b⟩) ∘ ReflectionGrid.restrictField S,
    ⟨_, hf'.comp (Measurable.of_eval fun b => measurable_pi_apply _), ⟨C, fun u => hC _⟩, rfl⟩, fun U hU => ?_⟩
  rw [hF ⟨U, hU⟩]; change f' _ = f' _; congr 1
  exact funext fun b => Subtype.ext ((InfiniteLattice.liftField_apply_of_mem hU (x b)).trans (congrArg U (he b)))
theorem torusCarrier_spec (hq : g.TorusGroupQuotient) {C C' : Set D.Torus} (hC : C ∈ g.torusCellSet)
    (hC' : C' ∈ g.torusCellSet) : g.torusCarrier C C' ∈ g.inducedTorusMaps ∧ g.torusCarrier C C' '' C = C' :=
  Classical.epsilon_spec
    (p := fun r' : D.Torus → D.Torus => r' ∈ g.inducedTorusMaps ∧ r' '' C = C') (hq.unique_map C hC C' hC').exists
theorem transportTo_liftedObservable (h : GridFacts g) {S S' : Set AmbientSpace}
    (hS : S ∈ g.cellSet) (hS' : S' ∈ g.cellSet) {U : D.PeriodicLink → Matrices.ComplexMatrix2}
    (hU : U ∈ D.compactFields) (F : D.GaugeField → ℂ) : g.transportTo S S' F (D.liftField U) =
    g.torusTransportTo (D.proj '' S) (D.proj '' S') (D.liftedObservable F) U := by
  let r := g.mover S S'
  have hr : r.1 '' S = S' := Classical.epsilon_spec (h.free S hS S' hS').exists
  obtain ⟨r', hr'⟩ := h.induced r.1 r.2
  have himg : r' '' (D.proj '' S) = D.proj '' S' := by rw [← image_comp, ← hr', image_comp, hr]
  have he : g.torusCarrier (D.proj '' S) (D.proj '' S') = r' := (h.quotient.unique_map _ ⟨S, hS, rfl⟩ _
    ⟨S', hS', rfl⟩).unique (torusCarrier_spec h.quotient ⟨_, hS, rfl⟩ ⟨_, hS', rfl⟩) ⟨⟨r.1, r.2, hr'⟩, himg⟩
  have hs : g.torusSign r' = orientationSign r.1 := h.quotient.sign_eq _ (g.inducingElement r').2 _ r.2 r'
    (Classical.epsilon_spec (p := fun s : g.reflectionGroup => D.proj ∘ s.1 = r' ∘ D.proj) ⟨r, hr'⟩ :) hr'
  rw [ReflectionGrid.torusTransportTo, he]
  change Conventions.signedConj (orientationSign r.1) (F ((g.toLatticeSym r).pullbackField (D.liftField U))) =
    Conventions.signedConj (g.torusSign r') (F (D.liftField (D.pullbackField r' U)))
  rw [hs, (h.respects (g.toLatticeSym r) r' hr' U hU).1]
theorem productOfTransports_liftedObservable (h : GridFacts g) {B S : Set AmbientSpace} (hB : B ∈ g.blocks)
    (hS : S ∈ g.cellSet) (F : D.GaugeField → ℂ) {U : D.PeriodicLink → Matrices.ComplexMatrix2} (hU : U ∈
    D.compactFields) : g.productOfTransports S B F (D.liftField U) = g.torusProduct (D.liftedObservable F) U := by
  have hC : D.proj '' S ∈ g.torusCellSet := ⟨_, hS, rfl⟩
  rw [← g.cellProduct_eq_torusProduct (MirrorGridsAllSides.ChessboardAllSides.image_bijOn h.quotient hC)]
  unfold ReflectionGrid.productOfTransports ReflectionGrid.cellProduct
  exact finprod_mem_eq_of_bijOn _ (h.blockCells B hB) fun S' hS' => transportTo_liftedObservable h hS hS'.1 hU F
theorem torusTransport_congr (hq : g.TorusGroupQuotient) {r' : D.Torus → D.Torus}
    (hr' : r' ∈ g.inducedTorusMaps) {F F' : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ}
    (hF : D.AgreeOnCompactFields F F') :
    D.AgreeOnCompactFields (g.torusTransport r' F) (g.torusTransport r' F') := fun U hU => by
  change Conventions.signedConj _ (F (D.pullbackField r' U)) = Conventions.signedConj _ (F' (D.pullbackField r' U))
  rw [hF _ (hq.maps_fields _ hr' hU)]
theorem torusProduct_congr (hq : g.TorusGroupQuotient)
    {F F' : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ} (hF : D.AgreeOnCompactFields F F') :
    D.AgreeOnCompactFields (g.torusProduct F) (g.torusProduct F') := fun U hU => by
  unfold ReflectionGrid.torusProduct
  exact finprod_mem_congr rfl fun r' hr' => torusTransport_congr hq hr' hF U hU
theorem torusChessboardNorm_congr (hq : g.TorusGroupQuotient)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement) {F F' : (D.PeriodicLink → Matrices.ComplexMatrix2) →
    ℂ} (hF : D.AgreeOnCompactFields F F') : g.torusChessboardNorm F = g.torusChessboardNorm F' := by
  unfold ReflectionGrid.torusChessboardNorm; rw [periodicExpectation_congr D hW (torusProduct_congr hq hF)]
end EvaluationMaps
variable {D : ChessboardSetup}
theorem torusChessboardNorm_conj (g : ReflectionGrid D) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    g.torusChessboardNorm F = g.torusChessboardNorm (fun U => starRingEnd ℂ (F U)) := by
  have hprod : g.torusProduct (fun U => starRingEnd ℂ (F U)) = fun U => starRingEnd ℂ (g.torusProduct F U) := by
    funext U; unfold ReflectionGrid.torusProduct
    rw [← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem]
    refine Eq.trans ?_ ((starRingEnd ℂ).toMonoidHom.map_finprod_of_injective
      (starRingEnd ℂ).injective (fun s : g.inducedTorusMaps => g.torusTransport s F U)).symm
    apply finprod_congr; intro s
    by_cases hs : g.torusSign s = 1 <;>
      simp [ReflectionGrid.torusTransport, Conventions.signedConjFun, Conventions.signedConj,
        ChessboardSetup.pullbackObservable, hs]
  unfold ReflectionGrid.torusChessboardNorm ChessboardSetup.periodicExpectation PeriodicLattice.gibbsExpectation
  rw [hprod, integral_conj, Complex.norm_conj]
theorem proof (hArith : ReflectionGridArithmetic.Statement)
    (hSigns : CellsBlocksAndSigns.Statement) (hLift : LiftingRules.Statement)
    (hGrid : GridBasicProperties.Statement) (hF : CellFamiliesInTransferSetup.Estimate)
    (hE : PeriodExpectation.Statement)
    (hWilson : PeriodicLattice.WilsonWeightGaugeInvariance.statement) : Statement := fun D g hside => by
  obtain ⟨hcoord, hrules, hrest⟩ := hGrid D g
  obtain ⟨hind, hgrp, -⟩ := hrest hside
  obtain ⟨hsame, hblocks⟩ := hSigns D g hside
  obtain ⟨-, harith⟩ := hArith D
  have h : GridFacts g := ⟨hcoord.unique_map, hind, hgrp, (hLift D).2, hblocks⟩
  obtain ⟨⟨hn, he, h2, hp⟩, hB⟩ := harith g hside
  let v : EvenIndexVector := ⟨fun _ => g.cellsPerTorusSide, fun _ => h2, fun _ => he⟩
  let O : CoupledGrid := ⟨D, g⟩
  have hidx : g.blockIndices 0 = v.indexBox := by
    ext k
    simp only [ReflectionGrid.blockIndices, Set.mem_ofPred_eq, Finset.mem_coe,
      EvenIndexVector.indexBox, Fintype.mem_piFinset, Finset.mem_Ico, Pi.zero_apply, zero_add, v]
    exact forall_congr' fun μ => by omega
  have hc := (hB 0).trans (congrArg (g.cell '' ·) hidx)
  have hprod {M : Type} [CommMonoid M] (G : Set AmbientSpace → M) :
      ∏ᶠ S ∈ g.cellsWithin (g.block 0), G S = ∏ k ∈ v.indexBox, G (g.cell k) := by
    rw [hc, finprod_mem_image (ReflectionGrid.cell_injective g).injOn, finprod_mem_coe_finset]
  let Z := (O.periodSubgroupOf v).partitionFunction
  obtain ⟨hZ₀, hZ⟩ := hE D (O.periodSubgroupOf v) hp; change 0 < Z at hZ₀
  -- Normalize arbitrary families and reflected copies by the same partition function.
  have hB0 : g.block 0 ∈ g.blocks := ⟨0, rfl⟩
  have hscale (G : Set AmbientSpace → D.GaugeField → ℂ) (hG : O.IsCellFamily v (fun k => G (g.cell k)))
      {H : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ}
      (he : D.AgreeOnCompactFields (D.liftedObservable (fun U => ∏ᶠ S ∈ g.cellsWithin (g.block 0), G S U)) H) :
      D.periodicExpectation H = O.cellFamilyIntegral v (fun k => G (g.cell k)) / (Z : ℂ) := by
    rw [← periodicExpectation_congr D hWilson he]; simp only [hprod]
    have hb := ChessboardEstimateAndSubadditivity.isBoundedObservable_finset_prod v.indexBox (fun k => G
      (g.cell k)) fun k hk => ChessboardEstimateAndSubadditivity.isBoundedObservable_of_mem_cellObservables (hG k hk)
    rw [← liftedExpectation_eq D hb.1]; exact hZ _ hb
  have hcopies {S} (hS : S ∈ g.cellSet) {F : D.GaugeField → ℂ} (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
    D.periodicExpectation (g.torusProduct (D.liftedObservable F)) = O.chessboardPartitionOn v S F /
    (Z : ℂ) := hscale (fun T => g.transportTo S T F) (fun k _ => (hrules S hS _ ⟨k, rfl⟩ _ ⟨k, rfl⟩ F hF).1)
    (fun U hU => productOfTransports_liftedObservable h hB0 hS F hU)
  obtain ⟨hpos, hbound⟩ := (hF O).2 v
  have hc1 (S) (hS : S ∈ g.cellSet) (F) (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
      (D.periodicExpectation (g.torusProduct (D.liftedObservable F))).im = 0 ∧
      0 ≤ (D.periodicExpectation (g.torusProduct (D.liftedObservable F))).re := by
    rw [hcopies hS hF, Complex.div_ofReal_im, Complex.div_ofReal_re, (hpos S hS F hF).1, zero_div]
    exact ⟨rfl, div_nonneg (hpos S hS F hF).2 hZ₀.le⟩
  have hlinks (S) (hS : S ∈ g.cellSet) := projLink_on_cell g (hLift D).1 hsame hside hS
  let N (S) (F) := (O.chessboardPartitionOn v S F / (Z : ℂ)).re ^ (1 / g.cellsAcross ^ 4)
  have hnorm (S) (hS : S ∈ g.cellSet) (F) (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
      N S F = g.torusChessboardNorm (D.liftedObservable F) := by
    obtain ⟨him, hre⟩ := hc1 S hS F hF
    rw [ReflectionGrid.torusChessboardNorm, ← FamilyChessboardBound.re_eq_norm_of_im_eq_zero _ him hre, hcopies hS hF]
  refine ⟨fun S hS F hF => liftedObservable_mem (hlinks S hS).1 hF, fun S hS F' hF' => exists_liftedObservable
    (hlinks S hS).2 hF', fun S hS S' hS' F _ U hU => transportTo_liftedObservable h hS hS' hU F, fun w hw S hS F hF =>
    ?_, fun B hB S hS F _ U hU => productOfTransports_liftedObservable h hB hS F hU, fun C hC F hF => ?_, ?_⟩
  · have e : w = v := EvenIndexVector.ext (funext fun μ => Int.cast_injective (α := ℝ) ((hw μ).trans hn))
    simpa only [e] using hcopies hS hF
  · obtain ⟨S, hS, rfl⟩ := hC; obtain ⟨F₀, hF₀, hagree⟩ := exists_liftedObservable (hlinks S hS).2 hF
    have htorus := periodicExpectation_congr D hWilson (torusProduct_congr hgrp hagree)
    have hpos' := hc1 S hS F₀ hF₀; rw [htorus] at hpos'
    refine ⟨hpos'.1, hpos'.2, fun C' hC' => ?_, torusChessboardNorm_conj g F⟩
    · obtain ⟨S', hS', rfl⟩ := hC'; have hmem := (hrules S hS S' hS' S' hS' F₀ hF₀).1
      have hcarr := (torusCarrier_spec hgrp (C := D.proj '' S) (C' := D.proj '' S') ⟨_, hS, rfl⟩ ⟨_, hS', rfl⟩).1
      have e1 : g.torusChessboardNorm (g.torusTransportTo (D.proj '' S) (D.proj '' S') F) = g.torusChessboardNorm
        (D.liftedObservable (g.transportTo S S' F₀)) := torusChessboardNorm_congr hgrp hWilson fun U hU =>
        ((torusTransport_congr hgrp hcarr hagree U hU).symm).trans (transportTo_liftedObservable h hS hS' hU F₀).symm
      have en : N S' (g.transportTo S S' F₀) = N S F₀ := by
        have e : O.chessboardPartitionOn v S' (g.transportTo S S' F₀) = O.chessboardPartitionOn v S F₀ :=
          congrArg (O.cellFamilyIntegral v) (funext fun k => (hrules S hS S' hS' _ ⟨k, rfl⟩ F₀ hF₀).2.2.1)
        simp only [N, e]
      rw [e1, ← hnorm S' hS' _ hmem, en, hnorm S hS F₀ hF₀]; exact torusChessboardNorm_congr hgrp hWilson hagree
  · intro ι e F hF; let E := ((hblocks _ hB0).equiv _).trans e.symm
    have hex : ∀ S, ∀ hS : S ∈ g.cellsWithin (g.block 0), ∃ F₀ : D.GaugeField → ℂ,
        F₀ ∈ ReflectionGrid.cellObservables (D := D) S ∧
          D.AgreeOnCompactFields (D.liftedObservable F₀) (F (E ⟨S, hS⟩)) := fun S hS => by
      have hmem := hF (E ⟨S, hS⟩); unfold E at hmem
      rw [Equiv.trans_apply, e.apply_symm_apply] at hmem; exact exists_liftedObservable (hlinks S hS.1).2 hmem
    choose! Fam hFam using hex
    have e1 : D.AgreeOnCompactFields
        (D.liftedObservable (fun U => ∏ᶠ S ∈ g.cellsWithin (g.block 0), Fam S U))
        (fun U => ∏ᶠ i, F i U) := fun U hU => by
      change (∏ᶠ S ∈ g.cellsWithin (g.block 0), Fam S (D.liftField U)) = ∏ᶠ i, F i U
      rw [← finprod_set_coe_eq_finprod_mem, ← finprod_comp_equiv E]
      exact finprod_congr fun S => (hFam S.1 S.2).2 U hU
    have e2 : (∏ᶠ S ∈ g.cellsWithin (g.block 0), N S (Fam S)) = ∏ᶠ i, g.torusChessboardNorm (F i) := by
      rw [← finprod_set_coe_eq_finprod_mem, ← finprod_comp_equiv E]
      exact finprod_congr fun S => (hnorm S.1 S.2.1 _ (hFam S.1 S.2).1).trans
        (torusChessboardNorm_congr hgrp hWilson (hFam S.1 S.2).2)
    have hf : O.IsCellFamily v (fun k => Fam (g.cell k)) := fun k hk => (hFam (g.cell k) (hc.symm ▸ ⟨k, hk, rfl⟩)).1
    have hb := hbound _ hf
    have hw : ((∏ μ, v.coord μ : ℤ) : ℝ) = g.cellsAcross ^ 4 := by simp [v, Finset.prod_const, hn]
    have hzprod : ∏ _k ∈ v.indexBox, Z ^ (1 / g.cellsAcross ^ 4) = Z := by
      rw [Finset.prod_const, EvenIndexVector.indexBox, Fintype.card_piFinset]
      simp only [Int.card_Ico, sub_zero, v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, hn]
      have hcast : ((g.cellsPerTorusSide.toNat ^ 4 : ℕ) : ℝ) = (g.cellsPerTorusSide : ℝ) ^ 4 := by
        rw [Nat.cast_pow, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [← hcast]; exact Real.rpow_inv_natCast_pow hZ₀.le (pow_ne_zero 4 (by omega))
    unfold CoupledGrid.ChessboardBoundForFamily at hb; rw [hw] at hb
    rw [hscale Fam hf e1, ← e2, hprod (fun S => N S (Fam S)), norm_div, Complex.norm_real, Real.norm_of_nonneg hZ₀.le]
    refine (div_le_div_of_nonneg_right hb hZ₀.le).trans_eq ?_; rw [← hzprod, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun k hk => by
      unfold N; rw [Complex.div_ofReal_re, Real.div_rpow (hpos _ ⟨k, rfl⟩ _ (hf k hk)).2 hZ₀.le]

open MirrorGridsAllSides
theorem norm_transport (hG : MirrorGridFacts) (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement)
    {D : ChessboardSetup} {g : ReflectionGrid D} (hside : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    {S T : Set AmbientSpace} (hS : S ∈ g.cellSet) (hT : T ∈ g.cellSet)
    {F : D.GaugeField → ℂ} (hF : F ∈ ReflectionGrid.cellObservables (D := D) S) :
    g.torusChessboardNorm (D.liftedObservable (g.transportTo S T F)) = g.chessboardNormOfCell S F := by
  have hr := hG.reduction D g hside
  have hQ := ((hG.basic D g).torus hside).2.1
  have hs : D.proj '' S ∈ g.torusCellSet := ⟨_, hS, rfl⟩
  rw [ReflectionGrid.chessboardNormOfCell,
    g.chessboardNorm_eq_torusChessboardNorm (ChessboardAllSides.image_bijOn hQ hs)]
  exact (torusChessboardNorm_congr hQ hW (hr.transports _ hS _ hT F hF)).trans
    ((hr.positivity _ hs _ (hr.lifted S hS F hF)).2.2.1 _ ⟨_,hT,rfl⟩)
end YangMills.Construction.ChessboardTori.TorusReduction
