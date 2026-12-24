import YangMills.Expansion.FreeEnergy.ChessboardOnABareGrid
import YangMills.Flow.WilsonsMeasureOnTheFieldsOfATorusProof
import YangMills.Gibbs.Chessboard.ChessboardEstimateOnMirrorGridsProof
open MeasureTheory Set
noncomputable section
namespace YangMills.Construction.CellWindows
open ChessboardTori TorusFields MirrorGridsAllSides ChessboardGrids
open InfiniteLattice (AmbientSpace)

structure BareGridCoordinates (D : ChessboardSetup) (g : ReflectionGrid D) (G : MirrorGrid) (n : ℕ) : Prop where
  size : n = 2 * D.L ^ ((D.m : ℕ) + (D.K : ℕ))
  side : g.cellSide = (G.side : ℝ) * D.mesh
  origin : ∀ i, g.origin i = ((G.offset i : ℝ) + 1 / 2) * D.mesh

private def natToInt (c : Fin 4 → ℕ) : Fin 4 → ℤ := fun i => (c i : ℤ)

private def scaledSite (D : ChessboardSetup) (z : Fin 4 → ℤ) : AmbientSpace := fun i => (z i : ℝ) * D.mesh

private theorem proj_scaledSite {D : ChessboardSetup} {n : ℕ} [NeZero n]
    (h : (n : ℝ) * D.mesh = PeriodicLattice.torusSide D.L D.m) (z : Fin 4 → ℤ) : D.proj (scaledSite D z) =
      (ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ) (siteOfInt z : TorusSite n) : D.Torus) :=
  congrArg (fun x : PeriodicLattice.Site D.L D.m ((D.K : ℕ) : ℤ) => (x : D.Torus))
    (QuaternionWilson.projectPoint_latticePointOfInt h z)

variable {D : ChessboardSetup} {g : ReflectionGrid D} {G : MirrorGrid} {n : ℕ} [NeZero n]

theorem BareGridCoordinates.period (h : BareGridCoordinates D g G n) :
    (n : ℝ) * D.mesh = PeriodicLattice.torusSide D.L D.m :=
  (ClusterExpansionOfAStep.periodicSite_period_length h.size D.isAdmissible.pos).symm

private theorem BareGridCoordinates.period_cells (h : BareGridCoordinates D g G n) (hf : G.Compatible n) :
    PeriodicLattice.torusSide D.L D.m = (((n / G.side : ℕ) : ℤ) : ℝ) * g.cellSide := by
  have hdiv := (dvd_mul_left G.side 2).trans hf.two_mul_side_dvd
  rw [← h.period, h.side, Int.cast_natCast, ← mul_assoc, mul_comm _ (G.side : ℝ),
    ← Nat.cast_mul, Nat.mul_div_cancel' hdiv]

theorem BareGridCoordinates.site_mem_torusCellInterior (h : BareGridCoordinates D g G n)
    (hf : G.Compatible n) {c : Fin 4 → ℕ} {x : TorusSite n} (hx : x ∈ G.cellSites n c) :
    (ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ) x : D.Torus) ∈
      g.torusCellInterior (D.proj '' g.cell (natToInt c)) := by
  let q (i) := (x i - ((G.offset i + 1 : ℤ) : ZMod n)).val
  let z (i) := G.offset i + 1 + (q i : ℤ)
  have hz : siteOfInt z = x := funext fun i => by
    simp only [siteOfInt, z, Int.cast_add, Int.cast_natCast]; unfold q
    rw [ZMod.natCast_zmod_val, Int.cast_add]; abel
  rw [ChessboardBoundOnReflectionGrids.torusCellInterior_proj_image (h.period_cells hf)]
  refine ⟨scaledSite D z, ?_, by rw [proj_scaledSite h.period, hz]⟩
  rw [MirrorGridsAllSides.WallPreserving.interior_cell g]
  intro i _; have ha := Nat.div_add_mod (q i) G.side
  have hq : q i / G.side = c i := congrFun (Finset.mem_filter.mp hx).2 i; rw [hq] at ha
  have hb := Nat.mod_lt (q i) hf.side_pos
  have hlo : (G.side : ℝ) * c i ≤ q i := by exact_mod_cast (show G.side * c i ≤ q i by omega)
  have hhi : (q i : ℝ) + 1 ≤ G.side * (c i : ℝ) + G.side := by
    exact_mod_cast (show q i + 1 ≤ G.side * c i + G.side by omega)
  simp only [scaledSite, z, h.origin, h.side, natToInt]; push_cast
  constructor <;> nlinarith [D.mesh_pos, mul_le_mul_of_nonneg_right hlo D.mesh_pos.le,
    mul_le_mul_of_nonneg_right hhi D.mesh_pos.le]

private def integerTransport (G : MirrorGrid) (j : Fin 4 → ℕ) (z : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => (G.copyIsometry j).axisSign i * z i + (G.copyIsometry j).offset i

theorem BareGridCoordinates.scaledSite_transport (h : BareGridCoordinates D g G n) (c j : Fin 4 → ℕ) (z : Fin 4 → ℤ) :
    CellsBlocksAndSigns.transportMap g (natToInt c) (natToInt c + natToInt j) (scaledSite D z) =
      scaledSite D (integerTransport (G.recentre c) j z) := funext fun i => by
  have hp : Even (j i : ℤ) ↔ MirrorGrid.cellParity j i = false := by
    simp only [Int.even_iff, MirrorGrid.cellParity, decide_eq_false_iff_not]; omega
  simp only [CellsBlocksAndSigns.transportMap_apply, scaledSite, integerTransport, MirrorGrid.copyIsometry,
    MirrorGrid.recentre, h.side, h.origin, Pi.add_apply, natToInt, add_sub_cancel_left, hp]
  cases ht : MirrorGrid.cellParity j i <;> simp [ht] <;> ring

open ClusterExpansionOfAStep (unitQuaternionEquivSpecialUnitary)
open Matrices

private def readUnit (z : ComplexMatrix2) : ComplexMatrix2.specialUnitary :=
  Function.extend Subtype.val id (fun _ => 1) z

private theorem measurable_readUnit : Measurable readUnit := by
  have h : IsClosed (ComplexMatrix2.specialUnitary : Set ComplexMatrix2) :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ComplexMatrix2.specialUnitary)).isClosed
  have he : MeasurableEmbedding (fun z : ComplexMatrix2.specialUnitary => (z : ComplexMatrix2)) :=
    Topology.IsClosedEmbedding.measurableEmbedding h.isClosedEmbedding_subtypeVal
  exact he.measurable_extend measurable_id measurable_const

private theorem readUnit_coe (z : ComplexMatrix2.specialUnitary) : readUnit z.val = z :=
  Subtype.coe_injective.extend_apply id (fun _ => (1 : ComplexMatrix2.specialUnitary)) z

private def forwardLink (D : ChessboardSetup) (x : TorusSite n) (μ : Fin 4) : D.PeriodicLink :=
  PeriodicLattice.Bond.forwardFrom (ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ) x) μ

private def fieldFromCell (C : Set D.Torus) (u : g.torusCellLinks C → ComplexMatrix2.specialUnitary) : TorusField n :=
  open Classical in fun x μ => if h : forwardLink D x μ ∈ g.torusCellLinks C then
    unitQuaternionEquivSpecialUnitary.symm (u ⟨forwardLink D x μ, h⟩) else 1

private theorem measurable_fieldFromCell (C : Set D.Torus) : Measurable (fieldFromCell (g := g) (n := n) C) := by
  classical
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun μ => ?_
  by_cases h : forwardLink D (n := n) x μ ∈ g.torusCellLinks C
  · simp only [fieldFromCell, dite_eq_left h]
    exact (map_continuous unitQuaternionEquivSpecialUnitary.symm).measurable.comp (measurable_pi_apply _)
  · simp only [fieldFromCell, dite_eq_right h]; exact measurable_const

private def liftedCellObservable (C : Set D.Torus) (F : TorusField n → ℝ) (U : D.PeriodicLink → ComplexMatrix2) : ℂ :=
  F (fieldFromCell (g := g) C fun b => readUnit (U b.1))

theorem liftedCellObservable_mem (C : Set D.Torus) {F : TorusField n → ℝ} (hF : Measurable F)
    (hB : ∃ b, ∀ W, |F W| ≤ b) : liftedCellObservable (g := g) C F ∈ g.torusCellObservables C := by
  obtain ⟨b, hb⟩ := hB
  refine ⟨fun u => (F (fieldFromCell (g := g) C u) : ℂ),
    Complex.measurable_ofReal.comp (hF.comp (measurable_fieldFromCell C)), ⟨b, fun u => ?_⟩, fun U => ?_⟩
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (fieldFromCell (g := g) C u)
  · unfold liftedCellObservable
    have hRead : (fun b : g.torusCellLinks C => readUnit (U.1 b.1)) = g.torusCellRestrict C U :=
      funext fun e => readUnit_coe (g.torusCellRestrict C U e)
    rw [hRead]

theorem measurable_liftedCellObservable (C : Set D.Torus) {F : TorusField n → ℝ} (hF : Measurable F) :
    Measurable (liftedCellObservable (g := g) C F) :=
  Complex.measurable_ofReal.comp (hF.comp ((measurable_fieldFromCell C).comp
    (measurable_pi_iff.mpr fun e => measurable_readUnit.comp (measurable_pi_apply e.1))))

-- It suffices to read the positive links correctly. This applies both
-- before transport and after pulling back along a mirror isometry.
private theorem liftedCellObservable_of_links {c : Fin 4 → ℕ} {F : TorusField n → ℝ} (h : BareGridCoordinates D g G n)
    (hf : G.Compatible n) (hF : DependsOnBondsIn (G.cellSites n c) F) (U : D.PeriodicLink → ComplexMatrix2)
    (W : TorusField n) (hr : ∀ x μ, readUnit (U (forwardLink D x μ)) = unitQuaternionEquivSpecialUnitary (W x μ)) :
    liftedCellObservable (g := g) (D.proj '' g.cell (natToInt c)) F U = (F W : ℂ) := by
  unfold liftedCellObservable; congr 1
  refine hF _ _ fun b hb hb' => ?_
  have hlink : forwardLink D b.1 b.2 ∈ g.torusCellLinks (D.proj '' g.cell (natToInt c)) := by
    refine ⟨h.site_mem_torusCellInterior hf hb, ?_⟩
    change ((ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ) b.1 +
      PeriodicLattice.unitStep D.L D.m (D.K : ℕ) b.2 : PeriodicLattice.Site D.L D.m (D.K : ℕ)) : D.Torus) ∈ _
    rw [← ClusterExpansionOfAStep.periodicSite_add_unitStep h.size D.isAdmissible.pos]
    exact h.site_mem_torusCellInterior hf hb'
  rw [fieldFromCell, dite_eq_left hlink, hr, unitQuaternionEquivSpecialUnitary.symm_apply_apply]

private theorem readGaugeForward (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n)
    (W : TorusField n) (x : TorusSite n) (μ : Fin 4) :
    readUnit (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W (forwardLink D x μ)) =
      unitQuaternionEquivSpecialUnitary (W x μ) := by
  rw [forwardLink, hFields.gaugeField_forwardFrom,
    ← ClusterExpansionOfAStep.coe_unitQuaternionEquivSpecialUnitary, readUnit_coe]

private theorem mapSite_siteOfInt_transport (G : MirrorGrid) (j : Fin 4 → ℕ) (z : Fin 4 → ℤ) :
    (G.copyIsometry j).mapSite (siteOfInt z : TorusSite n) = siteOfInt (integerTransport G j z) :=
  funext fun i => by simp [TorusIsometry.mapSite, integerTransport, siteOfInt, MirrorGrid.copyIsometry]

theorem BareGridCoordinates.exists_siteTransport (h : BareGridCoordinates D g G n)
    (hT : g.DescendsToTorus) (hC : g.ReflectionGroupCoordForm) (c j : Fin 4 → ℕ) :
    ∃ s ∈ g.inducedTorusMaps, s '' (D.proj '' g.cell (natToInt c)) = D.proj '' g.cell (natToInt c + natToInt j) ∧
      ∀ x : TorusSite n, s (ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ) x) =
          (ClusterExpansionOfAStep.periodicLatticeSite D.L D.m (D.K : ℕ)
            (((G.recentre c).copyIsometry j).mapSite x) : D.Torus) := by
  obtain ⟨r, hr, hmap, himg⟩ := CellsBlocksAndSigns.exists_mem_reflectionGroup_transport g hC
    (natToInt c) (natToInt c + natToInt j)
  obtain ⟨s, hs⟩ := hT r hr; refine ⟨s, ⟨r, hr, hs⟩, ?_, fun x => ?_⟩
  · rw [← Set.image_comp, ← hs, Set.image_comp, himg]
  · let z : Fin 4 → ℤ := fun i => (x i).cast; have hx : siteOfInt z = x := funext fun i => by simp [z, siteOfInt]
    rw [← hx, ← proj_scaledSite h.period, mapSite_siteOfInt_transport, ← proj_scaledSite h.period]
    have e := congrFun hs.symm (scaledSite D z)
    change s (D.proj (scaledSite D z)) = D.proj (r (scaledSite D z)) at e
    rwa [hmap, h.scaledSite_transport] at e


private def projectedCell (D : ChessboardSetup) (g : ReflectionGrid D) (k : Fin 4 → ℤ) : g.torusCellSet :=
  ⟨D.proj '' g.cell k, ⟨g.cell k, ⟨k, rfl⟩, rfl⟩⟩

private theorem BareGridCoordinates.num_cells (h : BareGridCoordinates D g G n) (hf : G.Compatible n) :
    ((G.cellIndices n).card : ℝ) = g.cellsAcross ^ 4 := by
  rw [ReflectionGrid.cellsAcross, h.period_cells hf, Int.cast_natCast, mul_div_cancel_right₀ _ g.cellSide_pos.ne']
  simp [MirrorGrid.cellIndices, Fintype.card_piFinset]

open scoped Classical
private theorem BareGridCoordinates.projectedCell_bijective (h : BareGridCoordinates D g G n)
    (hf : G.Compatible n) (hQ : g.TorusGroupQuotient) (a : Fin 4 → ℤ) :
    Function.Bijective (fun k : G.cellIndices n => projectedCell D g (a + natToInt k.1)) := by
  have hdiv := (dvd_mul_left G.side 2).trans hf.two_mul_side_dvd
  have hN : 0 < n / G.side := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hdiv) hf.side_pos
  have hidx (k : Fin 4 → ℕ) : k ∈ G.cellIndices n ↔ ∀ i, k i < n / G.side := by
    simp only [MirrorGrid.cellIndices, Fintype.mem_piFinset, Finset.mem_range]
  have hpos : (0 : ℤ) < ((n / G.side : ℕ) : ℤ) := by exact_mod_cast hN
  refine (Nat.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨k, rfl⟩, rfl⟩
    choose r q hr hr' hq using fun i => CellsBlocksAndSigns.exists_mod_decomp hpos 0 (k i - a i)
    refine ⟨⟨fun i => (r i).toNat, (hidx _).2 fun i => ?_⟩, Subtype.ext ?_⟩
    · have := hr' i; omega
    · refine (CellsBlocksAndSigns.proj_image_cell_eq_iff (h.period_cells hf)).mpr ⟨q, funext fun i => ?_⟩
      simp only [CellsBlocksAndSigns.shiftIndex, Pi.add_apply, natToInt, Int.toNat_of_nonneg (hr i)]
      linarith [hq i]
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact_mod_cast (h.num_cells hf).trans hQ.card_cells.symm

private theorem readGaugeBackward (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n)
    (W : TorusField n) (x : TorusSite n) (μ : Fin 4) :
    readUnit (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W (forwardLink D x μ).opposite) =
      unitQuaternionEquivSpecialUnitary ((W x μ)⁻¹) := by
  let U : PeriodicLattice.CompactGaugeField D.L D.m ((D.K : ℕ) : ℤ) :=
    ⟨_, hFields.range_gaugeField ▸ Set.mem_range_self W⟩
  have hAt (e : D.PeriodicLink) : readUnit (U.1 e) = U.linkValue e := readUnit_coe (U.linkValue e)
  change readUnit (U.1 (forwardLink D x μ).opposite) = _
  rw [hAt, PeriodicLattice.CompactGaugeField.linkValue_opposite, ← hAt, map_inv]
  exact congrArg Inv.inv (readGaugeForward hFields W x μ)

private theorem BareGridCoordinates.torusTransport_copy
    {c j : Fin 4 → ℕ} {F : TorusField n → ℝ} (h : BareGridCoordinates D g G n)
    (hf : G.Compatible n) (hT : g.DescendsToTorus) (hQ : g.TorusGroupQuotient) (hC : g.ReflectionGroupCoordForm)
    (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n)
    (hF : DependsOnBondsIn (G.cellSites n c) F) (W : TorusField n) :
    g.torusTransportTo (projectedCell D g (natToInt c)).1 (projectedCell D g (natToInt c + natToInt j)).1
      (liftedCellObservable (g := g) (projectedCell D g (natToInt c)).1 F)
      (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W) = ((G.recentre c).cellCopy F j W : ℂ) := by
  let k := natToInt c
  obtain ⟨s, hs, hCell, hsite⟩ := h.exists_siteTransport hT hC c j
  let P := ClusterExpansionOfAStep.periodicLatticeSite (n := n) D.L D.m (D.K : ℕ)
  let r := (G.recentre c).copyIsometry j
  have hStep (x : TorusSite n) (μ : Fin 4) : P (x + unitStep n μ) = P x + PeriodicLattice.unitStep D.L D.m
    (D.K : ℕ) μ := ClusterExpansionOfAStep.periodicSite_add_unitStep h.size D.isAdmissible.pos x μ
  change g.torusTransportTo (D.proj '' g.cell k) (D.proj '' g.cell (k + natToInt j)) _ _ = _
  have hM : D.proj '' g.cell k ∈ g.torusCellSet := (projectedCell D g k).2
  rw [← hCell, ChessboardBoundOnReflectionGrids.torusTransportTo_image hQ hM hs]
  have hCopy : liftedCellObservable (g := g) (D.proj '' g.cell k) F (D.pullbackField s
    (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W)) = ((G.recentre c).cellCopy F j W : ℂ) := by
    refine liftedCellObservable_of_links h hf hF _ (r.pullField W) fun x μ => ?_
    have hSource : s ((forwardLink D x μ).source : D.Torus) = (P (r.mapSite x) : D.Torus) := hsite x
    have hTarget : s ((forwardLink D x μ).target : D.Torus) = (P (r.mapSite (x + unitStep n μ)) : D.Torus) := by
      change s (((P x + PeriodicLattice.unitStep D.L D.m (D.K : ℕ) μ) :
        PeriodicLattice.Site D.L D.m ((D.K : ℕ) : ℤ)) : D.Torus) = _
      rw [← hStep]; exact hsite _
    have hImage (b' : D.PeriodicLink) (hSrc : (b'.source : D.Torus) = s ((forwardLink D x μ).source : D.Torus))
        (hTrg : (b'.target : D.Torus) = s ((forwardLink D x μ).target : D.Torus)) :
        D.imageLink s (forwardLink D x μ) = b' := by
      have hE := Classical.epsilon_spec (p := fun e : D.PeriodicLink =>
        (e.source : D.Torus) = s ((forwardLink D x μ).source : D.Torus) ∧
        (e.target : D.Torus) = s ((forwardLink D x μ).target : D.Torus)) ⟨b', hSrc, hTrg⟩
      exact PeriodicLattice.Bond.ext (Subtype.ext (hE.1.trans hSrc.symm)) (Subtype.ext (hE.2.trans hTrg.symm))
    have hay : r.axisPerm.symm μ = μ := rfl
    rcases r.axisSign_unit μ with hrs | hrs
    · have hMove : r.mapSite (x + unitStep n μ) = r.mapSite x + unitStep n μ := by
        simpa [hay, hrs] using r.mapSite_add_scaled_unitStep x μ (1 : ZMod n)
      have hbEq : D.imageLink s (forwardLink D x μ) = forwardLink D (r.mapSite x) μ := by
        refine hImage _ hSource.symm ?_; rw [hTarget, hMove, hStep]; rfl
      simp only [ChessboardSetup.pullbackField, hbEq, readGaugeForward hFields,
        TorusIsometry.pullField, hay, hrs, if_true]
    · have hMove : r.mapSite (x + unitStep n μ) = r.mapSite x - unitStep n μ := by
        simpa [hay, hrs, sub_eq_add_neg] using r.mapSite_add_scaled_unitStep x μ (1 : ZMod n)
      have hbEq : D.imageLink s (forwardLink D x μ) = (forwardLink D (r.mapSite x - unitStep n μ) μ).opposite := by
        refine hImage _ ?_ ?_
        · rw [hSource]
          change ((P (r.mapSite x - unitStep n μ) + PeriodicLattice.unitStep D.L D.m (D.K : ℕ) μ :
              PeriodicLattice.Site D.L D.m ((D.K : ℕ) : ℤ)) : D.Torus) = (P (r.mapSite x) : D.Torus)
          rw [← hStep, sub_add_cancel]
        · rw [hTarget, hMove]; rfl
      have hNeg : r.axisSign μ ≠ 1 := by rw [hrs]; decide
      simp only [ChessboardSetup.pullbackField, hbEq, readGaugeBackward hFields,
        TorusIsometry.pullField, hay, if_neg hNeg]
  change Conventions.signedConj (g.torusSign s) (liftedCellObservable (g := g) (D.proj '' g.cell k) F
    (D.pullbackField s (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W))) = _
  rw [hCopy]
  by_cases hSign : g.torusSign s = 1 <;> simp [Conventions.signedConj, hSign]


open WeightedResponses (wilsonLaw)

private theorem BareGridCoordinates.expectation_real
    (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n) {A : Finset (Fin 4 → ℕ)}
    (F : ↥A → (D.PeriodicLink → ComplexMatrix2) → ℂ) (H : (Fin 4 → ℕ) → TorusField n → ℝ) (hm : ∀ i, Measurable (F i))
    (hF : ∀ i W, F i (ClusterExpansionOfAStep.gaugeFieldOfTorusField D.L D.m (D.K : ℕ) W) = (H i.1 W : ℂ)) :
    D.periodicExpectation (fun U => ∏ i, F i U) = ((∫ W, ∏ i ∈ A, H i W ∂wilsonLaw D.β n) : ℝ) := by
  have hprod : Measurable (fun U => ∏ i, F i U) := Finset.measurable_prod _ fun i _ => hm i
  unfold ChessboardSetup.periodicExpectation PeriodicLattice.gibbsExpectation
  rw [QuaternionWilson.wilsonGibbsMeasure_eq_map hFields, integral_map hFields.measurable_gaugeField.aemeasurable
    hprod.aestronglyMeasurable, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only
  rw [Complex.ofReal_prod, ← Finset.prod_coe_sort A (fun i => (H i W : ℂ))]
  exact Finset.prod_congr rfl fun i _ => hF i W

private theorem BareGridCoordinates.finprod_cells_add (h : BareGridCoordinates D g G n) (hf : G.Compatible n)
    (hQ : g.TorusGroupQuotient) (a : Fin 4 → ℤ) {α : Type*} [CommMonoid α] (f : g.torusCellSet → α) :
    (∏ᶠ C, f C) = ∏ k : G.cellIndices n, f (projectedCell D g (a + natToInt k.1)) := by
  let e := Equiv.ofBijective _ (h.projectedCell_bijective hf hQ a)
  rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype]; rfl

private theorem BareGridCoordinates.norm_eq (h : BareGridCoordinates D g G n) (hf : G.Compatible n)
    (hT : g.DescendsToTorus) (hQ : g.TorusGroupQuotient) (hC : g.ReflectionGroupCoordForm)
    (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n) {c : Fin 4 → ℕ} {F : TorusField n → ℝ}
    (hm : Measurable F) (hn : ∀ W, 0 ≤ F W) (hF : DependsOnBondsIn (G.cellSites n c) F) : g.torusChessboardNorm
    (liftedCellObservable (g := g) (projectedCell D g (natToInt c)).1 F) = G.chessboardNormAt D.β n c F := by
  let k := natToInt c
  let f := liftedCellObservable (g := g) (projectedCell D g k).1 F
  have hAsCells (U : D.PeriodicLink → ComplexMatrix2) : g.torusProduct f U =
      ∏ j : G.cellIndices n, g.torusTransportTo (projectedCell D g k).1 (projectedCell D g (k + natToInt j.1)).1 f U := by
    have he := MirrorGridsAllSides.ChessboardAllSides.image_bijOn hQ (projectedCell D g k).2
    rw [← g.cellProduct_eq_torusProduct he, ReflectionGrid.cellProduct, ← finprod_set_coe_eq_finprod_mem]
    exact h.finprod_cells_add hf hQ k (fun C =>
      g.torusTransportTo (projectedCell D g k).1 C.1 f U)
  have hExpect := BareGridCoordinates.expectation_real hFields (fun j : G.cellIndices n => g.torusTransportTo
    (projectedCell D g k).1 (projectedCell D g (k + natToInt j.1)).1 f) ((G.recentre c).cellCopy F)
    (fun _ => ChessboardBoundOnReflectionGrids.measurable_torusTransport _ (measurable_liftedCellObservable _ hm))
    (fun j => h.torusTransport_copy (j := j.1) hf hT hQ hC hFields hF)
  have hNonneg : 0 ≤ ∫ W, ∏ j ∈ G.cellIndices n, (G.recentre c).cellCopy F j W ∂wilsonLaw D.β n :=
    integral_nonneg fun W => Finset.prod_nonneg fun j _ => hn _
  unfold ReflectionGrid.torusChessboardNorm MirrorGrid.chessboardNormAt MirrorGrid.chessboardNorm
  rw [show (G.recentre c).cellIndices n = G.cellIndices n from rfl]
  rw [show liftedCellObservable (g := g) (projectedCell D g (natToInt c)).1 F = f from rfl,
    funext hAsCells, hExpect, h.num_cells hf, Complex.norm_real, Real.norm_of_nonneg hNonneg]

/-- The quaternion cell estimate is the periodized estimate on the same geometric grid. -/
theorem BareGridCoordinates.chessboardEstimate (h : BareGridCoordinates D g G n) (hf : G.Compatible n)
    (hLarge : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    (hB : GridBasicProperties.Statement) (hBound : ChessboardBoundOnReflectionGrids.Statement)
    (hFields : ClusterExpansionOfAStep.TorusFieldsAreGaugeFields D.L D.m D.K n)
    (A : Finset (Fin 4 → ℕ)) (F : (Fin 4 → ℕ) → TorusField n → ℝ) (hA : A ⊆ G.cellIndices n)
    (hF : ∀ i ∈ A, IsCellFunction G n i (F i)) :
    ∫ W, ∏ i ∈ A, F i W ∂wilsonLaw D.β n ≤ ∏ i ∈ A, G.chessboardNormAt D.β n i (F i) := by
  obtain ⟨hT, hQ, _⟩ := (hB D g).torus hLarge
  have hIndexed : Function.Bijective (fun k : G.cellIndices n => projectedCell D g (natToInt k.1)) := by
    simpa only [zero_add] using h.projectedCell_bijective hf hQ 0
  let cell (i : ↥A) := projectedCell D g (natToInt i.1)
  have hi : Function.Injective cell := fun i j hij => Subtype.ext
    (congrArg (fun k : G.cellIndices n => k.1) (hIndexed.1 (a₁ := ⟨i.1, hA i.2⟩) (a₂ := ⟨j.1, hA j.2⟩) hij))
  let Φ (i : ↥A) := liftedCellObservable (g := g) (cell i).1 (F i.1)
  have hEst := (hBound D g hLarge).1 cell hi Φ fun i =>
    liftedCellObservable_mem _ (hF _ i.2).measurable (hF _ i.2).bounded
  simp only [finprod_eq_prod_of_fintype] at hEst
  have hSum := BareGridCoordinates.expectation_real hFields Φ F
    (fun i => measurable_liftedCellObservable _ (hF _ i.2).measurable)
    (fun i W => liftedCellObservable_of_links h hf (hF _ i.2).depends _ W (readGaugeForward hFields W))
  have hProd : (∏ i, g.torusChessboardNorm (Φ i)) = ∏ i ∈ A, G.chessboardNormAt D.β n i (F i) := by
    rw [← Finset.prod_coe_sort A (fun i => G.chessboardNormAt D.β n i (F i))]
    exact Finset.prod_congr rfl fun i _ =>
      h.norm_eq hf hT hQ (hB D g).coordinates hFields (hF _ i.2).measurable (hF _ i.2).nonneg (hF _ i.2).depends
  rw [hSum, hProd, Complex.norm_real, Real.norm_eq_abs] at hEst; exact (le_abs_self _).trans hEst

end YangMills.Construction.CellWindows
end
