import YangMills.Gibbs.Chessboard.IsometriesThatKeepTheFacePlanesAtEveryMirrorGridProof
import YangMills.Gibbs.Chessboard.InducedSlabIsometries
import YangMills.Gibbs.Chessboard.TraceFormula
noncomputable section
open Set MeasureTheory
open scoped ComplexOrder

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
/-- On translated copies the same slab function works for every even period. -/
def CoupledGrid.AlternatingPartitions (O : CoupledGrid) : Prop := ∀ (P : O.EvenTransverseSection) S, S ∈
    O.grid.cellSet → ∀ F ∈ ReflectionGrid.cellObservables (D := O.toChessboardSetup) S,
    ∃ Φ, P.transferSetup.IsBoundedMeasurable Φ ∧ ∀ (m : SlabCount) (hm : Even (m : ℕ)),
    O.chessboardPartitionOn (P.cellCounts m hm) S F = P.transferSetup.alternatingSlabIntegral m hm Φ
def CellFamiliesInTransferSetup.Estimate : Prop := ∀ O : CoupledGrid, O.AlternatingPartitions ∧
    ∀ n : EvenIndexVector, O.ChessboardPartitionsNonneg n ∧ ∀ F, O.IsCellFamily n F → O.ChessboardBoundForFamily n F

namespace TransferSetupCellFamilies
section Factorization
variable {D : ChessboardSetup}
variable (T : TransferSetup D)
theorem exists_sliceTime_of_mem_interior (k : Fin 4 → ℤ) {x : InfiniteLattice.LatticePoint D.mesh}
    (hx : (x : AmbientSpace) ∈ interior (T.grid.cell k)) : ∃ J : ℤ, 1 ≤ J ∧ J ≤ (T.ratioNat : ℤ) ∧
      (x : AmbientSpace) T.axis = T.sliceTime (k T.axis * (T.ratioNat : ℤ) + J) := by
  obtain ⟨n, hn⟩ := x.2
  obtain ⟨i₀, hi₀⟩ := T.exists_sliceTime_eq
  let J := n T.axis - i₀ - k T.axis * (T.ratioNat : ℤ)
  have ht : (x : AmbientSpace) T.axis = T.sliceTime (k T.axis * (T.ratioNat : ℤ) + J) := by
    rw [hn T.axis, hi₀, show i₀ + (k T.axis * (T.ratioNat : ℤ) + J) = n T.axis by unfold J; abel]
  rw [MirrorGridsAllSides.WallPreserving.interior_cell] at hx; obtain ⟨h1, h2⟩ := hx T.axis (mem_univ _)
  rw [ht, TransferSetup.sliceTime, SlabSymmetryLemmas.cellSide_eq_ratio_mul_mesh] at h1 h2
  push_cast at h1 h2; refine ⟨J, ?_, ?_, ht⟩
  · by_contra! hj; have hj' : (J : ℝ) ≤ 0 := by exact_mod_cast (show J ≤ 0 by omega)
    linarith [mul_nonpos_of_nonpos_of_nonneg hj' D.mesh_pos.le, D.mesh_pos]
  · by_contra! hj
    have hj' : (T.ratioNat : ℝ) + 1 ≤ J := by exact_mod_cast (show (T.ratioNat : ℤ) + 1 ≤ J by omega)
    linarith [mul_le_mul_of_nonneg_right hj' D.mesh_pos.le, D.mesh_pos]
def transverseClass (x : InfiniteLattice.LatticePoint D.mesh) : T.TransverseSite :=
  ⟨fun ν => (((x : AmbientSpace) ν.1 : ℝ) : AddCircle (T.transverseSide ν)),
    (AddSubgroup.mem_pi _).mpr fun ν _ => by
      obtain ⟨n, hn⟩ := x.2; refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n ν.1, ?_⟩
      rw [hn ν.1, ← zsmul_eq_mul]
      rfl⟩
theorem projPoint_eq_gridSite (m : SlabCount) (c : ℤ) {x : InfiniteLattice.LatticePoint D.mesh}
    (h : (x : AmbientSpace) T.axis = T.sliceTime c) :
    (T.torusPeriods m).projPoint x = T.gridSite m (c : T.SliceLabel m) (transverseClass T x) := by
  apply Subtype.ext; rw [SlabSymmetryLemmas.coe_gridSite_intCast, ← h]
  funext ν; by_cases hν : ν = T.axis
  · subst ν; exact (T.torusPoint_axis m _ _).symm
  · exact ((T.torusPoint_transverse m _ _ ⟨ν, hν⟩).trans (addCircleCast_coe _ _)).symm
theorem forward_link_factors (k : Fin 4 → ℤ) (x : InfiniteLattice.LatticePoint D.mesh) (κ : Fin 4)
    (hx : (x : AmbientSpace) ∈ interior (T.grid.cell k))
    (hx' : ((x + InfiniteLattice.axisStep D.mesh κ : InfiniteLattice.LatticePoint D.mesh) :
      AmbientSpace) ∈ interior (T.grid.cell k)) :
    ∃ c : T.SlabConfig → Conventions.StandingParameters.gaugeGroup, Measurable c ∧
      ∀ (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig),
        (T.torusPeriods m).liftField U (InfiniteLattice.Link.forwardFrom x κ) =
          c (T.slabRestriction m ((k T.axis : ℤ) : ZMod (m : ℕ)) U) := by
  obtain ⟨J, h1, h2, hJ⟩ := exists_sliceTime_of_mem_interior T k hx
  have hlast : (((J - 1).toNat : ℕ) : ℤ) + 1 = J := by omega
  have proj (m : SlabCount) : (T.torusPeriods m).projPoint x =
      T.gridSite m (T.slabSliceIndex m (k T.axis) (((J - 1).toNat : ℤ) + 1)) (transverseClass T x) := by
    rw [hlast, T.slabSliceIndex_eq_of_intCast m (c := k T.axis) rfl]; exact projPoint_eq_gridSite T m _ hJ
  rcases (open Classical in Decidable.em (κ = T.axis)) with rfl | hκ
  · -- An axial link needs room for one more step before the upper wall.
    have hj : (J - 1).toNat < T.ratioNat - 1 := by
      by_contra! hlast
      have hj' : (T.ratioNat : ℝ) ≤ J := by exact_mod_cast (show (T.ratioNat : ℤ) ≤ J by omega)
      rw [MirrorGridsAllSides.WallPreserving.interior_cell] at hx'; have hupper := (hx' T.axis (mem_univ _)).2
      change (x : AmbientSpace) T.axis + (Pi.single T.axis D.mesh : AmbientSpace) T.axis < _ at hupper
      rw [Pi.single_eq_same, hJ, TransferSetup.sliceTime, SlabSymmetryLemmas.cellSide_eq_ratio_mul_mesh] at hupper
      push_cast at hupper; linarith [mul_le_mul_of_nonneg_right hj' D.mesh_pos.le, D.mesh_pos]
    refine ⟨fun η => η.2 ⟨(J - 1).toNat, hj⟩ (transverseClass T x),
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd), fun m U => ?_⟩
    change BoxTorus.edgeVariable U ((T.torusPeriods m).projEdge _) =
      T.axialField m U (T.slabSliceIndex m _ ((((J - 1).toNat : ℕ) : ℤ) + 1)) _
    rw [ProjOnEdgesAndFaces.projEdge_forwardFrom, proj m, T.edgeFrom_axis]; rfl
  · have hj : (J - 1).toNat < T.ratioNat := by omega
    refine ⟨fun η => η.1 ⟨(J - 1).toNat, hj⟩ (T.forwardEdge (transverseClass T x) ⟨κ, hκ⟩),
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst), fun m U => ?_⟩
    change BoxTorus.edgeVariable U ((T.torusPeriods m).projEdge _) =
      T.sliceField m U (T.slabSliceIndex m _ ((((J - 1).toNat : ℕ) : ℤ) + 1)) _
    rw [ProjOnEdgesAndFaces.projEdge_forwardFrom, proj m]
    exact congrArg (BoxTorus.edgeVariable U) (T.edgeFrom_transverse m _ _ ⟨κ, hκ⟩)
theorem link_factors (k : Fin 4 → ℤ) (b : D.Link) (ht : (b.initial : AmbientSpace) ∈ interior (T.grid.cell k))
    (hh : (b.terminal : AmbientSpace) ∈ interior (T.grid.cell k)) : ∃ c : T.SlabConfig →
    Conventions.StandingParameters.gaugeGroup, Measurable c ∧ ∀ (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig),
    (T.torusPeriods m).liftField U b = c (T.slabRestriction m ((k T.axis : ℤ) : ZMod (m : ℕ)) U) := by
  rcases InfiniteLattice.mem_positiveLinks_or_opposite_mem b with ⟨x, κ, h⟩ | ⟨x, κ, h⟩
  · subst h; exact forward_link_factors T k x κ ht hh
  · have h1 : b.terminal = x := congrArg InfiniteLattice.Link.initial h
    have h2 : b.initial = x + InfiniteLattice.axisStep D.mesh κ := congrArg InfiniteLattice.Link.terminal h
    obtain ⟨c, hc, hU⟩ := forward_link_factors T k x κ (h1 ▸ hh) (h2 ▸ ht)
    refine ⟨fun η => (c η)⁻¹, continuous_inv.measurable.comp hc, fun m U => ?_⟩
    have hr := ProjOnEdgesAndFaces.liftIsGaugeField (T.torusPeriods m) U b; rw [h, hU m U] at hr
    change _ = (c _)⁻¹; rw [hr, inv_inv]
theorem exists_slab_factorization (A : Finset (Fin 4 → ℤ)) (k : ℤ) (F : (Fin 4 → ℤ) → D.GaugeField → ℂ)
    (hA : ∀ k' ∈ A, k' T.axis = k ∧ F k' ∈ ReflectionGrid.cellObservables (D := D) (T.grid.cell k')) :
    ∃ Φ : T.SlabConfig → ℂ, T.IsBoundedMeasurable Φ ∧ ∀ (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig),
    Φ (T.slabRestriction m (k : ZMod (m : ℕ)) U) = T.wilsonSlabBoltzmann
    (T.slabRestriction m (k : ZMod (m : ℕ)) U) * ∏ k' ∈ A, F k' ((T.torusPeriods m).liftGaugeField U) := by
  have h (k') (hk' : k' ∈ A) : ∃ Ψ : T.SlabConfig → ℂ, T.IsBoundedMeasurable Ψ ∧
      ∀ (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig),
        F k' ((T.torusPeriods m).liftGaugeField U) = Ψ (T.slabRestriction m (k : ZMod (m : ℕ)) U) := by
    obtain ⟨haxis, f, hf, ⟨C, hC⟩, heq⟩ := hA k' hk'
    choose c hcm hc using fun b : ReflectionGrid.interiorLinks (D := D) (T.grid.cell k') =>
      link_factors T k' b.1 b.2.1 b.2.2
    refine ⟨fun η => f fun b => c b η, ⟨hf.comp (Measurable.of_eval hcm), C, fun η => hC _⟩, fun m U => ?_⟩
    rw [← haxis, heq, Function.comp_apply]; refine congrArg f (funext fun b => ?_)
    exact (ProjOnEdgesAndFaces.liftGaugeField_apply (T.torusPeriods m) U b.1).trans (hc b m U)
  choose! Ψ hΨ using h
  have hbd : ∀ k' ∈ A, ∃ C : ℝ, ∀ η, ‖Ψ k' η‖ ≤ C := fun k' hk' => (hΨ k' hk').1.2
  choose! C hC using hbd
  obtain ⟨hm, K, hK⟩ := T.isBoundedMeasurable_wilsonSlabBoltzmann
  refine ⟨fun η => T.wilsonSlabBoltzmann η * ∏ k' ∈ A, Ψ k' η,
    ⟨?_, K * ∏ k' ∈ A, C k', fun η => ?_⟩, fun m U => ?_⟩
  · exact hm.mul (Finset.measurable_prod _ fun k' hk' => (hΨ k' hk').1.1)
  · rw [norm_mul, norm_prod]
    exact mul_le_mul (hK η) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k' hk' => hC k' hk' η)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans (hK η))
  · exact congrArg _ (Finset.prod_congr rfl fun k' hk' => ((hΨ k' hk').2 m U).symm)
end Factorization
section LayerFunctions
theorem mem_slabLayer_iff {D : ChessboardSetup} (T : TransferSetup D) (m : SlabCount) (k : ℤ) (k' : Fin 4 → ℤ) :
    k' ∈ T.slabLayer m k ↔ (∀ κ, 0 ≤ k' κ ∧ k' κ < T.cellCounts m κ) ∧ k' T.axis = k := by
  simp [TransferSetup.slabLayer, Fintype.mem_piFinset]
theorem cellCounts_axis {D : ChessboardSetup} (T : TransferSetup D) (m : SlabCount) :
    T.cellCounts m T.axis = ((m : ℕ) : ℤ) := by simp [TransferSetup.cellCounts]
theorem prod_eq_prod_slabLayer {D : ChessboardSetup} (T : TransferSetup D) (m : SlabCount) (g : (Fin 4 → ℤ) → ℂ) :
    ∏ k' ∈ Fintype.piFinset (fun κ => Finset.Ico 0 (T.cellCounts m κ)), g k' =
      ∏ c : ZMod (m : ℕ), ∏ k' ∈ T.slabLayer m ((c.val : ℕ) : ℤ), g k' := by
  rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun k' : Fin 4 → ℤ => ((k' T.axis : ℤ) : ZMod (m : ℕ))) (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ => Finset.prod_congr ?_ fun _ _ => rfl
  ext k'; simp only [Finset.mem_filter, TransferSetup.slabLayer]
  refine and_congr_right fun hk => ?_
  have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk T.axis); rw [cellCounts_axis] at h
  constructor <;> intro h1
  · rw [← h1, ZMod.val_intCast, Int.emod_eq_of_lt h.1 h.2]
  · rw [h1]; simp
theorem val_mem_Ico {n : ℕ} [NeZero n] (c : ZMod n) : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (n : ℤ) :=
  Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt c)⟩
theorem reflect_image_cell {D : ChessboardSetup} (g : ReflectionGrid D) (μ : Fin 4) (k' : Fin 4 → ℤ) :
    g.reflect μ (k' μ + 1) '' g.cell k' = g.cell (k' + Pi.single μ 1) := by
  rw [(g.reflect_involutive _ _).image_eq_preimage_symm]; ext x
  simp only [mem_preimage, ReflectionGrid.cell, mem_ofPred_eq, mem_Icc]
  refine forall_congr' fun ν => ?_; by_cases h : ν = μ
  · subst ν; rw [ReflectionGroupAndTransport.reflect_apply_self, Pi.add_apply, Pi.single_eq_same]
    push_cast
    constructor <;> intro hx <;> constructor <;> linarith
  · simp [ReflectionGroupAndTransport.reflect_apply_of_ne g h, Pi.single_eq_of_ne h]
variable {O : CoupledGrid} {P : O.EvenTransverseSection}
theorem layerFunction_eq (m : SlabCount) (k : ℤ) {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
    {Φ : P.transferSetup.SlabConfig → ℂ} (h : P.transferSetup.IsLayerFunction m k F Φ) :
    P.transferSetup.layerFunction m k F = Φ := funext fun η => by
  obtain ⟨U, rfl⟩ := P.transferSetup.slabRestriction_surjective m (k : ZMod (m : ℕ)) η
  exact ((Classical.epsilon_spec (p := P.transferSetup.IsLayerFunction m k F) ⟨Φ, h⟩) U).trans (h U).symm
theorem layerFunction_spec (m : SlabCount) (k : ℤ) {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
    (hF : ∀ k' ∈ P.transferSetup.slabLayer m k, F k' ∈ ReflectionGrid.cellObservables (D := O.toChessboardSetup)
    (O.grid.cell k')) : P.transferSetup.IsBoundedMeasurable (P.transferSetup.layerFunction m k F) ∧
    P.transferSetup.IsLayerFunction m k F (P.transferSetup.layerFunction m k F) := by
  obtain ⟨Φ, h1, h2⟩ := exists_slab_factorization P.transferSetup
    (P.transferSetup.slabLayer m k) k F (fun k' hk' => ⟨((mem_slabLayer_iff _ _ _ _).mp hk').2, hF k' hk'⟩)
  rw [layerFunction_eq (P := P) (F := F) (Φ := Φ) m k (h2 m)]; exact ⟨h1, h2 m⟩
theorem layerFunction_congr (m : SlabCount) (k : ℤ) {F F' : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
    (h : ∀ k' ∈ P.transferSetup.slabLayer m k, F' k' = F k') :
    P.transferSetup.layerFunction m k F' = P.transferSetup.layerFunction m k F := by
  have e : P.transferSetup.IsLayerFunction m k F' = P.transferSetup.IsLayerFunction m k F := funext fun Φ => by
    exact propext (forall_congr' fun U => by rw [Finset.prod_congr rfl fun k' hk' => congrFun (h k' hk') _])
  unfold TransferSetup.layerFunction; rw [e]
theorem mem_cellObservables_of_isCellFamily {m : SlabCount} {hm : Even (m : ℕ)}
    {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ} (hF : O.IsCellFamily (P.cellCounts m hm) F)
    (k : ℤ) : ∀ k' ∈ P.transferSetup.slabLayer m k, F k' ∈ ReflectionGrid.cellObservables
    (D := O.toChessboardSetup) (O.grid.cell k') := fun k' hk' => hF k' (Finset.mem_filter.mp hk').1
variable (hR : BoxTorusQuotient.Statement)
variable (hS : SlabSymmetries.Statement) (m : SlabCount) (hm : Even (m : ℕ))
variable {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
variable (hF : O.IsCellFamily (P.cellCounts m hm) F)
include m hm F hF
theorem cellFamilyIntegral_eq_slabProductIntegral : O.cellFamilyIntegral (P.cellCounts m hm) F =
      P.transferSetup.slabProductIntegral m fun c => P.transferSetup.layerFunction m ((c.val : ℕ) : ℤ) F := by
  unfold CoupledGrid.cellFamilyIntegral TransferSetup.slabProductIntegral
  change ∫ U, (∏ k ∈ Fintype.piFinset (fun κ => Finset.Ico 0 (P.transferSetup.cellCounts m κ)),
    F k ((P.transferSetup.torusPeriods m).liftGaugeField U)) * Complex.exp (-(O.β : ℂ) *
    ((P.transferSetup.torusPeriods m).wilsonAction U : ℂ)) ∂(P.transferSetup.torusPeriods m).haarMeasure = _
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have hW := P.transferSetup.exp_wilsonWeight_eq_slabProduct m U
  have hΦ (c : ZMod (m : ℕ)) :=
    (layerFunction_spec (P := P) m (c.val : ℤ) (mem_cellObservables_of_isCellFamily hF _)).2 U
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hΦ; simp only [hΦ]
  rw [prod_eq_prod_slabLayer, hW, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun c _ => by ring
include hR hS in
theorem nextLayerReflects : O.NextLayerReflects P m F := fun k hk0 hk2 hcopy => by
  have hread := hR O.toChessboardSetup O.grid (P.transferSetup.torusPeriods m)
  obtain ⟨hs1, hs3⟩ := hS O.toChessboardSetup P.transferSetup m k
  refine layerFunction_eq m (k + 1) fun U => ?_
  have hk := (layerFunction_spec (P := P) m k (mem_cellObservables_of_isCellFamily hF k)).2
    ((P.transferSetup.torusPeriods m).pullback
      ((P.transferSetup.torusPeriods m).quotientMap (P.transferSetup.planeReflection (k + 1))) U)
  have hB := congrFun hs3 (P.transferSetup.slabRestriction m ((k + 1 : ℤ) : ZMod (m : ℕ)) U)
  unfold TransferSetup.reflectConj at hB
  rw [hs1 U] at hk
  change starRingEnd ℂ (P.transferSetup.layerFunction m k F (P.transferSetup.slabReverse
      (P.transferSetup.slabRestriction m ((k + 1 : ℤ) : ZMod (m : ℕ)) U))) = _
  rw [hk, map_mul, hB, map_prod]; refine congrArg _ ?_
  refine Finset.prod_equiv (Equiv.addRight (Pi.single P.transferSetup.axis 1)) (fun k' => ?_) ?_
  · rw [mem_slabLayer_iff, mem_slabLayer_iff]
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, add_left_inj]
    refine and_congr_left fun h => forall_congr' fun κ => ?_
    by_cases hκ : κ = P.transferSetup.axis
    · subst κ; rw [cellCounts_axis, Pi.single_eq_same, h]; omega
    · simp [Pi.single_eq_of_ne hκ]
  · intro k' hk'; simp only [Equiv.coe_addRight]
    obtain ⟨-, h2⟩ := (mem_slabLayer_iff _ _ _ _).mp hk'
    have himg : O.grid.reflect P.transferSetup.axis (k + 1) '' O.grid.cell k' =
        O.grid.cell (k' + Pi.single P.transferSetup.axis 1) := by
      simpa only [h2] using reflect_image_cell O.grid P.transferSetup.axis k'
    have hc := ((hread.2 (O.grid.cell k') ⟨k', rfl⟩ (F k')
      (mem_cellObservables_of_isCellFamily hF k k' hk') P.transferSetup.axis (k + 1)) U)
    rw [himg] at hc; exact hc.symm.trans (congrFun (hcopy k' hk').symm _)
end LayerFunctions
section Reflections
variable {O : CoupledGrid} {P : O.EvenTransverseSection}
theorem isCellFamily_reflectFamily (hL : GridBasicProperties.Statement) {n : EvenIndexVector}
    {μ : Fin 4} {k : ℤ} {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
    (hF : O.IsCellFamily n F) (hk : k ∈ Finset.Ico 0 (n.coord μ)) : O.IsCellFamily n (O.grid.reflectFamily μ k F) :=
  fun _ hk' => FamilyChessboardBound.transportTo_mem O.grid hL _ _ (hF _ (n.update_mem_indexBox hk' μ hk))
theorem reflectConj_reflectConj {D : ChessboardSetup} {T : TransferSetup D}
    (h : Function.Involutive T.slabReverse) (Φ : T.SlabConfig → ℂ) :
    T.reflectConj (T.reflectConj Φ) = Φ := funext fun η => by
  simp [TransferSetup.reflectConj, h η]
variable (hR : BoxTorusQuotient.Statement)
variable (hS : SlabSymmetries.Statement) (hT : CyclicTraceFormula.Statement)
variable (hL : GridBasicProperties.Statement) (m : SlabCount) (hm : Even (m : ℕ))
variable {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
variable (hF : O.IsCellFamily (P.cellCounts m hm) F)
include hR hS hL m hm F hF
theorem layerFunction_reflectFamily {k : ℤ} (hk : k ∈ Finset.Ico (0 : ℤ) ((m : ℕ) : ℤ)) {j : ℤ}
    (hj : j ∈ Finset.Ico (0 : ℤ) ((m : ℕ) : ℤ)) : P.transferSetup.layerFunction m j (O.grid.reflectFamily P.axis k F) =
      if Even (j - k) then P.transferSetup.layerFunction m k F
      else P.transferSetup.reflectConj (P.transferSetup.layerFunction m k F) := by
  have hq : (P.cellCounts m hm).coord P.axis = ((m : ℕ) : ℤ) := cellCounts_axis P.transferSetup m
  have hk' : k ∈ Finset.Ico 0 ((P.cellCounts m hm).coord P.axis) := by rwa [hq]
  have hG := isCellFamily_reflectFamily hL hF hk'
  have hrr := reflectConj_reflectConj P.transferSetup.slabReverse_involutive
  set Φ := P.transferSetup.layerFunction m k F with hΦ
  set Ψ : ℤ → P.transferSetup.SlabConfig → ℂ := fun j =>
    P.transferSetup.layerFunction m j (O.grid.reflectFamily P.axis k F) with hΨ
  set A : ℤ → P.transferSetup.SlabConfig → ℂ := fun j =>
    if Even (j - k) then Φ else P.transferSetup.reflectConj Φ with hAdef
  have hAs (j) : A (j + 1) = P.transferSetup.reflectConj (A j) := by
    simp only [hAdef, show j + 1 - k = (j - k) + 1 by ring, Int.even_add_one, ite_not]
    by_cases h : Even (j - k) <;> simp [h, hrr]
  have h0 : Ψ k = Φ := layerFunction_congr m k fun k' hk'' => by
    have haxis : k' P.axis = k := ((mem_slabLayer_iff _ _ _ _).mp hk'').2
    have hcell : O.grid.cell k' ∈ O.grid.cellSet := ⟨k', rfl⟩
    unfold ReflectionGrid.reflectFamily
    rw [show Function.update k' P.axis k = k' from Function.update_eq_self_iff.mpr haxis.symm]
    exact ((hL O.toChessboardSetup O.grid).transport _ hcell _ hcell _ hcell _
      (mem_cellObservables_of_isCellFamily hF k k' hk'')).2.1
  have hrev (i : ℤ) (hi0 : 0 ≤ i) (hi2 : i ≤ ((m : ℕ) : ℤ) - 2) :
      Ψ (i + 1) = P.transferSetup.reflectConj (Ψ i) := nextLayerReflects hR hS m hm hG i hi0 hi2 fun k' hk'' => by
    have hki : k' ∈ (P.cellCounts m hm).indexBox := (Finset.mem_filter.mp hk'').1
    have hu : Function.update (k' + Pi.single P.axis 1) P.axis k =
        Function.update k' P.axis k := funext fun ν => by
      open Classical in rcases Decidable.em (ν = P.axis) with rfl | h
      · simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    have hmem := (P.cellCounts m hm).update_mem_indexBox hki P.axis hk'
    unfold ReflectionGrid.reflectFamily
    exact hu.symm ▸ (FamilyChessboardBound.transportTo_transportTo O.grid hL _ _ _ (hF _ hmem)).symm
  obtain ⟨hk0, hk1⟩ := Finset.mem_Ico.mp hk
  obtain ⟨hj0, hj1⟩ := Finset.mem_Ico.mp hj
  have hbase : Ψ k = A k := by simpa only [hAdef, sub_self, Even.zero, ite_true] using h0
  refine Int.inductionOn' (motive := fun i => 0 ≤ i → i < ((m : ℕ) : ℤ) → Ψ i = A i)
    j k (fun _ _ => hbase) ?_ ?_ hj0 hj1
  · intro i hi ih h0 h1; rw [hrev i (by omega) (by omega), ih (by omega) (by omega), hAs]
  · intro i hi ih h0 h1; apply Function.Involutive.injective (f := P.transferSetup.reflectConj) hrr
    rw [← hrev (i - 1) h0 (by omega), ← hAs, sub_add_cancel]; exact ih (by omega) (by omega)
include hT in
theorem reflectionBoundForFamily : O.ReflectionBoundForFamily P m hm F := by
  have htrace := hT O.toChessboardSetup P.transferSetup m hm
  have hq : (P.cellCounts m hm).coord P.axis = ((m : ℕ) : ℤ) := cellCounts_axis P.transferSetup m
  have hrr := reflectConj_reflectConj P.transferSetup.slabReverse_involutive
  have hbb (k : ℤ) : P.transferSetup.IsBoundedMeasurable (P.transferSetup.layerFunction m k F) :=
    (layerFunction_spec m k (mem_cellObservables_of_isCellFamily hF k)).1
  have heq (k) (hk : k ∈ Finset.Ico (0 : ℤ) ((m : ℕ) : ℤ)) :
      O.cellFamilyIntegral (P.cellCounts m hm) (O.grid.reflectFamily P.axis k F) =
        P.transferSetup.alternatingSlabIntegral m hm (P.transferSetup.layerFunction m k F) := by
    have hk' : k ∈ Finset.Ico 0 ((P.cellCounts m hm).coord P.axis) := by rwa [hq]
    rw [cellFamilyIntegral_eq_slabProductIntegral m hm (isCellFamily_reflectFamily hL hF hk')]
    -- An odd initial layer reverses the alternating pair without changing the trace.
    by_cases hke : Even k
    case' neg => rw [← (htrace.1 _ (hbb k)).2]
    all_goals
      unfold TransferSetup.alternatingSlabIntegral; refine congrArg _ (funext fun c => ?_)
      rw [layerFunction_reflectFamily hR hS hL m hm hF hk (val_mem_Ico c)]
      simp only [Int.even_sub, Int.even_natCast]
      by_cases hc : Even c.val <;> simp [hke, hc, hrr]
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain ⟨hnorm, -⟩ := htrace.1 _ (hbb k)
    rw [heq k hk, hnorm, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨rfl, rfl, norm_nonneg _⟩
  · have hbound := htrace.2.1 (fun c => P.transferSetup.layerFunction m ((c.val : ℕ) : ℤ) F) fun c => hbb _
    rw [cellFamilyIntegral_eq_slabProductIntegral m hm hF]; refine hbound.trans (le_of_eq ?_)
    refine Finset.prod_bij (fun c _ => (c.val : ℤ)) (fun c _ => val_mem_Ico c) ?_ (fun k hk => ?_) ?_
    · exact fun _ _ _ _ h => ZMod.val_injective _ (Int.natCast_inj.mp h)
    · obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hk
      refine ⟨(k : ZMod (m : ℕ)), Finset.mem_univ _, ?_⟩; rw [ZMod.val_intCast, Int.emod_eq_of_lt h₀ h₁]
    · intro c _; rw [heq _ (val_mem_Ico c)]
end Reflections
-- Four Axes
variable {O : CoupledGrid}
theorem alternatingPartitions (hR : BoxTorusQuotient.Statement)
    (hS : SlabSymmetries.Statement) (hT : CyclicTraceFormula.Statement) (hL : GridBasicProperties.Statement) :
    O.AlternatingPartitions := fun P S hS' F hF => by
  let m₀ : SlabCount := ⟨2, le_rfl⟩
  obtain ⟨x, rfl⟩ := hS'
  let G := fun k => O.grid.transportTo (O.grid.cell x) (O.grid.cell k) F
  have hG (n : EvenIndexVector) : O.IsCellFamily n G := fun k _ => FamilyChessboardBound.transportTo_mem O.grid hL x k hF
  obtain ⟨Φ, hb, he⟩ := exists_slab_factorization P.transferSetup (P.transferSetup.slabLayer m₀ 0) 0 G
    (fun k hk => ⟨((mem_slabLayer_iff _ _ _ _).mp hk).2, FamilyChessboardBound.transportTo_mem O.grid hL x k hF⟩)
  refine ⟨Φ, hb, fun m hm => ?_⟩
  have hl : P.transferSetup.slabLayer m 0 = P.transferSetup.slabLayer m₀ 0 := by
    ext k; rw [mem_slabLayer_iff, mem_slabLayer_iff]
    refine and_congr_left fun h0 => forall_congr' fun κ => ?_
    by_cases h : κ = P.transferSetup.axis
    · subst h; rw [cellCounts_axis, cellCounts_axis, h0]; omega
    · simp [TransferSetup.cellCounts, h]
  have hΦ : P.transferSetup.layerFunction m 0 G = Φ := by
    exact layerFunction_eq (P := P) (F := G) (Φ := Φ) m 0 fun U => by simpa only [hl] using he m U
  have hfix : O.grid.reflectFamily P.axis 0 G = G :=
    funext fun k => FamilyChessboardBound.transportTo_transportTo O.grid hL x (Function.update k P.axis 0) k hF
  have hz : (0 : ℤ) ∈ Finset.Ico 0 ((m : ℕ) : ℤ) := by have := m.2; rw [Finset.mem_Ico]; omega
  have h := ((reflectionBoundForFamily (P := P) hR hS hT hL m hm (hG (P.cellCounts m hm))).1 0 hz).1
  rwa [hfix, hΦ] at h
theorem chessboardPartitionsNonneg (h : O.AlternatingPartitions) (hT : CyclicTraceFormula.Statement)
    (n : EvenIndexVector) : O.ChessboardPartitionsNonneg n := fun S hS F hF => by
  obtain ⟨P, m, hm, -, -, rfl⟩ := O.exists_cellCounts_eq n 0
  obtain ⟨Φ, hb, he⟩ := h P S hS F hF; rw [he m hm, ((hT O.toChessboardSetup P.transferSetup m hm).1 Φ hb).1]
  exact ⟨Complex.ofReal_im _, norm_nonneg _⟩
theorem chessboardBoundForFamily (hR : BoxTorusQuotient.Statement) (hS : SlabSymmetries.Statement)
    (hT : CyclicTraceFormula.Statement) (hL : GridBasicProperties.Statement) (n : EvenIndexVector)
    (hposAll : O.ChessboardPartitionsNonneg n) {F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ}
    (hF : O.IsCellFamily n F) : O.ChessboardBoundForFamily n F := by
  have hpos (i) : (0 : ℝ) < (n.coord i : ℝ) := by
    have := n.two_le i
    exact_mod_cast (by omega : 0 < n.coord i)
  have h := FamilyChessboardBound.ofOneAxis O.grid (fun μ => Finset.Ico 0 (n.coord μ))
    (fun μ => 1 / (n.coord μ : ℝ)) (O.cellFamilyIntegral n)
    hL (fun μ => (one_div_pos.mpr (hpos μ)).le)
    (fun G hG i => by
      obtain ⟨P, m, hm, hd, he, rfl⟩ := O.exists_cellCounts_eq n i; subst hd
      have h := reflectionBoundForFamily (P := P) hR hS hT hL m hm hG
      rw [← he]; refine ⟨fun k hk => (h.1 k hk).2, ?_⟩
      simpa only [Int.cast_natCast] using h.2) hF
    (fun j hj => hposAll (O.grid.cell j) ⟨j, rfl⟩ (F j) (hF j hj))
  have hcopies (j) : O.cellFamilyIntegral n (O.grid.transportedFamily j (F j)) =
      O.chessboardPartitionOn n (O.grid.cell j) (F j) := rfl
  have hpow : 1 / (n.coord 0 : ℝ) * (1 / (n.coord 1 : ℝ)) * (1 / (n.coord 2 : ℝ)) *
      (1 / (n.coord 3 : ℝ)) = 1 / ((∏ i, n.coord i : ℤ) : ℝ) := by
    rw [Fin.prod_univ_four]; push_cast; simp only [div_mul_div_comm, one_mul, mul_assoc]
  simpa only [CoupledGrid.ChessboardBoundForFamily, EvenIndexVector.indexBox, hcopies, hpow] using h
end TransferSetupCellFamilies
theorem CellFamiliesInTransferSetup.proof
    (hR : BoxTorusQuotient.Statement) (hS : SlabSymmetries.Statement) (hT : CyclicTraceFormula.Statement)
    (hL : GridBasicProperties.Statement) : CellFamiliesInTransferSetup.Estimate := by
  intro O
  have h := TransferSetupCellFamilies.alternatingPartitions (O := O) hR hS hT hL; refine ⟨h, fun n => ?_⟩
  have hp := TransferSetupCellFamilies.chessboardPartitionsNonneg h hT n
  exact ⟨hp, fun _ hF => TransferSetupCellFamilies.chessboardBoundForFamily hR hS hT hL n hp hF⟩
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
namespace TorusStretchBound
variable (O : CoupledGrid)
theorem stretch_cellCounts (P : O.EvenTransverseSection) (m : SlabCount) (hm : Even (m : ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    (P.cellCounts m hm).stretch P.axis hj = P.cellCounts (SlabCount.scale j hj m) (SlabCount.even_scale j hj hm) := by
  refine EvenIndexVector.ext (funext fun ν => ?_)
  change Function.update (P.transferSetup.cellCounts m) P.axis ((j : ℤ) * P.transferSetup.cellCounts m P.axis) ν =
    P.transferSetup.cellCounts (SlabCount.scale j hj m) ν
  open Classical in rcases Decidable.em (ν = P.axis) with rfl | h
  · rw [Function.update_self]
    change (j : ℤ) * P.transferSetup.cellCounts m P.transferSetup.axis =
      P.transferSetup.cellCounts (SlabCount.scale j hj m) P.transferSetup.axis
    simp [TransferSetup.cellCounts, SlabCount.scale]
  · simp only [Function.update_of_ne h, TransferSetup.cellCounts, dite_eq_right (show ν ≠ P.transferSetup.axis from h)]
end TorusStretchBound
open TorusStretchBound in
theorem TorusStretchBound.proof (hFam : CellFamiliesInTransferSetup.Estimate) (hTr : CyclicTraceFormula.Statement) :
    TorusStretchBound.Statement := fun O n μ j hj S hS F hF => by
  obtain ⟨P, m, hm, rfl, -, rfl⟩ := O.exists_cellCounts_eq n μ; rw [stretch_cellCounts O P m hm hj]
  obtain ⟨Φ, b1, he⟩ := (hFam O).1 P S hS F hF
  rw [he m hm, he (SlabCount.scale j hj m) (SlabCount.even_scale j hj hm)]
  have htrace := hTr O.toChessboardSetup P.transferSetup m hm
  exact ⟨(congrArg Complex.im (htrace.1 _ b1).1).trans (Complex.ofReal_im _), htrace.2.2 _ b1 j hj⟩
end YangMills.Construction.ChessboardTori
