import YangMills.Gibbs.Chessboard.QuotientMapOnLinksAndPlaquettes
noncomputable section
open MeasureTheory Set

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
def scaleCoord (n : Fin 4 → ℤ) (μ : Fin 4) (j : ℕ) : Fin 4 → ℤ := Function.update n μ ((j : ℤ) * n μ)
abbrev TransverseAxis (μ : Fin 4) : Type := {ν : Fin 4 // ν ≠ μ}
abbrev SlabCount : Type := {m : ℕ // 2 ≤ m}
instance (m : SlabCount) : NeZero (m : ℕ) := ⟨by have := m.2; omega⟩
def addCircleCast {p q : ℝ} (h : p = q) : AddCircle p ≃+ AddCircle q := by subst h; exact AddEquiv.refl _
theorem addCircleCast_coe {p q : ℝ} (h : p = q) (z : ℝ) :
    addCircleCast h (z : AddCircle p) = (z : AddCircle q) := by subst h; rfl
structure TransferSetup (D : ChessboardSetup) where
  grid : ReflectionGrid D
  axis : Fin 4
  transverseCells : TransverseAxis axis → ℤ
  two_le_transverseCells : ∀ ν, 2 ≤ transverseCells ν
namespace TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
def ratioNat : ℕ := T.grid.cellRatio.toNat
theorem natCast_ratioNat : (T.ratioNat : ℤ) = T.grid.cellRatio :=
  Int.toNat_of_nonneg (by have := T.grid.two_le_cellRatio; omega)
theorem two_le_ratioNat : 2 ≤ T.ratioNat := by
  have h := T.natCast_ratioNat
  have := T.grid.two_le_cellRatio; omega
def cellCounts (m : SlabCount) (ν : Fin 4) : ℤ :=
  if h : ν = T.axis then ((m : ℕ) : ℤ) else T.transverseCells ⟨ν, h⟩
theorem two_le_cellCounts (m : SlabCount) (ν : Fin 4) : 2 ≤ T.cellCounts m ν := by
  unfold cellCounts; split_ifs with h
  · exact_mod_cast m.2
  · exact T.two_le_transverseCells _
def torusPeriods (m : SlabCount) : PeriodSubgroup D := T.grid.boxPeriods (T.cellCounts m) (T.two_le_cellCounts m)
def sliceTime (i : ℤ) : ℝ := T.grid.origin T.axis - D.mesh / 2 + i * D.mesh
abbrev SliceLabel (m : SlabCount) : Type := ZMod ((m : ℕ) * T.ratioNat)
instance (m : SlabCount) : NeZero ((m : ℕ) * T.ratioNat) :=
  ⟨Nat.mul_ne_zero (NeZero.ne _) (by have := T.two_le_ratioNat; omega)⟩
def slabSliceIndex (m : SlabCount) (k : ZMod (m : ℕ)) (j : ℤ) : T.SliceLabel m :=
  (((k.cast : ℤ) * (T.ratioNat : ℤ) + j : ℤ) : ZMod ((m : ℕ) * T.ratioNat))
def transverseSide (ν : TransverseAxis T.axis) : ℝ := (T.transverseCells ν : ℝ) * T.grid.cellSide
abbrev TransverseTorus : Type := (ν : TransverseAxis T.axis) → AddCircle (T.transverseSide ν)
def transverseLattice : AddSubgroup T.TransverseTorus :=
  AddSubgroup.pi univ fun ν => AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν))
abbrev TransverseSite : Type := ↥T.transverseLattice
def transverseVector (ν : TransverseAxis T.axis) (s : ℝ) : T.TransverseTorus :=
  Pi.single ν (s : AddCircle (T.transverseSide ν))
def transverseStep (ν : TransverseAxis T.axis) : T.TransverseSite :=
  ⟨T.transverseVector ν D.mesh, (AddSubgroup.mem_pi _).mpr fun ν' _ => by
    open Classical in rcases Decidable.em (ν' = ν) with rfl | h
    · simp [transverseVector]
    · simp [transverseVector, Pi.single_eq_of_ne h, zero_mem]⟩
@[ext]
structure TransverseEdge where
  source : T.TransverseSite
  target : T.TransverseSite
  isAdjacent : ∃ ν, target - source = T.transverseStep ν ∨ target - source = -T.transverseStep ν
abbrev PositiveTransverseEdge : Type := {b : T.TransverseEdge // ∃ ν, b.target - b.source = T.transverseStep ν}
def edgeAxis (b : T.PositiveTransverseEdge) : TransverseAxis T.axis := b.2.choose
theorem target_sub_source (b : T.PositiveTransverseEdge) :
    b.1.target - b.1.source = T.transverseStep (T.edgeAxis b) := b.2.choose_spec
def forwardEdge (y : T.TransverseSite) (ν : TransverseAxis T.axis) : T.PositiveTransverseEdge :=
  ⟨⟨y, y + T.transverseStep ν, ν, Or.inl (by simp)⟩, ν, by simp⟩
@[ext]
structure TransverseFace where
  corner : T.TransverseSite
  axis₁ : TransverseAxis T.axis
  axis₂ : TransverseAxis T.axis
  axis₁_lt_axis₂ : axis₁.1 < axis₂.1
instance : Finite T.TransverseSite := by
  have hfin (ν) : Finite ↥(AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν))) := by
    have hc : (T.transverseSide ν) = ((T.transverseCells ν * T.grid.cellRatio : ℤ) : ℝ) * D.mesh := by
      rw [transverseSide, T.grid.cellSide_eq]; push_cast; ring
    refine IsOfFinAddOrder.finite_zmultiples (isOfFinAddOrder_iff_zsmul_eq_zero.mpr
      ⟨T.transverseCells ν * T.grid.cellRatio, ?_, ?_⟩)
    · exact mul_ne_zero (by have := T.two_le_transverseCells ν; omega) (by have := T.grid.two_le_cellRatio; omega)
    · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← hc]; exact AddCircle.coe_period _
  refine Finite.of_injective (β := (ν : TransverseAxis T.axis) →
    ↥(AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν))))
    (fun y ν => ⟨(y : T.TransverseTorus) ν, (AddSubgroup.mem_pi _).mp y.2 ν (mem_univ ν)⟩) ?_
  exact @fun y y' h => Subtype.ext (funext fun ν => congrArg Subtype.val (congrFun h ν))
instance : Finite T.TransverseEdge :=
  Finite.of_injective (fun b : T.TransverseEdge => (b.source, b.target)) fun _ _ h =>
    TransverseEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
instance : Finite T.TransverseFace :=
  Finite.of_injective (fun q : T.TransverseFace => (q.corner, q.axis₁, q.axis₂)) fun q q' h => by
    simp only [Prod.mk.injEq] at h; exact TransverseFace.ext h.1 h.2.1 h.2.2
instance : Fintype T.PositiveTransverseEdge := Fintype.ofFinite _
instance : Fintype T.TransverseFace := Fintype.ofFinite _
abbrev EdgeField : Type := T.PositiveTransverseEdge → Conventions.StandingParameters.gaugeGroup
abbrev SiteField : Type := T.TransverseSite → Conventions.StandingParameters.gaugeGroup
def edgeHaar : Measure T.EdgeField := Matrices.ComplexMatrix2.haarPi T.PositiveTransverseEdge
def siteHaar : Measure T.SiteField := Matrices.ComplexMatrix2.haarPi T.TransverseSite
instance : IsProbabilityMeasure T.edgeHaar := Matrices.ComplexMatrix2.probPi T.PositiveTransverseEdge
instance : IsProbabilityMeasure T.siteHaar := Matrices.ComplexMatrix2.probPi T.TransverseSite
def faceHolonomy (ξ : T.EdgeField) (q : T.TransverseFace) : Conventions.StandingParameters.gaugeGroup :=
  ξ (T.forwardEdge q.corner q.axis₁) * ξ (T.forwardEdge (q.corner + T.transverseStep q.axis₁) q.axis₂) *
    (ξ (T.forwardEdge (q.corner + T.transverseStep q.axis₂) q.axis₁))⁻¹ * (ξ (T.forwardEdge q.corner q.axis₂))⁻¹
def faceAction (q : T.TransverseFace) (ξ : T.EdgeField) : ℝ :=
  1 - (1 / 2) * (Matrices.ComplexMatrix2.fullTrace (T.faceHolonomy ξ q : Matrices.ComplexMatrix2)).re
theorem sideLengths_axis (m : SlabCount) :
    (T.torusPeriods m).sideLengths T.axis = (((m : ℕ) * T.ratioNat : ℕ) : ℝ) * D.mesh := by
  change (((T.cellCounts m T.axis * T.grid.cellRatio : ℤ) : ℝ)) * D.mesh = _
  rw [cellCounts, dif_pos rfl, ← T.natCast_ratioNat]; push_cast; ring
theorem transverseSide_eq_sideLengths (m : SlabCount) (ν : TransverseAxis T.axis) :
    T.transverseSide ν = (T.torusPeriods m).sideLengths ν.1 := by
  change _ = (((T.cellCounts m ν.1 * T.grid.cellRatio : ℤ) : ℝ)) * D.mesh
  rw [cellCounts, dif_neg ν.2, transverseSide, T.grid.cellSide_eq]; push_cast; ring
def torusPoint (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) : (T.torusPeriods m).TorusSpace :=
  fun ν => if h : ν = T.axis then (t : AddCircle ((T.torusPeriods m).sideLengths ν))
    else addCircleCast (T.transverseSide_eq_sideLengths m ⟨ν, h⟩) (y ⟨ν, h⟩)
theorem torusPoint_axis (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) :
    T.torusPoint m t y T.axis = (t : AddCircle ((T.torusPeriods m).sideLengths T.axis)) := dif_pos rfl
theorem torusPoint_transverse (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) (ν : TransverseAxis T.axis) :
    T.torusPoint m t y ν.1 = addCircleCast (T.transverseSide_eq_sideLengths m ν) (y ν) := dif_neg ν.2
theorem torusPoint_congr (m : SlabCount) {t t' : ℝ}
    (h : (t : AddCircle ((T.torusPeriods m).sideLengths T.axis)) = t') (y : T.TransverseTorus) :
    T.torusPoint m t y = T.torusPoint m t' y := funext fun ν => by
  rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν
  · rw [torusPoint_axis, torusPoint_axis, h]
  · simp only [torusPoint, dif_neg hν]
theorem torusPoint_add (m : SlabCount) (t s : ℝ) (y z : T.TransverseTorus) :
    T.torusPoint m (t + s) (y + z) = T.torusPoint m t y + T.torusPoint m s z := funext fun ν => by
  change _ = T.torusPoint m t y ν + T.torusPoint m s z ν
  rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν
  · simp only [torusPoint_axis, AddCircle.coe_add]
  · simp only [Pi.add_apply, torusPoint, dif_neg hν, map_add]
abbrev gridStepAt (m : SlabCount) (ν : Fin 4) : (T.torusPeriods m).GridPoint :=
  BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) (T.torusPeriods m).sideLengths ν
theorem gridStepAt_apply (m : SlabCount) (ν ν' : Fin 4) :
    ((T.gridStepAt m ν : (T.torusPeriods m).GridPoint) : (T.torusPeriods m).TorusSpace) ν' =
      ((D.mesh * (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) ν' : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν')) := rfl
theorem torusPoint_transverseVector (m : SlabCount) (ν : TransverseAxis T.axis) :
    T.torusPoint m 0 (T.transverseVector ν D.mesh) =
      (T.gridStepAt m ν.1 : (T.torusPeriods m).GridPoint) := funext fun ν' => by
  rw [gridStepAt_apply]; rcases (open Classical in Decidable.em (ν' = T.axis)) with rfl | hν
  · rw [torusPoint_axis, Pi.single_eq_of_ne ν.2.symm, mul_zero]
  · change T.torusPoint m 0 (T.transverseVector ν D.mesh) (⟨ν', hν⟩ : TransverseAxis T.axis).1 = _
    rw [torusPoint_transverse]
    rcases (open Classical in Decidable.em ((⟨ν', hν⟩ : TransverseAxis T.axis) = ν)) with rfl | h
    · rw [transverseVector, Pi.single_eq_same, addCircleCast_coe, Pi.single_eq_same, mul_one]
    · have h' : ν' ≠ ν.1 := fun e => h (Subtype.ext e)
      rw [transverseVector, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', mul_zero]; exact addCircleCast_coe _ 0
theorem torusPoint_mesh (m : SlabCount) :
    T.torusPoint m D.mesh 0 = (T.gridStepAt m T.axis : (T.torusPeriods m).GridPoint) := funext fun ν' => by
  rw [gridStepAt_apply]; rcases (open Classical in Decidable.em (ν' = T.axis)) with rfl | hν
  · rw [torusPoint_axis, Pi.single_eq_same, mul_one]
  · change T.torusPoint m D.mesh 0 (⟨ν', hν⟩ : TransverseAxis T.axis).1 = _
    rw [torusPoint_transverse, Pi.single_eq_of_ne hν, mul_zero]; exact addCircleCast_coe _ 0
theorem exists_sliceTime_eq : ∃ i₀ : ℤ, ∀ i : ℤ, T.sliceTime i = ((i₀ + i : ℤ) : ℝ) * D.mesh := by
  obtain ⟨i₀, h⟩ := T.grid.origin_mem T.axis; refine ⟨i₀, fun i => ?_⟩
  rw [sliceTime, h]; push_cast; ring
theorem coe_sliceTime_eq_iff (m : SlabCount) (c c' : ℤ) :
    ((T.sliceTime c : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis)) = ((T.sliceTime c' : ℝ) : AddCircle
    ((T.torusPeriods m).sideLengths T.axis)) ↔ (c : T.SliceLabel m) = (c' : T.SliceLabel m) := by
  obtain ⟨i₀, h₀⟩ := T.exists_sliceTime_eq
  rw [h₀, h₀, TorusMetric.gridCast_eq_iff_zmod D.mesh_pos.ne' (T.sideLengths_axis m)]; simp
theorem torusPoint_mem (m : SlabCount) (i : ℤ) (y : T.TransverseSite) :
    T.torusPoint m (T.sliceTime i) (y : T.TransverseTorus) ∈ (T.torusPeriods m).gridSubgroup := by
  obtain ⟨i₀, hi₀⟩ := T.exists_sliceTime_eq
  have hy (ν) : ∃ z : ℤ, (y : T.TransverseTorus) ν = (((z : ℝ) * D.mesh : ℝ) : AddCircle (T.transverseSide ν)) := by
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp ((AddSubgroup.mem_pi _).mp y.2 ν (mem_univ ν))
    refine ⟨z, ?_⟩; rw [← hz, ← zsmul_eq_mul]; rfl
  choose z hz using hy
  refine ⟨fun ν => if h : ν = T.axis then i₀ + i else z ⟨ν, h⟩, funext fun ν => ?_⟩
  rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν
  · rw [torusPoint_axis]
    change _ = ((((if h : T.axis = T.axis then i₀ + i else z ⟨T.axis, h⟩ : ℤ) : ℝ) *
      D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis))
    rw [dif_pos rfl, hi₀]
  · change T.torusPoint m _ _ (⟨ν, hν⟩ : TransverseAxis T.axis).1 = _
    rw [torusPoint_transverse, hz, addCircleCast_coe]
    change _ = ((((if h : ν = T.axis then i₀ + i else z ⟨ν, h⟩ : ℤ) : ℝ) * D.mesh : ℝ) :
      AddCircle ((T.torusPeriods m).sideLengths ν))
    rw [dif_neg hν]
def gridSite (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : (T.torusPeriods m).GridPoint :=
  ⟨T.torusPoint m (T.sliceTime (i.cast : ℤ)) (y : T.TransverseTorus), T.torusPoint_mem m _ y⟩
theorem gridSite_add_transverseStep (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite)
    (ν : TransverseAxis T.axis) :
    T.gridSite m i (y + T.transverseStep ν) = T.gridSite m i y + T.gridStepAt m ν.1 := Subtype.ext (by
  change T.torusPoint m (T.sliceTime (i.cast : ℤ)) ((y : T.TransverseTorus) + T.transverseVector ν D.mesh) =
    T.torusPoint m (T.sliceTime (i.cast : ℤ)) (y : T.TransverseTorus) + _
  have h := T.torusPoint_add m (T.sliceTime (i.cast : ℤ)) 0 (y : T.TransverseTorus) (T.transverseVector ν D.mesh)
  rw [add_zero, T.torusPoint_transverseVector] at h
  exact h)
theorem gridSite_add_one (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) :
    T.gridSite m (i + 1) y = T.gridSite m i y + T.gridStepAt m T.axis := Subtype.ext (by
  change T.torusPoint m (T.sliceTime ((i + 1).cast : ℤ)) (y : T.TransverseTorus) =
    T.torusPoint m (T.sliceTime (i.cast : ℤ)) (y : T.TransverseTorus) + _
  have h := T.torusPoint_add m (T.sliceTime (i.cast : ℤ)) D.mesh (y : T.TransverseTorus) 0
  rw [add_zero, T.torusPoint_mesh] at h; refine Eq.trans (T.torusPoint_congr m ?_ _) h
  rw [(show T.sliceTime (i.cast : ℤ) + D.mesh = T.sliceTime ((i.cast : ℤ) + 1) from by
    simp only [sliceTime]; push_cast
    ring)]
  exact (T.coe_sliceTime_eq_iff m _ _).mpr (by simp))
theorem isNeighbourStep_of_eq_add (m : SlabCount) {x x' : (T.torusPeriods m).GridPoint}
    {ν : Fin 4} (h : x' = x + T.gridStepAt m ν) : BoxTorus.IsNeighbourStep x x' ν 1 := by
  subst h; exact ⟨Or.inl rfl, by simp [BoxTorus.translate, BoxTorus.gridStep]⟩
def sliceEdge (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) :
    (T.torusPeriods m).DirectedEdge where
  source := T.gridSite m i b.1.source
  target := T.gridSite m i b.1.target
  isNeighbour := ⟨(T.edgeAxis b).1, 1, T.isNeighbourStep_of_eq_add m (by
    rw [← gridSite_add_transverseStep, ← target_sub_source, add_sub_cancel])⟩
def axialEdge (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) :
    (T.torusPeriods m).DirectedEdge where
  source := T.gridSite m i y
  target := T.gridSite m (i + 1) y
  isNeighbour := ⟨T.axis, 1, T.isNeighbourStep_of_eq_add m (T.gridSite_add_one m i y)⟩
def sliceFace (m : SlabCount) (i : T.SliceLabel m) (q : T.TransverseFace) : (T.torusPeriods m).Face :=
  ⟨T.gridSite m i q.corner, q.axis₁.1, q.axis₂.1, q.axis₁_lt_axis₂⟩
def axialFace (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) : (T.torusPeriods m).Face :=
  ⟨T.gridSite m i b.1.source, min T.axis (T.edgeAxis b).1, max T.axis (T.edgeAxis b).1,
    min_lt_max.mpr (T.edgeAxis b).2.symm⟩
def sliceField (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) (i : T.SliceLabel m) : T.EdgeField :=
  fun b => BoxTorus.edgeVariable U (T.sliceEdge m i b)
def axialField (m : SlabCount) (U : (T.torusPeriods m).GaugeConfig) (i : T.SliceLabel m) : T.SiteField :=
  fun y => BoxTorus.edgeVariable U (T.axialEdge m i y)
abbrev SlabConfig : Type := (Fin T.ratioNat → T.EdgeField) × (Fin (T.ratioNat - 1) → T.SiteField)
def slabHaar : Measure T.SlabConfig :=
  (Measure.pi fun _ : Fin T.ratioNat => T.edgeHaar).prod (Measure.pi fun _ : Fin (T.ratioNat - 1) => T.siteHaar)
def slabRestriction (m : SlabCount) (k : ZMod (m : ℕ)) (U : (T.torusPeriods m).GaugeConfig) : T.SlabConfig :=
  (fun j => T.sliceField m U (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1)),
    fun j => T.axialField m U (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1)))
def slabReverse (η : T.SlabConfig) : T.SlabConfig := (fun j => η.1 j.rev, fun j y => (η.2 j.rev y)⁻¹)
def reflectConj (Φ : T.SlabConfig → ℂ) (η : T.SlabConfig) : ℂ := starRingEnd ℂ (Φ (T.slabReverse η))
def IsBoundedMeasurable (Φ : T.SlabConfig → ℂ) : Prop := Measurable Φ ∧ ∃ C : ℝ, ∀ η, ‖Φ η‖ ≤ C
def axialHolonomy (ξ ξ' : T.EdgeField) (V : T.SiteField) (b : T.PositiveTransverseEdge) :
    Conventions.StandingParameters.gaugeGroup := V b.1.source * ξ' b * (V b.1.target)⁻¹ * (ξ b)⁻¹
def boltzmannFactor (D : ChessboardSetup) (u : Conventions.StandingParameters.gaugeGroup) : ℂ :=
  Complex.exp (-(D.β : ℂ) * (1 - (1 / 2) * Matrices.ComplexMatrix2.fullTrace (u : Matrices.ComplexMatrix2)))
def slabProductIntegral (m : SlabCount) (Φ : ZMod (m : ℕ) → T.SlabConfig → ℂ) : ℂ :=
  ∫ U, ∏ k : ZMod (m : ℕ), (Φ k (T.slabRestriction m k U) * ∏ b : T.PositiveTransverseEdge,
    boltzmannFactor D (T.axialHolonomy (T.sliceField m U (T.slabSliceIndex m k 0))
      (T.sliceField m U (T.slabSliceIndex m k 1)) (T.axialField m U (T.slabSliceIndex m k 0)) b))
    ∂(T.torusPeriods m).haarMeasure
def alternatingSlabIntegral (m : SlabCount) (_hm : Even (m : ℕ)) (Φ : T.SlabConfig → ℂ) : ℂ :=
  T.slabProductIntegral m fun k => if Even k.val then Φ else T.reflectConj Φ
end TransferSetup
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
structure EvenIndexVector where
  coord : Fin 4 → ℤ
  two_le : ∀ i, 2 ≤ coord i
  even : ∀ i, Even (coord i)
namespace EvenIndexVector
theorem ext {n m : EvenIndexVector} (h : n.coord = m.coord) : n = m := by
  cases n
  cases m
  cases h
  rfl
def indexBox (n : EvenIndexVector) : Finset (Fin 4 → ℤ) := Fintype.piFinset fun i => Finset.Ico 0 (n.coord i)
theorem update_mem_indexBox (n : EvenIndexVector) {j : Fin 4 → ℤ} (hj : j ∈ n.indexBox) (μ : Fin 4)
    {k : ℤ} (hk : k ∈ Finset.Ico 0 (n.coord μ)) : Function.update j μ k ∈ n.indexBox := by
  rw [indexBox, Fintype.mem_piFinset] at hj ⊢
  rw [Function.forall_update_iff j (fun i x => x ∈ Finset.Ico 0 (n.coord i))]; exact ⟨hk, fun i _ => hj i⟩
end EvenIndexVector
namespace CoupledGrid
variable (O : CoupledGrid)
def periodSubgroupOf (n : EvenIndexVector) : PeriodSubgroup O.toChessboardSetup := O.grid.boxPeriods n.coord n.two_le
def IsCellFamily (n : EvenIndexVector) (F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ) : Prop :=
  ∀ k ∈ n.indexBox, F k ∈ ReflectionGrid.cellObservables (D := O.toChessboardSetup) (O.grid.cell k)
def cellFamilyIntegral (n : EvenIndexVector) (F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ) : ℂ :=
  ∫ U, (∏ k ∈ n.indexBox, F k ((O.periodSubgroupOf n).liftGaugeField U)) *
    Complex.exp (-(O.β : ℂ) * ((O.periodSubgroupOf n).wilsonAction U : ℂ)) ∂(O.periodSubgroupOf n).haarMeasure
def chessboardPartitionOn (n : EvenIndexVector) (S : Set InfiniteLattice.AmbientSpace)
    (F : O.toChessboardSetup.GaugeField → ℂ) : ℂ := ∫ U,
    (∏ k ∈ n.indexBox, O.grid.transportTo S (O.grid.cell k) F ((O.periodSubgroupOf n).liftGaugeField U)) *
    Complex.exp (-(O.β : ℂ) * ((O.periodSubgroupOf n).wilsonAction U : ℂ)) ∂(O.periodSubgroupOf n).haarMeasure
end CoupledGrid
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori.TransferSetup
variable {D : ChessboardSetup} (T : TransferSetup D)
def wilsonSlabBoltzmann (η : T.SlabConfig) : ℂ := (∏ j : Fin T.ratioNat, ∏ q : T.TransverseFace,
    Complex.exp (-(D.β : ℂ) * (T.faceAction q (η.1 j) : ℂ))) *
  ∏ j : Fin (T.ratioNat - 1), ∏ b : T.PositiveTransverseEdge,
    boltzmannFactor D (T.axialHolonomy (η.1 ⟨j, by have := j.2; omega⟩)
      (η.1 ⟨j + 1, by have := j.2; omega⟩) (η.2 j) b)
end YangMills.Construction.ChessboardTori.TransferSetup

namespace YangMills.Construction.ChessboardTori
namespace EvenIndexVector
def stretch (n : EvenIndexVector) (μ : Fin 4) {j : ℕ} (hj : 1 ≤ j) : EvenIndexVector where
  coord := scaleCoord n.coord μ j
  two_le := by
    rw [scaleCoord, Function.forall_update_iff n.coord (fun _ x => 2 ≤ x)]
    exact ⟨by nlinarith [n.two_le μ], fun i _ => n.two_le i⟩
  even := by
    rw [scaleCoord, Function.forall_update_iff n.coord (fun _ x => Even x)]
    exact ⟨(n.even μ).mul_left (j : ℤ), fun i _ => n.even i⟩
end EvenIndexVector
def TorusStretchBound.Statement : Prop := ∀ (O : CoupledGrid) (n : EvenIndexVector) (μ : Fin 4) (j : ℕ) (hj : 1 ≤ j),
    ∀ C ∈ O.grid.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := O.toChessboardSetup) C,
      (O.chessboardPartitionOn n C F).im = 0 ∧ (O.chessboardPartitionOn (n.stretch μ hj) C F).im = 0 ∧
      0 ≤ (O.chessboardPartitionOn (n.stretch μ hj) C F).re ∧ (O.chessboardPartitionOn (n.stretch μ hj) C F).re ≤
        (O.chessboardPartitionOn n C F).re ^ j

namespace TransferSetup
variable {S : ChessboardSetup} (T : TransferSetup S)
def slabLayer (m : SlabCount) (k : ℤ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset fun κ => Finset.Ico 0 (T.cellCounts m κ)).filter fun j => j T.axis = k
def IsLayerFunction (m : SlabCount) (k : ℤ) (F : (Fin 4 → ℤ) → S.GaugeField → ℂ) (Φ : T.SlabConfig → ℂ) : Prop :=
  ∀ U : (T.torusPeriods m).GaugeConfig, Φ (T.slabRestriction m (k : ZMod (m : ℕ)) U) = T.wilsonSlabBoltzmann
    (T.slabRestriction m (k : ZMod (m : ℕ)) U) * ∏ j ∈ T.slabLayer m k, F j ((T.torusPeriods m).liftGaugeField U)
def layerFunction (m : SlabCount) (k : ℤ) (F : (Fin 4 → ℤ) → S.GaugeField → ℂ) : T.SlabConfig → ℂ :=
  Classical.epsilon (T.IsLayerFunction m k F)
end TransferSetup
namespace CoupledGrid
variable (O : CoupledGrid)
structure EvenTransverseSection (_O : CoupledGrid) where
  axis : Fin 4
  transverseCells : TransverseAxis axis → ℤ
  two_le_transverseCells : ∀ ν, 2 ≤ transverseCells ν
  even_transverseCells : ∀ ν, Even (transverseCells ν)
namespace EvenTransverseSection
variable {O} (P : O.EvenTransverseSection)
def transferSetup : TransferSetup O.toChessboardSetup where
  grid := O.grid
  axis := P.axis
  transverseCells := P.transverseCells
  two_le_transverseCells := P.two_le_transverseCells
def cellCounts (m : SlabCount) (hm : Even (m : ℕ)) : EvenIndexVector where
  coord := P.transferSetup.cellCounts m
  two_le := P.transferSetup.two_le_cellCounts m
  even ν := by
    unfold TransferSetup.cellCounts; split_ifs with hν
    · exact_mod_cast hm
    · exact P.even_transverseCells _
end EvenTransverseSection
theorem exists_cellCounts_eq (n : EvenIndexVector) (μ : Fin 4) : ∃ (P : O.EvenTransverseSection)
    (m : SlabCount) (hm : Even (m : ℕ)), P.axis = μ ∧ ((m : ℕ) : ℤ) = n.coord μ ∧ P.cellCounts m hm = n := by
  have h0 : (0 : ℤ) ≤ n.coord μ := by have := n.two_le μ; omega
  have hc : (((n.coord μ).toNat : ℕ) : ℤ) = n.coord μ := Int.toNat_of_nonneg h0
  have h2 : 2 ≤ (n.coord μ).toNat := by have := n.two_le μ; omega
  have he : Even (n.coord μ).toNat := by
    have := n.even μ; rw [← hc] at this; exact_mod_cast this
  refine ⟨⟨μ, fun ν => n.coord ν.1, fun ν => n.two_le ν.1, fun ν => n.even ν.1⟩,
    ⟨(n.coord μ).toNat, h2⟩, he, rfl, hc, ?_⟩
  refine EvenIndexVector.ext (funext fun ν => ?_)
  change (if hν : ν = μ then _ else _) = _
  split_ifs with hν
  · subst hν; exact hc
  · rfl
def NextLayerReflects (P : O.EvenTransverseSection) (m : SlabCount)
    (F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k ≤ ((m : ℕ) : ℤ) - 2 → (∀ j ∈ P.transferSetup.slabLayer m k,
      F (j + Pi.single P.axis 1) = O.grid.transportTo (O.grid.cell j) (O.grid.cell (j + Pi.single P.axis 1)) (F j)) →
    P.transferSetup.layerFunction m (k + 1) F = P.transferSetup.reflectConj (P.transferSetup.layerFunction m k F)
def ReflectionBoundForFamily (P : O.EvenTransverseSection) (m : SlabCount) (hm : Even (m : ℕ))
    (F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ) : Prop :=
  (∀ k ∈ Finset.Ico (0 : ℤ) ((m : ℕ) : ℤ), O.cellFamilyIntegral (P.cellCounts m hm) (O.grid.reflectFamily P.axis k F) =
      P.transferSetup.alternatingSlabIntegral m hm (P.transferSetup.layerFunction m k F) ∧
    (O.cellFamilyIntegral (P.cellCounts m hm) (O.grid.reflectFamily P.axis k F)).im = 0 ∧
    0 ≤ (O.cellFamilyIntegral (P.cellCounts m hm) (O.grid.reflectFamily P.axis k F)).re) ∧
  ‖O.cellFamilyIntegral (P.cellCounts m hm) F‖ ≤ ∏ k ∈ Finset.Ico (0 : ℤ) ((m : ℕ) : ℤ),
      (O.cellFamilyIntegral (P.cellCounts m hm) (O.grid.reflectFamily P.axis k F)).re ^ (1 / ((m : ℕ) : ℝ))
def ChessboardPartitionsNonneg (n : EvenIndexVector) : Prop :=
  ∀ C ∈ O.grid.cellSet, ∀ F ∈ ReflectionGrid.cellObservables (D := O.toChessboardSetup) C,
    (O.chessboardPartitionOn n C F).im = 0 ∧ 0 ≤ (O.chessboardPartitionOn n C F).re
def ChessboardBoundForFamily (n : EvenIndexVector) (F : (Fin 4 → ℤ) → O.toChessboardSetup.GaugeField → ℂ) : Prop :=
  ‖O.cellFamilyIntegral n F‖ ≤ ∏ k ∈ n.indexBox, (O.chessboardPartitionOn n (O.grid.cell k) (F k)).re ^
      (1 / ((∏ κ, n.coord κ : ℤ) : ℝ))
end CoupledGrid
end YangMills.Construction.ChessboardTori
