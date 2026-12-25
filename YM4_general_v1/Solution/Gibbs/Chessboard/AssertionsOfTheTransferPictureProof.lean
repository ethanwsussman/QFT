import Solution.Gibbs.Chessboard.MirrorGridOrientationsAndReflectionProducts  set_option autoImplicit false
noncomputable section  open MeasureTheory Set  namespace YangMills.Construction.ChessboardTori
def scaleCoord (n : Fin 4 → ℤ) (μ : Fin 4) (j : ℕ) : Fin 4 → ℤ := Function.update n μ ((j : ℤ) * n μ)
abbrev TransverseAxis (μ : Fin 4) : Type := {ν : Fin 4 // ν ≠ μ}
abbrev SlabCount : Type := {m : ℕ // 2 ≤ m}
instance (m : SlabCount) : NeZero (m : ℕ) := ⟨by have := m.2; omega⟩
def addCircleCast {p q : ℝ} (h : p = q) : AddCircle p ≃+ AddCircle q := by subst h; exact AddEquiv.refl _
theorem addCircleCast_coe {p q : ℝ} (h : p = q) (z : ℝ) : addCircleCast h (z : AddCircle p) = (z : AddCircle q) := by subst h; rfl
structure TransferSetup (D : ChessboardSetup) where
  grid : ReflectionGrid D
  axis : Fin 4
  transverseCells : TransverseAxis axis → ℤ
  two_le_transverseCells : ∀ ν, 2 ≤ transverseCells ν
namespace TransferSetup  variable {D : ChessboardSetup} (T : TransferSetup D)
def ratioNat : ℕ := T.grid.cellRatio.toNat
theorem natCast_ratioNat : (T.ratioNat : ℤ) = T.grid.cellRatio := Int.toNat_of_nonneg (by have := T.grid.two_le_cellRatio; omega)
theorem two_le_ratioNat : 2 ≤ T.ratioNat := by have h := T.natCast_ratioNat; have := T.grid.two_le_cellRatio; omega
def cellCounts (m : SlabCount) (ν : Fin 4) : ℤ := if h : ν = T.axis then ((m : ℕ) : ℤ) else T.transverseCells ⟨ν, h⟩
theorem two_le_cellCounts (m : SlabCount) (ν : Fin 4) : 2 ≤ T.cellCounts m ν := by unfold cellCounts; split_ifs with h; · { exact_mod_cast m.2 }; · { exact T.two_le_transverseCells _ }
def torusPeriods (m : SlabCount) : PeriodSubgroup D := T.grid.boxPeriods (T.cellCounts m) (T.two_le_cellCounts m)
def sliceTime (i : ℤ) : ℝ := T.grid.origin T.axis - D.mesh / 2 + i * D.mesh
abbrev SliceLabel (m : SlabCount) : Type := ZMod ((m : ℕ) * T.ratioNat)
instance (m : SlabCount) : NeZero ((m : ℕ) * T.ratioNat) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by have := T.two_le_ratioNat; omega)⟩
def slabSliceIndex (m : SlabCount) (k : ZMod (m : ℕ)) (j : ℤ) : T.SliceLabel m := (((k.cast : ℤ) * (T.ratioNat : ℤ) + j : ℤ) : ZMod ((m : ℕ) * T.ratioNat))
def transverseSide (ν : TransverseAxis T.axis) : ℝ := (T.transverseCells ν : ℝ) * T.grid.cellSide
abbrev TransverseTorus : Type := (ν : TransverseAxis T.axis) → AddCircle (T.transverseSide ν)
def transverseLattice : AddSubgroup T.TransverseTorus := AddSubgroup.pi univ fun ν => AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν))
abbrev TransverseSite : Type := ↥T.transverseLattice
def transverseVector (ν : TransverseAxis T.axis) (s : ℝ) : T.TransverseTorus := Pi.single ν (s : AddCircle (T.transverseSide ν))
def transverseStep (ν : TransverseAxis T.axis) : T.TransverseSite := ⟨T.transverseVector ν D.mesh, (AddSubgroup.mem_pi _).mpr fun ν' _ => by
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
theorem target_sub_source (b : T.PositiveTransverseEdge) : b.1.target - b.1.source = T.transverseStep (T.edgeAxis b) := b.2.choose_spec
def forwardEdge (y : T.TransverseSite) (ν : TransverseAxis T.axis) : T.PositiveTransverseEdge := ⟨⟨y, y + T.transverseStep ν, ν, Or.inl (by simp)⟩, ν, by simp⟩
@[ext]
structure TransverseFace where
  corner : T.TransverseSite
  axis₁ : TransverseAxis T.axis
  axis₂ : TransverseAxis T.axis
  axis₁_lt_axis₂ : axis₁.1 < axis₂.1
instance : Finite T.TransverseSite := by
  have hfin (ν) : Finite ↥(AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν))) := by have hc : (T.transverseSide ν) = ((T.transverseCells ν * T.grid.cellRatio : ℤ) : ℝ) * D.mesh := (by rw [transverseSide, T.grid.cellSide_eq]; push_cast; ring); exact IsOfFinAddOrder.finite_zmultiples (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨T.transverseCells ν * T.grid.cellRatio, (by exact mul_ne_zero (by have := T.two_le_transverseCells ν; omega) (by have := T.grid.two_le_cellRatio; omega)), (by rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← hc]; exact AddCircle.coe_period _)⟩)
  exact Finite.of_injective (β := (ν : TransverseAxis T.axis) → ↥(AddSubgroup.zmultiples ((D.mesh : ℝ) : AddCircle (T.transverseSide ν)))) (fun y ν => ⟨(y : T.TransverseTorus) ν, (AddSubgroup.mem_pi _).mp y.2 ν (mem_univ ν)⟩) (@fun y y' h => Subtype.ext (funext fun ν => congrArg Subtype.val (congrFun h ν)))
instance : Finite T.TransverseEdge := Finite.of_injective (fun b : T.TransverseEdge => (b.source, b.target)) fun _ _ h => TransverseEdge.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
instance : Finite T.TransverseFace := Finite.of_injective (fun q : T.TransverseFace => (q.corner, q.axis₁, q.axis₂)) fun q q' h => by simp only [Prod.mk.injEq] at h; exact TransverseFace.ext h.1 h.2.1 h.2.2
instance : Fintype T.PositiveTransverseEdge := Fintype.ofFinite _
instance : Fintype T.TransverseFace := Fintype.ofFinite _
theorem sideLengths_axis (m : SlabCount) : (T.torusPeriods m).sideLengths T.axis = (((m : ℕ) * T.ratioNat : ℕ) : ℝ) * D.mesh := by change (((T.cellCounts m T.axis * T.grid.cellRatio : ℤ) : ℝ)) * D.mesh = _; rw [cellCounts, dif_pos rfl, ← T.natCast_ratioNat]; push_cast; ring
theorem transverseSide_eq_sideLengths (m : SlabCount) (ν : TransverseAxis T.axis) : T.transverseSide ν = (T.torusPeriods m).sideLengths ν.1 := by change _ = (((T.cellCounts m ν.1 * T.grid.cellRatio : ℤ) : ℝ)) * D.mesh; rw [cellCounts, dif_neg ν.2, transverseSide, T.grid.cellSide_eq]; push_cast; ring
def torusPoint (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) : (T.torusPeriods m).TorusSpace := fun ν => if h : ν = T.axis then (t : AddCircle ((T.torusPeriods m).sideLengths ν))
    else addCircleCast (T.transverseSide_eq_sideLengths m ⟨ν, h⟩) (y ⟨ν, h⟩)
theorem torusPoint_axis (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) : T.torusPoint m t y T.axis = (t : AddCircle ((T.torusPeriods m).sideLengths T.axis)) := dif_pos rfl
theorem torusPoint_transverse (m : SlabCount) (t : ℝ) (y : T.TransverseTorus) (ν : TransverseAxis T.axis) : T.torusPoint m t y ν.1 = addCircleCast (T.transverseSide_eq_sideLengths m ν) (y ν) := dif_neg ν.2
theorem torusPoint_congr (m : SlabCount) {t t' : ℝ} (h : (t : AddCircle ((T.torusPeriods m).sideLengths T.axis)) = t') (y : T.TransverseTorus) : T.torusPoint m t y = T.torusPoint m t' y := funext fun ν => by rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν; · { rw [torusPoint_axis, torusPoint_axis, h] }; · { simp only [torusPoint, dif_neg hν] }
theorem torusPoint_add (m : SlabCount) (t s : ℝ) (y z : T.TransverseTorus) : T.torusPoint m (t + s) (y + z) = T.torusPoint m t y + T.torusPoint m s z := funext fun ν => by change _ = T.torusPoint m t y ν + T.torusPoint m s z ν; rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν; · { simp only [torusPoint_axis, AddCircle.coe_add] }; · { simp only [Pi.add_apply, torusPoint, dif_neg hν, map_add] }
abbrev gridStepAt (m : SlabCount) (ν : Fin 4) : (T.torusPeriods m).GridPoint := BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) (T.torusPeriods m).sideLengths ν
theorem gridStepAt_apply (m : SlabCount) (ν ν' : Fin 4) : ((T.gridStepAt m ν : (T.torusPeriods m).GridPoint) : (T.torusPeriods m).TorusSpace) ν' = ((D.mesh * (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) ν' : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν')) := rfl
theorem torusPoint_transverseVector (m : SlabCount) (ν : TransverseAxis T.axis) : T.torusPoint m 0 (T.transverseVector ν D.mesh) = (T.gridStepAt m ν.1 : (T.torusPeriods m).GridPoint) := funext fun ν' => by
  rw [gridStepAt_apply]; rcases (open Classical in Decidable.em (ν' = T.axis)) with rfl | hν
  · rw [torusPoint_axis, Pi.single_eq_of_ne ν.2.symm, mul_zero]
  · change T.torusPoint m 0 (T.transverseVector ν D.mesh) (⟨ν', hν⟩ : TransverseAxis T.axis).1 = _; rw [torusPoint_transverse]; rcases (open Classical in Decidable.em ((⟨ν', hν⟩ : TransverseAxis T.axis) = ν)) with rfl | h
    · { rw [transverseVector, Pi.single_eq_same, addCircleCast_coe, Pi.single_eq_same, mul_one] }; · { have h' : ν' ≠ ν.1 := fun e => h (Subtype.ext e); rw [transverseVector, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h', mul_zero]; exact addCircleCast_coe _ 0 }
theorem torusPoint_mesh (m : SlabCount) : T.torusPoint m D.mesh 0 = (T.gridStepAt m T.axis : (T.torusPeriods m).GridPoint) := funext fun ν' => by rw [gridStepAt_apply]; rcases (open Classical in Decidable.em (ν' = T.axis)) with rfl | hν; · { rw [torusPoint_axis, Pi.single_eq_same, mul_one] }; · { change T.torusPoint m D.mesh 0 (⟨ν', hν⟩ : TransverseAxis T.axis).1 = _; rw [torusPoint_transverse, Pi.single_eq_of_ne hν, mul_zero]; exact addCircleCast_coe _ 0 }
theorem exists_sliceTime_eq : ∃ i₀ : ℤ, ∀ i : ℤ, T.sliceTime i = ((i₀ + i : ℤ) : ℝ) * D.mesh := by obtain ⟨i₀, h⟩ := T.grid.origin_mem T.axis; exact ⟨i₀, fun i => by rw [sliceTime, h]; push_cast; ring⟩
theorem coe_sliceTime_eq_iff (m : SlabCount) (c c' : ℤ) : ((T.sliceTime c : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis)) = ((T.sliceTime c' : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis)) ↔ (c : T.SliceLabel m) = (c' : T.SliceLabel m) := by obtain ⟨i₀, h₀⟩ := T.exists_sliceTime_eq; rw [h₀, h₀, TorusMetric.gridCast_eq_iff_zmod D.mesh_pos.ne' (T.sideLengths_axis m)]; simp
theorem torusPoint_mem (m : SlabCount) (i : ℤ) (y : T.TransverseSite) : T.torusPoint m (T.sliceTime i) (y : T.TransverseTorus) ∈ (T.torusPeriods m).gridSubgroup := by obtain ⟨i₀, hi₀⟩ := T.exists_sliceTime_eq; have hy (ν) : ∃ z : ℤ, (y : T.TransverseTorus) ν = (((z : ℝ) * D.mesh : ℝ) : AddCircle (T.transverseSide ν)) := (by obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp ((AddSubgroup.mem_pi _).mp y.2 ν (mem_univ ν)); refine ⟨z, ?_⟩; rw [← hz, ← zsmul_eq_mul]; rfl); choose z hz using hy; refine ⟨fun ν => if h : ν = T.axis then i₀ + i else z ⟨ν, h⟩, funext fun ν => ?_⟩; rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν; · { rw [torusPoint_axis]; change _ = ((((if h : T.axis = T.axis then i₀ + i else z ⟨T.axis, h⟩ : ℤ) : ℝ) * D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis)); rw [dif_pos rfl, hi₀] }; · { change T.torusPoint m _ _ (⟨ν, hν⟩ : TransverseAxis T.axis).1 = _; rw [torusPoint_transverse, hz, addCircleCast_coe]; change _ = ((((if h : ν = T.axis then i₀ + i else z ⟨ν, h⟩ : ℤ) : ℝ) * D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)); rw [dif_neg hν] }
def gridSite (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : (T.torusPeriods m).GridPoint := ⟨T.torusPoint m (T.sliceTime (i.cast : ℤ)) (y : T.TransverseTorus), T.torusPoint_mem m _ y⟩
theorem gridSite_add_transverseStep (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) (ν : TransverseAxis T.axis) : T.gridSite m i (y + T.transverseStep ν) = T.gridSite m i y + T.gridStepAt m ν.1 := Subtype.ext (by
  simpa only [add_zero, T.torusPoint_transverseVector] using! T.torusPoint_add m (T.sliceTime (i.cast : ℤ)) 0 (y : T.TransverseTorus) (T.transverseVector ν D.mesh))
theorem gridSite_add_one (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : T.gridSite m (i + 1) y = T.gridSite m i y + T.gridStepAt m T.axis := Subtype.ext (by
  change T.torusPoint m (T.sliceTime ((i + 1).cast : ℤ)) (y : T.TransverseTorus) = T.torusPoint m (T.sliceTime (i.cast : ℤ)) (y : T.TransverseTorus) + _
  have h := T.torusPoint_add m (T.sliceTime (i.cast : ℤ)) D.mesh (y : T.TransverseTorus) 0
  rw [add_zero, T.torusPoint_mesh] at h; refine Eq.trans (T.torusPoint_congr m ?_ _) h
  rw [show T.sliceTime (i.cast : ℤ) + D.mesh = T.sliceTime ((i.cast : ℤ) + 1) by simp [sliceTime, add_mul, add_assoc]]
  exact (T.coe_sliceTime_eq_iff m _ _).mpr (by simp))
theorem isNeighbourStep_of_eq_add (m : SlabCount) {x x' : (T.torusPeriods m).GridPoint} {ν : Fin 4} (h : x' = x + T.gridStepAt m ν) : BoxTorus.IsNeighbourStep x x' ν 1 := by subst h; exact ⟨Or.inl rfl, by simp [BoxTorus.translate, BoxTorus.gridStep]⟩
def sliceEdge (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) : (T.torusPeriods m).DirectedEdge where
  source := T.gridSite m i b.1.source
  target := T.gridSite m i b.1.target
  isNeighbour := ⟨(T.edgeAxis b).1, 1, T.isNeighbourStep_of_eq_add m (by rw [← gridSite_add_transverseStep, ← target_sub_source, add_sub_cancel])⟩
def axialEdge (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : (T.torusPeriods m).DirectedEdge where
  source := T.gridSite m i y
  target := T.gridSite m (i + 1) y
  isNeighbour := ⟨T.axis, 1, T.isNeighbourStep_of_eq_add m (T.gridSite_add_one m i y)⟩
def sliceFace (m : SlabCount) (i : T.SliceLabel m) (q : T.TransverseFace) : (T.torusPeriods m).Face := ⟨T.gridSite m i q.corner, q.axis₁.1, q.axis₂.1, q.axis₁_lt_axis₂⟩
def axialFace (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) : (T.torusPeriods m).Face := ⟨T.gridSite m i b.1.source, min T.axis (T.edgeAxis b).1, max T.axis (T.edgeAxis b).1, min_lt_max.mpr (T.edgeAxis b).2.symm⟩
end TransferSetup  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori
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
end EvenIndexVector  namespace CoupledGrid  variable (O : CoupledGrid)  end CoupledGrid  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori.TransferSetup  variable {D : ChessboardSetup} (T : TransferSetup D)  end YangMills.Construction.ChessboardTori.TransferSetup  namespace YangMills.Construction.ChessboardTori  namespace EvenIndexVector
def stretch (n : EvenIndexVector) (μ : Fin 4) {j : ℕ} (hj : 1 ≤ j) : EvenIndexVector where
  coord := scaleCoord n.coord μ j
  two_le := by rw [scaleCoord, Function.forall_update_iff n.coord (fun _ x => 2 ≤ x)]; exact ⟨by nlinarith [n.two_le μ], fun i _ => n.two_le i⟩
  even := by rw [scaleCoord, Function.forall_update_iff n.coord (fun _ x => Even x)]; exact ⟨(n.even μ).mul_left (j : ℤ), fun i _ => n.even i⟩
end EvenIndexVector  namespace TransferSetup  variable {S : ChessboardSetup} (T : TransferSetup S)
def slabLayer (m : SlabCount) (k : ℤ) : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun κ => Finset.Ico 0 (T.cellCounts m κ)).filter fun j => j T.axis = k
end TransferSetup  namespace CoupledGrid  variable (O : CoupledGrid)
structure EvenTransverseSection (_O : CoupledGrid) where
  axis : Fin 4
  transverseCells : TransverseAxis axis → ℤ
  two_le_transverseCells : ∀ ν, 2 ≤ transverseCells ν
  even_transverseCells : ∀ ν, Even (transverseCells ν)
namespace EvenTransverseSection  variable {O} (P : O.EvenTransverseSection)
def transferSetup : TransferSetup O.toChessboardSetup := ⟨O.grid, P.axis, P.transverseCells, P.two_le_transverseCells⟩
def cellCounts (m : SlabCount) (hm : Even (m : ℕ)) : EvenIndexVector where
  coord := P.transferSetup.cellCounts m
  two_le := P.transferSetup.two_le_cellCounts m
  even ν := by
    unfold TransferSetup.cellCounts; split_ifs with hν
    · { exact_mod_cast hm }; · { exact P.even_transverseCells _ }
end EvenTransverseSection
theorem exists_cellCounts_eq (n : EvenIndexVector) (μ : Fin 4) : ∃ (P : O.EvenTransverseSection) (m : SlabCount) (hm : Even (m : ℕ)), P.axis = μ ∧ ((m : ℕ) : ℤ) = n.coord μ ∧ P.cellCounts m hm = n := by have h0 : (0 : ℤ) ≤ n.coord μ := (by have := n.two_le μ; omega); have hc : (((n.coord μ).toNat : ℕ) : ℤ) = n.coord μ := Int.toNat_of_nonneg h0; have h2 : 2 ≤ (n.coord μ).toNat := (by have := n.two_le μ; omega); have he : Even (n.coord μ).toNat := (by have := n.even μ; rw [← hc] at this; exact_mod_cast this); refine ⟨⟨μ, fun ν => n.coord ν.1, fun ν => n.two_le ν.1, fun ν => n.even ν.1⟩, ⟨(n.coord μ).toNat, h2⟩, he, rfl, hc, EvenIndexVector.ext (funext fun ν => ?_)⟩; change (if hν : ν = μ then _ else _) = _; split_ifs with hν; · { subst hν; exact hc }; · { rfl }
end CoupledGrid  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori.TransferSetup  variable {D : ChessboardSetup} (T : TransferSetup D)
def edgeOfSlices (m : SlabCount) : (T.SliceLabel m × T.PositiveTransverseEdge) ⊕ (T.SliceLabel m × T.TransverseSite) → (T.torusPeriods m).DirectedEdge
  | .inl (i, b) => T.sliceEdge m i b
  | .inr (i, y) => T.axialEdge m i y
def faceOfSlices (m : SlabCount) : (T.SliceLabel m × T.TransverseFace) ⊕ (T.SliceLabel m × T.PositiveTransverseEdge) → (T.torusPeriods m).Face
  | .inl (i, q) => T.sliceFace m i q
  | .inr (i, b) => T.axialFace m i b
def transverseSiteOfInt (z : TransverseAxis T.axis → ℤ) : T.TransverseSite := ⟨fun ν => (((z ν : ℝ) * D.mesh : ℝ) : AddCircle (T.transverseSide ν)), (AddSubgroup.mem_pi _).mpr fun ν _ => AddSubgroup.mem_zmultiples_iff.mpr ⟨z ν, by
      rw [← zsmul_eq_mul]
      rfl⟩⟩
theorem gridSite_inj (m : SlabCount) {i i' : T.SliceLabel m} {y y' : T.TransverseSite} (h : T.gridSite m i y = T.gridSite m i' y') : i = i' ∧ y = y' := by have hv := congrArg (fun x : (T.torusPeriods m).GridPoint => (x : (T.torusPeriods m).TorusSpace)) h; constructor; · { have := congrFun hv T.axis; simp only [gridSite, torusPoint_axis, coe_sliceTime_eq_iff] at this; simpa using this }; · { refine Subtype.ext (funext fun ν => ?_); have := congrFun hv ν.1; simp only [gridSite, torusPoint_transverse] at this; exact (addCircleCast (T.transverseSide_eq_sideLengths m ν)).injective this }
theorem gridSite_surjective (m : SlabCount) (x : (T.torusPeriods m).GridPoint) : ∃ i y, T.gridSite m i y = x := by
  obtain ⟨i₀, h₀⟩ := T.exists_sliceTime_eq; obtain ⟨n, hn⟩ := x.2; refine ⟨((n T.axis - i₀ : ℤ) : T.SliceLabel m), T.transverseSiteOfInt fun ν => n ν.1, ?_⟩; refine Subtype.ext (funext fun ν => ?_); rw [hn]; rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | hν
  · simp only [gridSite, torusPoint_axis, h₀]; change _ = (((n T.axis : ℝ) * D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths T.axis)); rw [TorusMetric.gridCast_eq_iff_zmod D.mesh_pos.ne' (T.sideLengths_axis m)]; simp
  · simp only [gridSite, torusPoint, dif_neg hν, transverseSiteOfInt, addCircleCast_coe] <;> rfl
theorem coe_mesh_ne_zero (m : SlabCount) (ν : Fin 4) : ((D.mesh : ℝ) : AddCircle ((T.torusPeriods m).sideLengths ν)) ≠ 0 := fun h => by have hd := (TorusMetric.gridCast_eq_zero_iff (S := (T.torusPeriods m).sideLengths ν) (N := (T.torusPeriods m).mult ν) D.mesh_pos.ne' rfl 1).mp (by simpa using h); exact (not_le_of_gt ((by decide : (1 : ℤ) < 4).trans_le ((T.torusPeriods m).four_le_mult ν))) (Int.le_of_dvd one_pos hd)
theorem gridStepAt_injective (m : SlabCount) : Function.Injective (T.gridStepAt m) := fun ⦃ν⦄ ⦃ν'⦄ h => by by_contra hne; have := congrFun (congrArg Subtype.val h) ν; rw [gridStepAt_apply, gridStepAt_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_one, mul_zero] at this; exact T.coe_mesh_ne_zero m ν this
theorem transverseStep_injective : Function.Injective T.transverseStep := fun ⦃ν⦄ ⦃ν'⦄ h => by let m : SlabCount := ⟨2, le_rfl⟩; have h₁ := T.gridSite_add_transverseStep m 0 0 ν; rw [h, (T.gridSite_add_transverseStep m 0 0 ν')] at h₁; exact Subtype.ext (T.gridStepAt_injective m (add_left_cancel h₁).symm)
theorem forwardEdge_source_edgeAxis (b : T.PositiveTransverseEdge) : T.forwardEdge b.1.source (T.edgeAxis b) = b := Subtype.ext (TransverseEdge.ext rfl (eq_add_of_sub_eq' (T.target_sub_source b)).symm)
theorem edgeAxis_forwardEdge (y : T.TransverseSite) (ν : TransverseAxis T.axis) : T.edgeAxis (T.forwardEdge y ν) = ν := by apply T.transverseStep_injective; rw [← T.target_sub_source]; exact add_sub_cancel_left _ _
theorem sliceEdge_isForward (m : SlabCount) (i : T.SliceLabel m) (b : T.PositiveTransverseEdge) : (T.sliceEdge m i b).IsForward := ⟨(T.edgeAxis b).1, T.isNeighbourStep_of_eq_add m (by
    change T.gridSite m i b.1.target = T.gridSite m i b.1.source + _
    rw [← gridSite_add_transverseStep, ← target_sub_source, add_sub_cancel])⟩
theorem axialEdge_isForward (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : (T.axialEdge m i y).IsForward := ⟨T.axis, T.isNeighbourStep_of_eq_add m (T.gridSite_add_one m i y)⟩
theorem sliceLabel_one_ne_zero (m : SlabCount) : (1 : T.SliceLabel m) ≠ 0 := by have hr := T.two_le_ratioNat; have hm := m.2; have : Fact (1 < (m : ℕ) * T.ratioNat) := ⟨by nlinarith⟩; exact one_ne_zero
theorem edgeOfSlices_injective (m : SlabCount) : Function.Injective (T.edgeOfSlices m) := by
  have distinct (i j : T.SliceLabel m) (b : T.PositiveTransverseEdge) (y : T.TransverseSite) : T.sliceEdge m i b ≠ T.axialEdge m j y := fun h => by obtain ⟨hs, ht⟩ := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h), T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.target h); exact T.sliceLabel_one_ne_zero m (by simpa using ht.1.symm.trans hs.1)
  rintro (⟨i, b⟩ | ⟨i, y⟩) (⟨i', b'⟩ | ⟨i', y'⟩) h; · { obtain ⟨rfl, hs⟩ := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h); rw [(Subtype.ext (TransverseEdge.ext hs (T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.target h)).2) : b = b')] }; · { exact absurd h (distinct i i' b y') }; · { exact absurd h.symm (distinct i' i b' y) }; · { obtain ⟨rfl, rfl⟩ := T.gridSite_inj m (congrArg BoxTorus.DirectedEdge.source h); rfl }
theorem edgeFrom_transverse (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) (ν : TransverseAxis T.axis) : BoxTorus.edgeFrom (T.gridSite m i y) ν.1 = T.sliceEdge m i (T.forwardEdge y ν) := BoxTorus.DirectedEdge.ext rfl (T.gridSite_add_transverseStep m i y ν).symm
theorem edgeFrom_axis (m : SlabCount) (i : T.SliceLabel m) (y : T.TransverseSite) : BoxTorus.edgeFrom (T.gridSite m i y) T.axis = T.axialEdge m i y := BoxTorus.DirectedEdge.ext rfl (T.gridSite_add_one m i y).symm
theorem range_edgeOfSlices (m : SlabCount) : range (T.edgeOfSlices m) = {l | l.IsForward} := by
  ext l; refine ⟨?_, fun ⟨ν, hν⟩ => ?_⟩
  · rintro ⟨⟨i, b⟩ | ⟨i, y⟩, rfl⟩
    · { exact T.sliceEdge_isForward m i b }; · { exact T.axialEdge_isForward m i y }
  · obtain ⟨hh, ⟨i, y, hy⟩⟩ := (show l.target = l.source + T.gridStepAt m ν from Subtype.ext (by simpa only [one_mul] using! hν.2)), T.gridSite_surjective m l.source; have hl : l = BoxTorus.edgeFrom (T.gridSite m i y) ν := BoxTorus.DirectedEdge.ext hy.symm (by rw [hh, hy]; rfl); rcases (open Classical in Decidable.em (ν = T.axis)) with rfl | h
    · { exact ⟨.inr (i, y), by rw [hl, edgeFrom_axis]; rfl⟩ }; · { exact ⟨.inl (i, T.forwardEdge y ⟨ν, h⟩), (hl.trans (T.edgeFrom_transverse m i y ⟨ν, h⟩)).symm⟩ }
def forwardEdgeEquiv (m : SlabCount) : (T.SliceLabel m × T.PositiveTransverseEdge) ⊕ (T.SliceLabel m × T.TransverseSite) ≃ (T.torusPeriods m).ForwardEdge := (Equiv.ofInjective _ (T.edgeOfSlices_injective m)).trans (Set.equivOfEq (T.range_edgeOfSlices m))
theorem faceOfSlices_bijective (m : SlabCount) : Function.Bijective (T.faceOfSlices m) := by
  have distinct (i j : T.SliceLabel m) (q : T.TransverseFace) (b : T.PositiveTransverseEdge) : T.sliceFace m i q ≠ T.axialFace m j b := fun h => by have h₁ : q.axis₁.1 = min T.axis (T.edgeAxis b).1 := congrArg BoxTorus.Face.dir₁ h; have h₂ : q.axis₂.1 = max T.axis (T.edgeAxis b).1 := congrArg BoxTorus.Face.dir₂ h; exact (le_total T.axis (T.edgeAxis b).1).elim (fun hle => q.axis₁.2 (by rw [h₁, min_eq_left hle])) (fun hle => q.axis₂.2 (by rw [h₂, max_eq_left hle]))
  refine ⟨?_, fun ⟨x, ν, ρ, hνρ⟩ => ?_⟩
  · rintro (⟨i, q⟩ | ⟨i, b⟩) (⟨i', q'⟩ | ⟨i', b'⟩) h
    · { have hb := T.gridSite_inj m (congrArg BoxTorus.Face.corner h); obtain rfl := hb.1; rw [(TransverseFace.ext hb.2 (Subtype.ext (congrArg BoxTorus.Face.dir₁ h)) (Subtype.ext (congrArg BoxTorus.Face.dir₂ h)) : q = q')] }; · { exact absurd h (distinct i i' q b') }; · { exact absurd h.symm (distinct i' i q' b) }
    · have hb := T.gridSite_inj m (congrArg BoxTorus.Face.corner h); have h₁ : min T.axis (T.edgeAxis b).1 = min T.axis (T.edgeAxis b').1 := congrArg BoxTorus.Face.dir₁ h; have h₂ : max T.axis (T.edgeAxis b).1 = max T.axis (T.edgeAxis b').1 := congrArg BoxTorus.Face.dir₂ h; obtain rfl := hb.1
      suffices hd : T.edgeAxis b = T.edgeAxis b' by rw [(show b = b' by rw [← T.forwardEdge_source_edgeAxis b, ← T.forwardEdge_source_edgeAxis b', hd, hb.2])]
      apply Subtype.ext; simp only [min_def, max_def] at h₁ h₂
      split_ifs at h₁ h₂ <;> order
  · obtain ⟨i, y, rfl⟩ := T.gridSite_surjective m x
    have axial (d : TransverseAxis T.axis) (h : min T.axis d.1 = ν) (h' : max T.axis d.1 = ρ) : ∃ a, T.faceOfSlices m a = ⟨T.gridSite m i y, ν, ρ, hνρ⟩ := by refine ⟨.inr (i, T.forwardEdge y d), BoxTorus.Face.ext rfl ?_ ?_⟩ <;> simp [faceOfSlices, axialFace, edgeAxis_forwardEdge, h, h']
    by_cases h₁ : ν = T.axis
    · subst ν; exact axial ⟨ρ, hνρ.ne'⟩ (min_eq_left hνρ.le) (max_eq_right hνρ.le)
    by_cases h₂ : ρ = T.axis
    · subst ρ; exact axial ⟨ν, h₁⟩ (min_eq_right hνρ.le) (max_eq_left hνρ.le)
    exact ⟨.inl (i, ⟨y, ⟨ν, h₁⟩, ⟨ρ, h₂⟩, hνρ⟩), rfl⟩
theorem slabSliceIndex_eq_of_intCast (m : SlabCount) {c : ℤ} {k : ZMod (m : ℕ)} (hc : (c : ZMod (m : ℕ)) = k) (j : ℤ) : T.slabSliceIndex m k j = ((c * (T.ratioNat : ℤ) + j : ℤ) : T.SliceLabel m) := by rw [slabSliceIndex, ZMod.intCast_eq_intCast_iff_dvd_sub, add_sub_add_right_eq_sub, ← sub_mul, Nat.cast_mul]; exact mul_dvd_mul_right ((ZMod.intCast_eq_intCast_iff_dvd_sub (k.cast : ℤ) c m).mp (by simp [hc])) _
theorem slabSliceIndex_add_one (m : SlabCount) (k : ZMod (m : ℕ)) (j : ℤ) : T.slabSliceIndex m k (j + 1) = T.slabSliceIndex m k j + 1 := by simp [slabSliceIndex, add_assoc]
theorem slabSliceIndex_succ_zero (m : SlabCount) (k : ZMod (m : ℕ)) : T.slabSliceIndex m (k + 1) 0 = T.slabSliceIndex m k (T.ratioNat : ℤ) := by rw [T.slabSliceIndex_eq_of_intCast m (c := (k.cast : ℤ) + 1) (by simp) 0, slabSliceIndex, add_mul, one_mul, add_zero]
def sliceInSlab (m : SlabCount) (p : ZMod (m : ℕ) × Fin T.ratioNat) : T.SliceLabel m := T.slabSliceIndex m p.1 (((p.2 : ℕ) : ℤ) + 1)
theorem sliceInSlab_bijective (m : SlabCount) : Function.Bijective (T.sliceInSlab m) := by refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun i => ?_, by simp [ZMod.card]⟩; let n := (i - 1).val; have hr : 0 < T.ratioNat := lt_of_lt_of_le (by decide) T.two_le_ratioNat; exact ⟨(((n / T.ratioNat : ℕ) : ℤ), ⟨n % T.ratioNat, Nat.mod_lt _ hr⟩), (by rw [sliceInSlab, slabSliceIndex_add_one, T.slabSliceIndex_eq_of_intCast m (c := ↑(n / T.ratioNat)) rfl, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']; simp [n])⟩
abbrev SlabCoord : Type := (Fin T.ratioNat × T.PositiveTransverseEdge) ⊕ (Fin (T.ratioNat - 1) × T.TransverseSite)
/-- Reindex both edges and faces. A transverse label occurs at each slice, while an axial label belongs either to a slab or to its boundary. -/ def slabCoordIndex (m : SlabCount) (A B : Type) : (ZMod (m : ℕ) × ((Fin T.ratioNat × A) ⊕ (Fin (T.ratioNat - 1) × B))) ⊕ (ZMod (m : ℕ) × B) → (T.SliceLabel m × A) ⊕ (T.SliceLabel m × B)
  | .inl (k, .inl (j, b)) => .inl (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1), b)
  | .inl (k, .inr (j, y)) => .inr (T.slabSliceIndex m k (((j : ℕ) : ℤ) + 1), y)
  | .inr (k, y) => .inr (T.slabSliceIndex m k 0, y)
/-- The edge and face label sets are finite, so counting and covering suffice. -/ theorem slabCoordIndex_bijective (m : SlabCount) (A B : Type) [Finite A] [Finite B] : Function.Bijective (T.slabCoordIndex m A B) := by
  let : Fintype A := Fintype.ofFinite A; let : Fintype B := Fintype.ofFinite B; refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (⟨i, b⟩ | ⟨i, y⟩)
    · obtain ⟨⟨k, j⟩, rfl⟩ := (T.sliceInSlab_bijective m).2 i; exact ⟨.inl (k, .inl (j, b)), rfl⟩
    · obtain ⟨⟨k, j⟩, rfl⟩ := (T.sliceInSlab_bijective m).2 i
      if hj : (j : ℕ) + 1 < T.ratioNat then exact ⟨.inl (k, .inr (⟨j, by omega⟩, y)), rfl⟩ else ?neg
      · refine ⟨.inr (k + 1, y), ?_⟩; have hlast : (T.ratioNat : ℤ) = (j.val : ℤ) + 1 := (by omega); simp only [slabCoordIndex, sliceInSlab, T.slabSliceIndex_succ_zero, hlast]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card]; rw [← mul_add, add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ T.ratioNat by have := T.two_le_ratioNat; omega)]; ring
def slabCoordEquiv (m : SlabCount) : (ZMod (m : ℕ) × T.SlabCoord) ⊕ (ZMod (m : ℕ) × T.TransverseSite) ≃ (T.torusPeriods m).ForwardEdge := (Equiv.ofBijective _ (T.slabCoordIndex_bijective m T.PositiveTransverseEdge T.TransverseSite)).trans (T.forwardEdgeEquiv m)
