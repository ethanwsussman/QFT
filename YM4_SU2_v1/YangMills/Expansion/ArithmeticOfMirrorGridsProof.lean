import YangMills.Expansion.TheRatioIsBoundedProof
import YangMills.Lattice.Coordinates.GridDataOfEqualSides
open Set MeasureTheory
noncomputable section
namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ReflectionGridArithmetic
section Blocks
variable {D : ChessboardSetup} (g : ReflectionGrid D)
open CellsBlocksAndSigns (q_le_m cellsPerTorusSide_mul_cellSide)
theorem cellsAcross_eq (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m) :
    g.cellsAcross = (g.cellsPerTorusSide : ℝ) := by
  rw [ReflectionGrid.cellsAcross, ← cellsPerTorusSide_mul_cellSide g h]
  exact mul_div_cancel_right₀ _ g.cellSide_pos.ne'
theorem two_le_cellsPerTorusSide : 2 ≤ g.cellsPerTorusSide := by
  have hL : (1 : ℤ) ≤ D.L := by exact_mod_cast (le_trans (by norm_num) D.isAdmissible.2 : 1 ≤ D.L)
  have h : (1 : ℤ) ≤ (D.L : ℤ) ^ (((D.m : ℕ) : ℤ) - g.q).toNat := one_le_pow₀ hL
  simp only [ReflectionGrid.cellsPerTorusSide]; omega
theorem boxPeriods_eq_cubicPeriod (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    (hn : 2 ≤ g.cellsPerTorusSide) : g.boxPeriods (fun _ => g.cellsPerTorusSide) (fun _ => hn) = D.cubicPeriod := by
  refine ReflectedCopies.TiledMeanProof.periodSubgroup_ext _ _ (funext fun μ => ?_)
  have hq := q_le_m g h; have h1 := g.one_sub_K_le_q
  have e : (((D.m : ℕ) : ℤ) - g.q).toNat + (g.q + ((D.K : ℕ) : ℤ)).toNat = (D.m : ℕ) + (D.K : ℕ) := by omega
  change g.cellsPerTorusSide * g.cellRatio = 2 * (D.L : ℤ) ^ ((D.m : ℕ) + (D.K : ℕ))
  rw [ReflectionGrid.cellsPerTorusSide, ReflectionGrid.cellRatio, mul_assoc, ← pow_add, e]
/-- Compare both boxes as intervals in the product order. -/
theorem cell_subset_block_iff (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    (k j : Fin 4 → ℤ) : g.cell j ⊆ g.block k ↔ j ∈ g.blockIndices k := by
  let corner (i : Fin 4 → ℤ) (d : ℤ) : AmbientSpace := fun μ => g.origin μ + g.cellSide * ((i μ + d : ℤ) : ℝ)
  have box (i : Fin 4 → ℤ) (d : ℤ) :
      {x : AmbientSpace | ∀ μ, x μ - (g.origin μ + g.cellSide * i μ) ∈ Icc 0 (d * g.cellSide)} =
        Icc (corner i 0) (corner i d) := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, sub_nonneg, sub_le_iff_le_add', forall_and,
      Pi.le_def, corner, add_zero, Int.cast_add, Int.cast_zero, mul_zero, mul_add, ← add_assoc, mul_comm g.cellSide (d : ℝ)]
  have order (i j : Fin 4 → ℤ) (a b : ℤ) : corner i a ≤ corner j b ↔ ∀ μ, i μ + a ≤ j μ + b := by
    simp only [Pi.le_def, corner, add_le_add_iff_left, mul_le_mul_iff_right₀ g.cellSide_pos, Int.cast_le]
  have hc : g.cell j = Icc (corner j 0) (corner j 1) := by
    simpa only [ReflectionGrid.cell, Int.cast_one, one_mul] using box j 1
  rw [hc, ReflectionGrid.block, ← cellsPerTorusSide_mul_cellSide g h, box k,
    Icc_subset_Icc_iff ((order j j 0 1).2 (fun _ => by omega)), order, order]
  simp only [ReflectionGrid.blockIndices, mem_ofPred_eq, add_zero, le_sub_iff_add_le, forall_and]
theorem cellsWithin_block (h : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m)
    (k : Fin 4 → ℤ) : g.cellsWithin (g.block k) = g.cell '' g.blockIndices k := by
  ext S; constructor
  · rintro ⟨⟨j, rfl⟩, hsub⟩; exact ⟨j, (cell_subset_block_iff g h k j).mp hsub, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, (cell_subset_block_iff g h k j).mpr hj⟩
end Blocks
abbrev cutoffInt (D : ChessboardSetup) : ℤ := ((D.K : ℕ) : ℤ)
def edgeFamily (D : ChessboardSetup) {σ : Fin 4 → ℝ} (eL : BoxTorus.DirectedEdge D.L (cutoffInt D) σ ≃ D.PeriodicLink)
    (U : BoxTorus.GaugeConfig D.L (cutoffInt D) σ) : D.PeriodicLink → Matrices.ComplexMatrix2 :=
  fun b => (BoxTorus.edgeVariable U (eL.symm b) : Matrices.ComplexMatrix2)
open EqualSideGrids
def faceEquiv (D : ChessboardSetup) :
    BoxTorus.Face D.L (cutoffInt D) (sides D.L D.m) ≃ D.PeriodicPlaquette where
  toFun := plaquetteOfFace D.L D.m (cutoffInt D)
  invFun p := ⟨(gridPointEquivSite D.L D.m (cutoffInt D)).symm p.origin,
    p.firstAxis, p.secondAxis, p.firstAxis_lt_secondAxis⟩
  left_inv _ := BoxTorus.Face.ext rfl rfl rfl
  right_inv _ := PeriodicLattice.Plaquette.ext rfl rfl rfl
/-- The equal-side grid gives the right measure and action.  To match the lift it
suffices to identify a directed edge by its two projected endpoints. -/
def Matches (D : ChessboardSetup) (σ : Fin 4 → ℝ) : Prop :=
  ∃ eL : BoxTorus.DirectedEdge D.L (cutoffInt D) σ ≃ D.PeriodicLink,
    (BoxTorus.haarConfigMeasure D.L (cutoffInt D) σ).map (edgeFamily D eL) =
      PeriodicLattice.productHaarMeasure D.L D.m (cutoffInt D) ∧
    (∀ U, BoxTorus.wilsonAction U = PeriodicLattice.wilsonAction (edgeFamily D eL U)) ∧
    (∀ U, edgeFamily D eL U ∈ PeriodicLattice.compactGaugeFields D.L D.m (cutoffInt D)) ∧
    ∀ (b : D.Link) (c : BoxTorus.DirectedEdge D.L (cutoffInt D) σ),
      (c.source : BoxTorus.Space σ) = BoxTorus.projection σ b.initial →
      (c.target : BoxTorus.Space σ) = BoxTorus.projection σ b.terminal → eL c = D.projLink b
theorem cubicPeriodMatches (hG : EqualSideGrids.Statement) (D : ChessboardSetup) : D.CubicPeriodMatches := by
  have h : Matches D (sides D.L D.m) := by
    obtain ⟨⟨hb, hm⟩, hhol⟩ := hG D.toStandingParameters
    refine ⟨edgeEquivBond D.L D.m (cutoffInt D), hm, fun U => ?_, hb, @fun b c hs ht => ?_⟩
    · rw [BoxTorus.wilsonAction, PeriodicLattice.wilsonAction, ← finsum_comp_equiv (faceEquiv D)]
      refine finsum_congr fun p => ?_
      rw [BoxTorus.faceEnergy, PeriodicLattice.plaquetteCost, hhol]; rfl
    · exact PeriodicLattice.Bond.ext (Subtype.ext hs) (Subtype.ext ht)
  rw [show sides D.L D.m = D.cubicPeriod.sideLengths from (funext D.sideLengths_cubicPeriod).symm] at h
  obtain ⟨eL, hm, ha, hu, he⟩ := h; refine ⟨eL, hm, ha, fun U b => ?_⟩
  apply Subtype.ext; have hU : D.liftField (D.linkFamily eL U) = _ := dif_pos (hu U)
  rw [hU]; show D.linkFamily eL U (D.projLink b) = _
  rw [← he b (D.cubicPeriod.projEdge b) rfl rfl]
  simp only [ChessboardSetup.linkFamily, Equiv.symm_apply_apply]; rfl
theorem holds (hG : EqualSideGrids.Statement) : ReflectionGridArithmetic.Statement := fun D =>
  ⟨cubicPeriodMatches hG D, fun g h =>
    ⟨⟨cellsAcross_eq g h, even_two_mul _, two_le_cellsPerTorusSide g,
      boxPeriods_eq_cubicPeriod g h _⟩, cellsWithin_block g h⟩⟩
end ReflectionGridArithmetic
end YangMills.Construction.ChessboardTori
end
