import YangMills.Gibbs.Chessboard.ChessboardEstimateOnMirrorGridsProof
import YangMills.Gibbs.Chessboard.ObservablesMeasurableInASetAndTheirRestrictionToATorusProof
import YangMills.Gibbs.Chessboard.ChessboardComparisonOnTori
import YangMills.Gibbs.Reflection.ReflectionsObservablesAndCellData
import YangMills.Flow.FreeEnergy.FiltersOnAssignments
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
namespace YangMills.Construction.ReflectedCopies
open Filter MeasureTheory Set TestFunctions ChessboardTori
open InfiniteLattice (AmbientSpace ElementaryPlaquette)
open ReflectionsAndOneInsertion (complexSmeared)
namespace CellSupport
variable {D : ChessboardSetup}
private theorem corner_mem_interior (g : ReflectionGrid D) (k : Fin 4 → ℤ)
    (p : ElementaryPlaquette D.mesh) (hin : p.center ∈ g.cell k) (hoff : p.center ∉ g.walls)
    {y : InfiniteLattice.LatticePoint D.mesh} (hy : y ∈ p.cornerSet) : (y : AmbientSpace) ∈ interior (g.cell k) := by
  refine (ChessboardBoundOnReflectionGrids.mem_interior_cell_iff g).2 fun μ => ?_
  have ha := D.mesh_pos
  obtain ⟨m, hm⟩ := y.2; obtain ⟨i, hi⟩ := g.origin_mem μ
  let wall (z : ℤ) := g.origin μ + (z : ℝ) * g.cellSide
  have hoff' (z) : p.center μ ≠ wall z := fun e => hoff (Set.mem_iUnion.2 ⟨μ, Set.mem_iUnion.2 ⟨z, e⟩⟩)
  -- Each wall is half a mesh from the nearest possible vertex.
  have hgap (z : ℤ) : (y : AmbientSpace) μ + D.mesh / 2 ≤ wall z ∨ wall z + D.mesh / 2 ≤ (y : AmbientSpace) μ := by
    unfold wall; rw [hm μ, hi, g.cellSide_eq]
    rcases le_or_gt (m μ) (i + g.cellRatio * z) with h | h
    · have hle : (m μ : ℝ) ≤ i + (g.cellRatio : ℝ) * z := by exact_mod_cast h
      exact Or.inl (by linarith [mul_le_mul_of_nonneg_right hle ha.le])
    · have hle : (i : ℝ) + (g.cellRatio : ℝ) * z + 1 ≤ m μ := by
        exact_mod_cast (show i + g.cellRatio * z + 1 ≤ m μ by omega)
      exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hle ha.le])
  have hc := hin μ
  have hw : wall (k μ + 1) = g.origin μ + g.cellSide * k μ + g.cellSide := by
    unfold wall; push_cast; ring
  have hl : wall (k μ) < p.center μ := lt_of_le_of_ne (by unfold wall; linarith [hc.1]) (hoff' _).symm
  have hr : p.center μ < wall (k μ + 1) := lt_of_le_of_ne (by rw [hw]; linarith [hc.2]) (hoff' _)
  obtain ⟨h₁, h₂⟩ := abs_le.mp (ElementaryPlaquette.corner_sub_center_le ha p hy μ)
  constructor
  · have hb := (hgap (k μ)).resolve_left (by linarith); unfold wall at hb; linarith
  · have hb := (hgap (k μ + 1)).resolve_right (by linarith); linarith
end CellSupport
private theorem coords_of_mem_quarterBall {S : ChessboardSetup} (c : GridCell S) {x : AmbientSpace}
    (hx : x ∈ TestFunctions.closedBallR4 c.centre (c.side / 4)) (μ : Fin 4) :
    c.grid.cellSide / 4 ≤ x μ - (c.grid.origin μ + c.grid.cellSide * c.index μ) ∧
      x μ - (c.grid.origin μ + c.grid.cellSide * c.index μ) ≤ 3 * c.grid.cellSide / 4 := by
  have h : TorusMetric.euclidNormVec (x - c.centre) ≤ c.grid.cellSide / 4 := hx
  have h1 := (Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec (x - c.centre) μ).trans h
  have h2 : c.centre μ = c.grid.origin μ + c.grid.cellSide * c.index μ + c.grid.cellSide / 2 := rfl
  rw [Pi.sub_apply, h2] at h1; have h3 := abs_le.1 h1
  constructor <;> linarith [h3.1, h3.2]
theorem supportedInCell_quarter {S : ChessboardSetup} (c : GridCell S) {f : AmbientSpace → ℝ}
    (hf : TestFunctions.IsLipschitzFor TestFunctions.euclidDistR4 f)
    (hs : tsupport f ⊆ TestFunctions.closedBallR4 c.centre (c.side / 4)) : SupportedInCell c (c.side / 4) f := by
  have hpos : 0 < c.grid.cellSide := zpow_pos (zero_lt_one.trans S.one_lt_factor) _
  have hball : ∀ x, f x ≠ 0 → x ∈ TestFunctions.closedBallR4 c.centre (c.side / 4) :=
    fun x hx => hs (subset_tsupport f (Function.mem_support.2 hx))
  refine ⟨div_pos hpos (by norm_num), le_rfl, hf, ⟨c.centre, hball⟩, ?_, ?_⟩
  · exact fun x hx μ => match coords_of_mem_quarterBall c (hball x hx) μ with | ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
  · intro x hx z hz; simp only [ReflectionGrid.walls, Set.mem_iUnion] at hz
    obtain ⟨μ, k, hk⟩ := hz; have hk' : z μ = c.grid.origin μ + k * c.grid.cellSide := hk
    obtain ⟨h1, h2⟩ := coords_of_mem_quarterBall c (hball x hx) μ
    change c.grid.cellSide / 4 ≤ TorusMetric.euclidNormVec (x - z)
    refine le_trans ?_ (Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec (x - z) μ)
    rw [Pi.sub_apply, hk']; rcases le_or_gt k (c.index μ) with hle | hgt
    · have hr : (k : ℝ) ≤ c.index μ := by exact_mod_cast hle
      refine le_trans ?_ (le_abs_self _); linarith [mul_le_mul_of_nonneg_right hr hpos.le]
    · have hr : (c.index μ : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      linarith [mul_le_mul_of_nonneg_right hr hpos.le, neg_abs_le (x μ - (c.grid.origin μ + k * c.grid.cellSide))]
theorem smearedMemCellObservables_of_linkFunctions (hB : FieldsAtSpacing.LinkFunctionsStatement) :
    SmearedMemCellObservables := fun D c ϱ f hf => by
  obtain ⟨y₀, hy₀⟩ := hf.support_in_ball
  have hv : ∀ x, x ∉ closedBallR4 y₀ ϱ → f x = 0 := fun x hx => by_contra fun hne => hx (hy₀ x hne)
  obtain ⟨-, hfinB, hsum⟩ := (hB D.mesh D.mesh_pos).2
  have hfin := hfinB _ (Parametrix.UnitKernelSupport.isBounded_closedBallR4 y₀ hf.radius_pos.le)
  have hcorners : ∀ p : ElementaryPlaquette D.mesh, (fun x => (f x : ℂ)) p.center ≠ 0 →
      FieldsAtSpacing.ContainsCorners (interior c.cell) p := fun p hp y hy => by
    have hne : f p.center ≠ 0 := fun h0 => hp (by simp [h0])
    have hoff : p.center ∉ c.grid.walls := fun hz => by
      have := hf.far_from_walls _ hne _ hz
      have h0 : TorusMetric.euclidNormVec (p.center - p.center) = 0 := by simp [TorusMetric.euclidNormVec]
      rw [h0] at this; exact absurd this (not_le.mpr hf.radius_pos)
    exact CellSupport.corner_mem_interior c.grid c.index p (hf.support_in_cell _ hne) hoff hy
  have hc := hsum (fun x => (f x : ℂ))
    (hfin.subset fun p hp => by_contra fun hn => hp (by simp [hv _ hn])) (interior c.cell) hcorners
  have e : complexSmeared D f = InfiniteLattice.smearedEnergy (fun x => (f x : ℂ)) := funext fun U =>
    (Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
      (fun p : ElementaryPlaquette D.mesh => InfiniteLattice.faceEnergy U p • f p.center)).trans
      (finsum_congr fun p => by simp)
  rw [e]; have hlocal := hc.2
  rw [InfiniteLattice.IsRegionMeasurable, FieldsAtSpacing.LinkFunctions.regionSigma_eq_linkSigma] at hlocal
  obtain ⟨g, hg, ⟨C, hC⟩, he⟩ := GibbsAtFixedSpacing.factorThroughLinks D.mesh_pos inter_subset_left hc.1.2 hlocal
  refine ⟨fun u => g fun b => u ⟨b.1, b.2.2⟩, ?_, ⟨C, fun u => hC _⟩, funext he⟩
  exact hg.comp (measurable_pi_iff.2 fun b => measurable_pi_apply _)
end YangMills.Construction.ReflectedCopies
