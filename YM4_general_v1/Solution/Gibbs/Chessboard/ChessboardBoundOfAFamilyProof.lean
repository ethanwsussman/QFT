import Solution.Gibbs.Chessboard.MirrorGridOrientationsAndReflectionProducts  import Solution.Lattice.Coordinates.SchemesOfTheOneStepToolbox  set_option autoImplicit false
noncomputable section  open Set Filter  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace PeriodSubgroup  variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def InducesMap (r : D.LatticeSym) (r' : P.TorusSpace → P.TorusSpace) : Prop := P.proj ∘ r.toFun = r' ∘ P.proj
instance : Nonempty P.DirectedEdge := ⟨P.projEdge (InfiniteLattice.Link.forwardFrom 0 0)⟩
def mapEdge (r' : P.TorusSpace → P.TorusSpace) (b : P.DirectedEdge) : P.DirectedEdge := Classical.epsilon fun b' : P.DirectedEdge => (b'.source : P.TorusSpace) = r' b.source ∧ (b'.target : P.TorusSpace) = r' b.target
end PeriodSubgroup  namespace ChessboardSetup  end ChessboardSetup  namespace ReflectionGrid  end ReflectionGrid  namespace ChessboardSetup  variable (D : ChessboardSetup)
def IsAdmissibleSide (l : ℝ) : Prop := (∃ n : ℤ, l = (D.L : ℝ) ^ n) ∧ D.mesh ≤ l / (D.L : ℝ) ^ 2
theorem one_sub_K_le_of_isAdmissibleSide {n : ℤ} (hside : D.IsAdmissibleSide ((D.L : ℝ) ^ n)) : 1 - ((D.K : ℕ) : ℤ) ≤ n := by have hLgt : (1 : ℝ) < D.L := D.one_lt_factor; have hLne : (D.L : ℝ) ≠ 0 := (by linarith); have hdiv : (D.L : ℝ) ^ n / (D.L : ℝ) ^ 2 = (D.L : ℝ) ^ (n - 2) := (by rw [zpow_sub₀ hLne]; norm_cast); have hmesh : D.mesh = (D.L : ℝ) ^ (-((D.K : ℕ) : ℤ)) := rfl; have hbound := hside.2; rw [hdiv, hmesh] at hbound; have hexp := (zpow_le_zpow_iff_right₀ hLgt).mp hbound; omega
def gridOfSide (n : ℤ) (hn : D.IsAdmissibleSide ((D.L : ℝ) ^ n)) (c : AmbientSpace) (hc : ∀ μ, ∃ i : ℤ, c μ = D.mesh * ((i : ℝ) + 1 / 2)) : ReflectionGrid D := ⟨n, D.one_sub_K_le_of_isAdmissibleSide hn, c, hc⟩
end ChessboardSetup  namespace ReflectionGrid  variable {D : ChessboardSetup} (g : ReflectionGrid D)
def HasAdmissibleSide : Prop := D.IsAdmissibleSide g.cellSide
def wallSet : Set (Set AmbientSpace) := range fun p : Fin 4 × ℤ => g.wall p.1 p.2
def cellCentre (k : Fin 4 → ℤ) : AmbientSpace := fun μ => g.origin μ + g.cellSide * k μ + g.cellSide / 2
def IsCoarsening (coarse fine : ReflectionGrid D) : Prop := (∃ k₀ : ℕ, coarse.cellSide = (D.L : ℝ) ^ k₀ * fine.cellSide) ∧ coarse.wallSet ⊆ fine.wallSet
end ReflectionGrid  end YangMills.Construction.ChessboardTori  namespace YangMills.Construction.ChessboardTori  open YangMills.Construction.InfiniteLattice (AmbientSpace)
structure GridCell (D : ChessboardSetup) where
  grid : ReflectionGrid D
  hasAdmissibleSide : grid.HasAdmissibleSide
  index : Fin 4 → ℤ
namespace GridCell  variable {D : ChessboardSetup} (c : GridCell D)
def side : ℝ := c.grid.cellSide
def origin : AmbientSpace := c.grid.origin
def cell : Set AmbientSpace := c.grid.cell c.index
def centre : AmbientSpace := c.grid.cellCentre c.index
def bottomTime : ℝ := c.centre InfiniteLattice.timeAxis - c.side / 2
end GridCell  end YangMills.Construction.ChessboardTori  end  section  variable [YangMills.GaugeGroups.GaugeGroup]  noncomputable section  open Set MeasureTheory  namespace YangMills.Construction.ChessboardTori  open InfiniteLattice (AmbientSpace)  namespace ReflectionGrid  variable {D : ChessboardSetup} (g : ReflectionGrid D)
def coordShift (t : ℤ) (y : ℝ) : ℝ := y + 2 * t * g.cellSide
def coordReflect (k : ℤ) (y : ℝ) : ℝ := 2 * k * g.cellSide - y
def ActsOnCoord (r : AmbientSpace → AmbientSpace) (μ : Fin 4) (f : ℝ → ℝ) : Prop := ∀ x, r x μ - g.origin μ = f (x μ - g.origin μ)
def ReflectsCoord (r : AmbientSpace → AmbientSpace) (μ : Fin 4) : Prop := ∃ k : ℤ, g.ActsOnCoord r μ (g.coordReflect k)
def IsProductOfCoordMaps (r : AmbientSpace → AmbientSpace) : Prop := ∀ μ, (∃ t : ℤ, g.ActsOnCoord r μ (g.coordShift t)) ∨ g.ReflectsCoord r μ
structure ReflectionGroupCoordForm : Prop where
  coordForm : ∀ r ∈ g.reflectionGroup, g.IsProductOfCoordMaps r
  realize : ∀ r : AmbientSpace → AmbientSpace, g.IsProductOfCoordMaps r → ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = r
  sign_mul : ∀ r ∈ g.reflectionGroup, ∀ s ∈ g.reflectionGroup, orientationSign (r * s : Equiv.Perm AmbientSpace) = orientationSign r * orientationSign s
  image_cell : ∀ r ∈ g.reflectionGroup, ∀ S ∈ g.cellSet, r '' S ∈ g.cellSet
  unique_map : ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∃! r : g.reflectionGroup, r.1 '' S = S'
  translate_mem : ∀ t : Fin 4 → ℤ, ∃ r ∈ g.reflectionGroup, (r : AmbientSpace → AmbientSpace) = translate (fun μ => 2 * g.cellSide * t μ) ∧ orientationSign r = 1
def TransportRules : Prop := ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∀ S'' ∈ g.cellSet, ∀ F : D.GaugeField → ℂ, (F ∈ cellObservables (D := D) S → g.transportTo S S' F ∈ cellObservables (D := D) S') ∧ g.transportTo S S F = F ∧ g.transportTo S' S'' (g.transportTo S S' F) = g.transportTo S S'' F ∧ g.transportTo S S' (fun U => starRingEnd ℂ (F U)) = (fun U => starRingEnd ℂ (g.transportTo S S' F U))
def ProjOnCells : Prop := ∀ k, InjOn D.proj (g.cell k)
end ReflectionGrid
def ProjOnGridCells.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → g.ProjOnCells
end YangMills.Construction.ChessboardTori  end  end  namespace YangMills.Construction.ChessboardTori.FamilyChessboardBound
theorem re_eq_norm_of_im_eq_zero (z : ℂ) (him : z.im = 0) (hre : 0 ≤ z.re) : z.re = ‖z‖ := Complex.re_eq_norm.mpr ⟨hre, him.symm⟩
end YangMills.Construction.ChessboardTori.FamilyChessboardBound  namespace YangMills.Construction.ChessboardTori
def ReflectionGroupCoordinates.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.ReflectionGroupCoordForm
def CellFunctionCopies.Statement [YangMills.GaugeGroups.GaugeGroup] : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), g.TransportRules
