import YangMills.Gibbs.Chessboard.GridsCellsAndCopies
import YangMills.Lattice.Coordinates.BlockCoordinatesAndPaths
noncomputable section
open Set
open Filter

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace PeriodSubgroup
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def InducesMap (r : D.LatticeSym) (r' : P.TorusSpace → P.TorusSpace) : Prop := P.proj ∘ r.toFun = r' ∘ P.proj
instance : Nonempty P.DirectedEdge := ⟨P.projEdge (InfiniteLattice.Link.forwardFrom 0 0)⟩
instance : Nonempty P.Face := ⟨⟨0, 0, 1, by decide⟩⟩
def mapEdge (r' : P.TorusSpace → P.TorusSpace) (b : P.DirectedEdge) : P.DirectedEdge :=
  Classical.epsilon fun b' : P.DirectedEdge =>
    (b'.source : P.TorusSpace) = r' b.source ∧ (b'.target : P.TorusSpace) = r' b.target
def pullback (r' : P.TorusSpace → P.TorusSpace) (U : P.GaugeConfig) : P.GaugeConfig :=
  fun b => BoxTorus.edgeVariable U (P.mapEdge r' b.1)
end PeriodSubgroup
def ReflectionGrid.inducedTorusMaps {D : ChessboardSetup} (g : ReflectionGrid D) : Set (D.Torus → D.Torus) :=
  {r' | ∃ r ∈ g.reflectionGroup, D.proj ∘ r = r' ∘ D.proj}

namespace ChessboardSetup
variable (D : ChessboardSetup)
def periodicExpectation (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : ℂ :=
  PeriodicLattice.gibbsExpectation D.L D.m D.K D.β F
def imageLink (s : D.Torus → D.Torus) (e : D.PeriodicLink) : D.PeriodicLink :=
  Classical.epsilon fun e' : D.PeriodicLink => (e'.source : D.Torus) = s e.source ∧ (e'.target : D.Torus) = s e.target
def pullbackField (s : D.Torus → D.Torus) (V : D.PeriodicLink → Matrices.ComplexMatrix2) :
    D.PeriodicLink → Matrices.ComplexMatrix2 := fun e => V (D.imageLink s e)
def pullbackObservable (s : D.Torus → D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := F ∘ D.pullbackField s
def liftedObservable (H : D.GaugeField → ℂ) : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ :=
  fun V => H (D.liftField V)
end ChessboardSetup
namespace ReflectionGrid
variable {D : ChessboardSetup} (G : ReflectionGrid D)
def liftCell (C : Set D.Torus) : Set AmbientSpace :=
  Classical.epsilon fun S : Set AmbientSpace => S ∈ G.cellSet ∧ D.proj '' S = C
def torusCellInterior (C : Set D.Torus) : Set D.Torus := D.proj '' interior (G.liftCell C)
def inducingElement (s : D.Torus → D.Torus) : G.reflectionGroup :=
  Classical.epsilon fun r : G.reflectionGroup => D.proj ∘ r.1 = s ∘ D.proj
def torusSign (s : D.Torus → D.Torus) : ℤˣ := orientationSign (G.inducingElement s).1
def torusCellLinks (C : Set D.Torus) : Set D.PeriodicLink :=
  {e | (e.source : D.Torus) ∈ G.torusCellInterior C ∧ (e.target : D.Torus) ∈ G.torusCellInterior C}
def torusCellRestrict (C : Set D.Torus) (V : PeriodicLattice.compactGaugeFields D.L D.m ((D.K : ℕ) : ℤ)) :
    G.torusCellLinks C → Conventions.StandingParameters.gaugeGroup := fun e => ⟨V.1 e.1, V.2.1 e.1 (mem_univ _)⟩
def torusCellObservables (C : Set D.Torus) : Set ((D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :=
  {F | ∃ f : (G.torusCellLinks C → Conventions.StandingParameters.gaugeGroup) → ℂ,
    Measurable f ∧ (∃ c : ℝ, ∀ u, ‖f u‖ ≤ c) ∧ ∀ V : PeriodicLattice.compactGaugeFields D.L D.m ((D.K : ℕ) : ℤ),
        F V.1 = f (G.torusCellRestrict C V)}
def torusTransport (s : D.Torus → D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : (D.PeriodicLink →
    Matrices.ComplexMatrix2) → ℂ := Conventions.signedConjFun (G.torusSign s) (D.pullbackObservable s F)
def torusCarrier (C C' : Set D.Torus) : D.Torus → D.Torus :=
  Classical.epsilon fun s : D.Torus → D.Torus => s ∈ G.inducedTorusMaps ∧ s '' C = C'
def torusTransportTo (C C' : Set D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := G.torusTransport (G.torusCarrier C C') F
def torusProduct (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := fun V => ∏ᶠ s ∈ G.inducedTorusMaps, G.torusTransport s F V
def torusChessboardNorm (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : ℝ :=
  ‖D.periodicExpectation (G.torusProduct F)‖ ^ (1 / G.cellsAcross ^ 4)
end ReflectionGrid

namespace ChessboardSetup
variable (D : ChessboardSetup)
def IsAdmissibleSide (l : ℝ) : Prop := (∃ n : ℤ, l = (D.L : ℝ) ^ n) ∧ D.mesh ≤ l / (D.L : ℝ) ^ 2
theorem one_sub_K_le_of_isAdmissibleSide {n : ℤ} (hside : D.IsAdmissibleSide ((D.L : ℝ) ^ n)) :
    1 - ((D.K : ℕ) : ℤ) ≤ n := by
  have hLgt : (1 : ℝ) < D.L := D.one_lt_factor
  have hLne : (D.L : ℝ) ≠ 0 := by linarith
  have hdiv : (D.L : ℝ) ^ n / (D.L : ℝ) ^ 2 = (D.L : ℝ) ^ (n - 2) := by rw [zpow_sub₀ hLne]; norm_cast
  have hmesh : D.mesh = (D.L : ℝ) ^ (-((D.K : ℕ) : ℤ)) := rfl
  have hbound := hside.2; rw [hdiv, hmesh] at hbound
  have hexp := (zpow_le_zpow_iff_right₀ hLgt).mp hbound; omega
def gridOfSide (n : ℤ) (hn : D.IsAdmissibleSide ((D.L : ℝ) ^ n)) (c : AmbientSpace) (hc : ∀ μ,
    ∃ i : ℤ, c μ = D.mesh * ((i : ℝ) + 1 / 2)) : ReflectionGrid D := ⟨n, D.one_sub_K_le_of_isAdmissibleSide hn, c, hc⟩
end ChessboardSetup
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def HasAdmissibleSide : Prop := D.IsAdmissibleSide g.cellSide
def wallSet : Set (Set AmbientSpace) := range fun p : Fin 4 × ℤ => g.wall p.1 p.2
def cellCentre (k : Fin 4 → ℤ) : AmbientSpace := fun μ => g.origin μ + g.cellSide * k μ + g.cellSide / 2
def IsCoarsening (coarse fine : ReflectionGrid D) : Prop :=
  (∃ k₀ : ℕ, coarse.cellSide = (D.L : ℝ) ^ k₀ * fine.cellSide) ∧ coarse.wallSet ⊆ fine.wallSet
def cellNumber : ℝ := g.cellsAcross ^ 4
theorem torusTransportTo_eq_torusTransport {C C' : Set D.Torus} {r' : D.Torus → D.Torus}
    (hr : r' ∈ g.inducedTorusMaps) (hC : r' '' C = C') (huniq : ∀ s ∈ g.inducedTorusMaps, s '' C = C' → s = r')
    (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : g.torusTransportTo C C' F = g.torusTransport r' F := by
  suffices hmove : g.torusCarrier C C' = r' by rw [torusTransportTo, hmove]
  · have hs := Classical.epsilon_spec (p := fun s : D.Torus → D.Torus =>
      s ∈ g.inducedTorusMaps ∧ s '' C = C') ⟨r', hr, hC⟩
    exact huniq _ hs.1 hs.2
def cellProduct (C : Set D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) :
    (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ := fun U => ∏ᶠ C' ∈ g.torusCellSet, g.torusTransportTo C C' F U
def cellChessboardSeminorm (C : Set D.Torus) (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : ℝ :=
  ‖D.periodicExpectation (g.cellProduct C F)‖ ^ (1 / g.cellNumber)
def chessboardNormOfCell (S : Set AmbientSpace) (F : D.GaugeField → ℂ) : ℝ :=
  g.cellChessboardSeminorm (D.proj '' S) (D.liftedObservable F)
theorem cellProduct_eq_torusProduct {C : Set D.Torus}
    (hbij : BijOn (fun r' : D.Torus → D.Torus => r' '' C) g.inducedTorusMaps g.torusCellSet)
    (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : g.cellProduct C F = g.torusProduct F := funext fun U => by
  exact (finprod_mem_eq_of_bijOn (fun r' : D.Torus → D.Torus => r' '' C) hbij
    fun r' hr' => by rw [g.torusTransportTo_eq_torusTransport hr' rfl fun s hs hsC => hbij.injOn hs hr' hsC]).symm
theorem chessboardNorm_eq_torusChessboardNorm {C : Set D.Torus}
    (hbij : BijOn (fun r' : D.Torus → D.Torus => r' '' C) g.inducedTorusMaps g.torusCellSet)
    (F : (D.PeriodicLink → Matrices.ComplexMatrix2) → ℂ) : g.cellChessboardSeminorm C F = g.torusChessboardNorm F := by
  rw [cellChessboardSeminorm, g.cellProduct_eq_torusProduct hbij, torusChessboardNorm, cellNumber]
end ReflectionGrid
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
open YangMills.Construction.InfiniteLattice (AmbientSpace)
structure GridCell (D : ChessboardSetup) where
  grid : ReflectionGrid D
  hasAdmissibleSide : grid.HasAdmissibleSide
  index : Fin 4 → ℤ
namespace GridCell
variable {D : ChessboardSetup} (c : GridCell D)
def side : ℝ := c.grid.cellSide
def origin : AmbientSpace := c.grid.origin
def cell : Set AmbientSpace := c.grid.cell c.index
theorem cell_mem_cellSet : c.cell ∈ c.grid.cellSet := ⟨c.index, rfl⟩
def centre : AmbientSpace := c.grid.cellCentre c.index
def bottomTime : ℝ := c.centre InfiniteLattice.timeAxis - c.side / 2
end GridCell
end YangMills.Construction.ChessboardTori
