import YangMills.Gibbs.Chessboard.ChessboardFunctional
import YangMills.Gibbs.Geometry.LiftsAndInducedMaps
noncomputable section
open Set MeasureTheory

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def productOfTransports (S B : Set AmbientSpace) (F : D.GaugeField → ℂ) : D.GaugeField → ℂ :=
  fun U => ∏ᶠ S' ∈ g.cellsWithin B, g.transportTo S S' F U
end ReflectionGrid
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
namespace ChessboardSetup
variable (D : ChessboardSetup)
noncomputable abbrev torusPeriod : ℝ := PeriodicLattice.torusSide D.L D.m
noncomputable abbrev compactFields : Set (D.PeriodicLink → Matrices.ComplexMatrix2) :=
  PeriodicLattice.compactGaugeFields D.L D.m ((D.K : ℕ) : ℤ)
def InducedMapRespectsFields (r : D.LatticeSym) (s : D.Torus → D.Torus) : Prop := ∀ U ∈ D.compactFields,
    r.pullbackField (D.liftField U) = D.liftField (D.pullbackField s U) ∧ D.pullbackField s U ∈ D.compactFields
end ChessboardSetup
def LiftingRules.Statement : Prop := ∀ D : ChessboardSetup, Function.Surjective D.projLink ∧
    ∀ (r : D.LatticeSym) (s : D.Torus → D.Torus), D.proj ∘ r.toFun = s ∘ D.proj → D.InducedMapRespectsFields r s

open InfiniteLattice (AmbientSpace)
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def coordShift (t : ℤ) (y : ℝ) : ℝ := y + 2 * t * g.cellSide
def coordReflect (k : ℤ) (y : ℝ) : ℝ := 2 * k * g.cellSide - y
def ActsOnCoord (r : AmbientSpace → AmbientSpace) (μ : Fin 4) (f : ℝ → ℝ) : Prop :=
  ∀ x, r x μ - g.origin μ = f (x μ - g.origin μ)
def ReflectsCoord (r : AmbientSpace → AmbientSpace) (μ : Fin 4) : Prop := ∃ k : ℤ, g.ActsOnCoord r μ (g.coordReflect k)
def IsProductOfCoordMaps (r : AmbientSpace → AmbientSpace) : Prop :=
  ∀ μ, (∃ t : ℤ, g.ActsOnCoord r μ (g.coordShift t)) ∨ g.ReflectsCoord r μ
structure ReflectionGroupCoordForm : Prop where
  coordForm : ∀ r ∈ g.reflectionGroup, g.IsProductOfCoordMaps r
  realize : ∀ r : AmbientSpace → AmbientSpace, g.IsProductOfCoordMaps r →
      ∃ s ∈ g.reflectionGroup, (s : AmbientSpace → AmbientSpace) = r
  sign_mul : ∀ r ∈ g.reflectionGroup, ∀ s ∈ g.reflectionGroup,
      orientationSign (r * s : Equiv.Perm AmbientSpace) = orientationSign r * orientationSign s
  image_cell : ∀ r ∈ g.reflectionGroup, ∀ S ∈ g.cellSet, r '' S ∈ g.cellSet
  unique_map : ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∃! r : g.reflectionGroup, r.1 '' S = S'
  translate_mem : ∀ t : Fin 4 → ℤ, ∃ r ∈ g.reflectionGroup,
      (r : AmbientSpace → AmbientSpace) = translate (fun μ => 2 * g.cellSide * t μ) ∧ orientationSign r = 1
def TransportRules : Prop := ∀ S ∈ g.cellSet, ∀ S' ∈ g.cellSet, ∀ S'' ∈ g.cellSet,
    ∀ F ∈ cellObservables (D := D) S, g.transportTo S S' F ∈ cellObservables (D := D) S' ∧
    g.transportTo S S F = F ∧ g.transportTo S' S'' (g.transportTo S S' F) = g.transportTo S S'' F ∧
    g.transportTo S S' (fun U => starRingEnd ℂ (F U)) = (fun U => starRingEnd ℂ (g.transportTo S S' F U))
def DescendsToTorus : Prop := ∀ r ∈ g.reflectionGroup, ∃ f : D.Torus → D.Torus, D.proj ∘ r = f ∘ D.proj
structure TorusGroupQuotient : Prop where
  bijective : ∀ f ∈ g.inducedTorusMaps, Function.Bijective f
  card_maps : (Nat.card g.inducedTorusMaps : ℝ) = g.cellsAcross ^ 4
  maps_fields : ∀ f ∈ g.inducedTorusMaps, MapsTo (D.pullbackField f) D.compactFields D.compactFields
  sign_eq : ∀ r ∈ g.reflectionGroup, ∀ s ∈ g.reflectionGroup, ∀ f : D.Torus → D.Torus,
      D.proj ∘ r = f ∘ D.proj → D.proj ∘ s = f ∘ D.proj → orientationSign r = orientationSign s
  image_cell : ∀ f ∈ g.inducedTorusMaps, ∀ C ∈ g.torusCellSet, f '' C ∈ g.torusCellSet
  unique_map : ∀ C ∈ g.torusCellSet, ∀ C' ∈ g.torusCellSet, ∃! f, f ∈ g.inducedTorusMaps ∧ f '' C = C'
  card_cells : (Nat.card g.torusCellSet : ℝ) = g.cellsAcross ^ 4
def ProjOnCells : Prop := ∀ k, InjOn D.proj (g.cell k)
end ReflectionGrid

open YangMills.Construction.InfiniteLattice (AmbientSpace)
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def SameTorusImageCriterion : Prop := ∀ a b : Fin 4 → ℤ, (D.proj '' g.cell a = D.proj '' g.cell b ↔
    ∃ j : Fin 4 → ℤ, ∀ i, ((b i - a i : ℤ) : ℝ) = g.cellsAcross * (j i : ℝ)) ∧
    (D.proj '' g.cell a = D.proj '' g.cell b → D.proj '' interior (g.cell b) = D.proj '' interior (g.cell a))
def BlockCellsRepresent (B : Set AmbientSpace) : Prop := BijOn (fun S => D.proj '' S) (g.cellsWithin B) g.torusCellSet
end ReflectionGrid
def CellsBlocksAndSigns.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), 2 * g.cellSide ≤
    PeriodicLattice.torusSide D.L D.m → g.SameTorusImageCriterion ∧ ∀ B ∈ g.blocks, g.BlockCellsRepresent B
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
def ProjOnGridCells.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D),
    2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → g.ProjOnCells

namespace GridBasicProperties
structure Facts {D : ChessboardSetup} (g : ReflectionGrid D) : Prop where
  coordinates : g.ReflectionGroupCoordForm
  transport : g.TransportRules
  torus : 2 * g.cellSide ≤ PeriodicLattice.torusSide D.L D.m → g.DescendsToTorus ∧ g.TorusGroupQuotient ∧ g.ProjOnCells
def Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D), Facts g
end GridBasicProperties
end YangMills.Construction.ChessboardTori
