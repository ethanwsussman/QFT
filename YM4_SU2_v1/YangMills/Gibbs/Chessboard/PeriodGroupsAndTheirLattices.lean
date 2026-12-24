import YangMills.Gibbs.Chessboard.StandingConventions
import YangMills.Lattice.Coordinates.RectangularGrids
import YangMills.Gibbs.Fields.LatticeIsometriesAndTheirAction
noncomputable section
open Set
open MeasureTheory

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ChessboardSetup
variable (D : ChessboardSetup)
def gridVector (n : Fin 4 → ℤ) : InfiniteLattice.LatticePoint D.mesh := ⟨fun μ => (n μ : ℝ) * D.mesh, n, fun _ => rfl⟩
def periodLengths (s : Fin 4 → ℤ) (μ : Fin 4) : ℝ := (s μ : ℝ) * D.mesh
def periodGroup (s : Fin 4 → ℤ) : AddSubgroup AmbientSpace := BoxTorus.periods (D.periodLengths s)
theorem periodGroup_le_gridPoints (s : Fin 4 → ℤ) : D.periodGroup s ≤ D.gridPoints := by
  intro x hx
  have hcoord (μ) : ∃ k : ℤ, k • D.periodLengths s μ = x μ :=
    AddSubgroup.mem_zmultiples_iff.mp (((AddSubgroup.mem_pi _).mp hx) μ (mem_univ μ))
  choose k hk using hcoord
  refine ⟨fun μ => k μ * s μ, fun μ => ?_⟩; rw [← hk μ, periodLengths, zsmul_eq_mul]
  push_cast; ring
def periodSubgroupOfGrid (s : Fin 4 → ℤ) : AddSubgroup (InfiniteLattice.LatticePoint D.mesh) :=
  (D.periodGroup s).comap D.gridPoints.subtype
end ChessboardSetup

structure PeriodSubgroup (D : ChessboardSetup) where
  mult : Fin 4 → ℤ
  four_le_mult : ∀ μ, 4 ≤ mult μ
namespace PeriodSubgroup
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def sideLengths : Fin 4 → ℝ := D.periodLengths P.mult
def subgroup : AddSubgroup AmbientSpace := D.periodGroup P.mult
abbrev TorusSpace : Type := BoxTorus.Space P.sideLengths
def proj : AmbientSpace →+ P.TorusSpace := BoxTorus.projection P.sideLengths
def translate (u : P.TorusSpace) (z : AmbientSpace) : P.TorusSpace := BoxTorus.translate u z
abbrev gridSubgroup : AddSubgroup P.TorusSpace := BoxTorus.gridSubgroup D.L ((D.K : ℕ) : ℤ) P.sideLengths
abbrev GridPoint : Type := BoxTorus.GridPoint D.L ((D.K : ℕ) : ℤ) P.sideLengths
abbrev DirectedEdge : Type := BoxTorus.DirectedEdge D.L ((D.K : ℕ) : ℤ) P.sideLengths
abbrev ForwardEdge : Type := BoxTorus.ForwardEdge D.L ((D.K : ℕ) : ℤ) P.sideLengths
abbrev Face : Type := BoxTorus.Face D.L ((D.K : ℕ) : ℤ) P.sideLengths
abbrev GaugeConfig : Type := BoxTorus.GaugeConfig D.L ((D.K : ℕ) : ℤ) P.sideLengths
def haarMeasure : Measure P.GaugeConfig := BoxTorus.haarConfigMeasure D.L ((D.K : ℕ) : ℤ) P.sideLengths
def faceCenter (p : P.Face) : P.TorusSpace := P.translate (p.corner : P.TorusSpace)
    ((D.mesh / 2) • (BoxTorus.basisVector p.dir₁ + BoxTorus.basisVector p.dir₂))
def faceEnergy (U : P.GaugeConfig) (p : P.Face) : ℝ := BoxTorus.faceEnergy U p
def wilsonAction (U : P.GaugeConfig) : ℝ := BoxTorus.wilsonAction U
def projPoint (x : InfiniteLattice.LatticePoint D.mesh) : P.GridPoint :=
  ⟨P.proj x, by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, congrArg (BoxTorus.projection P.sideLengths) (funext hn)⟩⟩
def projEdge (b : D.Link) : P.DirectedEdge where
  source := P.projPoint b.initial
  target := P.projPoint b.terminal
  isNeighbour := by
    have hstep : ∀ (μ : Fin 4) (σ : ℝ), (b.terminal : AmbientSpace) - b.initial =
        (σ * D.mesh) • BoxTorus.basisVector μ → (σ = 1 ∨ σ = -1) → BoxTorus.IsNeighbourStep (P.projPoint b.initial)
          (P.projPoint b.terminal) μ σ := fun μ σ hdiff hσ => by
      refine ⟨hσ, ?_⟩; change P.proj b.terminal = P.proj b.initial + P.proj _
      rw [sub_eq_iff_eq_add'.mp hdiff, map_add]; rfl
    obtain ⟨μ, hadj | hadj⟩ := b.isAdjacent
    · refine ⟨μ, 1, hstep μ 1 ?_ (Or.inl rfl)⟩
      refine (congrArg (fun d : InfiniteLattice.LatticePoint D.mesh => (d : AmbientSpace)) hadj).trans ?_
      funext ν
      by_cases h : ν = μ <;> simp [InfiniteLattice.axisStep, BoxTorus.basisVector, Pi.single_apply, h]
    · refine ⟨μ, -1, hstep μ (-1) ?_ (Or.inr rfl)⟩
      refine (congrArg (fun d : InfiniteLattice.LatticePoint D.mesh => (d : AmbientSpace)) hadj).trans ?_
      funext ν
      by_cases h : ν = μ <;> simp [InfiniteLattice.axisStep, BoxTorus.basisVector, Pi.single_apply, h]
def projFace (p : D.Plaquette) : P.Face := ⟨P.projPoint p.corner, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
def liftField (U : P.GaugeConfig) (b : D.Link) : Conventions.StandingParameters.gaugeGroup :=
  BoxTorus.edgeVariable U (P.projEdge b)
end PeriodSubgroup
namespace ChessboardSetup
variable (D : ChessboardSetup)
def shiftPlaquette (p : D.Plaquette) (v : InfiniteLattice.LatticePoint D.mesh) : D.Plaquette :=
  ⟨p.corner + v, p.lowAxis, p.highAxis, p.lowAxis_lt_highAxis⟩
def cubicPeriod : PeriodSubgroup D where
  mult _ := 2 * (D.L : ℤ) ^ ((D.m : ℕ) + (D.K : ℕ))
  four_le_mult _ := by
    have hL : (2 : ℤ) ≤ D.L := by exact_mod_cast (le_trans (by norm_num) D.isAdmissible.2 : 2 ≤ D.L)
    have hn : (D.m : ℕ) + (D.K : ℕ) ≠ 0 := by
      have := D.m.pos; omega
    suffices hle : (D.L : ℤ) ≤ (D.L : ℤ) ^ ((D.m : ℕ) + (D.K : ℕ)) by linarith
    · exact le_self_pow₀ (by omega) hn
theorem sideLengths_cubicPeriod (μ : Fin 4) : D.cubicPeriod.sideLengths μ = PeriodicLattice.torusSide D.L D.m := by
  have hL : 0 < D.L := lt_of_lt_of_le (by norm_num) D.isAdmissible.2
  exact (SourcesAndGluing.torusSide_eq_intCast_mul_meshSize hL D.m D.K).symm
end ChessboardSetup
end YangMills.Construction.ChessboardTori
