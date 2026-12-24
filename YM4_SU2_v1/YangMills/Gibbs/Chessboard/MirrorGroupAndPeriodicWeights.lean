import YangMills.Gibbs.Chessboard.ChessboardEstimate
import YangMills.Gibbs.Chessboard.SignsOfPeriodicStatesAgainstTheTori
import YangMills.Gibbs.Reflection.MirrorHyperplanes
import YangMills.Gibbs.Chessboard.TransferPicture
noncomputable section
open Set
open MeasureTheory

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def reflectElem (μ : Fin 4) (k : ℤ) : g.reflectionGroup := ⟨g.reflectPerm μ k, Subgroup.subset_closure ⟨(μ, k), rfl⟩⟩
end ReflectionGrid
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
open YangMills.Construction.InfiniteLattice (AmbientSpace)
namespace ReflectionGroupCoordinatesProof
open scoped Classical
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem orientationSign_eq_prod_of_diagonal {r : AmbientSpace → AmbientSpace} (e : Fin 4 → ℤˣ)
    (v : AmbientSpace) (h : ∀ x μ, r x μ = ((e μ : ℤ) : ℝ) * x μ + v μ) : orientationSign r = ∏ μ, e μ := by
  set R : AmbientSpace →ₗ[ℝ] AmbientSpace :=
    Matrix.toLin' (Matrix.diagonal fun μ => ((e μ : ℤ) : ℝ)) with hRdef
  have hRapply (x : AmbientSpace) (μ) : R x μ = ((e μ : ℤ) : ℝ) * x μ := by
    simp [hRdef, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hR : HasLinearComponent r R := ⟨v, fun x => funext fun μ => by
    rw [h x μ, Pi.add_apply, hRapply]⟩
  have hL := hR.linearComponent_eq
  have hdet : LinearMap.det (linearComponent r) = (((∏ μ, e μ : ℤˣ) : ℤ) : ℝ) := by
    rw [hL, hRdef, LinearMap.det_toLin', Matrix.det_diagonal]; simp
  unfold orientationSign; rw [hdet]
  rcases Int.units_eq_one_or (∏ μ, e μ) with h1 | h1 <;> rw [h1] <;> norm_num
noncomputable def diagEntry (r : AmbientSpace → AmbientSpace) (μ : Fin 4) : ℤˣ :=
  if g.ReflectsCoord r μ then -1 else 1
theorem apply_eq_diagonal {r : AmbientSpace → AmbientSpace} (hr : g.IsProductOfCoordMaps r)
    (x : AmbientSpace) (μ : Fin 4) : r x μ = ((diagEntry g r μ : ℤ) : ℝ) * x μ + r 0 μ := by
  have h₀ : (0 : AmbientSpace) μ = 0 := rfl
  by_cases hf : g.ReflectsCoord r μ
  · rw [diagEntry, if_pos hf]
    obtain ⟨k, hk⟩ := hf; simp only [ReflectionGrid.ActsOnCoord, ReflectionGrid.coordReflect] at hk
    push_cast; linarith [hk x, hk 0]
  · obtain ⟨t, ht⟩ := (hr μ).resolve_right hf
    rw [diagEntry, if_neg hf]; simp only [ReflectionGrid.ActsOnCoord, ReflectionGrid.coordShift] at ht
    push_cast; linarith [ht x, ht 0]
end ReflectionGroupCoordinatesProof

namespace ReflectionGroupAndTransport
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem reflect_apply_self (μ : Fin 4) (k : ℤ) (x : AmbientSpace) :
    g.reflect μ k x μ = 2 * (g.origin μ + k * g.cellSide) - x μ := by
  simp [ReflectionGrid.reflect, coordVec]; ring
theorem reflect_apply_of_ne {μ ν : Fin 4} (h : ν ≠ μ) (k : ℤ) (x : AmbientSpace) : g.reflect μ k x ν = x ν := by
  simp [ReflectionGrid.reflect, coordVec, Pi.single_eq_of_ne h]
variable {g}
theorem orientationSign_reflect (_hG : g.ReflectionGroupCoordForm) (μ : Fin 4) (k : ℤ) :
    orientationSign (g.reflect μ k) = -1 := by
  let e (ν : Fin 4) : ℤˣ := if ν = μ then -1 else 1
  have hs : ∏ ν, e ν = -1 := by simp [e, Finset.prod_ite_eq']
  refine (ReflectionGroupCoordinatesProof.orientationSign_eq_prod_of_diagonal
    (r := g.reflect μ k) e (g.reflect μ k 0) (@fun x ν => ?_)).trans hs
  by_cases h : ν = μ
  · subst ν; simp only [reflect_apply_self, Pi.zero_apply, e, if_pos rfl]
    push_cast; ring
  · simp [reflect_apply_of_ne g h, e, h]
theorem mover_eq (hG : g.ReflectionGroupCoordForm) {S S' : Set AmbientSpace} (hS : S ∈ g.cellSet) (hS' : S' ∈
    g.cellSet) (r : g.reflectionGroup) (h : (r.1 : AmbientSpace → AmbientSpace) '' S = S') : g.mover S S' = r := by
  have hc : ((g.mover S S').1 : AmbientSpace → AmbientSpace) '' S = S' :=
    Classical.epsilon_spec (p := fun r : g.reflectionGroup => (r.1 : AmbientSpace → AmbientSpace) '' S = S') ⟨r, h⟩
  exact (hG.unique_map S hS S' hS').unique hc h
end ReflectionGroupAndTransport
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori
open InfiniteLattice (AmbientSpace)
namespace PeriodSubgroup
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def quotientMap (r : D.LatticeSym) : P.TorusSpace → P.TorusSpace :=
  haveI : Nonempty (P.TorusSpace → P.TorusSpace) := ⟨id⟩
  Classical.epsilon (P.InducesMap r)
end PeriodSubgroup
def QuotientMapsStatement : Prop :=
  ∀ (D : ChessboardSetup) (P : PeriodSubgroup D) (g : ReflectionGrid D) (μ : Fin 4) (k : ℤ),
    let r := g.toLatticeSym (g.reflectElem μ k)
    P.InducesMap r (P.quotientMap r) ∧
      ∀ U : P.GaugeConfig, P.liftGaugeField (P.pullback (P.quotientMap r) U) = r.pullbackField (P.liftGaugeField U)

namespace ReflectionGrid
variable {D : ChessboardSetup} (g : ReflectionGrid D)
def TransportThroughReflections (P : PeriodSubgroup D) : Prop := ∀ C ∈ g.cellSet, ∀ F ∈ cellObservables (D := D) C,
    ∀ (μ : Fin 4) (k : ℤ), ∀ U : P.GaugeConfig, g.transportTo C (g.reflect μ k '' C) F (P.liftGaugeField U) =
    starRingEnd ℂ (F (P.liftGaugeField (P.pullback (P.quotientMap (g.toLatticeSym (g.reflectElem μ k))) U)))
end ReflectionGrid
def BoxTorusQuotient.Statement : Prop := ∀ (D : ChessboardSetup) (g : ReflectionGrid D) (P : PeriodSubgroup D),
    (∀ U : P.GaugeConfig, P.LiftIsGaugeField U) ∧ g.TransportThroughReflections P

namespace BoxTorusQuotient
section Quotient
variable {D : ChessboardSetup} (P : PeriodSubgroup D)
def pointHom : InfiniteLattice.LatticePoint D.mesh →+ P.GridPoint where
  toFun := P.projPoint
  map_zero' := Subtype.ext P.proj.map_zero
  map_add' x y := Subtype.ext (P.proj.map_add x y)
theorem pointHom_axisStep (μ : Fin 4) :
    pointHom P (InfiniteLattice.axisStep D.mesh μ) = BoxTorus.gridStep D.L ((D.K : ℕ) : ℤ) P.sideLengths μ := by
  apply Subtype.ext
  change BoxTorus.projection P.sideLengths (Pi.single μ D.mesh) =
    BoxTorus.projection P.sideLengths (D.mesh • BoxTorus.basisVector μ)
  congr 1; funext ν
  rcases (open Classical in Decidable.em (ν = μ)) with rfl | h
  · simp [BoxTorus.basisVector]
  · simp [BoxTorus.basisVector, Pi.single_eq_of_ne h]
theorem pointHom_surjective : Function.Surjective (pointHom P) := by
  rintro ⟨x, n, rfl⟩; exact ⟨D.gridVector n, Subtype.ext rfl⟩
theorem pointHom_ker : (pointHom P).ker = D.periodSubgroupOfGrid P.mult := by
  ext x; rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
  change BoxTorus.projection P.sideLengths (x : AmbientSpace) = 0 ↔ (x : AmbientSpace) ∈ BoxTorus.periods P.sideLengths
  rw [← BoxTorus.projection_ker, AddMonoidHom.mem_ker]
theorem not_isForward_flip {c : P.DirectedEdge} (h : c.IsForward) : ¬ c.flip.IsForward := by
  rintro ⟨ν', h'⟩; obtain ⟨ν, h⟩ := h
  have he : P.proj ((-1 * D.mesh) • BoxTorus.basisVector ν) = P.proj ((1 * D.mesh) • BoxTorus.basisVector ν') :=
    add_left_cancel (h.symm.2.symm.trans h'.2)
  let j : ℤ := if ν = ν' then 1 else 0
  have ha : ((↑(-1 : ℤ) * D.mesh : ℝ) : AddCircle (P.sideLengths ν)) =
      ((↑j * D.mesh : ℝ) : AddCircle (P.sideLengths ν)) := by
    have hν := congrFun he ν
    change (((-1 * D.mesh) * BoxTorus.basisVector ν ν : ℝ) : AddCircle (P.sideLengths ν)) =
      (((1 * D.mesh) * BoxTorus.basisVector ν' ν : ℝ) : AddCircle (P.sideLengths ν)) at hν
    by_cases e : ν = ν' <;> simpa [j, BoxTorus.basisVector, Pi.single_apply, e] using hν
  have hd := Int.modEq_iff_dvd.mp ((TorusMetric.gridCast_eq_iff_modEq D.mesh_pos.ne'
    (N := P.mult ν) (S := P.sideLengths ν) rfl _ _).mp ha)
  have hb : 0 ≤ j ∧ j ≤ 1 := by unfold j; split <;> omega
  have := Int.le_of_dvd (by omega : 0 < j - -1) hd
  have := P.four_le_mult ν; omega
end Quotient
section Reflections
variable {D : ChessboardSetup}
theorem transportThroughReflections (hI : QuotientMapsStatement) (hE : GridBasicProperties.Statement)
    (g : ReflectionGrid D) (P : PeriodSubgroup D) : g.TransportThroughReflections P := by
  have hc := (hE D g).coordinates; have hcells := hc.image_cell
  intro S hS F hF μ k; have hcell : g.reflect μ k '' S ∈ g.cellSet := hcells _ (g.reflectElem μ k).2 S hS
  have hcar := ReflectionGroupAndTransport.mover_eq hc hS hcell (g.reflectElem μ k) rfl
  have hsgn : orientationSign (g.reflectElem μ k).1 = -1 := ReflectionGroupAndTransport.orientationSign_reflect hc μ k
  have hcopy : g.transportTo S (g.reflect μ k '' S) F = fun U : D.GaugeField =>
      starRingEnd ℂ ((g.toLatticeSym (g.reflectElem μ k)).actOn F U) := by
    rw [ReflectionGrid.transportTo, hcar]; unfold ReflectionGrid.transport; rw [hsgn]
    funext U; simp [Conventions.signedConjFun, Conventions.signedConj]
  intro U; rw [hcopy]
  change starRingEnd ℂ (F ((g.toLatticeSym (g.reflectElem μ k)).pullbackField (P.liftGaugeField U))) = _
  rw [(hI D P g μ k).2 U]
end Reflections
theorem statement_holds (hQF : ProjOnEdgesAndFaces.Statement) (hI : QuotientMapsStatement)
    (hE : GridBasicProperties.Statement) : Statement :=
  fun D g P => ⟨(hQF D P).2.2.1, transportThroughReflections hI hE g P⟩
end BoxTorusQuotient
end YangMills.Construction.ChessboardTori

namespace YangMills.Construction.ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions
open InfiniteLattice (AmbientSpace)
theorem signedConj_signedConj (s t : ℤˣ) (z : ℂ) :
    Conventions.signedConj s (Conventions.signedConj t z) = Conventions.signedConj (s * t) z := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [Conventions.signedConj, show (-1 : ℤˣ) ≠ 1 by decide]
section Cells
variable {D : ChessboardSetup} (g : ReflectionGrid D)
theorem cell_eq_pi (k : Fin 4 → ℤ) : g.cell k = Set.pi univ fun μ =>
    Icc (g.origin μ + g.cellSide * k μ) (g.origin μ + g.cellSide * k μ + g.cellSide) := by
  ext y; simp only [ReflectionGrid.cell, mem_ofPred_eq, mem_Icc, mem_pi, mem_univ, true_implies]
  exact forall_congr' fun μ => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem mem_interior_cell_iff (k : Fin 4 → ℤ) (x : AmbientSpace) :
    x ∈ interior (g.cell k) ↔ ∀ μ, x μ - (g.origin μ + g.cellSide * k μ) ∈ Ioo 0 g.cellSide := by
  rw [cell_eq_pi, interior_pi_set finite_univ]; simp only [interior_Icc, mem_pi, mem_univ, true_implies, mem_Ioo]
  exact forall_congr' fun μ => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
theorem mem_interior_cell_floor {x : AmbientSpace} (hx : x ∉ g.walls) :
    x ∈ interior (g.cell fun i => ⌊(x i - g.origin i) / g.cellSide⌋) := by
  have hs := g.cellSide_pos; rw [mem_interior_cell_iff]
  intro i; have hlo := Int.floor_le ((x i - g.origin i) / g.cellSide)
  have hhi := Int.lt_floor_add_one ((x i - g.origin i) / g.cellSide)
  rw [le_div_iff₀ hs] at hlo
  rw [div_lt_iff₀ hs] at hhi; refine ⟨lt_of_le_of_ne ?_ fun h0 => hx ?_, ?_⟩
  · linarith
  · refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨⌊(x i - g.origin i) / g.cellSide⌋, ?_⟩⟩
    change x i = g.origin i + (⌊(x i - g.origin i) / g.cellSide⌋ : ℝ) * g.cellSide; linarith
  · linarith
end Cells
end YangMills.Construction.ChessboardTori.ReflectionPeriodicWeightsAsCellFunctions
