import YangMills.Lattice.StandingParameters
import YangMills.Gibbs.Coordinates.EuclideanIsometries
noncomputable section
open Set

namespace YangMills.Construction
namespace InfiniteLattice
variable {a : ℝ}
def ElementaryPlaquette.cornerSet (p : ElementaryPlaquette a) : Set (LatticePoint a) :=
  {p.corner, p.corner + axisStep a p.lowAxis, p.corner + axisStep a p.lowAxis + axisStep a p.highAxis,
    p.corner + axisStep a p.highAxis}
theorem ElementaryPlaquette.corner_sub_center_le (ha : 0 < a) (p : ElementaryPlaquette a) {y : LatticePoint a}
    (hy : y ∈ p.cornerSet) (μ : Fin 4) : |(y : AmbientSpace) μ - p.center μ| ≤ a / 2 := by
  have hne : ¬(μ = p.lowAxis ∧ μ = p.highAxis) := fun h => p.lowAxis_lt_highAxis.ne (h.1.symm.trans h.2)
  have hb : p.center μ = (p.corner : AmbientSpace) μ + (if μ = p.lowAxis then a / 2 else 0) +
      (if μ = p.highAxis then a / 2 else 0) := by
    simp [ElementaryPlaquette.center, Pi.single_apply]
  simp only [ElementaryPlaquette.cornerSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [AddSubgroup.coe_add, Pi.add_apply, axisStep_apply, hb] <;> split_ifs <;>
    first
    | exact absurd ⟨by assumption, by assumption⟩ hne
    | (rw [abs_le]; constructor <;> linarith)
end InfiniteLattice
namespace InfiniteLattice
def LatticeSymmetry.plaquetteMap {a : ℝ} (s : LatticeSymmetry a) (p : ElementaryPlaquette a) : ElementaryPlaquette a :=
  open Classical in
  if h : ∃ q : ElementaryPlaquette a, q.cornerSet = s.pointMap '' p.cornerSet then h.choose else p
end InfiniteLattice
end YangMills.Construction
