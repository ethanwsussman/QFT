import YangMills.Gibbs.Fields.GaugeFieldsAndStates
import YangMills.Lattice.Coordinates.AxialGauges
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace YangMills.Construction
open YangMills.Construction.Matrices
namespace Tower
def meshAt (L k j : ℕ) : ℝ := (L : ℝ) ^ ((j : ℤ) - (k : ℤ))
def finestMesh (L k : ℕ) : ℝ := meshAt L k 0
theorem meshAt_pos_of_pos {L : ℕ} (hL : 0 < L) (k j : ℕ) : 0 < meshAt L k j := zpow_pos (Nat.cast_pos.2 hL) _
theorem meshSize_levelDepth (L k j : ℕ) :
    PeriodicLattice.meshSize L (PeriodicLattice.levelDepth k j) = meshAt L k j := by
  simp [PeriodicLattice.meshSize, meshAt, PeriodicLattice.levelDepth]
theorem meshAt_eq_pow_mul_of_le {L k i j : ℕ} (hL : 0 < L) (h : i ≤ j) :
    meshAt L k j = (L : ℝ) ^ (j - i) * meshAt L k i := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold meshAt; rw [← zpow_natCast, ← zpow_add₀ hL']
  congr 1; omega
section FiniteSide
variable {L n k : ℕ}
abbrev Vertex (L n k j : ℕ) : Type := PeriodicLattice.SiteAtLevel L n k j
abbrev Edge (L n k j : ℕ) : Type := PeriodicLattice.BondAtLevel L n k j
abbrev OrientationDichotomyAtLevel (L n k j : ℕ) : Prop :=
  ∀ b : Edge L n k j, Xor b.IsPositivelyOriented b.opposite.IsPositivelyOriented
abbrev OrientationDichotomyThroughTop (L n k : ℕ) : Prop := ∀ j, j ≤ k → OrientationDichotomyAtLevel L n k j
abbrev Face (L n k j : ℕ) : Type := PeriodicLattice.PlaquetteAtLevel L n k j
abbrev fieldSpace (L n k j : ℕ) : Set (Edge L n k j → ComplexMatrix2) := PeriodicLattice.gaugeFieldsAtLevel L n k j
def gaugeGroupAt (L n k j : ℕ) : Set (Vertex L n k j → ComplexMatrix2) :=
  {u | PeriodicLattice.IsGaugeMap PeriodicLattice.compactGaugeGroup u}
def linearSmoothing (L n k j : ℕ) : (Edge L n k j → ComplexMatrix2) → Edge L n k (j + 1) → ComplexMatrix2 :=
  PeriodicLattice.scaledLinearBlockStep j
def plaquetteAction (L n k : ℕ) (U : Edge L n k 0 → ComplexMatrix2) : ℝ := PeriodicLattice.wilsonAction U
end FiniteSide
def EventuallyNearIdentity {ι : Type*} (D : Set (ι → ComplexMatrix2)) (P : (ι → ComplexMatrix2) → Prop) : Prop :=
  ∀ᶠ V in 𝓝[D] (fun _ => (1 : ComplexMatrix2)), P V
namespace FullSpace
open InfiniteLattice (AmbientSpace)
abbrev Edge (L k j : ℕ) : Type := InfiniteLattice.Link (meshAt L k j)
section OneLattice
variable {a : ℝ}
instance : Nonempty (InfiniteLattice.Link a) := ⟨InfiniteLattice.Link.forwardFrom 0 0⟩
end OneLattice
section Isometries
def IsDistancePreserving (f : AmbientSpace → AmbientSpace) : Prop :=
  ∀ p q, TorusMetric.euclidNormVec (f p - f q) = TorusMetric.euclidNormVec (p - q)
end Isometries
end FullSpace
end Tower
end YangMills.Construction
end
