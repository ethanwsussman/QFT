import YangMills.Gibbs.Towers.WilsonActionOnTowers
import YangMills.Lattice.Coordinates.CovariantAdjointsBySummationByParts
import YangMills.Lattice.Coordinates.LevelBondOrientationDichotomy
import YangMills.Lattice.GaugeGroup.SpecialUnitaryScalarVectorParts
namespace YangMills.Construction.Tower
noncomputable section
open Set
open scoped Matrix.Norms.L2Operator
namespace IterRelationsProof
open Matrices
/-- Every Hermitian traceless test field lifts to a field representing the transposed
pairing. Averaging that lift recovers the test times the block weight. -/
def BlockTranspose {X Y : Type} (A : (X → ComplexMatrix2) → Y → ComplexMatrix2) (w : ℂ) : Prop :=
  (∀ (c : ℂ) f, A (c • f) = c • A f) ∧ ∀ g : (pairedFunctions Y).realSubmodule, ∃ f : (pairedFunctions X).realSubmodule,
    (∀ l, traceFinsumPairing f.1 l = traceFinsumPairing g.1 (A l)) ∧ A f.1 = w • g.1
end IterRelationsProof
variable {L n k j : ℕ} in
def adjointCubeAverage (V : Edge L n k j → Matrices.ComplexMatrix2) (l : Vertex L n k j → Matrices.ComplexMatrix2) :
    Vertex L n k (j + 1) → Matrices.ComplexMatrix2 := fun y => PeriodicLattice.inverseFourthPowerWeight L •
    ∑ᶠ x ∈ PeriodicLattice.sitesInBlock (PeriodicLattice.levelDepth k j) y,
    Matrices.ComplexMatrix2.conjugateBy (PeriodicLattice.anchorMeanContourHolonomy V y x) (l x)
end

def CovDiffStepRelations : Prop := ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k →
    ∀ V ∈ fieldSpace L n k j, ∀ f : Vertex L n k j → Matrices.ComplexMatrix2,
        (∀ x, f x ∈ Matrices.ComplexMatrix2.hermitianTraceless) → contourLogDrift V (covDiff V f) =
          adjointCubeAverage V f - restrictVertexFunction (j + 1) f

def AdjointCubeAverageMulTranspose : Prop :=
  ∀ L : ℕ, Conventions.IsAdmissibleBlockingFactor L → ∀ n k j : ℕ, 0 < n → j < k → ∀ V ∈ fieldSpace L n k j,
      IterRelationsProof.BlockTranspose (adjointCubeAverage V) (PeriodicLattice.inverseFourthPowerWeight L)
end YangMills.Construction.Tower

namespace YangMills.Construction.GaussianConstraint
open MeasureTheory

-- Spaces
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
noncomputable def saddlePointOperator (X : E →ₗ[ℝ] E) (M : E →ₗ[ℝ] F) : (E × F) →ₗ[ℝ] E × F :=
  (X.coprod (LinearMap.adjoint M)).prod (M ∘ₗ LinearMap.fst ℝ E F)
end YangMills.Construction.GaussianConstraint
namespace YangMills.Construction.Tower
variable {L n k j j' : ℕ}
def IsEdgePairingCore (c : InnerProductSpace.Core ℝ (edgeFormSpace L n k j)) : Prop := ∀ B B' : edgeFormSpace L n k j,
    c.inner B B' = (edgeFormPairing (B : Edge L n k j → Matrices.ComplexMatrix2)
      (B' : Edge L n k j → Matrices.ComplexMatrix2)).re
def EdgeFormsEuclidean (L n k j : ℕ) : Prop := FiniteDimensional ℝ (edgeFormSpace L n k j) ∧
    ∃ c : InnerProductSpace.Core ℝ (edgeFormSpace L n k j), IsEdgePairingCore c
end YangMills.Construction.Tower
namespace YangMills.Construction
noncomputable section
namespace GaussianConstraint
def saddleDetOfCores {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (c : InnerProductSpace.Core ℝ V) (c' : InnerProductSpace.Core ℝ W) (X : V →ₗ[ℝ] V) (M : V →ₗ[ℝ] W) : ℝ :=
  letI := c.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c.toCore
  letI := c'.toNormedAddCommGroup
  letI := InnerProductSpace.ofCore c'.toCore
  LinearMap.det (saddlePointOperator X M)
end GaussianConstraint
namespace Tower
variable {L n k : ℕ}
def covDiffAt {j : ℕ} (U : Edge L n k j → Matrices.ComplexMatrix2) :
    vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j :=
  Classical.epsilon fun T : vertexFunctionSpace L n k j →ₗ[ℝ] edgeFormSpace L n k j => ∀ l, (T l).val = covDiff U l.val
def IsVertexPairingCore {j : ℕ} (c : InnerProductSpace.Core ℝ (vertexFunctionSpace L n k j)) : Prop :=
  ∀ l l' : vertexFunctionSpace L n k j, c.inner l l' = (traceFinsumPairing
    (l : Vertex L n k j → Matrices.ComplexMatrix2) (l' : Vertex L n k j → Matrices.ComplexMatrix2)).re
def VertexFunctionsEuclidean (L n k j : ℕ) : Prop := FiniteDimensional ℝ (vertexFunctionSpace L n k j) ∧
    ∃ c : InnerProductSpace.Core ℝ (vertexFunctionSpace L n k j), IsVertexPairingCore c
def covDiffLinear (L n k : ℕ) (U : Edge L n k 0 → Matrices.ComplexMatrix2) :
    vertexFunctionSpace L n k 0 →ₗ[ℝ] edgeFormSpace L n k 0 := covDiffAt U
def covDiffRealTranspose (L n k : ℕ) (U : Edge L n k 0 → Matrices.ComplexMatrix2) :
    edgeFormSpace L n k 0 →ₗ[ℝ] vertexFunctionSpace L n k 0 := PairedFunctionSpace.realTransposeMap
    (S := pairedFunctions (Vertex L n k 0)) (S' := edgePairedSpace L n k 0) (covDiffLinear L n k U)
def extendByZero (g : Vertex L n k k → Matrices.ComplexMatrix2) : Vertex L n k 0 → Matrices.ComplexMatrix2 :=
  open Classical in
  fun x => if h : ∃ y : Vertex L n k k, (y : PeriodicLattice.FourTorus L n) = x then g h.choose
    else 0
open Matrices in
def vertexExtendByZeroLinear : vertexFunctionSpace L n k k →ₗ[ℝ] vertexFunctionSpace L n k 0 where
  toFun g := ⟨extendByZero (g : Vertex L n k k → ComplexMatrix2), fun x _ => by
    simp only [extendByZero]; split_ifs with h
    · exact g.2 _ (Set.mem_univ _)
    · exact ComplexMatrix2.hermitianTraceless.zero_mem⟩
  map_add' g g' := Subtype.ext (funext fun x => by
    change extendByZero _ x = extendByZero _ x + extendByZero _ x
    simp only [extendByZero]; split_ifs with h
    · rfl
    · simp)
  map_smul' r g := Subtype.ext (funext fun x => by
    change extendByZero _ x = r • extendByZero _ x; simp only [extendByZero]; split_ifs with h
    · rfl
    · simp)
open Matrices in
theorem TrivialFieldGauge.traceFinsumPairing_zero_left {ι : Type*} (f : ι → ComplexMatrix2) :
    traceFinsumPairing (0 : ι → ComplexMatrix2) f = 0 := by simp [traceFinsumPairing, ComplexMatrix2.halfTrace]
end Tower
end
end YangMills.Construction

namespace YangMills.Construction.Tower.TrivialFieldRescaledRelations

theorem covDiff_trivialField {L n k j : ℕ} (l : Vertex L n k j → Matrices.ComplexMatrix2) :
    covDiff (trivialField L n k j) l = vertexCoboundary l := funext fun b => by
  unfold covDiff extendOddly vertexCoboundary
  if hb : b.IsPositivelyOriented then simp [hb, Matrices.ComplexMatrix2.conjugateBy] else ?neg
  · simp only [if_neg hb]; simp [Matrices.ComplexMatrix2.conjugateBy, PeriodicLattice.Bond.opposite]
end YangMills.Construction.Tower.TrivialFieldRescaledRelations

namespace YangMills.Construction.Tower.TrivialLinearization

noncomputable def setAverage {ι : Type*} (S : Set ι) (f : ι → Matrices.ComplexMatrix2) : Matrices.ComplexMatrix2 :=
  ((S.ncard : ℂ)⁻¹) • ∑ᶠ x ∈ S, f x
noncomputable def baseVerticesOfCube (L n k m : ℕ) (y : Tower.Vertex L n k m) : Set (Tower.Vertex L n k 0) :=
  {x | (x : PeriodicLattice.FourTorus L n) ∈ PeriodicLattice.refinedBlock m y}
end YangMills.Construction.Tower.TrivialLinearization
