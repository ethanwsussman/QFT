import YangMills.Gibbs.Coordinates.CovarianceOfComplexContourVariablesProof
import YangMills.Flow.Towers.CurvesReadInTheChartAtOneProof
import YangMills.Flow.Towers.LinearMapsOnTheRealSpacesProof
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction
open Set Filter
section
open Matrices (ComplexMatrix2)
namespace Tower.LiftGaugeCovariance
variable {L n k i j : ℕ}
theorem gaugeTransform_mem_fieldSpace {u : Vertex L n k j → ComplexMatrix2} {U : Edge L n k j → ComplexMatrix2}
    (hu : ∀ x, u x ∈ PeriodicLattice.compactGaugeGroup) (hU : U ∈ fieldSpace L n k j) :
    PeriodicLattice.gaugeTransform u U ∈ fieldSpace L n k j := by
  refine ⟨fun b _ => PeriodicLattice.SingleStepEstimate.mul_mem_of_mem (PeriodicLattice.SingleStepEstimate.mul_mem_of_mem (hu _) (hU.1 b (mem_univ _)))
    (PeriodicLattice.BlockAverageContinuity.inv_mem_compactGaugeGroup (hu _)), fun b _ => ?_⟩
  change u b.target * U b.opposite * (u b.source)⁻¹ = (u b.source * U b * (u b.target)⁻¹)⁻¹
  rw [hU.2 b (mem_univ _), Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (PeriodicLattice.SingleStepEstimate.det_isUnit_of_mem (hu _)), mul_assoc]
end Tower.LiftGaugeCovariance
end
open YangMills.Construction.Tower YangMills.Construction.Matrices
namespace BackgroundGaugeInvariance
section InnerCores
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
theorem det_eq_of_intertwine (f f' : V →ₗ[ℝ] V)
    (e : V ≃ₗ[ℝ] V) (h : ∀ y, f' (e y) = e (f y)) : LinearMap.det f' = LinearMap.det f := by
  suffices hc : f' = (e : V →ₗ[ℝ] V) ∘ₗ f ∘ₗ (e.symm : V →ₗ[ℝ] V) by rw [hc, LinearMap.det_conj]
  · refine LinearMap.ext fun y => ?_
    obtain ⟨z, rfl⟩ := e.surjective y; simp [h]

theorem saddleDetOfCores_conj_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (c : InnerProductSpace.Core ℝ V) (c' : InnerProductSpace.Core ℝ W) (a : V ≃ₗ[ℝ] V) (b : W ≃ₗ[ℝ] W)
    (ha : ∀ x y, c.inner (a x) (a y) = c.inner x y) (hb : ∀ x y, c'.inner (b x) (b y) = c'.inner x y)
    {X X' : V →ₗ[ℝ] V} {M M' : V →ₗ[ℝ] W} (hX : ∀ x, X' (a x) = a (X x)) (hM : ∀ x, M' (a x) = b (M x)) :
    GaussianConstraint.saddleDetOfCores c c' X' M' = GaussianConstraint.saddleDetOfCores c c' X M := by
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  let := c'.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c'.toCore
  unfold GaussianConstraint.saddleDetOfCores
  have hadj (y) : LinearMap.adjoint M' (b y) = a (LinearMap.adjoint M y) := ext_inner_right ℝ fun x => by
    obtain ⟨x, rfl⟩ := a.surjective x; rw [LinearMap.adjoint_inner_left,hM]
    change c'.inner (b y) (b (M x)) = c.inner (a (LinearMap.adjoint M y)) (a x)
    rw [ha,hb]; exact (LinearMap.adjoint_inner_left M x y).symm
  refine det_eq_of_intertwine _ _ (a.prodCongr b) fun z => Prod.ext ?_ (hM z.1)
  change X' (a z.1) + LinearMap.adjoint M' (b z.2) = a (X z.1 + LinearMap.adjoint M z.2); rw [hX,hadj,map_add]
end InnerCores
section TracePairings
variable {L n k i : ℕ}
theorem pairing_adjointVertexFn {u : Vertex L n k i → ComplexMatrix2} (hd : ∀ x, (u x).det = 1)
    (f g : Vertex L n k i → ComplexMatrix2) : traceFinsumPairing (adjointVertexFn u f) (adjointVertexFn u g) =
    traceFinsumPairing f g := LeftChartGauge.traceFinsumPairing_conjugateBy hd (fun _ => rfl) (fun _ => rfl)
theorem norm_adjointVertexFn {u : Vertex L n k i → ComplexMatrix2} (hd : ∀ x, (u x).det = 1)
    (f : Vertex L n k i → ComplexMatrix2) : traceFinsumNorm (adjointVertexFn u f) = traceFinsumNorm f := by
  unfold traceFinsumNorm; rw [pairing_adjointVertexFn hd]
end TracePairings
end BackgroundGaugeInvariance
end YangMills.Construction
