import YangMills.Continuum.Tests.EuclideanMotionsAndOperationsOnFunctionsAndTuples
import YangMills.Continuum.SpatialRotationDefs
noncomputable section
namespace YangMills.Construction
open Motions TestSpaces RotationNotation
namespace UpperHalfTensors
theorem contDiff_invFun (r : RigidMotion) {m : WithTop ℕ∞} : ContDiff ℝ m r.invFun :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin r.mat⁻¹)).contDiff.comp (contDiff_id.sub contDiff_const)
def rigidHomeomorph (r : RigidMotion) : Point4 ≃ₜ Point4 where
  toFun := r.toFun
  invFun := r.invFun
  left_inv := r.invFun_toFun
  right_inv := r.toFun_invFun
  continuous_toFun := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin r.mat)).continuous.add continuous_const
  continuous_invFun := (contDiff_invFun r (m := 1)).continuous
theorem tsupport_actOnPointFun (r : RigidMotion) (g : Point4 → ℝ) : tsupport (actOnPointFun r g) =
    (rigidHomeomorph r).symm ⁻¹' tsupport g := tsupport_comp_eq_preimage g (rigidHomeomorph r).symm
theorem actOnTuple_mem_disjointSupportTuples (r : RigidMotion) {k : ℕ}
    {Φ : Fin k → Point4 → ℝ} (hΦ : Φ ∈ disjointSupportTuples (Set.univ : Set Point4) k) :
    actOnTuple r Φ ∈ disjointSupportTuples (Set.univ : Set Point4) k := by
  refine ⟨fun i => ⟨(hΦ.1 i).1.comp (contDiff_invFun r), ?_, Set.subset_univ _⟩, fun i j hij => ?_⟩
  · exact (hΦ.1 i).2.1.comp_homeomorph (rigidHomeomorph r).symm
  · simp only [actOnTuple, tsupport_actOnPointFun]; exact (hΦ.2 hij).preimage _
def actOnSTuple (r : RigidMotion) (X : STuple) : STuple :=
  ⟨X.1, actOnTuple r X.2.1, actOnTuple_mem_disjointSupportTuples r X.2.2⟩
end UpperHalfTensors
end YangMills.Construction
