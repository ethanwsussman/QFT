import YangMills.Gibbs.Reflection.AxisMirrorData
import YangMills.Gibbs.Fields.LatticeIsometriesAndTheirAction
open Set YangMills.Construction.TestFunctions YangMills.Construction.TorusMetric

namespace YangMills.Construction
open Set TorusMetric TestFunctions
namespace AmbientPoints
section NormFacts
theorem euclidNormVec_eq_norm (v : Fin 4 → ℝ) : euclidNormVec v = ‖(WithLp.toLp 2 v : PiLp 2 fun _ : Fin 4 => ℝ)‖ := by
  rw [PiLp.norm_eq_of_L2]; simp [euclidNormVec]
end NormFacts
end AmbientPoints
end YangMills.Construction

namespace YangMills.Construction.AmbientPoints
theorem dist_toLp_eq_euclidNormVec (x y : Fin 4 → ℝ) :
    dist (WithLp.toLp 2 x : PiLp 2 fun _ : Fin 4 => ℝ) (WithLp.toLp 2 y) = euclidNormVec (x - y) := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, euclidNormVec_eq_norm]
open InfiniteLattice (AmbientSpace)
variable {f : AmbientSpace → AmbientSpace} (hf : ∀ x y, euclidNormVec (f x - f y) = euclidNormVec (x - y))
include hf
theorem exists_linearEquiv_add_apply_zero : ∃ R : AmbientSpace ≃ₗ[ℝ] AmbientSpace, ∀ x, f x = R x + f 0 := by
  let e : AmbientSpace ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := (WithLp.linearEquiv 2 ℝ AmbientSpace).symm
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => e (f (e.symm y))
  have hg : Isometry g := Isometry.of_dist_eq fun y y' => by
    have h := dist_toLp_eq_euclidNormVec (WithLp.ofLp y) (WithLp.ofLp y')
    rw [WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h
    change dist (WithLp.toLp 2 (f (WithLp.ofLp y)) : EuclideanSpace ℝ (Fin 4)) (WithLp.toLp 2 (f (WithLp.ofLp y'))) = _
    rw [dist_toLp_eq_euclidNormVec, hf, h]
  let A := hg.affineIsometryOfStrictConvexSpace; let T := A.linearIsometry.toLinearIsometryEquiv rfl
  have hA (y) : g y = T y + g 0 := by
    have h := A.map_vsub y 0; simp only [vsub_eq_sub, sub_zero] at h
    have h' : T y = g y - g 0 := h; exact sub_eq_iff_eq_add.mp h'.symm
  refine ⟨e.trans (T.toLinearEquiv.trans e.symm), fun x => ?_⟩; simpa [g] using (congrArg e.symm (hA (e x)))
theorem contDiff_of_preservesDist : ContDiff ℝ 1 f := by
  obtain ⟨R, hR⟩ := exists_linearEquiv_add_apply_zero hf
  rw [show f = fun x => R x + f 0 from funext hR]; exact R.toContinuousLinearEquiv.contDiff.add contDiff_const
theorem bijective_of_preservesDist : Function.Bijective f := by
  obtain ⟨R, hR⟩ := exists_linearEquiv_add_apply_zero hf
  rw [(funext hR : f = (Equiv.addRight (f 0)) ∘ R)]; exact (Equiv.bijective _).comp R.bijective
end YangMills.Construction.AmbientPoints
