import YangMills.StepBounds.TheClassesHaveMembersAtEveryScaleProof
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof

/-! The fixed translated bump pair used to prescribe the physical calibration level. -/

noncomputable section
namespace YangMills
open Set Construction Construction.TestFunctions Construction.TopAux.NonemptyTestClasses
open MeasureTheory
open scoped Topology

theorem fixedReferenceKernel_pos :
    0 < inverseEighthKernel fixedReferenceBump (fun x => fixedReferenceBump (x - Pi.single 0 3)) := by
  let d := (6/5 : ℝ)
  have hd : 0 < d := by norm_num [d]
  let f := bumpQuadruple d 0; let h := bumpQuadruple d 2
  have hp : 0 < inverseEighthKernel f h := by
    refine TestPairs.inverseEighthKernel_pos hd (scaledBump_contDiff d _).continuous
      (scaledBump_contDiff d _).continuous (scaledBump_hasCompactSupport hd _) (scaledBump_hasCompactSupport hd _)
      (scaledBump_nonneg d _) (scaledBump_nonneg d _) (scaledBump_self d _) (scaledBump_self d _) ?_
    exact @fun u hu v hv => TestPairs.le_of_infDist_ge (n := TorusMetric.euclidNormVec) hd
      (le_setDistR4_bumpQuadruple hd (i := 0) (j := 2) (by decide)) hu hv
  have fe : f = fixedReferenceBump := funext fun x => by
    norm_num [f, d, bumpQuadruple, fixedReferenceBump, lineCentre, scaledBump]
  have he : h = fun x => fixedReferenceBump (x-Pi.single 0 3) := funext fun x => by
    norm_num [h, d, bumpQuadruple, fixedReferenceBump, lineCentre, scaledBump]
  rwa [fe, he] at hp

/-- The prescribed SU(2) calibration level from the Euclidean reference test. -/
def fixedPhysicalLevel (g₀ : ℝ) : ℝ := (9 * g₀ ^ 4 / Real.pi ^ 4) * ∫ x : Fin 4 → ℝ, ∫ y : Fin 4 → ℝ,
    fixedReferenceBump x * fixedReferenceBump (y - Pi.single 0 3) / TorusMetric.euclidNormVec (x - y) ^ 8

theorem fixedPhysicalLevel_eq (g₀ : ℝ) : fixedPhysicalLevel g₀ = (9 * g₀ ^ 4 / Real.pi ^ 4) *
      inverseEighthKernel fixedReferenceBump (fun y => fixedReferenceBump (y - Pi.single 0 3)) := by
  unfold fixedPhysicalLevel; congr 1
  let F (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) := fixedReferenceBump z.1 *
    fixedReferenceBump (z.2 - Pi.single 0 3) * (TorusMetric.euclidNormVec (z.1-z.2)) ^ (-8 : ℤ)
  have hi : MeasureTheory.Integrable F := .of_integral_ne_zero fixedReferenceKernel_pos.ne'
  change _ = ∫ z, F z; rw [Measure.volume_eq_prod (Fin 4 → ℝ) (Fin 4 → ℝ), MeasureTheory.integral_prod F hi]
  simp [F, div_eq_mul_inv, zpow_neg]

theorem fixedPhysicalLevel_pos {g₀ : ℝ} (hg₀ : 0 < g₀) : 0 < fixedPhysicalLevel g₀ := by
  rw [fixedPhysicalLevel_eq]; exact mul_pos (by positivity) fixedReferenceKernel_pos

theorem fixedPhysicalLevel_tendsto_zero : Filter.Tendsto fixedPhysicalLevel (𝓝 0) (𝓝 0) := by
  change Filter.Tendsto (fun g₀ : ℝ => fixedPhysicalLevel g₀) (𝓝 0) (𝓝 0); simp_rw [fixedPhysicalLevel_eq]
  have hc : Continuous (fun g₀ : ℝ => (9 * g₀ ^ 4 / Real.pi ^ 4) *
      inverseEighthKernel fixedReferenceBump (fun y => fixedReferenceBump (y - Pi.single 0 3))) := by
    fun_prop
  simpa using (hc.continuousAt (x := 0)).tendsto

theorem fixedPhysicalLevel_small {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ g₀ ∈ Ioo (0 : ℝ) δ, fixedPhysicalLevel g₀ ∈ Ioo 0 ρ := by
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.1 (fixedPhysicalLevel_tendsto_zero.eventually_lt_const hρ)
  refine ⟨δ, hδ, fun g₀ hg₀ => ⟨fixedPhysicalLevel_pos hg₀.1, hh ?_⟩⟩
  simpa [Real.dist_eq, abs_of_pos hg₀.1] using hg₀.2

end YangMills

namespace YangMills
open Construction

/-- Connected two-point function of the fixed bump and its three-unit translate. -/
def referenceResponse (L M K : ℕ) (β : ℝ) : ℝ :=
  (SchwingerFunctions.connectedSchwinger L M K β (fixedReferenceTests L M)).re

end YangMills
end
