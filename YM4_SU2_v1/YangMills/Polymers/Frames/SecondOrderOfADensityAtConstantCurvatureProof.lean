import YangMills.Polymers.Bounds.TwoLevelsOnOneTorus
import YangMills.Polymers.Contours.AdmissionEqualInBoxes
import YangMills.Polymers.Chains.SizesAtAGoodCellProof
import YangMills.Polymers.Frames.TopOfTheCurvedChainOnATorus
namespace YangMills.Construction.ColdStepAtMirrorFrames.SecondOrderAtConstantCurvature

open scoped Topology Quaternion
open Filter YangMills.Construction.BlockAverages YangMills.Construction.TorusLumps
open YangMills.Construction.TorusFields YangMills.Construction.LumpContours
theorem torusFrame_period_top (L t n : ℕ) (i : Fin 4) :
    (torusFrame L t n).period (torusFrame L t n).top i = n := by apply CongruentAdmission.torusFrame_period_succ
theorem planeUnitForm_antisymm {μ ν : Fin 4} (h : μ < ν) (i j : Fin 4) :
    planeUnitForm μ ν i j = - planeUnitForm μ ν j i := by
  have hne : μ ≠ ν := h.ne; simp only [planeUnitForm]
  split_ifs <;> simp_all
theorem curvatureAlong_planeUnitForm (X : imaginaryQuaternions) (μ ν : Fin 4) :
    curvatureAlong X (planeUnitForm μ ν) = constantPlaneCurvature X μ ν := funext fun a => funext fun b => by
  simp only [curvatureAlong, planeUnitForm, constantPlaneCurvature]; split_ifs
  · exact one_smul _ _
  · exact Subtype.ext (by
      show (-1 : ℝ) • (X : ℍ[ℝ]) = -(X : ℍ[ℝ])
      rw [neg_smul, one_smul])
  · exact zero_smul _ _
theorem unit_flux_tendsto : Tendsto (fun n : ℕ => 2 * Real.pi * ((1 : ℕ) : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
end YangMills.Construction.ColdStepAtMirrorFrames.SecondOrderAtConstantCurvature
namespace YangMills.Construction.StepDensities
open BlockAverages ColdStepAtMirrorFrames
variable {F : BlockFrame}
theorem bondDeriv_of_order_zero (G : F.GaugeField F.top → ℝ) (V : F.GaugeField F.top)
    (c : Fin 0 → F.Site F.top × Fin 4) (X : Fin 0 → imaginaryQuaternions) : bondDeriv G V c X = G V :=
  bondDeriv_eq_of_order_zero G V c X
end YangMills.Construction.StepDensities
