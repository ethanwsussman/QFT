import YangMills.Polymers.Chains.SizesAtAGoodCellProof
open Filter
open scoped Quaternion
namespace YangMills.Construction.RunningCouplingSlope
open BlockAverages
section Families
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : BlockFrame}
theorem IsAnalyticFieldFamily.analyticAt_contourAverage {j : ℕ} {φ : E → F.GaugeField j} {e : E}
    (h : IsAnalyticFieldFamily φ e) (c : F.Site (j + 1) × Fin 4) :
    AnalyticAt ℝ (fun y => contourAverage (φ y) c) e := by
  refine (analyticAt_const (v := (1 / (24 * (F.blockSide : ℝ) ^ 4) : ℝ))).smul ?_
  exact Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ => h.analyticAt_path _ _
theorem IsAnalyticFieldFamily.analyticAt_blockFit {j : ℕ} {φ : E → F.GaugeField j} {φ' : E → F.GaugeField (j + 1)}
    {e : E} (h : IsAnalyticFieldFamily φ e) (h' : IsAnalyticFieldFamily φ' e) (c : F.Site (j + 1) × Fin 4)
    (h0 : contourAverage (φ e) c ≠ 0) : AnalyticAt ℝ (fun y => blockFit (φ y) (φ' y) c) e := by
  exact (analyticAt_quat_norm (h.analyticAt_contourAverage c) h0).sub
    (analyticAt_quat_re ((h.analyticAt_contourAverage c).mul (analyticAt_quat_star (h' c.1 c.2))))
end Families
noncomputable def blockCoords (L : ℕ) (y : (Fin 4 → ℤ)) : (Fin 4 → ℤ) := fun m => (L : ℤ) * y m
theorem blockCoords_add_single (L : ℕ) (y : (Fin 4 → ℤ)) (i : Fin 4) :
    blockCoords L (y + Pi.single i 1) = blockCoords L y + (L : ℤ) • LatticeFractionalIntegration.basisVector i := funext fun m => by
  simp [blockCoords, LatticeFractionalIntegration.basisVector, mul_add]
end YangMills.Construction.RunningCouplingSlope
