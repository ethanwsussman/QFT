import Solution.Minimizers.Chains.MeansOfAPotential  set_option autoImplicit false
open scoped Quaternion Classical  namespace YangMills.Construction.BondGauge
-- Split
-- Cell
end YangMills.Construction.BondGauge  namespace YangMills.Construction.GaugeCurlBound  open BlockAverages PatchForms PatchPotentials PotentialMeans BondGauge PatchDifferences PatchFrames PatchPoints GaugeMap LatticeFractionalIntegration FiniteDifferences  variable {F : BlockFrame} {S : Finset F.Cell} {V : F.GaugeField F.top} {Cs Ch : ℝ} {Md Lf Sr : (F.Site 0 → ℝ) → F.Cell → ℝ} {σ : F.Cell → ℝ} {K : ℝ}
theorem classWeight_top (F : BlockFrame) (hL : 0 < F.blockSide) (φ : F.Cell → ℝ) (θ : ℝ) (p : F.Site 0) (c : F.Cell) : classWeight F φ θ p F.top c = Real.exp (φ c) := by have e : scaleRadius F F.top p c = (F.blockSide : ℝ) ^ F.top := (by simp only [scaleRadius]; exact min_eq_left (le_max_left _ _)); simp only [e, div_self (BlockAverages.blockScale_pos F hL).ne', Real.one_rpow, mul_one, enclosingCell_self, classWeight]
