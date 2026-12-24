import YangMills.Polymers.Contours.TopFieldOffTheHull
import YangMills.Response.Frames.BlockEnergyOnTwoToriProof
namespace YangMills.Construction.LinearDirections
theorem sixteen_le_boxRadius {x : ℝ} (hx : (2 : ℝ) ^ 1600 ≤ x) : 16 ≤ RenormalizationStepParameters.boxRadius x := by
  have h1 : (2 : ℝ) ^ 16 ≤ x ^ ((1 : ℝ) / 100) := by
    have e : ((2 : ℝ) ^ 1600) ^ ((1 : ℝ) / 100) = 2 ^ 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]; norm_num
    exact e ▸ Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have h2 : 2 ^ 16 ≤ TorusLumps.clusterRange x := by
    suffices h3 : ((2 ^ 16 : ℕ) : ℝ) ≤ (TorusLumps.clusterRange x : ℝ) by exact_mod_cast h3
    · have e : ((2 ^ 16 : ℕ) : ℝ) = (2 : ℝ) ^ 16 := by norm_num
      exact e.symm ▸ h1.trans (Nat.le_ceil _)
  unfold RenormalizationStepParameters.boxRadius; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
end YangMills.Construction.LinearDirections
