import YangMills.Polymers.Contours.WilsonWeightHasTheExpansionProof
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
namespace YangMills.Construction.SmallTorusCopies
open TorusLumps StepReturn ResponseInTheExpansion
/-- Fitting the final level alone gives room for a block torus. -/
theorem blockSide_of_fits {ℓ : StepParameters} [NeZero ℓ.side] {β ρ : ℝ} {K κ t : ℕ}
    (hr : 1 ≤ rangeAtLevel ℓ β t) (hN : ((ℓ.side * ℓ.n₀ : ℕ) : ℝ) ≤ rangeAtLevel ℓ β t) (hf : FitsAtLevel ℓ β K ρ t)
    (hρ : ρ ≤ cellLength ℓ.side K κ / 4) : t ≤ κ ∧ IsBlockTorusSide ℓ (twoCellSide ℓ.side κ t) := by
  have hL : (1 : ℝ) ≤ ℓ.side := by exact_mod_cast (show 1 ≤ ℓ.side from NeZero.pos ℓ.side)
  have ha : 0 < levelSpacing ℓ.side K 0 := levelSpacing_pos_aux K 0
  have ht : 0 < (ℓ.side : ℝ) ^ t := by positivity
  unfold FitsAtLevel at hf; rw [levelSpacing_eq_pow_mul K t] at hf
  unfold cellLength at hρ
  have hm : rangeAtLevel ℓ β t * (ℓ.side : ℝ) ^ t < (ℓ.side : ℝ) ^ κ := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [hf, hρ, mul_pos (mul_pos (zero_lt_one.trans_le hr) ht) ha]
  have htk : t < κ := lt_of_not_ge fun h => hm.not_ge ((pow_le_pow_right₀ hL h).trans (le_mul_of_one_le_left ht.le hr))
  rw [← pow_sub_mul_pow (ℓ.side : ℝ) htk.le] at hm
  have hside : ℓ.side * ℓ.n₀ ≤ ℓ.side ^ (κ - t) := by exact_mod_cast hN.trans (lt_of_mul_lt_mul_right hm ht.le).le
  exact ⟨htk.le, Dvd.dvd.mul_left (dvd_pow_self _ (by omega : κ - t ≠ 0)) 2,
    hside.trans (Nat.le_mul_of_pos_left _ two_pos)⟩
end YangMills.Construction.SmallTorusCopies
