import YangMills.Response.Contours.CountsOnATorus
import YangMills.Expansion.Bounds.MixturesOfTwoLevels
namespace YangMills.Construction.BondSums
open BlockAverages TorusFields TorusLumps TorusCounting TwoLevelMixtures
-- Sums
variable (L : ℕ) [NeZero L]
noncomputable def bondDecaySum (s : ℝ) : ℝ := 4 * (L : ℝ) ^ 4 * expSumOnInt (s / 4) ^ 4
theorem bondDecaySum_nonneg (s : ℝ) : 0 ≤ bondDecaySum L s := by
  unfold bondDecaySum; positivity [expSumOnInt_nonneg (s / 4)]
theorem sum_exp_neg_bondSiteDist_le {s : ℝ} (hs : 0 < s) (n : ℕ) [NeZero n] (z : TorusSite n) :
    ∑ b : TorusBond (n * L), Real.exp (-(s * (bondSiteDist L b z : ℝ))) ≤ bondDecaySum L s := by
  classical
  let w (Y : TorusSite n) := Real.exp (-(s * (supDist Y z : ℝ)))
  have hf (Y : TorusSite n) : ∑ x ∈ sitesInBlocks L {Y}, w (parentBlock L x) = (L : ℝ) ^ 4 * w Y := by
    have hw (x) (hx : x ∈ sitesInBlocks L {Y}) : w (parentBlock L x) = w Y :=
      congrArg w (by simpa [sitesInBlocks] using hx)
    rw [Finset.sum_congr rfl hw]; simp [BlockPlaces.card_sitesInBlocks_singleton_eq]
  change ∑ b : TorusBond (n * L), w (parentBlock L b.1) ≤ _
  rw [sum_bonds_fst_eq_four_mul (fun x => w (parentBlock L x)),
    ← sum_sitesInBlocks_univ (m := n) (L := L), bondDecaySum, mul_assoc]
  simp_rw [hf, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_exp_neg_supDist_le hs z) (by positivity)) (by norm_num)
end YangMills.Construction.BondSums
