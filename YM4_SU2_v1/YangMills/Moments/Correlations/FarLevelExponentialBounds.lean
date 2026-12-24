import YangMills.Polymers.Observables.FloorsOfTheLocalChainProof
import YangMills.Foundations.Analysis.ExponentialPowerBounds
open Filter
namespace YangMills.Construction.MomentLaw
-- Numbers
theorem linear_le_eps_pow_add (L : ℝ) (hL : 1 < L) (ε A : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ m : ℕ, A * m ≤ ε * L ^ m + C₂ := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hL
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (A + 1) by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev; refine ⟨A * N, by positivity, fun m => ?_⟩
  have hLm : 0 < L ^ m := by positivity
  rcases Nat.lt_or_ge m N with h | h
  · have h1 : (m : ℝ) ≤ N := by exact_mod_cast h.le
    nlinarith [(show 0 ≤ ε * L ^ m by positivity)]
  · have h1 := hN m h; rw [pow_one, div_lt_div_iff₀ hLm (by positivity)] at h1
    nlinarith [(show (0 : ℝ) ≤ A * N by positivity)]

end YangMills.Construction.MomentLaw
