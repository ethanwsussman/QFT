import YangMills.Polymers.Contours.BallsAndBlocksOfATorusForm
import YangMills.Response.Observables.LawOfTheDrawsBelow
namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields
variable {n : ℕ} [NeZero n]

theorem card_sites_le_of_supDist_le (o : TorusSite n) (m : ℕ) {S : Finset (TorusSite n)}
    (hS : ∀ z ∈ S, supDist z o ≤ m) : S.card ≤ (2 * m + 1) ^ 4 := by
  refine (Finset.card_le_card ?_).trans (TorusFields.card_supDist_ball_le o m)
  exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS z hz⟩

theorem card_subset_supBall_le_real (o : TorusSite n) {r : ℝ} (hr : 0 ≤ r) {S : Finset (TorusSite n)}
    (hS : S ⊆ supBall o r) : (S.card : ℝ) ≤ (2 * r + 1) ^ 4 := by
  calc (S.card : ℝ) ≤ (2 * (⌊r⌋₊ : ℝ) + 1) ^ 4 := by
        exact_mod_cast card_sites_le_of_supDist_le o ⌊r⌋₊ (S := S) fun z hz =>
          Nat.le_floor (Finset.mem_filter.mp (hS hz)).2
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hr]) 4
end YangMills.Construction.ResponseInTheExpansion
