import YangMills.Continuum.Tests.FunctionsOfClassC1SupportedInACompactSetFormABanachSpaceProof
open Filter Set TopologicalSpace
namespace YangMills.Construction.AdmissibleConstants.DiagonalSubsequence
variable {P : Type} [MetricSpace P]
noncomputable def ballUnion [ProperSpace P] [Nonempty P] (T : Finset (ℕ × ℕ)) : Set P :=
  ⋃ p ∈ T, Metric.closedBall (denseSeq P p.1) (1 / ((p.2 : ℝ) + 1))
theorem isCompact_ballUnion [ProperSpace P] [Nonempty P] (T : Finset (ℕ × ℕ)) : IsCompact (ballUnion (P := P) T) :=
  T.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
theorem exists_ballUnion_cover [ProperSpace P] [Nonempty P] {K : Set P} (hK : IsCompact K) {δ : ℝ}
    (hδ : 0 < δ) : ∃ T, K ⊆ ballUnion T ∧ ∀ y ∈ ballUnion T, ∃ x ∈ K, dist y x < δ := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hx (x : P) : ∃ a : ℕ, dist x (denseSeq P a) < 1 / ((m : ℝ) + 1) := (denseRange_denseSeq P).exists_dist_lt x hr
  choose a ha using hx
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover
    (fun x => Metric.ball (denseSeq P (a x)) (1 / ((m : ℝ) + 1))) fun x _ => Metric.isOpen_ball.mem_nhds (ha x)
  classical
  refine ⟨t.image fun x => (a x, m), fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨(a x, m), Finset.mem_image_of_mem _ hxt, Metric.ball_subset_closedBall hyx⟩
  · obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.1 hy
    obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hp; refine ⟨x, htK x hxt, ?_⟩
    have h₁ : dist y (denseSeq P (a x)) ≤ 1 / ((m : ℝ) + 1) := hy'
    have h₂ := ha x; rw [dist_comm] at h₂; linarith [dist_triangle y (denseSeq P (a x)) x]
end YangMills.Construction.AdmissibleConstants.DiagonalSubsequence
