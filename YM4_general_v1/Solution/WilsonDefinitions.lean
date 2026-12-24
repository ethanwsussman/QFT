import YangMills.ChallengeDefinitions
noncomputable section
open MeasureTheory Set
namespace YangMills.Wilson

abbrev Point := Fin 4 → ℝ
theorem compact_unitaries (N : ℕ) : IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have box : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine box.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)) ?_
  intro U hU; simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
  exact fun i j => entry_norm_bound_of_unitary hU i j

/-- A closed subgroup of U(N), in its given matrix representation. The Lie dimension
and adjoint Casimir use the inner product −Re tr(XY)/N. -/
def ofMatrixSubgroup {N : ℕ} [NeZero N] (H : ClosedSubgroup (Matrix.unitaryGroup (Fin N) ℂ))
    (lieDim : ℕ) (adjointCasimir : ℝ) : GaugeModel := by
  letI : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := isCompact_iff_compactSpace.mp (compact_unitaries N)
  exact { Carrier := H.toSubgroup, compact := isCompact_iff_compactSpace.mp H.isClosed'.isCompact
          normalizedRealTrace := fun U => ((U.val : Matrix (Fin N) (Fin N) ℂ).trace).re / N
          lieDim := lieDim, adjointCasimir := adjointCasimir }

def haar (G : GaugeModel) : Measure G.Carrier := Measure.haarMeasure ⊤
instance (L m K : ℕ) [NeZero L] : NeZero (siteCount L m K) :=
  ⟨mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne L))⟩
def action (G : GaugeModel) {N : ℕ} [NeZero N] (U : Field G N) : ℝ := ∑ p : Face N, energy G U p
def referenceResponse (G : GaugeModel) (L M K : ℕ) [NeZero L] (β : ℝ) : ℝ :=
  centeredMoment G L M K β ![bump, translatedBump]
end YangMills.Wilson
end
