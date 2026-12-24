import YangMills.Response.Correlations.OrderedPartitionRecursion
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
variable {k : ℕ}
noncomputable def jointCumulant {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin k → Ω → ℝ) : ℝ :=
  ∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
    ∏ J ∈ π.parts, ∫ ω, ∏ i ∈ J, X i ω ∂μ
open YangMills.Construction.Cumulants.OrderedPartitionRecursion
-- Shift
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
noncomputable def blockMoment (μ : Measure Ω) (X : Fin k → Ω → ℝ) (J : Finset (Fin k)) : ℝ := ∫ ω, ∏ i ∈ J, X i ω ∂μ
lemma jointCumulant_eq_partitionCumulant (X : Fin k → Ω → ℝ) :
    jointCumulant μ X = partitionCumulant (blockMoment μ X) Finset.univ := by
  rw [partitionCumulant, ← sum_finpartition_eq_sum_setPartitions Finset.univ
    (fun P => signedFactorial (P.card - 1) * ∏ D ∈ P, blockMoment μ X D)]
  simp only [jointCumulant, blockMoment, signedFactorial]
private lemma jointCumulant_add_const_single [IsProbabilityMeasure μ] (hk : 2 ≤ k) (X : Fin k → Ω → ℝ)
    (i : Fin k) (c : ℝ) (hI : ∀ D : Finset (Fin k), Integrable (fun ω => ∏ j ∈ D, X j ω) μ) :
    jointCumulant μ (fun j ω => X j ω + (if j = i then c else 0)) = jointCumulant μ X := by
  have hne : ((Finset.univ : Finset (Fin k)).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  rw [jointCumulant_eq_partitionCumulant, jointCumulant_eq_partitionCumulant,
    ← partitionCumulant_shift (blockMoment μ X) (by simp [blockMoment]) c (Finset.mem_univ i) hne]
  congr 1; funext D
  split_ifs with hD
  · have e (ω) : ∏ j ∈ D, (X j ω + if j = i then c else 0) = ∏ j ∈ D, X j ω + c * ∏ j ∈ D.erase i, X j ω := by
      rw [← Finset.mul_prod_erase D _ hD, ← Finset.mul_prod_erase D (fun j => X j ω) hD]
      have e2 : ∏ j ∈ D.erase i, (X j ω + if j = i then c else 0) = ∏ j ∈ D.erase i, X j ω :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [e2]; simp only [if_true]; ring
    simp only [blockMoment, e]; rw [integral_add (hI D) ((hI _).const_mul c), integral_const_mul]
  · simp only [blockMoment]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => Finset.prod_congr rfl fun j hj => ?_)
    have : j ≠ i := fun h => hD (h ▸ hj); simp [this]
lemma jointCumulant_add_const [IsProbabilityMeasure μ] (hk : 2 ≤ k) (X : Fin k → Ω → ℝ)
    (c : Fin k → ℝ) (hI : ∀ (a : Fin k → ℝ) (D : Finset (Fin k)), Integrable (fun ω => ∏ j ∈ D, (X j ω + a j)) μ) :
    jointCumulant μ (fun j ω => X j ω + c j) = jointCumulant μ X := by
  have key (I : Finset (Fin k)) :
      jointCumulant μ (fun j ω => X j ω + (if j ∈ I then c j else 0)) = jointCumulant μ X := by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [← ih, ← jointCumulant_add_const_single hk (fun j ω => X j ω + (if j ∈ I then c j else 0)) i (c i)
        (fun D => hI _ D)]
      congr 1; funext j ω
      rcases (open Classical in Decidable.em (j = i)) with rfl | h
      · simp [hi]
      · simp [h]
  simpa using key Finset.univ
end YangMills.Construction.MomentLaw
