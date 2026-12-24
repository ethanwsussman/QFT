import YangMills.Gibbs.NumberOfBlocksAndImagesOfPartitions
import YangMills.Continuum.PartitionsMomentsAndTheCentredFunctionalOfAFamily

namespace YangMills.Construction.TestSpaces
open SetPartition
variable {n : ℕ}
theorem cumulant_eq_sum_partitions (s : SepTuple → ℝ) (X : SepTupleOfCard n) : cumulant s X = ∑ π : Partitions
    (Finset.univ : Finset (Fin n)), (-1 : ℝ) ^ (blockCount π - 1) * ((blockCount π - 1).factorial : ℝ) *
    ∏ B ∈ π.parts, s ⟨B.card, sepRestrict X B⟩ := (sum_finpartitions_by_parts _ _ (fun _ => rfl)).symm
noncomputable def singletonSepTuple (f : (Fin 4 → ℝ) → ℝ) (hf : f ∈ c1CompactSupp (Set.univ : Set (Fin 4 → ℝ))) :
    SepTupleOfCard 1 := ⟨fun _ => f, fun _ => hf, fun i j h => absurd (Subsingleton.elim i j) h⟩

def MomentCumulantInversion (σ : SepTuple → ℝ) (X : SepTupleOfCard n) : Prop :=
  σ ⟨n, X⟩ = ∑ η : Partitions (Finset.univ : Finset (Fin n)), ∏ J ∈ η.parts, cumulant σ (sepRestrict X J)
def CumulantMultilinearInversion : Prop :=
  (∀ σ : SepTuple → ℝ, IsSepFunctional σ → ∀ n, IsMultilinearOnSep fun X : SepTupleOfCard n => cumulant σ X) ∧
  ∀ (σ : SepTuple → ℝ) n, 1 ≤ n → ∀ X : SepTupleOfCard n, MomentCumulantInversion σ X
end YangMills.Construction.TestSpaces
