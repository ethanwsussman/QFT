import YangMills.Continuum.Tests.ActionsOfMotionsAndTheSequencesOfTensorsOverTheUpperHalfSpace  import YangMills.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof
namespace YangMills.Construction  namespace TestSpaces  open SetPartition
theorem isPartition_parts {E : Type*} [Fintype E] [DecidableEq E] (π : Partitions (Finset.univ : Finset E)) : ClusterExpansion.SymGraph.IsPartition π.parts := ⟨fun _ hb => π.nonempty_of_mem_parts hb, π.disjoint, by convert π.biUnion_parts⟩
noncomputable def finpartitionOfIsPartition {E : Type*} [Fintype E] [DecidableEq E] {η : Finset (Finset E)}
    (h : ClusterExpansion.SymGraph.IsPartition η) : Partitions (Finset.univ : Finset E) where
  parts := η
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 h.2.1
  sup_parts := by rw [Finset.sup_eq_biUnion]; convert h.2.2
  bot_notMem := fun hb => by simpa using h.1 _ hb
theorem sum_finpartitions_by_parts {E M : Type*} [Fintype E] [DecidableEq E] [AddCommMonoid M] (G : Partitions (Finset.univ : Finset E) → M) (F : Finset (Finset E) → M) (h : ∀ π, G π = F π.parts) : ∑ π, G π = ∑ η ∈ ClusterExpansion.SymGraph.partitions E, F η := by
  refine Finset.sum_bij (fun π _ => π.parts) (fun π _ => (by simpa only [ClusterExpansion.SymGraph.partitions, Finset.mem_filter, Finset.mem_univ, true_and] using isPartition_parts π)) (fun _ _ _ _ he => Finpartition.ext he) (fun η hη => ?_) (fun π _ => h π)
  · suffices hη' : ClusterExpansion.SymGraph.IsPartition η from ⟨finpartitionOfIsPartition hη', Finset.mem_univ _, rfl⟩
    simpa only [ClusterExpansion.SymGraph.partitions, Finset.mem_filter, Finset.mem_univ, true_and] using hη
end TestSpaces  end YangMills.Construction  namespace YangMills.Construction.TestSpaces  open SetPartition  variable {n : ℕ}
theorem cumulant_eq_sum_partitions (s : SepTuple → ℝ) (X : SepTupleOfCard n) : cumulant s X = ∑ π : Partitions (Finset.univ : Finset (Fin n)), (-1 : ℝ) ^ (blockCount π - 1) * ((blockCount π - 1).factorial : ℝ) * ∏ B ∈ π.parts, s ⟨B.card, sepRestrict X B⟩ := (sum_finpartitions_by_parts _ _ (fun _ => rfl)).symm
noncomputable def singletonSepTuple (f : (Fin 4 → ℝ) → ℝ) (hf : f ∈ c1CompactSupp (Set.univ : Set (Fin 4 → ℝ))) : SepTupleOfCard 1 := ⟨fun _ => f, fun _ => hf, fun i j h => absurd (Subsingleton.elim i j) h⟩
end YangMills.Construction.TestSpaces  noncomputable section  namespace YangMills.Construction.TestSpaces.CumulantInversion  open SetPartition  section Partitions  variable {α : Type*} [DecidableEq α]
def signedFactorial (t : ℕ) : ℝ := (-1 : ℝ) ^ (t - 1) * ((t - 1).factorial : ℝ)
def blockProductSum (c : Finset α → ℝ) (A : Finset α) : ℝ := ∑ π : Partitions A, ∏ J ∈ π.parts, c J
theorem blockProductSum_empty (c : Finset α → ℝ) : blockProductSum c ∅ = 1 := SetPartition.BlockFamilies.sum_partitionProducts_empty c
def momentCumulantSum (m : Finset α → ℝ) (B : Finset α) : ℝ := ∑ ρ : Partitions B, signedFactorial ρ.parts.card * ∏ C ∈ ρ.parts, m C
/-- Apply the reverse inversion by induction on the complement of the marked block. Normalizing the empty moment does not affect any nonempty partition block. -/ theorem blockProductSum_momentCumulantSum {ι : Type} [DecidableEq ι] (m : Finset ι → ℝ) (k : ℕ) : ∀ A : Finset ι, A.card = k → A.Nonempty → blockProductSum (momentCumulantSum m) A = m A := fun A _ hA => by
  let M := fun B => if B = ∅ then (1 : ℝ) else m B; have h := Cumulants.OrderedPartitionRecursion.sum_partitionProducts M (by simp [M]) A; rw [show M A = m A from if_neg hA.ne_empty] at h; refine Eq.trans (Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun B _ => ?_) h.symm; unfold momentCumulantSum Cumulants.OrderedPartitionRecursion.partitionCumulant; rw [← SetPartition.BlockFamilies.sum_finpartition_eq B (fun P => Cumulants.OrderedPartitionRecursion.signedFactorial (P.card - 1) * ∏ D ∈ P, M D)]
  exact Finset.sum_congr rfl fun ρ _ => congrArg (signedFactorial ρ.parts.card * ·) (Finset.prod_congr rfl fun D hD => (show M D = m D from if_neg (ρ.nonempty_of_mem_parts hD).ne_empty).symm)
end Partitions  variable {n : ℕ}
def increasingEmb (J : Finset (Fin n)) : Fin J.card ↪ Fin n := (J.orderEmbOfFin rfl).toEmbedding
theorem sepRestrict_sepRestrict (X : SepTupleOfCard n) (J : Finset (Fin n)) (K : Finset (Fin J.card)) : (⟨K.card, sepRestrict (sepRestrict X J) K⟩ : SepTuple) = ⟨(K.map (increasingEmb J)).card, sepRestrict X (K.map (increasingEmb J))⟩ := by have hc : (K.map (increasingEmb J)).card = K.card := Finset.card_map _; refine sepTuple_ext _ _ hc.symm fun t => ?_; simp only [sepRestrict, SchwingerFunctions.restrictTuple, (congrFun (Finset.orderEmbOfFin_unique (s := K.map (increasingEmb J)) rfl (f := fun u => J.orderEmbOfFin rfl (K.orderEmbOfFin rfl (Fin.cast hc u))) (fun u => Finset.mem_map.2 ⟨_, Finset.orderEmbOfFin_mem K rfl _, rfl⟩) (fun a b hab => (J.orderEmbOfFin rfl).strictMono ((K.orderEmbOfFin rfl).strictMono hab))) (Fin.cast hc.symm t)).symm]; rfl
theorem cumulant_sepRestrict (σ : SepTuple → ℝ) (X : SepTupleOfCard n) (J : Finset (Fin n)) : cumulant σ (sepRestrict X J) = momentCumulantSum (fun C => σ ⟨C.card, sepRestrict X C⟩) J := by rw [cumulant_eq_sum_partitions]; refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) (Elementary.sum_parts_image (increasingEmb J) J (Finset.map_orderEmbOfFin_univ J rfl) fun R => signedFactorial R.card * ∏ C ∈ R, σ ⟨C.card, sepRestrict X C⟩); simp only [blockCount, signedFactorial]; have hinj := Finset.map_injective (increasingEmb J); rw [Finset.card_image_of_injective _ hinj, Finset.prod_image fun _ _ _ _ h => hinj h]; exact congrArg _ (Finset.prod_congr rfl fun K _ => by rw [sepRestrict_sepRestrict])
