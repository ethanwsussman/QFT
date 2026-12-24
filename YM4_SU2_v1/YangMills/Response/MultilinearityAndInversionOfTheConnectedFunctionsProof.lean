import YangMills.Response.Correlations.SmallestPartitionsBlocksAndTransportByABijectionProof
import YangMills.Continuum.Tests.ConnectedFunctionInversion
noncomputable section
namespace YangMills.Construction.TestSpaces.CumulantInversion
open SetPartition
section Partitions
variable {α : Type*} [DecidableEq α]
def signedFactorial (t : ℕ) : ℝ := (-1 : ℝ) ^ (t - 1) * ((t - 1).factorial : ℝ)
def blockProductSum (c : Finset α → ℝ) (A : Finset α) : ℝ := ∑ π : Partitions A, ∏ J ∈ π.parts, c J
theorem blockProductSum_empty (c : Finset α → ℝ) : blockProductSum c ∅ = 1 :=
  SetPartition.BlockFamilies.sum_partitionProducts_empty c
def momentCumulantSum (m : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ ρ : Partitions B, signedFactorial ρ.parts.card * ∏ C ∈ ρ.parts, m C
/-- Apply the reverse inversion by induction on the complement of the marked block.
Normalizing the empty moment does not affect any nonempty partition block. -/
theorem blockProductSum_momentCumulantSum {ι : Type} [DecidableEq ι] (m : Finset ι → ℝ)
    (k : ℕ) : ∀ A : Finset ι, A.card = k → A.Nonempty → blockProductSum (momentCumulantSum m) A = m A := by
  intro A _ hA
  let M := fun B => if B = ∅ then (1 : ℝ) else m B
  have h := Cumulants.OrderedPartitionRecursion.sum_partitionProducts M (by simp [M]) A
  rw [show M A = m A from if_neg hA.ne_empty] at h
  refine Eq.trans (Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun B _ => ?_) h.symm
  unfold momentCumulantSum Cumulants.OrderedPartitionRecursion.partitionCumulant
  rw [← SetPartition.BlockFamilies.sum_finpartition_eq B
    (fun P => Cumulants.OrderedPartitionRecursion.signedFactorial (P.card - 1) * ∏ D ∈ P, M D)]
  refine Finset.sum_congr rfl fun ρ _ => congrArg (signedFactorial ρ.parts.card * ·) ?_
  exact Finset.prod_congr rfl fun D hD => (show M D = m D from if_neg (ρ.nonempty_of_mem_parts hD).ne_empty).symm
end Partitions
section Tuples
variable {n : ℕ}
def increasingEmb (J : Finset (Fin n)) : Fin J.card ↪ Fin n := (J.orderEmbOfFin rfl).toEmbedding
theorem sepRestrict_sepRestrict (X : SepTupleOfCard n) (J : Finset (Fin n)) (K : Finset (Fin J.card)) :
    (⟨K.card, sepRestrict (sepRestrict X J) K⟩ : SepTuple) =
      ⟨(K.map (increasingEmb J)).card, sepRestrict X (K.map (increasingEmb J))⟩ := by
  have hc : (K.map (increasingEmb J)).card = K.card := Finset.card_map _
  refine sepTuple_ext _ _ hc.symm fun t => ?_
  have hu := Finset.orderEmbOfFin_unique (s := K.map (increasingEmb J)) rfl (f := fun u => J.orderEmbOfFin rfl
    (K.orderEmbOfFin rfl (Fin.cast hc u))) (fun u => Finset.mem_map.2 ⟨_, Finset.orderEmbOfFin_mem K rfl _, rfl⟩)
    (fun a b hab => (J.orderEmbOfFin rfl).strictMono ((K.orderEmbOfFin rfl).strictMono hab))
  simp only [sepRestrict, SchwingerFunctions.restrictTuple, (congrFun hu (Fin.cast hc.symm t)).symm]
  rfl
theorem cumulant_sepRestrict (σ : SepTuple → ℝ) (X : SepTupleOfCard n) (J : Finset (Fin n)) :
    cumulant σ (sepRestrict X J) = momentCumulantSum (fun C => σ ⟨C.card, sepRestrict X C⟩) J := by
  rw [cumulant_eq_sum_partitions]
  have key := Elementary.sum_parts_image (increasingEmb J) J (Finset.map_orderEmbOfFin_univ J rfl)
    fun R => signedFactorial R.card * ∏ C ∈ R, σ ⟨C.card, sepRestrict X C⟩
  refine Eq.trans (Finset.sum_congr rfl fun π _ => ?_) key; simp only [blockCount, signedFactorial]
  have hinj := Finset.map_injective (increasingEmb J)
  rw [Finset.card_image_of_injective _ hinj, Finset.prod_image fun _ _ _ _ h => hinj h]
  exact congrArg _ (Finset.prod_congr rfl fun K _ => by rw [sepRestrict_sepRestrict])
/-- In a product indexed by a partition only the block containing i
depends on the i-th entry. This applies both to cumulants and to the
sum over partitions without singleton blocks. -/
theorem isMultilinearOnSep_blockProduct (σ : SepTuple → ℝ) (η : Partitions (Finset.univ : Finset (Fin n)))
    (hσ : ∀ J ∈ η.parts, IsMultilinearOnSep fun X : SepTupleOfCard J.card => σ ⟨J.card, X⟩) :
    IsMultilinearOnSep fun X : SepTupleOfCard n => ∏ J ∈ η.parts, σ ⟨J.card, sepRestrict X J⟩ := by
  intro i b b' X X' X'' h₁ h₂ h₃; obtain ⟨J₀, hJ₀, hi⟩ := η.exists_mem (Finset.mem_univ i)
  have erase_eq {Z : SepTupleOfCard n} (hz : ∀ j, j ≠ i → Z.1 j = X.1 j) :
      ∏ J ∈ η.parts.erase J₀, σ ⟨J.card, sepRestrict Z J⟩ = ∏ J ∈ η.parts.erase J₀, σ ⟨J.card, sepRestrict X J⟩ :=
    Finset.prod_congr rfl fun J hJ => by
      have hd := η.disjoint (Finset.mem_of_mem_erase hJ) hJ₀ (Finset.ne_of_mem_erase hJ)
      have he : sepRestrict Z J = sepRestrict X J := Subtype.ext (funext fun k => hz _ fun e =>
        Finset.disjoint_left.mp hd (Finset.orderEmbOfFin_mem J rfl k) (e.symm ▸ hi))
      rw [he]
  obtain ⟨t, ht⟩ : i ∈ Set.range (J₀.orderEmbOfFin rfl) := by
    simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using hi
  have hne : ∀ u, u ≠ t → J₀.orderEmbOfFin rfl u ≠ i := fun u hu e =>
    hu ((J₀.orderEmbOfFin rfl).injective (e.trans ht.symm))
  have hm : σ ⟨_, sepRestrict X'' J₀⟩ = b * σ ⟨_, sepRestrict X J₀⟩ + b' * σ ⟨_, sepRestrict X' J₀⟩ := by
    refine hσ J₀ hJ₀ t b b' (sepRestrict X J₀) (sepRestrict X' J₀) (sepRestrict X'' J₀)
      (fun u hu => h₁ _ (hne u hu)) ?_ (fun u hu => h₃ _ (hne u hu))
    change X''.1 (J₀.orderEmbOfFin rfl t) = b • X.1 (J₀.orderEmbOfFin rfl t) + b' • X'.1 (J₀.orderEmbOfFin rfl t)
    simpa only [ht] using h₂
  dsimp only
  rw [← Finset.mul_prod_erase η.parts _ hJ₀, ← Finset.mul_prod_erase η.parts _ hJ₀,
    ← Finset.mul_prod_erase η.parts (fun J => σ ⟨J.card, sepRestrict X' J⟩) hJ₀, hm,
    erase_eq (Z := X') (fun j hj => (h₁ j hj).symm), erase_eq (Z := X'') h₃]
  ring
theorem isMultilinearOnSep_cumulant {σ : SepTuple → ℝ} (hσ : IsSepFunctional σ) (n : ℕ) :
    IsMultilinearOnSep fun X : SepTupleOfCard n => cumulant σ X := fun i b b' X X' X'' h₁ h₂ h₃ => by
  simp only [cumulant_eq_sum_partitions]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  have h := isMultilinearOnSep_blockProduct σ η
    (fun J hJ => hσ.2 _ (Finset.card_pos.2 (η.nonempty_of_mem_parts hJ))) i b b' X X' X'' h₁ h₂ h₃
  dsimp only at h; rw [h]; ring
theorem momentCumulantInversion_holds (σ : SepTuple → ℝ) (hn : 1 ≤ n) (X : SepTupleOfCard n) :
    MomentCumulantInversion σ X := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := blockProductSum_momentCumulantSum (fun C => σ ⟨C.card, sepRestrict X C⟩) _ Finset.univ rfl hne
  simp only [MomentCumulantInversion, cumulant_sepRestrict]
  rw [sepRestrict_univ] at h; exact h.symm
end Tuples
theorem cumulantMultilinearInversion : CumulantMultilinearInversion :=
  ⟨fun _ => isMultilinearOnSep_cumulant, fun σ _ => momentCumulantInversion_holds σ⟩
end YangMills.Construction.TestSpaces.CumulantInversion
