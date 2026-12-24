import YangMills.Moments.Bounds.OneGridForEveryPiece
namespace YangMills.Construction.AdmissibleConstants
private lemma card_Ioo_floor_ceil_le (t w : ℝ) (hw : 0 ≤ w) : ((Finset.Ioo ⌊t⌋ ⌈t + w⌉).card : ℝ) ≤ w + 1 := by
  have hnat (z : ℤ) : (z.toNat : ℝ) = max (z : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max z
  rw [Int.card_Ioo, hnat]; push_cast
  exact max_le (by linarith [Int.ceil_lt_add_one (t+w), Int.lt_floor_add_one t]) (by positivity)
theorem gridOffsetAvoidsPoints_holds : GridOffsetAvoidsPoints := fun a l ε m n ha hε hl hcount α => by
  classical
  have hw0 : 0 ≤ 6 * ε / a := by positivity
  let t : Fin n → ℝ := fun i => (α i - a / 2 - 3 * ε) / a
  let bad : Fin n → Finset ℤ := fun i => (Finset.Ioo ⌊t i⌋ ⌈t i + 6 * ε / a⌉).image (fun u => u % (m : ℤ))
  let all : Finset ℤ := Finset.univ.biUnion bad
  have hbad (i) : ((bad i).card : ℝ) ≤ 6 * ε / a + 1 :=
    le_trans (by exact_mod_cast Finset.card_image_le) (card_Ioo_floor_ceil_le (t i) _ hw0)
  have hall : (all.card : ℝ) < m := by
    have h1 : all.card ≤ ∑ i, (bad i).card := Finset.card_biUnion_le
    refine ((Nat.cast_le (α := ℝ)).mpr h1).trans_lt (lt_of_le_of_lt ?_ hcount); rw [Nat.cast_sum]
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => ((bad i).card : ℝ)) _ (fun i _ => hbad i)
  have hcard : all.card < (Finset.Ico (0 : ℤ) m).card := by
    simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]; exact_mod_cast hall
  obtain ⟨j, hj, hjall⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard; rw [Finset.mem_Ico] at hj
  refine ⟨j, fun i k => ?_⟩
  by_contra hlt; rw [not_le, abs_lt] at hlt; obtain ⟨hlow, hhigh⟩ := hlt
  subst hl; apply hjall
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j + m * k, ?_, ?_⟩⟩
  · have hsum : t i + 6 * ε / a = (α i - a / 2 + 3 * ε) / a := by unfold t; ring
    rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, hsum]
    unfold t; rw [div_lt_iff₀ ha, lt_div_iff₀ ha]; push_cast
    constructor <;> linarith
  · rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hj.1 hj.2
end YangMills.Construction.AdmissibleConstants
