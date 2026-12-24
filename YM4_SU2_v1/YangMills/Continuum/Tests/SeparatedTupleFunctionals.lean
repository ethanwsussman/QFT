import YangMills.Gibbs.NonSingletonPartitions
import YangMills.Continuum.PolymerGraphs
import YangMills.Continuum.Tests.SeparationAndOpenHalfSpaces
noncomputable section

namespace YangMills.Construction.SchwingerFunctions
variable {n : ℕ}
def restrictTuple {F : Type*} (X : Fin n → F) (J : Finset (Fin n)) : Fin J.card → F :=
  fun k => X (J.orderEmbOfFin rfl k)
end YangMills.Construction.SchwingerFunctions

namespace YangMills.Construction.TestSpaces
variable {n : ℕ}
abbrev SepTupleOfCard (n : ℕ) : Type := disjointSupportTuples (Set.univ : Set (Fin 4 → ℝ)) n
abbrev SepTuple : Type := Σ n, SepTupleOfCard n
def sepTupleNil : SepTuple := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
theorem sepTuple_ext {m m' : ℕ} (Y : SepTupleOfCard m) (Y' : SepTupleOfCard m') (hm : m = m')
    (hY : ∀ k, Y.1 k = Y'.1 (Fin.cast hm k)) : (⟨m, Y⟩ : SepTuple) = ⟨m', Y'⟩ := by
  subst hm; exact congrArg _ (Subtype.ext (funext hY))
def sepRestrict (f : SepTupleOfCard n) (J : Finset (Fin n)) : SepTupleOfCard J.card :=
  ⟨SchwingerFunctions.restrictTuple f.1 J, fun _ => f.2.1 _,
    fun _ _ h => f.2.2 fun e => h ((J.orderEmbOfFin rfl).injective e)⟩
theorem sepRestrict_empty (f : SepTupleOfCard n) : (⟨_, sepRestrict f ∅⟩ : SepTuple) = sepTupleNil :=
  sepTuple_ext _ _ rfl fun k => k.elim0
theorem sepRestrict_univ (f : SepTupleOfCard n) : (⟨_, sepRestrict f Finset.univ⟩ : SepTuple) = ⟨n, f⟩ := by
  refine sepTuple_ext _ _ (by simp) fun k => ?_
  have hk : (Finset.univ : Finset (Fin n)).orderEmbOfFin rfl k = Fin.cast (by simp) k :=
    (congrFun (Finset.orderEmbOfFin_unique (s := Finset.univ) rfl (f := Fin.cast (by simp))
      (fun _ => Finset.mem_univ _) fun _ _ h => h) k).symm
  simp only [sepRestrict, SchwingerFunctions.restrictTuple, hk]
def IsMultilinearOnSep (Φ : SepTupleOfCard n → ℝ) : Prop := ∀ (i : Fin n) (a a' : ℝ) (f f' f'' : SepTupleOfCard n),
    (∀ j, j ≠ i → f.1 j = f'.1 j) → f''.1 i = a • f.1 i + a' • f'.1 i →
      (∀ j, j ≠ i → f''.1 j = f.1 j) → Φ f'' = a * Φ f + a' * Φ f'
def IsSepFunctional (σ : SepTuple → ℝ) : Prop :=
  σ sepTupleNil = 1 ∧ ∀ n, 1 ≤ n → IsMultilinearOnSep fun f : SepTupleOfCard n => σ ⟨n, f⟩
theorem partitions_fin_one : ClusterExpansion.SymGraph.partitions (Fin 1) = {{Finset.univ}} := by
  have huniv : ∀ B : Finset (Fin 1), B.Nonempty → B = Finset.univ := fun B ⟨e, he⟩ =>
    Finset.eq_univ_of_forall fun k => Subsingleton.elim e k ▸ he
  ext P
  simp only [ClusterExpansion.SymGraph.partitions, ClusterExpansion.SymGraph.IsPartition,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, -, hU⟩; have h0 := Finset.mem_univ (0 : Fin 1); rw [← hU] at h0
    obtain ⟨B, hB, -⟩ : ∃ B ∈ P, (0 : Fin 1) ∈ B := by simpa using h0
    have hBu : Finset.univ ∈ P := huniv B (hne B hB) ▸ hB
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hBu, fun K hK => huniv K (hne K hK)⟩
  · rintro rfl; simp
def cumulant (σ : SepTuple → ℝ) (f : SepTupleOfCard n) : ℝ := ∑ P ∈ ClusterExpansion.SymGraph.partitions (Fin n),
    (-1 : ℝ) ^ (P.card - 1) * ((P.card - 1).factorial : ℝ) * ∏ B ∈ P, σ ⟨B.card, sepRestrict f B⟩
def centredOfCumulants (S : (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ) (f : SepTuple) : ℝ :=
  ∑ π ∈ SetPartition.nonSingletonPartitions f.1, ∏ B ∈ π.parts,
    if h : 2 ≤ B.card then S B.card h (sepRestrict f.2 B) else 0
theorem centredOfCumulants_nil (S : (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ) : centredOfCumulants S sepTupleNil = 1 := by
  unfold sepTupleNil centredOfCumulants; rw [SetPartition.nonSingletonPartitions_zero]
  rw [Finset.sum_singleton, SetPartition.empty_partition_parts, Finset.prod_empty]
theorem centredOfCumulants_single (S : (n : ℕ) → 2 ≤ n → SepTupleOfCard n → ℝ)
    (f : SepTupleOfCard 1) : centredOfCumulants S ⟨1, f⟩ = 0 := by
  simp [centredOfCumulants, SetPartition.nonSingletonPartitions_one]
theorem cumulant_single (σ : SepTuple → ℝ) (f : SepTupleOfCard 1) : cumulant σ f = σ ⟨1, f⟩ := by
  simp only [cumulant, partitions_fin_one, Finset.sum_singleton, Finset.card_singleton,
    Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.prod_singleton]
  rw [sepRestrict_univ]
def IsCLinearOnFlat (T : flatSchwartzSet n → ℂ) : Prop :=
  ∀ (a b : ℂ) (φ ψ χ : flatSchwartzSet n), χ.1 = a • φ.1 + b • ψ.1 → T χ = a * T φ + b * T ψ
def IsWeightedBounded (T : flatSchwartzSet n → ℂ) : Prop := ∃ (k : ℕ) (c : ℝ), 0 < k ∧ 0 ≤ c ∧ ∀ φ : flatSchwartzSet n,
    ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * weightedSeminorm k φ.1
def tensorProdComplex (f : Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ := fun x => (tensorProd f x : ℝ)
def IsSchwingerFamily (σ : SepTuple → ℝ) (T : (n : ℕ) → flatSchwartzSet n → ℂ) : Prop :=
  (∀ n, 1 ≤ n → IsCLinearOnFlat (T n) ∧ IsWeightedBounded (T n) ∧ ∀ f : SepTupleOfCard n,
    HasSmoothComponents Set.univ f.1 → ∀ h : tensorProdComplex f.1 ∈ flatSchwartzSet n, T n ⟨_, h⟩ = σ ⟨n, f⟩) ∧
    ∀ φ : flatSchwartzSet 0, T 0 φ = φ.1 fun i => i.elim0
def GrowthBound (k : ℕ) (c C ϰ : ℝ) (σ : SepTuple → ℝ) : Prop :=
  0 < k ∧ 0 ≤ c ∧ 0 ≤ C ∧ 0 ≤ ϰ ∧ ∃ T, IsSchwingerFamily σ T ∧ ∀ n, 1 ≤ n → ∀ φ : flatSchwartzSet n,
      ENNReal.ofReal ‖T n φ‖ ≤ ENNReal.ofReal (c * C ^ n * (n.factorial : ℝ) ^ ϰ) * weightedSeminorm (k * n) φ.1
end YangMills.Construction.TestSpaces
