import Solution.WilsonDefinitions
import YangMills.Continuum.Tests.ReflectionPositivityFromValues
import YangMills.Response.Model.TheoremOverASystemWithFiveBounds

noncomputable section
open scoped ContDiff ENNReal ComplexConjugate
namespace YangMills.WilsonOS
open Construction
open ConfigSpace (FlatSequence)

private theorem seminorm_eq {n : ℕ} (k : ℕ) (f : Test n) :
    seminorm k f = TestSpaces.weightedSeminorm k f := by
  unfold seminorm TestSpaces.weightedSeminorm TestSpaces.tupleNorm
  congr 1
  funext x
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

private theorem flat_mem {n : ℕ} {f : Test n} (h : Flat f) : f ∈ TestSpaces.flatSchwartzSet n := by
  refine ⟨⟨h.1, fun k hk => ?_⟩, fun α x hx => h.2.2 x hx α⟩
  rw [← seminorm_eq]
  exact h.2.1 k hk

/-- Evaluation of a project distribution on its flat Schwartz domain. -/
def ofFlatSequence (T : FlatSequence) : Family :=
  fun _ f => T.evalAt f

private theorem at_zero (T : FlatSequence)
    (hT : ∀ f : TestSpaces.flatSchwartzSet 0, T 0 f = f.1 Fin.elim0)
    (f : Test 0) : ofFlatSequence T 0 f = f Fin.elim0 :=
  (T.evalAt_of_mem (TestSpaces.SchwartzPassage.mem_flatSchwartzSet_of_fin_zero f)).trans (hT _)

private def posSeq (Φ : Sequence) (h : Admissible Φ) : ConfigSpace.PosTimeSeq := fun n =>
  ⟨Φ n, by
    cases n with
    | zero => exact TestSpaces.SchwartzPassage.positiveTimeTest_zero _
    | succ m =>
      have hp := h.1 m
      refine ⟨⟨hp.1, fun k hk => ?_⟩, hp.1, ConfigSpace.isOpen_posTimeSet, fun x hx =>
        ⟨hp.1, ?_, fun α => hp.2.2 x hx α⟩⟩
      · rw [← seminorm_eq]
        exact hp.2.1 k hk
      · have hz : TestSpaces.multiDeriv 0 (Φ (m+1)) x = 0 := hp.2.2 x hx 0
        rwa [TestSpaces.Elementary.multiDeriv_zero_idx] at hz⟩

private theorem posSeq_finite (Φ : Sequence) (h : Admissible Φ) :
    ConfigSpace.PosTimeSeq.IsFinitelySupported (posSeq Φ h) := h.2

theorem axioms_of_schwinger {σ : SeparatedTuples.TupleFunctional} {T : FlatSequence}
    {D : SystemsWithFiveBounds.LimitConstants} (hD : D.Valid)
    (hT : SystemsWithFiveBounds.HasSchwingerSequence σ T)
    (hg : SystemsWithFiveBounds.SatisfiesGrowth T D.schwartzOrder D.schwartzPrefactor D.schwartzBase D.schwartzExp)
    (heu : ConfigSpace.IsEuclidInvariant T) (hos : ConfigSpace.IsOSPositive T)
    (hperm : ConfigSpace.IsPermSymmetric T) (hr : ConfigSpace.IsReflectionReal T) :
    EuclideanAxioms (ofFlatSequence T) := by
  classical
  refine ⟨at_zero T hT.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f g a b hf hg
    let W := TestSpaces.Elementary.flatSubmodule (n+1)
    have h₁ : f ∈ W := flat_mem hf
    have h₂ : g ∈ W := flat_mem hg
    have h₃ := W.add_mem (W.smul_mem a h₁) (W.smul_mem b h₂)
    unfold ofFlatSequence
    rw [T.evalAt_of_mem h₃, T.evalAt_of_mem h₁, T.evalAt_of_mem h₂]
    exact (hT.2.1 (n+1) (Nat.succ_pos n)).1 a b _ _ _ rfl
  · refine ⟨_, _, _, _, hD.schwartzOrder_pos, hD.schwartzPrefactor_pos, hD.schwartzBase_pos, hD.schwartzExp_pos, ?_⟩
    intro n f hf
    unfold ofFlatSequence
    rw [T.evalAt_of_mem (flat_mem hf), seminorm_eq]
    exact hg n ⟨_, flat_mem hf⟩
  · intro n f hf R hR v
    obtain ⟨h, e⟩ := heu n ⟨_, flat_mem hf⟩ ⟨R,hR,v⟩
    exact (T.evalAt_of_mem h).trans (e.trans (T.evalAt_of_mem (flat_mem hf)).symm)
  · intro n f hf π
    obtain ⟨h, e⟩ := hperm n ⟨_, flat_mem hf⟩ π
    exact (T.evalAt_of_mem h).trans (e.trans (T.evalAt_of_mem (flat_mem hf)).symm)
  · intro n f hf
    obtain ⟨h, e⟩ := hr n ⟨_, flat_mem hf⟩
    exact (T.evalAt_of_mem h).trans (e.trans (congrArg _ (T.evalAt_of_mem (flat_mem hf)).symm))
  · intro Φ h
    exact hos (posSeq Φ h) (posSeq_finite Φ h)

theorem os_of_component {σ : SeparatedTuples.TupleFunctional} {T : FlatSequence}
    {D : SystemsWithFiveBounds.LimitConstants} (hD : D.Valid)
    (hT : SystemsWithFiveBounds.HasSchwingerSequence σ T) (ho : SystemsWithFiveBounds.OSAxioms D T) :
    Axioms (ofFlatSequence T) := by
  refine ⟨axioms_of_schwinger hD hT ho.growth ho.euclidInv ho.osPositive ho.permSymm ho.reality, ?_⟩
  intro Φ Ψ hΦ hΨ v hv hv'
  have hc := ho.cluster (posSeq Φ hΦ) (posSeq Ψ hΨ) (posSeq_finite Φ hΦ) (posSeq_finite Ψ hΨ) v hv hv'
  exact hc

theorem tensor_value {σ : SeparatedTuples.TupleFunctional} {T : FlatSequence}
    (hT : SystemsWithFiveBounds.HasSchwingerSequence σ T)
    {n : ℕ} (X : TestSpaces.SepTupleOfCard n) (hX : ∀ i, ContDiff ℝ ∞ (X.1 i)) :
    ofFlatSequence T n (tensor X.1) = (LimitTheorem.evalOnMap σ ⟨n,X⟩ : ℂ) := by
  cases n with
  | zero =>
    have e : (⟨0,X⟩ : TestSpaces.SepTuple) = TestSpaces.sepTupleNil := by
      congr 1
      exact Subtype.ext (Subsingleton.elim _ _)
    rw [at_zero T hT.2.2, e, LimitTheorem.evalOnMap, TupleLists.toList_sepTupleNil, σ.map_nil]
    simp [tensor]
  | succ n =>
    have hs : TestSpaces.HasSmoothComponents Set.univ X.1 :=
      fun i => ⟨hX i, (X.2.1 i).2⟩
    have hf : TestSpaces.tensorProdComplex X.1 ∈ TestSpaces.flatSchwartzSet (n+1) :=
      (TestSpaces.Elementary.subtupleTensorFacts (n+1) Set.univ isOpen_univ X.1 X.2 hs).1
    have e : tensor X.1 = TestSpaces.tensorProdComplex X.1 := by
      funext x
      simp [tensor, TestSpaces.tensorProdComplex, TestSpaces.tensorProd]
    unfold ofFlatSequence
    rw [e, T.evalAt_of_mem hf]
    exact (hT.2.1 (n+1) (Nat.succ_pos n)).2.2 X hs hf

theorem tensor_evaluation {S : LimitTheorem.CumulantFamily} {T : FlatSequence}
    (hT : SystemsWithFiveBounds.HasSchwingerSequence (LimitTheorem.centredOf S) T)
    {n : ℕ} (X : TestSpaces.SepTupleOfCard n) (hX : ∀ i, ContDiff ℝ ∞ (X.1 i)) :
    ofFlatSequence T n (tensor X.1) = (TestSpaces.centredOfCumulants S ⟨n,X⟩ : ℂ) := by
  rw [tensor_value hT X hX]
  change (TestSpaces.centredOfCumulants S (TupleLists.ofList (TupleLists.toList ⟨n,X⟩)) : ℂ) = _
  rw [TupleLists.ofList_toList]

theorem connected_value {σ : SeparatedTuples.TupleFunctional} {T : FlatSequence}
    (hT : SystemsWithFiveBounds.HasSchwingerSequence σ T)
    {n : ℕ} (X : TestSpaces.SepTupleOfCard n) (hX : ∀ i, ContDiff ℝ ∞ (X.1 i)) :
    Wilson.connected (ofFlatSequence T) X.1 = LimitTheorem.connectedFn σ X := by
  unfold Wilson.connected LimitTheorem.connectedFn TestSpaces.cumulant
  refine Finset.sum_congr (by
    ext P
    simp only [ClusterExpansion.SymGraph.partitions, ClusterExpansion.SymGraph.IsPartition,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> refine ⟨h₁,h₂,?_⟩ <;>
      simpa only [Finset.ext_iff, Finset.mem_biUnion] using h₃) fun P _ => congrArg _ (Finset.prod_congr rfl fun B _ => ?_)
  exact congrArg Complex.re (tensor_value hT (TestSpaces.sepRestrict X B) (fun i => hX _))

open MeasureTheory in
theorem decomposition_of_components {σ : SeparatedTuples.TupleFunctional} {T : FlatSequence}
    (hT : SystemsWithFiveBounds.HasSchwingerSequence σ T)
    {A : SeparatedTuples.DecompositionData} (ha : A.IsMixtureOf σ)
    {D : SystemsWithFiveBounds.LimitConstants} (hd : D.Valid)
    (hos : ∀ ξ, ∃ U, SystemsWithFiveBounds.HasSchwingerSequence (A.comp ξ) U ∧ SystemsWithFiveBounds.OSAxioms D U)
    (hng : ∀ᵐ ξ ∂A.law, ∃ X : TestSpaces.SepTupleOfCard 4,
      (∀ i, ContDiff ℝ ∞ (X.1 i)) ∧ 0 < LimitTheorem.connectedFn (A.comp ξ) X) :
    Wilson.HasOSDecomposition (ofFlatSequence T) := by
  classical
  choose U hu hfull using hos
  let := ha.compact
  let := ha.isProb
  refine ⟨A.space, inferInstance, A.law, fun ξ => ofFlatSequence (U ξ), ha.isProb,
    fun ξ => os_of_component hd (hu ξ) (hfull ξ), ?_, ?_⟩
  · intro n f hf
    let X : TestSpaces.SepTupleOfCard n :=
      ⟨f, fun i => ⟨(hf.1 i).1.of_le (by norm_num), (hf.1 i).2, Set.subset_univ _⟩, hf.2⟩
    let Y := TupleLists.toList ⟨n,X⟩
    have ev ξ : ofFlatSequence (U ξ) n (tensor f) = (A.comp ξ Y : ℂ) :=
      tensor_value (hu ξ) X (fun i => (hf.1 i).1)
    simp only [ev]
    refine ⟨(Complex.continuous_ofReal.comp (ha.continuous_comp Y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ?_⟩
    rw [integral_complex_ofReal, tensor_value hT X (fun i => (hf.1 i).1)]
    rw [ha.integral_comp Y]
    rfl
  · filter_upwards [hng] with ξ hξ
    obtain ⟨X, hs, hpos⟩ := hξ
    exact ⟨X.1, ⟨fun i => ⟨hs i,(X.2.1 i).2.1⟩,X.2.2⟩, (connected_value (hu ξ) X hs) ▸ hpos.ne'⟩

end YangMills.WilsonOS
end
