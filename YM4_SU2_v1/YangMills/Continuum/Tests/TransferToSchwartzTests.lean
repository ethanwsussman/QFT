import YangMills.Continuum.Tests.FirstFactsOnTheTestSpacesProof
noncomputable section
open scoped ComplexConjugate Classical
open scoped ENNReal ContDiff

namespace YangMills.Construction.TestSpaces
/-- Evaluation on the empty configuration satisfies the same estimates as
the other degrees. Use the same tensor and operator bounds for all of them. -/
def BoundedDegree (S : SepTuple → ℝ) (n : ℕ) (T : flatSchwartzSet n → ℂ) (k : ℕ) (c : ℝ) : Prop :=
  IsCLinearOnFlat T ∧ 0 < k ∧ 0 ≤ c ∧ (∀ f : flatSchwartzSet n, ENNReal.ofReal ‖T f‖ ≤
    ENNReal.ofReal c * weightedSeminorm k f.1) ∧ ∀ X : SepTupleOfCard n, HasSmoothComponents Set.univ X.1 →
    ∀ h : tensorProdComplex X.1 ∈ flatSchwartzSet n, T ⟨_, h⟩ = S ⟨n, X⟩
def IsBoundedExtensionFamily (S : SepTuple → ℝ) (T : (n : ℕ) → flatSchwartzSet n → ℂ) (k : ℕ → ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ n, BoundedDegree S n (T n) (k n) (c n)
theorem bounds_of_schwinger_family {σ : SepTuple → ℝ} {T : (n : ℕ) → flatSchwartzSet n → ℂ} (hσ : IsSepFunctional σ)
    (hS : IsSchwingerFamily σ T) : ∃ (k : ℕ → ℕ) (c : ℕ → ℝ), IsBoundedExtensionFamily σ T k c := by
  have hex (n : ℕ) : ∃ k c, BoundedDegree σ n (T n) k c := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨1,1,?_,one_pos,zero_le_one,?_,?_⟩
      · intro a b f g h e; simp only [hS.2, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      · intro f; rw [hS.2, ENNReal.ofReal_one, one_mul]
        simpa only [Elementary.multiDeriv_zero_idx, tupleNorm_of_fin_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.one_rpow, one_mul] using
          Elementary.weightedTerm_le_seminorm 1 f.1 (fun i => i.elim0) 0 (by simp [idxOrder])
      · intro X _ h
        rw [hS.2, (sepTuple_ext X sepTupleNil.2 rfl fun i => i.elim0 : (⟨0, X⟩ : SepTuple) = sepTupleNil), hσ.1]
        simp [tensorProdComplex, tensorProd]
    · obtain ⟨hlin, ⟨k,c,hk,hc,hb⟩, hX⟩ := hS.1 n hn
      exact ⟨k,c,hlin,hk,hc,hb,hX⟩
  choose k c h using hex
  exact ⟨k,c,h⟩
def SepTupleInvariant (S : SepTuple → ℝ) (n : ℕ) (g : Motions.RigidMotion) : Prop :=
  ∀ F G : SepTupleOfCard n, HasSmoothComponents Set.univ F.1 → G.1 = Motions.actOnTuple g F.1 → S ⟨n, G⟩ = S ⟨n, F⟩
def SepTupleSymmetric (S : SepTuple → ℝ) (n : ℕ) : Prop := ∀ (π : Equiv.Perm (Fin n))
    (F G : SepTupleOfCard n), HasSmoothComponents Set.univ F.1 → (G.1 = fun i => F.1 (π i)) → S ⟨n, G⟩ = S ⟨n, F⟩
abbrev UpperSepTuple : Type := Σ q, disjointSupportTuples upperHalfSpace q
def SepTupleReflectionPositive (S : SepTuple → ℝ) : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → ℂ) (F : ι → UpperSepTuple)
    (G : ∀ i j, SepTupleOfCard ((F i).1 + (F j).1)), (∀ i, HasSmoothComponents upperHalfSpace (F i).2.1) →
    (∀ i j, (G i j).1 = Motions.concatTuple (Motions.reflectTuple (F i).2.1) (F j).2.1) →
    (∑ i, ∑ j, conj (a i) * a j * (S ⟨_, G i j⟩ : ℂ)).im = 0 ∧ 0 ≤ (∑ i, ∑ j, conj (a i) * a j * (S ⟨_, G i j⟩ : ℂ)).re
def SchwingerPropertiesTransfer : Prop :=
  ∀ (S : SepTuple → ℝ) (L : (n : ℕ) → flatSchwartzSet n → ℂ) (m : ℕ → ℕ) (C : ℕ → ℝ), IsBoundedExtensionFamily S L m C →
    (∀ n, 1 ≤ n → ∀ f : flatSchwartzSet n, (∀ g : Motions.RigidMotion, SepTupleInvariant S n g →
        ∃ hf : Motions.actOnFun g f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = L n f) ∧
      (SepTupleSymmetric S n → ∀ π : Equiv.Perm (Fin n),
        ∃ hf : Motions.permuteArgs π f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = L n f) ∧
      (SepTupleInvariant S n Motions.RigidMotion.timeReflection →
        ∃ hf : Motions.reflectConj f.1 ∈ flatSchwartzSet n, L n ⟨_, hf⟩ = conj (L n f)))

variable {n : ℕ}
def IsBoundedByWeighted (c : ℝ) (k : ℕ) (T : flatSchwartzSet n → ℂ) : Prop :=
  ∀ φ : flatSchwartzSet n, ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * weightedSeminorm k φ.1
namespace DensityTransfer
theorem norm_apply_le_of_bounded {c ε : ℝ} {k : ℕ} {T : flatSchwartzSet n → ℂ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (hT : IsBoundedByWeighted c k T) (φ : flatSchwartzSet n)
    (hφ : weightedSeminorm k φ.1 ≤ ENNReal.ofReal ε) : ‖T φ‖ ≤ c * ε := by
  have hle : ENNReal.ofReal ‖T φ‖ ≤ ENNReal.ofReal c * ENNReal.ofReal ε := (hT φ).trans (by gcongr)
  rw [← ENNReal.ofReal_mul hc] at hle; exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hε)).1 hle
end DensityTransfer
def IsCLinearOnFlat.toLinearMap {T : flatSchwartzSet n → ℂ} (hT : IsCLinearOnFlat T) :
    Elementary.flatSubmodule n →ₗ[ℂ] ℂ where
  toFun := T
  map_add' := fun u v => by simpa using hT 1 1 u v (u + v : Elementary.flatSubmodule n) (by simp)
  map_smul' := fun a u => by simpa using hT a 0 u u (a • u : Elementary.flatSubmodule n) (by simp)

/-- The same finite linear combination can be evaluated by every linear
functional on the flat tests. This applies both to density and to positivity. -/
theorem flat_sum_eval {ι : Type*} (s : Finset ι) (a : ι → ℂ) (g : ι → PointTuple n → ℂ)
    (hg : ∀ i, g i ∈ flatSchwartzSet n) : ∃ hs : (∑ i ∈ s, a i • g i) ∈ flatSchwartzSet n,
    ∀ T : flatSchwartzSet n → ℂ, IsCLinearOnFlat T → T ⟨_, hs⟩ = ∑ i ∈ s, a i * T ⟨g i, hg i⟩ := by
  let W := Elementary.flatSubmodule n
  let x (i) : W := ⟨g i, hg i⟩
  have hs : (∑ i ∈ s, a i • g i) ∈ flatSchwartzSet n := W.sum_mem fun i _ => W.smul_mem _ (hg i)
  refine ⟨hs, fun T hT => ?_⟩; let L := hT.toLinearMap
  have e : T ⟨_, hs⟩ = L (∑ i ∈ s, a i • x i) := congrArg T (Subtype.ext (by
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, x]))
  rw [e, map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul L (a i) (x i)
def EqOnSmoothTensors (T₁ T₂ : flatSchwartzSet n → ℂ) : Prop := ∀ X : SepTupleOfCard n,
    HasSmoothComponents Set.univ X.1 → ∀ h : tensorProdComplex X.1 ∈ flatSchwartzSet n, T₁ ⟨_, h⟩ = T₂ ⟨_, h⟩
def DensityTransfer.Statement : Prop := (∀ n k : ℕ, 0 < n → 0 < k →
    ∀ T₁ T₂ : flatSchwartzSet n → ℂ, IsCLinearOnFlat T₁ → IsCLinearOnFlat T₂ → (∃ c₁ c₂ : ℝ,
    0 ≤ c₁ ∧ 0 ≤ c₂ ∧ IsBoundedByWeighted c₁ k T₁ ∧ IsBoundedByWeighted c₂ k T₂) → EqOnSmoothTensors T₁ T₂ → T₁ = T₂)
end YangMills.Construction.TestSpaces

namespace YangMills.Construction.TestSpaces.SchwartzPassage
open TestFunctionOps TestSpaceFacts Motions
theorem mem_flatSchwartzSet_of_fin_zero (g : PointTuple 0 → ℂ) : g ∈ flatSchwartzSet 0 := by
  have hs : ContDiff ℝ ∞ g := by
    have h : g = fun _ => g 0 := funext fun x => congrArg g (Subsingleton.elim _ _)
    exact h.symm ▸ contDiff_const
  refine ⟨⟨hs, fun k _ => ?_⟩, fun α x hx => ?_⟩
  · refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ‖g 0‖))
    refine iSup_le fun x => iSup_le fun α => iSup_le fun _ => ?_
    rw [tupleNorm_of_fin_zero, Subsingleton.elim x 0]; simp [multiDeriv]
  · exact match (mem_diagonalLocus_iff x).1 hx with | ⟨i, _⟩ => i.elim0
def IsPositiveTimeTest (q : ℕ) (a : PointTuple q → ℂ) : Prop :=
  a ∈ schwartzSet q ∧ VanishesToInfiniteOrderOff a (positiveTimeLocus q)
theorem positiveTimeTest_zero (a : PointTuple 0 → ℂ) : IsPositiveTimeTest 0 a := by
  have h := (mem_flatSchwartzSet_of_fin_zero a).1
  have hU : positiveTimeLocus 0 = Set.univ := Set.eq_univ_of_forall fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  unfold IsPositiveTimeTest; exact hU.symm ▸ ⟨h, h.1, isOpen_univ, fun x hx => (hx (Set.mem_univ x)).elim⟩
def positiveTimeSubmodule (q : ℕ) : Submodule ℂ (PointTuple q → ℂ) :=
  Elementary.schwartzSubmodule (V := positiveTimeLocus q) ConfigSpace.isOpen_posTimeSet
theorem tensorFun_of_left_fin_zero {q' : ℕ} {P : ∀ m, (PointTuple m → ℂ) → Prop} (a : PointTuple 0 → ℂ)
    (b : PointTuple q' → ℂ) (h : P q' (scalarTensorLeft (a 0) b)) : P (0 + q') (tensorFun a b) := by
  have key (m : ℕ) (hm : m = q') (g : PointTuple m → ℂ)
      (hg : ∀ y : PointTuple q', g (fun i => y (Fin.cast hm i)) = a 0 * b y) : P m g := by
    subst hm; exact (funext fun y => hg y : g = scalarTensorLeft (a 0) b) ▸ h
  refine key _ (Nat.zero_add q') _ fun y => ?_
  show a _ * b _ = _; rw [Subsingleton.elim (leftPart (q := 0) (q' := q') _) 0]
  congr 2; funext j
  simp only [rightPart]; congr 1
  ext; simp
theorem reflectConj_tensorFun_mem_and_le (hD : TestSpaceFacts.Statement) {q q' : ℕ}
    {a : PointTuple q → ℂ} {b : PointTuple q' → ℂ} (ha : IsPositiveTimeTest q a)
    (hb : IsPositiveTimeTest q' b) : tensorFun (reflectConj a) b ∈ flatSchwartzSet (q + q') ∧ ∀ K : ℕ, 0 <
    K → weightedSeminorm K (tensorFun (reflectConj a) b) ≤ weightedSeminorm K a * weightedSeminorm K b := by
  have hs : reflectConj a ∈ schwartzSet q := by
    simpa only [reflectConj_eq_comp] using! comp_mem_schwartzSet ha.1 affineControl_timeReflection
  refine ⟨hD.2.1 q q' _ hs _ hb.1 (vanishesOff_reflectConj ha.2) hb.2, fun K _ => (hD.1 q q' K _ _).trans ?_⟩
  refine mul_le_mul' ?_ le_rfl
  rw [reflectConj_eq_comp]; simpa using weightedSeminorm_comp_le ha.1.1 affineControl_timeReflection K
theorem tensorCombination_eq_sum {n m : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) :
    tensorCombination c f = ∑ ι, c ι • tensorProdComplex (f ι) := funext fun x => by
  simp [tensorCombination, tensorProdComplex, Finset.sum_apply]
theorem tensorFun_reflectConj_tensorCombination {q q' m m' : ℕ} (c : Fin m → ℂ)
    (f : Fin m → Fin q → (Fin 4 → ℝ) → ℝ) (c' : Fin m' → ℂ) (f' : Fin m' → Fin q' → (Fin 4 → ℝ) → ℝ) :
    tensorFun (reflectConj (tensorCombination c f)) (tensorCombination c' f') =
      ∑ p : Fin m × Fin m', (conj (c p.1) * c' p.2) •
        tensorProdComplex (concatTuple (reflectTuple (f p.1)) (f' p.2)) := funext fun z => by
  simp only [← tensorFun_across, tensorCombination_eq_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, tensorFun, reflectConj, map_sum, map_mul, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem isOpen_upperHalfSpace : IsOpen upperHalfSpace := isOpen_lt continuous_const (continuous_apply 3)
theorem tensorProdComplex_mem_flatSchwartzSet {n : ℕ}
    {f : Fin n → (Fin 4 → ℝ) → ℝ} (hf : f ∈ disjointSupportTuples Set.univ n)
    (hs : HasSmoothComponents Set.univ f) : tensorProdComplex f ∈ flatSchwartzSet n := by
  exact (Elementary.subtupleTensorFacts n Set.univ isOpen_univ f hf hs).1
theorem tensorCombination_positiveTimeTest {q m : ℕ} (b : Fin m → ℂ) {f : Fin m → Fin q → (Fin 4 → ℝ) → ℝ}
    (hf : ∀ i, f i ∈ disjointSupportTuples upperHalfSpace q ∧ HasSmoothComponents upperHalfSpace (f i)) :
    IsPositiveTimeTest q (tensorCombination b f) := by
  let W := positiveTimeSubmodule q
  rw [tensorCombination_eq_sum]; refine W.sum_mem fun i _ => W.smul_mem _ ?_
  have h := Elementary.subtupleTensorFacts q upperHalfSpace isOpen_upperHalfSpace (f i) (hf i).1 (hf i).2
  exact ⟨h.1.1, h.2 rfl⟩
def extendByZero (T : (n : ℕ) → flatSchwartzSet n → ℂ) (n : ℕ) (g : PointTuple n → ℂ) : ℂ :=
  if h : g ∈ flatSchwartzSet n then T n ⟨g, h⟩ else 0
section Functionals
variable {σ : SepTuple → ℝ} {T : (n : ℕ) → flatSchwartzSet n → ℂ} {k : ℕ → ℕ} {c : ℕ → ℝ}
theorem extendByZero_of_mem {n : ℕ} {g : PointTuple n → ℂ} (h : g ∈ flatSchwartzSet n) :
    SchwartzPassage.extendByZero T n g = T n ⟨g, h⟩ := dif_pos h
theorem extendByZero_sub (hT : IsBoundedExtensionFamily σ T k c)
    {n : ℕ} {g h : PointTuple n → ℂ} (hg : g ∈ flatSchwartzSet n) (hh : h ∈ flatSchwartzSet n) :
    SchwartzPassage.extendByZero T n (g - h) = SchwartzPassage.extendByZero T n g - SchwartzPassage.extendByZero T n h := by
  have hm : g - h ∈ flatSchwartzSet n := (Elementary.flatSubmodule n).sub_mem hg hh
  rw [extendByZero_of_mem hm, extendByZero_of_mem hg, extendByZero_of_mem hh]
  exact map_sub (hT n).1.toLinearMap ⟨g, hg⟩ ⟨h, hh⟩
theorem norm_extendByZero_le (hT : IsBoundedExtensionFamily σ T k c) {n : ℕ}
    {g : PointTuple n → ℂ} (hg : g ∈ flatSchwartzSet n) {B : ℝ} (hB : 0 ≤ B)
    (h : weightedSeminorm (k n) g ≤ ENNReal.ofReal B) : ‖SchwartzPassage.extendByZero T n g‖ ≤ c n * B := by
  obtain ⟨-, -, hc, hb, -⟩ := hT n
  rw [extendByZero_of_mem hg]; exact DensityTransfer.norm_apply_le_of_bounded hc hB hb ⟨_, hg⟩ h
theorem eq_comp_of_preserves_tensors (hTr : DensityTransfer.Statement)
    (hT : IsBoundedExtensionFamily σ T k c) {n : ℕ} (hn : 0 < n) (ρ : ℂ →+* ℂ) (hinv : Function.Involutive ρ)
    (hnorm : ∀ z : ℂ, ‖ρ z‖ = ‖z‖) (hreal : ∀ r : ℝ, ρ r = r) (A : (PointTuple n → ℂ) → PointTuple n → ℂ)
    (hkeep : ∀ ψ ∈ flatSchwartzSet n, A ψ ∈ flatSchwartzSet n)
    (hlin : ∀ ψ₁ ∈ flatSchwartzSet n, ∀ ψ₂ ∈ flatSchwartzSet n, ∀ a b : ℂ,
      A (a • ψ₁ + b • ψ₂) = ρ a • A ψ₁ + ρ b • A ψ₂)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ψ ∈ flatSchwartzSet n, weightedSeminorm (k n) (A ψ) ≤ ENNReal.ofReal C * weightedSeminorm (k n) ψ)
    (hagree : ∀ X : SepTupleOfCard n, HasSmoothComponents Set.univ X.1 →
      ∃ Y : SepTupleOfCard n, HasSmoothComponents Set.univ Y.1 ∧
        A (tensorProdComplex X.1) = tensorProdComplex Y.1 ∧ σ ⟨n, Y⟩ = σ ⟨n, X⟩)
    (φ : flatSchwartzSet n) : ∃ h : A φ.1 ∈ flatSchwartzSet n, T n ⟨_, h⟩ = ρ (T n φ) := by
  obtain ⟨hlinT, hk, hc, hb, htens⟩ := hT n
  let T₂ : flatSchwartzSet n → ℂ := fun ψ => ρ (T n ⟨A ψ.1, hkeep _ ψ.2⟩)
  have hlin₂ : IsCLinearOnFlat T₂ := fun a b ψ₁ ψ₂ χ hχ => by
    have e := hlinT (ρ a) (ρ b) ⟨_, hkeep _ ψ₁.2⟩ ⟨_, hkeep _ ψ₂.2⟩ ⟨_, hkeep _ χ.2⟩
      (show A χ.1 = ρ a • A ψ₁.1 + ρ b • A ψ₂.1 from (congrArg A hχ).trans (hlin _ ψ₁.2 _ ψ₂.2 a b))
    simp only [T₂, e, map_add, map_mul, hinv a, hinv b]
  have hb₂ : IsBoundedByWeighted (c n * C) (k n) T₂ := fun ψ => by
    unfold T₂; rw [hnorm]
    refine (hb ⟨_, hkeep _ ψ.2⟩).trans ?_; rw [ENNReal.ofReal_mul hc, mul_assoc]
    have h := hbound _ ψ.2; gcongr
  have hag : EqOnSmoothTensors (T n) T₂ := fun X hs h => by
    obtain ⟨Y, hY, e, hσY⟩ := hagree X hs; have hYm : tensorProdComplex Y.1 ∈ flatSchwartzSet n := e ▸ hkeep _ h
    have e₂ : T₂ ⟨_, h⟩ = ρ (T n ⟨_, hYm⟩) := congrArg ρ (congrArg (T n) (Subtype.ext e))
    rw [e₂, htens X hs h, htens Y hY hYm, hσY, hreal]
  have h := hTr n (k n) hn hk (T n) T₂ hlinT hlin₂ ⟨c n, c n * C, hc, mul_nonneg hc hC, hb, hb₂⟩ hag
  exact ⟨hkeep _ φ.2, (hinv (T n ⟨_, hkeep _ φ.2⟩)).symm.trans (congrArg ρ (congrFun h φ).symm)⟩
theorem exists_tensorCombination_close (hD : TestSpaceFacts.Statement) {q : ℕ} {a : PointTuple q → ℂ}
    (ha : IsPositiveTimeTest q a) {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (b : Fin m → ℂ) (f : Fin m →
    Fin q → (Fin 4 → ℝ) → ℝ), (∀ ι, f ι ∈ disjointSupportTuples upperHalfSpace q ∧ HasSmoothComponents upperHalfSpace
    (f ι)) ∧ weightedSeminorm K (a - tensorCombination b f) ≤ ENNReal.ofReal ε := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have e : tensorCombination (fun _ : Fin 1 => a 0) (fun _ i => i.elim0) = a := funext fun x => by
      have h : a x = a 0 := congrArg a (Subsingleton.elim _ _)
      exact h.symm ▸ (by simp [tensorCombination, tensorProd])
    refine ⟨1, fun _ => a 0, fun _ i => i.elim0,
      fun _ => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩, ?_⟩
    rw [e, sub_self]; exact iSup_le fun x => iSup_le fun α => iSup_le fun _ => by simp [multiDeriv]
  · exact (hD.2.2.2 q K hq hK).2 a ha.1 ha.2 ε hε
theorem pairing_tensorCombinations (hT : IsBoundedExtensionFamily σ T k c) {p q m n : ℕ} (a : Fin m → ℂ) (b : Fin n →
    ℂ) {X : Fin m → Fin p → (Fin 4 → ℝ) → ℝ} {Y : Fin n → Fin q → (Fin 4 → ℝ) → ℝ} (hc : ∀ i j, ReflectedProduct
    (X i) (Y j)) : SchwartzPassage.extendByZero T (p + q) (tensorFun (reflectConj (tensorCombination a X))
    (tensorCombination b Y)) = ∑ i, ∑ j, conj (a i) * b j * (σ ⟨p + q, ⟨_, (hc i j).1⟩⟩ : ℂ) := by
  obtain ⟨hs, eval⟩ := flat_sum_eval (Finset.univ : Finset (Fin m × Fin n))
    (fun ij => conj (a ij.1) * b ij.2) (fun ij => tensorProdComplex (concatTuple (reflectTuple (X ij.1)) (Y ij.2)))
    (fun ij => tensorProdComplex_mem_flatSchwartzSet (hc ij.1 ij.2).1 (hc ij.1 ij.2).2)
  rw [tensorFun_reflectConj_tensorCombination, extendByZero_of_mem hs, eval (T (p + q)) (hT (p + q)).1,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg _ ((hT (p + q)).2.2.2.2 ⟨_, (hc i j).1⟩ (hc i j).2
    (tensorProdComplex_mem_flatSchwartzSet (hc i j).1 (hc i j).2))
open Filter Topology in
theorem finite_positive (hD : TestSpaceFacts.Statement) (hT : IsBoundedExtensionFamily σ T k c)
    (hpos : SepTupleReflectionPositive σ) {I : Type} [Fintype I] (d : I → ℕ)
    (φ : ∀ q, PointTuple (d q) → ℂ) (hadm : ∀ q, IsPositiveTimeTest (d q) (φ q)) :
    (∑ q, ∑ q', SchwartzPassage.extendByZero T (d q + d q') (tensorFun (reflectConj (φ q)) (φ q'))).im =
    0 ∧ 0 ≤ (∑ q, ∑ q', SchwartzPassage.extendByZero T (d q + d q') (tensorFun (reflectConj (φ q)) (φ q'))).re := by
  obtain ⟨L, hL⟩ := (Set.finite_range fun p : I × I => k (d p.1 + d p.2)).bddAbove
  let K := L + 1
  have hK : 0 < K := Nat.succ_pos _
  have hkK (i j : I) : k (d i + d j) ≤ K := Nat.le_succ_of_le (hL ⟨(i, j), rfl⟩)
  let A (q : I) := (weightedSeminorm K (φ q)).toReal
  have hA (q : I) : weightedSeminorm K (φ q) ≤ ENNReal.ofReal (A q) := (ENNReal.ofReal_toReal ((hadm q).1.2 K hK).ne).ge
  have hA₀ (q : I) : 0 ≤ A q := ENNReal.toReal_nonneg
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose m b f hf hclose using fun (n : ℕ) (q : I) => exists_tensorCombination_close hD (hadm q) hK (he n)
  let G (n : ℕ) (q : I) := tensorCombination (b n q) (f n q)
  have hG (n) (q : I) : IsPositiveTimeTest (d q) (G n q) := tensorCombination_positiveTimeTest (b n q) (hf n q)
  have hsub (n q) : IsPositiveTimeTest (d q) (φ q - G n q) := (positiveTimeSubmodule _).sub_mem (hadm q) (hG n q)
  have hbound (n q) : weightedSeminorm K (G n q) ≤ ENNReal.ofReal (A q + ε n) := by
    have h := Elementary.weightedSeminorm_linComb_le 1 (-1) (hadm q).1.1 (hsub n q).1.1 K
    have e : Elementary.linComb 1 (φ q) (-1) (φ q - G n q) = G n q := funext fun x => by simp [Elementary.linComb]
    rw [e] at h; simp only [norm_one, norm_neg, ENNReal.ofReal_one, one_mul] at h
    simpa only [ENNReal.ofReal_add (hA₀ q) (he n).le] using! h.trans (add_le_add (hA q) (hclose n q))
  let P (i j : I) (g : ∀ q, PointTuple (d q) → ℂ) :=
    SchwartzPassage.extendByZero T (d i + d j) (tensorFun (reflectConj (g i)) (g j))
  have hlim (i j : I) : Tendsto (fun n => P i j (G n)) atTop (𝓝 (P i j φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    -- Expand the pairing difference in the two errors. Only the second term
    -- uses the norm of an approximant, bounded above by A i + ε n.
    let B (n : ℕ) := ε n * A j + (A i + ε n) * ε n
    have hB : Tendsto B atTop (𝓝 0) := by simpa [B] using (ht.mul_const (A j)).add ((ht.const_add (A i)).mul ht)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => c (d i + d j) * B n) atTop (𝓝 0) from by
        simpa using hB.const_mul (c (d i + d j)))
    obtain ⟨m₁, n₁⟩ := reflectConj_tensorFun_mem_and_le hD (hsub n i) (hadm j)
    obtain ⟨m₂, n₂⟩ := reflectConj_tensorFun_mem_and_le hD (hG n i) (hsub n j)
    have mA := (reflectConj_tensorFun_mem_and_le hD (hadm i) (hadm j)).1
    have mG := (reflectConj_tensorFun_mem_and_le hD (hG n i) (hG n j)).1
    unfold P; rw [norm_sub_rev, ← extendByZero_sub hT mA mG]
    have ha := hA₀ i; have hε := (he n).le
    refine norm_extendByZero_le hT ((Elementary.flatSubmodule _).sub_mem mA mG)
      (by unfold B; positivity) ((Elementary.weightedSeminorm_mono _ (hkK i j)).trans ?_)
    have h := Elementary.weightedSeminorm_linComb_le 1 1 m₁.1.1 m₂.1.1 K
    have e : tensorFun (reflectConj (φ i)) (φ j) - tensorFun (reflectConj (G n i)) (G n j) =
        Elementary.linComb 1 (tensorFun (reflectConj (φ i - G n i)) (φ j))
          1 (tensorFun (reflectConj (G n i)) (φ j - G n j)) := funext fun x => by
      simp only [Elementary.linComb, Pi.sub_apply, tensorFun, reflectConj, map_sub]; ring
    refine e.symm ▸ h.trans ?_; simp only [norm_one, ENNReal.ofReal_one, one_mul]; unfold B
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hε,
      ENNReal.ofReal_mul (add_nonneg ha hε)]
    exact add_le_add ((n₁ K hK).trans (mul_le_mul' (hclose n i) (hA j)))
      ((n₂ K hK).trans (mul_le_mul' (hbound n i) (hclose n j)))
  have hc : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (show IsClosed {z : ℂ | z.im = 0} from isClosed_eq Complex.continuous_im continuous_const).inter
      (show IsClosed {z : ℂ | 0 ≤ z.re} from isClosed_le continuous_const Complex.continuous_re)
  have hall : Tendsto (fun n => ∑ i, ∑ j, P i j (G n)) atTop (𝓝 (∑ i, ∑ j, P i j φ)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hlim i j
  refine hc.mem_of_tendsto hall (Eventually.of_forall fun n => ?_)
  -- Flatten the approximating family into one list of separated tuples.
  have hconc (q q' : I) (ι : Fin (m n q)) (ι' : Fin (m n q')) :=
    reflected_product (hf n q ι).1 (hf n q ι).2 (hf n q' ι').1 (hf n q' ι').2
  have hI := hpos (Σ q, Fin (m n q)) (fun i => b n i.1 i.2) (fun i => ⟨d i.1, f n i.1 i.2, (hf n _ _).1⟩)
    (fun i i' => ⟨_, (hconc i.1 i'.1 i.2 i'.2).1⟩) (fun i => (hf n _ _).2) (fun _ _ => rfl)
  suffices hz : (∑ i, ∑ j, P i j (G n)) =
      ∑ i : (Σ q, Fin (m n q)), ∑ j : (Σ q, Fin (m n q)), conj (b n i.1 i.2) * b n j.1 j.2 *
        (σ ⟨d i.1 + d j.1, ⟨_, (hconc i.1 j.1 i.2 j.2).1⟩⟩ : ℂ) by rwa [hz]
  have hterm (i j : I) := pairing_tensorCombinations hT (b n i) (b n j) (hconc i j)
  simp only [P, G, Fintype.sum_sigma, hterm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
end Functionals
theorem schwingerPropertiesTransfer_holds (hTr : DensityTransfer.Statement) :
    SchwingerPropertiesTransfer := fun σ T k c hT n hn φ => by
  have transfer := eq_comp_of_preserves_tensors hTr hT hn
  have linear := transfer (RingHom.id ℂ) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun r hr => ?_, fun hsym ς => ?_, fun hinv => ?_⟩
  · refine linear (actOnFun r) (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => rfl)
      (motionBound r n (k n)) (by unfold motionBound; positivity) (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · simpa only [actOnFun_eq_comp] using! comp_mem_flatSchwartzSet hψ (affineControl_rigid r)
    · rw [actOnFun_eq_comp]; exact weightedSeminorm_comp_le hψ.1.1 (affineControl_rigid r) _
    · have hm := UpperHalfTensors.actOnTuple_mem_disjointSupportTuples r X.2
      exact ⟨⟨_, hm⟩, fun i => actOnPointFun_mem_smooth r (hs i), rfl, hr X ⟨_, hm⟩ hs rfl⟩
  · refine linear (permuteArgs ς) (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => rfl)
      1 zero_le_one (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · simpa only [permuteArgs_eq_comp] using! comp_mem_flatSchwartzSet hψ (affineControl_perm ς)
    · rw [permuteArgs_eq_comp]; simpa using weightedSeminorm_comp_le hψ.1.1 (affineControl_perm ς) (k n)
    · let Y : SepTupleOfCard n := ⟨fun i => X.1 (ς.symm i),
        fun i => X.2.1 _, fun _ _ hij => X.2.2 fun h => hij (ς.symm.injective h)⟩
      refine ⟨Y, fun i => hs _, ?_, hsym ς.symm X Y hs rfl⟩
      funext x; simp only [permuteArgs, tensorProdComplex, tensorProd, Y]
      rw [← Equiv.prod_comp ς fun j => X.1 (ς.symm j) (x j)]; simp
  · refine transfer conj (fun z => by simp) Complex.norm_conj Complex.conj_ofReal reflectConj
      (fun ψ hψ => ?_) (fun _ _ _ _ _ _ => funext fun x => by simp [reflectConj])
      1 zero_le_one (fun ψ hψ => ?_) (fun X hs => ?_) φ
    · simpa only [reflectConj_eq_comp] using! comp_mem_flatSchwartzSet hψ affineControl_timeReflection
    · rw [reflectConj_eq_comp]; simpa using weightedSeminorm_comp_le hψ.1.1 affineControl_timeReflection (k n)
    · have hm := UpperHalfTensors.actOnTuple_mem_disjointSupportTuples RigidMotion.timeReflection X.2
      exact ⟨⟨_, hm⟩, fun i => actOnPointFun_mem_smooth _ (hs i), reflectConj_tensorProd _, hinv X ⟨_, hm⟩ hs rfl⟩
end YangMills.Construction.TestSpaces.SchwartzPassage

namespace YangMills.Construction.TestSpaces.DensityTransfer
open TestSpaceFacts Filter
variable {n : ℕ}
theorem statement_holds (hFacts : TestSpaceFacts.Statement) : DensityTransfer.Statement := by
  rintro n k hn hk T₁ T₂ h₁ h₂ ⟨c₁, c₂, hc₁, hc₂, hb₁, hb₂⟩ hag; obtain ⟨-, -, -, hDense⟩ := hFacts
  funext φ
  have ht : Tendsto (fun ε => (c₁ + c₂) * ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (show Tendsto id (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) from nhdsWithin_le_nhds).const_mul (c₁ + c₂)
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto ht ?_))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hflat := ((Set.ext_iff.1 (Elementary.flatSchwartzSet_eq n) φ.1).1 φ.2).2
  obtain ⟨m, c, f, hf, hclose⟩ := (hDense n k hn hk).1 φ.1 φ.2.1 hflat ε hε
  rw [SchwartzPassage.tensorCombination_eq_sum] at hclose
  have hm (i) := (Elementary.subtupleTensorFacts n Set.univ isOpen_univ (f i) (hf i).1 (hf i).2).1
  obtain ⟨hFm, eval⟩ := flat_sum_eval Finset.univ c (fun i => tensorProdComplex (f i)) hm
  have hFe : T₁ ⟨_, hFm⟩ = T₂ ⟨_, hFm⟩ := by
    rw [eval T₁ h₁, eval T₂ h₂]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hag ⟨_, (hf i).1⟩ (hf i).2 (hm i))
  have hd := (Elementary.flatSubmodule n).sub_mem φ.2 hFm
  have diff {T : flatSchwartzSet n → ℂ} (hT : IsCLinearOnFlat T) :
      T ⟨_, hd⟩ = T φ - T ⟨_, hFm⟩ := by
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using
      hT 1 (-1) φ ⟨_, hFm⟩ ⟨_, hd⟩ (by simp [sub_eq_add_neg])
  have b₁ := norm_apply_le_of_bounded hc₁ hε.le hb₁ ⟨_, hd⟩ hclose
  have b₂ := norm_apply_le_of_bounded hc₂ hε.le hb₂ ⟨_, hd⟩ hclose
  rw [← sub_sub_sub_cancel_right (T₁ φ) (T₂ φ) (T₁ ⟨_, hFm⟩), ← diff h₁, hFe, ← diff h₂, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add b₁ b₂)
end YangMills.Construction.TestSpaces.DensityTransfer
