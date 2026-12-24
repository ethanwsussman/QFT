import YangMills.Gibbs.Tests.FormsOfTheSeparatedTuplesOfFourSpaceTheirSpanAndFunctionals
import YangMills.Continuum.Tests.TensorBoundsAndDensity
import YangMills.Continuum.Schwinger.TuplesIsometriesFreeSpaceAndMirrorOfFourSpace
noncomputable section
open Filter
open YangMills.Construction.ReflectionPositivity.AxisMirror

namespace YangMills.Construction.EuclideanFunctionals
def spatialProj : R4 →ₗ[ℝ] Fin 3 → ℝ := LinearMap.funLeft ℝ ℝ Fin.castSucc
theorem spatialProj_timeFlip (x : R4) : spatialProj (timeFlip x) = spatialProj x ∧ timeFlip x 3 = -x 3 := by
  constructor
  · funext i
    fin_cases i <;> simp [spatialProj, LinearMap.funLeft, timeFlip_apply, PeriodicLattice.coordVec]
  · rw [timeFlip_apply]; simp [PeriodicLattice.coordVec]; ring
abbrev finCombIn := SeparatedTuples.spanIn
theorem toFree_mem_finCombIn {O : Set R4} {X : FnList} (hX : X ∈ sepIn O) : toFree X ∈ finCombIn O :=
  Submodule.subset_span ⟨⟨⟨X, hX.1⟩, hX.2⟩, (toFree_of_mem hX.1).symm⟩
theorem mem_finCombIn_iff {U : Set R4} {F : FreeSep} : F ∈ finCombIn U ↔ ∀ X ∈ F.support, X.1 ∈ sepIn U := by
  rw [R4TupleForms.mem_spanIn_iff]; exact ⟨fun h X hX => ⟨X.2, h X hX⟩, fun h X hX => (h X hX).2⟩
def freeMul3 (F A A' : FreeSep) : FreeSep := freeMul (freeMul F A) A'
def reOrImPart (ε : Fin 2) (h : R4 → ℂ) : R4 → ℝ :=
  if ε = 0 then fun x => (h x).re else fun x => (h x).im
def IsRealValued (h : R4 → ℂ) : Prop := ∀ x, (h x).im = 0
structure ComplexComponents {n : ℕ} (h : Fin n → R4 → ℂ) : Prop where
  one_le : 1 ≤ n
  mem : ∀ l, h l ∈ C1c ℂ
  disjoint : Pairwise fun k l => Disjoint (supp (h k)) (supp (h l))
open Classical in
def admissibleSigns {n : ℕ} (h : Fin n → R4 → ℂ) : Finset (Fin n → Fin 2) :=
  Finset.univ.filter fun ε => ∀ l, IsRealValued (h l) → ε l = 0
def reImList {n : ℕ} (g : Fin n → R4 → ℂ) (ε : Fin n → Fin 2) : FnList := List.ofFn fun l => reOrImPart (ε l) (g l)
def complexTuple {n : ℕ} (g : Fin n → R4 → ℂ) : FreeSep :=
  ∑ ε ∈ admissibleSigns g, (Complex.I ^ ∑ l, (ε l : ℕ)) • toFree (reImList g ε)
/-- For a real tuple the only admissible choice is the all-real term. -/
theorem complexTuple_of_real {n : ℕ} (g : Fin n → R4 → ℂ) (hr : ∀ l, IsRealValued (g l)) :
    complexTuple g = toFree (List.ofFn fun l x => (g l x).re) := by
  classical
  suffices hem : admissibleSigns g = {0} by simp [complexTuple, hem, reImList, reOrImPart]
  ext ε; simp only [admissibleSigns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h => funext fun l => h l (hr l), by rintro rfl l _; rfl⟩
def flipConj (F : FreeSep) : FreeSep := timeFlip.actFree (freeConj F)
def TendstoC1 (hs : ℕ → R4 → ℂ) (h : R4 → ℂ) : Prop := TendstoUniformly hs h atTop ∧ ∀ μ : Fin 4,
    TendstoUniformly (fun j x => fderiv ℝ (hs j) x (Pi.single μ 1)) (fun x => fderiv ℝ h x (Pi.single μ 1)) atTop

section Properties
variable (S : ConnFamily)
def centeredAt (X : FnList) : ℝ := Ambient.evalOrZero (centeredFn S) X
def CenteredSymmetric : Prop := ∀ (n : ℕ) (f : Fin n → R4 → ℝ), List.ofFn f ∈ sepAll →
    ∀ π : Equiv.Perm (Fin n), centeredAt S (List.ofFn (f ∘ π)) = centeredAt S (List.ofFn f)
def osForm (F G : FreeSep) : ℂ := centeredFnFree S (freeMul (timeFlip.actFree (freeConj F)) G)
def HasClusterBounds (c : SharpScale) (C : ℕ → ℝ → ℝ → ℝ) : Prop := ∀ (n : ℕ) (hn : 2 ≤ n) (R d : ℝ), 0 < R → 0 < d →
    ∀ (f : Fin n → R4 → ℝ) (hf : List.ofFn f ∈ sepN n), (∀ i, ∃ x, supp (f i) ⊆ TestFunctions.closedBallR4 x R) →
      (Pairwise fun i j =>
        ENNReal.ofReal d ≤ TestFunctions.setDistR4 (supp (f i)) (supp (f j))) →
      |S.fn n hn ⟨List.ofFn f, hf⟩| ≤ C n d R * ∏ i, c.sharpNorm (f i)
end Properties
end YangMills.Construction.EuclideanFunctionals

namespace YangMills.Construction.EuclideanFunctionals.TensorComponents
def IsComplexMultilinear (S : ConnFamily) : Prop := ∀ (n : ℕ) (i : Fin n) (b b' : ℂ) (h : Fin n → R4 → ℂ)
    (g : R4 → ℂ), ComplexComponents h → ComplexComponents (Function.update h i g) → (Pairwise fun k l => Disjoint
    (supp (Function.update h i (b • h i + b' • g) k)) (supp (Function.update h i (b • h i + b' • g) l))) ∧
    centeredFnFree S (complexTuple (Function.update h i (b • h i + b' • g))) =
    b * centeredFnFree S (complexTuple h) + b' * centeredFnFree S (complexTuple (Function.update h i g))
def ExpandsOverReImParts (S : ConnFamily) : Prop := ∀ (n : ℕ) (h : Fin n → R4 → ℂ), ComplexComponents h →
    centeredFnFree S (complexTuple h) = ∑ ε : Fin n → Fin 2, (Complex.I ^ ∑ l, (ε l : ℕ)) *
        centeredFnFree S (toFree (List.ofFn fun l => reOrImPart (ε l) (h l)))
def MomentMultilinearity : Prop := ∀ S : ConnFamily, IsComplexMultilinear S ∧ ExpandsOverReImParts S
end YangMills.Construction.EuclideanFunctionals.TensorComponents
