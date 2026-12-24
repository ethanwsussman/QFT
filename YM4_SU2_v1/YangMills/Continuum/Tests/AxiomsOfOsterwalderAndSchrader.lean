import YangMills.Continuum.Tests.EuclideanMotionsAndOperationsOnFunctionsAndTuples
import YangMills.Continuum.Tests.TensorBoundsAndDensity
noncomputable section
open Filter Topology
open ComplexConjugate
open scoped ComplexConjugate

namespace YangMills.Construction.ConfigSpace
def zeroOfDegree (n : ℕ) : Config n → ℂ := 0
abbrev PosTimeSeq : Type := (q : ℕ) → flatOffPosTimeAt q
def PosTimeSeq.IsFinitelySupported (Φ : PosTimeSeq) : Prop :=
  {q | (Φ q).1 ≠ zeroOfDegree q}.Finite

/-- A distribution in each degree, including degree zero on the empty configuration. -/
abbrev FlatSequence : Type := (n : ℕ) → TestSpaces.flatSchwartzSet n → ℂ

def IsEuclidInvariant (S : FlatSequence) : Prop := ∀ (m : ℕ) (φ : TestSpaces.flatSchwartzSet (m+1))
    (r : Motions.RigidMotion), ∃ h, S (m+1) ⟨Motions.actOnFun r φ.1, h⟩ = S (m+1) φ
def IsPermSymmetric (S : FlatSequence) : Prop := ∀ (m : ℕ) (φ : TestSpaces.flatSchwartzSet (m+1))
    (ς : Equiv.Perm (Fin (m+1))), ∃ h, S (m+1) ⟨Motions.permuteArgs ς φ.1, h⟩ = S (m+1) φ
open Classical in
def FlatSequence.evalAt (S : FlatSequence) {n : ℕ} (f : Config n → ℂ) : ℂ :=
  if h : f ∈ TestSpaces.flatSchwartzSet n then S n ⟨f, h⟩ else 0
theorem FlatSequence.evalAt_of_mem (S : FlatSequence) {n : ℕ}
    {f : Config n → ℂ} (h : f ∈ TestSpaces.flatSchwartzSet n) : S.evalAt f = S n ⟨f, h⟩ := dif_pos h
def FlatSequence.reflectionPairing (S : FlatSequence) (φ ψ : (q : ℕ) → Config q → ℂ) : ℂ :=
  ∑ᶠ p : ℕ × ℕ, S.evalAt (TestSpaces.tensorFun (Motions.reflectConj (φ p.1)) (ψ p.2))
def IsOSPositive (S : FlatSequence) : Prop := ∀ Φ : PosTimeSeq, PosTimeSeq.IsFinitelySupported Φ →
    (S.reflectionPairing (fun q => (Φ q).1) fun q => (Φ q).1).im = 0 ∧
      0 ≤ (S.reflectionPairing (fun q => (Φ q).1) fun q => (Φ q).1).re
def HasClusterProperty (S : FlatSequence) : Prop := ∀ Φ Ψ : PosTimeSeq, PosTimeSeq.IsFinitelySupported Φ →
    PosTimeSeq.IsFinitelySupported Ψ → ∀ v ∈ zeroTimeHyperplane, v ≠ 0 → Tendsto
    (fun t : ℝ => S.reflectionPairing (fun q => (Φ q).1) fun q => shiftAct (t • v) (Ψ q).1) atTop
    (𝓝 ((∑ᶠ q : ℕ, S.evalAt (Motions.reflectConj (Φ q).1)) * ∑ᶠ q : ℕ, S.evalAt (Ψ q).1))

def IsReflectionReal (S : FlatSequence) : Prop := ∀ (k : ℕ) (φ : TestSpaces.flatSchwartzSet (k+1)),
    ∃ h, S (k+1) ⟨Motions.reflectConj φ.1, h⟩ = conj (S (k+1) φ)
end YangMills.Construction.ConfigSpace

namespace YangMills.Construction.ConditionDomains
open ConfigSpace
theorem flipConj_zeroOfDegree {n : ℕ} : Motions.reflectConj (zeroOfDegree n) = zeroOfDegree n := funext fun x => by
  simp [Motions.reflectConj, zeroOfDegree]
theorem shiftAct_zeroOfDegree (w : Fin 4 → ℝ) {n : ℕ} : shiftAct w (zeroOfDegree n) = zeroOfDegree n := rfl
theorem tensorFn_zero_left {q q' : ℕ} (ψ : Config q' → ℂ) :
    TestSpaces.tensorFun (zeroOfDegree q) ψ = zeroOfDegree (q + q') := funext fun x => zero_mul _
theorem tensorFn_zero_right {q q' : ℕ} (χ : Config q → ℂ) :
    TestSpaces.tensorFun χ (zeroOfDegree q') = zeroOfDegree (q + q') := funext fun x => mul_zero _
end YangMills.Construction.ConditionDomains
