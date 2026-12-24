import YangMills.Continuum.Symmetry.PlaneDataAndRealTuples
import YangMills.Continuum.Schwinger.BoundsAndContinuityOfTheMoments
import YangMills.Continuum.Schwinger.MotionsAndConcatenation
import YangMills.Continuum.Schwinger.OperatorSeries
open Filter Topology MeasureTheory
open scoped ComplexConjugate Pointwise
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.InsertionForm
def ofRealFn (f : R4 → ℝ) : R4 → ℂ := fun x => (f x : ℂ)
def entryFn (X Y : FnList) (h : R4 → ℂ) :=
  Fin.append (Fin.append (complexify (X.map timeFlip.actFn)) (fun _ : Fin 1 => h)) (complexify Y)
def termMoment (S : ConnFamily) (X Y : FnList) (h : R4 → ℂ) : ℂ := Moments.momentAt S (entryFn X Y h)
def IsSlabInsert (c : ℝ) (h : R4 → ℂ) : Prop := h ∈ C1c ℂ ∧ supp h ⊆ timeSlab c
def LinearInInsert (S : ConnFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ (a b : ℂ) (h h' : R4 → ℂ), IsSlabInsert c h →
    IsSlabInsert c h' → insertion S F (a • h + b • h') A = a * insertion S F h A + b * insertion S F h' A
def TranslationCovariance (S : ConnFamily) (c : ℝ) (F A : FreeSep) : Prop :=
  ∀ (x : R4) (c' : ℝ), c' ≤ c - |x 3| → MotionMulRules.shiftFree (-timeFlip x) F ∈ finCombIn (upperOpenHalf c') ∧
    MotionMulRules.shiftFree (-x) A ∈ finCombIn (upperOpenHalf c') ∧ ∀ k, insertion S F (MotionMulRules.shiftFn x k) A =
      insertion S (MotionMulRules.shiftFree (-timeFlip x) F) k (MotionMulRules.shiftFree (-x) A)
def ContinuousUnderC1 (S : ConnFamily) (c : ℝ) (F A : FreeSep) : Prop := ∀ Q : Set R4, IsCompact Q → Q ⊆ timeSlab c →
    ∀ (hs : ℕ → R4 → ℂ) (h : R4 → ℂ), (∀ j, 1 ≤ j → hs j ∈ C1c ℂ ∧ supp (hs j) ⊆ Q) →
      h ∈ C1c ℂ → supp h ⊆ Q → TendstoC1 hs h → Tendsto (fun j => insertion S F (hs j) A) atTop (𝓝 (insertion S F h A))
def SmearingFormula (S : ConnFamily) (c : ℝ) (F A : FreeSep) : Prop :=
  ∀ φ k : R4 → ℂ, Continuous φ → HasCompactSupport φ → k ∈ C1c ℂ → supp φ + supp k ⊆ timeSlab c →
    conv φ k ∈ C1c ℂ ∧ supp (conv φ k) ⊆ supp φ + supp k ∧
    Integrable (fun x => φ x * insertion S F (MotionMulRules.shiftFn x k) A) ∧
    insertion S F (conv φ k) A = ∫ x, φ x * insertion S F (MotionMulRules.shiftFn x k) A
def InsertionFormTheorem : Prop := ∀ (M : SharpScale) (S : ConnFamily) (_ : EuclidFunctionalWithRecon M S)
    (c : ℝ), 0 < c → ∀ F ∈ finCombIn (upperOpenHalf c), ∀ A ∈ finCombIn (upperOpenHalf c),
    TranslationCovariance S c F A ∧ ContinuousUnderC1 S c F A ∧ SmearingFormula S c F A
end YangMills.Construction.EuclideanFunctionals.InsertionForm
