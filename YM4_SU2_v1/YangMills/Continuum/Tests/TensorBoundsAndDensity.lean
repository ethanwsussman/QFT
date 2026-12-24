import YangMills.Continuum.Tests.PositiveTimeTests
noncomputable section
open scoped ENNReal
open MeasureTheory

namespace YangMills.Construction.TestSpaces
variable {n q q' : ℕ}
def leftPart (z : PointTuple (q + q')) : PointTuple q := fun i => z (Fin.castAdd q' i)
def rightPart (z : PointTuple (q + q')) : PointTuple q' := fun j => z (Fin.natAdd q j)
def tensorFun (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ) : PointTuple (q + q') → ℂ :=
  fun z => φ (leftPart z) * ψ (rightPart z)
def scalarTensorLeft (c : ℂ) (ψ : PointTuple q' → ℂ) : PointTuple q' → ℂ := fun y => c * ψ y
theorem tupleNorm_of_fin_zero (e : PointTuple 0) : tupleNorm e = 0 := by simp [tupleNorm]
def weightIntegral (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ u : Fin 4 → ℝ, ENNReal.ofReal ((1 + TorusMetric.euclidNormVec u ^ 2) ^ (-(k : ℝ) / 2))
end YangMills.Construction.TestSpaces

namespace YangMills.Construction.TestSpaces
namespace Elementary
variable {n : ℕ}
theorem weightedTerm_le_seminorm (k : ℕ) (φ : PointTuple n → ℂ) (x : PointTuple n) (α : MultiIdx4 n)
    (hα : idxOrder α ≤ k) : ENNReal.ofReal ((1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) * ‖multiDeriv α φ x‖) ≤
    weightedSeminorm k φ := le_iSup_of_le x (le_iSup_of_le α (le_iSup_of_le hα le_rfl))
def linComb (a : ℂ) (φ : PointTuple n → ℂ) (b : ℂ) (ψ : PointTuple n → ℂ) : PointTuple n → ℂ :=
  fun x => a * φ x + b * ψ x
def setPower (O : Set (Fin 4 → ℝ)) : Set (PointTuple n) := Set.pi Set.univ fun _ => O
def tensorProdComplex (f : Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ := fun x => ((tensorProd f x : ℝ) : ℂ)
theorem disjoint_append {A B : Type*} (s : A → Set B) {m : ℕ} {f : Fin n → A} {g : Fin m → A}
    (hf : Pairwise fun i j => Disjoint (s (f i)) (s (f j)))
    (hg : Pairwise fun i j => Disjoint (s (g i)) (s (g j))) (hd : ∀ i j, Disjoint (s (f i)) (s (g j))) :
    Pairwise fun i j => Disjoint (s (Fin.append f g i)) (s (Fin.append f g j)) := fun i j hij => by
  induction i using Fin.addCases <;> induction j using Fin.addCases
  all_goals simp only [Fin.append_left, Fin.append_right]
  · exact hf fun h => hij (congrArg _ h)
  · exact hd _ _
  · exact (hd _ _).symm
  · exact hg fun h => hij (congrArg _ h)
end Elementary

open MeasureTheory Set
namespace TestSpaceFacts
def TensorProductBound : Prop := ∀ q q' k : ℕ, ∀ (φ : PointTuple q → ℂ) (ψ : PointTuple q' → ℂ),
    weightedSeminorm k (tensorFun φ ψ) ≤ weightedSeminorm k φ * weightedSeminorm k ψ
def FlatTensorProduct : Prop := ∀ q q' : ℕ, ∀ φ ∈ schwartzSet q, ∀ ψ ∈ schwartzSet q',
    VanishesToInfiniteOrderOff φ (negativeTimeLocus q) → VanishesToInfiniteOrderOff ψ (positiveTimeLocus q') →
    tensorFun φ ψ ∈ flatSchwartzSet (q + q')
def SingleIntegralBound : Prop := ∀ k : ℕ, 4 < k → ∀ φ : flatSchwartzSet 1, Integrable (fun u : Fin 4 → ℝ => φ.1
    (fun _ => u)) ∧ ‖∫ u : Fin 4 → ℝ, φ.1 (fun _ => u)‖ ≤ (weightIntegral k).toReal * (weightedSeminorm k φ.1).toReal
def tensorCombination {n m : ℕ} (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) : PointTuple n → ℂ :=
  fun x => ∑ ι, c ι * ((tensorProd (f ι) x : ℝ) : ℂ)
def IsNearTensorCombination {n : ℕ} (O : Set (Fin 4 → ℝ)) (k : ℕ) (φ : PointTuple n → ℂ) (ε : ℝ) {m : ℕ}
    (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ) : Prop := (∀ ι, f ι ∈ disjointSupportTuples O n ∧
    HasSmoothComponents O (f ι)) ∧ weightedSeminorm k (φ - tensorCombination c f) ≤ ENNReal.ofReal ε
def TensorDenseAt {n : ℕ} (V : Set (PointTuple n)) (O : Set (Fin 4 → ℝ)) (k : ℕ) : Prop :=
  ∀ φ ∈ schwartzSet n, VanishesToInfiniteOrderOff φ V → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ), IsNearTensorCombination O k φ ε c f
def TensorDensity : Prop := ∀ n k : ℕ, 0 < n → 0 < k →
    TensorDenseAt (distinctLocus n) univ k ∧ TensorDenseAt (positiveTimeLocus n) upperHalfSpace k
def Statement : Prop := TensorProductBound ∧ FlatTensorProduct ∧ SingleIntegralBound ∧ TensorDensity
end TestSpaceFacts

def ApproxByTensorSums {n : ℕ} (V : Set (PointTuple n)) (O : Set (Fin 4 → ℝ)) (k : ℕ) : Prop :=
  ∀ φ ∈ (smoothCompactSupp V : Set (PointTuple n → ℂ)), ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (c : Fin m → ℂ) (f : Fin m → Fin n → (Fin 4 → ℝ) → ℝ), TestSpaceFacts.IsNearTensorCombination O k φ ε c f
end YangMills.Construction.TestSpaces
