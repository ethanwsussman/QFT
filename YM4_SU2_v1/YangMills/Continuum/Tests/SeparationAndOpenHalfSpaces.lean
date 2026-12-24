import YangMills.Continuum.Geometry.TimeSlicesAndOpenSets
noncomputable section

namespace YangMills.Construction.TestSpaces
open scoped ContDiff ENNReal
abbrev PointTuple (n : ℕ) : Type := Fin n → Fin 4 → ℝ
variable {n : ℕ}
def tupleNorm (x : PointTuple n) : ℝ := Real.sqrt (∑ i, ∑ μ, x i μ ^ 2)
theorem tupleNorm_sq (x : PointTuple n) :
    tupleNorm x ^ 2 = ∑ i, TorusMetric.euclidNormVec (x i) ^ 2 := by apply ConfigSpace.euclidNorm_sq_eq_sum_sq
def timeCoord (x : PointTuple n) (i : Fin n) : ℝ := x i 3
def timeReflect (u : Fin 4 → ℝ) : Fin 4 → ℝ := ![u 0, u 1, u 2, -u 3]
def timeReflectTuple (x : PointTuple n) : PointTuple n := fun i => timeReflect (x i)
abbrev MultiIdx4 (n : ℕ) : Type := Fin n → Fin 4 → ℕ
def idxOrder (α : MultiIdx4 n) : ℕ := ∑ i, ∑ μ, α i μ
section Derivatives
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def coordDeriv (i : Fin n) (μ : Fin 4) (g : PointTuple n → F) : PointTuple n → F :=
  fun x => lineDeriv ℝ g x (Pi.single i (Pi.single μ 1))
def multiDeriv (α : MultiIdx4 n) (g : PointTuple n → F) : PointTuple n → F :=
  (List.finRange n).foldr (fun i h => (List.finRange 4).foldr (fun μ h' => (coordDeriv i μ)^[α i μ] h') h) g
def derivSupNorm (p : ℕ) (φ : PointTuple n → F) : ℝ≥0∞ :=
  ⨆ (x : PointTuple n) (α : MultiIdx4 n) (_ : idxOrder α ≤ p), ENNReal.ofReal ‖multiDeriv α φ x‖
def weightedSeminorm (k : ℕ) (φ : PointTuple n → F) : ℝ≥0∞ := ⨆ (x : PointTuple n) (α : MultiIdx4 n)
    (_ : idxOrder α ≤ k), ENNReal.ofReal ((1 + tupleNorm x ^ 2) ^ ((k : ℝ) / 2) * ‖multiDeriv α φ x‖)
end Derivatives
section CompactSupport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def smoothCompactSupp (U : Set E) : Set (E → F) := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
def c1CompactSupp (U : Set E) : Set (E → F) := {φ | ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}
end CompactSupport
def schwartzSet (n : ℕ) : Set (PointTuple n → ℂ) :=
  {φ | ContDiff ℝ ∞ φ ∧ ∀ k : ℕ, 0 < k → weightedSeminorm k φ < ⊤}
def diagonalLocus (n : ℕ) : Set (PointTuple n) := (TestFunctions.injectiveTuples (Fin 4 → ℝ) n)ᶜ
theorem mem_diagonalLocus_iff (x : PointTuple n) : x ∈ diagonalLocus n ↔ ∃ i i', i < i' ∧ x i = x i' := by
  change x ∈ (ConfigSpace.distinctArgs n)ᶜ ↔ _; rw [ConfigSpace.compl_distinctArgs]
  simp only [ConfigSpace.diagonalSet, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
def flatSchwartzSet (n : ℕ) : Set (PointTuple n → ℂ) :=
  {φ | φ ∈ schwartzSet n ∧ ∀ (α : MultiIdx4 n), ∀ x ∈ diagonalLocus n, multiDeriv α φ x = 0}
def disjointSupportTuples (O : Set (Fin 4 → ℝ)) (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) :=
  {f | (∀ i, f i ∈ c1CompactSupp O) ∧ Pairwise fun i i' => Disjoint (tsupport (f i)) (tsupport (f i'))}
def HasSmoothComponents (O : Set (Fin 4 → ℝ)) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Prop := ∀ i, f i ∈ smoothCompactSupp O
def tensorProd {R : Type*} [CommMonoid R] (f : Fin n → (Fin 4 → ℝ) → R) : PointTuple n → R := fun x => ∏ i, f i (x i)
end YangMills.Construction.TestSpaces

namespace YangMills.Construction.TestSpaces
open scoped ContDiff
def upperHalfSpace : Set (Fin 4 → ℝ) := {u | u 3 > 0}
def distinctLocus (n : ℕ) : Set (PointTuple n) := TestFunctions.injectiveTuples (Fin 4 → ℝ) n
def positiveTimeLocus (n : ℕ) : Set (PointTuple n) :=
  {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, timeCoord x i > 0}
def negativeTimeLocus (n : ℕ) : Set (PointTuple n) :=
  {x | x ∈ TestFunctions.injectiveTuples (Fin 4 → ℝ) n ∧ ∀ i, -timeCoord x i > 0}
section InfiniteOrderVanishing
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
def VanishesToInfiniteOrderAt (f : PointTuple n → F) (x : PointTuple n) : Prop :=
  ContDiff ℝ ∞ f ∧ f x = 0 ∧ ∀ α : MultiIdx4 n, multiDeriv α f x = 0
def VanishesToInfiniteOrderOff (f : PointTuple n → F) (U : Set (PointTuple n)) : Prop :=
  ContDiff ℝ ∞ f ∧ IsOpen U ∧ ∀ x ∈ Uᶜ, VanishesToInfiniteOrderAt f x
end InfiniteOrderVanishing
end YangMills.Construction.TestSpaces

namespace YangMills.Construction.SmoothSepR4
open Set YangMills.Construction.TestSpaces
open scoped ENNReal
variable {n : ℕ}
abbrev sepR4 (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) := disjointSupportTuples univ n
def smoothSepR4 (n : ℕ) : Set (Fin n → (Fin 4 → ℝ) → ℝ) := {f | f ∈ sepR4 n ∧ HasSmoothComponents univ f}
def sepDist (f : Fin n → (Fin 4 → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨅ i, ⨅ i', ⨅ _ : i ≠ i', TestFunctions.setDistR4 (tsupport (f i)) (tsupport (f i'))
def SupportedInBalls (R : ℝ) (f : Fin n → (Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ i, ∃ y, tsupport (f i) ⊆ TestFunctions.closedBallR4 y R
end YangMills.Construction.SmoothSepR4
