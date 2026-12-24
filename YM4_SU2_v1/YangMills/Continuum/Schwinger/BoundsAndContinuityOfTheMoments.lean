import YangMills.Continuum.Schwinger.ReconstructionOfCentredFunctionals
open Filter Topology
noncomputable section
namespace YangMills.Construction.EuclideanFunctionals.Moments
def momentAt (S : ConnFamily) {n : ℕ} (h : Fin n → R4 → ℂ) : ℂ := centeredFnFree S (complexTuple h)
/-- Take magnitudes before multiplying block bounds so the majorant is manifestly nonnegative. -/
def partitionConst (C : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (d R : ℝ) : ℝ :=
  ∑ π ∈ SetPartition.nonSingletonPartitions n, ∏ J ∈ π.parts, |C J.card d R|
def EntriesSupportedIn {n : ℕ} (A : Fin n → Set R4) (h : Fin n → R4 → ℂ) : Prop := ∀ l, h l ∈ C1c ℂ ∧ supp (h l) ⊆ A l
def MomentContinuous (S : ConnFamily) {n : ℕ} (A : Fin n → Set R4) (h : Fin n → R4 → ℂ) : Prop :=
  ∀ g : ℕ → Fin n → R4 → ℂ, (∀ j, 1 ≤ j → EntriesSupportedIn A (g j)) → (∀ l, TendstoC1 (fun j => g j l) (h l)) →
      Tendsto (fun j => momentAt S (g j)) atTop (𝓝 (momentAt S h))
def MomentBoundsTheorem : Prop := ∀ (c : SharpScale) (S : ConnFamily), EuclidFunctionalWithRecon c S → ∀ n : ℕ, 1 ≤ n →
    ∀ A : Fin n → Set R4, (∀ i, IsCompact (A i)) → (Pairwise fun i j => Disjoint (A i) (A j)) →
      ∀ h : Fin n → R4 → ℂ, EntriesSupportedIn A h → MomentContinuous S A h
end YangMills.Construction.EuclideanFunctionals.Moments
