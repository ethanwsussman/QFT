import YangMills.Minimizers.Chains.HomotopyFormula
open scoped Quaternion
noncomputable section
namespace YangMills.Construction.ShellFilling
open BlockAverages LatticeFractionalIntegration
def IsWithinSupDist (o : Fin 4 → ℝ) (r : ℝ) (x : LatticeFractionalIntegration.Lattice4) : Prop :=
  ∀ i, |(x i : ℝ) - o i| ≤ r
def IsBeyondSupDist (o : Fin 4 → ℝ) (r : ℝ) (x : LatticeFractionalIntegration.Lattice4) : Prop :=
  ∃ i, r ≤ |(x i : ℝ) - o i|
def plaquetteDefect (P : Finset LatticeFractionalIntegration.Lattice4)
    (X : LatticeFractionalIntegration.Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) : ℝ :=
  ∑ p ∈ orientedPlaquettesOf P, ‖((latticePlaquette X p.1 p.2.1 p.2.2 : BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 2
def shellFillingStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (l : ℝ) (D Sh : Finset LatticeFractionalIntegration.Lattice4)
    (X : LatticeFractionalIntegration.Lattice4 → Fin 4 → BlockAverages.UnitQuaternion) (ε : ℝ),
    100 ≤ l → (∀ x, x ∈ D ↔ IsWithinSupDist 0 (1.95 * l) x) → (∀ x, x ∈ Sh ↔ x ∈ D ∧ IsBeyondSupDist 0 l x) →
    0 ≤ ε → ε ^ 2 ≤ c → plaquetteDefect Sh X ≤ ε ^ 2 →
    ∃ X' : LatticeFractionalIntegration.Lattice4 → Fin 4 → BlockAverages.UnitQuaternion,
      (∀ x, IsBeyondSupDist 0 (1.9 * l) x → X' x = X x) ∧ plaquetteDefect D X' ≤ C * ε ^ 2
end YangMills.Construction.ShellFilling

namespace YangMills.Construction.ShellOrthant
open BlockAverages LatticeFractionalIntegration
/-- An axis in `s` has both sides glued. Each other axis still has just
the positive side, including half a shell radius of overlap. -/
def orthantLower (l : ℝ) (s : Finset (Fin 4)) (i : Fin 4) : ℝ :=
  if i ∈ s then -(1.9 * l) else -(l / 2)
def IsInShellOrthant (l : ℝ) (s : Finset (Fin 4)) (x : Lattice4) : Prop :=
  (∀ k, orthantLower l s k ≤ x k ∧ (x k : ℝ) ≤ 1.9 * l) ∧ ∃ k, 1.1 * l ≤ |(x k : ℝ)|
def HasQuarticGaugeOn (c K : ℝ) (P : Finset LatticeFractionalIntegration.Lattice4) : Prop :=
  ∀ (X : LatticeFractionalIntegration.Lattice4 → Fin 4 → UnitQuaternion) (ε : ℝ), 0 ≤ ε → ε ≤ c →
    ShellFilling.plaquetteDefect P X ≤ ε ^ 2 → ∃ γ : LatticeFractionalIntegration.Lattice4 → UnitQuaternion,
      ∑ b ∈ bondsOf P, ‖((latticeGaugeTransform γ X b.1 b.2 : UnitQuaternion) : ℍ[ℝ]) - 1‖ ^ 4 ≤ (K * ε) ^ 4
end YangMills.Construction.ShellOrthant
end

namespace YangMills.Construction.ShellOrthant
def ShellQuarticGauge : Prop := ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (l : ℝ) (P : Finset LatticeFractionalIntegration.Lattice4),
    100 ≤ l → (∀ x, x ∈ P ↔ IsInShellOrthant l Finset.univ x) → HasQuarticGaugeOn c K P

def orthantGaugeGluingStatement : Prop := ∀ c K : ℝ, 0 < c → 0 < K → ∃ c' K' : ℝ, 0 < c' ∧ 0 < K' ∧
    ∀ (l : ℝ) (s : Finset (Fin 4)) (i : Fin 4) (P : Finset LatticeFractionalIntegration.Lattice4),
      100 ≤ l → (∀ x, x ∈ P ↔ IsInShellOrthant l s x) → HasQuarticGaugeOn c K (P.filter fun x => -(l / 2) ≤ (x i : ℝ)) →
      HasQuarticGaugeOn c K (P.filter fun x => (x i : ℝ) ≤ l / 2) → HasQuarticGaugeOn c' K' P
end YangMills.Construction.ShellOrthant

namespace YangMills.Construction.ShellSlices
open LatticeFractionalIntegration ShellOrthant
def shellSliceOscillationStatement : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (l : ℝ) (σ : Finset (Fin 4)) (i : Fin 4) (τ : ℤ)
    (Y : Finset Lattice4) (f : Lattice4 → ℍ[ℝ]) (w : Lattice4 → ℝ) (E : ℝ),
    100 ≤ l → |(τ : ℝ)| ≤ l / 2 → (∀ x, x ∈ Y ↔ IsInShellOrthant l σ x ∧ x i = τ) → 0 ≤ E → (∀ x, 0 ≤ w x) →
    (∀ x ∈ Y, ∀ j, x + basisVector j ∈ Y → ‖f (x + basisVector j) - f x‖ ≤ w x) → ∑ x ∈ Y, w x ^ 4 ≤ E ^ 4 →
    ∀ x ∈ Y, ∀ y ∈ Y, ‖f x - f y‖ ^ 4 ≤ C * l * E ^ 4
end YangMills.Construction.ShellSlices

namespace YangMills.Construction.FlatBoxes
open LatticeFractionalIntegration
noncomputable def boxBetween (lo hi : LatticeFractionalIntegration.Lattice4) : Finset LatticeFractionalIntegration.Lattice4 :=
  Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)
theorem mem_boxBetween_iff {lo hi x : Lattice4} : x ∈ boxBetween lo hi ↔ ∀ j, lo j ≤ x j ∧ x j ≤ hi j := by
  simp [boxBetween, Fintype.mem_piFinset]
def flatBoxOscillationStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 4) (n : ℕ) (lo hi : LatticeFractionalIntegration.Lattice4)
    (f : LatticeFractionalIntegration.Lattice4 → ℍ[ℝ]) (w : LatticeFractionalIntegration.Lattice4 → ℝ) (E : ℝ),
    2 ≤ n → lo i = hi i → (∀ j, j ≠ i → (n : ℤ) ≤ hi j - lo j + 1 ∧ hi j - lo j + 1 ≤ 8 * n) → 0 ≤ E → (∀ x, 0 ≤ w x) →
    (∀ x ∈ boxBetween lo hi, ∀ j, x + basisVector j ∈ boxBetween lo hi → ‖f (x + basisVector j) - f x‖ ≤ w x) →
    ∑ x ∈ boxBetween lo hi, w x ^ 4 ≤ E ^ 4 →
    ∀ x ∈ boxBetween lo hi, ∀ y ∈ boxBetween lo hi, ‖f x - f y‖ ^ 4 ≤ C * n * E ^ 4
end YangMills.Construction.FlatBoxes
