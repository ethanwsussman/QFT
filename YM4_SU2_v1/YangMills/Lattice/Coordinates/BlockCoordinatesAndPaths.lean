import YangMills.Lattice.Coordinates.GaugeConfigurations
noncomputable section
open Set

namespace YangMills.Construction.PeriodicLattice
variable {L m : ℕ} {j j' : ℤ}
def gridPoint (L m : ℕ) (j : ℤ) (n : Fin 4 → ℤ) : FourTorus L m :=
  fun μ => (((n μ : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m))
def blockOffsets (L n : ℕ) : Set (Fin 4 → ℤ) := {p | ∀ μ, 2 * |p μ| ≤ (L : ℤ) ^ n - 1}
def cubeAround (n : ℕ) (y : Site L m j) : Set (FourTorus L m) :=
  {x | ∃ p ∈ blockOffsets L n, x - (y : FourTorus L m) = gridPoint L m (j + n) p}
def refinedBlock (n : ℕ) (y : Site L m j) : Set (FourTorus L m) :=
  cubeAround n y ∩ (sublattice L m (j + n) : Set (FourTorus L m))
abbrev unitBlock (y : Site L m j) : Set (FourTorus L m) := refinedBlock 1 y
instance : Nonempty (Bond L m j) := ⟨Bond.forwardFrom 0 0⟩
end YangMills.Construction.PeriodicLattice

namespace YangMills.Construction.PeriodicLattice
def halfPeriod (L m : ℕ) (j : ℤ) : ℕ := L ^ ((m : ℤ) + j).toNat
def offsetSite {L m : ℕ} {j : ℤ} (y : Site L m j) (n : Fin 4 → ℤ) : Site L m j := y + ∑ μ, n μ • unitStep L m j μ
theorem offsetSite_coordinate {L m : ℕ} {j : ℤ} (x : Site L m j) (w : Fin 4 → ℤ) (ν : Fin 4) :
    ((offsetSite x w : Site L m j) : FourTorus L m) ν =
      (x : FourTorus L m) ν + (((w ν : ℝ) * meshSize L j : ℝ) : AddCircle (torusSide L m)) := by
  simp only [offsetSite, AddSubgroup.coe_add, Pi.add_apply, AddSubgroup.val_finsetSum, Finset.sum_apply]
  apply congrArg ((x : FourTorus L m) ν + ·); rw [Finset.sum_eq_single ν]
  · exact AxialReversal.unitStep_coord_self _ _
  · intro μ _ hμ; exact AxialReversal.zsmul_unitStep_apply_of_ne _ hμ.symm
  · simp
def refinedOffsetSite {L m : ℕ} {j : ℤ} (n : ℕ) (y : Site L m j) (p : Fin 4 → ℤ) : Site L m (j + n) :=
  offsetSite (y.toSublattice (j + n)) p
def SublatticeCoordinates (L m : ℕ) (j : ℤ) : Prop := (∀ y x : Site L m j, ∃ n : Fin 4 → ℤ, x = offsetSite y n) ∧
  (∀ (y : Site L m j) (n n' : Fin 4 → ℤ), offsetSite y n = offsetSite y n' ↔
    ∀ μ, n μ ≡ n' μ [ZMOD (2 * halfPeriod L m j : ℕ)])
def RefinedBlockCoordinates (L m : ℕ) (j : ℤ) (n : ℕ) : Prop := ∀ y : Site L m j,
    refinedBlock n y = (fun p => (refinedOffsetSite n y p : FourTorus L m)) '' blockOffsets L n ∧
    InjOn (refinedOffsetSite n y) (blockOffsets L n) ∧ (refinedBlock n y).ncard = L ^ (4 * n)
def CoordinateDescription : Prop := ∀ L m : ℕ, Odd L → 13 ≤ L → 0 < m → (∀ j : ℤ,
    -(m : ℤ) ≤ j → SublatticeCoordinates L m j) ∧ (∀ (j : ℤ) (n : ℕ), -(m : ℤ) ≤ j → RefinedBlockCoordinates L m j n)

variable {L m : ℕ} {j j' : ℤ}
def centreToFaceSteps (L : ℕ) : ℤ := ((L : ℤ) - 1) / 2
def blockIndexBox (L : ℕ) : Set (Fin 4 → ℤ) := {q | ∀ ν, -centreToFaceSteps L ≤ q ν ∧ q ν ≤ centreToFaceSteps L}
def blockOffset (y : Site L m j) (x : Site L m j') : Fin 4 → ℤ :=
  Function.invFunOn (offsetSite (y.toSublattice j')) (blockIndexBox L) x
def stepsThroughAxes (n : Fin 4 → ℤ) (x : Site L m j') : List (Fin 4) → List (Bond L m j')
  | [] => []
  | μ :: l => flowAlong x μ (n μ) ++ stepsThroughAxes n (x + n μ • unitStep L m j' μ) l
/-- A zero offset gives an empty leg. Keeping all four axes lets the auxiliary
gauge average and the plain contour average use the same permutations. -/
def orderedContour (y : Site L m j) (x : Site L m j') (σ : Equiv.Perm (Fin 4)) : List (Bond L m j') :=
  stepsThroughAxes (blockOffset y x) (y.toSublattice j') ((List.finRange 4).map σ)
def shiftAcross (c : Bond L m j) (x : Site L m j') : Site L m j' := x + (c.target - c.source).toSublattice j'
def crossingPath (c : Bond L m j) (x : Site L m j') : List (Bond L m j') :=
  open Classical in
  if h : c.IsPositivelyOriented then forwardAxisPath x h.choose L
  else backwardAxisPath x c.isNeighbour.choose L
end YangMills.Construction.PeriodicLattice

namespace YangMills.Construction.PeriodicLattice
open Matrices
variable {L m : ℕ} {j j' : ℤ}
def sitesInBlock (j' : ℤ) (y : Site L m j) : Set (Site L m j') := {x | (x : FourTorus L m) ∈ unitBlock y}
def contourHolonomies (U : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') :
    Equiv.Perm (Fin 4) → ComplexMatrix2 := fun σ => pathHolonomy U (orderedContour y x σ)
def inverseFourthPowerWeight (L : ℕ) : ℂ := (((L : ℝ) ^ (-4 : ℤ) : ℝ) : ℂ)
theorem ncard_vertices_in_subtype {α : Type*} {B S : Set α} (h : B ⊆ S) : ((Subtype.val : S → α) ⁻¹' B).ncard =
    B.ncard := Set.ncard_preimage_of_injective_subset_range Subtype.val_injective fun x hx => ⟨⟨x, h hx⟩, rfl⟩


theorem inverseFourthPowerWeight_mul_card {L : ℕ} (hL : L ≠ 0) :
    inverseFourthPowerWeight L * ((L ^ 4 : ℕ) : ℂ) = 1 := by
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  unfold inverseFourthPowerWeight; push_cast; rw [zpow_neg]
  simp only [zpow_ofNat]; exact inv_mul_cancel₀ (pow_ne_zero 4 hLc)

theorem blockWeight_smul_finsum_const {α M : Type*} [AddCommMonoid M] [Module ℂ M] {L : ℕ}
    (hL : L ≠ 0) {S : Set α} (hS : S.ncard = L ^ 4) (v : M) : inverseFourthPowerWeight L • ∑ᶠ _x ∈ S, v = v := by
  have hf : S.Finite := Set.finite_of_ncard_ne_zero (hS.symm ▸ pow_ne_zero 4 hL)
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hf, hS,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inverseFourthPowerWeight_mul_card hL, one_smul]

theorem inverseFourthPowerWeight_mul_iterate (L m : ℕ) :
    inverseFourthPowerWeight L * ((L : ℂ) ^ (4 * m))⁻¹ = ((L : ℂ) ^ (4 * (m + 1)))⁻¹ := by
  rw [(show inverseFourthPowerWeight L = ((L : ℂ) ^ 4)⁻¹ from by
    simp [inverseFourthPowerWeight, zpow_neg]), ← mul_inv, ← pow_add]
  congr 2; ring
section Iterates
variable {K : ℕ}
def iterateFromBare (f : ∀ k, (BondAtLevel L m K k → ComplexMatrix2) → BondAtLevel L m K (k + 1) → ComplexMatrix2) :
    (k : ℕ) → (BondAtLevel L m K 0 → ComplexMatrix2) → BondAtLevel L m K k → ComplexMatrix2
  | 0, U => U
  | k + 1, U => f k (iterateFromBare f k U)
end Iterates
def contourFormAverage (A : Bond L m j' → ComplexMatrix2) (y : Site L m j) (x : Site L m j') : ComplexMatrix2 :=
  (((Fintype.card (Equiv.Perm (Fin 4)) : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ σ : Equiv.Perm (Fin 4), bondFormSumAlong A (orderedContour y x σ)
def linearBlockSum (A : Bond L m j' → ComplexMatrix2) (c : Bond L m j) : ComplexMatrix2 :=
  ∑ᶠ x ∈ sitesInBlock j' c.source, (contourFormAverage A c.source x +
    bondFormSumAlong A (crossingPath c x) - contourFormAverage A c.target (shiftAcross c x))
def scaledLinearBlockAverage (A : Bond L m j' → ComplexMatrix2) : Bond L m j → ComplexMatrix2 :=
  fun c => inverseFourthPowerWeight L • linearBlockSum A c
section LinearIterates
variable {K : ℕ}
def scaledLinearBlockStep (k : ℕ) (A : BondAtLevel L m K k → ComplexMatrix2) :
    BondAtLevel L m K (k + 1) → ComplexMatrix2 := scaledLinearBlockAverage A
end LinearIterates
end YangMills.Construction.PeriodicLattice

namespace YangMills.Construction.PeriodicLattice
variable {L m : ℕ} {j k : ℤ}
def blockTranslation (L m : ℕ) (k : ℤ) (ν : Fin 4) : Site L m k := (L : ℤ) • unitStep L m k ν
def ContourCoordinates (y : Site L m j) (x : Site L m k) : Prop :=
  ∀ σ, IsBondPathFromTo (orderedContour y x σ) (y.toSublattice k) x
end YangMills.Construction.PeriodicLattice
