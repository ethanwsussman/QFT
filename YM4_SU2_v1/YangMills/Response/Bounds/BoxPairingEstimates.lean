import YangMills.Polymers.Bounds.AdmittedObservables
noncomputable section

namespace YangMills.Construction.Estimates
open BlockAverages
variable {F : BlockFrame}
noncomputable def cellOffset (Y z : F.Cell) : Fin 4 → ℤ := fun i => ((z - Y : F.Cell) i).valMinAbs
def cellOffsetStatement : Prop := ∀ (F : BlockFrame), Odd F.blockSide → (∀ i, 2 ≤ F.extent i) →
    (∀ (Y : F.Cell) (h o : Fin 4 → ℤ) (k : Fin 4), o ∈ centredCube F.blockSide →
      enclosingCell (fineBondAt Y h o k).1 = Y + siteOfCoords F.top h) ∧
    (∀ Y z : F.Cell, Y + siteOfCoords F.top (cellOffset Y z) = z) ∧
    (∀ (Y z : F.Cell) (i : Fin 4), (cellOffset Y z i).natAbs ≤ cellSupDist z Y) ∧
    ∀ (q : ℕ), (∀ i, 2 * q + 2 < F.extent i) → ∀ (Y : F.Cell) (a b : Fin 4 → ℤ),
      (∀ l, 2 * |a l| ≤ q) → (∀ l, 2 * |b l| ≤ q) → cellOffset Y (Y + siteOfCoords F.top a) = a ∧
      cellSupDist (Y + siteOfCoords F.top a) (Y + siteOfCoords F.top b) = Finset.univ.sup fun i => (a i - b i).natAbs
end YangMills.Construction.Estimates

namespace YangMills.Construction.TorusComparison
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation
variable {F F' : BlockFrame}
def cellExponentRemainder (s a ρA lam x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ := interpolatedBlockExponent s a ρA x m Y V η - cellQuadratic lam x Y η
def HasGradientBound {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (r : ℝ → ℝ)
    (Ψ : BondField ι → ℝ) (x κ h : ℝ) (dZ : ι → ℝ) (H : BondField ι → ℝ) : Prop :=
  MeasureTheory.Integrable (fun η => |H η| ^ 2 * ballDensity r Ψ η) ∧
    ∀ b : ι, MomentBound r Ψ (bondGradNorm H b) 2 (Real.sqrt x * h * Real.exp (-(2 * κ * dZ b)))
structure ComparisonHypothesesOnTorus (ρ lam x κ α : ℝ) (p : ℝ → ℝ) (q : ℕ) (Y : F.Cell)
    (Ψ A : StepVariable (finiteCells F) → ℝ) : Prop where
  hasGradientBound : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    HasGradientBound ρ (cutoffFactor ρ p) (freezingHomotopy lam x (bondsNearCell Y q) Ψ v) x κ α (bondDistToCell Y) A
  hasGradientBound_freeze : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    HasGradientBound ρ (cutoffFactor ρ p) (freezingHomotopy lam x (bondsNearCell Y q) Ψ v) x κ α
      (bondDistToCell Y) fun η => A (freezeOutside (bondsNearCell Y q) η)
  expectation_freeze_sub_le : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    |ballExpectation (cutoffFactor ρ p) (freezingHomotopy lam x (bondsNearCell Y q) Ψ v)
      fun η => A η - A (freezeOutside (bondsNearCell Y q) η)| ≤ α * Real.exp (-(4 * κ * q))
structure ComparisonHypotheses (ρ lam x κ α : ℝ) (p : ℝ → ℝ) (r₂ q : ℕ) (Y : F.Cell) (Y' : F'.Cell)
    {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
    (j' : ι → (FrameChordBond F')) (Ψ A : StepVariable (finiteCells F) → ℝ)
    (Ψ' A' : StepVariable (finiteCells F') → ℝ) : Prop where
  left : ComparisonHypothesesOnTorus ρ lam x κ α p q Y Ψ A
  right : ComparisonHypothesesOnTorus ρ lam x κ α p q Y' Ψ' A'
  expectation_sub_le : |ballExpectation (cutoffFactor ρ p) Ψ A - ballExpectation (cutoffFactor ρ p) Ψ' A'| ≤ α
  hasGradientBound_shared : ∀ th : ℝ, 0 ≤ th → th ≤ 1 →
    HasGradientBound ρ (cutoffFactor ρ p) (pairingHomotopy j j' Ψ Ψ' th) x κ α
      (fun i => bondDistToCell Y (j i)) (fun ζ => A (toTorus j ζ)) ∧
    HasGradientBound ρ (cutoffFactor ρ p) (pairingHomotopy j j' Ψ Ψ' th) x κ α
      (fun i => bondDistToCell Y (j i)) (fun ζ => A' (toTorus j' ζ))
  expectation_shared_le : r₂ ≤ q → ∀ th : ℝ, 0 ≤ th → th ≤ 1 →
    |ballExpectation (cutoffFactor ρ p) (pairingHomotopy j j' Ψ Ψ' th)
      fun ζ => A (toTorus j ζ) - A' (toTorus j' ζ)| ≤ α * Real.exp (-(4 * κ * q))

variable {F F' : BlockFrame}
structure IsShortPairing (Y : F.Cell) (Y' : F'.Cell) (q : ℕ) {ι : Type}
    (j : ι → (FrameChordBond F)) (j' : ι → (FrameChordBond F')) : Prop where
  isBoxPairing : IsBoxPairing Y Y' q j j'
  short_offsets : ∀ i, ∃ (h o : Fin 4 → ℤ) (k : Fin 4), (∀ l, 2 * |h l| ≤ q) ∧ o ∈ centredCube F.blockSide ∧
    (j i).1 = fineBondAt Y h o k ∧ (j' i).1 = fineBondAt Y' h o k
theorem IsShortPairing.distances (hOff : Estimates.cellOffsetStatement) {q : ℕ} {Y : F.Cell} {Y' : F'.Cell} {ι : Type}
    {j : ι → ↥(chordBonds (finiteCells F))} {j' : ι → ↥(chordBonds (finiteCells F'))} (hL : Odd F.blockSide)
    (hL' : F'.blockSide = F.blockSide) (hs : ∀ i, 2 * q + 2 < F.extent i) (hs' : ∀ i, 2 * q + 2 < F'.extent i)
    (hp : IsShortPairing Y Y' q j j') : (∀ i i', cellSupDist (enclosingCell (j i).1.1) (enclosingCell (j i').1.1) =
      cellSupDist (enclosingCell (j' i).1.1) (enclosingCell (j' i').1.1)) ∧
    ∀ i, bondDistToCell Y (j i) = bondDistToCell Y' (j' i) := by
  have h2 : ∀ i, 2 ≤ F.extent i := fun i => by have := hs i; omega
  have h2' : ∀ i, 2 ≤ F'.extent i := fun i => by have := hs' i; omega
  obtain ⟨a1, -, -, a4⟩ := hOff F hL h2
  obtain ⟨b1, -, -, b4⟩ := hOff F' (by rwa [hL']) h2'
  have key (i) : ∃ h : Fin 4 → ℤ, (∀ l, 2 * |h l| ≤ q) ∧ enclosingCell (j i).1.1 = Y + siteOfCoords F.top h ∧
      enclosingCell (j' i).1.1 = Y' + siteOfCoords F'.top h := by
    obtain ⟨h, o, k, hh, ho, e1, e2⟩ := hp.short_offsets i
    refine ⟨h, hh, e1.symm ▸ a1 Y h o k ho, ?_⟩
    · exact e2.symm ▸ b1 Y' h o k (by rw [hL']; exact ho)
  refine ⟨fun i i' => ?_, fun i => ?_⟩
  · obtain ⟨h, hh, e1, e2⟩ := key i
    obtain ⟨g, hg, g1, g2⟩ := key i'; rw [e1, e2, g1, g2, (a4 q hs Y h g hh hg).2, (b4 q hs' Y' h g hh hg).2]
  · obtain ⟨h, hh, e1, e2⟩ := key i
    have z {G : BlockFrame} (Z : G.Cell) : Z + siteOfCoords G.top (0 : Fin 4 → ℤ) = Z := funext fun l => by
      simp [siteOfCoords]
    have hz (l : Fin 4) : 2 * |(0 : Fin 4 → ℤ) l| ≤ (q : ℤ) := by simp
    unfold bondDistToCell; rw [e1, e2]
    have c1 := (a4 q hs Y h 0 hh hz).2; have c2 := (b4 q hs' Y' h 0 hh hz).2
    rw [z] at c1 c2; rw [c1, c2]
end YangMills.Construction.TorusComparison
