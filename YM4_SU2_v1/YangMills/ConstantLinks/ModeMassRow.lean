import YangMills.ConstantLinks.RankModal
import YangMills.ConstantLinks.WilsonSignals

noncomputable section

namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix Filter Topology HelixRank FlatMode
open scoped Matrix.Norms.L2Operator
section
open Tower InfiniteLattice TheStatementsProvedTogether

def ghostFiber (r : ℕ) (μ : AmbientSpace → ℝ) (p : AmbientSpace) (i : Alias (2*r+1)) (x : Plane) :=
  let h := (↑(2*r+1:ℕ):ℝ)⁻¹
  Pauli.ghostAt (freq r p i) (h*x.1) (h*x.2) μ


end

variable {b : Type} [Fintype b] [DecidableEq b] {C : ℝ} {m : ℕ} [NeZero m]

/-! Central mass data common to both weighted diagonal families. -/
def diagonalFine (hm : Odd m) (p : Fin 4 → ℝ) (hp : ∀ μ, -Real.pi ≤ p μ ∧ p μ < Real.pi)
    (hc : 2 ≤ C) (K : Plane → Matrix (b × Alias m) (b × Alias m) ℂ) (A : Plane → Matrix (b × Alias m) b ℂ)
    (B : Plane → Matrix b (b × Alias m) ℂ) (hK : Jet K 4 C) (hA : Jet A 4 C) (hB : Jet B 4 C)
    (he : K 0 = bareDiagonal b (direction (gridBranch m p))) : Fine b C := by
  let U := lowFactor b (direction (gridBranch m p)) (middle m)
  have hflat : IsUnit (bulkBlock (K 0) U Uᴴ).det ∧ ‖(bulkBlock (K 0) U Uᴴ)⁻¹‖ ≤ 2 := by
    simpa only [he] using! lowFactor_grid hm p hp
  exact { m := b × Alias m
          K := K
          U := U
          A := A
          B := B
          hK := hK
          hU := (lowFactor_bound _ _).trans (one_le_two.trans hc)
          hA := hA
          hB := hB
          hF := hflat.1
          hiF := hflat.2.trans hc }

open scoped Kronecker Real
open Pauli InfiniteLattice
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Inverse scale on normalized Fourier columns. -/
def cellWeight (A : Type) [Fintype A] [DecidableEq A] (q : Fin 4 → Fin m → ℝ) :=
  (aliasChange A q * diagonal (fun j => (scale (direction q j.2):ℂ)⁻¹))ᴴ

variable {p : AmbientSpace}

theorem cellWeight_unit {a : Alias m} {q : Fin 4 → Fin m → ℝ} (h : Frequencies a q) : IsUnit (cellWeight A q) := by
  refine (Matrix.isUnit_conjTranspose _).mpr (IsUnit.mul ?_ ?_)
  · exact IsUnit.of_mul_eq_one _ (h.aliasChange_unitary A)
  exact isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ => isUnit_iff_ne_zero.mpr
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (scale_pos _).ne')))

omit [Fintype A] in
/-- In the weighted alias basis the bulk is already block diagonal. Undo
the scalar on each block. The rank correction is supported on exactly
the central alias and becomes the prescribed spectral mass there. -/
theorem weighted_split {r : ℕ} (hm : m = 2*r+1) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π)
    (e : b ≃ A) (K : Plane → Matrix (Cells b m) (Cells b m) ℂ)
    (D : (AmbientSpace → ℝ) → AmbientSpace → ℝ → ℝ → Matrix A A ℂ)
    (hD : ∀ q θ φ (μ : AmbientSpace → ℝ), D 0 q θ φ + (μ q : ℂ) • (1:Matrix A A ℂ) = D μ q θ φ)
    (he : let q := gridBranch m p
          let h := (m:ℝ)⁻¹
          ∀ x a b t i, K x (a,t) (b,i) = if t=i then
            (((m:ℝ)/scale (direction q i))^2) • D 0 (aliasPoint q i) (h*x.1) (h*x.2) (e a) (e b) else 0) :
    let U := lowFactor b (direction (gridBranch m p)) (middle m)
    let h := ((2*r+1:ℕ):ℝ)⁻¹
    Splits (fun x => K x + U * Uᴴ)
      (fun i x => D (centralMass m) (freq r p i) (h*x.1) (h*x.2)) := by
  subst m; simp only [gridBranch_eq, middle_eq] at he ⊢
  let M := ((2*r+1:ℕ):ℝ); let s (i) := scale (direction (branch r p) i)
  let w (u : b × Alias (2*r+1)) : ℂ := ((s u.2 : ℂ)/(M:ℂ))^2
  have hM : (M:ℂ) ≠ 0 := by unfold M; positivity
  have hs (i) : (s i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos _).ne'
  refine ⟨b,inferInstance,inferInstance,Equiv.refl _,fun _ => e.symm,diagonal w,1,
    ?_,isUnit_one,Eventually.of_forall fun x => ?_⟩
  · exact isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
      isUnit_iff_ne_zero.mpr (pow_ne_zero _ (div_ne_zero (hs i.2) hM)))
  rw [Matrix.mul_one,reindex_refl_refl,lowFactor_mass]; ext ⟨a,t⟩ ⟨b,i⟩
  simp only [diagonal_mul,Matrix.add_apply,he,blockDiagonal_apply]
  by_cases hti : t = i
  · subst t; simp only [ite_true,eq_self,reindex_apply,Equiv.symm_symm]
    rw [← hD _ _ _ (centralMass (2*r+1)),Matrix.submatrix_apply,Matrix.add_apply,
      Matrix.smul_apply,Matrix.one_apply,central_value r hp]
    simp only [Equiv.apply_eq_iff_eq,w,s,M,diagonal_apply,Prod.mk.injEq,and_true,Complex.real_smul,Complex.ofReal_pow,
      Complex.ofReal_div,smul_eq_mul]
    have hs' := hs i; unfold s at hs'
    unfold M at hM; rw [show aliasPoint (branch r p) i = freq r p i from rfl]
    split_ifs <;> simp only [Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_zero] <;>
      field_simp <;> ring
  · simp [hti]

open Tower PeriodicLattice
variable {L n k : ℕ} [NeZero L]

/-! Both physical sectors use the same bounded correction format. -/
def EdgeHalf [∀ j, Fintype (PositiveEdge L n k j)] [Fintype (Fin 3 × Vertex L n k 0)] [Fintype (Fin 3 × Vertex L n k k)]
    [∀ j, DecidableEq (PositiveEdge L n k j)] [DecidableEq (GhostCoordIndex L n k)]
    (P : PauliCoordinates L n k) (a C : ℝ) : Prop :=
  ∃ d : TopLabel L n → HelixRank.Edge C, Splits (realEdge P a) (fun p => (d p).saddle) ∧
    ∀ p : TopLabel L n, Splits (d p).d.bare (fun i x =>
      spectators (ghostFiber (L^k/2) (centralMass (L^k)) (mom _ p) i x)
        (smallBlock (L^k/2) (compactSymbol (centralMass (L^k))) (mom _ p) i x))
end YangMills.Construction.RunningCouplingSlope.Helix
end
