import YangMills.ConstantLinks.BlochCells


namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix Filter Topology HelixRank FlatMode
open scoped ComplexConjugate
open Tower PeriodicLattice TheStatementsProvedTogether
variable {L n k : ℕ} [NeZero L]

theorem TopWaves.conj_neg {ψ : TopLabel L n → Vertex L n k k → ℂ}
    (h : TopWaves ψ) (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (p : TopLabel L n) (x : Vertex L n k k) : conj (ψ p (-x)) = ψ p x := by
  have hn1 := h.unit_norm hL hn p (-x); apply mul_left_cancel₀ (norm_ne_zero_iff.mp (ne_zero_of_eq_one hn1))
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn1,one_pow,Complex.ofReal_one,
      ← h.multiplicative hL hn,neg_add_cancel,h.at_zero]
end YangMills.Construction.RunningCouplingSlope.Helix

namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli
open Matrix FlatMode HelixRank Filter Topology
open scoped Kronecker
open Tower PeriodicLattice
variable {A : Type} {m L n k : ℕ}

noncomputable abbrev Cells (A : Type) (m : ℕ) := A × Alias m

local notation "I" => Vertex L n k 0
local notation "T" => Vertex L n k k
variable [Fintype (Vertex L n k k)]

/-- Sum the matrix entries in one physical row against the top character. -/
noncomputable def cellRow (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (ψ : T → ℂ) (H : I → A → I → A → ℂ) : Matrix (Cells A (L^k)) (Cells A (L^k)) ℂ :=
  Matrix.of fun x y => ∑ r, H (cellIndex hL hn k (x.2,0)) x.1 (cellIndex hL hn k (y.2,r)) y.1 * ψ r

/-- Combining the two characters recovers an ordinary wave on the fine
lattice, so a single change of summation index proves the alias formula. -/
theorem alias_column [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n)
    (ψ : T → ℂ) (hψ : ψ 0 = 1) (q : Fin 4 → Fin (L^k) → ℝ) (φ : Alias (L^k) → I → ℂ) (hw : ∀ i, IsWave q i (φ i))
    (hr : ∀ i y, φ i (y.toSublattice (levelDepth k 0)) = ψ y) (H : I → A → I → A → ℂ) (D : Alias (L^k) → Matrix A A ℂ)
    (he : ∀ i x u v, ∑ y, H x u y v * φ i y = φ i x * D i u v) (u v : A) (t i : Alias (L^k)) :
    let F := aliasMatrix q
    (∑ s, cellRow hL hn ψ H (u,t) (v,s) * F s i) = F t i * D i u v := by
  intro F; let c := (((L^k:ℕ):ℂ)^2)⁻¹
  have hf (s y) : c * φ i (cellIndex hL hn k (s,y)) = F s i * ψ y := by
    change c * φ i (offsetSite ((y:T).toSublattice _) (digit s)) = _
    rw [hw i,hr,← mul_assoc]; rfl
  have h := congrArg (c * ·) (he i (cellIndex hL hn k (t,0)) u v)
  rw [← Equiv.sum_comp (cellIndex hL hn k),Fintype.sum_prod_type,← mul_assoc,hf,hψ,mul_one] at h
  refine Eq.trans ?_ h; simp only [cellRow,of_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => by
    rw [mul_left_comm c,hf,mul_assoc,mul_comm (ψ y)]

end YangMills.Construction.RunningCouplingSlope.Helix.Pauli
