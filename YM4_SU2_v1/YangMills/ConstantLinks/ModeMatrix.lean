import YangMills.ConstantLinks.ModeInvertible
import YangMills.ConstantLinks.RankFiber

noncomputable section

namespace FlatMode
open Finset Matrix
open scoped Real Matrix.Norms.L2Operator
section
variable {ι m D A : Type} [Fintype ι] [Fintype m] [DecidableEq m] [NormedAddCommGroup D] [NormedAddCommGroup A]
    [InnerProductSpace ℂ D] [InnerProductSpace ℂ A]

/-! Transport through a norm-preserving three-color Fourier decomposition
to the exact determinant and operator norm fields of HelixRank. -/
/-- Fiber coordinates are arbitrary. Only Parseval and the action on each
color need to be established in the chosen basis. -/
def Realizes (M : Matrix m m ℂ) (S : Joint ι D A → Joint ι D A) : Prop := ∃ Φ : EuclideanSpace ℂ m →
    Fin 3 → Joint ι D A, (∀ x, ‖x‖^2 = ∑ c, jointSq (Φ x c)) ∧ ∀ x c, Φ (M.toEuclideanLin x) c = S (Φ x c)

lemma matrix_fields {M : Matrix m m ℂ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ x, ‖x‖ ≤ κ * ‖M.toEuclideanLin x‖) :
    IsUnit M.det ∧ ‖M⁻¹‖ ≤ κ := by
  have hd : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]; intro he
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have hz : M.toEuclideanLin (WithLp.toLp 2 v) = 0 := congrArg (WithLp.toLp 2) hMv
    have h' := h (WithLp.toLp 2 v); rw [hz, norm_zero, mul_zero, norm_le_zero_iff] at h'
    exact hv (congrArg WithLp.ofLp h')
  refine ⟨hd,?_⟩; rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hκ fun x => ?_; change ‖(M⁻¹).toEuclideanLin x‖ ≤ _
  have he : M.toEuclideanLin ((M⁻¹).toEuclideanLin x) = x := by
    change WithLp.toLp 2 (M *ᵥ (M⁻¹ *ᵥ WithLp.ofLp x)) = x
    rw [mulVec_mulVec, mul_nonsing_inv M hd, one_mulVec]
  exact (h ((M⁻¹).toEuclideanLin x)).trans_eq (by rw [he])

theorem Realizes.inverse {M : Matrix m m ℂ} {S : Joint ι D A → Joint ι D A} {κ C : ℝ}
    (h : Realizes M S) (hs : ∀ t, jointSq t ≤ κ^2 * jointSq (S t)) (hc : |κ| ≤ C) : IsUnit M.det ∧ ‖M⁻¹‖ ≤ C := by
  obtain ⟨Φ,hp,ha⟩ := h
  have hk := abs_nonneg κ; apply matrix_fields (hk.trans hc)
  refine fun x => le_trans ?_ (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp; rw [mul_pow,sq_abs,hp,hp,mul_sum]
  refine sum_le_sum fun c _ => ?_; rw [ha]; exact hs _

variable {L k : ℕ} {a C : ℝ} {p : Fin 4 → ℝ}

def ghostPrice := |ghostConstant ((2/π)^4 / (1+2*π))|
def edgePrice (a : ℝ) := 2 * |edgeConstant a|

/-- Choose the blocking length after the coupling. The Schur correction from
all earlier noise slots is at most 6/(aL). -/
class WideBlock (a : ℝ) (L : ℕ) : Prop where
  enough : edgePrice a * a⁻¹ * 6 ≤ (L:ℝ)

def ghostAt (n : ℕ) (p : Fin 4 → ℝ) :=
  let q := branch n p; let d := direction q
  ghostMap (weightedD d) (weightedR d (cube q))

def edgeAt (n : ℕ) (p : Fin 4 → ℝ) (T : Edge → Edge) :=
  let q := branch n p
  edgeMap (direction q) (cube q) (segmentMap q) T

theorem edge_perturb {M N : Matrix m m ℂ} {n : ℕ} (ha : 0 < a) (h : Realizes M (edgeAt n p (fun w => a⁻¹ • w)))
    (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (he : edgePrice a * ‖M - N‖ ≤ 1) : IsUnit N.det ∧ ‖N⁻¹‖ ≤ edgePrice a := by
  obtain ⟨hu,hi⟩ := h.inverse (κ := edgeConstant a) (fun t => edge_inverse_odd n hp ha t.1 t.2) le_rfl
  have hd : |edgeConstant a| * ‖M-N‖ ≤ 1/2 := by unfold edgePrice at he; linarith only [he]
  obtain ⟨hu',hi'⟩ := HelixRank.inverse_stable ((Matrix.isUnit_iff_isUnit_det _).mpr hu) hi hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp hu',hi'⟩

/-- The inverse fields required by HelixRank.Ghost follow automatically
from the Fourier action and the indicated scalar price. -/
def makeGhost (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (d : HelixRank.Fine (Fin 3) C)
    (h : Realizes (fromBlocks (d.K 0) (d.A 0) (d.B 0) 0) (ghostAt n p))
    (hc : ghostPrice ≤ C) : HelixRank.Ghost C where
  d := d
  X := fun _ => 0
  Y := fun _ => 0
  N := fun _ => 0
  hX := (HelixRank.constant (0 : Matrix d.m Empty ℂ)).mono (by simpa only [norm_zero] using d.hK.nonneg)
  hY := (HelixRank.constant (0 : Matrix Empty d.m ℂ)).mono (by simpa only [norm_zero] using d.hK.nonneg)
  hN := (HelixRank.constant (0 : Matrix (Fin 3) (Fin 3) ℂ)).mono (by simpa only [norm_zero] using d.hK.nonneg)
  hS := by simpa only [Matrix.zero_mul,sub_zero,neg_zero] using (h.inverse (ghost_invertible n hp) hc).1
  hiS := by simpa only [Matrix.zero_mul,sub_zero,neg_zero] using (h.inverse (ghost_invertible n hp) hc).2

end

open scoped ComplexConjugate

/-! Canonical color and alias coordinates for the normalized ghost family. -/
abbrev GhostSlots (ι : Type) := (Fin 3 × ι) ⊕ Fin 3
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def ghostK (d : ι → ℂ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ := diagonal fun i => (‖d i.2‖:ℂ)^2

def readSlots (x : EuclideanSpace ℂ (GhostSlots ι)) (c : Fin 3) : Joint ι ℂ ℂ := (fun i => x (.inl (c,i)),x (.inr c))

omit [DecidableEq ι] in
theorem slots_norm (x : EuclideanSpace ℂ (GhostSlots ι)) : ‖x‖^2 = ∑ c, jointSq (readSlots x c) := by
  simp only [EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,
    jointSq,ell_sq,readSlots,Finset.sum_add_distrib]

theorem slots_action (d r : ι → ℂ) (x : EuclideanSpace ℂ (GhostSlots ι)) (c : Fin 3) :
    readSlots ((fromBlocks (ghostK d) (ghostB r)ᴴ (ghostB r) 0).toEuclideanLin x) c = ghostMap d r (readSlots x c) := by
  apply Prod.ext
  · funext i
    change ((fromBlocks (ghostK d) (ghostB r)ᴴ (ghostB r) 0) *ᵥ x.ofLp) (.inl (c,i)) =
      (‖d i‖:ℂ)^2 * x (.inl (c,i)) + conj (r i) * x (.inr c)
    simp [mulVec,dotProduct,Fintype.sum_sum_type,ghostK,ghostB,Complex.star_def, diagonal_apply,ite_mul,apply_ite conj]
  · change ((fromBlocks (ghostK d) (ghostB r)ᴴ (ghostB r) 0) *ᵥ x.ofLp) (.inr c) = ∑ i, r i * x (.inl (c,i))
    simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,ghostB,ite_mul, Finset.sum_ite_irrel]

/-! The canonical weighted ghost matrix couples each colour to its
own top variable through the same weighted average. -/
def ghostMatrix {m : ℕ} (q : Fin 4 → Fin m → ℝ) : Matrix (GhostSlots (Alias m)) (GhostSlots (Alias m)) ℂ :=
  let d := direction q; let r := weightedR d (cube q)
  fromBlocks (ghostK (weightedD d)) (ghostB r)ᴴ (ghostB r) 0

theorem canonical_ghost (t : ℕ) (p : Fin 4 → ℝ) : Realizes (ghostMatrix (branch t p)) (ghostAt t p) :=
  ⟨readSlots,slots_norm,slots_action _ _⟩
end FlatMode
end
