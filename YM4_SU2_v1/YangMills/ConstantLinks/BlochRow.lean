import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Kronecker
import YangMills.ConstantLinks.RankFiber

noncomputable section

namespace HelixRank
open Filter Topology Matrix
section
open scoped Matrix.Norms.L2Operator
section
variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
  {J : P → Type} [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  {A : Plane → Matrix I I ℂ} {B : (p : P) → Plane → Matrix (J p) (J p) ℂ}

/-! Two fixed changes of coordinates suffice to split the real logarithm of
the absolute determinant. Left and right coordinates need not be adjoint,
and the blocks need not be Hermitian. The identity is local in the fields. -/
/-- There is no determinant or derivative hypothesis in the splitting.
The matrices S and T incorporate Fourier, coordinate and mesh changes.
Non-singularity of the component matrices at zero is checked separately. -/
def Splits (A : Plane → Matrix I I ℂ) (B : (p : P) → Plane → Matrix (J p) (J p) ℂ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
    (e : I ≃ (K × P)) (q : ∀ p, J p ≃ K) (S T : Matrix (K × P) (K × P) ℂ), IsUnit S ∧ IsUnit T ∧ ∀ᶠ x in 𝓝 (0 : Plane),
      S * reindex e e (A x) * T = blockDiagonal (fun p => reindex (q p) (q p) (B p x))

def Regular (A : Plane → Matrix I I ℂ) : Prop := ContinuousAt A 0 ∧ IsUnit (A 0).det

theorem Regular.ne {A : Plane → Matrix I I ℂ} (h : Regular A) : ∀ᶠ x in 𝓝 (0 : Plane), (A x).det ≠ 0 :=
  by
    have hd : ContinuousAt (fun x => (A x).det) 0 := continuous_id.matrix_det.continuousAt.comp h.1
    exact hd.eventually_ne h.2.ne_zero

theorem Splits.factor (h : Splits A B) (hreg : Regular A ∨ ∀ p, Regular (B p)) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 (0 : Plane), logDet (A x) = c + ∑ p, logDet (B p x) ∧ (A x).det ≠ 0 ∧ ∀ p, (B p x).det ≠ 0 := by
  obtain ⟨K,f,d,e,q,S,T,hs,ht,he⟩ := h
  have hs' := ((isUnit_iff_isUnit_det S).mp hs).ne_zero
  have ht' := ((isUnit_iff_isUnit_det T).mp ht).ne_zero; refine ⟨-(logDet S + logDet T), ?_⟩
  have hr : ∀ᶠ x in 𝓝 (0 : Plane), (A x).det ≠ 0 ∨ ∀ p, (B p x).det ≠ 0 := by
    rcases hreg with h|h
    · exact h.ne.mono fun _ hx => Or.inl hx
    · exact (eventually_all.mpr fun p => (h p).ne).mono fun _ hx => Or.inr hx
  filter_upwards [he,hr] with x hx hx0
  have hd := congrArg det hx; simp only [det_mul,det_reindex_self,det_blockDiagonal] at hd
  have hx' : ∀ p, (B p x).det ≠ 0 := by
    rcases hx0 with h|h
    · have hp : ∏ p, (B p x).det ≠ 0 := hd ▸ mul_ne_zero (mul_ne_zero hs' h) ht'
      exact fun p => Finset.prod_ne_zero_iff.mp hp p (Finset.mem_univ _)
    · exact h
  have ha : (A x).det ≠ 0 := fun hz => by
    rw [hz,mul_zero,zero_mul] at hd
    exact (Finset.prod_ne_zero_iff.mpr (fun p _ => hx' p)) hd.symm
  refine ⟨?_,ha,hx'⟩
  have hl := congrArg (fun z : ℂ => Real.log ‖z‖) hd; simp only [norm_mul,norm_prod] at hl
  rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hs') (norm_ne_zero_iff.mpr ha))
    (norm_ne_zero_iff.mpr ht'), Real.log_mul (norm_ne_zero_iff.mpr hs') (norm_ne_zero_iff.mpr ha),
    Real.log_prod (fun p _ => norm_ne_zero_iff.mpr (hx' p))] at hl
  unfold logDet; linarith only [hl]

end

variable {C : ℝ} {b : Type} [Fintype b] [DecidableEq b]
/-! Cancel exactly two spectator directions against the ghost at each
fine momentum. Even the changes of coordinates in the bulk can differ. -/
def Fine.bare (d : Fine b C) (x : Plane) := d.K x + d.U * d.Uᴴ

theorem Fine.regular (d : Fine b C) : Regular d.bare := by
  refine ⟨d.hK.smooth.continuousAt.add continuousAt_const, ?_⟩
  simpa only [bare,bulkBlock,det_fromBlocks_zero₂₁,det_one,mul_one] using d.hF

theorem Fine.log_bare (d : Fine b C) (x : Plane) : logDet (bulkBlock (d.K x) d.U d.Uᴴ) = logDet (d.bare x) := by
  simp only [bare,bulkBlock,logDet,det_fromBlocks_zero₂₁,det_one,mul_one]

theorem Correction.regular {r : Type} [Fintype r] [DecidableEq r] (d : Correction b r C) : Regular d.saddle := by
  have h := ((d.d.hK.add (d.hX.matMul d.hY).neg).cols d.d.hA).rows (d.d.hB.cols d.hN.neg)
  refine ⟨?_,d.hS⟩
  simpa only [saddle,sub_eq_add_neg,fromRows_fromCols_eq_fromBlocks,Pi.add_apply,
    Pi.neg_apply] using! h.smooth.continuousAt

abbrev Triple := Matrix (Fin 3) (Fin 3) ℂ
abbrev Six := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ
def spectators (W : Triple) (U : Six) := fromBlocks (fromBlocks W 0 0 W) 0 0 U

theorem spectator_cancel {W : Triple} {U : Six} (hw : W.det ≠ 0) (he : (spectators W U).det ≠ 0) :
    logDet W - logDet (spectators W U)/2 = -(logDet U)/2 := by
  simp only [logDet,spectators,det_fromBlocks_zero₂₁] at he ⊢
  have hu := right_ne_zero_of_mul he; have h₀ := norm_ne_zero_iff.mpr hw
  rw [norm_mul,norm_mul,Real.log_mul (mul_ne_zero h₀ h₀) (norm_ne_zero_iff.mpr hu),Real.log_mul h₀ h₀]; ring
variable {P : Type} [Fintype P] [DecidableEq P]

theorem cancel_bulk {g : Ghost C} {e : Edge C} {U : P → Plane → Six} {W : P → Plane → Triple} (hg : Splits g.d.bare W)
    (he : Splits e.d.bare (fun p x => spectators (W p x) (U p x))) : ∃ c : ℝ, ∀ᶠ x in 𝓝 (0 : Plane),
      logDet (g.saddle x) - logDet (e.saddle x)/2 = c + (g.energy x - e.energy x/2) + ∑ p, -(logDet (U p x))/2 := by
  obtain ⟨cg,hg⟩ := hg.factor (.inl g.d.regular)
  obtain ⟨ce,he⟩ := he.factor (.inl e.d.regular); refine ⟨cg-ce/2,?_⟩
  filter_upwards [hg,he] with x h₁ h₂
  have h (p) := spectator_cancel (U := U p x) (h₁.2.2 p) (h₂.2.2 p)
  simp only [Correction.energy,g.d.log_bare,e.d.log_bare,h₁.1,h₂.1,← h, Finset.sum_sub_distrib,← Finset.sum_div]
  ring
end

section
open scoped Kronecker
section
variable {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]

theorem fourier_unit {F : Matrix P P ℂ} (h : Fᴴ * F = (Fintype.card P : ℝ) • (1 : Matrix P P ℂ)) : IsUnit F := by
  rw [← Complex.coe_smul] at h
  have ht := congrArg det h; rw [det_mul,det_smul,det_one,mul_one] at ht
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hz
  rw [hz,mul_zero] at ht; exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ht.symm

end

variable {P K : Type} [Fintype P] [DecidableEq P] [Fintype K] [DecidableEq K] {F : Matrix P P ℂ} {I : Type}
  {J : P → Type} {A : Plane → Matrix I I ℂ} {B : (p : P) → Plane → Matrix (J p) (J p) ℂ}

/-! Extract the determinant splitting from a scalar equality for each
column. After the first transform, one can choose separate left and
right changes in each momentum, e.g. the mesh weights. -/
noncomputable abbrev Tile (K : Type) := Matrix K K ℂ

noncomputable def expand (K : Type) [DecidableEq K] (F : Matrix P P ℂ) := (1 : Matrix K K ℂ) ⊗ₖ F

theorem waves_intertwine (H : Matrix (K × P) (K × P) ℂ) (D : P → Tile K) (h : ∀ (i j : K) (t p : P),
    (∑ y, H (i,t) (j,y) * F y p) = F t p * D p i j) : H * expand K F = expand K F * blockDiagonal D := by
  ext ⟨i,t⟩ ⟨j,p⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,expand,Matrix.kronecker_apply,Matrix.one_apply,
    blockDiagonal_apply,ite_mul,zero_mul,mul_ite,mul_zero,one_mul]
  simp [Finset.sum_ite_irrel, h]

theorem diagonal_unit (D : P → Tile K) (h : ∀ p, IsUnit (D p)) : IsUnit (blockDiagonal D) := by
  exact (Pi.isUnit_iff.mpr h).map (blockDiagonalRingHom K P ℂ)

end

variable {P X I : Type} [Fintype P] [DecidableEq P]
    [AddCommGroup X] [Fintype X] {K : Type} [Fintype K] [DecidableEq K] {J : P → Type}
    {A : Plane → Matrix I I ℂ} {B : (p : P) → Plane → Matrix (J p) (J p) ℂ}

/-! Block translation invariance reduces the entire matrix calculation
to a single row of cells, with one test wave per polarization. -/
def PeriodicRows (e : K × X ≃ I) (H : Matrix I I ℂ) : Prop := ∀ i j y t, H (e (i,t)) (e (j,y+t)) = H (e (i,0)) (e (j,y))

noncomputable def blockRow (e : K × X ≃ I) (ψ : X → ℂ) (H : Matrix I I ℂ) : Tile K :=
  Matrix.of fun i j => ∑ y, H (e (i,0)) (e (j,y)) * ψ y

omit [Fintype K] [DecidableEq K] in
theorem PeriodicRows.column {e : K × X ≃ I} {H : Matrix I I ℂ} (h : PeriodicRows e H) (ψ : X → ℂ) (hw : ∀ x y,
    ψ (x+y) = ψ x * ψ y) (i j : K) (t : X) : (∑ y, H (e (i,t)) (e (j,y)) * ψ y) = ψ t * blockRow e ψ H i j := by
  rw [← Equiv.sum_comp (Equiv.addRight t),blockRow,of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_; simp only [Equiv.coe_addRight,h i j,hw]; ring

theorem split_by_row (v : P ≃ X) (e : K × X ≃ I) (ψ : P → X → ℂ) (hw : IsUnit (Matrix.of fun x p => ψ p (v x)))
    (hadd : ∀ p x y, ψ p (x+y) = ψ p x * ψ p y) (S T : P → Tile K) (hu : ∀ p, IsUnit (S p) ∧ IsUnit (T p))
    (hh : ∀ᶠ x in 𝓝 (0 : Plane), PeriodicRows e (A x)) : Splits A (fun p x => S p * blockRow e (ψ p) (A x) * T p) := by
  let u := (Equiv.prodCongr (Equiv.refl K) v).trans e
  let F := Matrix.of fun x p => ψ p (v x)
  have he : IsUnit (expand K F) := by
    rw [isUnit_iff_isUnit_det,expand,det_kronecker,det_one,one_pow,one_mul]
    exact ((isUnit_iff_isUnit_det F).mp hw).pow _
  refine ⟨K,inferInstance,inferInstance,u.symm,fun _ => Equiv.refl _,
    blockDiagonal S * (expand K F)⁻¹,expand K F * blockDiagonal T, (diagonal_unit S (fun p => (hu p).1)).mul
    (Matrix.isUnit_nonsing_inv_iff.mpr he), he.mul (diagonal_unit T (fun p => (hu p).2)),?_⟩
  filter_upwards [hh] with x hx
  let D := fun p => blockRow e (ψ p) (A x)
  have hi := waves_intertwine (F := F) (reindex u.symm u.symm (A x)) D fun i j t p =>
    (Equiv.sum_comp v (fun y => A x (e (i,v t)) (e (j,y)) * ψ p y)).trans (hx.column (ψ p) (hadd p) i j (v t))
  simp only [reindex_refl_refl]
  rw [blockDiagonal_mul,blockDiagonal_mul S D,← Matrix.mul_assoc,
      Matrix.mul_assoc _ (reindex u.symm u.symm (A x)),hi,← Matrix.mul_assoc _ (expand K F),
      Matrix.mul_assoc _ _ (expand K F),nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp he),mul_one]

theorem Splits.congr {B' : (p : P) → Plane → Matrix (J p) (J p) ℂ}
    (h : Splits A B) (he : ∀ p, ∀ᶠ x in 𝓝 0, B' p x = B p x) : Splits A B' := by
  obtain ⟨D,f,d,e,q,S,T,hS,hT,h⟩ := h
  refine ⟨D,f,d,e,q,S,T,hS,hT,?_⟩; filter_upwards [h,eventually_all.mpr he] with x hx hh
  simpa only [hh] using hx
end HelixRank
end
