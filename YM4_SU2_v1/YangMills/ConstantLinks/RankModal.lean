import YangMills.ConstantLinks.ModeFourierTransfer

noncomputable section

open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace YangMills.Construction.RunningCouplingSlope.Helix
open Matrix Filter Topology HelixRank
section
variable {A B C S I J K : Type} [AddCommGroup S] {u : A × S ≃ I} {v : B × S ≃ J} {w : C × S ≃ K} {ψ : S → ℂ}

noncomputable def shiftedCells (u : A × S ≃ I) (v : B × S ≃ J) (X : Matrix I J ℂ) :=
  ∀ i j t s, X (u (i,t)) (v (j,s+t)) = X (u (i,0)) (v (j,s))

theorem shiftedCells.translate {X : Matrix I J ℂ} (h : shiftedCells u v X) (i : A) (j : B) (x y t : S) :
    X (u (i,x+t)) (v (j,y+t)) = X (u (i,x)) (v (j,y)) := by
  have he := (h i j (x+t) (y-x)).trans (h i j x (y-x)).symm; rwa [← add_assoc,sub_add_cancel] at he

theorem shiftedCells.adjoint {X : Matrix I J ℂ} (h : shiftedCells u v X) : shiftedCells v u Xᴴ := by
  intro i j t s; have he := h.translate j i s 0 t
  rw [zero_add] at he; exact congrArg star he

variable [Fintype S]

noncomputable def waveRow (u : A × S ≃ I) (v : B × S ≃ J) (X : Matrix I J ℂ) (ψ : S → ℂ) :=
  Matrix.of fun i j => ∑ t, X (u (i,0)) (v (j,t)) * ψ t

/-- Translation of a row only changes the Fourier phase. -/
theorem shiftedCells.row_sum {X : Matrix I J ℂ} (hX : shiftedCells u v X) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (i j t) :
    (∑ s, X (u (i,t)) (v (j,s)) * ψ s) = ψ t * waveRow u v X ψ i j := by
  rw [← Equiv.sum_comp (Equiv.addRight t),waveRow,of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Equiv.coe_addRight,hX i j t s,hw]; ring

section
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-! A periodic rectangular matrix acts isometrically on one mode
up to the action of its first-row transform. Compressing a jet to
a mode therefore keeps the same bound for every derivative. -/
noncomputable def embedMode (u : A × S ≃ I) (ψ : S → ℂ) : Matrix I A ℂ :=
  Matrix.of fun i j => if (u.symm i).1 = j then
    (Real.sqrt (Fintype.card S))⁻¹ • ψ (u.symm i).2 else 0

omit [DecidableEq I] in
theorem embedMode_iso (u : A × S ≃ I) (hψ : ∀ x, ‖ψ x‖ = 1) : (embedMode u ψ)ᴴ * embedMode u ψ = 1 := by
  have hn : (0:ℝ) < Fintype.card S := by positivity
  ext i j; rw [Matrix.mul_apply,← Equiv.sum_comp u,Fintype.sum_prod_type]
  by_cases he : i = j
  · subst j
    have hs (x : S) : conj ((Real.sqrt (Fintype.card S))⁻¹ • ψ x) *
        ((Real.sqrt (Fintype.card S))⁻¹ • ψ x) = ((Fintype.card S : ℂ))⁻¹ := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_smul,hψ,mul_one,
        Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hn.le]
      simp
    simp only [Complex.real_smul,Complex.ofReal_inv,map_mul,map_inv₀,Complex.conj_ofReal] at hs
    simp [embedMode,hs,apply_ite (starRingEnd ℂ),ite_mul,nsmul_eq_mul]
  · simp [embedMode,he,Ne.symm he,apply_ite (starRingEnd ℂ),ite_mul]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem embedMode_intertwine {X : Matrix I J ℂ} (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (hX : shiftedCells u v X) :
    X * embedMode v ψ = embedMode u ψ * waveRow u v X ψ := by
  ext r j; obtain ⟨⟨i,t⟩,rfl⟩ := u.surjective r
  rw [Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [embedMode,of_apply,Equiv.symm_apply_apply,mul_ite,ite_mul,
    mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_smul_comm,← Finset.smul_sum, hX.row_sum hw,smul_mul_assoc]

theorem norm_compression {P : Matrix A I ℂ} {Q : Matrix J B ℂ}
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (M : Matrix I J ℂ) : ‖P * (M * Q)‖ ≤ ‖M‖ := by
  refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans ?_)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)

theorem compress_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : E → Matrix I J ℂ} {Y : E → Matrix A B ℂ} {k : ℕ} {C : ℝ} (hX : Jet X k C) (P : Matrix I A ℂ)
    (Q : Matrix J B ℂ) (hp : Pᴴ * P = 1) (hq : Qᴴ * Q = 1) (he : ∀ᶠ x in 𝓝 (0:E), X x * Q = P * Y x) : Jet Y k C := by
  let T := ((matrixProduct A I B).1 Pᴴ).comp ((matrixProduct I J B).1.flip Q)
  have hb := hX.contract T.toLinearMap
    (fun M => norm_compression ((Matrix.l2_opNorm_conjTranspose P).le.trans (iso_bound hp)) (iso_bound hq) M)
  suffices hh : Y =ᶠ[𝓝 0] fun x => T (X x) from hb.congr hh
  filter_upwards [he] with x hx
  change Y x = Pᴴ * (X x * Q); rw [hx,← Matrix.mul_assoc,hp,Matrix.one_mul]

theorem waveRow_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Matrix I J ℂ} {k : ℕ} {C : ℝ}
    (hX : Jet X k C) (hψ : ∀ x, ‖ψ x‖ = 1) (hw : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ᶠ z in 𝓝 0, shiftedCells u v (X z)) : Jet (fun z => waveRow u v (X z) ψ) k C :=
  compress_jet hX _ _ (embedMode_iso u hψ) (embedMode_iso v hψ) (hp.mono fun _ hz => embedMode_intertwine hw hz)
end

/-! Rectangular mode extraction respects adjoints and products. -/
theorem shiftedCells.mul [Fintype B] [Fintype J] {X : Matrix I J ℂ} {Y : Matrix J K ℂ}
    (hX : shiftedCells u v X) (hY : shiftedCells v w Y) : shiftedCells u w (X * Y) := by
  intro i j t s; simp only [Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [← Equiv.sum_comp (Equiv.addRight t)]
  exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hX i b t y) (hY.translate b j y s t)

theorem waveRow_adjoint {X : Matrix I J ℂ} (h : shiftedCells u v X) (hψ : ∀ x, conj (ψ (-x)) = ψ x) :
    waveRow v u Xᴴ ψ = (waveRow u v X ψ)ᴴ := by
  ext i j
  rw [waveRow,of_apply,Matrix.conjTranspose_apply,waveRow,of_apply, star_sum,← Equiv.sum_comp (Equiv.neg S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he := h j i (-s) s; rw [add_neg_cancel] at he
  simp only [Equiv.neg_apply,Matrix.conjTranspose_apply,he,Complex.star_def,map_mul]
  rw [← hψ s,Complex.conj_conj]

theorem waveRow_product [Fintype B] [Fintype J] {Y : Matrix J K ℂ} (X : Matrix I J ℂ) (hY : shiftedCells v w Y)
    (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) : waveRow u w (X*Y) ψ = waveRow u v X ψ * waveRow v w Y ψ := by
  ext i j; rw [Matrix.mul_apply]
  simp only [waveRow,of_apply,Matrix.mul_apply,← Equiv.sum_comp v,Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]; exact congrArg (X (u (i,0)) (v (b,t)) * ·) (hY.row_sum hw b j t)

/-! The rescaled row factors of a projected quadratic form. -/
noncomputable def residualFactor [Fintype A] [Fintype B] (R : Matrix A B ℂ) (Y : Matrix A C ℂ) := Yᴴ + Yᴴ - Yᴴ * R * Rᴴ

theorem waveRow_smul (r : ℝ) (X : Matrix I J ℂ) : waveRow u v (r • X) ψ = r • waveRow u v X ψ := by
  ext i j; simp only [waveRow,of_apply,Matrix.smul_apply,smul_mul_assoc,Finset.smul_sum]

theorem waveRow_difference (X Y : Matrix I J ℂ) :
    waveRow u v (X+X-Y) ψ = waveRow u v X ψ + waveRow u v X ψ - waveRow u v Y ψ := by
  ext i j
  simp only [waveRow,of_apply,Matrix.add_apply,Matrix.sub_apply,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
variable [Fintype A] [Fintype B] [Fintype I] [Fintype J]

theorem shiftedCells.residual {R : Matrix I J ℂ} {Z : Matrix I K ℂ}
    (hR : shiftedCells u v R) (hZ : shiftedCells u w Z) : shiftedCells w w (residualFactor R Z * Z) := by
  refine shiftedCells.mul (@fun i j t s => ?_) hZ
  simp only [residualFactor,Matrix.sub_apply,Matrix.add_apply,hZ.adjoint i j t s,
    ((hZ.adjoint.mul hR).mul hR.adjoint) i j t s]

theorem projected_row {R : Matrix I J ℂ} {D : Matrix J K ℂ} (hR : shiftedCells u v R) (hD : shiftedCells v w D)
    (hw : ∀ x y, ψ (x+y) = ψ x * ψ y) (hc : ∀ x, conj (ψ (-x)) = ψ x) :
    let T := waveRow u v R ψ; let Z := T * waveRow v w D ψ
    waveRow w w (residualFactor R (R*D) * (R*D)) ψ = residualFactor T Z * Z := by
  dsimp only
  simp only [waveRow_product _ (hR.mul hD) hw,residualFactor,waveRow_difference,
    waveRow_product _ hR.adjoint hw,waveRow_product _ hR hw,waveRow_adjoint hR hc,
    waveRow_adjoint (hR.mul hD) hc,waveRow_product _ hD hw]
variable [DecidableEq A] [DecidableEq B] [Fintype C] [DecidableEq C]

theorem residual_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {M N : ℝ} {R : E → Matrix A B ℂ} {Y : E → Matrix A C ℂ} (hr : Jet R r M) (hy : Jet Y r N) :
    Jet (fun x => residualFactor (R x) (Y x)) r (N+N+2^r*(2^r*N*M)*M) :=
  by simpa only [residualFactor,sub_eq_add_neg,Pi.add_def,Pi.neg_def] using
    (hy.adjoint.add hy.adjoint).add (((hy.adjoint.matMul hr).matMul hr.adjoint).neg)
end

namespace Modal
open FlatMode Tower
section
variable {P A I S : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    [Fintype A] [Fintype I] [Fintype S] [AddCommGroup S]

/-! The top-site Fourier basis is unitary after normalization. Thus
independent bounds for the first rows imply the same bound upstairs. -/
abbrev Vec (X : Type) := EuclideanSpace ℂ X
def factor (P : Type) [Fintype P] : ℝ := (Real.sqrt (Fintype.card P))⁻¹

theorem normalized {F : Matrix P P ℂ} (hw : Fᴴ * F = (Fintype.card P : ℝ) • (1 : Matrix P P ℂ)) :
    (factor P • F)ᴴ * (factor P • F) = 1 := by
  rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,hw,smul_smul,smul_smul]
  have hp : 0 < (Fintype.card P:ℝ) := by positivity
  rw [← sq,factor,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',one_smul]

omit [Nonempty P] in
theorem norm_unitary {U : Matrix P P ℂ} (hu : Uᴴ * U = 1) (x : Vec P) : ‖U.toEuclideanLin x‖ = ‖x‖ := by
  refine (Matrix.toEuclideanCLM (𝕜 := ℂ) U).norm_map_iff_adjoint_comp_self.mpr ?_ x
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) U) * Matrix.toEuclideanCLM (𝕜 := ℂ) U = 1
  rw [← map_star,← map_mul,show star U * U = 1 from hu,map_one]

def basis (v : P ≃ S) (ψ : P → S → ℂ) := factor P • (Matrix.of fun x p => ψ p (v x))
end

variable {P A I S : Type} [Fintype P] [DecidableEq P] [Fintype A] [Fintype I]
    [Fintype S] [AddCommGroup S] [DecidableEq A] [DecidableEq I]

/-- The mode embeddings used for compression already resolve the identity.
Apply Parseval to the top-site coordinate for each internal index. -/
theorem parseval (u : A × S ≃ I) (v : P ≃ S) (ψ : P → S → ℂ) (hu : (basis v ψ)ᴴ * basis v ψ = 1) (x : Vec I) :
    ‖x‖^2 = ∑ p, ‖((embedMode u (ψ p))ᴴ).toEuclideanLin x‖^2 := by
  have ht : ((basis v ψ)ᴴ)ᴴ * (basis v ψ)ᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mpr hu]
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← Equiv.sum_comp u,Fintype.sum_prod_type,Finset.sum_comm
    (f:=fun p i => ‖((embedMode u (ψ p))ᴴ).toEuclideanLin x i‖^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let y : Vec P := WithLp.toLp 2 fun t => x (u (i,v t))
  have he (p) : ((embedMode u (ψ p))ᴴ).toEuclideanLin x i = ((basis v ψ)ᴴ).toEuclideanLin y p := by
    change ((embedMode u (ψ p))ᴴ *ᵥ x.ofLp) i = ((basis v ψ)ᴴ *ᵥ y.ofLp) p
    rw [mulVec,dotProduct,← Equiv.sum_comp u,Fintype.sum_prod_type,Fintype.sum_eq_single i]
    · rw [← Equiv.sum_comp v]
      simp only [conjTranspose_apply,embedMode,of_apply,Equiv.symm_apply_apply,eq_self,if_true,
        mulVec,dotProduct,basis,Matrix.smul_apply,factor,Fintype.card_congr v] <;> rfl
    · intro j hji; simp [embedMode,hji]
  have hn := congrArg (fun t : ℝ => t^2) (norm_unitary ht y).symm
  rw [← Equiv.sum_comp v]; simp only [he]; simpa only [EuclideanSpace.norm_sq_eq] using hn

/-! Project the full operator onto each mode before estimating its inverse. -/
theorem transfer (u : A × S ≃ I) (v : P ≃ S) (ψ : P → S → ℂ) (hw : ∀ p x y, ψ p (x+y) = ψ p x * ψ p y) (hw' : ∀ p x,
    conj (ψ p (-x)) = ψ p x) (hu : (basis v ψ)ᴴ * basis v ψ = 1) (H : Matrix I I ℂ) (hp : PeriodicRows u H) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ p, IsUnit (blockRow u (ψ p) H) ∧ ‖(blockRow u (ψ p) H)⁻¹‖ ≤ C) : IsUnit H ∧ ‖H⁻¹‖ ≤ C := by
  rw [isUnit_iff_isUnit_det]; apply matrix_fields hC; intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [parseval u v ψ hu x,mul_pow,parseval u v ψ hu (H.toEuclideanLin x),Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  let M := blockRow u (ψ p) H; let E := embedMode u (ψ p)
  have h : shiftedCells u u H := fun i j t s => hp i j s t
  have hi : Eᴴ * H = M * Eᴴ := by
    have ht := congrArg Matrix.conjTranspose (embedMode_intertwine (u:=u) (v:=u) (X:=Hᴴ) (hw p) h.adjoint)
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
      waveRow_adjoint h (hw' p),conjTranspose_conjTranspose] at ht
  have he : (M⁻¹).toEuclideanLin ((Eᴴ).toEuclideanLin (H.toEuclideanLin x)) = (Eᴴ).toEuclideanLin x := by
    change WithLp.toLp 2 (M⁻¹ *ᵥ (Eᴴ *ᵥ (H *ᵥ x.ofLp))) = _
    rw [mulVec_mulVec x.ofLp Eᴴ H,hi,mulVec_mulVec,← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hb p).1),Matrix.one_mul] <;> rfl
  rw [← mul_pow]; apply pow_le_pow_left₀ (norm_nonneg _)
  exact (congrArg norm he.symm).le.trans ((l2_opNorm_mulVec M⁻¹ _).trans
    (mul_le_mul_of_nonneg_right (hb p).2 (norm_nonneg _)))
end Modal

namespace NoiseJet
open Tower
variable {ι : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {k L : ℕ}

/-! Each level injects a unit block into the response, while earlier
contributions are contracted by the inverse blocking factor. -/
abbrev Slot (ι : ℕ → Type) (k : ℕ) := Σ i : Fin k, ι (i.val + 1)

def inject (ι : ℕ → Type) [∀ i, DecidableEq (ι i)] (i : Fin k) : Matrix (ι (i.val + 1)) (Slot ι k) ℂ :=
  Matrix.of fun b c => if c = ⟨i,b⟩ then 1 else 0

def gram {X Y : Type} [Fintype Y] [DecidableEq Y] (w : Y → ℂ) (R : Matrix X Y ℂ) := R * diagonal w * Rᴴ

theorem inject_iso (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (i : Fin k) : inject ι i * (inject ι i)ᴴ = 1 := by
  ext b c; rw [Matrix.mul_apply]
  by_cases he : b = c
  · subst c; simp [inject]
  · simp [inject,he,Ne.symm he]

theorem inject_bound (ι : ℕ → Type) [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (i : Fin k) : ‖inject ι i‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_conjTranspose]
  apply iso_bound; rw [conjTranspose_conjTranspose, inject_iso]

variable {r : ℕ} {C : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem response_jet (hL : 1 < L) (hC : 0 ≤ C) (Q : ∀ j, E → Matrix (ι (j+1)) (ι j) ℂ) (R : ∀ j, E → Matrix (ι j)
    (Slot ι k) ℂ) (hq : ∀ j < k, Step (Q j) r (C * meshAt L k j)) (hr : ∀ᶠ x in 𝓝 0, R 0 x = 0 ∧ ∀ j, ∀ h : j < k, R
    (j+1) x = (L:ℝ)⁻¹ • (Q j x * R j x) + inject ι ⟨j,h⟩) : Jet (R k) r (2 * Real.exp (2^r * (C / (L - (1:ℝ))))) := by
  let cost (i : ℕ) := C * meshAt L k i
  have hl : 2 ≤ (L:ℝ) := by exact_mod_cast hL
  have bound (j : ℕ) (hj : j ≤ k) : Jet (R j) r (2 * Real.exp (2^r * ∑ i ∈ Finset.range j, cost i)) := by
    induction j with
    | zero =>
      refine ((constant (E := E) (n := r) (0 : Matrix (ι 0) (Slot ι k) ℂ)).mono
        (by rw [norm_zero]; positivity)).congr (hr.mono fun x hx => hx.1)
    | succ j ih =>
      have hjk : j < k := hj; have hp := ((hq j hjk).mul (ih hjk.le)).scale (a := (L:ℝ)⁻¹) (by positivity)
      refine ((hp.add (constant (inject ι ⟨j,hjk⟩))).mono ?_).congr (hr.mono fun x hx => hx.2 j hjk)
      rw [Finset.sum_range_succ]; let t := ∑ i ∈ Finset.range j, cost i
      have ht : 0 ≤ t := Finset.sum_nonneg fun i hi => (hq i (Nat.lt_trans (Finset.mem_range.mp hi) hjk)).change.nonneg
      have hwj : 0 ≤ cost j := (hq j hjk).change.nonneg
      have he := Real.one_le_exp (show 0 ≤ 2^r * (t + cost j) by positivity)
      refine (add_le_add ?_ ((inject_bound ι ⟨j,hjk⟩).trans he)).trans_eq (two_mul _).symm
      rw [inv_mul_le_iff₀ (by positivity),mul_add,Real.exp_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
      change Real.exp (2^r * cost j) * (2 * Real.exp (2^r * t)) ≤ _; exact le_of_eq (by ring)
  exact (bound k le_rfl).mono (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mesh_cost hL hC k) (by positivity)))
    (by positivity))
end NoiseJet

variable {I J K T E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [Fintype K] [Fintype T]

/-! The equal weights on either side act on the two divergence factors. -/
omit [Fintype T] in
theorem residual_weight (R : Matrix I J ℂ) (D : Matrix J K ℂ) (W : Matrix K T ℂ) :
    Wᴴ * (residualFactor R (R * D) * (R * D)) * W = residualFactor R (R * (D * W)) * (R * (D * W)) := by
  simp only [residualFactor,Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.add_mul,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add]
end YangMills.Construction.RunningCouplingSlope.Helix
end
