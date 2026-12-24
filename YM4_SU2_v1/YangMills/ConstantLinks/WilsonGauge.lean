import YangMills.ConstantLinks.WilsonSymbol

noncomputable section

open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli
open Matrix WilsonTrace.Angular Matrices Tower PeriodicLattice TheStatementsProvedTogether
open Wilson (tr)
open SmoothChain InfiniteLattice

section
open WilsonJacobi

/-- A Pauli colour vector, and one such vector for each axis. -/
abbrev Col := Fin 3 → ℂ
abbrev Ray := Fin 4 → Col

/-! Plaquette cost after expTwist along an arbitrary color field.
The scalar result is a sum over four diagonal and six ordered pairs. -/
def pairing (θ φ : ℝ) (p q : Col) := (p ⬝ᵥ (T θ φ *ᵥ q)).re

theorem pairing_tr (θ φ : ℝ) (p q : Col) : pairing θ φ p q = -tr (color p * color q * loop θ φ) := by
  have et (X : ComplexMatrix2) : (-ComplexMatrix2.halfTrace X).re = -tr X := by
    change (-((1/2:ℂ) * Matrix.trace X)).re = -((1/2:ℝ) * (Matrix.trace X).re)
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.neg_re,Complex.re_ofReal_mul]
  exact (congrArg Complex.re (face_spin θ φ p q).symm).trans (et _)

theorem pairing_self (θ φ : ℝ) (p : Col) : pairing θ φ p p = (p ⬝ᵥ (alpha θ φ *ᵥ p)).re := by
  apply congrArg Complex.re; simp [T,alpha,N,mulVec,dotProduct,Fin.sum_univ_three]; ring

def six (θ φ : ℝ) (p q u v : Col) : ℝ := pairing θ φ p p + pairing θ φ q q + pairing θ φ u u + pairing θ φ v v +
    2 * (pairing θ φ p q + pairing θ φ p u + pairing θ φ p v + pairing θ φ q u + pairing θ φ q v + pairing θ φ u v)

def inserted (θ φ : ℝ) (p q u v : Col) :=
  six θ φ p (rx (s θ) (r θ) *ᵥ q) (-(F θ φ * ry (s φ) (r φ)) *ᵥ u) (-(F θ φ) *ᵥ v)

theorem insertion_eq (θ φ : ℝ) (p q u v : Col) :
    deriv (deriv (price (A θ) (B φ) p q u v)) 0 = inserted θ φ p q u v := by
  rw [price_second]; simp only [ordered,inserted,six,pairing_tr,two_mul,add_mul,map_add]; abel

def generator (p : Col) : ComplexMatrix2 := (-Complex.I) • color p
theorem twist_eq (t : ℝ) (p : Col) :
    ComplexMatrix2.matExp (Complex.I • ((t:ℂ) • generator p)) = increment (color p) t := by
  rw [generator,smul_comm Complex.I (t:ℂ),smul_smul Complex.I (-Complex.I),mul_neg,Complex.I_mul_I,neg_neg,one_smul,
    Complex.coe_smul]
  rfl

/-! Polarization of the active face. The bilinear form is complex
bilinear. Its real part is the real Hessian on real fields. -/
abbrev Mat := WilsonTrace.Color ℂ

def paired (a t : Mat) (p q u v x y z w : Col) : ℂ := p ⬝ᵥ (a *ᵥ x + t *ᵥ y + t *ᵥ z + t *ᵥ w) +
    q ⬝ᵥ (tᵀ *ᵥ x + a *ᵥ y + t *ᵥ z + t *ᵥ w) + u ⬝ᵥ (tᵀ *ᵥ x + tᵀ *ᵥ y + a *ᵥ z + t *ᵥ w) +
    v ⬝ᵥ (tᵀ *ᵥ x + tᵀ *ᵥ y + tᵀ *ᵥ z + a *ᵥ w)

theorem trans_dot (m : Mat) (x y : Col) : x ⬝ᵥ (mᵀ *ᵥ y) = y ⬝ᵥ (m *ᵥ x) := by
  rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec]

theorem paired_symm (a t : Mat) (ha : aᵀ = a) (p q u v x y z w : Col) :
    paired a t p q u v x y z w = paired a t x y z w p q u v := by
  have h (x y : Col) : x ⬝ᵥ (a *ᵥ y) = y ⬝ᵥ (a *ᵥ x) := by simpa only [ha] using trans_dot a x y
  simp only [paired,dotProduct_add,trans_dot]; rw [h p x,h q y,h u z,h v w]; abel

theorem paired_diag (θ φ : ℝ) (p q u v : Col) : (paired (alpha θ φ) (T θ φ) p q u v p q u v).re = six θ φ p q u v := by
  simp only [paired,dotProduct_add,trans_dot,Complex.add_re,six,pairing_self,two_mul]
  unfold pairing; abel

theorem paired_plus (a t : Mat) (ha : aᵀ = a) (p q u v x y z w : Col) : paired a t (p+x) (q+y) (u+z) (v+w) (p+x)
    (q+y) (u+z) (v+w) = paired a t p q u v p q u v + paired a t x y z w x y z w + 2 * paired a t p q u v x y z w := by
  rw [show 2 * paired a t p q u v x y z w =
      paired a t p q u v x y z w + paired a t x y z w p q u v by
    rw [two_mul, paired_symm a t ha p q u v x y z w]]
  simp only [paired,add_dotProduct,mulVec_add,dotProduct_add]; abel

def activePair (θ φ : ℝ) (p q u v x y z w : Col) :=
  let J := rx (s θ) (r θ)
  let K := -(F θ φ * ry (s φ) (r φ)); let G := -F θ φ
  paired (alpha θ φ) (T θ φ) p (J *ᵥ q) (K *ᵥ u) (G *ᵥ v)
    x (J *ᵥ y) (K *ᵥ z) (G *ᵥ w)

theorem inserted_plus (θ φ : ℝ) (p q u v x y z w : Col) : inserted θ φ (p+x) (q+y) (u+z) (v+w) =
      inserted θ φ p q u v + inserted θ φ x y z w + 2*(activePair θ φ p q u v x y z w).re := by
  simp only [inserted,activePair,mulVec_add,← paired_diag]
  rw [paired_plus _ _ (by simp [alpha])]; simp [two_mul]

section
variable {I : Type} [AddCommGroup I] [Fintype I]

/-! Move the two forward translations of an active plaquette off an
arbitrary test field onto a single plane wave. -/
theorem pull_shift (ψ : I → ℂ) (d : I) (u : ℂ) (hu : u ≠ 0) (he : ∀ i, ψ (i+d) = u * ψ i)
    (m : Mat) (f : I → Col) (z : Col) : ∑ i, ψ i * ((m *ᵥ f (i+d)) ⬝ᵥ z) = ∑ i, ψ i * (f i ⬝ᵥ ((u⁻¹ • mᵀ) *ᵥ z)) := by
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => ψ i * (f i ⬝ᵥ ((u⁻¹ • mᵀ) *ᵥ z)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,he,smul_mulVec,dotProduct_smul,smul_eq_mul,trans_dot]
  rw [dotProduct_comm (m *ᵥ _)]; field_simp

theorem paired_scale (a t : Mat) (p q r w x y z h : Col) (l : ℂ) :
    paired a t p q r w (l • x) (l • y) (l • z) (l • h) = l * paired a t p q r w x y z h := by
  simp only [paired,mulVec_smul,← smul_add,dotProduct_smul,smul_eq_mul,mul_add]

def pull0 (a t J _Jr K Kr G _Gr : Mat) (p q : Col) := (a *ᵥ p + t *ᵥ (J *ᵥ q) + t *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q)) +
    Kr *ᵥ (tᵀ *ᵥ p + tᵀ *ᵥ (J *ᵥ q) + a *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q))

def pull1 (a t J Jr K _Kr G Gr : Mat) (p q : Col) := Jr *ᵥ (tᵀ *ᵥ p + a *ᵥ (J *ᵥ q) + t *ᵥ (K *ᵥ p) + t *ᵥ (G *ᵥ q)) +
    Gr *ᵥ (tᵀ *ᵥ p + tᵀ *ᵥ (J *ᵥ q) + tᵀ *ᵥ (K *ᵥ p) + a *ᵥ (G *ᵥ q))

theorem pull_paired (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hd : ∀ i, ψ (i+d) = u * ψ i)
    (he : ∀ i, ψ (i+e) = v * ψ i) (a t J K G : Mat) (f g : I → Col) (p q : Col) : ∑ i, paired a t
    (f i) (J *ᵥ g (i+d)) (K *ᵥ f (i+e)) (G *ᵥ g i) (ψ i • p) (J *ᵥ (ψ (i+d) • q)) (K *ᵥ (ψ (i+e) • p))
    (G *ᵥ (ψ i • q)) = ∑ i, ψ i * (f i ⬝ᵥ pull0 a t (u • J) (u⁻¹ • Jᵀ) (v • K) (v⁻¹ • Kᵀ) G Gᵀ p q +
    g i ⬝ᵥ pull1 a t (u • J) (u⁻¹ • Jᵀ) (v • K) (v⁻¹ • Kᵀ) G Gᵀ p q) := by
  have hj (i) : J *ᵥ (ψ (i+d) • q) = ψ i • ((u • J) *ᵥ q) := by rw [hd,mulVec_smul,smul_mulVec,smul_smul,mul_comm]
  have hk (i) : K *ᵥ (ψ (i+e) • p) = ψ i • ((v • K) *ᵥ p) := by rw [he,mulVec_smul,smul_mulVec,smul_smul,mul_comm]
  simp only [hj,hk,mulVec_smul G,paired_scale]
  simp only [paired,pull0,pull1,dotProduct_add,mul_add,Finset.sum_add_distrib]
  simp only [pull_shift ψ d u hu hd J g,pull_shift ψ e v hv he K f]
  simp only [mulVec_add,dotProduct_add,mul_add,Finset.sum_add_distrib,trans_dot G]
  simp only [dotProduct_comm (G *ᵥ _)]; abel

/-! A translated covariant curl square acts by the transverse projection
in a single plane-wave column. -/
def curlPair (D Dr E Er : Mat) (f g p q : Col) :=
  let w := D *ᵥ q - E *ᵥ p
  f ⬝ᵥ (-(Er *ᵥ w)) + g ⬝ᵥ (Dr *ᵥ w)

theorem curl_column (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : ∀ i, ψ (i+d) = u * ψ i) (he : ∀ i, ψ (i+e) = v * ψ i) (R : Mat) (f g : I → Col) (p q : Col) :
    ∑ i, (f i + R *ᵥ g (i+d) - f (i+e) - g i) ⬝ᵥ (ψ i • p + R *ᵥ (ψ (i+d) • q) - ψ (i+e) • p - ψ i • q) =
    ∑ i, ψ i * curlPair (u • R-1) (u⁻¹ • Rᵀ-1) (v • (1:Mat)-1) (v⁻¹ • (1:Mat)-1) (f i) (g i) p q := by
  let w := (u • R-1) *ᵥ q - (v • (1:Mat)-1) *ᵥ p
  have h (i) : ψ i • p + R *ᵥ (ψ (i+d) • q) - ψ (i+e) • p - ψ i • q = ψ i • w := by
    simp only [w,hd,he,mulVec_smul,sub_mulVec,smul_mulVec,one_mulVec,smul_sub,smul_smul,
      mul_comm u (ψ i),mul_comm v (ψ i)]
    abel
  have he' := pull_shift ψ e v hv he 1 f w; simp only [one_mulVec,transpose_one] at he'
  simp only [h,dotProduct_smul,smul_eq_mul,sub_dotProduct,add_dotProduct,
    mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [he',pull_shift ψ d u hu hd R g w]; unfold curlPair
  change _ = ∑ i, ψ i * (f i ⬝ᵥ (-((v⁻¹ • (1:Mat)-1) *ᵥ w)) + g i ⬝ᵥ ((u⁻¹ • Rᵀ-1) *ᵥ w))
  simp only [sub_mulVec,one_mulVec,dotProduct_neg,dotProduct_sub,mul_add,mul_sub,mul_neg,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  abel

theorem curl_rows (D Dr E Er : Mat) (hD : Dr*D=D*Dr) (hE : Er*E=E*Er)
    (h₁ : Er*D=D*Er) (h₂ : Dr*E=E*Dr) (f g p q : Col) :
    curlPair D Dr E Er f g p q = f ⬝ᵥ ((E*Er) *ᵥ p - (D*Er) *ᵥ q) + g ⬝ᵥ ((D*Dr) *ᵥ q - (E*Dr) *ᵥ p) := by
  simp only [curlPair,mulVec_sub,mulVec_mulVec,neg_sub,hD,hE,h₁,h₂]
end

/-! Orthogonality of each transported slot. Row and column phases are
reciprocals, so this also identifies the same-slot terms. -/
theorem adRep_orth (a b c d : ℂ) (h : a^2 + b^2 + c^2 + d^2 = 1) : (adRep a b c d)ᵀ * adRep a b c d = 1 := by
  suffices (adRep a b c d)ᵀ * adRep a b c d = (a^2+b^2+c^2+d^2)^2 • (1:Mat) by simpa [h] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adRep,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> ring

theorem F_orth (θ φ : ℝ) : (F θ φ)ᵀ * F θ φ = 1 := adRep_orth _ _ _ _ (unit_face θ φ)

theorem rxT (x y : ℂ) : (rx x y)ᵀ = rx (-x) y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rx]

theorem ryT (x y : ℂ) : (ry x y)ᵀ = ry (-x) y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ry]

theorem UT (u : ℂ) (θ : ℝ) : (U u θ)ᵀ = Ur u θ := by rw [U,Ur,transpose_smul,rxT]
theorem VT (v : ℂ) (φ : ℝ) : (V v φ)ᵀ = Vr v φ := by rw [V,Vr,transpose_smul,ryT]
theorem VrT (v : ℂ) (φ : ℝ) : (Vr v φ)ᵀ = V v φ := by rw [← VT,transpose_transpose]

theorem orth_alpha (M N : Mat) (h : M*N=1) (θ φ : ℝ) : M * (alpha θ φ * N) = alpha θ φ := by
  rw [alpha,Matrix.smul_mul,one_mul,Matrix.mul_smul,h]


/-! The two active rows after translating once. The rank-three
subtraction is the gauge term which is added back globally. -/
noncomputable def active0 (u v : ℂ) (θ φ : ℝ) (p q : Col) :=
  slot0 u u⁻¹ v v⁻¹ θ φ *ᵥ p + slot01 u v⁻¹ θ φ *ᵥ q - (U u θ-1) *ᵥ ((Ur u⁻¹ θ-1) *ᵥ p + (Vr v⁻¹ φ-1) *ᵥ q)
noncomputable def active1 (u v : ℂ) (θ φ : ℝ) (p q : Col) :=
  (slot01 u⁻¹ v θ φ)ᵀ *ᵥ p + slot1 u u⁻¹ v v⁻¹ θ φ *ᵥ q - (V v φ-1) *ᵥ ((Ur u⁻¹ θ-1) *ᵥ p + (Vr v⁻¹ φ-1) *ᵥ q)

theorem active0_eq (u v : ℂ) (hv : v ≠ 0) (θ φ : ℝ) (p q : Col) : pull0 (alpha θ φ) (T θ φ) (U u θ)
    (Ur u⁻¹ θ) (-(F θ φ * V v φ)) (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) (-F θ φ) (-(F θ φ)ᵀ) p q = active0 u v θ φ p q := by
  have ek : (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) * (-(F θ φ * V v φ)) = 1 := by
    rw [neg_mul_neg,mul_assoc,← mul_assoc _ (F θ φ),F_orth,one_mul]
    exact mul_eq_one_comm.mp (rotation_units v v⁻¹ φ (mul_inv_cancel₀ hv)).2
  simp only [pull0,active0,slot0,slot01,two_mul,add_mulVec,mulVec_add,mulVec_mulVec]; rw [orth_alpha _ _ ek]
  simp only [mul_assoc]; abel

theorem active1_eq (u v : ℂ) (hu : u ≠ 0) (θ φ : ℝ) (p q : Col) : pull1 (alpha θ φ) (T θ φ) (U u θ)
    (Ur u⁻¹ θ) (-(F θ φ * V v φ)) (-(Vr v⁻¹ φ * (F θ φ)ᵀ)) (-F θ φ) (-(F θ φ)ᵀ) p q = active1 u v θ φ p q := by
  have ej : Ur u⁻¹ θ * U u θ = 1 := mul_eq_one_comm.mp (rotation_units u u⁻¹ θ (mul_inv_cancel₀ hu)).1
  have eg : (-(F θ φ)ᵀ) * (-F θ φ) = 1 := by rw [neg_mul_neg,F_orth]
  simp only [pull1,active1,slot1,slot01,two_mul,transpose_add,transpose_sub,transpose_mul,
    transpose_neg,transpose_transpose,transpose_one,UT,VrT,add_mulVec,mulVec_add,mulVec_mulVec]
  rw [orth_alpha _ _ ej,orth_alpha _ _ eg]; simp only [mul_assoc]; abel

theorem active_column {I : Type} [AddCommGroup I] [Fintype I] (ψ : I → ℂ) (d e : I) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : ∀ i, ψ (i+d) = u * ψ i) (he : ∀ i, ψ (i+e) = v * ψ i) (θ φ : ℝ) (f g : I → Col) (p q : Col) :
    ∑ i, activePair θ φ (f i) (g (i+d)) (f (i+e)) (g i) (ψ i • p) (ψ (i+d) • q) (ψ (i+e) • p) (ψ i • q) =
    ∑ i, ψ i * (f i ⬝ᵥ active0 u v θ φ p q + g i ⬝ᵥ active1 u v θ φ p q) := by
  have h := pull_paired ψ d e u v hu hv hd he (alpha θ φ) (T θ φ)
    (rx (s θ) (r θ)) (-(F θ φ * ry (s φ) (r φ))) (-F θ φ) f g p q
  rw [transpose_neg,transpose_mul,transpose_neg,rxT,ryT,smul_neg,smul_neg, ← Matrix.mul_smul,← Matrix.smul_mul] at h
  simpa only [activePair,← active0_eq _ _ hv,← active1_eq _ _ hu,U,Ur,V,Vr] using h

local notation "M" => ComplexMatrix2


/-! All faces except 01 have trivial holonomy. Their entire second
variation is a covariant curl square. -/
def rot (θ φ : ℝ) (μ : Fin 4) : WilsonTrace.Color ℂ :=
  if μ = 0 then rx (s θ) (r θ) else if μ = 1 then ry (s φ) (r φ) else 1

theorem link_rotation (L k : ℕ) (x y : ℝ) (μ : Fin 4) (p : Col) : linkAxis L k x y μ *
    color p * (linkAxis L k x y μ)⁻¹ = color (rot (finestMesh L k*x) (finestMesh L k*y) μ *ᵥ p) := by
  unfold linkAxis rot
  split_ifs <;> simp [axis_A,axis_B,rotation_A,rotation_B]

theorem ordered_flat (X Y Z W : M) : tr (ordered X Y Z W) = tr ((X+Y+Z+W)*(X+Y+Z+W)) := by
  simp only [ordered,two_mul,add_mul,mul_add,map_add]
  rw [Wilson.cyclic Y X,Wilson.cyclic Z X,Wilson.cyclic Z Y,Wilson.cyclic W X, Wilson.cyclic W Y,Wilson.cyclic W Z]
  abel

theorem add_color (p q : Col) : color (p+q) = color p + color q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [color,rep] <;> ring

theorem trace_color (p : Col) : -tr (color p * color p) = (p ⬝ᵥ p).re := by
  change -((1/2:ℝ) * (Matrix.trace (color p * color p)).re) = _; unfold color; rw [rep_mul]
  simp [rep,Matrix.trace_fin_two,dotProduct,Fin.sum_univ_three]; ring

theorem flatPrice_second (J : M) (hj : IsUnit J) (p q u v f : Col) (hf : J * color q * J⁻¹ = color f) :
    deriv (deriv (price J 1 p q u v)) 0 = ((p+f-u-v) ⬝ᵥ (p+f-u-v)).re := by
  have h1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det _).mp hj)
  have he : price J 1 p q u v = fun t =>
      1 - tr (increment (color p) t * increment (color f) t *
        increment (-color u) t * increment (-color v) t * (1:M)) := funext fun t => by
    unfold price; rw [change_word J 1 _ _ _ _ hj isUnit_one]; simp [hf,h1]
  rw [he,local_second,mul_one,ordered_flat,← trace_color]; simp only [sub_eq_add_neg,neg_color,add_color]

variable {L n k : ℕ}

def fromField (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) : ℝ :=
  inserted θ φ (X (Bond.forwardFrom p.origin p.firstAxis))
    (X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis))
    (X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis))
    (X (Bond.forwardFrom p.origin p.secondAxis))

def curl (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) := X (Bond.forwardFrom p.origin p.firstAxis) +
    rot θ φ p.firstAxis *ᵥ X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis) -
    X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis) -
    X (Bond.forwardFrom p.origin p.secondAxis)

/-! Sum of all Wilson second derivatives on the finite torus, using the
left Hessian of the original action. -/
def faceValue (θ φ : ℝ) (X : Edge L n k 0 → Col) (p : Face L n k 0) :=
  if p.secondAxis = 1 then fromField θ φ X p else (curl θ φ X p ⬝ᵥ curl θ φ X p).re

theorem action_second_sum (hL : Conventions.IsAdmissibleBlockingFactor L) {U : Edge L n k 0 → M}
    (huv : U ∈ fieldSpace L n k 0) (X : Edge L n k 0 → M) : Tower.leftSecondDeriv (plaquetteAction L n k) U X X =
    ∑ᶠ p : Face L n k 0, deriv (deriv (fun t : ℝ => plaquetteCost (expTwist ((t:ℂ) • X) U) p)) 0 := by
  let : NeZero L := ⟨hL.pos.ne'⟩
  let : Fintype (Face L n k 0) := Fintype.ofFinite _
  let V (t : ℝ) := expTwist ((t:ℂ) • X) U
  let g (p : Face L n k 0) (t : ℝ) := plaquetteCost (V t) p
  have hd (p : Face L n k 0) : ContDiff ℝ 2 (g p) := contDiff_iff_contDiffAt.mpr fun t => by
    have hb (b : Edge L n k 0) : ContDiffAt ℝ 2 (fun t => V t b) t :=
      by simpa only [V,Complex.coe_smul] using RealLinearMaps.contDiffAt_expTwist_line huv X t 2 b
    unfold g plaquetteCost
    exact contDiffAt_const.sub (Wilson.tr.contDiff.contDiffAt.comp t (contDiffAt_pathHolonomy hb _))
  have hdiag := GaugeChangeHessian.diag_second (fun t => plaquetteAction L n k (V t))
  simp only [V,Complex.ofReal_add,add_smul] at hdiag
  simp only [Tower.leftSecondDeriv,mixedDirectionalDeriv,Complex.coe_algebraMap]
  refine hdiag.trans ?_; simp only [plaquetteAction,wilsonAction,finsum_eq_sum_of_fintype]
  change deriv (deriv fun t => ∑ p, g p t) 0 = _
  have e : deriv (fun t => ∑ p, g p t) = fun t => ∑ p, deriv (g p) t :=
    funext fun t => deriv_fun_sum fun p _ => (hd p).differentiable (by norm_num) t
  rw [e]; have hd' (p : Face L n k 0) : ContDiff ℝ 1 (deriv (g p)) := (hd p).deriv'
  rw [deriv_fun_sum (fun p _ => (hd' p).differentiable (by norm_num) 0)]

theorem action_second (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : ℝ) (X : Edge L n k 0 → Col) :
    Tower.leftSecondDeriv (plaquetteAction L n k) (links L n k x y) (generator ∘ X) (generator ∘ X) =
      ∑ᶠ p : Face L n k 0, faceValue (finestMesh L k*x) (finestMesh L k*y) X p := by
  rw [action_second_sum hL (Quiet.links_mem (k := k) hL hn (x,y))]; refine finsum_congr fun p => ?_
  have hlt := p.firstAxis_lt_secondAxis; unfold faceValue
  have cost : (fun t : ℝ => plaquetteCost
      (expTwist ((t:ℂ) • (generator ∘ X)) (links L n k x y)) p) =
      price (linkAxis L k x y p.firstAxis) (linkAxis L k x y p.secondAxis) (X (Bond.forwardFrom p.origin p.firstAxis))
        (X (Bond.forwardFrom (p.origin + unitStep L n _ p.firstAxis) p.secondAxis))
        (X (Bond.forwardFrom (p.origin + unitStep L n _ p.secondAxis) p.firstAxis))
        (X (Bond.forwardFrom p.origin p.secondAxis)) := funext fun t => by
    unfold plaquetteCost price
    simp only [Wilson.twisted_face hL hn,mul_one,Pi.smul_apply,Function.comp_apply, links_forward hL,twist_eq,mul_assoc]
    rfl
  rw [cost]; split
  next h₁ =>
    have h₀ : p.firstAxis = 0 := by omega
    have ea : linkAxis L k x y p.firstAxis = A (finestMesh L k * x) := by simp [linkAxis,h₀,axis_A]
    have eb : linkAxis L k x y p.secondAxis = B (finestMesh L k * y) := by simp [linkAxis,h₁,axis_B]
    unfold fromField; rw [ea,eb,insertion_eq]
  next h₁ =>
    have eb : linkAxis L k x y p.secondAxis = 1 := by simp [linkAxis,h₁,show p.secondAxis ≠ 0 by omega]
    have hj : IsUnit (linkAxis L k x y p.firstAxis) := by
      rw [isUnit_iff_isUnit_det,Wilson.axis_det L]; exact isUnit_one
    unfold curl; rw [eb,flatPrice_second _ hj _ _ _ _ _ (link_rotation L k x y p.firstAxis _)]

local notation "B" => Edge L n k 0
local notation "I" => Vertex L n k 0
local notation "P" => Face L n k 0

/-! Local polarization and the six orientations of faces over a site. -/
def bySite : I × Fin 6 ≃ P where
  toFun m :=
    let i := (![0,0,0,1,1,2] : Fin 6 → Fin 4) m.2
    let j := (![1,2,3,2,3,3] : Fin 6 → Fin 4) m.2
    ⟨m.1,i,j,by
      have h : ∀ l : Fin 6, (![0,0,0,1,1,2] : Fin 6 → Fin 4) l < (![1,2,3,2,3,3] : Fin 6 → Fin 4) l := by decide
      exact h _⟩
  invFun p := (p.origin,
    if p.firstAxis = 0 then if p.secondAxis = 1 then 0 else if p.secondAxis = 2 then 1 else 2
    else if p.firstAxis = 1 then if p.secondAxis = 2 then 3 else 4 else 5)
  left_inv := by rintro ⟨x,j⟩;fin_cases j <;> rfl
  right_inv := by
    rintro ⟨x,i,j,h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | simp at h

def facePair (θ φ : ℝ) (X Y : B → Col) (p : P) :=
  let μ := p.firstAxis; let ν := p.secondAxis
  let a := Bond.forwardFrom p.origin μ
  let b := Bond.forwardFrom (p.origin + unitStep L n _ μ) ν
  let c := Bond.forwardFrom (p.origin + unitStep L n _ ν) μ
  let d := Bond.forwardFrom p.origin ν
  if ν = 1 then activePair θ φ (X a) (X b) (X c) (X d) (Y a) (Y b) (Y c) (Y d)
  else curl θ φ X p ⬝ᵥ curl θ φ Y p

theorem face_plus (θ φ : ℝ) (X Y : B → Col) (p : P) :
    faceValue θ φ (X+Y) p = faceValue θ φ X p + faceValue θ φ Y p + 2*(facePair θ φ X Y p).re := by
  simp only [faceValue,facePair]; split
  · simp only [fromField,Pi.add_apply,inserted_plus]
  · have h : curl θ φ (X+Y) p = curl θ φ X p + curl θ φ Y p := by simp only [curl,Pi.add_apply,mulVec_add]; abel
    rw [h,dotProduct_add,add_dotProduct,add_dotProduct, dotProduct_comm (curl θ φ Y p) (curl θ φ X p)]
    simp only [Complex.add_re]; ring

def H (x y : ℝ) (X : B → Col) := Tower.leftSecondDeriv (plaquetteAction L n k) (links L n k x y)
  (generator ∘ X) (generator ∘ X)

def sitePair (θ φ : ℝ) (X Y : B → Col) (i : I) := ∑ j : Fin 6, facePair θ φ X Y (bySite (i,j))

theorem H_plus [Fintype I] (hL : Conventions.IsAdmissibleBlockingFactor L) (hn : 0 < n) (x y : ℝ) (X Y : B → Col) :
    H x y (X+Y) = H x y X + H x y Y + 2 * (∑ i, sitePair (finestMesh L k*x) (finestMesh L k*y) X Y i).re := by
  let : Fintype P := Fintype.ofEquiv _ bySite
  simp only [H,action_second hL hn,finsum_eq_sum_of_fintype,face_plus,
    Finset.sum_add_distrib,← Finset.mul_sum,← Complex.re_sum]
  rw [← Equiv.sum_comp bySite (facePair _ _ X Y),Fintype.sum_prod_type]; rfl
end

section
open FlatMode
variable {L n k : ℕ}
local notation "B" => Edge L n k 0
local notation "I" => Vertex L n k 0

/-! A one-column identity. The row need not be a wave or have finite
Fourier support. The six terms are the six face orientations. -/
def diff (q : AmbientSpace) (θ φ : ℝ) (i : Fin 4) := ph (q i) • rot θ φ i - 1
def diffR (q : AmbientSpace) (θ φ : ℝ) (i : Fin 4) := (ph (q i))⁻¹ • (rot θ φ i)ᵀ - 1
def readAt (X : B → Col) (i : I) : Ray := fun μ => X (Bond.forwardFrom i μ)

def pair01 (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) := f 0 ⬝ᵥ active0 (ph (q 0)) (ph (q 1)) θ φ (p 0) (p 1) +
    f 1 ⬝ᵥ active1 (ph (q 0)) (ph (q 1)) θ φ (p 0) (p 1)
def pairμν (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) (μ ν : Fin 4) :=
    curlPair (diff q θ φ μ) (diffR q θ φ μ) (diff q θ φ ν) (diffR q θ φ ν) (f μ) (f ν) (p μ) (p ν)
def sixRows (q : AmbientSpace) (θ φ : ℝ) (f p : Ray) :=
  let t := pairμν q θ φ f p
  pair01 q θ φ f p + t 0 2 + t 0 3 + t 1 2 + t 1 3 + t 2 3

def Wave (q : AmbientSpace) (ψ : I → ℂ) := ∀ (i : I) (μ : Fin 4), ψ (i + unitStep L n _ μ) = ph (q μ) * ψ i

theorem site_column [Fintype I] (q : AmbientSpace) (θ φ : ℝ) (X Y : B → Col)
    (p : Ray) (ψ : I → ℂ) (hw : Wave q ψ) (hy : ∀ i μ, Y (Bond.forwardFrom i μ) = ψ i • p μ) :
    ∑ i, sitePair θ φ X Y i = ∑ i, ψ i * sixRows q θ φ (readAt X i) p := by
  let F (μ : Fin 4) (i : I) := X (Bond.forwardFrom i μ)
  let t (μ : Fin 4) := unitStep L n (levelDepth k 0) μ
  have h (μ : Fin 4) : ph (q μ) ≠ 0 := Complex.exp_ne_zero _
  have a : ∑ i : I, facePair θ φ X Y ⟨i,0,1,by decide⟩ = ∑ i, ψ i * pair01 q θ φ (readAt X i) p := by
    simp only [facePair,if_true,hy]
    exact active_column ψ (t 0) (t 1) _ _ (h 0) (h 1) (fun i => hw i 0) (fun i => hw i 1) θ φ (F 0) (F 1) (p 0) (p 1)
  have b (μ ν : Fin 4) (hm : μ < ν) (hn : ν ≠ 1) :
      ∑ i : I, facePair θ φ X Y ⟨i,μ,ν,hm⟩ = ∑ i, ψ i * pairμν q θ φ (readAt X i) p μ ν := by
    have hr : rot θ φ ν = 1 := by simp [rot,hn,show ν ≠ 0 by omega]
    simp only [facePair,if_neg hn,curl,hy,pairμν,diff,diffR,hr,transpose_one]
    exact curl_column ψ (t μ) (t ν) _ _ (h μ) (h ν) (fun i => hw i μ) (fun i => hw i ν)
      (rot θ φ μ) (F μ) (F ν) (p μ) (p ν)
  simp only [sitePair,Fin.sum_univ_six,sixRows,mul_add,Finset.sum_add_distrib]
  rw [← a,← b 0 2 (by decide) (by decide),← b 0 3 (by decide) (by decide),
      ← b 1 2 (by decide) (by decide),← b 1 3 (by decide) (by decide),
      ← b 2 3 (by decide) (by decide)]
  rfl

/-! The covariant forward difference at the actual links, its bilinear
transpose, and their action on a plane wave. -/
def grad (θ φ : ℝ) (z : I → Col) (i : I) (μ : Fin 4) := rot θ φ μ *ᵥ z (i + unitStep L n _ μ) - z i

def divAt (θ φ : ℝ) (X : B → Col) (i : I) := ∑ μ, ((rot θ φ μ)ᵀ *ᵥ readAt X (i - unitStep L n _ μ) μ - readAt X i μ)

theorem covDiff_generator (hL : Conventions.IsAdmissibleBlockingFactor L) (x y : ℝ) (z : I → Col) (i : I) (μ : Fin 4) :
    Tower.covDiff (links L n k x y) (generator ∘ z) (Bond.forwardFrom i μ) =
      generator (grad (finestMesh L k*x) (finestMesh L k*y) z i μ) := by
  have hp : (Bond.forwardFrom i μ).IsPositivelyOriented := ⟨μ,by simp [Bond.forwardFrom]⟩
  simp only [Tower.covDiff,extendOddly,if_pos hp,ComplexMatrix2.conjugateBy,
    links_forward hL,generator,Function.comp_apply,Matrix.mul_smul,Matrix.smul_mul,
    link_rotation,grad,sub_eq_add_neg,add_color,neg_color,smul_add,smul_neg]
  rfl

theorem pairing_grad [Fintype I] (θ φ : ℝ) (X : B → Col) (z : I → Col) :
    (∑ i, divAt θ φ X i ⬝ᵥ z i) = ∑ i, ∑ μ, readAt X i μ ⬝ᵥ grad θ φ z i μ := by
  simp only [divAt,sum_dotProduct,sub_dotProduct,grad,dotProduct_sub]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ (α:= Fin 4))]
  refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  refine congrArg₂ (fun x y : ℂ => x - y) ?_ rfl
  let d := unitStep L n (levelDepth k 0) μ
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun i => ((rot θ φ μ)ᵀ *ᵥ readAt X (i-d) μ) ⬝ᵥ z i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right]; rw [dotProduct_comm,trans_dot]

theorem grad_wave (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ)
    (p : Col) (i : I) (μ : Fin 4) : grad θ φ (fun x => ψ x • p) i μ = ψ i • (diff q θ φ μ *ᵥ p) := by
  simp only [grad,hw i μ,diff,mulVec_smul,sub_mulVec,smul_mulVec,smul_sub,one_mulVec,
    smul_smul,mul_comm (ph (q μ)) (ψ i)]

theorem div_wave (q : AmbientSpace) (θ φ : ℝ) (ψ : I → ℂ) (hw : Wave q ψ) (Y : B → Col) (p : Ray)
    (hy : ∀ i μ, Y (Bond.forwardFrom i μ) = ψ i • p μ) (i : I) : divAt θ φ Y i = ψ i • ∑ μ, diffR q θ φ μ *ᵥ p μ := by
  rw [divAt,Finset.smul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  have h : ψ (i - unitStep L n _ μ) = (ph (q μ))⁻¹ * ψ i := by
    have e := hw (i - unitStep L n _ μ) μ; rw [sub_add_cancel] at e
    rw [e,← mul_assoc,inv_mul_cancel₀ (show ph (q μ) ≠ 0 from Complex.exp_ne_zero _),one_mul]
  simp only [readAt,hy,h,diffR,mulVec_smul,sub_mulVec,smul_mulVec,smul_sub,one_mulVec,
    smul_smul,mul_comm (ph (q μ))⁻¹ (ψ i)]
end

/-! The change of Pauli basis reverses the color index. The coordinates
of a real input give exactly a Hermitian traceless matrix. -/
theorem generator_coords (p : Col) : generator p = ∑ j : Fin 3, p j.rev • ComplexMatrix2.pauliFamily j := by
  rw [ComplexMatrix2.sum_smul_pauliFamily]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [generator,color,rep,Fin.rev] <;> ring_nf
  all_goals rw [Complex.I_sq]; ring

theorem generator_real (p : Fin 3 → ℝ) : generator (fun j => p j) ∈ ComplexMatrix2.hermitianTraceless := by
  rw [generator_coords]; exact Submodule.sum_mem _ fun j _ => real_pauli_mem (p j.rev) j

theorem generator_pair (p q : Col) : ComplexMatrix2.halfTrace (generator p * generator q) = p ⬝ᵥ q := by
  rw [generator_coords,generator_coords,ComplexMatrix2.halfTrace_mul_pauliSums]
  simp [dotProduct,Fin.sum_univ_three,Fin.rev]; ring
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli
end
