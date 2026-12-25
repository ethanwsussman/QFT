import Solution.Lattice.GaugeGroup.DeterminantDerivative  set_option autoImplicit false
/-! Mixed derivative of an actual matrix logarithm via Jacobi twice. All derivatives here are univariate and entrywise. -/  noncomputable section  open Filter Topology Matrix YangMills.Construction.Matrices.Determinant  namespace WilsonJacobi  variable {ι : Type}
abbrev M (ι : Type) := Matrix ι ι ℂ
def D (f : ℝ → M ι) (v : M ι) (t : ℝ) := ∀ i j, HasDerivAt (fun x => f x i j) (v i j) t
variable {f f' g g' : ℝ → M ι} {v w : M ι} {t : ℝ}
theorem D.mul [Fintype ι] (h : D f v t) (k : D g w t) : D (fun t => f t * g t) (v * g t + f t * w) t := hasDerivAt_mul_entry h k
theorem D.add (h : D f v t) (k : D g w t) : D (fun t => f t + g t) (v + w) t := fun i j => (h i j).add (k i j)
theorem D.sub (h : D f v t) (k : D g w t) : D (fun t => f t - g t) (v - w) t := fun i j => (h i j).sub (k i j)
theorem D.neg (h : D f v t) : D (fun t => -f t) (-v) t := fun i j => (h i j).neg
theorem D.tr [Fintype ι] (h : D f v t) : HasDerivAt (fun t => (f t).trace.re) (trace v).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_trace h)
theorem D.inv [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) : D (fun t => (f t)⁻¹) (-((f t)⁻¹*v*(f t)⁻¹)) t := hasDerivAt_inv_apply h u
theorem D.near [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) : ∀ᶠ s in 𝓝 t, IsUnit (f s).det := ((hasDerivAt_det_jacobi h u).continuousAt.eventually_ne u.ne_zero).mono (fun _ ht => isUnit_iff_ne_zero.2 ht)
theorem scalar_log {a : ℝ → ℂ} {b : ℂ} (h : HasDerivAt a (a t*b) t) (u : a t ≠ 0) : HasDerivAt (fun x => Real.log ‖a x‖) b.re t := by
  have hzero : ‖a t‖^2 ≠ 0 := (by positivity); have e := ((h.norm_sq.log hzero).div_const 2); simp only [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at e
  convert e using 1 <;> try rfl
  rw [Complex.inner, mul_assoc, mul_comm b, ← mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.normSq_eq_norm_sq]; field_simp
theorem D.log [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) : HasDerivAt (fun s => Real.log ‖(f s).det‖) (trace ((f t)⁻¹*v)).re t := scalar_log (hasDerivAt_det_jacobi h u) u.ne_zero
structure Two (f f' : ℝ → M ι) (v : M ι) : Prop where
  first : ∀ᶠ t in 𝓝 0, D f (f' t) t
  second : D f' v 0
theorem Two.atZero (h : Two f f' v) : D f (f' 0) 0 := h.first.self_of_nhds
theorem Two.mul [Fintype ι] (h : Two f f' v) (k : Two g g' w) : Two (fun x => f x*g x) (fun x => f' x*g x + f x*g' x) ((v*g 0 + f' 0*g' 0) + (f' 0*g' 0 + f 0*w)) := ⟨(h.first.and k.first).mono (fun _ e => e.1.mul e.2), (h.second.mul k.atZero).add (h.atZero.mul k.second)⟩
theorem Two.sub (h : Two f f' v) (k : Two g g' w) : Two (fun x => f x-g x) (fun x => f' x-g' x) (v-w) := ⟨(h.first.and k.first).mono (fun _ e => e.1.sub e.2),h.second.sub k.second⟩
theorem Two.inv [Fintype ι] [DecidableEq ι] (h : Two f f' v) (u : IsUnit (f 0).det) : Two (fun x => (f x)⁻¹) (fun x => -((f x)⁻¹*f' x*(f x)⁻¹)) (-(((-((f 0)⁻¹*f' 0*(f 0)⁻¹))*f' 0 + (f 0)⁻¹*v)*(f 0)⁻¹ + ((f 0)⁻¹*f' 0)*(-((f 0)⁻¹*f' 0*(f 0)⁻¹)))) := by have hd := h.atZero.inv u; exact ⟨(h.first.and (h.atZero.near u)).mono (fun _ e => e.1.inv e.2), (((hd.mul h.second).mul hd).neg)⟩
theorem Two.trace_deriv [Fintype ι] (h : Two f f' v) : deriv (deriv (fun x => (f x).trace.re)) 0 = v.trace.re := by rw [(show deriv (fun x => (f x).trace.re) =ᶠ[𝓝 0] (fun x => (f' x).trace.re) from h.first.mono (fun _ hx => hx.tr.deriv)).deriv_eq,h.second.tr.deriv]
theorem Two.jacobi [Fintype ι] [DecidableEq ι] (h : Two f f' v) (u : IsUnit (f 0).det) : deriv (deriv (fun s => Real.log ‖(f s).det‖)) 0 = (trace ((f 0)⁻¹ * v - ((f 0)⁻¹*f' 0)*((f 0)⁻¹*f' 0))).re := by rw [(show deriv (fun s => Real.log ‖(f s).det‖) =ᶠ[𝓝 0] (fun s => (trace ((f s)⁻¹*f' s)).re) from (h.first.and (h.atZero.near u)).mono (fun _ hx => (hx.1.log hx.2).deriv)).deriv_eq, ((h.atZero.inv u).mul h.second).tr.deriv]; simp only [Matrix.neg_mul,← Matrix.mul_assoc,sub_eq_add_neg,add_comm]
def mixedJac {ι : Type} [Fintype ι] [DecidableEq ι] (I P Q A B C Y H J : M ι) : M ι := let f₁ := -(I*P*I); let f₂ := -((f₁*P + I*A)*I + (I*P)*f₁)
  let b₀ := I*Q; let b₁ := f₁*Q + I*C; let b₂ := (f₂*Q + f₁*C) + (f₁*C + I*Y)
  ((f₂*B + f₁*H) + (f₁*H + I*J)) - ((b₂*b₀ + b₁*b₁) + (b₁*b₁ + b₀*b₂))
variable [Fintype ι] [DecidableEq ι]
theorem mixedJac_eq (a b c a' b' c' : ℝ → M ι) (a₂ b₂ c₂ : M ι) (U V : ℝ → ℝ → M ι) (ha : Two a a' a₂) (hb : Two b b' b₂) (hc : Two c c' c₂) (hu : IsUnit (a 0).det) (hx : ∀ᶠ x in 𝓝 (0:ℝ), Two (U x) (V x) (c x) ∧ U x 0 = a x ∧ V x 0 = b x) : deriv (deriv (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)) 0 = (mixedJac (a 0)⁻¹ (a' 0) (b 0) a₂ (c 0) (b' 0) b₂ (c' 0) c₂).trace.re := by
  have e : (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)
      =ᶠ[𝓝 0] (fun x => (trace ((a x)⁻¹ * c x - ((a x)⁻¹ * b x) * ((a x)⁻¹ * b x))).re) := by
    filter_upwards [hx,ha.atZero.near hu] with x h h'; obtain ⟨hd,h₁,h₂⟩ := h; rw [hd.jacobi (h₁.symm ▸ h'), h₁, h₂]
  have hi := ha.inv hu; have ht := hi.mul hb; simpa only [e.deriv.deriv_eq] using! ((hi.mul hc).sub (ht.mul ht)).trace_deriv
end WilsonJacobi  end  section  open Matrix Filter NormedSpace WilsonJacobi  open scoped Matrix.Norms.L2Operator Topology  namespace YangMills.Construction.RunningCouplingSlope.Helix.Pauli  variable {κ : Type} [Fintype κ] [DecidableEq κ]
local notation "M" => Matrix κ κ ℂ
/-! Reuse the entrywise second-derivative rule for Jacobi in the four-insertion plaquette. The order of the six cross terms matters. -/  open WilsonJacobi
noncomputable def increment (X : M) (t : ℝ) := exp (t • X)
theorem increment_two (X : M) : Two (increment X) (fun t => increment X t * X) (X*X) := by
  constructor
  · exact Filter.Eventually.of_forall fun t i j => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)
  have h : HasDerivAt (fun t => increment X t * X) (X*X) 0 := (by simpa using! (hasDerivAt_exp_smul_const X (0:ℝ)).mul_const X); exact fun i j => (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
noncomputable def ordered (X Y Z W : M) := X*X+Y*Y+Z*Z+W*W+2*(X*Y+X*Z+X*W+Y*Z+Y*W+Z*W)
theorem local_second_trace (r : ℝ) (X Y Z W C : M) : deriv (deriv (fun t => 1-r*(increment X t * increment Y t * increment Z t * increment W t * C).trace.re)) 0 = -(r*(ordered X Y Z W * C).trace.re) := by
  have hc : Two (fun _ => C) (fun _ => 0) 0 := ⟨Filter.Eventually.of_forall fun t _ _ => hasDerivAt_const t _,fun _ _ => hasDerivAt_const _ _⟩; have h := ((((increment_two X).mul (increment_two Y)).mul (increment_two Z)).mul (increment_two W)).mul hc; have step {f f' : ℝ → M} {V : M} (hf : Two f f' V) : deriv (deriv (fun t => 1-r*(f t).trace.re)) 0 = -(r*V.trace.re) := (by rw [deriv_const_sub',deriv.fun_neg,deriv_const_mul_field',deriv_const_mul_field,hf.trace_deriv]); rw [step h]; refine congrArg (fun A : M => -(r*A.trace.re)) ?_; simp only [increment,zero_smul,exp_zero,one_mul,mul_one,mul_zero,add_zero,ordered]
  noncomm_ring
/-! Exact second variation of a plaquette with the two physical links A, B. The inverse links move their increments to the right with a minus sign. Conjugation by the corresponding prefix puts all four insertions before the original face. -/
theorem move (P X : M) (hp : IsUnit P) (t : ℝ) : P * increment X t = increment (P * X * P⁻¹) t * P := by rw [increment,increment,← Matrix.smul_mul,← Matrix.mul_smul,Matrix.exp_conj _ _ hp, mul_assoc _ P⁻¹ P,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp), mul_one]
theorem change_word (J K X Y Z W : M) (hj : IsUnit J) (hk : IsUnit K) (t : ℝ) : let D := J*K*J⁻¹; let G := D*K⁻¹
    increment X t * J * (increment Y t * K) * (increment Z t * J)⁻¹ * (increment W t * K)⁻¹ = increment X t * increment (J*Y*J⁻¹) t * increment (D*(-Z)*D⁻¹) t * increment (G*(-W)*G⁻¹) t * G := by
  let D := J*K*J⁻¹; let G := D*K⁻¹; have hd : IsUnit D := (hj.mul hk).mul (Matrix.isUnit_nonsing_inv_iff.mpr hj); have hg : IsUnit G := hd.mul (Matrix.isUnit_nonsing_inv_iff.mpr hk); have hi (Z : M) : (increment Z t)⁻¹ = increment (-Z) t := (by rw [increment,increment,smul_neg,Matrix.exp_neg]); rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hi,hi]
  calc
    _ = increment X t * (J * increment Y t) * K * J⁻¹ * increment (-Z) t * K⁻¹ * increment (-W) t := by simp only [mul_assoc]
    _ = increment X t * increment (J*Y*J⁻¹) t * (D * increment (-Z) t) * K⁻¹ * increment (-W) t := by rw [move J Y hj]; simp only [D,mul_assoc]
    _ = increment X t * increment (J*Y*J⁻¹) t * increment (D*(-Z)*D⁻¹) t * (G * increment (-W) t) := by rw [move D _ hd]; simp only [G,mul_assoc]
    _ = _ := by rw [move G _ hg]; simp only [D,G,mul_assoc]
end YangMills.Construction.RunningCouplingSlope.Helix.Pauli  open YangMills.Construction.RunningCouplingSlope.Helix.Pauli  namespace WilsonTrace  variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix κ κ ℂ
local notation "Rot" => Matrix ι ι ℝ
noncomputable def column (basisM : ι → Matrix κ κ ℂ) (R : Rot) (j : ι) : Mat := ∑ i, R i j • basisM i
/-- Coordinates of the infinitesimal adjoint action. -/ noncomputable def Represents (basisM : ι → Matrix κ κ ℂ) (X : Mat) (A : Rot) : Prop := ∀ j, column basisM A j = X * basisM j - basisM j * X
