import YangMills.Lattice.GaugeGroup.DeterminantDerivative

/-! Mixed derivative of an actual matrix logarithm via Jacobi twice.
All derivatives here are univariate and entrywise. -/
noncomputable section
open Filter Topology Matrix YangMills.Construction.Matrices.Determinant
namespace WilsonJacobi
variable {ι : Type}
abbrev M (ι : Type) := Matrix ι ι ℂ
def D (f : ℝ → M ι) (v : M ι) (t : ℝ) := ∀ i j, HasDerivAt (fun x => f x i j) (v i j) t
variable {f f' g g' : ℝ → M ι} {v w : M ι} {t : ℝ}

theorem D.mul [Fintype ι] (h : D f v t) (k : D g w t) : D (fun t => f t * g t) (v * g t + f t * w) t :=
  hasDerivAt_mul_entry h k
theorem D.add (h : D f v t) (k : D g w t) : D (fun t => f t + g t) (v + w) t := fun i j => (h i j).add (k i j)
theorem D.sub (h : D f v t) (k : D g w t) : D (fun t => f t - g t) (v - w) t := fun i j => (h i j).sub (k i j)
theorem D.neg (h : D f v t) : D (fun t => -f t) (-v) t := fun i j => (h i j).neg
theorem D.tr [Fintype ι] (h : D f v t) : HasDerivAt (fun t => (f t).trace.re) (trace v).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrix_trace h)
theorem D.inv [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) :
    D (fun t => (f t)⁻¹) (-((f t)⁻¹*v*(f t)⁻¹)) t := hasDerivAt_inv_apply h u
theorem D.near [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) : ∀ᶠ s in 𝓝 t, IsUnit (f s).det :=
  ((hasDerivAt_det_jacobi h u).continuousAt.eventually_ne u.ne_zero).mono (fun _ ht => isUnit_iff_ne_zero.2 ht)

theorem scalar_log {a : ℝ → ℂ} {b : ℂ} (h : HasDerivAt a (a t*b) t) (u : a t ≠ 0) :
    HasDerivAt (fun x => Real.log ‖a x‖) b.re t := by
  have hzero : ‖a t‖^2 ≠ 0 := by positivity
  have e := ((h.norm_sq.log hzero).div_const 2)
  simp only [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at e
  convert e using 1 <;> try rfl
  rw [Complex.inner, mul_assoc, mul_comm b, ← mul_assoc, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.normSq_eq_norm_sq]
  field_simp

theorem D.log [Fintype ι] [DecidableEq ι] (h : D f v t) (u : IsUnit (f t).det) : HasDerivAt
    (fun s => Real.log ‖(f s).det‖) (trace ((f t)⁻¹*v)).re t := scalar_log (hasDerivAt_det_jacobi h u) u.ne_zero

structure Two (f f' : ℝ → M ι) (v : M ι) : Prop where
  first : ∀ᶠ t in 𝓝 0, D f (f' t) t
  second : D f' v 0

theorem Two.atZero (h : Two f f' v) : D f (f' 0) 0 := h.first.self_of_nhds

theorem Two.mul [Fintype ι] (h : Two f f' v) (k : Two g g' w) : Two (fun x => f x*g x) (fun x => f' x*g x + f x*g' x)
      ((v*g 0 + f' 0*g' 0) + (f' 0*g' 0 + f 0*w)) :=
  ⟨(h.first.and k.first).mono (fun _ e => e.1.mul e.2), (h.second.mul k.atZero).add (h.atZero.mul k.second)⟩

theorem Two.sub (h : Two f f' v) (k : Two g g' w) : Two (fun x => f x-g x) (fun x => f' x-g' x) (v-w) :=
  ⟨(h.first.and k.first).mono (fun _ e => e.1.sub e.2),h.second.sub k.second⟩

theorem Two.inv [Fintype ι] [DecidableEq ι] (h : Two f f' v) (u : IsUnit (f 0).det) :
    Two (fun x => (f x)⁻¹) (fun x => -((f x)⁻¹*f' x*(f x)⁻¹))
      (-(((-((f 0)⁻¹*f' 0*(f 0)⁻¹))*f' 0 + (f 0)⁻¹*v)*(f 0)⁻¹ + ((f 0)⁻¹*f' 0)*(-((f 0)⁻¹*f' 0*(f 0)⁻¹)))) := by
  have hd := h.atZero.inv u
  exact ⟨(h.first.and (h.atZero.near u)).mono (fun _ e => e.1.inv e.2), (((hd.mul h.second).mul hd).neg)⟩

theorem Two.trace_deriv [Fintype ι] (h : Two f f' v) : deriv (deriv (fun x => (f x).trace.re)) 0 = v.trace.re := by
  have e : deriv (fun x => (f x).trace.re) =ᶠ[𝓝 0] (fun x => (f' x).trace.re) :=
    h.first.mono (fun _ hx => hx.tr.deriv)
  rw [e.deriv_eq,h.second.tr.deriv]

theorem Two.jacobi [Fintype ι] [DecidableEq ι] (h : Two f f' v) (u : IsUnit (f 0).det) :
    deriv (deriv (fun s => Real.log ‖(f s).det‖)) 0 = (trace ((f 0)⁻¹ * v - ((f 0)⁻¹*f' 0)*((f 0)⁻¹*f' 0))).re := by
  have e : deriv (fun s => Real.log ‖(f s).det‖) =ᶠ[𝓝 0] (fun s => (trace ((f s)⁻¹*f' s)).re) :=
    (h.first.and (h.atZero.near u)).mono (fun _ hx => (hx.1.log hx.2).deriv)
  rw [e.deriv_eq, ((h.atZero.inv u).mul h.second).tr.deriv]
  simp only [Matrix.neg_mul,← Matrix.mul_assoc,sub_eq_add_neg,add_comm]

def mixedJac {ι : Type} [Fintype ι] [DecidableEq ι] (I P Q A B C Y H J : M ι) : M ι :=
  let f₁ := -(I*P*I); let f₂ := -((f₁*P + I*A)*I + (I*P)*f₁)
  let b₀ := I*Q; let b₁ := f₁*Q + I*C
  let b₂ := (f₂*Q + f₁*C) + (f₁*C + I*Y)
  ((f₂*B + f₁*H) + (f₁*H + I*J)) - ((b₂*b₀ + b₁*b₁) + (b₁*b₁ + b₀*b₂))

variable [Fintype ι] [DecidableEq ι]
theorem mixedJac_eq (a b c a' b' c' : ℝ → M ι) (a₂ b₂ c₂ : M ι) (U V : ℝ → ℝ → M ι) (ha : Two a a' a₂)
    (hb : Two b b' b₂) (hc : Two c c' c₂) (hu : IsUnit (a 0).det) (hx : ∀ᶠ x in 𝓝 (0:ℝ), Two (U x) (V x) (c x) ∧
    U x 0 = a x ∧ V x 0 = b x) : deriv (deriv (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)) 0 =
    (mixedJac (a 0)⁻¹ (a' 0) (b 0) a₂ (c 0) (b' 0) b₂ (c' 0) c₂).trace.re := by
  have e : (fun x => deriv (deriv (fun y => Real.log ‖(U x y).det‖)) 0)
      =ᶠ[𝓝 0] (fun x => (trace ((a x)⁻¹ * c x - ((a x)⁻¹ * b x) * ((a x)⁻¹ * b x))).re) := by
    filter_upwards [hx,ha.atZero.near hu] with x h h'
    obtain ⟨hd,h₁,h₂⟩ := h; rw [hd.jacobi (h₁.symm ▸ h'), h₁, h₂]
  have hi := ha.inv hu; have ht := hi.mul hb
  simpa only [e.deriv.deriv_eq] using! ((hi.mul hc).sub (ht.mul ht)).trace_deriv
end WilsonJacobi
end
