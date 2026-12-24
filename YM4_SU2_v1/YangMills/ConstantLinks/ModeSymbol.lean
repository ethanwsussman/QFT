import Mathlib

noncomputable section

namespace FlatMode
open scoped InnerProductSpace ComplexConjugate Real Kronecker
open Finset

section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-! A finite real-momentum fiber. The color is fixed and E is direction space.
The low index carries a uniform fraction of the weight of the averaging
operator. This also applies at zero momentum. -/
def ell (u : ι → E) : ℝ := Real.sqrt (∑ i, ‖u i‖^2)
def grad (d u : ι → E) : ℝ := Real.sqrt (∑ i, ‖d i‖^2 * ‖u i‖^2)

lemma ell_nonneg (u : ι → E) : 0 ≤ ell u := Real.sqrt_nonneg _

lemma ell_sq (u : ι → E) : ell u ^ 2 = ∑ i, ‖u i‖^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma grad_nonneg (d u : ι → E) : 0 ≤ grad d u := Real.sqrt_nonneg _
lemma grad_sq (d u : ι → E) : grad d u ^ 2 = ∑ i, ‖d i‖^2 * ‖u i‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)

variable [InnerProductSpace ℂ E]
def div (d u : ι → E) (i : ι) : ℂ := ⟪d i, u i⟫_ℂ

/-- A contraction with scalar row weights followed by component maps. -/
lemma sum_bound (r : ι → ℂ) (hr : ∑ i, ‖r i‖^2 ≤ 1) (s : Finset ι) (u : ι → E)
    (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (hu : ∀ i ∈ s, ‖u i‖^2 ≤ H i) : ‖∑ i ∈ s, r i • u i‖ ≤ Real.sqrt (∑ i, H i) := by
  have h₁ : ∑ i ∈ s, ‖r i‖^2 ≤ 1 := le_trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)) hr
  have h₂ : ∑ i ∈ s, ‖u i‖^2 ≤ ∑ i, H i :=
    (sum_le_sum hu).trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hH i))
  refine (norm_sum_le s _).trans ?_; simp only [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖r i‖) (fun i => ‖u i‖)).trans ?_
  simpa only [Real.sqrt_one, one_mul] using mul_le_mul (Real.sqrt_le_sqrt h₁)
    (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

variable [DecidableEq ι]

/-! Coercivity estimates for a flat block. Each Bᵢ is the operation of
averaging a straight segment on alias i. The scalar weight rᵢ contains
the cube averages, dᵢ the four-dimensional fine gradient. -/
def coarse (r : ι → ℂ) (B : ι → E →ₗ[ℂ] E) (u : ι → E) : E := ∑ i, r i • B i (u i)

structure Block (j : ι) (d : ι → E) (r : ι → ℂ) (B : ι → E →ₗ[ℂ] E) (A : ℝ) : Prop where
  weights : ∑ i, ‖r i‖^2 ≤ 1
  contraction : ∀ i x, ‖B i x‖ ≤ ‖x‖
  lower : ∀ x, ‖x‖ ≤ A * ‖r j • B j x‖
  positive : 0 ≤ A
  commute : ∀ i, B i (d i) = B j (d j)
  high : ∀ i, i ≠ j → 1 ≤ ‖d i‖

variable {j : ι} {d : ι → E} {r : ι → ℂ} {B : ι → E →ₗ[ℂ] E} {A : ℝ}

/-! From the flat Fourier symbols to a depth-independent bound on the edge
Schur form. E is a single color's direction space in a coarse momentum fiber. -/
/-- Separate the low alias. The same estimate controls the scalar ghost and
the vector edge modes, with different upper bounds H for the high modes. -/
lemma low_high (u : ι → E) (P : ι → E → E) (hr : ∑ i, ‖r i‖^2 ≤ 1) (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖) (hA : 0 ≤ A)
    (hl : ‖u j‖ ≤ A * ‖r j • P j (u j)‖) (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (hh : ∀ i ∈ univ.erase j, ‖u i‖^2 ≤ H i) :
    ell u ≤ A * (‖∑ i, r i • P i (u i)‖ + Real.sqrt (∑ i, H i)) + Real.sqrt (∑ i, H i) := by
  let t := Real.sqrt (∑ i, H i)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hx : ell u ^ 2 ≤ ‖u j‖^2 + t^2 := by
    unfold t; rw [ell_sq, ← add_sum_erase _ _ (mem_univ j), Real.sq_sqrt (sum_nonneg fun i _ => hH i)]
    exact add_le_add le_rfl ((sum_le_sum hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hH i)))
  have hu : ell u ≤ ‖u j‖ + t := by nlinarith [norm_nonneg (u j), mul_nonneg (norm_nonneg (u j)) ht]
  have he : ‖∑ i ∈ univ.erase j, r i • P i (u i)‖ ≤ t :=
    sum_bound r hr _ _ H hH fun i hi => (pow_le_pow_left₀ (norm_nonneg _) (hP _ _) 2).trans (hh i hi)
  refine hu.trans (add_le_add (hl.trans (mul_le_mul_of_nonneg_left ?_ hA)) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl he); rw [← add_sum_erase _ _ (mem_univ j)]
  simpa using norm_sub_le (r j • P j (u j) + ∑ i ∈ univ.erase j, r i • P i (u i)) (∑ i ∈ univ.erase j, r i • P i (u i))

lemma Block.poincare (h : Block j d r B A) (u : ι → E) : ell u ≤ (A+1) * (‖coarse r B u‖ + grad d u) := by
  refine (low_high u (fun i => B i) h.weights h.contraction h.positive (h.lower (u j))
    (fun i => ‖d i‖^2 * ‖u i‖^2) (fun _ => by positivity) ?_).trans ?_
  · exact fun i hi => le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (h.high _ (mem_erase.mp hi).1))
  · change A * (‖coarse r B u‖ + grad d u) + grad d u ≤ _; linarith only [norm_nonneg (coarse r B u)]

end

/-! Explicit symbols for a normalized segment of m fine edges. -/
def seg (m : ℕ) (z : ℂ) := (∑ k ∈ range m, z^k) / (m : ℂ)
def ph (x : ℝ) := Complex.exp (Complex.I * x)
def slope (m : ℕ) (z : ℂ) := (m:ℂ) * (z-1)

section
variable {m : ℕ}

lemma seg_one [NeZero m] : seg m 1 = 1 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  simp [seg,hn]

lemma seg_slope [NeZero m] (z : ℂ) : seg m z * slope m z = z^m - 1 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  rw [seg, slope, ← mul_assoc, div_mul_cancel₀ _ hn, geom_sum_mul]

lemma seg_le {z : ℂ} (hz : ‖z‖ = 1) : ‖seg m z‖ ≤ 1 := by
  rw [seg,norm_div,Complex.norm_natCast]
  exact div_le_one_of_le₀ ((norm_sum_le _ _).trans (by simp [norm_pow,hz])) (by positivity)

lemma ph_norm (x : ℝ) : ‖ph x‖ = 1 := by rw [ph,mul_comm,Complex.norm_exp_ofReal_mul_I]

lemma ph_pow (x : ℝ) : ph x ^ m = ph (m*x) := by
  rw [ph,← Complex.exp_nat_mul,ph,Complex.ofReal_mul,Complex.ofReal_natCast]; congr 1; ring

lemma chord {x : ℝ} (hx : |x| ≤ π) : ‖ph x - 1‖ = 2 * Real.sin (|x|/2) := by
  have hh : |x / 2| ≤ π := by rw [abs_div, Nat.abs_ofNat]; linarith [Real.pi_pos]
  rw [ph, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hh, abs_div, Nat.abs_ofNat]

lemma chord_lower {x : ℝ} (hx : |x| ≤ π) : 2/π * |x| ≤ ‖ph x - 1‖ := by
  rw [chord hx]; linarith [Real.mul_le_sin (show 0 ≤ |x|/2 by positivity) (by linarith : |x|/2 ≤ π/2)]

lemma slope_norm (x : ℝ) : ‖slope m (ph x)‖ = (m:ℝ) * ‖ph x-1‖ := by rw [slope,norm_mul,Complex.norm_natCast]

lemma slope_le (x : ℝ) : ‖slope m (ph x)‖ ≤ |(m:ℝ)*x| := by
  rw [slope_norm, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact mul_le_mul_of_nonneg_left (by simpa [ph,Real.norm_eq_abs] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)) (Nat.cast_nonneg m)

lemma slope_high {x : ℝ} (hx : |x| ≤ π) (hh : π ≤ |(m:ℝ)*x|) : 2 ≤ ‖slope m (ph x)‖ := by
  rw [slope_norm]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (chord_lower hx) (Nat.cast_nonneg m))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)] at hh
  have h := Real.pi_pos
  field_simp; linarith

lemma seg_low [NeZero m] {x : ℝ} (hx : |(m:ℝ)*x| ≤ π) : 2/π ≤ ‖seg m (ph x)‖ := by
  by_cases h : x = 0
  · subst x; simp [ph,seg_one,div_le_one Real.pi_pos, Real.two_le_pi]
  have hpos : 0 < |(m:ℝ)*x| := by exact abs_pos.mpr (mul_ne_zero (by exact_mod_cast (NeZero.ne m)) h)
  apply le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ ‖ph (m*x) - 1‖ := chord_lower hx
    _ = ‖seg m (ph x)‖ * ‖slope m (ph x)‖ := by rw [← norm_mul, seg_slope, ph_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (slope_le x) (norm_nonneg _)

/-! Concrete flat symbols on the m^4 aliases over one coarse momentum.
Each q μ enumerates the m representatives in the Brillouin zone for
axis μ. The index j μ selects the lowest alias. -/
abbrev Edge := EuclideanSpace ℂ (Fin 4)
abbrev Alias (m : ℕ) := Fin 4 → Fin m

def direction (q : Fin 4 → Fin m → ℝ) (i : Alias m) : Edge := WithLp.toLp 2 fun μ => slope m (ph (q μ (i μ)))

def segmentMap (q : Fin 4 → Fin m → ℝ) (i : Alias m) : Edge →ₗ[ℂ] Edge where
  toFun x := WithLp.toLp 2 fun μ => seg m (ph (q μ (i μ))) * x μ
  map_add' x y := PiLp.ext fun μ => mul_add (seg m (ph (q μ (i μ)))) (x μ) (y μ)
  map_smul' s x := PiLp.ext fun μ => mul_left_comm (seg m (ph (q μ (i μ)))) s (x μ)

def cube (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ℂ := ∏ μ, (ph (q μ (i μ)))⁻¹ ^ (m / 2) * seg m (ph (q μ (i μ)))

structure Frequencies (j : Alias m) (q : Fin 4 → Fin m → ℝ) : Prop where
  box : ∀ μ i, |q μ i| ≤ π
  low : ∀ μ, |(m:ℝ) * q μ (j μ)| ≤ π
  other : ∀ μ i, i ≠ j μ → π ≤ |(m:ℝ) * q μ i|
  phase : ∀ μ i k, ph (q μ i) ^ m = ph (q μ k) ^ m
  unique : ∀ μ, Function.Injective (fun i => ph (q μ i))

variable {j : Alias m} {q : Fin 4 → Fin m → ℝ}

lemma cube_norm (q : Fin 4 → Fin m → ℝ) (i : Alias m) : ‖cube q i‖ = ∏ μ, ‖seg m (ph (q μ (i μ)))‖ := by
  simp [cube,norm_prod,norm_inv,norm_pow,ph_norm]

lemma Frequencies.cube_low [NeZero m] (h : Frequencies j q) : (2/π)^4 ≤ ‖cube q j‖ := by
  rw [cube_norm]
  simpa only [prod_const, card_univ, Fintype.card_fin] using prod_le_prod₀ (s:=univ) (f:=fun _ : Fin 4 => (2:ℝ)/π)
    (g:=fun μ => ‖seg m (ph (q μ (j μ)))‖) (fun _ _ => by positivity)
    (fun μ _ => seg_low (h.low μ))

lemma segment_apply (q : Fin 4 → Fin m → ℝ) (i : Alias m) (x : Edge) (μ : Fin 4) :
    segmentMap q i x μ = seg m (ph (q μ (i μ))) * x μ := rfl

lemma edge_norm_le {x y : Edge} (h : ∀ μ, ‖x μ‖ ≤ ‖y μ‖) : ‖x‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) (h μ) 2

lemma segment_contract (q : Fin 4 → Fin m → ℝ) (i : Alias m) (x : Edge) : ‖segmentMap q i x‖ ≤ ‖x‖ := by
  refine edge_norm_le fun μ => ?_
  rw [segment_apply,norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (seg_le (ph_norm _))

lemma Frequencies.segment_low [NeZero m] (h : Frequencies j q) (x : Edge) : (2/π) * ‖x‖ ≤ ‖segmentMap q j x‖ := by
  have hp : 0 ≤ (2:ℝ)/π := by positivity
  rw [← norm_smul_of_nonneg hp]; refine edge_norm_le fun μ => ?_
  rw [PiLp.smul_apply,norm_smul_of_nonneg hp,segment_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (seg_low (h.low μ)) (norm_nonneg _)

lemma Frequencies.direction_low (h : Frequencies j q) : ‖direction q j‖ ≤ 2*π := by
  have e : ‖direction q j‖^2 ≤ ∑ _μ : Fin 4, π^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_le_sum fun μ _ => pow_le_pow_left₀ (norm_nonneg _) ((slope_le _).trans (h.low μ)) 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e; nlinarith [Real.pi_pos]
end

section
variable {m : ℕ} {q : Fin 4 → Fin m → ℝ} {a : Alias m}

/-! Exact Fourier response of the v186 refined block, with the centered phase retained. -/
noncomputable def digit (t : Alias m) (μ : Fin 4) : ℤ := ((t μ).val : ℤ) - ↑(m / 2 : ℕ)

noncomputable def phaseProd (q : Fin 4 → Fin m → ℝ) (i : Alias m) (z : Fin 4 → ℤ) : ℂ := ∏ μ, ph (q μ (i μ)) ^ z μ

theorem cube_sum (q : Fin 4 → Fin m → ℝ) (i : Alias m) :
    ((m:ℂ)^4)⁻¹ * (∑ t : Alias m, phaseProd q i (digit t)) = cube q i := by
  let a (μ : Fin 4) (l : Fin m) := ph (q μ (i μ)) ^ ((l.val:ℤ) - ↑(m/2))
  have he (μ : Fin 4) : ∑ l, a μ l = (ph (q μ (i μ)))⁻¹^(m/2) * ∑ l ∈ range m, ph (q μ (i μ)) ^ l := by
    rw [← Fin.sum_univ_eq_sum_range (fun l => ph (q μ (i μ)) ^ l), Finset.mul_sum]
    exact sum_congr rfl fun l _ => by
      have hn : ph (q μ (i μ)) ≠ 0 := Complex.exp_ne_zero _
      simp only [a,zpow_sub₀ hn,div_eq_mul_inv,mul_comm,zpow_natCast,inv_pow]
  change _ * (∑ t : Alias m, ∏ μ, a μ (t μ)) = _
  rw [← Fintype.prod_sum a]; simp_rw [he, cube, seg, ← mul_div_assoc, prod_div_distrib]
  simp [div_eq_mul_inv,mul_comm]

/-! Orthogonality of the aliases over a single refined cell. -/
def relative (q : Fin 4 → Fin m → ℝ) (i : Alias m) (μ : Fin 4) (b : Fin m) : ℝ := q μ b - q μ (i μ)

theorem ph_relative (q : Fin 4 → Fin m → ℝ) (i : Alias m) (μ : Fin 4) (b : Fin m) :
    ph (relative q i μ b) = ph (q μ b) / ph (q μ (i μ)) := by
  rw [ph,relative,Complex.ofReal_sub,mul_sub,Complex.exp_sub]; rfl

theorem phase_norm (q : Fin 4 → Fin m → ℝ) (i : Alias m) (z : Fin 4 → ℤ) : ‖phaseProd q i z‖ = 1 := by
  simp [phaseProd,norm_prod,norm_zpow,ph_norm]

theorem phase_relative (q : Fin 4 → Fin m → ℝ) (i j : Alias m) (z : Fin 4 → ℤ) :
    phaseProd (relative q i) j z = phaseProd q j z * conj (phaseProd q i z) := by
  have hu : phaseProd q i z * conj (phaseProd q i z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
  have he : phaseProd (relative q i) j z = phaseProd q j z / phaseProd q i z := by
    simp only [phaseProd,ph_relative,div_zpow,prod_div_distrib]
  rw [he,div_eq_mul_inv,inv_eq_of_mul_eq_one_right hu]

theorem Frequencies.cube_relative [NeZero m] (h : Frequencies a q) (i j : Alias m) :
    cube (relative q i) j = if i = j then 1 else 0 := by
  split
  · subst j
    have he (μ : Fin 4) : ph (relative q i μ (i μ)) = 1 := by
      rw [ph_relative,div_self (show ph (q μ (i μ)) ≠ 0 from Complex.exp_ne_zero _)]
    simp [cube,he,seg_one]
  rename_i hij
  obtain ⟨μ,hm⟩ := Function.ne_iff.mp hij; have hn : ph (q μ (i μ)) ≠ 0 := Complex.exp_ne_zero _
  have hr : ph (relative q i μ (j μ)) ^ m = 1 := by
    rw [ph_relative,div_pow,h.phase μ (j μ) (i μ),div_self (pow_ne_zero m hn)]
  have he : ph (relative q i μ (j μ)) ≠ 1 := by
    rw [ph_relative]; exact fun e => hm ((h.unique μ) ((div_eq_one_iff_eq hn).mp e)).symm
  have hs := seg_slope (m := m) (ph (relative q i μ (j μ))); rw [hr,sub_self] at hs
  have hz := (mul_eq_zero.mp hs).resolve_right (mul_ne_zero (by exact_mod_cast NeZero.ne m) (sub_ne_zero.mpr he))
  exact Finset.prod_eq_zero (mem_univ μ) (by rw [hz,mul_zero])

theorem Frequencies.orthogonal [NeZero m] (h : Frequencies a q) (i j : Alias m) :
    ((m:ℂ)^4)⁻¹ * (∑ t : Alias m, phaseProd q j (digit t) * conj (phaseProd q i (digit t))) =
      if i = j then 1 else 0 := by
  simp_rw [← phase_relative]; rw [cube_sum,h.cube_relative]

open Matrix

/-! The normalized alias change of basis inside a centered cube. -/
def aliasMatrix (q : Fin 4 → Fin m → ℝ) : Matrix (Alias m) (Alias m) ℂ :=
  Matrix.of fun t i => ((m:ℂ)^2)⁻¹ * phaseProd q i (digit t)

theorem Frequencies.left_inverse [NeZero m] (h : Frequencies a q) : (aliasMatrix q)ᴴ * aliasMatrix q = 1 := by
  ext i j; rw [Matrix.mul_apply,Matrix.one_apply,← h.orthogonal,Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Matrix.conjTranspose_apply,aliasMatrix,Matrix.of_apply,starRingEnd_apply,
    star_mul',star_inv₀,star_pow,star_natCast]
  ring

theorem Frequencies.right_inverse [NeZero m] (h : Frequencies a q) : aliasMatrix q * (aliasMatrix q)ᴴ = 1 :=
  mul_eq_one_comm.mp h.left_inverse

def aliasChange (A : Type) [DecidableEq A] (q : Fin 4 → Fin m → ℝ) := (1 : Matrix A A ℂ) ⊗ₖ aliasMatrix q

theorem Frequencies.aliasChange_unitary [NeZero m] (h : Frequencies a q)
    (A : Type) [Fintype A] [DecidableEq A] : aliasChange A q * (aliasChange A q)ᴴ = 1 := by
  rw [aliasChange, conjTranspose_kronecker, ← mul_kronecker_mul, h.right_inverse]; simp

def ghostB {ι : Type} (r : ι → ℂ) : Matrix (Fin 3) (Fin 3 × ι) ℂ :=
  Matrix.of fun c i => if c = i.1 then r i.2 else 0

theorem cube_matrix {m : ℕ} (q : Fin 4 → Fin m → ℝ) :
    ghostB (cube q) = ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹) * aliasChange (Fin 3) q := by
  let B := ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹)
  let T := aliasChange (Fin 3) q
  ext x ⟨y,i⟩; rw [Matrix.mul_apply]
  by_cases h : x = y
  · simp [B,T,aliasChange,ghostB,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,
      Finset.sum_ite_irrel,h,aliasMatrix,← Finset.mul_sum,← cube_sum]
    ring
  · simp [B,T,aliasChange,ghostB,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite, Finset.sum_ite_irrel,h]

/-! Centered cube weights form a coisometry. This exact identity
removes the second copy of the averaged divergence at the flat field. -/
theorem cube_ortho [NeZero m] (hq : Frequencies a q) : ghostB (cube q) * (ghostB (cube q))ᴴ = 1 := by
  let B := ghostB (fun _ : Alias m => ((m:ℂ)^2)⁻¹)
  let T := aliasChange (Fin 3) q; have ht : T * Tᴴ = 1 := hq.aliasChange_unitary _
  rw [show ghostB (cube q) = B * T from cube_matrix q,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B T,ht,Matrix.mul_one]
  ext x y; rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases h : x = y
  · simp [B,ghostB,Fintype.sum_prod_type,h,ite_mul,Finset.sum_ite_irrel,Alias,nsmul_eq_mul]
    have hn : (m:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  · simp [B,ghostB,Fintype.sum_prod_type,h,Ne.symm h,ite_mul,Finset.sum_ite_irrel]

/-- The diagonal entry gives the sharp scalar bound used by both inverses. -/
lemma Frequencies.weights [NeZero m] (h : Frequencies a q) : ∑ i, ‖cube q i‖^2 ≤ 1 := by
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) (cube_ortho h)
  suffices hs : ((∑ i, ‖cube q i‖^2 : ℝ) : ℂ) = 1 from le_of_eq (by exact_mod_cast hs)
  simpa [Matrix.mul_apply, ghostB, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum] using he
end

section
variable {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ}

lemma Frequencies.block (h : Frequencies j q) : Block j (direction q) (cube q) (segmentMap q) (((2:ℝ)/π)^5)⁻¹ := by
  refine ⟨h.weights, segment_contract q, ?_, by positivity, ?_, ?_⟩
  · intro x; rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm, pow_succ, mul_assoc,norm_smul]
    exact mul_le_mul h.cube_low (h.segment_low x) (by positivity) (norm_nonneg _)
  · intro i; ext μ; rw [segment_apply,segment_apply]
    change seg m (ph (q μ (i μ))) * slope m (ph (q μ (i μ))) = seg m (ph (q μ (j μ))) * slope m (ph (q μ (j μ)))
    rw [seg_slope,seg_slope,h.phase μ (i μ) (j μ)]
  · intro i hi; obtain ⟨μ,he⟩ := Function.ne_iff.mp hi
    exact le_trans (by norm_num : (1:ℝ) ≤ 2)
      ((slope_high (h.box μ (i μ)) (h.other μ (i μ) he)).trans (PiLp.norm_apply_le (direction q i) μ))

end

/-! Uniform flat bound for the actual trigonometric formulas at every real
coarse momentum and odd blocking length. No spectral input is assumed. -/
noncomputable def branch (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) : ℝ :=
  (p μ + ((i.val:ℝ)-n) * (2*π)) / ((2*n+1:ℕ):ℝ)

noncomputable def center (n : ℕ) : Alias (2*n+1) := fun _ => ⟨n,by omega⟩

variable {p : Fin 4 → ℝ}

lemma scaled_branch (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) :
    ((2*n+1:ℕ):ℝ) * branch n p μ i = p μ + ((i.val:ℝ)-n) * (2*π) :=
  mul_div_cancel₀ _ (by positivity)

lemma branch_box (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (μ : Fin 4) (i : Fin (2*n+1)) :
    -π ≤ branch n p μ i ∧ branch n p μ i < π := by
  have hi : (i.val : ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show i.val ≤ 2*n by omega)
  have hn : 0 < ((2*n+1:ℕ):ℝ) := by positivity
  rw [branch, le_div_iff₀ hn, div_lt_iff₀ hn]; push_cast; constructor
  · nlinarith [(hp μ).1, Real.pi_pos, Nat.cast_nonneg (α:=ℝ) i.val]
  · nlinarith [(hp μ).2, Real.pi_pos]

lemma branch_phase (n : ℕ) (p : Fin 4 → ℝ) (μ : Fin 4) (i : Fin (2*n+1)) :
    ph (branch n p μ i) ^ (2*n+1) = ph (p μ) := by
  rw [ph_pow, scaled_branch, ph, ph, Complex.ofReal_add, mul_add, Complex.exp_add]
  have he : Complex.I * (↑(((i.val:ℝ)-n)*(2*π)) : ℂ) = (((i.val : ℤ) - n : ℤ):ℂ) * (2*π*Complex.I) := by
    push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I,mul_one]

lemma ph_injective {x y : ℝ} (hx : -π ≤ x ∧ x < π) (hy : -π ≤ y ∧ y < π) (he : ph x = ph y) : x = y := by
  apply Circle.exp_injOn_Ico (a := -π) (b := π) (by linarith) hx hy
  apply Subtype.ext; simpa only [Circle.coe_exp, ph, mul_comm Complex.I] using he

lemma branch_frequencies (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) : Frequencies (center n) (branch n p) := by
  constructor
  · exact fun μ i => abs_le.mpr ⟨(branch_box n hp μ i).1,(branch_box n hp μ i).2.le⟩
  · intro μ; rw [scaled_branch]; simpa [center] using (abs_le.mpr ⟨(hp μ).1,(hp μ).2.le⟩)
  · intro μ i hi; rw [scaled_branch]
    have hneq : i.val ≠ n := fun e => hi (Fin.ext e); rcases lt_or_gt_of_ne hneq with h|h
    · have h' : (i.val:ℝ)+1 ≤ n := by exact_mod_cast (show i.val+1 ≤ n by omega)
      exact le_trans (by nlinarith [Real.pi_pos, (hp μ).2]) (neg_le_abs _)
    · have h' : (n:ℝ)+1 ≤ i.val := by exact_mod_cast (show n+1 ≤ i.val by omega)
      exact le_trans (by nlinarith [Real.pi_pos, (hp μ).1]) (le_abs_self _)
  · intro μ i k; rw [branch_phase,branch_phase]
  · intro μ i k e; have hb := ph_injective (branch_box n hp μ i) (branch_box n hp μ k) e
    have ht := congrArg (fun t => ((2*n+1:ℕ):ℝ) * t) hb; rw [scaled_branch,scaled_branch] at ht
    suffices hval : (i.val:ℝ) = (k.val:ℝ) from Fin.ext (by exact_mod_cast hval)
    exact sub_left_inj.mp <| mul_right_cancel₀ (by positivity : 2*π ≠ 0) (add_left_cancel ht)

end FlatMode
end
