import YangMills.ConstantLinks.ModeSymbol
noncomputable section
open Finset
open scoped Real ComplexConjugate
namespace FlatMode
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! The bordered ghost inverse on the same real fibers. The estimate is
in normalized coordinates and holds for the zero frequency as well. -/
def ghostFine (d a x : ι → ℂ) (v : ℂ) (i : ι) : ℂ := (‖d i‖:ℂ)^2 * x i + conj (a i) * v
def ghostTop (a x : ι → ℂ) : ℂ := ∑ i, a i * x i

open scoped InnerProductSpace

omit [DecidableEq ι] in
/-- For both saddle systems the two coupling terms cancel when we pair
the fine output with x and subtract the pairing of v with the top output.
It suffices to bound the solution at the geometric mean of its norm
and the larger residual norm. -/
private lemma saddle_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {x f : ι → E} {v g : E} {C : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → max (ell f) ‖g‖ ≤ t → ((∑ i, ⟪f i,x i⟫_ℂ) - ⟪v,g⟫_ℂ).re ≤ t^2 → ell x + ‖v‖ ≤ C*t) :
    ell x ^ 2 + ‖v‖^2 ≤ max 1 (C^2) ^ 2 * (ell f ^ 2 + ‖g‖^2) := by
  let U := ell x + ‖v‖; let R := max (ell f) ‖g‖
  have hr : 0 ≤ R := (ell_nonneg _).trans (le_max_left ..)
  suffices hm : U ≤ max 1 (C^2) * R by
    have hu : ell x^2 + ‖v‖^2 ≤ U^2 := by unfold U; nlinarith only [mul_nonneg (ell_nonneg x) (norm_nonneg v)]
    refine hu.trans ((pow_le_pow_left₀ (add_nonneg (ell_nonneg _) (norm_nonneg _)) hm 2).trans ?_)
    rw [mul_pow]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases max_choice (ell f) ‖g‖ with h|h <;> unfold R <;> rw [h] <;> linarith [sq_nonneg (ell f),sq_nonneg ‖g‖]
  by_cases he : U ≤ R
  · exact he.trans (le_mul_of_one_le_left hr (le_max_left ..))
  have hu := hr.trans_lt (lt_of_not_ge he)
  let t := Real.sqrt (U * R); have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hsq : t^2 = U * R := Real.sq_sqrt (mul_nonneg hu.le hr)
  have hr' : R ≤ t := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul_of_nonneg_right (lt_of_not_ge he).le hr)
  have hb : U ≤ C*t := by
    apply h t ht hr'; refine hsq.symm ▸ (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have hp : ‖∑ i, ⟪f i,x i⟫_ℂ‖ ≤ ell f * ell x := (norm_sum_le_of_le univ (f := fun i => ⟪f i,x i⟫_ℂ)
      (fun i _ => norm_inner_le_norm (f i) (x i))).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
    refine (add_le_add hp (norm_inner_le_norm _ _)).trans ?_
    unfold U; rw [add_mul,mul_comm (ell f)]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (ell_nonneg _))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ hu
  have hc := pow_le_pow_left₀ hu.le hb 2; rw [mul_pow,hsq,mul_left_comm,sq] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hr) hu.le)

def ghostConstant (c : ℝ) : ℝ := max 1 ((5/c+2)^2)

/-- The energy controls the fine gradient. The low equation alone then
controls the multiplier, even when the lowest frequency is zero. -/
lemma ghost_inverse (d a x : ι → ℂ) (v : ℂ) (j : ι) (ha : ∑ i, ‖a i‖^2 ≤ 1)
    (hh : ∀ i, i ≠ j → 1 ≤ 2 * ‖d i‖^2) (ht : ‖d j‖ ≤ 1) {c : ℝ} (hc : 0 < c) (hc' : c ≤ ‖a j‖) :
    ell x^2 + ‖v‖^2 ≤ ghostConstant c ^ 2 * (ell (ghostFine d a x v)^2 + ‖ghostTop a x‖^2) := by
  apply saddle_estimate; intro t ht₀ hr he; let f := ghostFine d a x v
  have hg : grad d x ^ 2 ≤ t^2 := by
    have eq : (∑ i, ⟪f i,x i⟫_ℂ) - ⟪v,ghostTop a x⟫_ℂ = (grad d x ^ 2 : ℝ) := by
      rw [grad_sq,Complex.ofReal_sum,ghostTop,inner_sum,← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
      simp only [f,ghostFine,RCLike.inner_apply',map_add,map_mul,
        starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul']
      ring
    rwa [← Complex.ofReal_re (grad d x ^ 2),← eq]
  have hv : ‖v‖ ≤ 2*t/c := by
    have hf : ‖f j‖ ≤ t := by
      exact (Real.le_sqrt_of_sq_le (single_le_sum (f:=fun i => ‖f i‖^2)
        (fun i _ => sq_nonneg _) (mem_univ j))).trans (max_le_iff.mp hr).1
    have hx : ‖d j‖ * ‖x j‖ ≤ t := by
      rw [grad_sq] at hg; refine le_of_sq_le_sq ?_ ht₀; rw [mul_pow]
      exact (single_le_sum (f:=fun i => ‖d i‖^2 * ‖x i‖^2) (fun i _ => by positivity) (mem_univ j)).trans hg
    rw [le_div_iff₀ hc,mul_comm,two_mul]; refine (mul_le_mul_of_nonneg_right hc' (norm_nonneg v)).trans ?_
    rw [← Complex.norm_conj,← norm_mul,show conj (a j) * v = f j - (‖d j‖:ℂ)^2 * x j from
      (add_sub_cancel_left _ _).symm]
    refine (norm_sub_le _ _).trans (add_le_add hf ?_)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),sq,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) ht).trans hx
  have hl : ‖x j‖ ≤ (1/c) * ‖a j • x j‖ := by
    rw [norm_smul, one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact mul_le_mul_of_nonneg_right hc' (norm_nonneg _)
  let H (i : ι) := 4 * (‖d i‖^2 * ‖x i‖^2)
  have hs : Real.sqrt (∑ i, H i) ≤ 2*t := by
    unfold H
    rw [Real.sqrt_le_left (by positivity),← mul_sum,← grad_sq,mul_pow]; linarith only [hg]
  have h := low_high x (fun _ z => z) ha (fun _ _ => le_rfl) (by positivity) hl H
    (fun _ => by unfold H; positivity) (fun i hi => by
      unfold H
      linarith only [mul_le_mul_of_nonneg_right (hh i (mem_erase.mp hi).1) (sq_nonneg ‖x i‖),
        sq_nonneg ‖x i‖])
  have ho : ‖ghostTop a x‖ ≤ t := (max_le_iff.mp hr).2
  refine (add_le_add h hv).trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add ho hs) (by positivity : 0 ≤ 1/c)) hs) le_rfl).trans_eq ?_)
  ring

def scale (d : Edge) := Real.sqrt (1 + ‖d‖^2)
def weightedD (d : ι → Edge) (i : ι) : ℂ := (‖d i‖ : ℂ) / scale (d i)
def weightedR (d : ι → Edge) (r : ι → ℂ) (i : ι) : ℂ := r i / scale (d i)

lemma scale_pos (x : Edge) : 0 < scale x := Real.sqrt_pos.mpr (by positivity)
lemma scale_sq (x : Edge) : scale x ^ 2 = 1 + ‖x‖^2 := Real.sq_sqrt (by positivity)
lemma scale_ge (x : Edge) : 1 ≤ scale x := by nlinarith [scale_pos x, scale_sq x]

omit [Fintype ι] [DecidableEq ι] in
lemma normD (d : ι → Edge) (i : ι) : ‖weightedD d i‖^2 = ‖d i‖^2 / (1+‖d i‖^2) := by
  rw [weightedD,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),abs_of_pos (scale_pos _),div_pow,scale_sq]

omit [Fintype ι] [DecidableEq ι] in
lemma normR (d : ι → Edge) (r : ι → ℂ) (i : ι) : ‖weightedR d r i‖ = ‖r i‖ / scale (d i) := by
  rw [weightedR,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]

/-- Off the central alias the weighted Laplacian is at least one half. -/
lemma Frequencies.high_norm {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ}
    (h : Frequencies j q) (i : Alias m) (hi : i ≠ j) : 1 ≤ 2 * ‖weightedD (direction q) i‖^2 := by
  rw [normD,← mul_div_assoc, le_div_iff₀ (by positivity)]; nlinarith [h.block.high i hi]

/-- Estimate on the normalized bordered ghost with the same low-mode constant. -/
theorem Frequencies.ghost_gap {m : ℕ} [NeZero m] {j : Alias m} {q : Fin 4 → Fin m → ℝ}
    (h : Frequencies j q) (x : Alias m → ℂ) (v : ℂ) :
    let d := direction q; let a := weightedR d (cube q)
    ell x^2 + ‖v‖^2 ≤ ghostConstant ((2/π)^4 / (1+2*π)) ^ 2 *
      (ell (ghostFine (weightedD d) a x v)^2 + ‖ghostTop a x‖^2) := by
  let d := direction q
  have hlo : scale (d j) ≤ 1+2*π := by
    nlinarith [(h.direction_low : ‖d j‖ ≤ 2*π), scale_sq (d j), Real.pi_pos, norm_nonneg (d j)]
  refine ghost_inverse _ _ _ _ j ?_ h.high_norm ?_ (by positivity) ?_
  · refine le_trans (sum_le_sum (fun i _ => ?_)) h.weights; rw [normR]
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (scale_pos _).le) (div_le_self (norm_nonneg _) (scale_ge _)) 2
  · apply le_of_sq_le_sq _ zero_le_one
    rw [normD, one_pow]; exact div_le_one_of_le₀ (le_add_of_nonneg_left zero_le_one) (by positivity)
  · rw [normR]
    exact (div_le_div_of_nonneg_right h.cube_low (by positivity : (0:ℝ) ≤ 1+2*π)).trans
      (div_le_div_of_nonneg_left (norm_nonneg _) (scale_pos _) hlo)
end FlatMode

open scoped InnerProductSpace
namespace FlatMode
section
variable {ι : Type*} [Fintype ι]

/-! The normalized flat edge saddle and its exact energy identity. -/
def weight (d x : ι → Edge) (i : ι) : Edge := ((scale (d i):ℂ)⁻¹) • x i
def meanDiv (d : ι → Edge) (r : ι → ℂ) (u : ι → Edge) : ℂ := ∑ i, r i * div d u i

def edgeAction (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (u : ι → Edge) (v : Edge) (i : ι) : Edge :=
  ((‖d i‖:ℂ)^2) • u i - (conj (r i) * meanDiv d r u) • d i + conj (r i) • LinearMap.adjoint (B i) v

def edgeFine (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge)
    (x : ι → Edge) (v : Edge) : ι → Edge := weight d (edgeAction d r B (weight d x) v)

def edgeTop (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge)
    (C : Edge → Edge) (x : ι → Edge) (v : Edge) : Edge := coarse r B (weight d x) - C v

lemma weighted_energy (d x : ι → Edge) : ell (weight d x) ^ 2 + grad d (weight d x) ^ 2 = ell x ^ 2 := by
  rw [ell_sq,grad_sq,ell_sq,← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [← one_add_mul,← scale_sq,weight,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _),mul_pow,← mul_assoc,← mul_pow,mul_inv_cancel₀ (scale_pos _).ne', one_pow,one_mul]

lemma action_energy (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (u : ι → Edge) (v : Edge) :
    ∑ i, ⟪edgeAction d r B u v i,u i⟫_ℂ = ((grad d u ^ 2 - ‖meanDiv d r u‖^2 : ℝ):ℂ) + ⟪v,coarse r B u⟫_ℂ := by
  rw [grad_sq,Complex.ofReal_sub,Complex.ofReal_pow,← Complex.conj_mul', Complex.ofReal_sum,coarse,inner_sum]
  conv_rhs => lhs; rhs; rhs; unfold meanDiv
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  rw [edgeAction,inner_add_left,inner_sub_left,inner_smul_left,inner_smul_left,inner_smul_left,
    inner_self_eq_norm_sq_to_K,LinearMap.adjoint_inner_left,inner_smul_right,
    map_mul,starRingEnd_self_apply,map_pow,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  unfold div; ring!

lemma edge_energy (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (C : Edge → Edge) (x : ι → Edge) (v : Edge) :
    let u := weight d x
    ((∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ) - ⟪v,edgeTop d r B C x v⟫_ℂ).re =
      grad d u ^ 2 - ‖meanDiv d r u‖^2 + (⟪v,C v⟫_ℂ).re := by
  intro u
  suffices he : (∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ) - ⟪v,edgeTop d r B C x v⟫_ℂ =
      ((grad d u ^ 2 - ‖meanDiv d r u‖^2 : ℝ):ℂ) + ⟪v,C v⟫_ℂ by rw [he,Complex.add_re,Complex.ofReal_re]
  have hs : ∑ i, ⟪edgeFine d r B x v i,x i⟫_ℂ = ∑ i, ⟪edgeAction d r B u v i,u i⟫_ℂ := by
    refine sum_congr rfl fun i _ => ?_
    change ⟪(scale (d i):ℂ)⁻¹ • edgeAction d r B u v i,x i⟫_ℂ = ⟪edgeAction d r B u v i,(scale (d i):ℂ)⁻¹ • x i⟫_ℂ
    rw [inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal]
  rw [hs,action_energy,edgeTop,inner_sub_right]
  change _ + ⟪v,coarse r B u⟫_ℂ - (⟪v,coarse r B u⟫_ℂ - _) = _; abel
end

/-! Uniform inverse estimate for the normalized edge saddle with only
the last noise slot. The earlier slots are a small norm perturbation. -/
def edgeLoss (A c T : ℝ) := (A+2)*(1+2*(T+1)/c^2)

/-- Subtract the coarse gradient from the divergence. Every segment map
sends its fine gradient dᵢ to the same vector D. Thus the squared norm
of dᵢ − Bᵢ*D drops by at least ‖D‖², and the low alias alone gives a
strict contraction after summation. No division by a frequency is used. -/
private lemma Block.divergence {ι : Type} [Fintype ι] [DecidableEq ι] {j : ι} {d : ι → Edge} {r : ι → ℂ}
    {B : ι → Edge →ₗ[ℂ] Edge} {A c : ℝ} (h : Block j d r B A) (hc : 0 < c) (hr : c ≤ ‖r j‖) (hl : c * ‖d j‖ ≤
    ‖r j‖ * ‖B j (d j)‖) (u : ι → Edge) : ‖meanDiv d r u‖ ≤ (1-c^2/2) * grad d u + ‖d j‖ * ‖coarse r B u‖ := by
  let D := B j (d j)
  let e (i : ι) := d i - LinearMap.adjoint (B i) D
  have he (i) : ‖e i‖^2 ≤ ‖d i‖^2 - ‖D‖^2 := by
    let w := LinearMap.adjoint (B i) D
    have hw : ‖w‖^2 ≤ ‖D‖ * ‖w‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) w]; unfold w; rw [LinearMap.adjoint_inner_left]
      exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (h.contraction _ _) (norm_nonneg _)))
    rw [show e i = d i - LinearMap.adjoint (B i) D from rfl, norm_sub_sq (𝕜:=ℂ),LinearMap.adjoint_inner_right,h.commute]
    change ‖d i‖^2 - 2 * RCLike.re ⟪D,D⟫_ℂ + ‖w‖^2 ≤ _
    rw [inner_self_eq_norm_sq]; nlinarith only [hw,sq_nonneg (‖w‖ - ‖D‖)]
  let b (i : ι) := Real.sqrt (‖r i‖^2 - if i = j then c^2 else 0)
  have hb (i) : b i ^ 2 = ‖r i‖^2 - if i = j then c^2 else 0 := by
    apply Real.sq_sqrt; split_ifs with hi
    · subst i; exact sub_nonneg.mpr (pow_le_pow_left₀ hc.le hr _)
    · simp
  have hs : Real.sqrt (∑ i, b i^2) ≤ 1-c^2/2 := by
    have hs : ∑ i, b i^2 ≤ 1-c^2 := by simp [hb,sum_sub_distrib,h.weights]
    nlinarith only [hs,Real.sq_sqrt (sum_nonneg (s:=univ) (fun i _ => sq_nonneg (b i))),
      sq_nonneg (Real.sqrt (∑ i, b i^2)-1)]
  have hp (i) : ‖r i‖ * ‖e i‖ ≤ b i * ‖d i‖ := by
    apply (sq_le_sq₀ (by positivity) (by unfold b; positivity)).mp
    rw [mul_pow,mul_pow,hb]; have hi := mul_le_mul_of_nonneg_left (he i) (sq_nonneg ‖r i‖)
    split_ifs with hj
    · subst i; have hh : (c * ‖d j‖)^2 ≤ (‖r j‖ * ‖D‖)^2 := pow_le_pow_left₀ (by positivity) hl _
      rw [mul_pow,mul_pow] at hh; linarith only [hi,hh]
    · linarith only [hi,mul_nonneg (sq_nonneg ‖r i‖) (sq_nonneg ‖D‖)]
  have heq : meanDiv d r u - ⟪D,coarse r B u⟫_ℂ = ∑ i, r i * ⟪e i,u i⟫_ℂ := by
    simp only [meanDiv,div,coarse,inner_sum,inner_smul_right,e,inner_sub_left,
      LinearMap.adjoint_inner_left,mul_sub,sum_sub_distrib]
  refine (norm_le_norm_sub_add _ ⟪D,coarse r B u⟫_ℂ).trans (add_le_add ?_
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.contraction _ _) (norm_nonneg _))))
  rw [heq]
  refine (norm_sum_le_of_le univ (f := fun i => r i * ⟪e i,u i⟫_ℂ) (n := fun i => b i * (‖d i‖ * ‖u i‖)) ?_).trans
    ((Real.sum_mul_le_sqrt_mul_sqrt univ b (fun i => ‖d i‖ * ‖u i‖)).trans ?_)
  · intro i _; rw [norm_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _))
  · simp only [mul_pow]; exact mul_le_mul_of_nonneg_right hs (grad_nonneg _ _)

private lemma Block.loss {ι : Type} [Fintype ι] [DecidableEq ι] {j : ι} {d : ι → Edge} {r : ι → ℂ}
    {B : ι → Edge →ₗ[ℂ] Edge} {A c T t : ℝ} (h : Block j d r B A) (hc : 0 < c) (hr : c ≤ ‖r j‖)
    (hl : c * ‖d j‖ ≤ ‖r j‖ * ‖B j (d j)‖) (hd : ‖d j‖ ≤ T) (x : ι → Edge) (ht : 0 ≤ t) (he : grad d (weight d x)^2 -
    ‖meanDiv d r (weight d x)‖^2 ≤ t^2) : ell x ≤ edgeLoss A c T * (‖coarse r B (weight d x)‖ + t) := by
  let u := weight d x; let z := meanDiv d r u
  have ht' := (norm_nonneg _).trans hd
  have hg : grad d u ≤ ‖z‖ + t := by nlinarith only [he,ht,norm_nonneg z,mul_nonneg (norm_nonneg z) ht]
  have hx : ell x ≤ ell u + grad d u := by
    have hw : ell u ^ 2 + grad d u ^ 2 = ell x ^ 2 := weighted_energy d x
    nlinarith only [hw,ell_nonneg u,grad_nonneg d u,mul_nonneg (ell_nonneg u) (grad_nonneg d u)]
  have hq : ‖coarse r B u‖ + grad d u ≤ (1+2*(T+1)/c^2) * (‖coarse r B u‖ + t) := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    refine add_le_add (le_add_of_nonneg_right ht) ?_; rw [le_div_iff₀ (by positivity)]
    linarith only [hg,h.divergence hc hr hl u,mul_le_mul_of_nonneg_right hd (norm_nonneg (coarse r B u)),
      mul_nonneg ht' ht,norm_nonneg (coarse r B u)]
  unfold edgeLoss; rw [mul_assoc]
  have ha := h.positive
  linarith only [hx,h.poincare u,mul_le_mul_of_nonneg_left hq (show 0 ≤ A+2 by positivity), norm_nonneg (coarse r B u)]

def edgeK := edgeLoss ((((2:ℝ)/π)^5)⁻¹) ((2/π)^5) (2*π)
def edgeConstant (a : ℝ) := max 1 ((edgeK*(2+a⁻¹*Real.sqrt a) + Real.sqrt a)^2)

theorem edge_inverse_odd {p : Fin 4 → ℝ} (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π)
    {a : ℝ} (ha : 0 < a) (x : Alias (2*n+1) → Edge) (v : Edge) :
    let q := branch n p
    let d := direction q; let r := cube q
    let B := segmentMap q
    let C : Edge → Edge := fun w => a⁻¹ • w
    ell x^2 + ‖v‖^2 ≤ edgeConstant a ^ 2 * (ell (edgeFine d r B x v)^2 + ‖edgeTop d r B C x v‖^2) := by
  intro q d r B C; let u := weight d x; let z := meanDiv d r u
  apply saddle_estimate; intro t ht hr' hE; rw [edge_energy] at hE
  have he : grad d u^2 - ‖z‖^2 + a⁻¹ * ‖v‖^2 ≤ t^2 := by
    suffices e : (⟪v,C v⟫_ℂ).re = a⁻¹ * ‖v‖^2 by rwa [← e]
    unfold C; rw [← Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]
    change (((a⁻¹:ℝ):ℂ) * (‖v‖:ℂ)^2).re = _; rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have hz : 0 ≤ grad d u^2 - ‖z‖^2 := by
    suffices hi : ‖z‖ ≤ grad d u from sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hi _)
    refine sum_bound r (branch_frequencies n hp).weights univ (div d u)
      (fun i => ‖d i‖^2 * ‖u i‖^2) (fun _ => by positivity) fun i _ => ?_
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hv : ‖v‖ ≤ Real.sqrt a * t := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt ha.le,← inv_mul_le_iff₀ ha]; exact (le_add_of_nonneg_left hz).trans he
  have hq : ‖coarse r B u‖ + t ≤ (2+a⁻¹*Real.sqrt a)*t := by
    have hc := norm_le_norm_sub_add (coarse r B u) (C v)
    rw [show ‖C v‖ = a⁻¹ * ‖v‖ from norm_smul_of_nonneg (inv_nonneg.mpr ha.le) v] at hc
    have h₁ : ‖coarse r B u - C v‖ ≤ t := (max_le_iff.mp hr').2
    linarith only [hc,h₁,mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ha.le)]
  have hf := branch_frequencies n hp
  have hrj : (2/π)^5 ≤ ‖r (center n)‖ :=
    (pow_le_pow_of_le_one (by positivity) ((div_le_one Real.pi_pos).mpr Real.two_le_pi) (by decide)).trans hf.cube_low
  have hlow : (2/π)^5 * ‖d (center n)‖ ≤ ‖r (center n)‖ * ‖B (center n) (d (center n))‖ := by
    rw [pow_succ,mul_assoc]; exact mul_le_mul hf.cube_low (hf.segment_low _) (by positivity) (norm_nonneg _)
  have hx := hf.block.loss (by positivity) hrj hlow hf.direction_low x ht
    ((le_add_of_nonneg_right (show 0 ≤ a⁻¹ * ‖v‖^2 by positivity)).trans he)
  rw [add_mul,mul_assoc]
  exact add_le_add (hx.trans (mul_le_mul_of_nonneg_left hq (show 0 ≤ edgeK by unfold edgeK edgeLoss; positivity))) hv

variable {ι : Type*} [Fintype ι]

/-! Lower bounds for the explicit edge and ghost symbols.
Use the squared Euclidean norm, so the estimates add over colors. -/
abbrev Joint (ι D A : Type*) := (ι → D) × A

def edgeMap (d : ι → Edge) (r : ι → ℂ) (B : ι → Edge →ₗ[ℂ] Edge) (C : Edge → Edge)
    (x : Joint ι Edge Edge) : Joint ι Edge Edge := (edgeFine d r B x.1 x.2,edgeTop d r B C x.1 x.2)

def ghostMap (d a : ι → ℂ) (x : Joint ι ℂ ℂ) : Joint ι ℂ ℂ := (ghostFine d a x.1 x.2,ghostTop a x.1)

def jointSq {D A : Type*} [NormedAddCommGroup D] [NormedAddCommGroup A] (t : Joint ι D A) := ell t.1^2 + ‖t.2‖^2

variable {p : Fin 4 → ℝ}

theorem ghost_invertible (n : ℕ) (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) :
    let q := branch n p; let d := direction q
    ∀ t, jointSq t ≤ ghostConstant ((2/π)^4 / (1+2*π)) ^ 2 *
      jointSq (ghostMap (weightedD d) (weightedR d (cube q)) t) :=
  fun t => (branch_frequencies n hp).ghost_gap t.1 t.2
end FlatMode
end
