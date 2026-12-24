import YangMills.ConstantLinks.Helix
import YangMills.ConstantLinks.ModeMatrix

noncomputable section

namespace YangMills.Construction.Tower.ConstantProbe.Wilson
open YangMills.Construction.InfiniteLattice (AmbientSpace)
open MassivePropagator

/-! The bulk differs from the chosen singular polynomial by the first
trace word and a second-order coefficient vanishing quadratically. -/
def c (q : AmbientSpace) := Real.cos (q 0)
def d (q : AmbientSpace) := Real.cos (q 1)
def u (q : AmbientSpace) := Real.sin (q 0)^2
def v (q : AmbientSpace) := Real.sin (q 1)^2
def w (q : AmbientSpace) := c q + d q
def a2 (q : AmbientSpace) := 88/3 + 32/3*(c q*d q)
def a3 (q : AmbientSpace) := -32*(u q*d q + v q*c q)
def a4 (q : AmbientSpace) := 128*u q*v q
def bulk (z : ℝ) (q : AmbientSpace) :=
  let G := resolvent z q
  (6+w q)*G + (8*c q*d q + 4*(w q)^2 + 8*w q)*G^2 + a3 q*G^3 + a4 q*G^4

theorem words (z : ℝ) (q : AmbientSpace) :
    quartic z q = a2 q * resolvent z q ^ 2 + a3 q * resolvent z q ^ 3 + a4 q * resolvent z q ^ 4 := by
  unfold quartic divergencePart a2 a3 a4 u v c d; ring

theorem bulk_diff (z : ℝ) (q : AmbientSpace) :
    bulk z q - quartic z q = (6+w q)*resolvent z q - (4*(2-w q)*(w q+4) - 8/3*(1-c q*d q))*resolvent z q^2 := by
  rw [words]; unfold bulk a2; ring

theorem w_bounds (q : AmbientSpace) : -2 ≤ w q ∧ w q ≤ 2 ∧ 2*(2-w q) ≤ latticeSymbol q := by
  unfold w c d latticeSymbol; rw [Fin.sum_univ_four]
  have h (i) := abs_le.mp (Real.abs_cos_le_one (q i))
  refine ⟨?_,?_,?_⟩ <;> linarith [h 0,h 1,h 2,h 3]

theorem pointwise {z : ℝ} (hz : 0 ≤ z) (q : AmbientSpace) (hp : 0 < latticeSymbol q + z) :
    |bulk z q - quartic z q| ≤ 8*resolvent z q := by
  have hg : 0 < resolvent z q := by rw [resolvent_eq]; positivity
  obtain ⟨hl,hu,hw⟩ := w_bounds q
  have he : (latticeSymbol q + z)*resolvent z q = 1 := by rw [resolvent_eq, mul_inv_cancel₀ hp.ne']
  have h1 : 2*(2-w q)*resolvent z q ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 2*(2-w q) ≤ latticeSymbol q + z by linarith) hg.le).trans_eq he
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (w q+4)*resolvent z q from mul_nonneg (by linarith) hg.le)
  have hcd : |c q*d q| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have gap : 1-c q*d q ≤ 2-w q := by
    unfold w c d
    linarith only [mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (q 0))) (sub_nonneg.mpr (Real.cos_le_one (q 1)))]
  rw [bulk_diff, abs_le]; constructor
  · linarith only [h2,mul_le_mul_of_nonneg_right hu hg.le,hg,
      mul_le_mul_of_nonneg_right (abs_le.mp hcd).2 (sq_nonneg (resolvent z q))]
  · have h3 : 0 ≤ 4*(2-w q)*(w q+4) - 8/3*(1-c q*d q) := by
      nlinarith only [gap,hu,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ w q+2 by linarith)]
    linarith only [mul_nonneg h3 (sq_nonneg (resolvent z q)),mul_le_mul_of_nonneg_right hu hg.le]

theorem vertex_bounds (q : AmbientSpace) :
    |a2 q| ≤ 40 ∧ |a3 q| ≤ 32*latticeSymbol q ∧ |a4 q| ≤ 32*latticeSymbol q^2 := by
  have hc : |c q| ≤ 1 := Real.abs_cos_le_one _
  have hd : |d q| ≤ 1 := Real.abs_cos_le_one _
  have hu : 0 ≤ u q := sq_nonneg _
  have hv : 0 ≤ v q := sq_nonneg _
  have hs : u q + v q ≤ latticeSymbol q := by
    apply le_trans _ (w_bounds q).2.2; unfold u v w c d
    nlinarith [Real.sin_sq_add_cos_sq (q 0), Real.sin_sq_add_cos_sq (q 1),
      sq_nonneg (1 - Real.cos (q 0)), sq_nonneg (1 - Real.cos (q 1))]
  refine ⟨?_,?_,?_⟩
  · have h : |c q*d q| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hc (abs_nonneg _) hd
    rw [a2,abs_le]
    constructor <;> linarith [abs_le.mp h]
  · unfold a3; rw [abs_mul]; norm_num
    refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hv]
    simpa only [mul_one] using (add_le_add (mul_le_mul_of_nonneg_left hd hu) (mul_le_mul_of_nonneg_left hc hv)).trans
        (by simpa only [mul_one] using hs : u q*1 + v q*1 ≤ latticeSymbol q)
  · unfold a4; rw [abs_of_nonneg (by positivity)]
    nlinarith only [sq_nonneg (u q - v q), pow_le_pow_left₀ (add_nonneg hu hv) hs 2]

/-- Reinstating a mass costs one extra propagator. Only two inverse
powers have to be compared at the unshifted and shifted symbols. -/
private theorem high_word {r : ℕ} (hr : 2 ≤ r) {z l b a : ℝ}
    (hz : 0 < z) (hl : z ≤ l) (hb : 0 ≤ b) (ha : |a| ≤ b*l^(r-2)) :
    |a * l⁻¹ ^ r - a * (l+z)⁻¹ ^ r| ≤ (b*r*4) * (z*(l+z)⁻¹ ^ 3) := by
  have h0 : 0 < l := hz.trans_le hl
  have h₁ := inv_anti₀ h0 (le_add_of_nonneg_right hz.le)
  have h₂ : l⁻¹ ≤ 2*(l+z)⁻¹ := by field_simp; linarith
  have h := abs_pow_sub_pow_le l⁻¹ (l+z)⁻¹ r
  rw [abs_of_pos (inv_pos.mpr h0),abs_of_pos (by positivity : 0 < (l+z)⁻¹),
    max_eq_left h₁,abs_of_nonneg (sub_nonneg.mpr h₁),
    show l⁻¹ - (l+z)⁻¹ = z*l⁻¹*(l+z)⁻¹ by field_simp <;> ring,
    show r-1 = r-2+1 by omega,pow_succ] at h
  rw [← mul_sub,abs_mul]; refine (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = b*r*z*(l+z)⁻¹*l⁻¹^2 := by rw [inv_pow]; field_simp
    _ ≤ b*r*z*(l+z)⁻¹*(2*(l+z)⁻¹)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity)
    _ = _ := by ring

theorem high_diff {z : ℝ} (hz : 0 < z) (q : AmbientSpace) (h : z ≤ latticeSymbol q) :
    |quartic 0 q - quartic z q| ≤ 1216*(z*resolvent z q^3) := by
  obtain ⟨h₂,h₃,h₄⟩ := vertex_bounds q
  rw [words, words, resolvent_eq, resolvent_eq, add_zero, add_sub_add_comm, add_sub_add_comm]
  have g₂ := high_word (r:=2) (by norm_num) hz h (by norm_num : (0:ℝ) ≤ 40) (a:=a2 q) (by simpa using h₂)
  have g₃ := high_word (r:=3) (by norm_num) hz h (by norm_num : (0:ℝ) ≤ 32) (a:=a3 q) (by simpa using h₃)
  have g₄ := high_word (r:=4) (by norm_num) hz h (by norm_num : (0:ℝ) ≤ 32) (a:=a4 q) (by simpa using h₄)
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add g₂ g₃)) g₄).trans ?_)
  norm_num; linarith

theorem bulk_bound (z z' : ℝ) (q : AmbientSpace) (hz : 0 < z) (hz' : z' = z ∨ (z' = 0 ∧ z ≤ latticeSymbol q)) :
    |bulk z' q - quartic z q| ≤ 16*resolvent z q + 1216*(resolvent (z/2) q^2 - resolvent z q^2) := by
  -- A dyadic difference of squares controls the third power without another integral.
  have hsq : z*resolvent z q^3 ≤ resolvent (z/2) q^2 - resolvent z q^2 := by
    rw [resolvent_eq,resolvent_eq]; have hl := latticeSymbol_nonneg q
    apply sub_nonneg.mp; field_simp
    ring_nf; positivity
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by norm_num)))
  have hg := resolvent_pos hz q
  rcases hz' with rfl|⟨rfl,h⟩
  · exact (pointwise hz.le q (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz)).trans
      (by nlinarith only [hg, show 0 ≤ z' * resolvent z' q ^ 3 by positivity])
  · refine (abs_sub_le _ (quartic 0 q) _).trans (add_le_add ?_ (high_diff hz q h))
    have hl := hz.trans_le h; refine (pointwise le_rfl q (by simpa using hl)).trans ?_
    rw [resolvent_eq, resolvent_eq, add_zero]; field_simp; linarith
end YangMills.Construction.Tower.ConstantProbe.Wilson

namespace YangMills.Construction.RunningCouplingSlope.Helix
open scoped Real
open Topology Tower ColdStepAtMirrorFrames.GridBochner InfiniteLattice Tower.MassivePropagator
open Tower.ConstantProbe FlatMode

section
open Filter

section
open Set MeasureTheory

section
variable {J : Type} [Fintype J] [DecidableEq J]

/-! A finite, real-momentum criterion for UniformComparison. -/
omit [Fintype J] [DecidableEq J] in
theorem cellCorner_bounds {R : ℝ} (hR : 0 < R) {N : ℕ} [NeZero N] (k : J → ZMod N) (j : J) :
    -R ≤ cellCorner R N k j ∧ cellCorner R N k j < R := by
  have hs := cellSide_pos hR (NeZero.pos N)
  have hv : ((k j).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (k j)
  have he := mul_lt_mul_of_pos_right hv hs; rw [natCast_mul_cellSide (NeZero.pos N)] at he
  unfold cellCorner; exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem left_sum_limit {R : ℝ} (hR : 0 < R) {F : (J → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => cellSide R (n + 1) ^ Fintype.card J *
        ∑ k : J → ZMod (n + 1), F (cellCorner R (n + 1) k)) atTop (𝓝 (∫ y in halfOpenBox J R, F y)) := by
  refine tagged_riemann_sum_tendsto hR hF (cellCorner R) ?_
  intro N _ k; have h := cellCorner_bounds hR k
  exact ⟨fun j _ => ⟨(h j).1,(h j).2.le⟩, fun j =>
    ⟨le_rfl, le_add_of_nonneg_right (cellSide_pos hR (NeZero.pos N)).le⟩⟩
end

noncomputable def grid (m : ℕ) [NeZero m] (F : AmbientSpace → ℝ) : ℝ :=
  ((m : ℝ)^4)⁻¹ * ∑ u : Fin 4 → ZMod m, F (cellCorner Real.pi m u)

theorem grid_limit {m : ℕ → ℕ} [∀ n, NeZero (m n)] (hm : Tendsto m atTop atTop)
    {F : AmbientSpace → ℝ} (hF : Continuous F) : Tendsto (fun n => grid (m n) F) atTop (𝓝 (brillouinAverage F)) := by
  have h := left_sum_limit Real.pi_pos hF
  have he : (∫ y in halfOpenBox (Fin 4) Real.pi, F y) =
      ∫ y in Set.Icc (fun _ : Fin 4 => -Real.pi) (fun _ => Real.pi), F y := by
    rw [halfOpenBox, volume_pi, setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc]
  rw [he] at h
  have hm' : Tendsto (fun n => m n - 1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hm
  apply (((h.comp hm').const_mul ((2 * Real.pi)^4)⁻¹)).congr'
  filter_upwards with n
  have hmn : 0 < m n := NeZero.pos _
  simp only [Function.comp_apply, Nat.sub_add_cancel hmn, Fintype.card_fin, grid, cellSide]; field_simp

  have hs (u v : ℕ) [NeZero u] [NeZero v] (e : u = v) : (∑ k : Fin 4 → ZMod u, F (cellCorner Real.pi u k)) =
      (∑ k : Fin 4 → ZMod v, F (cellCorner Real.pi v k)) := by subst v; rfl
  exact hs _ _ (Nat.sub_add_cancel hmn)
end

/-! Reduce the uniform comparison to the correction from the bordered blocks.
The finite-grid estimate here needs no separate spin-error hypothesis. -/
def BulkMass (z : ℝ) (μ : AmbientSpace → ℝ) : Prop := ∀ q, μ q = z ∨ μ q = 0 ∧ z ≤ latticeSymbol q

abbrev Momentum (N : ℕ) := Fin 4 → ZMod N

noncomputable def modeMean (m : ℕ) [NeZero m] (F : Momentum m → ℝ) : ℝ := ((m : ℝ)^4)⁻¹ * ∑ p, F p

theorem modeMean_bounded (m : ℕ) [NeZero m] {F : Momentum m → ℝ} {b : ℝ}
    (hF : ∀ q, |F q| ≤ b) : |modeMean m F| ≤ b := by
  have hm := NeZero.pos m
  unfold modeMean Momentum; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => hF i))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (by positivity)]

noncomputable def finiteBulk (μ : AmbientSpace → ℝ) (q : AmbientSpace) := Wilson.bulk (μ q) q

theorem bulk_grid_error (m : ℕ) [NeZero m] {z : ℝ} (hz : 0 < z) {μ : AmbientSpace → ℝ} (hμ : BulkMass z μ) :
    |grid m (finiteBulk μ) - grid m (quartic z)| ≤
      16 * grid m (resolvent z) + 1216 * (grid m (fun q => resolvent (z/2) q ^ 2) -
        grid m (fun q => resolvent z q ^ 2)) := by
  unfold grid
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ)^4)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun i _ => Wilson.bulk_bound z _ _ hz
      (hμ (cellCorner Real.pi m i))))) (by positivity)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- The unknown data are now only the determinant decomposition and the
per-coarse-mode bound. The mass may be chosen anew on every finite lattice. -/
def BorderedCorrection (a : ℝ) (L : ℕ) [NeZero L] : Prop := ∃ B : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
    let z := (((L : ℝ)^k)⁻¹)^2
    ∃ (μ : AmbientSpace → ℝ) (E : Momentum (2*L^n) → ℝ), BulkMass z μ ∧ (∀ p, |E p| ≤ B) ∧
      response a L k n = grid (2 * L^(n+k)) (finiteBulk μ) + modeMean (2 * L^n) E

/-- Only the two terms of the bulk error and the quartic main term
need to pass to an integral. The correction stays bounded on each grid. -/
theorem uniform_of_bordered {a : ℝ} {L : ℕ} [NeZero L] (hL : 1 < L)
    (h : BorderedCorrection a L) : UniformComparison a L := by
  obtain ⟨B,hB⟩ := h; obtain ⟨C,hC⟩ := powerBounds_holds
  let D := 2*C + 1/(16*Real.pi^2)*Real.log 2; refine ⟨B + 16*C + 1216*D + 1,fun k hk => ?_⟩
  let z := (((L : ℝ)^k)⁻¹)^2
  have hz : 0 < z := by unfold z; positivity
  let m := fun n : ℕ => 2 * L^(n+k)
  have hm : Tendsto m atTop atTop := (grows hL).comp (tendsto_add_atTop_nat k)
  have hG := continuous_resolvent hz
  have hq : Continuous (quartic z) := by unfold quartic divergencePart; fun_prop
  have hhalf := half_pos hz
  have h₃ := ((grid_limit hm ((continuous_resolvent hhalf).pow 2)).sub (grid_limit hm (hG.pow 2))).const_mul 1216
  have h₄ := ((grid_limit hm hq).sub_const (brillouinAverage (quartic z))).abs
  have hp := ((((grid_limit hm hG).const_mul 16).add h₃).const_add B).add h₄
  have hz1 : z ≤ 1 := by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL.le
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
  obtain ⟨hc,hmain⟩ := hC z hz; have hh := (abs_le.mp ((hC _ hhalf).2 (by linarith))).2
  rw [show 1/(z/2) = 2*(1/z) by field_simp, Real.log_mul (by norm_num) (by positivity)] at hh
  have he := hp.eventually (gt_mem_nhds (a := B + 16*C + 1216*D + 1) (by
    rw [sub_self, abs_zero, add_zero]; unfold D
    linarith! only [hc,hh,(abs_le.mp (hmain hz1)).1]))
  filter_upwards [hB k hk,he] with n hn hy
  obtain ⟨μ,E,hμ,hE,hr⟩ := hn
  refine (abs_sub_le _ (grid (m n) (quartic z)) _).trans ((add_le_add ?_ le_rfl).trans hy.le)
  rw [hr,add_comm,add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add (modeMean_bounded (2*L^n) hE)
    (bulk_grid_error (m n) hz hμ))

/-! Centered alias enumeration on the two left-corner grids. The
coarse label is the remainder of the fine label on division by N. -/
def mom (N : ℕ) (k : Momentum N) : AmbientSpace := cellCorner π N k
def Pauli.aliasPoint {m : ℕ} (q : Fin 4 → Fin m → ℝ) (i : Alias m) : AmbientSpace := fun μ => q μ (i μ)

def freq (r : ℕ) (p : AmbientSpace) (i : Alias (2*r+1)) : AmbientSpace := fun μ => branch r p μ (i μ)

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem mom_box (k : Momentum N) : ∀ μ, -π ≤ mom N k μ ∧ mom N k μ < π := cellCorner_bounds Real.pi_pos k

private def momentumDigit (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun x := x.val
  left_inv x := ZMod.natCast_zmod_val x
  right_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)

def aliasEquiv (N m : ℕ) [NeZero N] [NeZero m] : Momentum N × Alias m ≃ Momentum (N*m) :=
  let digit := (Equiv.prodComm (ZMod N) (Fin m)).trans <|
      ((Equiv.refl (Fin m)).prodCongr (momentumDigit N)).trans <|
        finProdFinEquiv.trans <| (finCongr (Nat.mul_comm m N)).trans (momentumDigit (N*m)).symm
  (Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => ZMod N) (fun _ => Fin m)).symm.trans
    ((Equiv.refl (Fin 4)).arrowCongr digit)

theorem mom_alias (r : ℕ) (p : Momentum N) (i : Alias (2*r+1)) :
    mom (N*(2*r+1)) (aliasEquiv N (2*r+1) (p,i)) = freq r (mom N p) i := by
  have := NeZero.pos N
  funext μ
  change -π + (((aliasEquiv N (2*r+1) (p,i)) μ).val : ℝ) * (2*π/(N*(2*r+1):ℕ)) =
    (-π + ((p μ).val : ℝ) * (2*π/N) + ((i μ).val-(r:ℝ))*(2*π)) / (↑(2*r+1:ℕ):ℝ)
  have hv := congrArg Fin.val ((momentumDigit (N*(2*r+1))).apply_symm_apply
      ((finCongr (Nat.mul_comm (2*r+1) N)) (finProdFinEquiv (i μ, momentumDigit N (p μ)))))
  change ((aliasEquiv N (2*r+1) (p,i)) μ).val = (p μ).val + N * (i μ).val at hv
  rw [hv]; push_cast
  field_simp; ring

theorem sum_alias (N : ℕ) [NeZero N] (r : ℕ) (F : AmbientSpace → ℝ) :
    ∑ k : Momentum (N*(2*r+1)), F (mom _ k) = ∑ p : Momentum N, ∑ i, F (freq r (mom N p) i) := by
  rw [← Equiv.sum_comp (aliasEquiv N (2*r+1)) (fun k => F (mom _ k)), Fintype.sum_prod_type]
  simp only [mom_alias]
end

/-! Match the mass convention in the grid comparison to a single alias.
At the zone boundary the central cell includes its left endpoint. -/
noncomputable def centralMass (m : ℕ) (q : AmbientSpace) : ℝ :=
  open Classical in
  if (∀ μ, -π ≤ (m : ℝ)*q μ ∧ (m : ℝ)*q μ < π) ∨ latticeSymbol q < (m:ℝ)⁻¹^2
  then (m:ℝ)⁻¹^2 else 0

theorem central_ok (m : ℕ) : BulkMass ((m:ℝ)⁻¹^2) (centralMass m) := by
  intro q; unfold centralMass
  split
  · exact Or.inl rfl
  · rename_i h
    exact Or.inr ⟨rfl, le_of_not_gt (fun hw => h (.inr hw))⟩

/-- The flat Laplacian is the squared direction for every alias family. -/
theorem symbol_direction {m : ℕ} (q : Fin 4 → Fin m → ℝ) (i : Alias m) :
    ‖direction q i‖^2 = (m:ℝ)^2 * latticeSymbol (Pauli.aliasPoint q i) := by
  rw [EuclideanSpace.norm_sq_eq,latticeSymbol,Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  change ‖FlatMode.slope m (ph (q μ (i μ)))‖^2 = (m:ℝ)^2 * (2 - 2 * Real.cos (q μ (i μ)))
  rw [slope_norm,mul_pow,ph,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    sq_abs,mul_pow,Real.sin_sq_eq_half_sub,two_mul (q μ (i μ) / 2),add_halves]
  ring

theorem central_iff (r : ℕ) {p : AmbientSpace} (hp : ∀ μ, -π ≤ p μ ∧ p μ < π)
    (i : Alias (2*r+1)) : (∀ μ, -π ≤ (↑(2*r+1:ℕ):ℝ)*freq r p i μ ∧ (↑(2*r+1:ℕ):ℝ)*freq r p i μ < π) ↔ i = center r := by
  simp only [freq,scaled_branch]; constructor
  · intro h; funext μ
    apply Fin.ext; change (i μ).val = r
    by_contra hn; rcases lt_or_gt_of_ne hn with h'|h'
    · have hi : ((i μ).val : ℝ)+1 ≤ r := by exact_mod_cast h'
      nlinarith [Real.pi_pos,(h μ).1,(hp μ).2]
    · have hi : (r:ℝ)+1 ≤ (i μ).val := by exact_mod_cast h'
      nlinarith [Real.pi_pos,(h μ).2,(hp μ).1]
  · rintro rfl; simpa [center] using hp

theorem central_value (r : ℕ) {p : AmbientSpace} (hp : ∀ μ, -π ≤ p μ ∧ p μ < π) (i : Alias (2*r+1)) :
    centralMass (2*r+1) (freq r p i) = if i = center r then (↑(2*r+1:ℕ):ℝ)⁻¹^2 else 0 := by
  simp only [centralMass, central_iff r hp]; by_cases h : i = center r
  · simp [h]
  have hh := (branch_frequencies r hp).block.high i h
  have hv : ‖direction (branch r p) i‖^2 = (↑(2*r+1:ℕ):ℝ)^2 * latticeSymbol (freq r p i) :=
    symbol_direction (branch r p) i
  have hx : (↑(2*r+1:ℕ):ℝ)⁻¹^2 ≤ latticeSymbol (freq r p i) := by
    rw [inv_pow, inv_eq_one_div, div_le_iff₀ (by positivity), mul_comm, ← hv]; nlinarith
  simp only [h, false_or, if_neg (not_lt.mpr hx), if_false]
end YangMills.Construction.RunningCouplingSlope.Helix
end
