import YangMills.Polymers.Contours.DerivativesFromDifferences
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue


namespace HelixTangent
open Set Filter Topology YangMills.Construction
variable {s C : ℝ} {g : ℝ → ℝ}

/-! Finite-volume estimates for replacing the true stationary tangent by
the constant-link tangent. All constants may depend on the fixed depth. -/
/-- Smoothness of the transverse second derivative as a function of the
longitudinal twist. Evenness is needed only as a germ at zero. -/
structure EvenJet (g : ℝ → ℝ) (s C : ℝ) : Prop where
  even : (fun x => g (-x)) =ᶠ[𝓝 0] g
  smooth : ∀ x ∈ Icc 0 s, ContDiffAt ℝ 3 g x
  bound : ∀ x ∈ Ioo 0 s, |deriv (deriv (deriv g)) x| ≤ C

/-- Taylor's theorem gives the error in the mixed coefficient directly. -/
theorem quotient_error (hs : 0 < s) (h : EvenJet g s C) : |deriv (deriv g) 0 / 8 - (g s - g 0) / (4*s^2)| ≤ C*s/24 := by
  have h0 := h.even.deriv_eq; rw [deriv_comp_neg, neg_zero] at h0
  have hz : deriv g 0 = 0 := by linarith
  obtain ⟨x,hx,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) (f:=g) hs.ne (by
    rw [uIcc_of_le hs.le]
    exact fun x hx => ((h.smooth x hx).of_le (by norm_num)).contDiffWithinAt)
  rw [uIoo_of_lt hs] at hx
  have hd (n : ℕ) (hn : n ≤ 3) := iteratedDerivWithin_eq_iteratedDeriv (n:=n)
    (uniqueDiffOn_Icc hs) ((h.smooth 0 (left_mem_Icc.mpr hs.le)).of_le (by exact_mod_cast hn))
    (left_mem_Icc.mpr hs.le)
  rw [uIcc_of_le hs.le,taylorWithinEval_succ g 1,taylorWithinEval_succ g 0,
    taylor_within_zero_eval,hd 1 (by decide),hd 2 (by decide),iteratedDeriv_succ (n:=2),
    iteratedDeriv_succ (n:=1),iteratedDeriv_one,hz] at he
  norm_num [Nat.factorial,smul_eq_mul] at he
  have eq : deriv (deriv g) 0 / 8 - (g s - g 0) / (4*s^2) = -(deriv (deriv (deriv g)) x * s / 24) := by
    field_simp; linarith
  rw [eq,abs_neg,abs_div,abs_mul,abs_of_pos hs,abs_of_pos (by norm_num : (0:ℝ)<24)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.bound x hx) hs.le) (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} {p u e : E}

/-! How flat-axis stationarity makes the quadratic response insensitive
to an error of order two in the tangent. -/
noncomputable abbrev hess (F : E → ℝ) := fderiv ℝ (fderiv ℝ F)

/-- Acceleration drops out for any smooth curve through a stationary point. -/
theorem second_curve {f : ℝ → E} (hf : ContDiffAt ℝ 2 f 0) (h : ContDiffAt ℝ 2 F (f 0)) (h0 : fderiv ℝ F (f 0) = 0) :
    deriv (deriv (F ∘ f)) 0 = hess F (f 0) (deriv f 0) (deriv f 0) := by
  simpa only [h0, _root_.zero_apply, add_zero] using
    LineCalculus.second_deriv_comp_curve h hf rfl

/-- The perturbed tangent is p + e. Only the two endpoints of the
transverse segment need to be critical for the Rolle estimate. -/
structure FlatAxes (F : E → ℝ) (u p : E) (s C : ℝ) : Prop where
  at_base : ContDiffAt ℝ 2 F u
  on_axis : ∀ t ∈ Icc 0 s, ContDiffAt ℝ 2 F (t • p)
  zero : fderiv ℝ F 0 = 0
  transverse : fderiv ℝ F (s • p) = 0
  hess_bound : ‖hess F u‖ ≤ C
  oscillation : ∀ t ∈ Ioo 0 s, ‖hess F u p - hess F (t • p) p‖ ≤ C*s

/-- Evaluate the gradient on e and apply Rolle along the transverse axis.
The intermediate point may depend on e, which causes no loss. -/
theorem mixed_bound (hs : 0 < s) (h : FlatAxes F u p s C) (e : E) : |hess F u p e| ≤ C*s*‖e‖ := by
  let G (t : ℝ) := fderiv ℝ F (t • p) e
  have hder (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivAt G (hess F (t • p) p e) t := by
    have hp : HasDerivAt (fun v : ℝ => v • p) p t := by simpa using (hasDerivAt_id' t).smul_const p
    have hg : HasDerivAt (fun v : ℝ => fderiv ℝ F (v • p)) (hess F (t • p) p) t :=
      (LineCalculus.hasFDerivAt_fderiv_of_contDiffAt_two (h.on_axis t ht)).comp_hasDerivAt (f := fun v : ℝ => v • p) t hp
    have hval := hg.clm_apply (hasDerivAt_const t e); rwa [map_zero,add_zero] at hval
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_zero (f := G) (f' := fun t => hess F (t • p) p e)
    hs (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (by simp [G,h.zero,h.transverse]) (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hle := ((hess F u p - hess F (t • p) p).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (h.oscillation t ht) (norm_nonneg e))
  simpa [Real.norm_eq_abs,he] using hle

theorem replace_tangent {D : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (h : FlatAxes F u p s C)
    (herr : ‖e‖ ≤ D*s^2) : |hess F u (p+e) (p+e) - hess F u p p| ≤ (2*C*D+C*D^2)*s^3 := by
  have hm := (mixed_bound hs h e).trans (mul_le_mul_of_nonneg_left herr (by positivity))
  have hq : |hess F u e e| ≤ C * (D*s^2) * (D*s^2) := by
    rw [← Real.norm_eq_abs]; refine ((hess F u).le_opNorm₂ e e).trans ?_
    exact mul_le_mul (mul_le_mul h.hess_bound herr (norm_nonneg _) hC) herr (norm_nonneg _) (by positivity)
  have hsym := h.at_base.isSymmSndFDerivAt (by simp) e p; change hess F u e p = hess F u p e at hsym
  have ht : C*D^2*s^3*s ≤ C*D^2*s^3 := mul_le_of_le_one_right (by positivity) hs1
  simp only [map_add,add_apply,hsym]; rw [abs_le]
  constructor <;> linarith only [abs_le.mp hm, abs_le.mp hq,ht]

noncomputable def line (u p : E) (t : ℝ) := u + t • p

theorem second_line (h : ContDiffAt ℝ 2 F u) (v : E) : deriv (deriv (F ∘ line u v)) 0 = hess F u v v :=
  LineCalculus.second_deriv_along_line (d := v) h

noncomputable def transverse (energy : ℝ → ℝ → ℝ) (s : ℝ) := deriv (deriv (energy s)) 0

/-- Compare two straight lines with the true and trial tangents.
Each second derivative depends only on the Hessian at the base point. -/
theorem chart_error {energy : ℝ → ℝ → ℝ} {D M : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : FlatAxes F u p s C) (hj : EvenJet (transverse energy) s M)
    (hq : F ∘ line u p = energy s) (he : ‖e‖ ≤ D*s^2) : |deriv (deriv (transverse energy)) 0 / 8 -
      (deriv (deriv (F ∘ line u (p-e))) 0 - transverse energy 0) / (4*s^2)| ≤ (M/24 + (2*C*D+C*D^2)/4)*s := by
  have ht := replace_tangent (e := -e) hs hs1 hC hD h (by rwa [norm_neg])
  rw [← sub_eq_add_neg,← second_line h.at_base p,hq] at ht; rw [second_line h.at_base]
  refine (abs_sub_le _ ((transverse energy s - transverse energy 0) / (4*s^2)) _).trans ?_
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_sub_comm (transverse energy s),
    abs_of_pos (by positivity : 0 < 4*s^2)]
  suffices hscaled : |hess F u (p-e) (p-e) - transverse energy s| / (4*s^2) ≤
      ((2*C*D+C*D^2)/4)*s from (add_le_add (quotient_error hs hj) hscaled).trans_eq (by ring)
  rw [div_le_iff₀ (by positivity)]; exact ht.trans_eq (by ring)
end HelixTangent
