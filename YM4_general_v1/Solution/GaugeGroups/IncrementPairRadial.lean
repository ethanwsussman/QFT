import Mathlib.Analysis.Calculus.MeanValue  import Mathlib.Analysis.Calculus.ContDiff.Operations  import Mathlib.Analysis.SpecialFunctions.Pow.Real  import Mathlib.Tactic.Linarith  import Mathlib.Tactic.NormNum  import Mathlib.Tactic.Ring  import Mathlib.Tactic.Positivity
/-! Radial interpolation for the difference of two centred phases. The first derivative at the origin need only be bounded independently of the coupling. The third derivative bound is needed on a short segment. -/  noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG.StepSetup.Dilation  section  section
private theorem radial_step {f g : ℝ → ℝ} {B s : ℝ} (hd : ∀ t, |t| ≤ |s| → HasDerivAt f (g t) t) (hb : ∀ t, |t| ≤ |s| → |g t| ≤ B) : |f s - f 0| ≤ B * |s| := by
  simpa only [Real.norm_eq_abs,sub_zero] using (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=f) (f':=g) (fun t ht => (hd t (abs_le.mpr ht)).hasDerivWithinAt) (fun t ht => (Real.norm_eq_abs _).trans_le (hb t (abs_le.mpr ht))) (convex_Icc (-|s|) |s|) (abs_le.mp (by simp : |(0:ℝ)| ≤ |s|)) (abs_le.mp le_rfl))
private theorem radial_taylor {f g k l : ℝ → ℝ} {B h : ℝ} (hB : 0 ≤ B) (hf : f 0 = 0) (hd : ∀ t, |t| ≤ h → HasDerivAt f (g t) t ∧ HasDerivAt g (k t) t ∧ HasDerivAt k (l t) t ∧ |l t| ≤ B) (s : ℝ) (hs : |s| ≤ h) : |f s - (g 0*s + k 0/2*s^2)| ≤ B*h*s^2 := by
  let F := fun t => f t - (g 0*t + k 0/2*(t*t)); let G := fun t => g t - (g 0 + k 0*t); have h₁ (t) (ht : |t| ≤ h) : |k t - k 0| ≤ B*h := (radial_step (g:=l) (fun r hr => (hd r (hr.trans ht)).2.2.1) (fun r hr => (hd r (hr.trans ht)).2.2.2)).trans (mul_le_mul_of_nonneg_left ht hB); have H : |F s - F 0| ≤ B*h*|s| * |s| := by
    refine radial_step (g:=G) ?_ (fun t (ht : |t| ≤ |s|) => show |G t| ≤ B*h*|s| by
      have H : |G t - G 0| ≤ B*h*|t| := (by refine radial_step (g:=fun r => k r - k 0) ?_ (fun r hr => h₁ r (hr.trans (ht.trans hs))); intro r hr; simpa only [G,mul_one,zero_add] using! (hd r (hr.trans (ht.trans hs))).2.1.sub (((hasDerivAt_id' r).const_mul (k 0)).const_add (g 0))); rw [show G 0 = 0 by simp [G],sub_zero] at H
      exact H.trans (mul_le_mul_of_nonneg_left ht (mul_nonneg hB ((abs_nonneg _).trans hs))))
    intro r hr; have d := hasDerivAt_id' r; convert ((hd r (hr.trans hs)).1.sub ((d.const_mul (g 0)).add ((d.mul d).const_mul (k 0/2)))) using 1
    unfold G; ring
  rw [show F 0 = 0 by simp [F,hf],sub_zero,mul_assoc (B*h),← sq,sq_abs] at H; simpa only [F,← sq] using H
private theorem radial_linear {x B P h a : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P) (hh : 0 ≤ h) (hB : B^3 ≤ x) (ha : |a| ≤ P*B) (ha' : |a| ≤ 2*P*x*h^2) : |a| ≤ 2 * P * Real.sqrt x * Real.sqrt h := by
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  have hs {z : ℝ} (hz : 0 ≤ z) : Real.sqrt z ^ 4 = z^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hz]
  have hprod := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 3) ha' (abs_nonneg _) (pow_nonneg ((abs_nonneg _).trans ha) _)
  rw [mul_pow,mul_pow,hs hx,hs hh]
  linarith only [hprod,mul_le_mul_of_nonneg_left hB (show 0 ≤ 2*P^4*x*h^2 by positivity),show 0 ≤ P^4*x^2*h^2 by positivity]
/-- The small parameter is the cube root of the value-error scale. The force allowance B can depend on the assignment since it enters only the coupling floor. The common factor P may depend on the patch size. -/ theorem temperature_radial {f g k l : ℝ → ℝ} {x B P h s : ℝ} (hx : 0 ≤ x) (hB : B^3 ≤ x) (hP : 0 ≤ P) (hh : 0 < h) (hh' : h ≤ 1) (hf : f 0 = 0) (ha : |g 0| ≤ P*B) (hd : ∀ t, |t| ≤ h → HasDerivAt f (g t) t ∧ HasDerivAt g (k t) t ∧ HasDerivAt k (l t) t ∧ |l t| ≤ P*x) (hv : ∀ t, |t| ≤ h → |f t| ≤ P*x*h^3) (hs : |f s| ≤ P*x*h^3) : |f s| ≤ 4*P*Real.sqrt h*(1+x*s^2) := by
  have hroot : h ≤ Real.sqrt h := (by apply Real.le_sqrt_of_sq_le; rw [sq]; exact mul_le_of_le_one_right hh.le hh'); have ht := radial_taylor (mul_nonneg hP hx) hf hd; have hmain : |f s| ≤ 2*P*Real.sqrt x*Real.sqrt h*|s| + 3*P*x*h*s^2 := by
    rcases le_total |s| h with hu|hu
    · have hp : |h| ≤ h := (abs_of_pos hh).le; have hn : |-h| ≤ h := (by rwa [abs_neg]); have H := abs_le.mp (ht h hp); have H' := abs_le.mp (ht (-h) hn); have V := abs_le.mp (hv h hp); have W := abs_le.mp (hv (-h) hn)
      have hl := mul_le_mul_of_nonneg_right (radial_linear hx hP hh.le hB ha (show |g 0| ≤ 2*P*x*h^2 by
        apply abs_le.mpr
        constructor <;> apply le_of_mul_le_mul_right _ hh <;> linarith only [H,H',V,W])) (abs_nonneg s)
      have hq := mul_le_mul_of_nonneg_right (show |k 0/2| ≤ 2*P*x*h by
        apply abs_le.mpr
        constructor <;> apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh) <;> linarith only [H,H',V,W]) (sq_nonneg s)
      rw [← abs_mul] at hl; rw [← abs_of_nonneg (sq_nonneg s),← abs_mul,abs_of_nonneg (sq_nonneg s)] at hq
      exact abs_le.mpr (by constructor <;>
        linarith only [abs_le.mp (ht s hu),abs_le.mp hl,abs_le.mp hq])
    have ht' := pow_le_pow_left₀ hh.le hu 2; rw [sq_abs] at ht'; exact hs.trans (le_add_of_nonneg_of_le (by positivity) (by linarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ P*x*h), show 0 ≤ P*x*h*s^2 by positivity]))
  have H := sq_nonneg (Real.sqrt x * |s| - 1); rw [sub_sq,mul_pow,Real.sq_sqrt hx,sq_abs] at H; refine hmain.trans ?_
  linarith only [mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ P*Real.sqrt h), mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ P*x*s^2), show 0 ≤ P*Real.sqrt h by positivity]
/-! Uniform interpolation for a centered function on the ball of a finite product, and transfer to a pair of matched coordinate restrictions. -/  variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
private theorem exists_unit_ray (ξ : D) : ∃ u : D, ‖u‖ ≤ 1 ∧ ‖ξ‖ • u = ξ :=
  ⟨‖ξ‖⁻¹ • ξ,mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall ξ),by by_cases hz : ξ = 0 <;> simp [hz]⟩
def HasRayBounds (f : D → ℝ) (u : D) (h P B x : ℝ) : Prop := ∃ g k l : ℝ → ℝ, |g 0| ≤ P*B ∧ ∀ t, |t| ≤ h → HasDerivAt (fun s : ℝ => f (s • u)) (g t) t ∧ HasDerivAt g (k t) t ∧ HasDerivAt k (l t) t ∧ |l t| ≤ P*x
theorem phase_radial_bound {f : D → ℝ} {ρ P B h x : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P) (hB : B^3 ≤ x) (hh : 0 < h) (hh' : h ≤ 1) (hρ : h < ρ) (hf : f 0 = 0) (hv : ∀ ξ, ‖ξ‖ < ρ → |f ξ| ≤ P*x*h^3) (hd : ∀ u, ‖u‖ ≤ 1 → HasRayBounds f u h P B x) (ξ : D) (hξ : ‖ξ‖ < ρ) : |f ξ| ≤ 4*P*Real.sqrt h*(1+x*‖ξ‖^2) := by
  obtain ⟨u,hu,he⟩ := exists_unit_ray ξ
  obtain ⟨g,k,l,ha,hd'⟩ := hd u hu; have hv' (t : ℝ) (ht : |t| ≤ h) : |f (t • u)| ≤ P*x*h^3 := (by apply hv; rw [norm_smul,Real.norm_eq_abs]; exact ((mul_le_of_le_one_right (abs_nonneg t) hu).trans ht).trans_lt hρ); simpa only [he] using (temperature_radial (f:=fun s : ℝ => f (s • u)) (s:=‖ξ‖) hx hB hP hh hh' (by simpa only [zero_smul] using hf) ha hd' hv' (by simpa only [he] using hv ξ hξ))
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F]
theorem phase_norm_charge {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) (ξ : ι → F) : C * (1 + x * ‖ξ‖^2) ≤ C + ∑ i, C * (Real.sqrt x * ‖ξ i‖)^2 := by have hsq := pow_le_pow_left₀ (norm_nonneg _) (show ‖ξ‖ ≤ Real.sqrt (∑ i, ‖ξ i‖^2) by exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖ξ j‖) (Finset.mem_univ i))) 2; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq; simp only [mul_pow,Real.sq_sqrt hx,← Finset.mul_sum]; rw [mul_add,mul_one]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hx) hC)
theorem phase_restrict {x b ρ : ℝ} {A : ι → ℝ} {f : (ι → F) → ℝ} (hA : ∀ i, 0 ≤ A i) (hf : ∀ ξ, ‖ξ‖ < ρ → |f ξ| ≤ b + ∑ i, A i * (Real.sqrt x * ‖ξ i‖)^2) {ξ η : ι → F} (hξ : ‖ξ‖ < ρ) (he : ∀ i, η i = ξ i ∨ η i = 0) : |f η| ≤ b + ∑ i, A i * (Real.sqrt x * ‖ξ i‖)^2 := by
  refine (hf η ((show ‖η‖ ≤ ‖ξ‖ by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).mpr fun i => ?_; rcases he i with h|h
    · rw [h]; exact norm_le_pi_norm ξ i
    rw [h,norm_zero]; exact norm_nonneg _).trans_lt hξ)).trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (hA i); rcases he i with h|h
  · { rw [h] }; · { rw [h,norm_zero,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]; exact sq_nonneg _ }
theorem phase_pair_diff {a b c d p q M : ℝ} (h : |(a-p)-(b-q)| ≤ M) (h' : |(c-p)-(d-q)| ≤ M) : |(a-c)-(b-d)| ≤ 2*M := by rw [show a-c-(b-d) = (a-p-(b-q))-(c-p-(d-q)) by ring,two_mul]; exact (abs_sub _ _).trans (add_le_add h h')
theorem phase_charge_pair {x b t u v : ℝ} {A : ι → ℝ} (ξ : ι → F) (ht : 0 ≤ t) (hu : |u| ≤ 2 * (b + ∑ i, A i * (Real.sqrt x * ‖ξ i‖)^2)) (hv : |v| ≤ b + ∑ i, A i * (Real.sqrt x * ‖ξ i‖)^2) : |u| + t * |v| ≤ (2+t)*b + ∑ i, ((2+t)*A i) * (Real.sqrt x * ‖ξ i‖)^2 := by
  exact (add_le_add hu (mul_le_mul_of_nonneg_left hv ht)).trans_eq (by rw [← add_mul,mul_add,Finset.mul_sum]; simp only [mul_assoc])
end  /-! Matching increments of sums of single-link functions. Outside a patch every term cancels before the size of either period enters. -/  variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι] {j : α → ι}
omit [NormedSpace ℝ U] in
theorem port_increment_sum (hj : Function.Injective j) (f : U → ℝ) (X Y : ι → U) (Δ : α → U) (ha : ∀ b, Y (j b) = Δ b) (hs : ∀ i ∉ Finset.univ.image j, Y i = 0) : (∑ i, f ((Y + X) i)) - (∑ i, f (X i)) = ∑ b, (f (Δ b + X (j b)) - f (X (j b))) := by rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j)) (f:=fun i => f ((Y+X) i) - f (X i)) (fun i _ hi => by simp [hs i hi]), Finset.sum_image hj.injOn]; simp only [Pi.add_apply,ha]
omit [DecidableEq ι] [NormedSpace ℝ U] in
theorem port_shift_estimate {J ρ δ : ℝ} {f : U → ℝ} (hJ : 0 ≤ J) (hf : ∀ a b : U, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ → |f a - f b| ≤ J*‖a-b‖) (X Y Δ : ι → U) (hd : ∀ i, ‖X i - Y i‖ ≤ δ) (hx : ∀ i, ‖Δ i‖ + ‖X i‖ ≤ ρ) (hy : ∀ i, ‖Δ i‖ + ‖Y i‖ ≤ ρ) : |(∑ i, (f (Δ i + X i) - f (X i))) - (∑ i, (f (Δ i + Y i) - f (Y i)))| ≤ Fintype.card ι * (2 * (J*δ)) := by
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g:=fun _ => 2 * (J*δ)) ?_).trans_eq (by simp)); intro i _; rw [sub_sub_sub_comm,two_mul]; refine (abs_sub _ _).trans (add_le_add (by have he := hf _ _ ((norm_add_le _ _).trans (hx i)) ((norm_add_le _ _).trans (hy i)); rw [add_sub_add_left_eq_sub] at he; exact he.trans (mul_le_mul_of_nonneg_left (hd i) hJ)) ?_)
  exact (hf _ _ ((le_add_of_nonneg_left (norm_nonneg _)).trans (hx i)) ((le_add_of_nonneg_left (norm_nonneg _)).trans (hy i))).trans (mul_le_mul_of_nonneg_left (hd i) hJ)
theorem port_derivative_bound {J ρ : ℝ} {f : U → ℝ} (hd : ∀ x, ‖x‖ ≤ ρ → ContDiffAt ℝ 3 f x) (hb : ∀ x, ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ 1 f x‖ ≤ J) (a b : U) (ha : ‖a‖ ≤ ρ) (hb' : ‖b‖ ≤ ρ) : |f a - f b| ≤ J*‖a-b‖ := by
  rw [← Real.norm_eq_abs]; exact (convex_closedBall (0:U) ρ).norm_image_sub_le_of_norm_fderiv_le (fun x hx => (hd x (mem_closedBall_zero_iff.mp hx)).differentiableAt (by norm_num)) (fun x hx => by simpa only [norm_iteratedFDeriv_one] using hb x (mem_closedBall_zero_iff.mp hx)) (mem_closedBall_zero_iff.mpr hb') (mem_closedBall_zero_iff.mpr ha)
end  /-! Pricing the near box and the two tails. The side length absorbs the loss in the fine-lattice exponent. -/
theorem port_room {L m l : ℕ} (hL : 2^40 ≤ L) (hm : 32 ≤ m) (hl : l ≤ m/8) : let r := L * (m/4) + (L-1)/2
    4 ≤ r ∧ 8192*m ≤ r ∧ r ≤ L*(m+1) ∧ 3*r ≤ L * (m-l) + (L-1)/2 := by
  intro r; have hm' := Nat.mul_le_mul_left 8192 (show m ≤ 8*(m/4) by omega); have h₁ := Nat.mul_le_mul_right (m/4) (show 8192*8 ≤ L by omega); have h₂ := Nat.mul_le_mul_left L (show m/4+1 ≤ m+1 by omega); have h₃ := Nat.mul_le_mul_left L (show 3*(m/4)+1 ≤ m-l by omega); rw [← Nat.mul_assoc] at hm'; rw [Nat.mul_add,Nat.mul_one] at h₂; rw [Nat.mul_add,Nat.mul_one,mul_left_comm L] at h₃; unfold r; omega
def portDensityScale (L : ℕ) (w X E A : ℝ) := (7*(L:ℝ))^4 * (2*(E*(4*X)*(2*A) + E)) + 2 * (E * Real.exp (2*(w/8)) * (2 / (1 - Real.exp (-(w/8 / 16)))) ^ 4)
def portDensityRaw (w X E δ : ℝ) (r : ℕ) := let d := 2*r+1; let c := w/8
  (2*(d:ℝ)+1)^4 * (2*(E*(4*X)*(2*δ) + E * Real.exp (-w * r))) + 2 * (E * Real.exp (2*c) * Real.exp (-(3/4*c*d)) * (2/(1-Real.exp (-(c/16))))^4)
theorem portDensityRaw_le {L m r : ℕ} {w X E A δ rt : ℝ} (hL : 1 ≤ L) (hr : 8192*m ≤ r) (hr' : r ≤ L*(m+1)) (ht : 0 ≤ rt) (hw : w = rt/2^10) (hX : 0 ≤ X) (hE : 0 ≤ E) (_hA : 0 ≤ A) (hd : 0 ≤ δ) (hδ : δ ≤ A * Real.exp (-(3*rt/8*m))) : portDensityRaw w X E δ r ≤ portDensityScale L w X E A * (m+1:ℝ)^4 * Real.exp (-(3*rt/8*m)) := by
  let d := 2*r+1; let c := w/8; let M := Real.exp (-(3*rt/8*m)); let K := (2/(1-Real.exp (-(c/16))))^4; have hK : 0 ≤ K := (by unfold K; positivity); have hM : 0 < M := Real.exp_pos _; have hbox : 2*(d:ℝ)+1 ≤ 7*L*(m+1:ℝ) := by
    exact_mod_cast (show 2*d+1 ≤ 7*L*(m+1) by
      unfold d; rw [mul_assoc]; have := Nat.mul_le_mul_left L (show 1 ≤ m+1 by omega)
      omega)
  obtain ⟨hm, hm'⟩ := (show 1 ≤ (m+1:ℝ)^4 from one_le_pow₀ (by simp)), (show (8192:ℝ)*m ≤ r by exact_mod_cast hr); have hd' : (r:ℝ) ≤ d := (by exact_mod_cast (show r ≤ d by unfold d;omega)); have he : Real.exp (-w*r) ≤ M := Real.exp_le_exp.mpr (by rw [hw]; linarith only [mul_le_mul_of_nonneg_left hm' ht,show 0 ≤ rt*(m:ℝ) by positivity]); have he' : Real.exp (-(3/4*c*d)) ≤ M := by
    apply Real.exp_le_exp.mpr; unfold c; rw [hw]
    linarith only [mul_le_mul_of_nonneg_left (hm'.trans hd') ht,
      show 0 ≤ rt*(m:ℝ) by positivity]
  have hn : (2*(d:ℝ)+1)^4 * (2*(E*(4*X)*(2*δ) + E*Real.exp (-w*r))) ≤ (7*(L:ℝ))^4 * (2*(E*(4*X)*(2*A)+E)) * (m+1:ℝ)^4 * M := (by exact le_trans (b := (7*(L:ℝ)*(m+1))^4 * (2*(E*(4*X)*(2*(A*M)) + E*M))) (by change δ ≤ A*M at hδ; gcongr) (le_of_eq (by ring))); have hf : 2*(E*Real.exp (2*c)*Real.exp (-(3/4*c*d))*K) ≤ 2*(E*Real.exp (2*c)*K)*(m+1:ℝ)^4*M := by linarith only [mul_le_mul_of_nonneg_left (he'.trans (le_mul_of_one_le_left hM.le hm)) (show 0 ≤ 2*(E*Real.exp (2*c)*K) by positivity)]
  unfold portDensityScale; rw [add_mul,add_mul]; exact add_le_add hn hf
/-! A centered difference with a uniform second derivative gains one full displacement factor. On the short segment recover its linear coefficient by sampling at the outer endpoint. -/  variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem increment_taylor {f : E → ℝ} {C ρ : ℝ} (hC : 0 ≤ C) (hf : ∀ y, ‖y‖ < ρ → ContDiffAt ℝ 2 f y ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ C) {v : E} (hv : ‖v‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) (hr : s < ρ) : |f (s • v) - f 0 - s * fderiv ℝ f 0 v| ≤ C*s^2 := by
  have h₀ : (0:E) ∈ Metric.closedBall 0 s := Metric.mem_closedBall_self hs
  obtain ⟨h₁, hc⟩ := (show ‖s • v‖ ≤ s by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]; exact mul_le_of_le_one_right hs hv), convex_closedBall (0:E) s
  have h (y) (hy : y ∈ Metric.closedBall (0:E) s) := hf y ((mem_closedBall_zero_iff.mp hy).trans_lt hr); have hD (y) (hy : y ∈ Metric.closedBall (0:E) s) : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C := (by have he := (h y hy).2; rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at he; exact he); have hd (y) (hy : y ∈ Metric.closedBall (0:E) s) : ‖fderiv ℝ f y - fderiv ℝ f 0‖ ≤ C*s := by
    have hb := hc.norm_image_sub_le_of_norm_fderiv_le (f:=fderiv ℝ f) (𝕜:=ℝ) (fun z hz => ((h z hz).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
      hD h₀ hy
    rw [sub_zero] at hb; exact hb.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hC)
  have hb := hc.norm_image_sub_le_of_norm_fderiv_le' (𝕜:=ℝ) (fun z hz => (h z hz).1.differentiableAt (by norm_num)) hd h₀ (mem_closedBall_zero_iff.mpr h₁); rw [sub_zero,Real.norm_eq_abs,map_smul,smul_eq_mul] at hb; exact hb.trans (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
theorem increment_line {f : ℝ → ℝ} {s a P h : ℝ} (hP : 0 ≤ P) (hh : 0 < h) (hs : 0 ≤ s) (hv : |f s| ≤ P*h^2) (hu : |f h| ≤ P*h^2) (ht : ∀ t : ℝ, 0 ≤ t → t ≤ h → |f t - t*a| ≤ P*t^2) : |f s| ≤ 3*P*h*s := by
  rcases le_total s h with he | he
  · have ha : |a| ≤ 2*P*h := by
      apply le_of_mul_le_mul_left _ hh; rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]; apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp hu,abs_le.mp (ht h hh.le le_rfl)]
    have hl := mul_le_mul_of_nonneg_left ha hs; have hl' : |s*a| ≤ s*(2*P*h) := (by rwa [abs_mul,abs_of_nonneg hs]); exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hl',abs_le.mp (ht s hs he), mul_le_mul_of_nonneg_left he (mul_nonneg hP hs)])
  exact hv.trans (by linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hP hh.le), mul_nonneg hP (sq_nonneg h)])
theorem increment_radial {f : E → ℝ} {h P ρ x : ℝ} (hx : 0 < x) (hP : 0 ≤ P) (hh : 0 < h) (he : h ≤ 1) (hr : h < ρ) (hf : ∀ ξ, ‖ξ‖ < ρ → |f ξ| ≤ P*h^2) (ht : ∀ u, ‖u‖ ≤ 1 → ∃ a : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ h → |f (t • u) - t*a| ≤ P*t^2) (ξ : E) (hξ : ‖ξ‖ < ρ) : |f ξ| ≤ x^(-(1/2):ℝ) * (4*P*Real.sqrt h) * (1+x*‖ξ‖^2) := by
  obtain ⟨u,hu,hu'⟩ := exists_unit_ray ξ
  obtain ⟨hh', ⟨a,ha⟩⟩ := (show ‖h • u‖ < ρ by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]; exact (mul_le_of_le_one_right hh.le hu).trans_lt hr), ht u hu; have hb := increment_line (f:=fun t => f (t • u)) (s:=‖ξ‖) hP hh (norm_nonneg _) (by simpa only [hu'] using hf ξ hξ) (hf _ hh') ha; rw [hu'] at hb; have hroot : h ≤ Real.sqrt h := Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hh.le he); have hx' : x^(-(1/2):ℝ) * Real.sqrt x = 1 := (by rw [Real.sqrt_eq_rpow,← Real.rpow_add hx]; norm_num); have hu'' : Real.sqrt x * ‖ξ‖ ≤ 1+x*‖ξ‖^2 := (by have H := sq_nonneg (Real.sqrt x * ‖ξ‖ - 1); rw [sub_sq,mul_pow,Real.sq_sqrt hx.le] at H; linarith only [H,mul_nonneg (Real.sqrt_nonneg x) (norm_nonneg ξ)]); refine hb.trans ?_
  calc
    _ ≤ 4*P*Real.sqrt h*‖ξ‖ := by gcongr; norm_num
    _ = x^(-(1/2):ℝ)*(4*P*Real.sqrt h)*(Real.sqrt x*‖ξ‖) := by rw [mul_mul_mul_comm (x^(-(1/2):ℝ)) _ (Real.sqrt x),hx',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hu'' (by positivity)
