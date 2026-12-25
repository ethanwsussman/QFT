import Solution.Fluctuations.Moments.DeepSwitch
/-! A chart restricted to a common set of coordinates. -/  noncomputable section  namespace YangMills.Construction.ColdStepAtMirrorFrames.GridBochner.Colours  open MeasureTheory  section  variable {q : ℕ} {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {ρ m κ a : ℝ} {p : ℝ → ℝ} {d K : ι → ι → ℝ} {Ψ f : Field q ι → ℝ}
def relabel (e : α ≃ ι) : Field q α →L[ℝ] Field q ι := ContinuousLinearMap.pi fun b => ContinuousLinearMap.proj (e.symm b)
omit [Fintype ι] [Fintype α] in
theorem relabel_single (e : α ≃ ι) (i : α) (u : Fibre q) : relabel e (Pi.single i u) = Pi.single (e i) u := by funext b; simp [relabel,Pi.single_apply,Equiv.symm_apply_eq]
omit [DecidableEq ι] [DecidableEq α] in
theorem relabel_mean (e : α ≃ ι) : mean ρ p (Ψ ∘ relabel e) (f ∘ relabel e) = mean ρ p Ψ f := by
  have hr (z : Field q α) : MeasurableEquiv.piCongrLeft (fun _ => Fibre q) e z = relabel e z := funext fun i => by obtain ⟨i,rfl⟩ := e.surjective i; simp [MeasurableEquiv.piCongrLeft,relabel]
  have hd (z : Field q α) : density ρ p (Ψ ∘ relabel e) z = density ρ p Ψ (relabel e z) := (by unfold density; rw [← e.prod_comp (fun i => cutoffFactor ρ p ‖relabel e z i‖)]; simp [relabel]); have mp := volume_measurePreserving_piCongrLeft (fun _ => Fibre q) e; unfold mean
  conv_rhs =>
    rw [← mp.integral_comp' (fun z => f z * density ρ p Ψ z),← mp.integral_comp' (density ρ p Ψ)]
  simp only [Function.comp_apply,hr,hd]
theorem relabel_gradient (e : α ≃ ι) (h : ContDiff ℝ 1 f) (z : Field q α) (i : α) : gradient (f ∘ relabel e) i z = gradient f (e i) (relabel e z) := by unfold gradient; rw [fderiv_comp _ (h.differentiable (by norm_num) _) ((relabel e).differentiable _), (relabel e).fderiv]; congr 1; ext u; exact congrArg (fderiv ℝ f (relabel e z)) (relabel_single e i u)
omit [DecidableEq ι] [DecidableEq α] in
theorem relabel_second (e : α ≃ ι) (hΨ : ContDiff ℝ 2 Ψ) (z u v : Field q α) : secondDeriv (Ψ ∘ relabel e) z u v = secondDeriv Ψ (relabel e z) (relabel e u) (relabel e v) := by rw [Function.comp_def,secondDeriv_comp (relabel e).contDiff.contDiffAt hΨ.contDiffAt,(relabel e).fderiv]; rw [(show secondDeriv (relabel e) z u v = 0 by simp [secondDeriv]),map_zero,add_zero]
def exterior (j : α → ι) := (Finset.univ.image j)ᶜ
variable {j : α → ι}
def indices (hj : Function.Injective j) : α ≃ Free (exterior j) := Equiv.ofBijective (fun i => ⟨j i,by simp [exterior]⟩) ⟨fun _ _ h => hj (congrArg Subtype.val h), fun i => by
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (not_not.mp (Finset.mem_compl.not.mp i.property))
      exact ⟨k,Subtype.ext hk⟩⟩
def extend (hj : Function.Injective j) (x : Field q (exterior j)) : Field q α → Field q ι := pin (exterior j) x ∘ relabel (indices hj)
omit [DecidableEq α] in
theorem extend_at (hj : Function.Injective j) (x : Field q (exterior j)) (z : Field q α) (i : α) : extend hj x z (j i) = z i := by change pin _ x (relabel (indices hj) z) (indices hj i) = _; simp [pin,(indices hj i).property,relabel]
omit [DecidableEq α] in
theorem extend_ball (hj : Function.Injective j) {x : Field q (exterior j)} (hx : ∀ i, ‖x i‖ < ρ) {z : Field q α} (hz : ∀ i, ‖z i‖ < ρ) (i : ι) : ‖extend hj x z i‖ < ρ := pin_ball hx (fun _ => hz _) i
theorem Chart.restrict (h : Chart ρ m κ a d K Ψ) (hj : Function.Injective j) {x : Field q (exterior j)} (hx : ∀ i, ‖x i‖ < ρ) : Chart ρ m κ a (fun i k => d (j i) (j k)) (fun i k => K (j i) (j k)) (Ψ ∘ extend hj x) := by
  let e := indices hj; have hc : ContDiff ℝ 2 (Ψ ∘ pin _ x) := h.smooth.comp ((pin_smooth x).of_le le_top); refine ⟨hc.comp (relabel e).contDiff,(by intro i z hz u; have hh := h.floor.freeze h.smooth hx (e i) (relabel e z) (show ∀ b, ‖relabel e z b‖ < ρ from fun _ => hz _) (relabel e u); rw [← e.sum_comp,← e.sum_comp (fun b => _ * secondDeriv _ _ _ _)] at hh; change _ ≤ ∑ k, _ * secondDeriv ((Ψ ∘ pin _ x) ∘ relabel e) z (Pi.single k (u k)) u; simp only [relabel_second e hc,relabel_single]; simp only [(fun (b : α) => show relabel e u (e b) = u b by simp [relabel])] at hh; exact hh),(by intro z hz i k u v; change |secondDeriv ((Ψ ∘ pin _ x) ∘ relabel e) z _ _| ≤ _; rw [relabel_second e hc,relabel_single,relabel_single,pin_second _ _ h.smooth, prolong_single,prolong_single]; exact h.kernel _ (extend_ball hj hx hz) (j i) (j k) u v),fun _ _ => h.nonneg _ _,fun _ _ => h.symm _ _,?_⟩
  · intro i; refine (Finset.sum_le_sum_of_injOn j hj.injOn ?_ (fun _ _ => le_rfl) ?_).trans (h.row (j i))
    · { intro k hk; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_erase.mpr ⟨hj.ne (Finset.mem_erase.mp hb).1, Finset.mem_univ _⟩ }; · { exact fun k _ _ => mul_nonneg (h.nonneg _ _) (Real.exp_pos _).le }
theorem gradient_change (hρ : 0 < ρ) (h : Chart ρ m κ a d K Ψ) (hj : Function.Injective j) {x : Field q (exterior j)} (hx : ∀ i, ‖x i‖ < ρ) {z : Field q α} (hz : ∀ i, ‖z i‖ < ρ) (i : α) : gradient (fun y => Ψ (extend hj x y) - Ψ (extend hj 0 y)) i z ≤ ∑ b ∈ exterior j, K (j i) b * ρ := by have hc (y : Field q (exterior j)) : ContDiff ℝ 1 (Ψ ∘ pin _ y) := (h.smooth.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp ((pin_smooth y).of_le le_top); exact (relabel_gradient (indices hj) ((hc x).sub (hc 0)) z i).trans_le (pin_gradient_change hρ h.smooth h.nonneg h.kernel hx (fun _ => hz _) (indices hj i))
end  /-! A marginal on common bonds. Freeze exterior coordinates at zero for each law, and compare the two restricted potentials. This removes the exterior derivatives from the comparison. -/  open MomentMethod.Rotation (coldLaw coldLaw_density)  variable {q : ℕ} {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {ρ m κ a M D : ℝ} {p : ℝ → ℝ} {d K : ι → ι → ℝ} {Ψ : Field q ι → ℝ} {F : Field q α → ℝ} {Z : Finset α} {j : α → ι}
omit [DecidableEq α] in
private theorem weighted_row (H : Chart ρ m κ a d K Ψ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d) (b : ι) (h : ∀ c ∈ exterior j, D ≤ d b c) (i : α) : (∑ c ∈ exterior j, K (j i) c * ρ) * Real.exp (-(κ * d b (j i))) ≤ ρ * (a * m) * Real.exp (-(κ * D)) := by
  have hr : ∑ c ∈ exterior j, K (j i) c * Real.exp (κ * d (j i) c) ≤ a * m := (by refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun c _ _ => mul_nonneg (H.nonneg _ _) (Real.exp_pos _).le)) (H.row (j i)); exact fun c hc => Finset.mem_erase.mpr ⟨by rintro rfl; simp [exterior] at hc,Finset.mem_univ _⟩); refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hρ.le) (Real.exp_pos _).le); simp only [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun c hc => (mul_le_mul_of_nonneg_left (show Real.exp (-(κ * d b (j i))) ≤ Real.exp (κ * d (j i) c) * Real.exp (-(κ * D)) by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left ((h c hc).trans (hd.triangle b (j i) c)) hκ]) (mul_nonneg (H.nonneg _ _) hρ.le)).trans_eq (by ring)
theorem pin_reading (hρ : 0 < ρ) (hp : IsCutoff ρ p) (hΨ : ContDiff ℝ 1 Ψ) (hj : Function.Injective j) (hf : Measurable F) (hb : ∀ z, (∀ i, ‖z i‖ < ρ) → |F z| ≤ M) {c S : ℝ} (h : ∀ x : Field q (exterior j), (∀ i, ‖x i‖ < ρ) → |mean ρ p (Ψ ∘ extend hj x) F - c| ≤ S) : |mean ρ p Ψ (fun z => F (z ∘ j)) - c| ≤ S := by
  let f : Field q ι → ℝ := fun z => F (z ∘ j); have hi := bounded_integrable hρ hp hΨ (show Measurable f from hf.comp (Measurable.of_eval fun i => measurable_pi_apply (j i))) (fun z hz => hb _ fun i => hz (j i))
  have he {β : Type} [Fintype β] [DecidableEq β] (g V : Field q β → ℝ)
      (hv : ContDiff ℝ 1 V) (hg : Integrable g (coldLaw ρ p V)) : mean ρ p V (fun z => g z - c) = mean ρ p V g - c := by
    obtain ⟨hP,_,_⟩ := coldLaw_density hρ hp hv; rw [mean_as_integral hρ hp hv,mean_as_integral hρ hp hv,integral_sub hg (integrable_const c)]; simp
  obtain ⟨hP,_,_⟩ := coldLaw_density hρ hp hΨ; rw [← he f Ψ hΨ hi]; refine mean_of_pin hρ hp hΨ (hi.sub (integrable_const c)) (exterior j) ?_; intro x hx; rw [← relabel_mean (indices hj)]; have hv : ContDiff ℝ 1 (Ψ ∘ extend hj x) := (hΨ.comp ((pin_smooth x).of_le le_top)).comp (relabel (indices hj)).contDiff
  erw [(show ((fun z => f z - c) ∘ pin (exterior j) x) ∘ relabel (indices hj) = fun z => F z - c by
    funext z; change F (extend hj x z ∘ j) - c = _
    rw [show extend hj x z ∘ j = z from funext (extend_at hj x z)]),he F _ hv (bounded_integrable hρ hp hv hf hb)]; exact h x hx
theorem compare_interior (hρ : 0 < ρ) (hm : 0 < m) (hp : IsCutoff ρ p) (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d) (H : Chart ρ m κ a d K Ψ) (ha : 0 ≤ a) (hj : Function.Injective j) (hD : ∀ i ∈ Z, ∀ c ∈ exterior j, D ≤ d (j i) c) (hf : Measurable F) (hb : ∀ z, (∀ i, ‖z i‖ < ρ) → |F z| ≤ M) (hl : ∀ z z', (∀ i ∈ Z, z i = z' i) → F z = F z') : |mean ρ p Ψ (fun z => F (z ∘ j)) - mean ρ p (Ψ ∘ extend hj 0) F| ≤ 2 * M * (ρ * (1+a) * (Z.card * (Fintype.card α * (ρ * (a*m) * Real.exp (-(κ * D)))))) := by
  have hM := (abs_nonneg _).trans (hb 0 (fun _ => by simpa using hρ)); have h₀ : ∀ i, ‖(0 : Field q (exterior j)) i‖ < ρ := fun _ => by simpa using hρ
  refine pin_reading hρ hp (H.smooth.of_le (by norm_num)) hj hf hb ?_; intro x hx; refine (compare_local hρ hm hp hκ (hd.comp j) (H.restrict hj h₀) (H.restrict hj hx) hf hb hl (fun _ hz => gradient_change hρ H hj hx hz)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity); simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using (Finset.sum_le_sum (s:=Z) fun i hi => Finset.sum_le_sum (s:=Finset.univ) fun b _ => weighted_row H hρ hκ hd (j i) (hD i hi) b)
/-- Two settings which share an interior chart. The observable reads only Z. Outside coordinates can have different index sets, laws and centres. Only the mixed Hessian rows pay for their influence. -/ theorem compare_common {ι' : Type} [Fintype ι'] [DecidableEq ι'] {d' K' : ι' → ι' → ℝ} {Ψ' : Field q ι' → ℝ} {j' : α → ι'} {B : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hp : IsCutoff ρ p) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hd : IsPseudoMetricOnBonds d) (hd' : IsPseudoMetricOnBonds d') (H : Chart ρ m κ a d K Ψ) (H' : Chart ρ m κ a d' K' Ψ') (hj : Function.Injective j) (hj' : Function.Injective j') (he : ∀ i k, d (j i) (j k) = d' (j' i) (j' k)) (hD : ∀ i ∈ Z, ∀ c ∈ exterior j, D ≤ d (j i) c) (hD' : ∀ i ∈ Z, ∀ c ∈ exterior j', D ≤ d' (j' i) c) (hf : Measurable F) (hb : ∀ z, (∀ i, ‖z i‖ < ρ) → |F z| ≤ M) (hl : ∀ z z', (∀ i ∈ Z, z i = z' i) → F z = F z')
    (hB : ∀ z, (∀ i, ‖z i‖ < ρ) → ∀ i, gradient (fun y => Ψ (extend hj 0 y) - Ψ' (extend hj' 0 y)) i z ≤ B) :
    |mean ρ p Ψ (fun z => F (z ∘ j)) - mean ρ p Ψ' (fun z => F (z ∘ j'))| ≤
      2 * M * (ρ * (1+a) * (Z.card * (Fintype.card α * (2 * (ρ * (a*m) * Real.exp (-(κ * D))) + B)))) := by
  have hM := (abs_nonneg _).trans (hb 0 (fun _ => by simpa using hρ)); obtain ⟨h₁, h₂⟩ := compare_interior hρ hm hp hκ hd H ha hj hD hf hb hl, compare_interior hρ hm hp hκ hd' H' ha hj' hD' hf hb hl; have h₀ := H'.restrict hj' (x:=0) (fun _ => by simpa using hρ)
  rw [← show (fun i k => d (j i) (j k)) = fun i k => d' (j' i) (j' k) from funext fun i => funext (he i)] at h₀
  have hi := compare_local hρ hm hp hκ (hd.comp j) h₀ (H.restrict hj (x:=0) (fun _ => by simpa using hρ)) hf hb hl (G:=fun _ => B) hB; have hr : ∑ i ∈ Z, ∑ k, B * Real.exp (-(κ * d (j i) (j k))) ≤ Z.card * (Fintype.card α * B) := by
    have h (i k : α) : B * Real.exp (-(κ*d (j i) (j k))) ≤ B := by have hB₀ := (norm_nonneg _).trans (hB 0 (fun _ => by simpa using hρ) i); exact mul_le_of_le_one_right hB₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ (show 0 ≤ d (j i) (j k) by have hh := hd.triangle (j i) (j k) (j i); rw [hd.self,hd.symm (j k)] at hh; linarith))))
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Z) fun i _ => Finset.sum_le_sum (s:=Finset.univ) fun k _ => h i k
  have hh := hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (show 0 ≤ ρ * (1 + a) by positivity)) (by positivity)); rw [abs_sub_comm] at h₂; exact (abs_sub_le _ _ _).trans ((add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add hh h₂))).trans_eq (by ring))
