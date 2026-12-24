import YangMills.Foundations.LinearAlgebra.BoundsFromTheUnitSphere
import YangMills.Gibbs.DerivativesAlongAList
open scoped Topology ContDiff
namespace YangMills.Construction.IteratedDerivative
theorem norm_sub_le_of_fderiv_apply_le {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] (G : E → W) (x y : E) {C : ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ G (x + t • (y - x)))
    (hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖fderiv ℝ G (x + t • (y - x)) (y - x)‖ ≤ C) : ‖G y - G x‖ ≤ C := by
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt (fun v : ℝ => G (x + v • (y - x)))
    (fderiv ℝ G (x + t • (y - x)) (y - x)) (Set.Icc (0 : ℝ) 1) t := by
    have hline : HasDerivAt (fun v : ℝ => x + v • (y - x)) (y - x) t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact ((hd t ht).hasFDerivAt.comp_hasDerivAt t hline).hasDerivWithinAt
  simpa only [zero_smul, one_smul, add_zero, add_sub_cancel] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hder hb

section CoordinateSegments
variable {ι E W : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_sub_le_sum_of_single_fderiv (G : (ι → E) → W) (x y : ι → E) (C : ι → ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ G (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b e, ‖fderiv ℝ G (x + t • (y - x)) (Pi.single b e)‖ ≤ C b * ‖e‖) :
    ‖G y - G x‖ ≤ ∑ b, C b * ‖y b - x b‖ := norm_sub_le_of_fderiv_apply_le G x y hd fun t ht => by
  rw [← Finset.univ_sum_single (y - x), map_sum, Finset.univ_sum_single]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hC t ⟨ht.1, ht.2.le⟩ b ((y - x) b))

theorem norm_sub_le_sum_of_unit_single_fderiv (G : (ι → E) → W) (x y : ι → E) (C : ι → ℝ)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ G (x + t • (y - x)))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ b e, ‖e‖ = 1 → ‖fderiv ℝ G (x + t • (y - x)) (Pi.single b e)‖ ≤ C b) :
    ‖G y - G x‖ ≤ ∑ b, C b * ‖y b - x b‖ :=
  norm_sub_le_sum_of_single_fderiv G x y C hd fun t ht b e =>
    UnitSphereBounds.norm_le (g := (fderiv ℝ G (x + t • (y - x))).comp (ContinuousLinearMap.single ℝ (fun _ : ι => E) b))
      (fun a u => map_smul _ a u) (hC t ht b) e
end CoordinateSegments

theorem abs_sub_le_sum_of_coordinate_moves {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (ι → E) → ℝ) (x y : ι → E) (C : ι → ℝ) (S : Finset ι) {D : Set (ι → E)} (hoff : ∀ b, b ∉ S → y b = x b)
    (hD : ∀ u : ι → E, (∀ i, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ u i = x i + a • (y i - x i)) → u ∈ D)
    (hmove : ∀ (u : ι → E) (b : ι), b ∈ S → ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, 0 ≤ t →
      (∀ r ∈ Set.Icc (0 : ℝ) t, u + r • (Pi.single b v : ι → E) ∈ D) →
      |g (u + t • (Pi.single b v : ι → E)) - g u| ≤ C b * t) :
    |g y - g x| ≤ ∑ b ∈ S, C b * ‖y b - x b‖ := by
  have hmix (A : Finset ι) (i : ι) : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ A.piecewise y x i = x i + a • (y i - x i) := by
    by_cases h : i ∈ A
    · exact ⟨1, zero_le_one, le_rfl, by simp [h, add_comm]⟩
    · exact ⟨0, le_rfl, zero_le_one, by simp [h]⟩
  have hsum (A : Finset ι) : A ⊆ S → |g (A.piecewise y x) - g x| ≤ ∑ b ∈ A, C b * ‖y b - x b‖ := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert b A hb ih =>
      intro hsub; have hbs := hsub (Finset.mem_insert_self b A)
      have hA := ih fun i hi => hsub (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert hb, Finset.piecewise_insert]; by_cases hzero : y b = x b
      · rw [(Function.update_eq_self_iff (f := A.piecewise y x) (a := b) (b := y b)).mpr (by simp [hb, hzero])]
        simpa [hzero] using hA
      let t := ‖y b - x b‖; have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
      let v := t⁻¹ • (y b - x b); have hv : ‖v‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr hzero)
      let line (r : ℝ) : ι → E := A.piecewise y x + r • (Pi.single b v : ι → E)
      have hline (r : ℝ) : line r = Function.update (A.piecewise y x) b
          (x b + (r / t) • (y b - x b)) := by
        refine Function.eq_update_iff.mpr ⟨?_, fun i hi => by simp [line, Pi.single_eq_of_ne hi]⟩
        simp [line, hb, v, smul_smul, div_eq_mul_inv]
      have hlD (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) t) : line r ∈ D := by
        rw [hline]; apply hD
        rw [Function.forall_update_iff (A.piecewise y x)
          (fun i u => ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ u = x i + a • (y i - x i))]
        exact ⟨⟨r / t, div_nonneg hr.1 ht.le, (div_le_one ht).2 hr.2, rfl⟩, fun i _ => hmix A i⟩
      have hstep : |g (line t) - g (A.piecewise y x)| ≤ C b * t := hmove _ _ hbs v hv t ht.le hlD
      rw [hline, div_self ht.ne', one_smul, add_comm (x b), sub_add_cancel] at hstep
      exact (abs_sub_le _ _ _).trans (add_le_add hstep hA)
  have hfinal : S.piecewise y x = y := funext fun i => by
    by_cases h : i ∈ S <;> simp [h, hoff i]
  simpa only [hfinal] using hsum S (Finset.Subset.refl _)

section
variable {E : Type*} {E' : Type*} {W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem derivAlong_congr_eventually (f g : E → W) (x : E) (l : List E) (hfg : f =ᶠ[𝓝 x] g) :
    derivAlong f l =ᶠ[𝓝 x] derivAlong g l := by
  induction l with
  | nil => exact hfg
  | cons v l ih => exact (ih.fderiv (𝕜 := ℝ)).fun_comp (fun L => L v)
theorem derivAlong_append (f : E → W) (l l' : List E) : derivAlong f (l ++ l') = derivAlong (derivAlong f l') l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.cons_append, derivAlong, ih]
theorem contDiffAt_derivAlong (f : E → W) (x : E) (n : ℕ) (l : List E)
    (hf : ContDiffAt ℝ ((n + l.length : ℕ) : WithTop ℕ∞) f x) : ContDiffAt ℝ (n : WithTop ℕ∞) (derivAlong f l) x := by
  induction l generalizing n with
  | nil => simpa [derivAlong] using hf
  | cons v l ih =>
    have h := ih (n + 1) (by
      rw [Nat.add_right_comm, Nat.add_assoc]
      simpa only [List.length_cons] using hf)
    exact (h.fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const
theorem iteratedFDeriv_eventuallyEq_derivAlong (f : E → W) (x : E) (n : ℕ) (v : Fin n → E) (hf : ContDiffAt ℝ
    (n : WithTop ℕ∞) f x) : (fun y => iteratedFDeriv ℝ n f y v) =ᶠ[𝓝 x] derivAlong f (List.ofFn v) := by
  induction n generalizing x with
  | zero =>
    exact Filter.Eventually.of_forall fun y => by simp [derivAlong]
  | succ n ih =>
    filter_upwards [hf.eventually (by simp)] with y hy0
    have hn : ContDiffAt ℝ (n : WithTop ℕ∞) f y := hy0.of_le (by norm_cast; omega)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) y := hy0.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    exact congrArg (fun L : E →L[ℝ] W => L (v 0)) ((ih y (Fin.tail v) hn).fderiv_eq (𝕜 := ℝ))
theorem fderiv_apply_clm_const {G : E → E' →L[ℝ] W} {y v : E} (w : E') (hG : DifferentiableAt ℝ G y) :
    fderiv ℝ (fun x => G x w) y v = fderiv ℝ G y v w := by
  have := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv; exact this.symm ▸ (by simp)
theorem derivAlong_perm_eventually (f : E → W) (x : E) (l l' : List E) (hperm : l.Perm l')
    (hf : ContDiffAt ℝ (l.length : WithTop ℕ∞) f x) : derivAlong f l =ᶠ[𝓝 x] derivAlong f l' := by
  induction hperm generalizing x with
  | nil => exact Filter.EventuallyEq.rfl
  | @cons a l₁ l₂ hperm ih =>
    have e := ih x (hf.of_le (by norm_cast; simp))
    exact (e.fderiv (𝕜 := ℝ)).fun_comp (fun L => L a)
  | @swap a b l =>
    filter_upwards [hf.eventually (by simp)] with y hy
    have hF : ContDiffAt ℝ (2 : WithTop ℕ∞) (derivAlong f l) y := by
      simpa using contDiffAt_derivAlong f y 2 l (by rw [Nat.add_comm 2]; exact hy)
    have hd : DifferentiableAt ℝ (fderiv ℝ (derivAlong f l)) y :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hs := (hF.isSymmSndFDerivAt (by simp)) a b; simp only [derivAlong]
    rw [fderiv_apply_clm_const _ hd, fderiv_apply_clm_const _ hd]; exact hs.symm
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ => exact (ih₁ x hf).trans (ih₂ x (h₁.length_eq ▸ hf))
theorem iteratedFDeriv_perm {n : ℕ} {f : E → W} {x : E} (hf : ContDiffAt ℝ n f x)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) : iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  have h := derivAlong_perm_eventually f x _ _ (σ.ofFn_comp_perm v) (by simpa using hf)
  exact (iteratedFDeriv_eventuallyEq_derivAlong f x n (v ∘ σ) hf).self_of_nhds.trans
    (h.self_of_nhds.trans (iteratedFDeriv_eventuallyEq_derivAlong f x n v hf).self_of_nhds.symm)

/-- The directions in a list are precisely the arguments of the multilinear derivative. -/
theorem derivAlong_eq_apply {f : E → W} {x : E} (l : List E) (hf : ContDiffAt ℝ l.length f x) :
    derivAlong f l x = iteratedFDeriv ℝ l.length f x l.get := by
  simpa only [List.ofFn_get] using (iteratedFDeriv_eventuallyEq_derivAlong f x _ l.get hf).self_of_nhds.symm

theorem smooth_foldr_lineDeriv {g : E → W} (hg : ContDiff ℝ ∞ g) (l : List E) :
    let D := l.foldr (fun e h x => lineDeriv ℝ h x e) g
    ContDiff ℝ ∞ D ∧ D = derivAlong g l := by
  induction l with
  | nil => exact ⟨hg, rfl⟩
  | cons e l ih =>
    let G := l.foldr (fun v h x => lineDeriv ℝ h x v) g; have hG : ContDiff ℝ ∞ G := ih.1
    have he : (fun x => lineDeriv ℝ G x e) = fun x => fderiv ℝ G x e :=
      funext fun x => (hG.differentiable (by simp) x).lineDeriv_eq_fderiv
    constructor
    · change ContDiff ℝ ∞ (fun x => lineDeriv ℝ G x e)
      rw [he]; exact (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · exact he.trans (congrArg (fun h : E → W => fun x => fderiv ℝ h x e) ih.2)

theorem foldr_lineDeriv_perm {g : E → W} (hg : ContDiff ℝ ∞ g) {l l' : List E} (h : l.Perm l') :
    l.foldr (fun e a x => lineDeriv ℝ a x e) g = l'.foldr (fun e a x => lineDeriv ℝ a x e) g := by
  rw [(smooth_foldr_lineDeriv hg l).2, (smooth_foldr_lineDeriv hg l').2]
  exact funext fun x => (derivAlong_perm_eventually g x _ _ h (contDiff_infty.1 hg l.length).contDiffAt).self_of_nhds

end

variable {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem derivAlong_smul_slot (f : E → W) (x : E) (l l' : List E) (c : ℝ) (v : E)
    (hf : ContDiffAt ℝ ((l ++ v :: l').length : WithTop ℕ∞) f x) :
    derivAlong f (l ++ (c • v) :: l') x = c • derivAlong f (l ++ v :: l') x := by
  have hlen : (l ++ (c • v) :: l').length = (l ++ v :: l').length := by simp
  rw [(derivAlong_perm_eventually f x _ _ (List.perm_middle (a := c • v) (l₁ := l) (l₂ := l'))
      (by rw [hlen]; exact hf)).self_of_nhds,
    (derivAlong_perm_eventually f x _ _ (List.perm_middle (a := v) (l₁ := l) (l₂ := l')) hf).self_of_nhds]
  simp only [derivAlong, map_smul]
theorem derivAlong_comp_affine_eventually (f : E → W) (A : E' →L[ℝ] E) (x₀ : E) (t : E') (l : List E')
    (hf : ContDiffAt ℝ (l.length : WithTop ℕ∞) f (x₀ + A t)) :
    derivAlong (fun s => f (x₀ + A s)) l =ᶠ[𝓝 t] fun s => derivAlong f (l.map A) (x₀ + A s) := by
  have hc : Continuous fun s : E' => x₀ + A s := by fun_prop
  induction l generalizing t with
  | nil => exact Filter.EventuallyEq.rfl
  | cons v l ih =>
    filter_upwards [hc.continuousAt.eventually (hf.eventually (by simp))] with s h0
    have e := ih s (h0.of_le (by norm_cast; simp))
    have d : DifferentiableAt ℝ (derivAlong f (l.map A)) (x₀ + A s) :=
      (contDiffAt_derivAlong f (x₀ + A s) 1 (l.map A)
        (by rw [List.length_map, add_comm]; simpa using h0)).differentiableAt (by simp)
    have := (d.hasFDerivAt.comp s (A.hasFDerivAt.const_add x₀)).fderiv
    simp only [derivAlong, List.map_cons]; rw [e.fderiv_eq]
    change fderiv ℝ ((derivAlong f (l.map A)) ∘ fun t : E' => x₀ + A t) s v = _
    rw [this]; rfl
theorem derivAlongRulesHold_proof : DerivAlongRulesHold := by
  refine ⟨fun E W _ _ _ _ => ⟨derivAlong_congr_eventually, derivAlong_append, contDiffAt_derivAlong,
    ?_, ?_, ?_, ?_, derivAlong_smul_slot⟩, ?_⟩
  · exact @fun f x n v hf => (iteratedFDeriv_eventuallyEq_derivAlong f x n v hf).self_of_nhds
  · exact @fun f x l l' hperm hf => (derivAlong_perm_eventually f x l l' hperm hf).self_of_nhds
  · intro f g x l hf hg; change derivAlong (f + g) l x = _
    rw [derivAlong_eq_apply l (f := f+g) (hf.add hg), iteratedFDeriv_add_apply hf hg,
      derivAlong_eq_apply l hf, derivAlong_eq_apply l hg]
    rfl
  · intro c f x l hf
    rw [derivAlong_eq_apply l (hf.const_smul c), iteratedFDeriv_const_smul_apply' hf, derivAlong_eq_apply l hf]
    rfl
  · intro E E' W _ _ _ _ _ _ f A x₀ t l hf; exact (derivAlong_comp_affine_eventually f A x₀ t l hf).self_of_nhds

section Affine
variable {E E' W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem iteratedFDeriv_affine_apply (h : DerivAlongRulesHold) (f : E → W) (A : E' →L[ℝ] E)
    (a : E) (x : E') {n : ℕ} (vs : Fin n → E') (hf : ContDiffAt ℝ n f (a + A x)) :
    iteratedFDeriv ℝ n (fun t => f (a + A t)) x vs = iteratedFDeriv ℝ n f (a + A x) (fun i => A (vs i)) := by
  have hc : ContDiffAt ℝ n (fun t => f (a + A t)) x := hf.comp x (contDiffAt_const.add A.contDiff.contDiffAt)
  rw [(h.1 E' W).iteratedFDeriv_eq _ _ _ _ hc, (h.1 E W).iteratedFDeriv_eq _ _ _ _ hf]
  simpa [List.map_ofFn, Function.comp_def] using h.2 E E' W f A a x (List.ofFn vs) (by simpa using hf)
end Affine

section Product
variable {P Q W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (h : DerivAlongRulesHold) (f : P × Q → W) (x : P) (y : Q)
include h
theorem derivAlong_fst_slice (vs : List P) (hf : ContDiffAt ℝ (vs.length : WithTop ℕ∞) f (x, y)) :
    derivAlong (fun x' => f (x', y)) vs x = derivAlong f (vs.map fun v => (v, 0)) (x, y) := by
  have hi : ⇑(ContinuousLinearMap.inl ℝ P Q) = fun v => (v, 0) := rfl
  simpa [hi] using h.2 (P × Q) P W f (ContinuousLinearMap.inl ℝ P Q) (0, y) x vs (by simpa using hf)

theorem iteratedFDeriv_snd_slice_eq {k : ℕ} (w : Fin k → Q) (hf : ContDiffAt ℝ k f (x, y)) :
    iteratedFDeriv ℝ k (fun y' => f (x, y')) y w = derivAlong f ((List.ofFn w).map fun v => (0, v)) (x, y) := by
  rw [(h.1 Q W).iteratedFDeriv_eq (fun y' => f (x, y')) y k w
    (hf.comp y (contDiffAt_const.prodMk contDiffAt_id))]
  have hi : ⇑(ContinuousLinearMap.inr ℝ P Q) = fun v => (0, v) := rfl
  simpa [hi] using h.2 (P × Q) Q W f (ContinuousLinearMap.inr ℝ P Q) (x, 0) y (List.ofFn w) (by simpa using hf)

private theorem iteratedFDeriv_snd_slice_eventuallyEq {k m : ℕ} (w : Fin k → Q) (hf : ContDiffAt ℝ (m + k : ℕ) f (x, y)) :
    (fun x' => iteratedFDeriv ℝ k (fun y' => f (x', y')) y w) =ᶠ[𝓝 x]
      fun x' => derivAlong f ((List.ofFn w).map fun v => (0, v)) (x', y) := by
  have hc : Filter.Tendsto (fun x' : P => (x', y)) (𝓝 x) (𝓝 (x, y)) := (continuous_id.prodMk continuous_const).tendsto x
  have hfin (n : ℕ) : (n : WithTop ℕ∞) ≠ ∞ := by simp
  filter_upwards [hc.eventually (hf.eventually (hfin _))] with x' hx
  exact iteratedFDeriv_snd_slice_eq h f x' y w (hx.of_le (by exact_mod_cast Nat.le_add_left k m))

theorem contDiffAt_iteratedFDeriv_snd_slice {k m : ℕ} (w : Fin k → Q) (hf : ContDiffAt ℝ (m + k : ℕ) f (x, y)) :
    ContDiffAt ℝ m (fun x' => iteratedFDeriv ℝ k (fun y' => f (x', y')) y w) x := by
  have hd := (h.1 (P × Q) W).contDiffAt f (x, y) m ((List.ofFn w).map fun v => (0, v)) (by simpa using hf)
  exact (hd.comp x (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
    (iteratedFDeriv_snd_slice_eventuallyEq h f x y w hf)

theorem derivAlong_iteratedFDeriv_snd_slice {k : ℕ} (vs : List P) (w : Fin k → Q) (hf : ContDiffAt ℝ (vs.length + k : ℕ) f (x, y)) :
    derivAlong (fun x' => iteratedFDeriv ℝ k (fun y' => f (x', y')) y w) vs x =
      derivAlong f ((vs.map fun v => (v, 0)) ++ (List.ofFn w).map fun v => (0, v)) (x, y) := by
  have hd := (h.1 (P × Q) W).contDiffAt f (x, y) vs.length ((List.ofFn w).map fun v => (0, v)) (by simpa using hf)
  have he := iteratedFDeriv_snd_slice_eventuallyEq h f x y w hf
  rw [((h.1 P W).congr _ _ x vs he).self_of_nhds, derivAlong_fst_slice h _ x y vs hd, (h.1 (P × Q) W).append]

theorem iteratedFDeriv_fderiv_fst_slice {k : ℕ} (e : P) (w : Fin k → Q) (hf : ContDiffAt ℝ (k + 1 : ℕ) f (x, y)) :
    iteratedFDeriv ℝ k (fun y' => fderiv ℝ (fun x' => f (x', y')) x e) y w =
      derivAlong f (((List.ofFn w).map fun v => (0, v)) ++ [(e, 0)]) (x, y) := by
  have hc : Filter.Tendsto (fun y' : Q => (x, y')) (𝓝 y) (𝓝 (x, y)) := (continuous_const.prodMk continuous_id).tendsto y
  have he : (fun y' => fderiv ℝ (fun x' => f (x', y')) x e) =ᶠ[𝓝 y]
      fun y' => derivAlong f [(e, 0)] (x, y') := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with y' hy
    exact derivAlong_fst_slice h f x y' [e] (hy.of_le (by simp))
  have hd : ContDiffAt ℝ k (derivAlong f [(e, 0)]) (x, y) := (h.1 (P × Q) W).contDiffAt f _ k _ (by simpa using hf)
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds, iteratedFDeriv_snd_slice_eq h _ x y w hd, (h.1 (P × Q) W).append]

theorem fderiv_iteratedFDeriv_snd_slice_comm {k : ℕ} (e : P) (w : Fin k → Q) (hf : ContDiffAt ℝ (k + 1 : ℕ) f (x, y)) :
    fderiv ℝ (fun x' => iteratedFDeriv ℝ k (fun y' => f (x', y')) y w) x e =
      iteratedFDeriv ℝ k (fun y' => fderiv ℝ (fun x' => f (x', y')) x e) y w := by
  change derivAlong (fun x' => iteratedFDeriv ℝ k (fun y' => f (x', y')) y w) [e] x = _
  rw [derivAlong_iteratedFDeriv_snd_slice h f x y [e] w (by simpa [Nat.add_comm] using hf),
    iteratedFDeriv_fderiv_fst_slice h f x y e w hf]
  exact (h.1 (P × Q) W).perm _ _ _ _ List.perm_append_comm (by simpa [Nat.add_comm] using hf)
end Product

section LinearComposition
variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_comp_linearAt (L : E' →L[ℝ] E) {f : E → F} {x : E'} {k : ℕ} (hf : ContDiffAt ℝ k f (L x)) :
    iteratedFDeriv ℝ k (f ∘ L) x = (iteratedFDeriv ℝ k f (L x)).compContinuousLinearMap fun _ => L := by
  obtain ⟨u, uo, xu, hu⟩ := (contDiffWithinAt_univ.mpr hf).contDiffOn' (m := k) le_rfl (by simp)
  have hu' : ContDiffOn ℝ k f u := by simpa using hu
  have hpre : IsOpen (L ⁻¹' u) := uo.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hu' uo.uniqueDiffOn hpre.uniqueDiffOn xu le_rfl
  rwa [iteratedFDerivWithin_of_isOpen k hpre xu, iteratedFDerivWithin_of_isOpen k uo xu] at h
end LinearComposition

namespace RayGradient
open Set MeasureTheory
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : B → ℝ} {η : B}
theorem norm_smul_le_of_mem_unitInterval {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (e : B) : ‖v • e‖ ≤ ‖e‖ := by
  rw [norm_smul, Real.norm_of_nonneg hv.1]; exact mul_le_of_le_one_left (norm_nonneg _) hv.2

omit [NormedSpace ℝ B] in
theorem sum_single_inl {ι : Type} [Fintype ι] [DecidableEq ι] (T : Type) [NormedAddCommGroup T]
    (η : ι → B) : ∑ b : ι, (Pi.single b (η b), (0 : T)) = (η, 0) := by
  refine Prod.ext ?_ ?_
  · simpa only [Prod.fst_sum] using! Finset.univ_sum_single η
  · simp [Prod.snd_sum]

theorem hasDerivAt_ray {v : ℝ} (hf : DifferentiableAt ℝ f (v • η)) :
    HasDerivAt (fun t : ℝ => f (t • η)) (fderiv ℝ f (v • η) η) v := by
  have h : HasDerivAt (fun t : ℝ => t • η) η v := by simpa using (hasDerivAt_id v).smul_const η
  exact hf.hasFDerivAt.comp_hasDerivAt v h

theorem intervalIntegrable_fderiv_ray (hf : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (v • η)) (a : B) :
    IntervalIntegrable (fun v : ℝ => fderiv ℝ f (v • η) a) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun v hv => ?_
  have hc : ContinuousAt (fun t : ℝ => fderiv ℝ f (t • η)) v :=
    ((hf v hv).continuousAt_fderiv one_ne_zero).comp (f := fun t : ℝ => t • η) (by fun_prop)
  exact (hc.clm_apply continuousAt_const).continuousWithinAt

theorem integral_fderiv_ray (hf : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (v • η)) :
    ∫ v in (0 : ℝ)..1, fderiv ℝ f (v • η) η = f η - f 0 := by
  have hd (v) (hv : v ∈ uIcc (0 : ℝ) 1) := hasDerivAt_ray
    ((hf v (by rwa [uIcc_of_le zero_le_one] at hv)).differentiableAt one_ne_zero)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_fderiv_ray hf η)
end RayGradient
end YangMills.Construction.IteratedDerivative

namespace YangMills.Construction.ClusterExpansionOfAStep
open MeasureTheory Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : E → ℝ} {U : Set E}
theorem intervalIntegrable_fderiv_smul_segment (hUo : IsOpen U) (hC : ContDiffOn ℝ 1 C U) {η : E} (hseg : ∀ v ∈
    Icc (0 : ℝ) 1, v • η ∈ U) (a : E) : IntervalIntegrable (fun v : ℝ => fderiv ℝ C (v • η) a) volume 0 1 := by
  exact IteratedDerivative.RayGradient.intervalIntegrable_fderiv_ray
    (fun v hv => hC.contDiffAt (hUo.mem_nhds (hseg v hv))) a
theorem integral_fderiv_smul_segment (hUo : IsOpen U) (hC : ContDiffOn ℝ 1 C U) {η : E}
    (hseg : ∀ v ∈ Icc (0 : ℝ) 1, v • η ∈ U) : ∫ v in (0 : ℝ)..1, fderiv ℝ C (v • η) η = C η - C 0 := by
  exact IteratedDerivative.RayGradient.integral_fderiv_ray (fun v hv => hC.contDiffAt (hUo.mem_nhds (hseg v hv)))
end YangMills.Construction.ClusterExpansionOfAStep
