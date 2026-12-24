import YangMills.Minimizers.Chains.BoundedDifferences
/-! From the expanded GaugeGroups/BoundedDifferencesThroughMaps. -/  namespace YangMills.Construction.FiniteDifferences
theorem FiniteDiffBound.congr_on {A W : Type} [AddCommGroup A] [NormedAddCommGroup W] {len : A → ℝ} {k : ℕ} {S : Set A} {C : ℝ} {u v : A → W} (hu : FiniteDiffBound len k S C u) (h : ∀ x ∈ S, u x = v x) : FiniteDiffBound len k S C v := by
  induction k generalizing S C u v with
  | zero => exact fun x hx => (h x hx) ▸ hu x hx
  | succ k ih =>
    exact ⟨fun x hx => (h x hx) ▸ hu.1 x hx, fun a => ih (hu.2 a) (fun x hx => congrArg₂ (· - ·) (h _ hx.2) (h _ hx.1))⟩
end YangMills.Construction.FiniteDifferences  open YangMills.Construction.FiniteDifferences  namespace YangMills.GaugeGroups  section Bilinear  variable {A E F W : Type} [AddCommGroup A] [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup W] {len : A → ℝ}
theorem finiteDiffBound_bilinear (hl : ∀ a, 0 ≤ len a) (β : E →+ F →+ W) {c : ℝ} (hc : 0 ≤ c) (hβ : ∀ x y, ‖β x y‖ ≤ c * ‖x‖ * ‖y‖) {k : ℕ} {S : Set A} {B B' : ℝ} {u : A → E} {v : A → F} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hu : FiniteDiffBound len k S B u) (hv : FiniteDiffBound len k S B' v) : FiniteDiffBound len k S (2 ^ k * c * B * B') (fun x => β (u x) (v x)) := by
  have point (k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) {x : E} {y : F} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) : ‖β x y‖ ≤ 2 ^ k * c * r * s := by rw [mul_assoc (2 ^ k) c r,mul_assoc (2 ^ k) (c*r) s]; exact (hβ x y).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hx hc) hy (norm_nonneg _) (mul_nonneg hc hr)).trans (le_mul_of_one_le_left (mul_nonneg (mul_nonneg hc hr) hs) (one_le_pow₀ (by norm_num))))
  induction k generalizing S B B' u v with
  | zero => exact fun x hx => point 0 hB hB' (hu x hx) (hv x hx)
  | succ k ih =>
    exact ⟨fun x hx => point (k+1) hB hB' (hu.1 x hx) (hv.1 x hx),fun a => (by have t1 := ih (mul_nonneg hB (hl a)) hB' (hu.2 a) ((hv.of_succ.shift hl hB' a)); have t3 := t1.add (ih hB (mul_nonneg hB' (hl a)) (hu.of_succ.mono (S':={x | x ∈ S ∧ x+a ∈ S}) (fun x hx => hx.1)) (hv.2 a)); rw [(show 2 ^ k * c * (B * len a) * B' + 2 ^ k * c * B * (B' * len a) = 2 ^ (k + 1) * c * B * B' * len a by ring)] at t3; exact t3.congr fun x => by simp only [map_sub, AddMonoidHom.sub_apply]; abel)⟩
end Bilinear
private theorem finiteDiffBound_of_forall_not_mem {A W : Type} [AddCommGroup A] [NormedAddCommGroup W] {len : A → ℝ} {k : ℕ} {S : Set A} {C : ℝ} {u : A → W} (hS : ∀ x, x ∉ S) : FiniteDiffBound len k S C u := by
  induction k generalizing S C u with
  | zero => exact fun x hx => absurd hx (hS x)
  | succ k ih => exact ⟨fun x hx => absurd hx (hS x), fun a => ih (fun x hx => hS x hx.1)⟩
private theorem finiteDiffBound_const_smul {A W : Type} [AddCommGroup A] [NormedAddCommGroup W] [NormedSpace ℝ W] {len : A → ℝ} {k : ℕ} {S : Set A} {B : ℝ} {u : A → W} (c : ℝ) (hu : FiniteDiffBound len k S B u) : FiniteDiffBound len k S (‖c‖ * B) (fun x => c • u x) := by
  induction k generalizing S B u with
  | zero => intro x hx; exact (norm_smul c (u x)).le.trans (mul_le_mul_of_nonneg_left (hu x hx) (norm_nonneg c))
  | succ k ih => refine ⟨fun x hx => (norm_smul c (u x)).le.trans (mul_le_mul_of_nonneg_left (hu.1 x hx) (norm_nonneg c)), fun a => ?_⟩; have h := ih (hu.2 a); rw [← mul_assoc] at h; exact h.congr fun x => by simp only [smul_sub]
private theorem finiteDiffBound_intervalIntegral {A W : Type} [AddCommGroup A] [NormedAddCommGroup W] [NormedSpace ℝ W] {len : A → ℝ} {k : ℕ} {S : Set A} {M : ℝ} (g : ℝ → A → W) (hint : ∀ x ∈ S, IntervalIntegrable (fun t => g t x) MeasureTheory.volume 0 1) (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, FiniteDiffBound len k S M (g t)) : FiniteDiffBound len k S M (fun x => ∫ t in (0 : ℝ)..1, g t x) := by
  induction k generalizing S M g with
  | zero => intro x hx; simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M) (f := fun t => g t x) (fun t ht => hg t (Set.Ioc_subset_Icc_self (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ht)) x hx))
  | succ k ih =>
    refine ⟨(show ∀ x ∈ S, ‖∫ t in (0 : ℝ)..1, g t x‖ ≤ M by
      intro x hx
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := M) (f := fun t => g t x) (fun t ht => (hg t (Set.Ioc_subset_Icc_self (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ht))).1 x hx))), fun a => ?_⟩
    refine (ih (S := {x | x ∈ S ∧ x + a ∈ S}) (M := M * len a)
      (fun t x => g t (x + a) - g t x) (fun x hx => (hint _ hx.2).sub (hint x hx.1)) (fun t ht => (hg t ht).2 a)).congr_on fun x hx => ?_
    exact intervalIntegral.integral_sub (hint _ hx.2) (hint x hx.1)
private theorem exists_finiteDiffBound_sub_of_fderiv {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : E → W} {U : Set E} (hUc : Convex ℝ U) (hF : AnalyticOnNhd ℝ F U) (k : ℕ) (b : ℝ) (hD : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] (len : A → ℝ), (∀ a, 0 ≤ len a) → ∀ (Dm : Set A) (φ : A → E), FiniteDiffBound len k Dm b φ → (∀ x ∈ Dm, φ x ∈ U) → FiniteDiffBound len k Dm C (fun x => fderiv ℝ F (φ x))) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] (len : A → ℝ), (∀ a, 0 ≤ len a) → ∀ (Dm : Set A) (φ ψ : A → E) (r : ℝ), FiniteDiffBound len k Dm b φ → FiniteDiffBound len k Dm b ψ → (∀ x ∈ Dm, φ x ∈ U) → (∀ x ∈ Dm, ψ x ∈ U) → FiniteDiffBound len k Dm r (fun x => ψ x - φ x) → FiniteDiffBound len k Dm (C * r) (fun x => F (ψ x) - F (φ x)) := by
  obtain ⟨C1, hC1, h1⟩ := hD; refine ⟨2 ^ k * C1, by positivity, ?_⟩; intro A instA len hl Dm φ ψ r hφ hψ hφU hψU hr; by_cases hne : ∃ x0, x0 ∈ Dm
  swap
  · exact finiteDiffBound_of_forall_not_mem fun x hx => hne ⟨x, hx⟩
  obtain ⟨x0, hx0⟩ := hne; have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr.norm_le x0 hx0); have hγU : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Dm, φ x + t • (ψ x - φ x) ∈ U := fun t ht x hx => hUc.add_smul_sub_mem (hφU x hx) (hψU x hx) ht; have hγB : ∀ t ∈ Set.Icc (0 : ℝ) 1, FiniteDiffBound len k Dm b (fun x => φ x + t • (ψ x - φ x)) := fun t ht => by have h := (finiteDiffBound_const_smul (1 - t) hφ).add (finiteDiffBound_const_smul t hψ); rw [(show ‖1 - t‖ * b + ‖t‖ * b = b by rw [Real.norm_of_nonneg (sub_nonneg.2 ht.2), Real.norm_of_nonneg ht.1]; ring)] at h; exact h.congr fun x => by simp only [sub_smul, one_smul, smul_sub]; abel
  have hDF : ∀ t ∈ Set.Icc (0 : ℝ) 1, FiniteDiffBound len k Dm C1 (fun x => fderiv ℝ F (φ x + t • (ψ x - φ x))) := fun t ht => h1 A len hl Dm _ (hγB t ht) (hγU t ht); have hcont : ∀ x ∈ Dm, ContinuousOn (fun t : ℝ => fderiv ℝ F (φ x + t • (ψ x - φ x))) (Set.Icc 0 1) := fun x hx => by exact hF.fderiv.continuousOn.comp (Continuous.continuousOn (by fun_prop)) (fun t ht => hγU t ht x hx)
  have hint : ∀ x ∈ Dm, IntervalIntegrable (fun t : ℝ => fderiv ℝ F (φ x + t • (ψ x - φ x)))
      MeasureTheory.volume 0 1 := fun x hx => (hcont x hx).intervalIntegrable_of_Icc zero_le_one
  have hLB := finiteDiffBound_intervalIntegral (fun t x => fderiv ℝ F (φ x + t • (ψ x - φ x))) hint hDF
  have hprod := finiteDiffBound_bilinear hl (AddMonoidHom.mk' (fun v : E => AddMonoidHom.mk' (fun L : E →L[ℝ] W => L v) (fun L L' => rfl)) (fun v v' => by ext L; simp))
    zero_le_one (fun v L => by
      simp only [AddMonoidHom.mk'_apply, one_mul]; rw [mul_comm]
      exact L.le_opNorm v) hr0 hC1 hr hLB
  rw [(show 2 ^ k * 1 * r * C1 = 2 ^ k * C1 * r by ring)] at hprod; refine hprod.congr_on fun x hx => show (∫ t in (0 : ℝ)..1, fderiv ℝ F (φ x + t • (ψ x - φ x))) (ψ x - φ x) = F (ψ x) - F (φ x) from ?_
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (φ x + t • (ψ x - φ x)))
      (fderiv ℝ F (φ x + t • (ψ x - φ x)) (ψ x - φ x)) t := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht; have hs : HasDerivAt (fun t : ℝ => φ x + t • (ψ x - φ x)) (ψ x - φ x) t := (by simpa using ((hasDerivAt_id t).smul_const (ψ x - φ x)).const_add (φ x)); exact ((hF _ (hγU t ht x hx)).differentiableAt.hasFDerivAt).comp_hasDerivAt t hs
  have hi2 : IntervalIntegrable (fun t : ℝ => fderiv ℝ F (φ x + t • (ψ x - φ x)) (ψ x - φ x))
      MeasureTheory.volume 0 1 := ((hcont x hx).clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  rw [ContinuousLinearMap.intervalIntegral_apply (hint x hx), intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi2]; simp
private theorem exists_finiteDiffBound_comp_aux (k : ℕ) : ∀ (E W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (F : E → W) (U : Set E), IsCompact U → Convex ℝ U → AnalyticOnNhd ℝ F U → ∀ b : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] (len : A → ℝ), (∀ a, 0 ≤ len a) → ∀ (Dm : Set A) (φ : A → E), FiniteDiffBound len k Dm b φ → (∀ x ∈ Dm, φ x ∈ U) → FiniteDiffBound len k Dm C (fun x => F (φ x)) := by
  induction k with
  | zero => intro E W _ _ _ _ _ F U hU hUc hF b; obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn hF.continuousOn; exact ⟨max M 0, le_max_right _ _, by intro A instA len hl Dm φ hφ hφU x hx; exact (hM _ (hφU x hx)).trans (le_max_left _ _)⟩
  | succ k ih =>
    intro E W _ _ _ _ _ F U hU hUc hF b; obtain ⟨M, hM⟩ := hU.exists_bound_of_continuousOn hF.continuousOn; obtain ⟨CL, hCL, hL⟩ := exists_finiteDiffBound_sub_of_fderiv hUc hF k b (ih E (E →L[ℝ] W) (fderiv ℝ F) U hU hUc hF.fderiv b); refine ⟨max M (CL * max b 0), (mul_nonneg hCL (le_max_right _ _)).trans (le_max_right _ _), ?_⟩; intro A instA len hl Dm φ hφ hφU; refine ⟨fun x hx => (hM _ (hφU x hx)).trans (le_max_left _ _), fun a => ?_⟩
    by_cases hne : ∃ x, x ∈ Dm
    swap
    · exact finiteDiffBound_of_forall_not_mem fun x hx => hne ⟨x,hx.1⟩
    obtain ⟨x,hx⟩ := hne; obtain ⟨hb, h0⟩ := ((norm_nonneg _).trans (hφ.norm_le x hx) : 0 ≤ b), hφ.of_succ.mono (S' := {x | x ∈ Dm ∧ x + a ∈ Dm}) (fun x hx => hx.1)
    refine FiniteDiffBound.bound_mono hl ?_ (hL A len hl {x | x ∈ Dm ∧ x + a ∈ Dm} φ (fun x => φ (x + a)) (b * len a) h0 (hφ.of_succ.shift hl hb a)
      (fun x hx => hφU x hx.1) (fun x hx => hφU _ hx.2) (hφ.2 a))
    exact le_trans (b := CL * max b 0 * len a) (le_of_eq_of_le (b := CL * b * len a) (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hCL) (hl a))) (mul_le_mul_of_nonneg_right (le_max_right _ _) (hl a))
theorem exists_finiteDiffBound_comp_of_analyticOnNhd {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : E → W} {U : Set E} (hU : IsCompact U) (hUc : Convex ℝ U) (hF : AnalyticOnNhd ℝ F U) (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] (len : A → ℝ), (∀ a, 0 ≤ len a) → ∀ (Dm : Set A) (φ : A → E), FiniteDiffBound len k Dm b φ → (∀ x ∈ Dm, φ x ∈ U) → FiniteDiffBound len k Dm C (fun x => F (φ x)) := exists_finiteDiffBound_comp_aux k E W F U hU hUc hF b
theorem exists_finiteDiffBound_comp_sub_comp_of_analyticOnNhd {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {F : E → W} {U : Set E} (hU : IsCompact U) (hUc : Convex ℝ U) (hF : AnalyticOnNhd ℝ F U) (k : ℕ) (b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Type) [AddCommGroup A] (len : A → ℝ), (∀ a, 0 ≤ len a) → ∀ (Dm : Set A) (φ ψ : A → E) (r : ℝ), FiniteDiffBound len k Dm b φ → FiniteDiffBound len k Dm b ψ → (∀ x ∈ Dm, φ x ∈ U) → (∀ x ∈ Dm, ψ x ∈ U) → FiniteDiffBound len k Dm r (fun x => ψ x - φ x) → FiniteDiffBound len k Dm (C * r) (fun x => F (ψ x) - F (φ x)) := exists_finiteDiffBound_sub_of_fderiv hUc hF k b (exists_finiteDiffBound_comp_aux k E (E →L[ℝ] W) (fderiv ℝ F) U hU hUc hF.fderiv b)
