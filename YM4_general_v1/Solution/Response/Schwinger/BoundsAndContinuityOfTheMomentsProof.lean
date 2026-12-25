import Solution.Continuum.Schwinger.BoundsAndContinuityOfTheMoments  import Solution.Moments.FixedReferenceBump  set_option autoImplicit false
open YangMills.Construction.TorusMetric Filter Topology  namespace YangMills.Construction.EuclideanFunctionals.Moments
theorem norm_le_euclidNormVec (v : R4) : ‖v‖ ≤ euclidNormVec v := TestFunctions.Periodized.norm_le_euclidean v
theorem euclidNormVec_le_two_mul_norm (v : R4) : euclidNormVec v ≤ 2 * ‖v‖ := Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm v
theorem supp_eq_tsupport {𝕜 : Type*} [RCLike 𝕜] (f : R4 → 𝕜) : supp f = tsupport f := rfl
theorem mem_C1c_iff_contDiff {𝕜 : Type*} [RCLike 𝕜] (f : R4 → 𝕜) : f ∈ C1c 𝕜 ↔ ContDiff ℝ 1 f ∧ HasCompactSupport f := Iff.rfl
open SeparatedTuplesR4 (SeparatedInBalls exists_separatedInBalls)
alias disjoint_of_ofReal_le_setDistR4 := NonGaussianLimits.disjoint_of_le_setDistR4
section Norms  variable {E : Type*} [NormedAddCommGroup E]
theorem uniformNorm_nonneg (f : R4 → E) : 0 ≤ TestFunctions.uniformNorm f := Real.iSup_nonneg fun _ => norm_nonneg _
theorem sharp_nonneg (c : SharpScale) (f : R4 → E) : 0 ≤ c.sharpNorm f := le_max_of_le_left (uniformNorm_nonneg f)
end Norms
theorem reImPart_mem_and_le (hs : SharpNormC1.Main) (c : SharpScale) {h : R4 → ℂ} (hh : h ∈ C1c ℂ) (ε : Fin 2) : reOrImPart ε h ∈ C1c ℝ ∧ supp (reOrImPart ε h) ⊆ supp h ∧ c.sharpNorm (reOrImPart ε h) ≤ c.sharpNorm h := by obtain ⟨m₀, m₁, hsub, n₀, n₁⟩ := (hs c).1 h hh; open Classical in exact if e : ε = 0 then (show reOrImPart ε h = fun x => (h x).re by simp [reOrImPart, e]).symm ▸ ⟨m₀, Set.subset_union_left.trans hsub, n₀⟩ else ((show reOrImPart ε h = fun x => (h x).im by simp [reOrImPart, e]).symm ▸ ⟨m₁, Set.subset_union_right.trans hsub, n₁⟩)
theorem norm_momentAt_le (hT : TensorComponents.MomentMultilinearity) (hs : SharpNormC1.Main) {c : SharpScale} {S : PhaseFamily} {b : ℝ} (hb0 : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Set R4} (hdisj : Pairwise fun k l => Disjoint (A k) (A l)) (hreal : ∀ g : Fin n → R4 → ℝ, (∀ l, g l ∈ C1c ℝ) → (∀ l, supp (g l) ⊆ A l) → ‖momentFnFree S (toFree (List.ofFn g))‖ ≤ b * ∏ l, c.sharpNorm (g l)) {h : Fin n → R4 → ℂ} (hh : ∀ l, h l ∈ C1c ℂ) (hA : ∀ l, supp (h l) ⊆ A l) : ‖momentAt S h‖ ≤ 2 ^ n * b * ∏ l, c.sharpNorm (h l) := by unfold momentAt; rw [(hT S).2 n h (⟨hn, hh, fun k l hkl => (hdisj hkl).mono (hA k) (hA l)⟩ : ComplexComponents h)]; refine (norm_sum_le _ _).trans ?_; have hterm (ε : Fin n → Fin 2) : ‖(Complex.I ^ ∑ l, (ε l : ℕ)) * momentFnFree S (toFree (List.ofFn fun l => reOrImPart (ε l) (h l)))‖ ≤ b * ∏ l, c.sharpNorm (h l) := (by rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]; refine (hreal _ (fun l => (reImPart_mem_and_le hs c (hh l) (ε l)).1) (fun l => (reImPart_mem_and_le hs c (hh l) (ε l)).2.1.trans (hA l))).trans ?_; exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => sharp_nonneg c _) fun l _ => (reImPart_mem_and_le hs c (hh l) (ε l)).2.2) hb0); simpa [nsmul_eq_mul, mul_assoc] using Finset.sum_le_card_nsmul Finset.univ _ (b * ∏ l, c.sharpNorm (h l)) (fun (ε : Fin n → Fin 2) _ => hterm ε)
/-- Read the local bound on the centred functional at the given tuple. -/ theorem norm_momentFnFree_real_le_of_sep {c : SharpScale} {S : PhaseFamily} {C : ℕ → ℝ → ℝ → ℝ} (hb : HasMomentBounds S c C) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) {n : ℕ} {A : Fin n → Set R4} (hA : SeparatedInBalls A R d) (g : Fin n → R4 → ℝ) (hg : ∀ l, g l ∈ C1c ℝ) (hgA : ∀ l, supp (g l) ⊆ A l) : ‖momentFnFree S (toFree (List.ofFn g))‖ ≤ |C n d R| * ∏ l, c.sharpNorm (g l) := by have dist := (hA.mono hgA).2; have hX : List.ofFn g ∈ sepAll := (by refine ⟨fun f hf => ?_, List.pairwise_ofFn.2 fun i j h => disjoint_of_ofReal_le_setDistR4 hd (dist h.ne)⟩; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf; exact hg _); rw [(show momentFnFree S (toFree (List.ofFn g)) = (momentFn S ⟨List.ofFn g,hX⟩ : ℂ) from liftLin_toFree (fun X : sepAll => (momentFn S X : ℂ)) ⟨_, hX⟩), Complex.norm_real, Real.norm_eq_abs]; exact (hb n R d hR hd g ⟨List.length_ofFn,hX⟩ (hA.mono hgA).1 dist).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.prod_nonneg fun _ _ => sharp_nonneg c _))
theorem momentBoundsTheorem_holds (hT : TensorComponents.MomentMultilinearity) (hs : SharpNormC1.Main) : MomentBoundsTheorem := by
  intro c S σ n hn A hcomp hdisj h hh g hg hlim; obtain ⟨R, d, hR, hd, hA⟩ := exists_separatedInBalls hcomp hdisj; have hu (l) : Tendsto (fun j => c.sharpNorm (g j l - h l)) atTop (𝓝 0) := (hs c).2 (fun j => g j l) (h l) (fun j hj => (hg j hj l).1) (hh l).1 (hlim l)
  -- U indexes the unresolved slots, D the increments already selected.
  -- Split one slot at a time and pass to the limit directly.
  let v (U D : Finset (Fin n)) j i := if i ∈ U then g j i else if i ∈ D then g j i - h i else h i; have mem (U D) j (hj : 1 ≤ j) : EntriesSupportedIn A (v U D j) := by intro i; have hi := hg j hj i; unfold v; split_ifs; · { exact hi }; · { obtain ⟨⟨hg₁, hg₂⟩, hgA⟩ := hi; obtain ⟨⟨hh₁, hh₂⟩, hhA⟩ := hh i; exact ⟨⟨hg₁.sub hh₁, hg₂.sub hh₂⟩, (tsupport_sub (g j i) (h i)).trans (Set.union_subset hgA hhA)⟩ }; · { exact hh i }
  have step (U D : Finset (Fin n)) (hUD : Disjoint U D) : Tendsto (fun j => momentAt S (v U D j)) atTop
        (𝓝 (if D = ∅ then momentAt S h else 0)) := by
    induction U using Finset.induction_on generalizing D with
    | empty =>
      by_cases he : D = ∅
      · subst D; simp [show ∀ j, v ∅ ∅ j = h by intro j; funext i; simp [v]]
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp he; let b l := if l ∈ D then (0 : ℝ) else c.sharpNorm (h l); have hv l : Tendsto (fun j => c.sharpNorm (v ∅ D j l)) atTop (𝓝 (b l)) := by open Classical in exact if hl : l ∈ D then (by simpa [v, b, hl] using hu l) else (by simp [v, b, hl])
      have H := (tendsto_finsetProd Finset.univ (fun l _ => hv l)).const_mul ((2 : ℝ)^n * |σ.clusterConst n d R|); rw [Finset.prod_eq_zero (Finset.mem_univ i) (show b i = 0 by simp [b,hi]), mul_zero] at H; rw [ite_eq_right he]; refine squeeze_zero_norm' ?_ H; filter_upwards [eventually_ge_atTop 1] with j hj; have m := mem ∅ D j hj; exact norm_momentAt_le hT hs (abs_nonneg _) hn hdisj (norm_momentFnFree_real_le_of_sep σ.cluster hR hd hA) (fun k => (m k).1) (fun k => (m k).2)
    | @insert i U hi ih =>
      obtain ⟨hiD, hd⟩ := Finset.disjoint_insert_left.mp hUD; have H := (ih (insert i D) (Finset.disjoint_insert_right.mpr ⟨hi, hd⟩)).add (ih D hd); simp only [(Finset.insert_nonempty i D).ne_empty, ite_false, zero_add] at H; refine H.congr' ((eventually_ge_atTop 1).mono fun j hj => ?_)
      have hc (U D) : ComplexComponents (v U D j) :=
        let m := mem U D j hj
        ⟨hn, fun k => (m k).1, fun k l hkl => (hdisj hkl).mono (m k).2 (m l).2⟩
      let w := v (insert i U) D j
      have eu : Function.update w i (h i) = v U D j := funext fun k => by by_cases hk : k = i <;> simp [hk, w, v, hi, hiD]
      have ev : Function.update w i ((1 : ℂ) • w i + (-1 : ℂ) • h i) = v U (insert i D) j := funext fun k => by by_cases hk : k = i <;> simp [hk, w, v, hi, sub_eq_add_neg]
      have e := ((hT S).1 n i 1 (-1) w (h i) (hc _ _) (by rw [eu]; exact hc _ _)).2; rw [eu, ev, one_mul, neg_one_mul, ← sub_eq_add_neg] at e; exact eq_sub_iff_add_eq.mp e
  simpa [show ∀ j, v Finset.univ ∅ j = g j by intro j; funext i; simp [v]] using step Finset.univ ∅ (by simp)
