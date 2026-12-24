import YangMills.Foundations.Analysis.CompositionAtAPoint
import YangMills.Polymers.Contours.DerivativesFromDifferences
open Topology
namespace YangMills.Construction.Calculus
theorem fderivFinsetSum : ∀ (P ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] (s : Finset ι)
    (g : ι → P → ℝ) (x : P), (∀ c ∈ s, ContDiffAt ℝ 3 (g c) x) → ContDiffAt ℝ 3 (fun ζ => ∑ c ∈ s, g c ζ) x ∧
    ∀ u v : P, fderiv ℝ (fun ζ => ∑ c ∈ s, g c ζ) x u = ∑ c ∈ s, fderiv ℝ (g c) x u ∧ fderiv ℝ
    (fun ζ => fderiv ℝ (fun ξ => ∑ c ∈ s, g c ξ) ζ u) x v = ∑ c ∈ s, fderiv ℝ (fun ζ => fderiv ℝ (g c) ζ u) x v := by
  intro P ι _ _ s g x h
  have hs := ContDiffAt.sum h; refine ⟨hs, fun u v => ⟨?_, ?_⟩⟩
  · rw [fderiv_fun_sum (fun i hi => (h i hi).differentiableAt (by norm_num)), _root_.sum_apply]
  · have d (f : P → ℝ) (hf : ContDiffAt ℝ 3 f x) :
        fderiv ℝ (fun ζ => fderiv ℝ f ζ u) x v = iteratedFDeriv ℝ 2 f x ![v, u] :=
      (LineCalculus.second_fderiv_apply_const (hf.of_le (by norm_num)) v u).trans
        (iteratedFDeriv_two_apply f x ![v, u]).symm
    rw [d _ hs, iteratedFDeriv_fun_sum_apply (n := 2) (f := g) (u := s) (fun i hi => (h i hi).of_le (by norm_num)),
      ContinuousMultilinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (d _ (h i hi)).symm
def FaaDiBrunoAt : Prop := ∀ (E G H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (g : G → H) (f : E → G) (n : ℕ) (x : E), ContDiffAt ℝ n g (f x) → ContDiffAt ℝ n f x →
    ∀ v : Fin n → E, iteratedFDeriv ℝ n (g ∘ f) x v = ∑ c : OrderedFinpartition n,
    iteratedFDeriv ℝ c.length g (f x) fun i => iteratedFDeriv ℝ (c.partSize i) f x (v ∘ c.emb i)

theorem faaDiBrunoAt_holds : FaaDiBrunoAt := by
  intro E G H _ _ _ _ _ _ g f n x hg hf v; exact iteratedFDeriv_comp_eq_sum hg hf v

noncomputable def weightedNorm {N : ℕ} (w : Fin N → ℝ) (x : Fin N → ℝ) : ℝ := ∑ n, |x n| * w n
noncomputable def segmentConstant (k : ℕ) (K C₁ : ℝ) : ℝ :=
  (Fintype.card (OrderedFinpartition k) : ℝ) * K * (C₁ + k) * (2 * C₁) ^ k

open scoped Classical
theorem weightedNorm_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) (x : Fin N → ℝ) : 0 ≤ weightedNorm w x :=
  Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (hw n)
theorem weightedNorm_add_le {N : ℕ} {w : Fin N → ℝ} (hw : ∀ n, 0 ≤ w n) (x y : Fin N → ℝ) :
    weightedNorm w (x + y) ≤ weightedNorm w x + weightedNorm w y := by
  unfold weightedNorm; rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun n _ => ?_
  rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw n)
theorem weightedNorm_smul {N : ℕ} (w : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    weightedNorm w (c • x) = |c| * weightedNorm w x := by
  simp only [weightedNorm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
theorem abs_multilinear_le_prod_weightedNorm {N j : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => Fin N → ℝ) ℝ) (K : ℝ)
    (w : Fin N → ℝ) (hT : ∀ r : Fin j → Fin N, |T (fun i => Pi.single (r i) 1)| ≤ K * ∏ i, w (r i))
    (ξ : Fin j → Fin N → ℝ) : |T ξ| ≤ K * ∏ i, weightedNorm w (ξ i) := by
  have hx : ξ = fun i => ∑ n, (ξ i n) • (Pi.single n (1 : ℝ) : Fin N → ℝ) := funext fun i => funext fun l => by
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [T.map_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold weightedNorm; rw [Finset.prod_univ_sum, Finset.mul_sum]
  simp only [Fintype.piFinset_univ]; refine Finset.sum_le_sum fun r _ => ?_
  rw [T.map_smul_univ, smul_eq_mul, abs_mul, Finset.abs_prod, Finset.prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_left (hT r) (Finset.prod_nonneg fun i _ => abs_nonneg _)).trans_eq (by ring)

theorem hasDerivAt_iteratedFDeriv_along_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}
    {p i : ℕ} (hi : i < p) (w : E) (X : Fin i → E) (s : ℝ) (hu : ContDiffAt ℝ p u (s • w)) : HasDerivAt
    (fun s : ℝ => iteratedFDeriv ℝ i u (s • w) X) (iteratedFDeriv ℝ (i + 1) u (s • w) (Fin.cons w X)) s := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i u) (s • w) :=
    hu.differentiableAt_iteratedFDeriv (by exact_mod_cast hi)
  have h1 : HasDerivAt (fun s : ℝ => s • w) w s := by simpa using (hasDerivAt_id s).smul_const w
  have h2 := hd.hasFDerivAt.comp_hasDerivAt s h1
  refine ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ X).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv ?_
  rw [iteratedFDeriv_succ_apply_left]; simp [Fin.tail_def]

/-- Telescoping a multilinear form with a separate size and error allowance per slot. -/
theorem multilinear_variation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ) (m : V → ℝ) (hm : ∀ x, 0 ≤ m x) {E : ℝ} (hE : 0 ≤ E)
    (hsize : ∀ A, ‖L A‖ ≤ E * ∏ i, m (A i)) (X Y : Fin k → V) {b d : Fin k → ℝ} (hx : ∀ i, m (X i) ≤ b i) (hy : ∀ i, m
    (Y i) ≤ b i) (hd : ∀ i, m (X i - Y i) ≤ d i) : ‖L X - L Y‖ ≤ ∑ i, E * (d i * ∏ j ∈ Finset.univ.erase i, b j) := by
  let Δ (i j : Fin k) := if j < i then X j else if i = j then X j - Y j else Y j
  have heq : L X - L Y = ∑ i, L (Δ i) := by simpa [Δ] using L.toMultilinearMap.map_sub_map_piecewise X Y Finset.univ
  refine heq.symm ▸ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (hsize (Δ i)).trans (mul_le_mul_of_nonneg_left ?_ hE)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul (by simpa [Δ] using hd i) ?_ (Finset.prod_nonneg fun _ _ => hm _) ((hm _).trans (hd i))
  refine Finset.prod_le_prod₀ (fun _ _ => hm _) fun j hj => ?_
  have hne := (Finset.mem_erase.mp hj).1.symm; unfold Δ
  split_ifs <;> first | exact hx _ | exact hy _ | contradiction

theorem iteratedDerivCompSegmentDiffBound_holds :
  ∀ (N k : ℕ) (f : (Fin N → ℝ) → ℝ) (P D : (Fin k → ℝ) → (Fin N → ℝ)) (w : Fin N → ℝ)
    (K C ω s Γ : ℝ) (B : Finset (Fin k) → ℝ),
    (∀ n, 0 ≤ w n) → P 0 = 0 → AnalyticAt ℝ P 0 → AnalyticAt ℝ D 0 →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ f (θ • D 0)) →
    (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ (l : ℕ), 1 ≤ l → l ≤ k + 1 → ∀ r : Fin l → Fin N,
      |iteratedFDeriv ℝ l f (θ • D 0) (fun i => Pi.single (r i) 1)| ≤ K * ∏ i, w (r i)) →
    (∀ (p : ℕ) (e : Fin p → Fin k), 0 < p → Function.Injective e →
      weightedNorm w (iteratedFDeriv ℝ p P 0 (fun i => Pi.single (e i) 1)) ≤ C * B (Finset.univ.image e)) →
    (∀ (p : ℕ) (e : Fin p → Fin k), 0 < p → Function.Injective e →
      weightedNorm w (iteratedFDeriv ℝ p D 0 (fun i => Pi.single (e i) 1)) ≤ C * ω * B (Finset.univ.image e)) →
    weightedNorm w (D 0) ≤ C * ω →
    (∀ I, 0 ≤ B I) → (∀ c : OrderedFinpartition k, ∏ i, B (Finset.univ.image (c.emb i)) ≤ Γ) →
    0 ≤ K → 1 ≤ C → 0 ≤ ω → ω ≤ 1 → s ∈ Set.Icc (0 : ℝ) 1 →
    |iteratedFDeriv ℝ k (f ∘ fun y => P y + s • D y) 0 (fun i => Pi.single i 1) -
      iteratedFDeriv ℝ k (f ∘ P) 0 (fun i => Pi.single i 1)| ≤ segmentConstant k K C * ω * Γ := by
  intro N k g P D wt K C₁ ω s Gt B hw hP0 hPa hDa hga hK hNP hND hD0 hB hG hK0 hC₁ hω0 hω1 hs
  have hPc (n : ℕ) : ContDiffAt ℝ n P 0 := hPa.contDiffAt
  have hDc (n : ℕ) : ContDiffAt ℝ n D 0 := hDa.contDiffAt
  let Q (τ) := P τ + s • D τ; have hQ0 : Q 0 = s • D 0 := by simp [Q, hP0]
  have hQ : ContDiffAt ℝ k Q 0 := (hPc k).add ((hDc k).const_smul s)
  have h0 := hga 0 (Set.left_mem_Icc.mpr zero_le_one)
  rw [faaDiBrunoAt_holds _ _ _ g Q k 0 (by rw [hQ0]; exact (hga s hs).contDiffAt) hQ,
    faaDiBrunoAt_holds _ _ _ g P k 0 (by simpa [hP0] using (h0.contDiffAt (n := k))) (hPc k),
    hQ0, hP0, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (K * ω * (C₁ + k) * ((2 * C₁) ^ k * Gt)) fun c _ => ?_).trans_eq ?_)
  · let x (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) P 0 (fun l => Pi.single (c.emb i l) 1)
    let y (i : Fin c.length) := iteratedFDeriv ℝ (c.partSize i) D 0 (fun l => Pi.single (c.emb i l) 1)
    let b (i : Fin c.length) := 2 * C₁ * B (Finset.univ.image (c.emb i))
    have hb0 (i) : 0 ≤ b i := by unfold b; positivity [hB (Finset.univ.image (c.emb i))]
    have hx (i) : weightedNorm wt (x i) ≤ b i / 2 := by
      unfold b
      convert hNP _ _ (c.partSize_pos i) (c.emb_strictMono i).injective using 1
      ring
    have hy (i) : weightedNorm wt (s • y i) ≤ ω * (b i / 2) := by
      rw [weightedNorm_smul, abs_of_nonneg hs.1]
      have hyi : weightedNorm wt (y i) ≤ C₁ * ω * B (Finset.univ.image (c.emb i)) :=
        hND _ _ (c.partSize_pos i) (c.emb_strictMono i).injective
      exact (mul_le_of_le_one_left (weightedNorm_nonneg hw _) hs.2).trans (hyi.trans_eq (by unfold b; ring))
    let X (i : Fin c.length) := x i + s • y i
    have hXs (i) : weightedNorm wt (X i) ≤ b i := by
      refine (weightedNorm_add_le hw _ _).trans ?_
      have h := (hy i).trans (mul_le_of_le_one_left (div_nonneg (hb0 i) (by norm_num)) hω1)
      exact (add_le_add (hx i) h).trans_eq (add_halves (b i))
    have hbprod : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => hb0 i
    have hA : |iteratedFDeriv ℝ c.length g (s • D 0) X -
        iteratedFDeriv ℝ c.length g ((0 : ℝ) • D 0) X| ≤ K * (C₁ * ω) * ∏ i, b i := by
      have hder (θ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) := (hasDerivAt_iteratedFDeriv_along_line
        (Nat.lt_succ_self _) (D 0) X θ (hga θ hθ).contDiffAt).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      have hbound : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (c.length + 1) g (θ • D 0) (Fin.cons (D 0) X)‖ ≤
          K * (C₁ * ω) * ∏ i, b i := fun θ hθ => by
        have h1 := abs_multilinear_le_prod_weightedNorm (iteratedFDeriv ℝ (c.length + 1) g (θ • D 0)) K wt
          (hK θ hθ _ (by omega) (by have := c.length_le; omega)) (Fin.cons (D 0) X)
        rw [Real.norm_eq_abs]; refine h1.trans ?_; rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]; rw [← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD0 hK0)
          (Finset.prod_le_prod₀ (fun i _ => weightedNorm_nonneg hw _) fun i _ => hXs i)
          (Finset.prod_nonneg fun i _ => weightedNorm_nonneg hw _) (by positivity)
      have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
        (Set.left_mem_Icc.mpr zero_le_one) hs
      rw [Real.norm_eq_abs] at hmv; refine hmv.trans ?_
      exact mul_le_of_le_one_right (by positivity) (by simpa [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2)
    let T := iteratedFDeriv ℝ c.length g ((0 : ℝ) • D 0)
    have hBt : |T X - T x| ≤ c.length * (K * ω * ∏ i, b i) := by
      by_cases hlen : 0 < c.length
      · have hk := hK 0 (Set.left_mem_Icc.mpr zero_le_one) c.length hlen (by have := c.length_le; omega)
        rw [← Real.norm_eq_abs]
        refine (multilinear_variation T (weightedNorm wt) (weightedNorm_nonneg hw) hK0
          (fun A => by simpa only [Real.norm_eq_abs] using abs_multilinear_le_prod_weightedNorm T K wt hk A)
          X x hXs (fun i => (hx i).trans (half_le_self (hb0 i))) (d := fun i => ω * b i)
          (fun i => by simpa [X] using (hy i).trans (mul_le_mul_of_nonneg_left (half_le_self (hb0 i)) hω0))).trans_eq ?_
        have erase (i) := Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i); simp [mul_assoc, erase]
      · have he : X = x := funext fun i => False.elim (by have := i.2; omega)
        rw [he, sub_self, abs_zero]; positivity
    have he (i : Fin c.length) : iteratedFDeriv ℝ (c.partSize i) Q 0 (fun l => Pi.single (c.emb i l) 1) = X i := by
      unfold Q
      have hsD : ContDiffAt ℝ (c.partSize i) (fun τ => s • D τ) 0 := (hDc _).const_smul s
      rw [fun_iteratedFDeriv_add_apply (hPc _) hsD, iteratedFDeriv_const_smul_apply' (hDc _)]; rfl
    simp only [Function.comp_def, he]; rw [zero_smul] at hA
    unfold T at hBt; rw [zero_smul] at hBt
    refine (abs_sub_le _ (iteratedFDeriv ℝ c.length g 0 X) _).trans ((add_le_add hA hBt).trans ?_)
    have hBp0 : 0 ≤ ∏ i, B (Finset.univ.image (c.emb i)) := Finset.prod_nonneg fun i _ => hB _
    have hprod : ∏ i, b i ≤ (2 * C₁) ^ k * Gt := by
      unfold b; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (pow_le_pow_right₀ (show 1 ≤ 2 * C₁ by linarith only [hC₁]) c.length_le)
        (hG c) hBp0 (by positivity)
    calc _ = K * ω * (C₁ + c.length) * ∏ i, b i := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right
        (show (c.length : ℝ) ≤ k by exact_mod_cast c.length_le) C₁) (by positivity)) hprod hbprod (by positivity)
  · rw [nsmul_eq_mul, Finset.card_univ]; unfold segmentConstant; ring
end YangMills.Construction.Calculus
