import Mathlib

namespace YangMills.Construction.FiniteProductEstimates

theorem fourPointDiff_mul_eq {A : Type*} [Ring A] (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : A) :
    a₃ * b₃ - a₁ * b₁ - a₂ * b₂ + a₀ * b₀ = (a₃ - a₁ - a₂ + a₀) * b₃ + (a₁ + a₂ - a₀) * (b₃ - b₁ - b₂ + b₀) +
        (a₁ - a₀) * (b₂ - b₀) + (a₂ - a₀) * (b₁ - b₀) := by
  noncomm_ring

theorem norm_fourPointDiff_mul_le {A : Type*} [NormedRing A] (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : A) :
    ‖a₃ * b₃ - a₁ * b₁ - a₂ * b₂ + a₀ * b₀‖ ≤ ‖a₃ - a₁ - a₂ + a₀‖ * ‖b₃‖ + ‖a₁ + a₂ - a₀‖ * ‖b₃ - b₁ - b₂ + b₀‖ +
        ‖a₁ - a₀‖ * ‖b₂ - b₀‖ + ‖a₂ - a₀‖ * ‖b₁ - b₀‖ := by
  rw [fourPointDiff_mul_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

private theorem prod_sub_eq_sum_hybrid_on {I A : Type*} [LinearOrder I] [CommRing A] (s : Finset I) (a a' : I → A) :
    ∏ k ∈ s, a k - ∏ k ∈ s, a' k = ∑ l ∈ s, ∏ k ∈ s, (if k < l then a' k else if k = l then a l - a' l else a k) := by
  have ho := Finset.prod_sub_ordered s a (fun i => a i - a' i)
  simp only [sub_sub_cancel] at ho; rw [ho, sub_sub_cancel]
  refine Finset.sum_congr rfl fun l hl => ?_
  have e (k) : (if k < l then a' k else if k = l then a l - a' l else a k) = (if k = l then a l - a' l else 1) *
        ((if k < l then a' k else 1) * (if l < k then a k else 1)) := by
    rcases lt_trichotomy k l with hk | rfl | hk
    · simp [hk, hk.ne, hk.not_gt]
    · simp
    · simp [hk, hk.ne', hk.not_gt]
  simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos hl]
  simp only [Finset.prod_filter, mul_assoc]

theorem prod_sub_eq_sum_hybrid {I A : Type*} [Fintype I] [LinearOrder I] [CommRing A] (a a' : I → A) :
    ∏ k, a k - ∏ k, a' k = ∑ l, ∏ k, (if k < l then a' k else if k = l then a l - a' l else a k) :=
  prod_sub_eq_sum_hybrid_on Finset.univ a a'

variable {ι R : Type*} [NormedCommRing R] [NormOneClass R]

/-- Each changed factor is multiplied by the common envelopes of the other factors. -/
theorem norm_prod_sub_le_sum [DecidableEq ι] (s : Finset ι) (a b : ι → R)
    (B D : ι → ℝ) (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ D i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, D i * ∏ j ∈ s.erase i, B j := by
  classical
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rw [prod_sub_eq_sum_hybrid_on]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← Finset.mul_prod_erase s _ hi, if_neg (lt_irrefl i), if_pos rfl]
  refine (norm_mul_le _ _).trans (mul_le_mul (hd i hi) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hd i hi)))
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro j hj; obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
  rw [if_neg hne]; split
  · exact hb j hmem
  · exact ha j hmem

/-- For relative perturbations each summand has the full product as a common envelope. -/
theorem norm_prod_sub_le_relative (s : Finset ι) (a b : ι → R) (B : ι → ℝ) (ε : ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hb : ∀ i ∈ s, ‖b i‖ ≤ B i) (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ ε * B i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ s.card * ε * ∏ i ∈ s, B i := by
  classical
  refine (norm_prod_sub_le_sum s a b B (fun i => ε * B i) ha hb hd).trans_eq ?_
  calc ∑ i ∈ s, ε * B i * ∏ j ∈ s.erase i, B j = ∑ _i ∈ s, ε * ∏ j ∈ s, B j := Finset.sum_congr rfl fun i hi => by
        rw [mul_assoc, Finset.mul_prod_erase _ _ hi]
    _ = _ := by simp [mul_assoc]

/-- A common relative factor error controls the signed factorial sum of products. -/
theorem abs_factorial_product_sum_sub_le {κ β : Type*} (s : Finset κ) (parts : κ → Finset β)
    (a b B : β → ℝ) (ε : ℝ) (ha : ∀ p ∈ s, ∀ j ∈ parts p, |a j| ≤ B j) (hb : ∀ p ∈ s, ∀ j ∈ parts p, |b j| ≤ B j)
    (hd : ∀ p ∈ s, ∀ j ∈ parts p, |a j - b j| ≤ ε * B j) :
    |(∑ p ∈ s, (-1 : ℝ) ^ ((parts p).card - 1) * (((parts p).card - 1).factorial : ℝ) * ∏ j ∈ parts p, a j) -
     (∑ p ∈ s, (-1 : ℝ) ^ ((parts p).card - 1) * (((parts p).card - 1).factorial : ℝ) * ∏ j ∈ parts p, b j)| ≤
      ∑ p ∈ s, (((parts p).card - 1).factorial : ℝ) * ((parts p).card * ε * ∏ j ∈ parts p, B j) := by
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [Real.norm_eq_abs] using norm_prod_sub_le_relative (parts p) a b B ε
      (fun j hj => ha p hp j hj) (fun j hj => hb p hp j hj) (fun j hj => hd p hp j hj)

theorem norm_prod_sub_le_unit (s : Finset ι) (a b : ι → R) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  simpa using norm_prod_sub_le_sum s a b (fun _ => 1) (fun i => ‖a i - b i‖) ha hb (fun _ _ => le_rfl)

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing A] [NormedAlgebra 𝕜 A]
    {s : Set E} {f g : E → A} {N : WithTop ℕ∞}

theorem iteratedFDerivWithin_mul_le_convolution (hf : ContDiffOn 𝕜 N f s) (hg : ContDiffOn 𝕜 N g s)
    (hs : UniqueDiffOn 𝕜 s) {x : E} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) {F G : ℕ → ℝ}
    (hF : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i f s x‖ ≤ F i) (hG : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i g s x‖ ≤ G i) :
    ‖iteratedFDerivWithin 𝕜 n (fun y => f y * g y) s x‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx hn).trans (Finset.sum_le_sum fun i hi => ?_)
  have hFi := hF i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hc : 0 ≤ (n.choose i : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hFi hc) (hG _ (Nat.sub_le _ _))
    (norm_nonneg _) (mul_nonneg hc ((norm_nonneg _).trans hFi))

theorem iteratedFDerivWithin_mul_le_pow_add (hf : ContDiffOn 𝕜 N f s) (hg : ContDiffOn 𝕜 N g s)
    (hs : UniqueDiffOn 𝕜 s) {x : E} (hx : x ∈ s) {n : ℕ} (hn : n ≤ N) {p q F G : ℝ} (hF : ∀ i ≤ n,
    ‖iteratedFDerivWithin 𝕜 i f s x‖ ≤ p ^ i * F) (hG : ∀ i ≤ n, ‖iteratedFDerivWithin 𝕜 i g s x‖ ≤ q ^ i * G) :
    ‖iteratedFDerivWithin 𝕜 n (fun y => f y * g y) s x‖ ≤ (p + q) ^ n * (F * G) := by
  refine (iteratedFDerivWithin_mul_le_convolution hf hg hs hx hn hF hG).trans_eq ?_
  rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

theorem iteratedFDeriv_mul_le_convolution (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) (x : E) {n : ℕ} (hn : n ≤ N)
    {F G : ℕ → ℝ} (hF : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ F i) (hG : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i g x‖ ≤ G i) :
    ‖iteratedFDeriv 𝕜 n (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i) := by
  revert hF hG
  simpa only [iteratedFDerivWithin_univ] using iteratedFDerivWithin_mul_le_convolution
    hf.contDiffOn hg.contDiffOn uniqueDiffOn_univ (Set.mem_univ x) hn (F := F) (G := G)

theorem iteratedFDeriv_mul_le_pow_add (hf : ContDiff 𝕜 N f) (hg : ContDiff 𝕜 N g) (x : E) {n : ℕ} (hn : n ≤ N)
    {p q F G : ℝ} (hF : ∀ i ≤ n, ‖iteratedFDeriv 𝕜 i f x‖ ≤ p ^ i * F) (hG : ∀ i ≤ n,
    ‖iteratedFDeriv 𝕜 i g x‖ ≤ q ^ i * G) : ‖iteratedFDeriv 𝕜 n (fun y => f y * g y) x‖ ≤ (p + q) ^ n * (F * G) := by
  revert hF hG
  simpa only [iteratedFDerivWithin_univ] using iteratedFDerivWithin_mul_le_pow_add hf.contDiffOn
    hg.contDiffOn uniqueDiffOn_univ (Set.mem_univ x) hn (p := p) (q := q) (F := F) (G := G)

/-- Compare finite cumulant sums from relative moment errors with arbitrary scale envelopes. -/
theorem abs_scaled_finiteCumulant_sub_le {k : ℕ} (m₁ m₂ : Finset (Fin k) → ℝ)
    (x : ℝ) (U : Finset (Fin k) → ℝ) (e : ℝ) (h₁ : ∀ B, |x ^ B.card * m₁ B| ≤ U B) (h₂ : ∀ B, |m₂ B| ≤ U B)
    (hd : ∀ B, |x ^ B.card * m₁ B - m₂ B| ≤ e * U B) :
    |x ^ k * (∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1 : ℝ) ^ (π.parts.card - 1) *
        ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₁ J) -
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)), (-1 : ℝ) ^ (π.parts.card - 1) *
        ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₂ J| ≤
      ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
        ((π.parts.card - 1).factorial : ℝ) * ((π.parts.card : ℝ) * e * ∏ B ∈ π.parts, U B) := by
  classical
  rw [Finset.mul_sum]
  have hprod (π : Finpartition (Finset.univ : Finset (Fin k))) :
      x ^ k * ((-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, m₁ J) =
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) * ∏ J ∈ π.parts, x ^ J.card * m₁ J := by
    have hs : ∑ J ∈ π.parts, J.card = k := by simpa using π.sum_card_parts
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]; ring
  simp only [hprod]
  let I := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin k))))
  have estimate := abs_factorial_product_sum_sub_le I (fun (π : Finpartition (Finset.univ : Finset (Fin k))) => π.parts)
    (fun J => x ^ J.card * m₁ J) m₂ U e (fun _ _ B _ => h₁ B) (fun _ _ B _ => h₂ B) (fun _ _ B _ => hd B)
  exact estimate


end YangMills.Construction.FiniteProductEstimates
