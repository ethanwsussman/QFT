import YangMills.Foundations.Analysis.ExponentialPowerBounds

namespace YangMills.Construction.LatticeProductSums
open scoped Classical

variable {𝕜 A : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

open Filter Topology

theorem hasSum_pi_prod_fintype {ι : Type*} [Fintype ι] (g : ι → A → 𝕜) (hg : ∀ k, Summable fun a => ‖g k a‖) :
    Summable (fun α : ι → A => ‖∏ k, g k (α k)‖) ∧ HasSum (fun α : ι → A => ∏ k, g k (α k)) (∏ k, ∑' a, g k a) := by
  -- Boxes over a common finite set exhaust all tuples. On each box the
  -- sum of products is the product of the coordinate sums.
  let box (s : Finset A) := Fintype.piFinset fun _ : ι => s
  have hbox : Tendsto box atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · exact @fun s t hst x hx => Fintype.mem_piFinset.mpr fun i => hst (Fintype.mem_piFinset.mp hx i)
    · exact fun x => ⟨Finset.univ.image x, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hn : Summable (fun α : ι → A => ‖∏ k, g k (α k)‖) := by
    refine summable_of_sum_le (c := ∏ i, ∑' x, ‖g i x‖) (fun _ => norm_nonneg _) fun u => ?_
    obtain ⟨s, hs⟩ := (hbox.eventually (eventually_ge_atTop u)).exists
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => norm_nonneg _)).trans ?_
    simp only [box, norm_prod, ← Finset.prod_univ_sum (fun _ : ι => s) (fun i a => ‖g i a‖)]
    exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      fun i _ => (hg i).sum_le_tsum s (fun _ _ => norm_nonneg _)
  refine ⟨hn, hasSum_of_subseq_of_summable hn hbox ?_⟩
  simp only [box, ← Finset.prod_univ_sum]; exact tendsto_finsetProd _ fun i _ => (hg i).of_norm.hasSum

theorem summable_exp_neg_mul_abs_mul_pow {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    Summable fun t : ℤ => Real.exp (-(θ * |(t : ℝ)|)) * |(t : ℝ)| ^ m := by
  have hr : ‖Real.exp (-θ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_zero ▸ Real.exp_lt_exp.mpr (by linarith)
  have h := summable_pow_mul_geometric_of_norm_lt_one m hr
  have hnat : Summable fun t : ℕ => Real.exp (-(θ * |((t : ℤ) : ℝ)|)) * |((t : ℤ) : ℝ)| ^ m := by
    refine h.congr fun t => ?_
    have hpow : Real.exp (-θ) ^ t = Real.exp (-(θ * (t : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    simp only [Int.cast_natCast, Nat.abs_cast, hpow]; ring
  exact Summable.of_nat_of_neg hnat (hnat.congr fun t => by simp)

theorem summable_coordinate_product {ι A : Type*} [Fintype ι] (g : ι → A → ℝ) (hg : ∀ k, Summable (g k)) :
    Summable (fun x : ι → A => ∏ k, g k (x k)) := (hasSum_pi_prod_fintype g (fun k => (hg k).norm)).2.summable

theorem sum_le_pow_of_le_coordinate_product {B X : Type*} {n : ℕ} {bound : ℝ} {S : Finset B} {e : B → Fin n → X}
    (he : Set.InjOn e S) (g : Fin n → X → ℝ) (hg : ∀ j x, 0 ≤ g j x) (hbound : ∀ (j : Fin n) (U : Finset X),
    ∑ x ∈ U, g j x ≤ bound) {f : B → ℝ} (hf : ∀ b ∈ S, f b ≤ ∏ j, g j (e b j)) : ∑ b ∈ S, f b ≤ bound ^ n := by
  let T : Fin n → Finset X := fun j => S.image fun b => e b j
  have hsub : S.image e ⊆ Fintype.piFinset T := by
    rintro _ hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    exact Fintype.mem_piFinset.2 fun j => Finset.mem_image_of_mem _ hb
  calc
    _ ≤ ∑ b ∈ S, ∏ j, g j (e b j) := Finset.sum_le_sum hf
    _ = ∑ x ∈ S.image e, ∏ j, g j (x j) := (Finset.sum_image (f := fun x : Fin n → X => ∏ j, g j (x j)) he).symm
    _ ≤ ∑ x ∈ Fintype.piFinset T, ∏ j, g j (x j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _ _
    _ = ∏ j, ∑ x ∈ T j, g j x := (Finset.prod_univ_sum T g).symm
    _ ≤ ∏ _j : Fin n, bound := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _)
      fun j _ => hbound j (T j)
    _ = _ := by simp

theorem summable_exp_l1_monomial {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : 0 < θ) (p : ι → ℕ) :
    Summable fun x : ι → ℤ =>
      Real.exp (-(θ * ∑ i, |(x i : ℝ)|)) * ∏ i, |(x i : ℝ)| ^ p i := by
  refine (summable_coordinate_product (fun i (t : ℤ) => Real.exp (-(θ * |(t : ℝ)|)) * |(t : ℝ)| ^ p i)
    (fun i => summable_exp_neg_mul_abs_mul_pow hθ (p i))).congr fun x => ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

theorem summable_exp_l1 (ι : Type*) [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    Summable fun x : ι → ℤ => Real.exp (-(θ * ∑ i, |(x i : ℝ)|)) := by
  simpa using summable_exp_l1_monomial hθ (fun _ : ι => 0)


theorem summable_exp_coordinate_bound {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : 0 < θ)
    (R : (ι → ℤ) → ℝ) (hR : ∀ x, 0 ≤ R x) (hcoord : ∀ x i, |(x i : ℝ)| ≤ R x) :
    Summable fun x => Real.exp (-(θ * R x)) := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d + 1 := by dsimp only [d]; positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) (summable_exp_l1 ι (div_pos hθ hd))
  apply Real.exp_le_exp.mpr; apply neg_le_neg
  have hsum : ∑ i, |(x i : ℝ)| ≤ d * R x := by
    simpa [d] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord x i)
  calc _ ≤ θ / (d + 1) * ((d + 1) * R x) :=
          mul_le_mul_of_nonneg_left (hsum.trans (by nlinarith [hR x])) (div_pos hθ hd).le
       _ = _ := by field_simp

theorem summable_exp_mul_pow {X : Type*} {θ : ℝ} (hθ : 0 < θ) (p : ℕ) (B : ℝ)
    (R g : X → ℝ) (hdecay : Summable fun x => Real.exp (-(θ / 2 * R x)))
    (hg : ∀ x, 0 ≤ g x) (hbound : ∀ x, g x ≤ B + R x) : Summable fun x => Real.exp (-(θ * R x)) * g x ^ p := by
  let a := θ / 2
  have ha : 0 < a := half_pos hθ
  let C := (p.factorial : ℝ) / a ^ p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (Real.exp_pos _).le (pow_nonneg (hg x) _))
    (fun x => ?_) (hdecay.mul_left (C * Real.exp (a * B)))
  let S := R x; have h := ExponentialPowerBounds.pow_mul_exp_le p ha (hg x) (-(θ * S))
  change Real.exp (-(θ * S)) * g x ^ p ≤ (C * Real.exp (a * B)) * Real.exp (-(a * S))
  rw [mul_comm (Real.exp _), mul_assoc C, ← Real.exp_add]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
  have hb : g x ≤ B + S := hbound x
  dsimp only [a]; nlinarith [mul_le_mul_of_nonneg_left hb hθ.le]
end YangMills.Construction.LatticeProductSums

namespace YangMills.Construction.LatticeProductSums
theorem summable_exp_sup_pow {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : 0 < θ) (p : ℕ) :
    Summable fun x : ι → ℤ => Real.exp (-(θ * ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ))) *
    (1 + ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ)) ^ p := by
  let R := fun x : ι → ℤ => ((Finset.univ.sup fun i => (x i).natAbs : ℕ) : ℝ)
  have hR : ∀ x, 0 ≤ R x := fun _ => Nat.cast_nonneg _
  have hs := summable_exp_coordinate_bound (half_pos hθ) R hR (fun x i => ?_)
  · exact summable_exp_mul_pow hθ p 1 R (fun x => 1 + R x) hs (fun x => add_nonneg zero_le_one (hR x)) (fun _ => le_rfl)
  · suffices h : ((x i).natAbs : ℝ) ≤ R x by simpa only [Nat.cast_natAbs, Int.cast_abs] using h
    dsimp only [R]; exact_mod_cast Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)

theorem summable_on_finite_fibre {X J : Type*} [Fintype J] {f : X → ℝ}
    (hf : Summable f) (h0 : ∀ x, 0 ≤ f x) : Summable fun z : X × J => f z.1 := by
  simpa only [mul_one] using hf.mul_of_nonneg ((hasSum_fintype fun _ : J => (1 : ℝ)).summable) h0 (fun _ => zero_le_one)
end YangMills.Construction.LatticeProductSums
