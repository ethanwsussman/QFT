import Mathlib
noncomputable section
namespace YangMills.Construction.FiniteDifferences
section Group
variable {A W : Type} [AddCommGroup A] [NormedAddCommGroup W]
def FiniteDiffBound (len : A → ℝ) : ℕ → Set A → ℝ → (A → W) → Prop
  | 0, D, B, f => ∀ x ∈ D, ‖f x‖ ≤ B
  | k + 1, D, B, f => (∀ x ∈ D, ‖f x‖ ≤ B) ∧
      ∀ a, FiniteDiffBound len k {x | x ∈ D ∧ x + a ∈ D} (B * len a) (fun x => f (x + a) - f x)
variable {len : A → ℝ} {k : ℕ} {S S' : Set A} {C C' : ℝ} {u v : A → W}
theorem FiniteDiffBound.norm_le (hu : FiniteDiffBound len k S C u) : ∀ x ∈ S, ‖u x‖ ≤ C := by
  cases k with
  | zero => exact hu
  | succ k => exact hu.1
theorem FiniteDiffBound.diff (hu : FiniteDiffBound len (k + 1) S C u) (a : A) :
    FiniteDiffBound len k {x | x ∈ S ∧ x + a ∈ S} (C * len a) (fun x => u (x + a) - u x) := hu.2 a
theorem FiniteDiffBound.of_succ (hu : FiniteDiffBound len (k + 1) S C u) : FiniteDiffBound len k S C u := by
  induction k generalizing S C u with
  | zero => exact hu.1
  | succ k ih => exact ⟨hu.1, fun a => ih (hu.2 a)⟩
private theorem FiniteDiffBound.restrict (hS : S' ⊆ S) (he : ∀ x ∈ S', u x = v x)
    (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S' C v := by
  induction k generalizing S S' C u v with
  | zero => exact fun x hx => (he x hx) ▸ hu x (hS hx)
  | succ k ih =>
    refine ⟨fun x hx => (he x hx) ▸ hu.1 x (hS hx), fun a => ?_⟩
    exact ih (S := {x | x ∈ S ∧ x + a ∈ S}) (u := fun x => u (x + a) - u x)
      (fun x hx => ⟨hS hx.1, hS hx.2⟩) (fun x hx => congrArg₂ (· - ·) (he (x + a) hx.2) (he x hx.1)) (hu.2 a)
theorem FiniteDiffBound.mono (hS : S' ⊆ S) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S' C u :=
  hu.restrict hS (fun _ _ => rfl)
theorem FiniteDiffBound.bound_mono (hl : ∀ a, 0 ≤ len a)
    (hC : C ≤ C') (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C' u := by
  induction k generalizing S C C' u with
  | zero => exact fun x hx => (hu x hx).trans hC
  | succ k ih =>
    exact ⟨fun x hx => (hu.1 x hx).trans hC, fun a => ih (mul_le_mul_of_nonneg_right hC (hl a)) (hu.2 a)⟩
theorem FiniteDiffBound.changeBound (hu : FiniteDiffBound len k S C u) (h : C = C') :
    FiniteDiffBound len k S C' u := h ▸ hu
theorem FiniteDiffBound.congr (huv : ∀ x, u x = v x) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C v :=
  (funext huv : u = v) ▸ hu
theorem FiniteDiffBound.const (hl : ∀ a, 0 ≤ len a)
    (c : W) (hc : ‖c‖ ≤ C) : FiniteDiffBound len k S C (fun _ => c) := by
  induction k generalizing S C c with
  | zero => exact fun _ _ => hc
  | succ k ih =>
    refine ⟨fun _ _ => hc, fun a => ?_⟩
    have h := mul_nonneg ((norm_nonneg c).trans hc) (hl a)
    simpa using ih (S := {x | x ∈ S ∧ x + a ∈ S}) 0 (C := C * len a) (by simpa using h)
theorem FiniteDiffBound.zero (hl : ∀ a, 0 ≤ len a) (hC : 0 ≤ C) : FiniteDiffBound len k S C (fun _ => (0 : W)) :=
  FiniteDiffBound.const hl 0 (by simpa using hC)
theorem FiniteDiffBound.add (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) :
    FiniteDiffBound len k S (C + C') (fun x => u x + v x) := by
  induction k generalizing S C C' u v with
  | zero => exact fun x hx => (norm_add_le _ _).trans (add_le_add (hu x hx) (hv x hx))
  | succ k ih =>
    refine ⟨fun x hx => (norm_add_le _ _).trans (add_le_add (hu.1 x hx) (hv.1 x hx)), fun a => ?_⟩
    have := ih (hu.2 a) (hv.2 a); rw [← add_mul] at this
    exact this.congr fun x => sub_add_sub_comm _ _ _ _
theorem FiniteDiffBound.map {W' : Type} [NormedAddCommGroup W'] (T : W →+ W')
    (hT : ∀ w, ‖T w‖ ≤ ‖w‖) (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C (fun x => T (u x)) := by
  induction k generalizing S C u with
  | zero => exact fun x hx => (hT _).trans (hu x hx)
  | succ k ih =>
    exact ⟨fun x hx => (hT _).trans (hu.1 x hx), fun a => ((ih (hu.2 a)).congr fun x => by simp)⟩
theorem FiniteDiffBound.neg (hu : FiniteDiffBound len k S C u) : FiniteDiffBound len k S C (fun x => -u x) :=
  hu.map (-AddMonoidHom.id W) fun w => by simp
theorem FiniteDiffBound.sub (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) :
    FiniteDiffBound len k S (C + C') (fun x => u x - v x) := (hu.add hv.neg).congr fun x => (sub_eq_add_neg _ _).symm
theorem FiniteDiffBound.sum {ι : Type} {s : Finset ι} {K : ℝ}
    {u : ι → A → W} (hl : ∀ a, 0 ≤ len a) (hK : (s.card : ℝ) ≤ K) (hC : 0 ≤ C)
    (hu : ∀ i ∈ s, FiniteDiffBound len k S C (u i)) : FiniteDiffBound len k S (K * C) (fun x => ∑ i ∈ s, u i x) := by
  classical
  refine FiniteDiffBound.bound_mono hl (mul_le_mul_of_nonneg_right hK hC) ?_; clear hK
  induction s using Finset.induction_on with
  | empty => simpa using FiniteDiffBound.zero (W := W) (k := k) (S := S) hl le_rfl
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_comm, add_mul, one_mul]
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self i s)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))
/-- An affine change of variables acts on increments through its linear part. -/
theorem FiniteDiffBound.pullback {A' : Type} [AddCommGroup A'] {len' : A' → ℝ} (hl : ∀ a, 0 ≤ len a)
    (φ π : A' → A) (he : ∀ x a, φ (x + a) = φ x + π a) (hπ : ∀ a, len (π a) ≤ len' a) {T : Set A'} (hC : 0 ≤ C)
    (hu : FiniteDiffBound len k S C u) (ht : ∀ x ∈ T, φ x ∈ S) : FiniteDiffBound len' k T C (fun x => u (φ x)) := by
  induction k generalizing S T C u with
  | zero => exact fun x hx => hu _ (ht x hx)
  | succ k ih =>
    refine ⟨fun x hx => hu.1 _ (ht x hx), fun a => ?_⟩
    have h := ih (T := {x | x ∈ T ∧ x + a ∈ T}) (mul_nonneg hC (hl (π a))) (hu.2 (π a))
      (fun x hx => ⟨ht _ hx.1, by rw [← he]; exact ht _ hx.2⟩)
    refine (h.bound_mono (fun b => (hl _).trans (hπ b)) (mul_le_mul_of_nonneg_left (hπ a) hC)).congr ?_
    intro x; simp only [he]
theorem FiniteDiffBound.shift (hl : ∀ a, 0 ≤ len a) (hC : 0 ≤ C) (hu : FiniteDiffBound len k S C u) (a : A) :
    FiniteDiffBound len k {x | x ∈ S ∧ x + a ∈ S} C (fun x => u (x + a)) :=
  hu.pullback hl (· + a) id (fun x b => add_right_comm x b a) (fun _ => le_rfl) hC (fun _ hx => hx.2)
theorem FiniteDiffBound.of_tendsto {us : ℕ → A → W} (hu : ∀ n, FiniteDiffBound len k S C (us n))
    (ht : ∀ x ∈ S, Filter.Tendsto (fun n => us n x) Filter.atTop (nhds (u x))) : FiniteDiffBound len k S C u := by
  induction k generalizing S C u us with
  | zero =>
    exact fun x hx => le_of_tendsto (ht x hx).norm (Filter.Eventually.of_forall fun n => hu n x hx)
  | succ k ih =>
    refine ⟨fun x hx => le_of_tendsto (ht x hx).norm (Filter.Eventually.of_forall fun n => (hu n).1 x hx),
      fun a => ih (us := fun n x => us n (x + a) - us n x) (fun n => (hu n).2 a) fun x hx => ?_⟩
    exact (ht _ hx.2).sub (ht _ hx.1)
theorem FiniteDiffBound.norm_sub_le (hu : FiniteDiffBound len (k + 1) S C u) {x a : A} (h0 : x ∈ S) (h1 : x + a ∈ S) :
    ‖u (x + a) - u x‖ ≤ C * len a := (hu.diff a).norm_le x ⟨h0, h1⟩
theorem FiniteDiffBound.norm_sub_of_mem (hu : FiniteDiffBound len (k + 1) S C u) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    ‖u y - u x‖ ≤ C * len (y - x) := by
  simpa only [add_sub_cancel] using hu.norm_sub_le (a := y - x) hx (by rwa [add_sub_cancel])
theorem FiniteDiffBound.norm_second_diff_le (hu : FiniteDiffBound len (k + 2) S C u)
    {x a b : A} (h0 : x ∈ S) (h1 : x + a ∈ S) (h2 : x + b ∈ S) (h3 : x + b + a ∈ S) :
    ‖(u (x + b + a) - u (x + b)) - (u (x + a) - u x)‖ ≤ C * len a * len b := (hu.diff a).norm_sub_le ⟨h0, h1⟩ ⟨h2, h3⟩
end Group
variable {A R : Type} [AddCommGroup A] [NormedRing R] {len : A → ℝ} in
theorem FiniteDiffBound.mul (hl : ∀ a, 0 ≤ len a) {k : ℕ} {S : Set A} {C C' : ℝ} {u v : A → R}
    (hC : 0 ≤ C) (hC' : 0 ≤ C') (hu : FiniteDiffBound len k S C u) (hv : FiniteDiffBound len k S C' v) :
    FiniteDiffBound len k S (2 ^ k * C * C') (fun x => u x * v x) := by
  induction k generalizing S C C' u v with
  | zero =>
    intro x hx; have := norm_mul_le (u x) (v x)
    simpa using this.trans (mul_le_mul (hu x hx) (hv x hx) (norm_nonneg _) hC)
  | succ k ih =>
    have enlarge : C * C' ≤ 2 ^ (k + 1) * C * C' :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hC (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) hC'
    refine ⟨fun x hx => (norm_mul_le _ _).trans
      ((mul_le_mul (hu.1 x hx) (hv.1 x hx) (norm_nonneg _) hC).trans enlarge), fun a => ?_⟩
    have t1 := ih (mul_nonneg hC (hl a)) hC' (hu.2 a) (hv.of_succ.shift hl hC' a)
    have t3 := t1.add (ih hC (mul_nonneg hC' (hl a)) (hu.of_succ.mono (fun x hx => hx.1)) (hv.2 a))
    refine FiniteDiffBound.changeBound (t3.congr fun x => ?_) (by ring)
    simp only [sub_mul, mul_sub, sub_add_sub_cancel]
section Division
variable {A R : Type} [AddCommGroup A] [NormedDivisionRing R] {len : A → ℝ}
def invDiffBound (C r : ℝ) : ℕ → ℝ
  | 0 => r
  | k + 1 => max r (4 ^ k * invDiffBound C r k ^ 2 * C)
theorem invDiffBound_nonneg (C r : ℝ) (hr : 0 ≤ r) (k : ℕ) : 0 ≤ invDiffBound C r k := by
  cases k with
  | zero => exact hr
  | succ k => exact hr.trans (le_max_left _ _)
theorem FiniteDiffBound.inv (hl : ∀ a, 0 ≤ len a) {k : ℕ} {S : Set A} {C r : ℝ} {u : A → R}
    (hC : 0 ≤ C) (hr : 0 < r) (hu : FiniteDiffBound len k S C u) (hlow : ∀ x ∈ S, r⁻¹ ≤ ‖u x‖) :
    FiniteDiffBound len k S (invDiffBound C r k) (fun x => (u x)⁻¹) := by
  have hsup (x) (hx : x ∈ S) : ‖(u x)⁻¹‖ ≤ r := by
    simpa [norm_inv] using inv_anti₀ (inv_pos.2 hr : 0 < r⁻¹) (hlow x hx)
  induction k generalizing S u with
  | zero => exact hsup
  | succ k ih =>
    refine ⟨fun x hx => (hsup x hx).trans (le_max_left _ _), fun a => ?_⟩
    have hCk := invDiffBound_nonneg C r hr.le k; have g0 := ih hu.of_succ hlow hsup
    have gl := g0.mono (S' := {x | x ∈ S ∧ x + a ∈ S}) (fun x hx => hx.1)
    have gr := g0.shift hl hCk a
    have m1 := FiniteDiffBound.mul hl hCk (mul_nonneg hC (hl a)) gl (hu.2 a)
    have m2 := FiniteDiffBound.mul hl (mul_nonneg (mul_nonneg (by positivity) hCk) (mul_nonneg hC (hl a))) hCk m1 gr
    have square : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    refine FiniteDiffBound.bound_mono hl ?_ (m2.neg.restrict (Set.Subset.refl _) fun x hx => ?_)
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (le_max_right r (4 ^ k * invDiffBound C r k ^ 2 * C)) (hl a))
      rw [square]; ring
    have ne (y) (hy : y ∈ S) : u y ≠ 0 := norm_pos_iff.mp ((inv_pos.2 hr).trans_le (hlow y hy))
    exact (congrArg Neg.neg (inv_sub_inv' (ne x hx.1) (ne _ hx.2)).symm).trans (neg_sub _ _)
end Division
-- Line
def DerivBound : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, M, g => ∀ t, |g t| ≤ M
  | k + 1, M, g => (∀ t, |g t| ≤ M) ∧ Differentiable ℝ g ∧ DerivBound k M (deriv g)
theorem DerivBound.abs_le {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound k M g) : ∀ t, |g t| ≤ M := by
  cases k with
  | zero => exact hg
  | succ k => exact hg.1
theorem DerivBound.lipschitz {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound (k + 1) M g) (x y : ℝ) :
    |g x - g y| ≤ M * |x - y| := by
  simpa using Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.univ) (C := M)
    (fun t _ => hg.2.1 t) (fun t _ => by simpa using hg.2.2.abs_le t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
theorem DerivBound.sub_shift {k : ℕ} {M : ℝ} {g : ℝ → ℝ} (hg : DerivBound (k + 1) M g) (t : ℝ) :
    DerivBound k (M * |t|) (fun u => g (u + t) - g u) := by
  have step {n : ℕ} {f : ℝ → ℝ} (hf : DerivBound (n + 1) M f) (u) : |f (u + t) - f u| ≤ M * |t| := by
    simpa only [add_sub_cancel_left] using hf.lipschitz (u + t) u
  induction k generalizing g with
  | zero => exact step hg
  | succ k ih =>
    have hdiff := (hg.2.1.comp (differentiable_id.add_const t)).sub hg.2.1
    have hder : deriv (fun u => g (u + t) - g u) = fun u => deriv g (u + t) - deriv g u :=
      funext fun u => (((hg.2.1 (u + t)).hasDerivAt.comp_add_const u t).sub (hg.2.1 u).hasDerivAt).deriv
    exact ⟨step hg, hdiff, hder.symm ▸ ih hg.2.2⟩
theorem DerivBound.finiteDiffBound {A : Type} [AddCommGroup A] {len : A → ℝ}
    (hl : ∀ a, 0 ≤ len a) (l : A →+ ℝ) (hlen : ∀ a, |l a| ≤ len a) (c : ℝ) {k : ℕ} {M : ℝ} {g : ℝ → ℝ}
    {S : Set A} (hg : DerivBound k M g) : FiniteDiffBound len k S M (fun x => g (l x + c)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.abs_le 0)
  induction k generalizing S M g with
  | zero => exact fun x _ => by simpa using hg (l x + c)
  | succ k ih =>
    refine ⟨fun x _ => by simpa using hg.1 (l x + c), fun a => ?_⟩
    have h2 := ih (S := {x | x ∈ S ∧ x + a ∈ S}) (hg.sub_shift (l a)) (mul_nonneg hM (abs_nonneg _))
    refine (h2.bound_mono hl (mul_le_mul_of_nonneg_left (hlen a) hM)).congr fun x => ?_
    simp only [map_add]; ring_nf
end YangMills.Construction.FiniteDifferences
end
