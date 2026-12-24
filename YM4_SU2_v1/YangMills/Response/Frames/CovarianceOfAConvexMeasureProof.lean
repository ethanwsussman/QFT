import YangMills.Polymers.Contours.FactorOfAClassIsOneRuleProof
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames.GridBochner
section Discrete
open Finset
structure EdgeGrid (G J : Type) [AddCommGroup G] where
  dir : J → G
  mark : J → G → ℝ
  mark_cases : ∀ j k, mark j k = 0 ∨ mark j k = 1
  mark_add_dir : ∀ i j k, i ≠ j → mark i (k + dir j) = mark i k
variable {G J : Type} [AddCommGroup G] [Fintype G] [Fintype J] [DecidableEq J]
namespace EdgeGrid
variable (L : EdgeGrid G J) (V : G → ℝ)
def siteMass (k : G) : ℝ := Real.exp (- V k)
def edgeWeight (j : J) (k : G) : ℝ := Real.exp (-(V k + V (k + L.dir j)) / 2)
def diff (u : G → ℝ) (j : J) (k : G) : ℝ := u (k + L.dir j) - u k
def fwd (u : G → ℝ) (j : J) (k : G) : ℝ := L.mark j k * L.diff u j k
def bwd (u : G → ℝ) (j : J) (k : G) : ℝ := L.fwd u j (k - L.dir j)
def flux (u : G → ℝ) (j : J) (k : G) : ℝ :=
  L.edgeWeight V j (k - L.dir j) * L.bwd u j k - L.edgeWeight V j k * L.fwd u j k
omit [Fintype J] [DecidableEq J] in
theorem sum_add_const_eq {M : Type} [AddCommMonoid M] (F : G → M) (c : G) : ∑ k, F (k + c) = ∑ k, F k :=
  Equiv.sum_comp (Equiv.addRight c) F
section
omit [Fintype G] [Fintype J] [DecidableEq J]
theorem siteMass_pos (k : G) : 0 < siteMass V k := Real.exp_pos _
theorem edgeWeight_pos (j : J) (k : G) : 0 < L.edgeWeight V j k := Real.exp_pos _
theorem edgeWeight_sq (j : J) (k : G) : L.edgeWeight V j k ^ 2 = siteMass V k * siteMass V (k + L.dir j) := by
  unfold edgeWeight siteMass; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
  push_cast; ring
theorem edgeWeight_le (j : J) (k : G) : L.edgeWeight V j k ≤ (siteMass V k + siteMass V (k + L.dir j)) / 2 := by
  exact (le_div_iff₀' two_pos).mpr (two_mul_le_add_of_sq_le_mul
    (siteMass_pos V k).le (siteMass_pos V _).le (L.edgeWeight_sq V j k).le)
end
theorem sum_flux_mul (u v : G → ℝ) (j : J) :
    ∑ k, L.flux V u j k * v k = ∑ k, L.edgeWeight V j k * L.fwd u j k * L.diff v j k := by
  have h1 : ∑ k, L.edgeWeight V j (k - L.dir j) * L.bwd u j k * v k
      = ∑ k, L.edgeWeight V j k * L.fwd u j k * v (k + L.dir j) := by
    rw [← sum_add_const_eq (fun k => L.edgeWeight V j (k - L.dir j) * L.bwd u j k * v k) (L.dir j)]; simp [bwd]
  simp only [flux, sub_mul, sum_sub_distrib, h1, diff, mul_sub]
def diagWeight (j : J) (x : G) : ℝ := Real.exp (-(V (x + L.dir j) + V (x - L.dir j)) / 2)
private theorem sum_bwd_sq (u : G → ℝ) (j : J) (f : G → ℝ) :
    ∑ x, f x * L.bwd u j x ^ 2 = ∑ x, f (x + L.dir j) * L.fwd u j x ^ 2 := by
  rw [← sum_add_const_eq (fun x => f x * L.bwd u j x ^ 2) (L.dir j)]; simp [bwd]
def plaqWeightA (i j : J) (k : G) : ℝ := Real.exp (-(V (k + L.dir i) + V (k + L.dir j)) / 2)
def plaqWeightB (i j : J) (k : G) : ℝ := Real.exp (-(V k + V (k + L.dir i + L.dir j)) / 2)
def plaqHalfDiff (i j : J) (k : G) : ℝ := (L.plaqWeightA V i j k - L.plaqWeightB V i j k) / 2
-- Regroup the four pairs of incident edges by the lower corner of their square.
private theorem sum_at_corners (i j : J) (P Q : G → G → G → ℝ) : ∑ x, (P x x x + Q x (x - L.dir i) x +
    Q x x (x - L.dir j) + P x (x - L.dir i) (x - L.dir j)) = ∑ k, (P k k k + Q (k + L.dir i) k
    (k + L.dir i) + Q (k + L.dir j) (k + L.dir j) k + P (k + L.dir i + L.dir j) (k + L.dir j) (k + L.dir i)) := by
  simp only [sum_add_distrib]
  rw [← sum_add_const_eq (fun x => Q x (x - L.dir i) x) (L.dir i), ← sum_add_const_eq (fun x => Q x x (x - L.dir j))
    (L.dir j), ← sum_add_const_eq (fun x => P x (x - L.dir i) (x - L.dir j)) (L.dir i + L.dir j)]
  have cancel (k : G) : k + L.dir i + L.dir j - L.dir i = k + L.dir j := by abel
  simp only [← add_assoc, add_sub_cancel_right, cancel]
theorem sum_flux_mul_flux_div (u : G → ℝ) (i j : J) : ∑ x, L.flux V u i x * L.flux V u j x / siteMass V x = ∑ k,
      (L.plaqWeightA V i j k * (L.fwd u i k * L.fwd u j k + L.fwd u i (k + L.dir j) * L.fwd u j (k + L.dir i))
        - L.plaqWeightB V i j k * (L.fwd u i k * L.fwd u j (k + L.dir i) + L.fwd u i (k + L.dir j) * L.fwd u j k)) := by
  let term := fun x y z => L.edgeWeight V i y * L.edgeWeight V j z / siteMass V x * (L.fwd u i y * L.fwd u j z)
  refine Eq.trans ?_ ((L.sum_at_corners i j term (-term)).trans ?_)
  · refine sum_congr rfl fun x _ => ?_; simp only [flux, bwd, Pi.neg_apply, term]; ring
  · refine sum_congr rfl fun k _ => ?_
    simp only [term, Pi.neg_apply, edgeWeight, siteMass, plaqWeightA, plaqWeightB,
      add_right_comm k (L.dir j) (L.dir i), ← Real.exp_add, ← Real.exp_sub]
    ring_nf
theorem sum_flux_sq_div (u : G → ℝ) (j : J) : ∑ x, L.flux V u j x ^ 2 / siteMass V x = ∑ x,
    (siteMass V x * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) - 2 * L.diagWeight V j x * (L.fwd u j x * L.bwd u j x)) := by
  -- A square is a mixed flux with repeated direction. Shift to its middle vertex.
  simp only [sq]; rw [L.sum_flux_mul_flux_div V u j j]
  refine Fintype.sum_equiv (Equiv.addRight (L.dir j)) _ _ fun k => ?_
  simp only [Equiv.coe_addRight, bwd, plaqWeightA, plaqWeightB, siteMass, diagWeight, add_sub_cancel_right]
  rw [show -(V (k + L.dir j) + V (k + L.dir j)) / 2 = -V (k + L.dir j) by ring,
    add_comm (V (k + L.dir j + L.dir j)) (V k)]
  ring
theorem fwd_add_dir (u : G → ℝ) {i j : J} (h : i ≠ j) (k : G) :
    L.fwd u i (k + L.dir j) = L.mark i k * L.diff u i (k + L.dir j) := by
  unfold fwd; rw [L.mark_add_dir i j k h]
theorem plaq_le_cross (u : G → ℝ) {i j : J} (h : i ≠ j) :
    ∑ k, L.plaqHalfDiff V i j k * ((L.fwd u i k + L.fwd u i (k + L.dir j)) * (L.fwd u j k + L.fwd u j (k + L.dir i)))
      ≤ ∑ x, L.flux V u i x * L.flux V u j x / siteMass V x := by
  rw [L.sum_flux_mul_flux_div V u i j]; refine sum_le_sum fun k _ => ?_
  have hs : 0 ≤ (L.plaqWeightA V i j k + L.plaqWeightB V i j k) / 2 := by unfold plaqWeightA plaqWeightB; positivity
  have hsq : 0 ≤ (L.fwd u i k - L.fwd u i (k + L.dir j)) * (L.fwd u j k - L.fwd u j (k + L.dir i)) := by
    rw [L.fwd_add_dir u h k, L.fwd_add_dir u h.symm k]; unfold fwd
    have hm (p) : 0 ≤ L.mark p k := by rcases L.mark_cases p k with hp | hp <;> simp [hp]
    have he : L.diff u i k - L.diff u i (k + L.dir j) = L.diff u j k - L.diff u j (k + L.dir i) := by
      unfold diff; rw [add_right_comm k (L.dir j) (L.dir i)]; ring
    rw [← mul_sub, ← mul_sub, he, mul_mul_mul_comm]
    exact mul_nonneg (mul_nonneg (hm i) (hm j)) (mul_self_nonneg _)
  unfold plaqHalfDiff; linarith only [mul_nonneg hs hsq]
theorem mul_sub_abs_le {c a b P : ℝ} (h : P ≠ 0 → |c - a| ≤ b) : a * P - b * |P| ≤ c * P := by
  by_cases hP : P = 0
  · simp [hP]
  have hm := mul_le_mul_of_nonneg_right (h hP) (abs_nonneg P)
  rw [← abs_mul] at hm; linarith only [(abs_le.mp hm).1]
theorem mark_eq_one_of_fwd {u : G → ℝ} {j : J} {k : G} (h : L.fwd u j k ≠ 0) : L.mark j k = 1 := by
  rcases L.mark_cases j k with h0 | h0
  · exact absurd (by unfold fwd; rw [h0, zero_mul]) h
  · exact h0
variable (H : G → J → J → ℝ) (s ε : ℝ)
def PlaquetteHessBound : Prop := ∀ i j, i ≠ j → ∀ k, L.mark i k = 1 → L.mark j k = 1 → ∀ x,
    (x = k ∨ x = k + L.dir i ∨ x = k + L.dir j ∨ x = k + L.dir i + L.dir j) →
      |L.plaqHalfDiff V i j k - s ^ 2 / 4 * siteMass V x * H x i j| ≤ s ^ 2 / 4 * siteMass V x * ε
theorem cross_hessian_le (hc : L.PlaquetteHessBound V H s ε) (u : G → ℝ) {i j : J} (h : i ≠ j) :
    ∑ x, s ^ 2 / 4 * siteMass V x * (H x i j * ((L.fwd u i x + L.bwd u i x) * (L.fwd u j x + L.bwd u j x))
        - ε * ((|L.fwd u i x| + |L.bwd u i x|) * (|L.fwd u j x| + |L.bwd u j x|)))
      ≤ ∑ x, L.flux V u i x * L.flux V u j x / siteMass V x := by
  refine le_trans ?_ (L.plaq_le_cross V u h)
  let term := fun x y z => s ^ 2 / 4 * siteMass V x * H x i j * (L.fwd u i y * L.fwd u j z) -
    s ^ 2 / 4 * siteMass V x * ε * |L.fwd u i y * L.fwd u j z|
  refine le_trans (le_of_eq (Eq.trans ?_ (L.sum_at_corners i j term term))) ?_
  · refine sum_congr rfl fun x _ => ?_; simp only [term, bwd, abs_mul]; ring
  refine sum_le_sum fun k _ => ?_
  have marked {p q : J} (hpq : p ≠ q) {y : G} (hy : y = k ∨ y = k + L.dir q)
      (hu : L.fwd u p y ≠ 0) : L.mark p k = 1 := by
    have hm := L.mark_eq_one_of_fwd hu
    rcases hy with rfl | rfl
    · exact hm
    · rwa [L.mark_add_dir p q k hpq] at hm
  have bound {x y z : G} (hx : x = k ∨ x = k + L.dir i ∨ x = k + L.dir j ∨ x = k + L.dir i + L.dir j)
    (hy : y = k ∨ y = k + L.dir j) (hz : z = k ∨ z = k + L.dir i) : term x y z ≤
    L.plaqHalfDiff V i j k * (L.fwd u i y * L.fwd u j z) := mul_sub_abs_le fun hp =>
    hc i j h k (marked h hy (left_ne_zero_of_mul hp)) (marked h.symm hz (right_ne_zero_of_mul hp)) x hx
  refine le_trans (add_le_add (add_le_add (add_le_add (bound (.inl rfl) (.inl rfl) (.inl rfl))
    (bound (.inr (.inl rfl)) (.inl rfl) (.inr rfl)))
    (bound (.inr (.inr (.inl rfl))) (.inr rfl) (.inl rfl)))
    (bound (.inr (.inr (.inr rfl))) (.inr rfl) (.inr rfl))) ?_
  exact le_of_eq (by ring)
def LineHessBound : Prop := ∀ j x, s ^ 2 / 2 * (H x j j - ε) ≤ 1 ∧ (L.mark j x = 1 → L.mark j (x - L.dir j) = 1 →
      L.diagWeight V j x ≤ siteMass V x * (1 - s ^ 2 / 2 * (H x j j - ε)))
theorem diag_hessian_le (hl : L.LineHessBound V H s ε) (u : G → ℝ) (j : J) : ∑ x, siteMass V x * (s ^ 2 / 2 *
    (H x j j - ε)) * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) ≤ ∑ x, L.flux V u j x * L.flux V u j x / siteMass V x := by
  simp only [← sq]; rw [L.sum_flux_sq_div V u j]
  refine sum_le_sum fun x _ => ?_; obtain ⟨h1, h2⟩ := hl j x
  have hp := siteMass_pos V x; have hm : 0 < L.diagWeight V j x := Real.exp_pos _
  set θ := s ^ 2 / 2 * (H x j j - ε)
  set p := L.fwd u j x with hpdef; set q := L.bwd u j x with hqdef
  have hz : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  by_cases h : p * q = 0
  · rw [h, mul_zero, sub_zero]; exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le h1) hz
  have h4 := h2 (L.mark_eq_one_of_fwd (left_ne_zero_of_mul h))
    (L.mark_eq_one_of_fwd (k := x - L.dir j) (right_ne_zero_of_mul h))
  have h5 : 0 ≤ (siteMass V x * (1 - θ) - L.diagWeight V j x) * (p ^ 2 + q ^ 2) := mul_nonneg (by linarith) hz
  nlinarith [(mul_nonneg hm.le (sq_nonneg _) : 0 ≤ L.diagWeight V j x * (p - q) ^ 2)]
theorem site_form_le (w : J → ℝ) (hw : ∀ j, 0 < w j) (Wr : ℝ) (hWr : ∀ i j, w j ≤ Wr * w i)
    (Hx : J → J → ℝ) (m : ℝ) (hε : 0 ≤ ε)
    (hform : ∀ ξ : J → ℝ, m * ∑ j, w j * ξ j ^ 2 ≤ ∑ j, ∑ i, w j * Hx j i * ξ j * ξ i) (p q : J → ℝ) :
    (m - ε * ((Fintype.card J : ℝ) * (1 + Wr))) * ∑ j, w j * (p j ^ 2 + q j ^ 2) / 2
      ≤ ∑ j, w j * ∑ i, if i = j then (Hx j j - ε) * (p j ^ 2 + q j ^ 2) / 2 else
          (Hx j i * ((p j + q j) * (p i + q i))
            - ε * ((|p j| + |q j|) * (|p i| + |q i|))) / 4 := by
  classical
  set ξ : J → ℝ := fun j => (p j + q j) / 2 with hξ
  set ζ : J → ℝ := fun j => (p j - q j) / 2 with hζ; let A (j) := w j * (p j ^ 2 + q j ^ 2) / 2
  have ha : ∑ j, A j = ∑ j, w j * ξ j ^ 2 + ∑ j, w j * ζ j ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [A, hξ, hζ]; ring
  -- Apply the Hessian lower bound to the average and, on the diagonal,
  -- to each individual difference. Charge each pair's error to its two sites.
  have term (j i) :
      w j * Hx j i * ξ j * ξ i + (if i = j then m * (w j * ζ j ^ 2) else 0)
        - ε * (Wr * A i + A j)
      ≤ w j * (if i = j then (Hx j j - ε) * (p j ^ 2 + q j ^ 2) / 2 else
          (Hx j i * ((p j + q j) * (p i + q i))
            - ε * ((|p j| + |q j|) * (|p i| + |q i|))) / 4) := by
    by_cases hij : i = j
    · subst i; have h := hform (Pi.single j (ζ j))
      rw [sum_eq_single_of_mem j (mem_univ j), sum_eq_single_of_mem j (mem_univ j),
        sum_eq_single_of_mem j (mem_univ j)] at h
      · have hwr : 0 ≤ Wr := nonneg_of_mul_nonneg_left ((hw j).le.trans (hWr j j)) (hw j)
        have hj : 0 ≤ w j * (p j ^ 2 + q j ^ 2) / 2 := by positivity [hw j]
        have he := mul_nonneg hε (mul_nonneg hwr hj)
        simp only [Pi.single_eq_same, if_true, hξ, hζ, A] at h ⊢; linarith only [h, he]
      all_goals intro i _ hi; simp [hi]
    · have h : (|p j| + |q j|) * (|p i| + |q i|) ≤ 2 * ((p i ^ 2 + q i ^ 2) + (p j ^ 2 + q j ^ 2)) := by
        nlinarith [sq_abs (p j), sq_abs (q j), sq_abs (p i), sq_abs (q i),
          sq_nonneg (|p j| + |q j| - |p i| - |q i|), sq_nonneg (|p j| - |q j|), sq_nonneg (|p i| - |q i|)]
      simp only [if_neg hij, hξ, A]
      linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hε (hw j).le),
        mul_le_mul_of_nonneg_right (hWr i j) (mul_nonneg hε (show 0 ≤ p i ^ 2 + q i ^ 2 by positivity))]
  refine le_trans ?_ (sum_le_sum fun j _ => le_trans (sum_le_sum fun i _ => term j i) (mul_sum _ _ _).symm.le)
  change (m - ε * ((Fintype.card J : ℝ) * (1 + Wr))) * (∑ j, A j) ≤ _
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [ha]; linarith only [hform ξ]
def siteEnergy (w : J → ℝ) (u : G → ℝ) : ℝ := ∑ x, siteMass V x * ∑ j, w j * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) / 2
def edgeForm (w : J → ℝ) (u g : G → ℝ) : ℝ := ∑ j, w j * ∑ k, L.edgeWeight V j k * L.fwd u j k * L.fwd g j k
theorem discrete_bochner (hc : L.PlaquetteHessBound V H s ε) (hl : L.LineHessBound V H s ε) (w : J → ℝ) (hw : ∀ j,
    0 < w j) (Wr : ℝ) (hWr : ∀ i j, w j ≤ Wr * w i) (m : ℝ) (hε : 0 ≤ ε) (hform : ∀ x, ∀ ξ : J → ℝ, m * ∑ j, w j *
    ξ j ^ 2 ≤ ∑ j, ∑ i, w j * H x j i * ξ j * ξ i) (u : G → ℝ) : s ^ 2 * (m - ε * ((Fintype.card J : ℝ) * (1 + Wr))) *
    L.siteEnergy V w u ≤ ∑ x, (∑ j, w j * L.flux V u j x) * (∑ i, L.flux V u i x) / siteMass V x := by
  set LB : J → J → G → ℝ := fun j i x => s ^ 2 * siteMass V x *
    (if i = j then (H x j j - ε) * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) / 2 else
      (H x j i * ((L.fwd u j x + L.bwd u j x) * (L.fwd u i x + L.bwd u i x))
        - ε * ((|L.fwd u j x| + |L.bwd u j x|) * (|L.fwd u i x| + |L.bwd u i x|))) / 4) with hLB
  have h1 (j) (i) : ∑ x, LB j i x ≤ ∑ x, L.flux V u j x * L.flux V u i x / siteMass V x := by
    open Classical in rcases Decidable.em (i = j) with rfl | hij
    · refine Eq.trans_le (sum_congr rfl fun x _ => ?_) (L.diag_hessian_le V H s ε hl u i)
      simp only [hLB, if_true]; ring
    · refine Eq.trans_le (sum_congr rfl fun x _ => ?_) (L.cross_hessian_le V H s ε hc u (Ne.symm hij))
      simp only [hLB, if_neg hij]; ring
  have h2 : ∑ j, w j * ∑ i, ∑ x, LB j i x ≤ ∑ j, w j * ∑ i, ∑ x, L.flux V u j x * L.flux V u i x /
    siteMass V x := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h1 j i) (hw j).le
  -- Move the site sum outside on both sides of the bondwise estimate.
  have regroup (A : J → J → G → ℝ) : ∑ j, w j * ∑ i, ∑ x, A j i x = ∑ x, ∑ j, w j * ∑ i, A j i x := by
    simp only [mul_sum]; exact sum_comm_cycle
  rw [regroup, regroup] at h2; refine le_trans ?_ (h2.trans_eq ?_)
  · unfold siteEnergy; rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    have h4 := mul_le_mul_of_nonneg_left (site_form_le ε w hw Wr hWr (H x) m hε (hform x)
      (fun j => L.fwd u j x) (fun j => L.bwd u j x) :) (mul_nonneg (sq_nonneg s) (siteMass_pos V x).le)
    refine le_trans (le_of_eq (by ring)) (h4.trans_eq ?_); simp only [hLB, mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  · simp only [← mul_div_assoc, ← sum_div, ← mul_assoc, ← mul_sum, ← sum_mul]
theorem fwd_mul_diff (u g : G → ℝ) (j : J) (k : G) : L.fwd u j k * L.diff g j k = L.fwd u j k * L.fwd g j k := by
  unfold fwd
  rcases L.mark_cases j k with h | h <;> simp [h]
theorem edgeForm_self_nonneg (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u : G → ℝ) : 0 ≤ L.edgeForm V w u u := by
  refine sum_nonneg fun j _ => mul_nonneg (hw j) (sum_nonneg fun k _ => ?_)
  rw [mul_assoc]; exact mul_nonneg ((L.edgeWeight_pos V j k).le) (mul_self_nonneg _)
theorem edgeForm_le_siteEnergy (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u : G → ℝ) : L.edgeForm V w u u ≤ L.siteEnergy V w u := by
  have h1 (j) : ∑ k, L.edgeWeight V j k * L.fwd u j k * L.fwd u j k
      ≤ ∑ x, siteMass V x * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) / 2 := by
    rw [← sum_div]; simp only [mul_add, sum_add_distrib, L.sum_bwd_sq u j (siteMass V)]
    rw [← sum_add_distrib, sum_div]; refine sum_le_sum fun k _ => ?_
    rw [mul_assoc, ← sq, ← add_mul, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (L.edgeWeight_le V j k) (sq_nonneg _)
  have h2 : L.siteEnergy V w u = ∑ j, w j * ∑ x, siteMass V x * (L.fwd u j x ^ 2 + L.bwd u j x ^ 2) / 2 := by
    simp only [siteEnergy, mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
  exact h2.symm ▸ sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 j) (hw j)
theorem edgeForm_sq_le (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (u g : G → ℝ) :
    L.edgeForm V w u g ^ 2 ≤ L.edgeForm V w u u * L.edgeForm V w g g := by
  have pos (v : G → ℝ) (j k) : 0 ≤ w j * (L.edgeWeight V j k * L.fwd v j k * L.fwd v j k) := by
    rw [mul_assoc (L.edgeWeight V j k)]
    exact mul_nonneg (hw _) (mul_nonneg (L.edgeWeight_pos V _ _).le (mul_self_nonneg _))
  have distribute (j) (v : G → ℝ) := mul_sum univ v (w j)
  simp only [edgeForm, distribute, ← Finset.sum_product']
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul (univ ×ˢ univ : Finset (J × G))
    (fun p _ => pos u p.1 p.2) (fun p _ => pos g p.1 p.2) fun p _ => ?_
  exact le_of_eq (by ring)
theorem edgeForm_eq_flux (w : J → ℝ) (u g : G → ℝ) (c : ℝ) :
    L.edgeForm V w u g = ∑ k, (∑ j, w j * L.flux V u j k) * (g k - c) := by
  unfold edgeForm
  conv_rhs =>
    simp only [sum_mul, mul_assoc]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_; rw [← mul_sum, L.sum_flux_mul V u (fun x => g x - c) j]
  congr 1; refine sum_congr rfl fun k _ => ?_
  have h : L.diff (fun x => g x - c) j k = L.diff g j k := sub_sub_sub_cancel_right _ _ _
  rw [h, mul_assoc, mul_assoc, L.fwd_mul_diff]
variable {L V H s ε}
theorem energy_contraction (hs : 0 < s) (hc : L.PlaquetteHessBound V H s ε) (hl : L.LineHessBound V H s ε) (w : J → ℝ)
    (hw : ∀ j, 0 < w j) (Wr : ℝ) (hWr : ∀ i j, w j ≤ Wr * w i) (m : ℝ) (hε : 0 ≤ ε) (hform : ∀ x, ∀ ξ : J → ℝ,
    m * ∑ j, w j * ξ j ^ 2 ≤ ∑ j, ∑ i, w j * H x j i * ξ j * ξ i) (hm : 0 < m - ε * ((Fintype.card J : ℝ) * (1 + Wr)))
    (u g : G → ℝ) (cst : ℝ) (hsol : ∀ x, ∑ i, L.flux V u i x = s ^ 2 * siteMass V x * (g x - cst)) :
    (m - ε * ((Fintype.card J : ℝ) * (1 + Wr))) ^ 2 * L.edgeForm V w u u ≤ L.edgeForm V w g g := by
  set mh := m - ε * ((Fintype.card J : ℝ) * (1 + Wr)) with hmh
  have hw0 (j) : 0 ≤ w j := (hw j).le
  have hB := L.discrete_bochner V H s ε hc hl w hw Wr hWr m hε hform u
  have e1 : ∑ x, (∑ j, w j * L.flux V u j x) * (∑ i, L.flux V u i x) / siteMass V x
      = s ^ 2 * L.edgeForm V w u g := by
    rw [L.edgeForm_eq_flux V w u g cst, mul_sum]
    refine sum_congr rfl fun x _ => ?_; rw [hsol x]
    have hp := (siteMass_pos V x).ne'; field_simp
  rw [e1] at hB
  have h2 : mh * L.siteEnergy V w u ≤ L.edgeForm V w u g := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs); rwa [← mul_assoc]
  have hE := L.edgeForm_self_nonneg V w hw0 u; rcases hE.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact L.edgeForm_self_nonneg V w hw0 g
  have hlow := (mul_le_mul_of_nonneg_left (L.edgeForm_le_siteEnergy V w hw0 u) hm.le).trans h2
  have hsq := (pow_le_pow_left₀ (mul_nonneg hm.le hE) hlow 2).trans (L.edgeForm_sq_le V w hw0 u g)
  exact le_of_mul_le_mul_left (le_of_eq_of_le (b := (mh * L.edgeForm V w u u) ^ 2) (by ring) hsq) h0
variable (L V)
theorem flux_add (u v : G → ℝ) (j : J) (k : G) : L.flux V (u + v) j k = L.flux V u j k + L.flux V v j k := by
  simp only [flux, bwd, fwd, diff, Pi.add_apply]; ring
theorem flux_smul (c : ℝ) (u : G → ℝ) (j : J) (k : G) : L.flux V (c • u) j k = c * L.flux V u j k := by
  simp only [flux, bwd, fwd, diff, Pi.smul_apply, smul_eq_mul]; ring
def fluxPlusSum : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun u x := ∑ i, L.flux V u i x + ∑ y, u y
  map_add' u v := funext fun x => by simp only [L.flux_add V, sum_add_distrib, Pi.add_apply]; ring
  map_smul' c u := funext fun x => by
    simp only [L.flux_smul V, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
theorem sum_flux (u : G → ℝ) (j : J) : ∑ k, L.flux V u j k = 0 := by
  simpa [diff] using L.sum_flux_mul V u (fun _ => 1) j
theorem exists_flux_solution (hconn : ∀ u : G → ℝ, (∀ j k, L.mark j k = 1 → L.diff u j k = 0) → ∀ k k', u k = u k')
    (r : G → ℝ) (hr : ∑ x, r x = 0) : ∃ u : G → ℝ, ∀ x, ∑ i, L.flux V u i x = r x := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have mean_zero (u : G → ℝ) (h : ∑ x, L.fluxPlusSum V u x = 0) : ∑ y, u y = 0 := by
    change ∑ x, (∑ i, L.flux V u i x + ∑ y, u y) = 0 at h
    rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul] at h; simpa [L.sum_flux V, hcard] using h
  have hinj : Function.Injective (L.fluxPlusSum V) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro u hu
    have hsum := mean_zero u (by simp [hu])
    have h0 (x) : ∑ i, L.flux V u i x = 0 := by
      have hz : ∑ i, L.flux V u i x + ∑ y, u y = 0 := congrFun hu x; rwa [hsum, add_zero] at hz
    have hzero : ∑ i, ∑ k, L.edgeWeight V i k * (L.fwd u i k * L.fwd u i k) = 0 := by
      have h := L.edgeForm_eq_flux V (fun _ => 1) u u 0
      simpa only [edgeForm, one_mul, h0, zero_mul, sum_const_zero, mul_assoc] using h
    have hpos (i k) := mul_nonneg (L.edgeWeight_pos V i k).le (mul_self_nonneg (L.fwd u i k))
    have hconst := hconn u fun j k hjk => by
      have hj := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun k _ => hpos i k)).mp hzero j (mem_univ j)
      have hk := (sum_eq_zero_iff_of_nonneg (fun k _ => hpos j k)).mp hj k (mem_univ k)
      simpa [fwd, hjk, (L.edgeWeight_pos V j k).ne'] using hk
    funext k
    rw [show (∑ y, u y) = ∑ _y : G, u k from sum_congr rfl fun y _ => hconst y k,
      sum_const, card_univ, nsmul_eq_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hcard
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj r; refine ⟨u, fun x => ?_⟩
  have hx : ∑ i, L.flux V u i x + ∑ y, u y = r x := congrFun hu x
  rwa [mean_zero u (by rwa [hu]), add_zero] at hx
end EdgeGrid
namespace EdgeGrid
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (L : EdgeGrid G J) (V : G → ℝ)
def bondEnergy (β : J → ι) (f : G → ℝ) (b : ι) : ℝ := L.edgeForm V (fun j => if β j = b then 1 else 0) f f
theorem bondEnergy_nonneg (β : J → ι) (f : G → ℝ) (b : ι) : 0 ≤ L.bondEnergy V β f b :=
  L.edgeForm_self_nonneg V _ (fun j => by split_ifs <;> norm_num) f
theorem edgeForm_fiber (β : J → ι) (w : ι → ℝ) (f g : G → ℝ) : L.edgeForm V (fun j => w (β j)) f g
      = ∑ b, w b * L.edgeForm V (fun j => if β j = b then 1 else 0) f g := by
  unfold edgeForm; symm
  simp only [show ∀ b (A : J → ℝ), w b * ∑ j, A j = ∑ j, w b * A j from fun _ _ => mul_sum _ _ _]
  rw [sum_comm]; simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
variable {L V}
variable {H : G → J → J → ℝ} {s ε : ℝ}
theorem discrete_covariance (hs : 0 < s) (hc : L.PlaquetteHessBound V H s ε) (hl : L.LineHessBound V H s ε)
    (β : J → ι) (Dk : ι → ι → ℝ) (hD0 : ∀ b b', 0 < Dk b b') (hD1 : ∀ b, Dk b b = 1) (Wr m : ℝ) (hε : 0 ≤ ε)
    (hWr : ∀ b i j, Dk b (β j) ^ 2 ≤ Wr * Dk b (β i) ^ 2)
    (hform : ∀ b x, ∀ ξ : J → ℝ, m * ∑ j, Dk b (β j) ^ 2 * ξ j ^ 2
      ≤ ∑ j, ∑ i, Dk b (β j) ^ 2 * H x j i * ξ j * ξ i)
    (hm : 0 < m - ε * ((Fintype.card J : ℝ) * (1 + Wr)))
    (hconn : ∀ u : G → ℝ, (∀ j k, L.mark j k = 1 → L.diff u j k = 0) → ∀ k k', u k = u k') (f g : G → ℝ) :
    s ^ 2 * |∑ x, siteMass V x * f x * (g x - (∑ y, siteMass V y * g y) / ∑ y, siteMass V y)|
      ≤ (m - ε * ((Fintype.card J : ℝ) * (1 + Wr)))⁻¹ *
        ∑ b, ∑ b', Real.sqrt (L.bondEnergy V β f b) * Dk b b' * Real.sqrt (L.bondEnergy V β g b') := by
  set mh := m - ε * ((Fintype.card J : ℝ) * (1 + Wr)) with hmh
  set Z := ∑ y, siteMass V y with hZ
  have hZpos : 0 < Z := sum_pos (fun y _ => siteMass_pos V y) ⟨0, mem_univ _⟩
  set c := (∑ y, siteMass V y * g y) / Z with hcdef
  have hr : ∑ x, s ^ 2 * siteMass V x * (g x - c) = 0 := by
    simp only [mul_assoc, ← mul_sum]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← hZ, hcdef, mul_div_cancel₀ _ hZpos.ne', sub_self, mul_zero]
  obtain ⟨u, hu⟩ := L.exists_flux_solution V hconn _ hr
  have key : s ^ 2 * ∑ x, siteMass V x * f x * (g x - c) = ∑ b, L.edgeForm V (fun j => if β j = b then 1 else 0) u f := by
    have h := L.edgeForm_eq_flux V (fun _ => 1) u f 0; rw [L.edgeForm_fiber V β (fun _ => 1) u f] at h
    simp only [one_mul, sub_zero, hu] at h; rw [h, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [← abs_of_pos (sq_pos_of_pos hs), ← abs_mul, key]
  have hb (b) : |L.edgeForm V (fun j => if β j = b then 1 else 0) u f|
      ≤ mh⁻¹ * ∑ b', Real.sqrt (L.bondEnergy V β f b) * Dk b b' * Real.sqrt (L.bondEnergy V β g b') := by
    have h0 : ∀ j, (0 : ℝ) ≤ if β j = b then 1 else 0 := fun j => by split_ifs <;> norm_num
    have h2 : |L.edgeForm V (fun j => if β j = b then 1 else 0) u f|
        ≤ Real.sqrt (L.bondEnergy V β u b) * Real.sqrt (L.bondEnergy V β f b) := by
      rw [← Real.sqrt_mul (L.bondEnergy_nonneg V β u b)]; exact Real.abs_le_sqrt (L.edgeForm_sq_le V _ h0 u f)
    set a : ι → ℝ := fun b' => Dk b b' * Real.sqrt (L.bondEnergy V β g b') with ha
    have ha0 (b') : 0 ≤ a b' := mul_nonneg (hD0 b b').le (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (L.bondEnergy V β u b) ≤ mh⁻¹ * ∑ b', a b' := by
      have w0 (j) : 0 < Dk b (β j) ^ 2 := sq_pos_of_pos (hD0 b (β j))
      have h4 := energy_contraction hs hc hl (fun j => Dk b (β j) ^ 2) w0 Wr (hWr b) m hε (hform b) hm u g c hu
      have h5 : L.bondEnergy V β u b ≤ L.edgeForm V (fun j => Dk b (β j) ^ 2) u u := by
        rw [L.edgeForm_fiber V β (fun b' => Dk b b' ^ 2)]
        refine le_trans ?_ (single_le_sum (f := fun b' => Dk b b' ^ 2 * L.bondEnergy V β u b')
          (fun b' _ => mul_nonneg (sq_nonneg _) (L.bondEnergy_nonneg V β u b')) (mem_univ b))
        simp only [hD1, one_pow, one_mul, le_refl]
      have h6 : L.edgeForm V (fun j => Dk b (β j) ^ 2) g g = ∑ b', a b' ^ 2 := by
        rw [L.edgeForm_fiber V β (fun b' => Dk b b' ^ 2)]; refine sum_congr rfl fun b' _ => ?_
        simp only [ha, mul_pow]; rw [Real.sq_sqrt (L.bondEnergy_nonneg V β g b')]; rfl
      refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr hm.le) (sum_nonneg fun b' _ => ha0 b'), ?_⟩
      rw [mul_pow, inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hm _), mul_comm]
      exact (mul_le_mul_of_nonneg_left h5 (sq_nonneg mh)).trans
        (h4.trans (h6.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg fun b' _ => ha0 b')))
    refine h2.trans ((mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [mul_assoc, sum_mul]; congr 1
    exact sum_congr rfl fun b' _ => by simp only [ha]; ring
  rw [mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => hb b)
end EdgeGrid
end Discrete

open Set
section Estimates
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
def secondDeriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Φ : X → Y) (η u v : X) : Y := fderiv ℝ (fun ζ => fderiv ℝ Φ ζ u) η v
theorem differentiableAt_fderiv_apply_of_contDiffAt {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : X → Y} {p : X} (h : ContDiffAt ℝ 2 Φ p) (a : X) : DifferentiableAt ℝ (fun ζ => fderiv ℝ Φ ζ a) p := by
  exact ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
theorem increment_eq {f f' : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hd : ∀ t, HasDerivAt f (f' t) t) : ∃ t ∈ Icc 0 s, f s - f 0 = s * f' t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f f' hs
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [sub_zero, eq_div_iff hs.ne', mul_comm] at he; exact ⟨t, Ioo_subset_Icc_self ht, he.symm⟩
theorem mixed_difference_eq (Φ : X → ℝ) (y a b : X) {s : ℝ} (hs : 0 < s) (hΦ : ContDiff ℝ 2 Φ) :
    ∃ t ∈ Icc 0 s, ∃ t' ∈ Icc 0 s, Φ (y + s • a + s • b) + Φ y - Φ (y + s • a) - Φ (y + s • b)
        = s ^ 2 * secondDeriv Φ (y + t • a + t' • b) a b := by
  have hd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  obtain ⟨c, hc, he⟩ := increment_eq (f := fun t => Φ (y + s • b + t • a) - Φ (y + t • a))
    (f' := fun t => fderiv ℝ Φ (y + s • b + t • a) a - fderiv ℝ Φ (y + t • a) a)
    hs fun t => (LineCalculus.hasDerivAt_comp_affineLine (hd _)).sub (LineCalculus.hasDerivAt_comp_affineLine (hd _))
  obtain ⟨c', hc', he'⟩ := increment_eq (f := fun t => fderiv ℝ Φ (y + c • a + t • b) a)
    (f' := fun t => secondDeriv Φ (y + c • a + t • b) a b)
    hs fun t => LineCalculus.hasDerivAt_comp_affineLine (differentiableAt_fderiv_apply_of_contDiffAt hΦ.contDiffAt a)
  refine ⟨c, hc, c', hc', ?_⟩
  have comm (t : ℝ) : y + s • b + t • a = y + t • a + s • b := by abel
  simp only [zero_smul, add_zero, comm] at he he'; linear_combination he + s * he'
/-- Divide the weight difference by the mixed potential difference, retaining
the continuous value of the divided difference at zero. -/
private theorem plaquette_weight_eq {v00 v10 v01 v11 H s : ℝ} (vz : ℝ) (h : v11 + v00 - v10 - v01 = s ^ 2 * H) :
    (Real.exp (-(v10 + v01) / 2) - Real.exp (-(v00 + v11) / 2)) / 2 =
      s ^ 2 / 4 * Real.exp (-vz) * (Real.exp (vz - (v00 + v11) / 2) * dslope Real.exp 0 (s ^ 2 / 2 * H) * H) := by
  have hd := sub_smul_dslope Real.exp 0 (s ^ 2 / 2 * H); rw [sub_zero, smul_eq_mul, Real.exp_zero] at hd
  have e : Real.exp (-(v00 + v11) / 2) = Real.exp (-vz) * Real.exp (vz - (v00 + v11) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [show -(v10 + v01) / 2 = -(v00 + v11) / 2 + s ^ 2 / 2 * H by linarith only [h],
    Real.exp_add, e, sub_eq_iff_eq_add.mp hd.symm]
  ring
theorem continuous_secondDeriv {Φ : X → ℝ} (hΦ : ContDiff ℝ 2 Φ) (u v : X) :
    Continuous fun η => secondDeriv Φ η u v := by
  have hd : ContDiff ℝ 1 (fun ζ => fderiv ℝ Φ ζ u) := (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact (hd.continuous_fderiv (by norm_num)).clm_apply continuous_const
/-- A continuous error that vanishes at zero displacement is small uniformly
over a compact set of base points, even if the displaced point leaves it. -/
private theorem uniform_error {E V : Type} [NormedAddCommGroup E] [NormedAddCommGroup V]
    {B : Set X} (hB : IsCompact B) (A : X × E → V) (hc : Continuous A) (h0 : ∀ x, A (x, 0) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ B, ∀ u : E, ‖u‖ < η → ‖A (x, u)‖ < δ := by
  obtain ⟨η, hη, hu⟩ := Metric.mem_uniformity_dist.mp
    ((hB.prod (isCompact_singleton (x := (0 : E)))).uniformContinuousAt_of_continuousAt A
      (fun _ _ => hc.continuousAt) (Metric.dist_mem_uniformity hδ))
  refine ⟨η, hη, fun x hx u h => ?_⟩
  have hd : dist (x, (0 : E)) (x, u) < η := by simp [Prod.dist_eq, max_lt_iff, hη, h]
  simpa [h0] using (hu hd ⟨hx, rfl⟩)
variable {J : Type} [Fintype J] [DecidableEq J]
open Filter
open scoped Topology
theorem hessian_grid_bounds {Φ : X → ℝ} (hΦ : ContDiff ℝ 2 Φ) (d : J → X) {B : Set X} (hBc : IsCompact B)
    {δ : ℝ} (hδ : 0 < δ) : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s < s₀ → ∀ (G : Type) [AddCommGroup G] [Fintype G]
    (L : EdgeGrid G J) (x : G → X), (∀ k, x k ∈ B) → (∀ j k, L.mark j k = 1 → x (k + L.dir j) = x k + s • d j) →
    L.PlaquetteHessBound (fun k => Φ (x k)) (fun k i j => secondDeriv Φ (x k) (d i) (d j)) s δ ∧
    L.LineHessBound (fun k => Φ (x k)) (fun k i j => secondDeriv Φ (x k) (d i) (d j)) s δ := by
  set F : X → J → J → ℝ := fun ζ i j => secondDeriv Φ ζ (d i) (d j) with hF
  have hFc : Continuous F := continuous_pi fun i => continuous_pi fun j => continuous_secondDeriv hΦ _ _
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn hFc.continuousOn
  -- Parametrize by the mesh, the two mean-value offsets and the corner offsets.
  let G : X × ℝ × ℝ × ℝ × ℝ × ℝ → J → J → ℝ := fun p i j =>
    let y := p.1 + p.2.2.1 • d i + p.2.2.2.1 • d j
    let z := p.1 + p.2.2.2.2.1 • d i + p.2.2.2.2.2 • d j
    let w := p.1 + p.2.1 • d i + p.2.1 • d j
    Real.exp (Φ z - (Φ p.1 + Φ w) / 2) * dslope Real.exp 0 (p.2.1 ^ 2 / 2 * F y i j) * F y i j - F z i j
  have hGc : Continuous G := by
    have hd : Continuous (dslope Real.exp 0) := continuousOn_univ.mp
      ((continuousOn_dslope univ_mem).mpr ⟨Real.continuous_exp.continuousOn, Real.differentiableAt_exp⟩)
    refine continuous_pi fun i => continuous_pi fun j => ?_; have hc := hΦ.continuous
    have hFij : Continuous fun y => F y i j := continuous_secondDeriv hΦ _ _; dsimp only [G]
    refine Continuous.sub (Continuous.mul (Continuous.mul ?_ (hd.comp ?_)) (hFij.comp ?_)) (hFij.comp ?_)
    · fun_prop
    · exact ((continuous_snd.fst.pow 2).div_const _).mul (hFij.comp (by fun_prop))
    · fun_prop
    · fun_prop
  have hdiag (y : X) : G (y, 0) = 0 := by
    funext i j
    simp only [G, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero, show Φ y - (Φ y + Φ y) / 2 = 0 by ring]
    simp [dslope_same, Real.deriv_exp]
  obtain ⟨η₀, hη₀, hU⟩ := uniform_error hBc G hGc hdiag hδ
  have hb : ∀ᶠ s : ℝ in 𝓝 0, s ^ 2 * C < 1 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by norm_num)
  obtain ⟨r, hr, hnear⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨min r η₀, by positivity, fun s hs hs' K _ _ L x hxB hstep => ?_⟩
  have hsize : s ^ 2 * C < 1 := hnear (by simpa [Real.dist_eq, abs_of_pos hs] using (lt_min_iff.mp hs').1)
  have hη := (lt_min_iff.mp hs').2; have hzero : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  have hlast : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have hcorner (i) (j) (k) (hi : L.mark i k = 1) (hj : L.mark j k = 1) (hnext : L.mark j (k + L.dir i) = 1) (c₁ c₂ : ℝ)
      (hc₁ : c₁ ∈ Icc 0 s) (hc₂ : c₂ ∈ Icc 0 s) (z) (hz : x z = x k + c₁ • d i + c₂ • d j) :
      |L.plaqHalfDiff (fun k => Φ (x k)) i j k - s ^ 2 / 4 * EdgeGrid.siteMass (fun k => Φ (x k)) z * secondDeriv Φ (x z) (d i) (d j)|
        ≤ s ^ 2 / 4 * EdgeGrid.siteMass (fun k => Φ (x k)) z * δ := by
    have e10 : x (k + L.dir i) = x k + s • d i := hstep i k hi
    have e01 : x (k + L.dir j) = x k + s • d j := hstep j k hj
    have e11 : x (k + L.dir i + L.dir j) = x k + s • d i + s • d j := by rw [hstep j (k + L.dir i) hnext, e10]
    obtain ⟨t, ht, t', ht', he⟩ := mixed_difference_eq Φ (x k) (d i) (d j) hs hΦ
    have small (v : ℝ) (hv : v ∈ Icc 0 s) : ‖v‖ < η₀ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2.trans_lt hη
    have hp : ‖(s, t, t', c₁, c₂)‖ < η₀ := by
      simp only [Prod.norm_def, max_lt_iff]
      exact ⟨small s hlast, small t ht, small t' ht', small c₁ hc₁, small c₂ hc₂⟩
    let p := (x k, s, t, t', c₁, c₂)
    have hentry := ((norm_le_pi_norm (G p i) j).trans (norm_le_pi_norm (G p) i)).trans_lt (hU _ (hxB k) _ hp)
    rw [Real.norm_eq_abs] at hentry
    rw [← e11, ← e10, ← e01] at he
    unfold EdgeGrid.plaqHalfDiff EdgeGrid.plaqWeightA EdgeGrid.plaqWeightB EdgeGrid.siteMass
    rw [plaquette_weight_eq (Φ (x z)) he, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 4 * Real.exp (-Φ (x z)))]
    dsimp only
    rw [hz, e11]; exact mul_le_mul_of_nonneg_left hentry.le (by positivity)
  refine ⟨?_, @fun j z => ?_⟩
  · intro i j hij k hi hj z hz
    have hnext : L.mark j (k + L.dir i) = 1 := by rw [L.mark_add_dir j i k hij.symm]; exact hj
    rcases hz with rfl | rfl | rfl | rfl
    · exact hcorner i j z hi hj hnext 0 0 hzero hzero z (by simp)
    · exact hcorner i j k hi hj hnext s 0 hlast hzero _ (by simp [hstep i k hi])
    · exact hcorner i j k hi hj hnext 0 s hzero hlast _ (by simp [hstep j k hj])
    · refine hcorner i j k hi hj hnext s s hlast hlast _ ?_; rw [hstep j (k + L.dir i) hnext, hstep i k hi]
  · refine ⟨?_, fun h1 h2 => ?_⟩
    · have hbound := (norm_le_pi_norm (F (x z) j) j).trans ((norm_le_pi_norm (F (x z)) j).trans (hC _ (hxB z)))
      rw [Real.norm_eq_abs] at hbound
      have he : secondDeriv Φ (x z) (d j) (d j) - δ ≤ C := (sub_le_self _ hδ.le).trans ((le_abs_self _).trans hbound)
      linarith only [hsize, mul_le_mul_of_nonneg_left he (sq_nonneg s)]
    · -- The repeated-direction plaquette centered at z gives the line estimate.
      have hdiag := hcorner j j (z - L.dir j) h2 h2 (by simpa using h1)
        s 0 hlast hzero z (by simpa using (hstep j (z - L.dir j) h2))
      simp only [EdgeGrid.plaqHalfDiff, EdgeGrid.plaqWeightA, EdgeGrid.plaqWeightB,
        EdgeGrid.siteMass, sub_add_cancel] at hdiag
      rw [show -(Φ (x z) + Φ (x z)) / 2 = -Φ (x z) by ring,
          add_comm (Φ (x (z - L.dir j))) (Φ (x (z + L.dir j)))] at hdiag
      unfold EdgeGrid.diagWeight EdgeGrid.siteMass; linarith only [(abs_le.mp hdiag).1]
end Estimates

section
open MeasureTheory Filter Topology
section
variable {J : Type} [Fintype J] [DecidableEq J]
def boxEdgeGrid (J : Type) [DecidableEq J] (n : ℕ) : EdgeGrid (J → ZMod n) J where
  dir j := Pi.single j 1
  mark j k := if k j = -1 then 0 else 1
  mark_cases j k := by
    by_cases h : k j = -1 <;> simp [h]
  mark_add_dir i j k h := by simp [Pi.single_eq_of_ne h]
theorem boxEdgeGrid_mark_eq_one {n : ℕ} {j : J} {k : J → ZMod n} : (boxEdgeGrid J n).mark j k = 1 ↔ k j ≠ -1 := by
  simp only [boxEdgeGrid]
  by_cases h : k j = -1 <;> simp [h]
theorem zmod_val_add_one_of_ne {n : ℕ} [NeZero n] {a : ZMod n} (h : a ≠ -1) : (a + 1).val = a.val + 1 := by
  have e : ((a.val + 1 : ℕ) : ZMod n) = a + 1 := by simp
  rw [← e]; refine ZMod.val_cast_of_lt (lt_of_le_of_ne (ZMod.val_lt a) fun he => ?_)
  rw [he, ZMod.natCast_self] at e; exact h (eq_neg_of_add_eq_zero_left e.symm)
theorem boxEdgeGrid_connected {n : ℕ} [NeZero n] (u : (J → ZMod n) → ℝ) (hu : ∀ j k,
    (boxEdgeGrid J n).mark j k = 1 → (boxEdgeGrid J n).diff u j k = 0) (k k' : J → ZMod n) : u k = u k' := by
  have walk (j) (p : J → ZMod n) (hp : p j = 0) (t : ℕ) (ht : t < n) : u (p + Pi.single j (t : ZMod n)) = u p := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hne : (p + (Pi.single j (t : ZMod n) : J → ZMod n)) j ≠ -1 := by
        simp only [Pi.add_apply, hp, Pi.single_eq_same, zero_add]
        intro he; have hz : ((t + 1 : ℕ) : ZMod n) = 0 := by simp [he]
        rw [ZMod.natCast_eq_zero_iff] at hz; exact (not_le.mpr ht) (Nat.le_of_dvd (Nat.succ_pos t) hz)
      have hstep := sub_eq_zero.mp (hu j _ (boxEdgeGrid_mark_eq_one.mpr hne))
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc]; exact hstep.trans (ih (by omega))
  have hzero (p : J → ZMod n) : u p = u 0 := by
    have hs (S : Finset J) : u (∑ j ∈ S, Pi.single j (p j)) = u 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, add_comm, ← ih]
        have hz : (∑ j ∈ S, (Pi.single j (p j) : J → ZMod n)) a = 0 := by
          rw [Finset.sum_apply, Finset.sum_pi_single, if_neg ha]
        simpa using walk a _ hz (p a).val (ZMod.val_lt _)
    simpa only [Finset.univ_sum_single] using hs Finset.univ
  rw [hzero k, hzero k']
def cellSide (R : ℝ) (n : ℕ) : ℝ := 2 * R / n
def cellCorner (R : ℝ) (n : ℕ) (k : J → ZMod n) (j : J) : ℝ := -R + ((k j).val : ℝ) * cellSide R n
def cellCentreAt (R : ℝ) (n : ℕ) (k : J → ZMod n) (j : J) : ℝ := cellCorner R n k j + cellSide R n / 2
theorem cellCentreAt_step {R : ℝ} {n : ℕ} [NeZero n] {j : J} {k : J → ZMod n} (h : (boxEdgeGrid J n).mark j k = 1) :
    cellCentreAt R n (k + (boxEdgeGrid J n).dir j) = cellCentreAt R n k + cellSide R n • Pi.single j 1 := by
  funext i; rcases (open Classical in Decidable.em (i = j)) with rfl | hi
  · simp only [cellCentreAt, cellCorner, boxEdgeGrid, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    rw [zmod_val_add_one_of_ne (boxEdgeGrid_mark_eq_one.mp h)]; push_cast; ring
  · simp [cellCentreAt, cellCorner, boxEdgeGrid, Pi.single_eq_of_ne hi]
def halfOpenBox (J : Type) (R : ℝ) : Set (J → ℝ) := Set.pi univ fun _ => Ioc (-R) R
def gridCell (R : ℝ) (n : ℕ) (k : J → ZMod n) : Set (J → ℝ) :=
  Set.pi univ fun j => Ioc (cellCorner R n k j) (cellCorner R n k j + cellSide R n)
theorem cellSide_pos {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) : 0 < cellSide R n := by unfold cellSide; positivity
theorem natCast_mul_cellSide {R : ℝ} {n : ℕ} (hn : 0 < n) : (n : ℝ) * cellSide R n = 2 * R := by
  exact mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)
theorem gridCell_disjoint {R : ℝ} (hR : 0 < R) {n : ℕ} [NeZero n] {k k' : J → ZMod n} (h : k ≠ k') :
    Disjoint (gridCell R n k) (gridCell R n k') := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h; refine Set.disjoint_pi.mpr ⟨j, mem_univ j, ?_⟩
  have gap {p q : J → ZMod n} (h : (p j).val < (q j).val) : cellCorner R n p j + cellSide R n ≤ cellCorner R n q j := by
    have : ((p j).val : ℝ) + 1 ≤ (q j).val := by exact_mod_cast h
    unfold cellCorner; linarith [mul_le_mul_of_nonneg_right this (cellSide_pos hR (NeZero.pos n)).le]
  have hv : (k j).val ≠ (k' j).val := fun e => hj (ZMod.val_injective n e)
  rcases Nat.lt_or_gt_of_ne hv with hl | hl
  · exact Ioc_disjoint_Ioc_of_le (gap hl)
  · exact (Ioc_disjoint_Ioc_of_le (gap hl)).symm
theorem iUnion_gridCell {R : ℝ} (hR : 0 < R) {n : ℕ} [NeZero n] :
    ⋃ k : J → ZMod n, gridCell R n k = halfOpenBox J R := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := cellSide_pos hR hn
  have hmul := natCast_mul_cellSide (R := R) hn
  ext y; simp only [mem_iUnion]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨k, hk⟩ j _; have h1 := hk j (mem_univ j); simp only [cellCorner] at h1
    have hv : ((k j).val : ℝ) + 1 ≤ n := by exact_mod_cast ZMod.val_lt (k j)
    constructor
    · nlinarith [h1.1]
    · nlinarith [h1.2]
  · have key (j) : ∃ t : ZMod n, y j ∈ Ioc (-R + (t.val : ℝ) * cellSide R n)
        (-R + (t.val : ℝ) * cellSide R n + cellSide R n) := by
      have hy' : y j ∈ Ioc (-R + (0 : ℕ) * cellSide R n) (-R + n * cellSide R n) := by
        rw [hmul, show -R + 2 * R = R by ring, Nat.cast_zero, zero_mul, add_zero]; exact hy j (mem_univ j)
      obtain ⟨i, hi⟩ := mem_iUnion.mp (Ioc_subset_biUnion_Ioc n (fun l => -R + l * cellSide R n) hy')
      obtain ⟨hi₀, hi'⟩ := mem_iUnion.mp hi
      refine ⟨(i : ZMod n), ?_⟩; rw [ZMod.val_cast_of_lt (Finset.mem_range.mp hi₀)]
      simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] using hi'
    choose t ht using key
    exact ⟨t, fun j _ => ht j⟩
theorem volume_gridCell {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (k : J → ZMod n) :
    volume.real (gridCell R n k) = cellSide R n ^ Fintype.card J := by
  rw [gridCell, measureReal_def, Real.volume_pi_Ioc (a := cellCorner R n k) (b := fun j => cellCorner R n k j + cellSide R n)]
  simp only [add_sub_cancel_left, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (cellSide_pos hR hn).le]
theorem volume_gridCell_lt_top {R : ℝ} {n : ℕ} (k : J → ZMod n) : volume (gridCell R n k) < ⊤ := by
  rw [gridCell, Real.volume_pi_Ioc (a := cellCorner R n k) (b := fun j => cellCorner R n k j + cellSide R n)]
  exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top
def closedCube (J : Type) (R : ℝ) : Set (J → ℝ) := Set.pi univ fun _ => Icc (-R) R
theorem isCompact_closedCube (R : ℝ) : IsCompact (closedCube J R) := isCompact_univ_pi fun _ => isCompact_Icc
theorem halfOpenBox_subset_closedCube (R : ℝ) : halfOpenBox J R ⊆ closedCube J R := fun _ hy j hj =>
  ⟨(hy j hj).1.le, (hy j hj).2⟩
theorem cellCentreAt_mem_closedCube {R : ℝ} (hR : 0 < R) {N : ℕ} [NeZero N] (k : J → ZMod N) : cellCentreAt R N k ∈ closedCube J R := by
  apply halfOpenBox_subset_closedCube R; rw [← iUnion_gridCell (J := J) hR (n := N)]
  refine mem_iUnion.mpr ⟨k, fun j _ => ?_⟩
  have hs := cellSide_pos hR (Nat.pos_of_ne_zero (NeZero.ne N)); unfold cellCentreAt
  constructor <;> linarith
theorem integrableOn_halfOpenBox {F : (J → ℝ) → ℝ} (hF : Continuous F) (R : ℝ) : IntegrableOn F (halfOpenBox J R) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedCube R)).mono_set (halfOpenBox_subset_closedCube R)
theorem exists_nat_cellSide_lt {R c : ℝ} (hR : 0 < R) (hc : 0 < c) : ∃ n₀ : ℕ, ∀ n ≥ n₀, cellSide R (n + 1) < c := by
  have h : Tendsto (fun n : ℕ => cellSide R (n + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
theorem tagged_riemann_sum_tendsto {R : ℝ} (hR : 0 < R) {F : (J → ℝ) → ℝ} (hF : Continuous F)
    (tag : ∀ N : ℕ, (J → ZMod N) → J → ℝ) (ht : ∀ (N : ℕ) [NeZero N] (k : J → ZMod N), tag N k ∈ closedCube J R ∧
      ∀ j, tag N k j ∈ Icc (cellCorner R N k j) (cellCorner R N k j + cellSide R N)) :
    Tendsto (fun n : ℕ => cellSide R (n + 1) ^ Fintype.card J *
        ∑ k : J → ZMod (n + 1), F (tag (n + 1) k)) atTop (𝓝 (∫ y in halfOpenBox J R, F y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set c := Fintype.card J; set ω := ε / (2 * ((2 * R) ^ c + 1)) with hω
  have hωp : 0 < ω := by positivity
  obtain ⟨η, hη, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedCube R).uniformContinuousOn_of_continuous hF.continuousOn) ω hωp
  obtain ⟨n₀, hn₀⟩ := exists_nat_cellSide_lt hR hη; refine ⟨n₀, fun n hn => ?_⟩
  let N := n + 1; have hNp : 0 < N := Nat.succ_pos n
  have hmul := natCast_mul_cellSide (R := R) hNp
  have hsub (k : J → ZMod N) : gridCell R N k ⊆ halfOpenBox J R := by
    rw [← iUnion_gridCell (J := J) hR (n := N)]; exact subset_iUnion _ k
  have hcell (k : J → ZMod N) := (integrableOn_halfOpenBox hF R).mono_set (hsub k)
  have hint : ∫ y in halfOpenBox J R, F y = ∑ k : J → ZMod N, ∫ y in gridCell R N k, F y := by
    rw [← iUnion_gridCell (J := J) hR (n := N)]
    exact integral_iUnion_fintype (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      (fun k k' h => gridCell_disjoint hR h) hcell
  have hone (k : J → ZMod N) : |(∫ y in gridCell R N k, F y) - cellSide R N ^ c * F (tag N k)|
      ≤ ω * cellSide R N ^ c := by
    have hv := volume_gridCell (J := J) hR hNp k
    have hc : IntegrableOn (fun _ => F (tag N k)) (gridCell R N k) := integrableOn_const (volume_gridCell_lt_top k).ne
    rw [← hv, ← smul_eq_mul, ← setIntegral_const, ← integral_sub (hcell k) hc, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (volume_gridCell_lt_top k) fun y hy => ?_
    have hyK := halfOpenBox_subset_closedCube R (hsub k hy)
    suffices hd : dist y (tag N k) < η by simpa [dist_eq_norm] using (hU y hyK _ (ht N k).1 hd).le
    rw [dist_pi_lt_iff hη]; intro j; have h1 := hy j (mem_univ j)
    rw [Real.dist_eq]; have h2 := (ht N k).2 j
    refine lt_of_le_of_lt (abs_le.mpr ⟨?_, ?_⟩) (hn₀ n hn) <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [Real.dist_eq, hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcard : (∑ _k : J → ZMod N, ω * cellSide R N ^ c) = ω * (2 * R) ^ c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, ← hmul, mul_pow]
    push_cast; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun k _ =>
    (abs_sub_comm _ _).trans_le (hone k)).trans_lt ?_)
  rw [hcard, hω, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [show 0 < (2 * R) ^ c by positivity]
theorem riemann_sum_tendsto {R : ℝ} (hR : 0 < R) {F : (J → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => cellSide R (n + 1) ^ Fintype.card J *
        ∑ k : J → ZMod (n + 1), F (cellCentreAt R (n + 1) k)) atTop (𝓝 (∫ y in halfOpenBox J R, F y)) := by
  refine tagged_riemann_sum_tendsto hR hF (cellCentreAt R) ?_
  refine @fun N _ k => ⟨cellCentreAt_mem_closedCube hR k, fun j => ?_⟩
  have hs := cellSide_pos hR (NeZero.pos N); unfold cellCentreAt
  constructor <;> linarith
end
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {J : Type} [Fintype J] [DecidableEq J]
theorem edge_difference_sq_le {f : X → ℝ} (hf : ContDiff ℝ 1 f) (d : J → X) {B : Set X}
    (hBc : IsCompact B) {δ₁ : ℝ} (hδ : 0 < δ₁) : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 < s → s < s₁ → ∀ j, ∀ y ∈ B,
      (f (y + s • d j) - f y) ^ 2 ≤ s ^ 2 * ((fderiv ℝ f y (d j)) ^ 2 + δ₁) ∧
      (f (y + s • d j) - f y) ^ 2 ≤ s ^ 2 * ((fderiv ℝ f (y + s • d j) (d j)) ^ 2 + δ₁) := by
  set F : X → J → ℝ := fun ζ j => (fderiv ℝ f ζ (d j)) ^ 2 with hF
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  let A : X × ℝ × ℝ → J → ℝ := fun p j => F (p.1 + p.2.1 • d j) j - F (p.1 + p.2.2 • d j) j
  have hA : Continuous A := continuous_pi fun j => by
    have hFj : Continuous fun y => F y j := (hfd.clm_apply continuous_const).pow 2
    exact (hFj.comp (by fun_prop)).sub (hFj.comp (by fun_prop))
  obtain ⟨η, hη, hU⟩ := uniform_error hBc A hA (fun y => by funext j; simp [A]) hδ
  refine ⟨η, hη, fun s hs hs₁ j y hy => ?_⟩
  obtain ⟨t, ht, e2⟩ := increment_eq (f := fun t => f (y + t • d j))
    (f' := fun t => fderiv ℝ f (y + t • d j) (d j)) hs
    fun t => LineCalculus.hasDerivAt_comp_affineLine (hf.differentiable (by norm_num) _)
  simp only [zero_smul, add_zero] at e2
  have near (c : ℝ) (hc : c ∈ Icc 0 s) : (f (y + s • d j) - f y) ^ 2 ≤ s ^ 2 * (F (y + c • d j) j + δ₁) := by
    have hn : ‖(t, c)‖ < η := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg hc.1]
      exact max_lt (ht.2.trans_lt hs₁) (hc.2.trans_lt hs₁)
    have h := (norm_le_pi_norm (A (y, t, c)) j).trans_lt (hU y hy _ hn); rw [Real.norm_eq_abs] at h
    rw [e2, mul_pow]; change |F (y + t • d j) j - F (y + c • d j) j| < δ₁ at h
    exact mul_le_mul_of_nonneg_left (by change F (y + t • d j) j ≤ _; linarith [(abs_lt.mp h).2]) (sq_nonneg _)
  exact ⟨by simpa [hF] using near 0 (left_mem_Icc.mpr hs.le), near s (right_mem_Icc.mpr hs.le)⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def coordDir (Em : (J → ℝ) →L[ℝ] X) (j : J) : X := Em (Pi.single j 1)
def bondGradSq (β : J → ι) (Em : (J → ℝ) →L[ℝ] X) (f : X → ℝ) (b : ι) (x : X) : ℝ :=
  ∑ j, if β j = b then (fderiv ℝ f x (coordDir Em j)) ^ 2 else 0
def gridMean (Em : (J → ℝ) →L[ℝ] X) (Φ : X → ℝ) (R : ℝ) (N : ℕ) [NeZero N] (h : X → ℝ) : ℝ :=
  (∑ k : J → ZMod N, Real.exp (-Φ (Em (cellCentreAt R N k))) * h (Em (cellCentreAt R N k))) /
    ∑ k : J → ZMod N, Real.exp (-Φ (Em (cellCentreAt R N k)))
def boxMean (Em : (J → ℝ) →L[ℝ] X) (Φ : X → ℝ) (R : ℝ) (h : X → ℝ) : ℝ :=
  (∫ y in halfOpenBox J R, Real.exp (-Φ (Em y)) * h (Em y)) / ∫ y in halfOpenBox J R, Real.exp (-Φ (Em y))
theorem volume_halfOpenBox_pos {R : ℝ} (hR : 0 < R) : 0 < volume (halfOpenBox J R) := by
  rw [halfOpenBox, Real.volume_pi_Ioc (a := fun _ => -R) (b := fun _ => R), pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun _ _ => ?_
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
theorem gridMean_tendsto {Φ h : X → ℝ} (hΦ : Continuous Φ) (hh : Continuous h) (Em : (J → ℝ) →L[ℝ] X)
    {R : ℝ} (hR : 0 < R) : Tendsto (fun n : ℕ => gridMean Em Φ R (n + 1) h) atTop (𝓝 (boxMean Em Φ R h)) := by
  have hc : Continuous fun y : J → ℝ => Real.exp (-Φ (Em y)) := Real.continuous_exp.comp (hΦ.comp Em.continuous).neg
  have hpos : 0 < ∫ y in halfOpenBox J R, Real.exp (-Φ (Em y)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y => (Real.exp_pos _).le) (integrableOn_halfOpenBox hc R)]
    simpa [Function.support, Real.exp_ne_zero] using volume_halfOpenBox_pos (J := J) hR
  have h1 := riemann_sum_tendsto hR (hc.mul (hh.comp Em.continuous))
  refine (h1.div (riemann_sum_tendsto hR hc) hpos.ne').congr fun n => ?_
  exact mul_div_mul_left _ _ (pow_ne_zero _ (cellSide_pos hR (Nat.succ_pos n)).ne')
-- The discrete, box and ball estimates have the same limit argument.
private def CovarianceEstimate (β : J → ι) (Em : (J → ℝ) →L[ℝ] X) (D : ι → ι → ℝ)
    (f g : X → ℝ) (M : (X → ℝ) → ℝ) (m ε : ℝ) : Prop :=
  |M (fun x => f x * g x) - M f * M g| ≤ m⁻¹ * ∑ b, ∑ b',
    Real.sqrt (M (bondGradSq β Em f b) + ε) * D b b' * Real.sqrt (M (bondGradSq β Em g b') + ε)
private theorem covariance_limit {α : Type} {l : Filter α} [l.NeBot] {β : J → ι} {Em : (J → ℝ) →L[ℝ] X}
    {D : ι → ι → ℝ} {f g : X → ℝ} {M : α → (X → ℝ) → ℝ} {L : (X → ℝ) → ℝ} {m ε : α → ℝ} {m₀ ε₀ : ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hm₀ : 0 < m₀) (hM : ∀ u,
    Continuous u → Tendsto (fun a => M a u) l (𝓝 (L u))) (hm : Tendsto m l (𝓝 m₀)) (hε : Tendsto ε l (𝓝 ε₀))
    (h : ∀ᶠ a in l, CovarianceEstimate β Em D f g (M a) (m a) (ε a)) : CovarianceEstimate β Em D f g L m₀ ε₀ := by
  have ht (u : X → ℝ) (hu : ContDiff ℝ 1 u) (b : ι) := (hM (bondGradSq β Em u b) (by
    have hd := hu.continuous_fderiv (by norm_num)
    refine continuous_finsetSum _ fun j _ => ?_; split_ifs
    · exact (hd.clm_apply continuous_const).pow 2
    · exact continuous_const)).add hε
  have t₁ := ((hM _ (hf.continuous.mul hg.continuous)).sub ((hM _ hf.continuous).mul (hM _ hg.continuous))).abs
  unfold CovarianceEstimate at h ⊢; refine le_of_tendsto_of_tendsto t₁ ?_ h
  refine (hm.inv₀ hm₀.ne').mul (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun b' _ => ?_)
  exact (((ht f hf b).sqrt).mul_const _).mul (ht g hg b').sqrt
private theorem grid_covariance {Φ f g : X → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {R : ℝ} (hR : 0 < R) (β : J → ι) (Em : (J → ℝ) →L[ℝ] X)
    (Dk : ι → ι → ℝ) (hD0 : ∀ b b', 0 < Dk b b') (hD1 : ∀ b, Dk b b = 1) (Wr m : ℝ)
    (hWr : ∀ b i j, Dk b (β j) ^ 2 ≤ Wr * Dk b (β i) ^ 2)
    (hform : ∀ b, ∀ x ∈ Em '' closedCube J R, ∀ ξ : J → ℝ, m * ∑ j, Dk b (β j) ^ 2 * ξ j ^ 2
      ≤ ∑ j, ∑ i, Dk b (β j) ^ 2 * secondDeriv Φ x (coordDir Em j) (coordDir Em i) * ξ j * ξ i)
    {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m - δ * ((Fintype.card J : ℝ) * (1 + Wr))) :
    ∀ᶠ n : ℕ in atTop, CovarianceEstimate β Em Dk f g (gridMean Em Φ R (n + 1))
      (m - δ * ((Fintype.card J : ℝ) * (1 + Wr))) (δ * Fintype.card J) := by
  set B := Em '' closedCube J R with hB
  have hBc : IsCompact B := (isCompact_closedCube R).image Em.continuous
  obtain ⟨s₀, hs₀, hgrid⟩ := hessian_grid_bounds hΦ (coordDir Em) hBc hδ
  obtain ⟨s₁, hs₁, hef⟩ := edge_difference_sq_le hf (coordDir Em) hBc hδ
  obtain ⟨s₂, hs₂, heg⟩ := edge_difference_sq_le hg (coordDir Em) hBc hδ
  obtain ⟨n₀, hn₀⟩ := exists_nat_cellSide_lt hR (lt_min hs₀ (lt_min hs₁ hs₂))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  set N := n + 1 with hN; set s := cellSide R N with hs
  have hsp : 0 < s := cellSide_pos hR (Nat.succ_pos n)
  obtain ⟨l0, l⟩ := lt_min_iff.mp (hn₀ n hn); obtain ⟨l1, l2⟩ := lt_min_iff.mp l
  set L := boxEdgeGrid J N with hL
  set x : (J → ZMod N) → X := fun k => Em (cellCentreAt R N k) with hx
  have hxB (k) : x k ∈ B := ⟨_, cellCentreAt_mem_closedCube hR k, rfl⟩
  have hstep (j) (k) (h : L.mark j k = 1) : x (k + L.dir j) = x k + s • coordDir Em j := by
    simp only [hx]; rw [cellCentreAt_step h, map_add, map_smul]; rfl
  obtain ⟨hc, hl⟩ := hgrid s hsp l0 (J → ZMod N) L x hxB hstep
  set V : (J → ZMod N) → ℝ := fun k => Φ (x k) with hV
  have dc := EdgeGrid.discrete_covariance hsp hc hl β Dk hD0 hD1 Wr m hδ.le hWr
    (fun b k ξ => hform b (x k) (hxB k) ξ) hm (boxEdgeGrid_connected (n := N)) (fun k => f (x k)) (fun k => g (x k))
  set mh := m - δ * ((Fintype.card J : ℝ) * (1 + Wr)) with hmh
  set Z := ∑ k, EdgeGrid.siteMass V k with hZ
  have hZp : 0 < Z := Finset.sum_pos (fun k _ => EdgeGrid.siteMass_pos V k) ⟨0, Finset.mem_univ _⟩
  have hmean (h : X → ℝ) : gridMean Em Φ R N h = (∑ k, EdgeGrid.siteMass V k * h (x k)) / Z := rfl
  have hNbf (u : X → ℝ) (hu : ∀ j, ∀ y ∈ B,
        (u (y + s • coordDir Em j) - u y) ^ 2 ≤ s ^ 2 * ((fderiv ℝ u y (coordDir Em j)) ^ 2 + δ) ∧
        (u (y + s • coordDir Em j) - u y) ^ 2 ≤ s ^ 2 * ((fderiv ℝ u (y + s • coordDir Em j) (coordDir Em j)) ^ 2 + δ))
      (b : ι) : Real.sqrt (L.bondEnergy V β (fun k => u (x k)) b)
        ≤ s * Real.sqrt Z * Real.sqrt (gridMean Em Φ R N (bondGradSq β Em u b) + δ * Fintype.card J) := by
    let v := fun k => u (x k)
    let E := fun j k => s ^ 2 * ((fderiv ℝ u (x k) (coordDir Em j)) ^ 2 + δ)
    have edge (j k) : L.fwd v j k ^ 2 ≤ E j k ∧ L.fwd v j k ^ 2 ≤ E j (k + L.dir j) := by
      rcases L.mark_cases j k with h | h
      · simp only [EdgeGrid.fwd, h, zero_mul, E]
        constructor <;> norm_num <;> positivity
      · simp only [EdgeGrid.fwd, EdgeGrid.diff, h, one_mul, v, E, hstep j k h]; exact hu j _ (hxB k)
    rw [mul_assoc, ← Real.sqrt_mul hZp.le, ← Real.sqrt_sq hsp.le, ← Real.sqrt_mul (sq_nonneg s)]
    apply Real.sqrt_le_sqrt
    refine (L.edgeForm_le_siteEnergy V (fun j => if β j = b then 1 else 0)
      (fun j => by split_ifs <;> norm_num) v).trans ?_
    unfold EdgeGrid.siteEnergy
    rw [hmean, mul_add Z, mul_div_cancel₀ _ hZp.ne', hZ, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_; rw [← mul_add, mul_left_comm (s ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (EdgeGrid.siteMass_pos V k).le
    have hδsum : δ * Fintype.card J = ∑ _j : J, δ := by simp [mul_comm]
    rw [bondGradSq, hδsum, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    dsimp only; split_ifs
    · have hb := (edge j (k - L.dir j)).2; rw [sub_add_cancel] at hb; rw [one_mul]
      exact (show (L.fwd v j k ^ 2 + L.bwd v j k ^ 2) / 2 ≤ E j k from
        by unfold EdgeGrid.bwd; linarith [(edge j k).1])
    · simp only [zero_mul, zero_div, zero_add]; positivity
  have hbf := hNbf f (hef s hsp l1); have hbg := hNbf g (heg s hsp l2)
  have hsum : ∑ k, EdgeGrid.siteMass V k * f (x k) * (g (x k) - (∑ y, EdgeGrid.siteMass V y * g (x y)) / Z)
      = Z * (gridMean Em Φ R N (fun x => f x * g x) - gridMean Em Φ R N f * gridMean Em Φ R N g) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmean]
    rw [← mul_assoc Z, mul_div_cancel₀ _ hZp.ne', mul_div_cancel₀ _ hZp.ne']; simp only [mul_assoc]
  rw [hsum, abs_mul, abs_of_pos hZp] at dc; unfold CovarianceEstimate
  refine le_of_mul_le_mul_left ?_ (show 0 < s ^ 2 * Z by positivity)
  rw [mul_assoc (s ^ 2) Z, mul_assoc (s ^ 2) Z, mul_left_comm Z, mul_left_comm (s ^ 2) mh⁻¹]
  refine dc.trans (mul_le_mul_of_nonneg_left ?_ ((inv_pos.mpr hm).le))
  simp only [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hbf b) (hD0 b b').le) (hbg b')
    (Real.sqrt_nonneg _) (by have := hD0 b b'; positivity)).trans_eq ?_
  conv_rhs => rw [← Real.mul_self_sqrt hZp.le]
  ring
private theorem box_covariance {Φ f g : X → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {R : ℝ} (hR : 0 < R) (β : J → ι) (Em : (J → ℝ) →L[ℝ] X) (Dk : ι → ι → ℝ) (hD0 : ∀ b b', 0 < Dk b b') (hD1 : ∀ b,
    Dk b b = 1) (Wr m : ℝ) (hm : 0 < m) (hWr : ∀ b i j, Dk b (β j) ^ 2 ≤ Wr * Dk b (β i) ^ 2) (hform : ∀ b, ∀ x ∈
    Em '' closedCube J R, ∀ ξ : J → ℝ, m * ∑ j, Dk b (β j) ^ 2 * ξ j ^ 2 ≤ ∑ j, ∑ i, Dk b (β j) ^ 2 * secondDeriv Φ x
    (coordDir Em j) (coordDir Em i) * ξ j * ξ i) : CovarianceEstimate β Em Dk f g (boxMean Em Φ R) m 0 := by
  let C : ℝ := Fintype.card J * (1 + Wr)
  have tid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => m - δ * C) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x := m)).sub (tid.mul_const C)
  have he : Tendsto (fun δ : ℝ => δ * Fintype.card J) (𝓝[>] 0) (𝓝 0) := by
    simpa using tid.mul_const (Fintype.card J : ℝ)
  refine covariance_limit (M := fun _ => boxMean Em Φ R) hf hg hm (fun _ _ => tendsto_const_nhds) ht he ?_
  filter_upwards [ht.eventually (lt_mem_nhds hm), self_mem_nhdsWithin] with δ hmδ hδ
  exact covariance_limit (M := fun n : ℕ => gridMean Em Φ R (n + 1)) hf hg (show 0 < m - δ * C from hmδ)
    (fun _ hu => gridMean_tendsto hΦ.continuous hu Em hR) tendsto_const_nhds tendsto_const_nhds
    (grid_covariance hΦ hf hg hR β Em Dk hD0 hD1 Wr m hWr hform hδ hmδ)
end

open Filter Topology
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem secondDeriv_eq_fderiv_fderiv {Φ : E → F} {y : E} (h : ContDiffAt ℝ 2 Φ y) (a b : E) :
    secondDeriv Φ y a b = fderiv ℝ (fderiv ℝ Φ) y b a := LineCalculus.second_fderiv_apply_const h b a
theorem secondDeriv_sum_left {α : Type} (S : Finset α) {Φ : E → ℝ} {y : E} (h : ContDiffAt ℝ 2 Φ y)
    (a : α → E) (b : E) : secondDeriv Φ y (∑ x ∈ S, a x) b = ∑ x ∈ S, secondDeriv Φ y (a x) b := by
  simp only [secondDeriv_eq_fderiv_fderiv h, map_sum]
private theorem secondDeriv_eq_iterated {Φ : E → ℝ} {y : E} (h : ContDiffAt ℝ 2 Φ y) (a b : E) :
    secondDeriv Φ y a b = iteratedFDeriv ℝ 2 Φ y ![b, a] :=
  (secondDeriv_eq_fderiv_fderiv h a b).trans (iteratedFDeriv_two_apply Φ y ![b, a]).symm
theorem secondDeriv_add {Φ Φ' : E → ℝ} {y : E} (h : ContDiffAt ℝ 2 Φ y) (h' : ContDiffAt ℝ 2 Φ' y) (a b : E) :
    secondDeriv (fun z => Φ z + Φ' z) y a b = secondDeriv Φ y a b + secondDeriv Φ' y a b := by
  simp only [secondDeriv_eq_iterated (h.add h'), fun_iteratedFDeriv_add_apply h h',
    secondDeriv_eq_iterated h, secondDeriv_eq_iterated h', ContinuousMultilinearMap.add_apply]
theorem secondDeriv_sum {α : Type} (S : Finset α) {Φ : α → E → ℝ} {y : E} (h : ∀ x ∈ S, ContDiffAt ℝ 2 (Φ x) y)
    (a b : E) : secondDeriv (fun z => ∑ x ∈ S, Φ x z) y a b = ∑ x ∈ S, secondDeriv (Φ x) y a b := by
  rw [secondDeriv_eq_iterated (ContDiffAt.sum h), iteratedFDeriv_fun_sum_apply h, ContinuousMultilinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x hx => (secondDeriv_eq_iterated (h x hx) a b).symm
theorem secondDeriv_comp {τ : E → F} {Φ : F → ℝ} {η : E} (hτ : ContDiffAt ℝ 2 τ η)
    (hΦ : ContDiffAt ℝ 2 Φ (τ η)) (u v : E) : secondDeriv (fun z => Φ (τ z)) η u v
      = secondDeriv Φ (τ η) (fderiv ℝ τ η u) (fderiv ℝ τ η v) + fderiv ℝ Φ (τ η) (secondDeriv τ η u v) := by
  change secondDeriv (Φ ∘ τ) η u v = _
  rw [secondDeriv_eq_fderiv_fderiv (hΦ.comp η hτ), secondDeriv_eq_fderiv_fderiv hΦ, secondDeriv_eq_fderiv_fderiv hτ]
  exact LineCalculus.second_fderiv_of_eventuallyEq_comp Filter.EventuallyEq.rfl hΦ hτ v u
end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem fderiv_bondwise_apply {g : ι → E → E} {ζ : ι → E} (hg : ∀ b, DifferentiableAt ℝ (g b) (ζ b))
    (u : ι → E) : fderiv ℝ (fun (z : ι → E) b => g b (z b)) ζ u = fun b => fderiv ℝ (g b) (ζ b) (u b) := by
  have hd (b : ι) : DifferentiableAt ℝ (fun z : ι → E => g b (z b)) ζ := (hg b).comp ζ (differentiableAt_apply b ζ)
  rw [fderiv_pi hd]
  exact funext fun b => DFunLike.congr_fun ((hg b).hasFDerivAt.comp ζ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) b).hasFDerivAt).fderiv u
theorem fderiv_bondwise_map {τ₀ : E → E} (hτ : ContDiff ℝ 2 τ₀) (ζ u : ι → E) :
    fderiv ℝ (fun (z : ι → E) b => τ₀ (z b)) ζ u = fun b => fderiv ℝ τ₀ (ζ b) (u b) :=
  fderiv_bondwise_apply (fun b => hτ.differentiable (by norm_num) (ζ b)) u
theorem secondDeriv_pi {τ₀ : E → E} (hτ : ContDiff ℝ 2 τ₀) (η u v : ι → E) :
    secondDeriv (fun (z : ι → E) b => τ₀ (z b)) η u v = fun b => secondDeriv τ₀ (η b) (u b) (v b) := by
  simp only [secondDeriv, fderiv_bondwise_map hτ]
  exact fderiv_bondwise_apply
    (fun b => differentiableAt_fderiv_apply_of_contDiffAt hτ.contDiffAt (p := η b) (u b)) v
theorem secondDeriv_proj {ψ : E → ℝ} (b : ι) {η : ι → E} (hψ : ContDiffAt ℝ 2 ψ (η b)) (u v : ι → E) :
    secondDeriv (fun z : ι → E => ψ (z b)) η u v = secondDeriv ψ (η b) (u b) (v b) := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) b; change secondDeriv (ψ ∘ P) η u v = _
  rw [secondDeriv_eq_fderiv_fderiv (hψ.comp η P.contDiff.contDiffAt), secondDeriv_eq_fderiv_fderiv hψ]
  exact LineCalculus.second_fderiv_comp_clm P hψ v u
private theorem secondDeriv_separable {ψ : E → ℝ} {η : ι → E} (h : ∀ i, ContDiffAt ℝ 2 ψ (η i)) (b : ι) (v : ι → E) :
    secondDeriv (fun z : ι → E => ∑ i, ψ (z i)) η (Pi.single b (v b)) v = secondDeriv ψ (η b) (v b) (v b) := by
  have hc (i) (_ : i ∈ (Finset.univ : Finset ι)) : ContDiffAt ℝ 2 (fun z : ι → E => ψ (z i)) η :=
    (h i).comp η (contDiff_apply ℝ (fun _ => E) i).contDiffAt
  rw [secondDeriv_sum _ hc, Fintype.sum_eq_single b]
  · rw [secondDeriv_proj b (h b), Pi.single_eq_same]
  · intro i hi; rw [secondDeriv_proj i (h i), Pi.single_eq_of_ne hi]; simp [secondDeriv]
theorem extended_form_lower {U : (ι → E) → ℝ} {τ₀ : E → E} {ψ : E → ℝ} {m r₀ r₁ Rb C₂ : ℝ} (w : ι → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hτ : ContDiff ℝ 2 τ₀) (hψ : ContDiff ℝ 2 ψ)
    (hU : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ ≤ r₁) → ContDiffAt ℝ 2 U ζ) (hUform : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ ≤ r₁) → ∀ v : ι → E,
      m * ∑ b, w b * ‖v b‖ ^ 2 ≤ ∑ b, w b * secondDeriv U ζ (Pi.single b (v b)) v)
    (hin : ∀ x, ‖τ₀ x‖ ≤ r₁) (hid : ∀ x, ‖x‖ < r₀ → τ₀ =ᶠ[𝓝 x] id) (hψ0 : ∀ x v, 0 ≤ secondDeriv ψ x v v)
    (hψ1 : ∀ x v, r₀ ≤ ‖x‖ → ‖x‖ ≤ Rb → (m + C₂) * ‖v‖ ^ 2 ≤ secondDeriv ψ x v v) (hm : 0 ≤ m)
    (hC : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ ≤ r₁) → ∀ x, ‖x‖ ≤ Rb → ∀ b v,
      |fderiv ℝ U ζ (Pi.single b (secondDeriv τ₀ x v v))| ≤ C₂ * ‖v‖ ^ 2)
    (η : ι → E) (hη : ∀ b, ‖η b‖ ≤ Rb) (v : ι → E) : m * ∑ b, w b * ‖v b‖ ^ 2 ≤ ∑ b, w b *
      secondDeriv (fun z => U (fun b => τ₀ (z b)) + ∑ b, ψ (z b)) η (Pi.single b (v b)) v := by
  set ζ : ι → E := fun b => τ₀ (η b) with hζ
  have hζin (b) : ‖ζ b‖ ≤ r₁ := hin _
  have hUζ := hU ζ hζin
  have hτ' : ContDiff ℝ 2 (fun (z : ι → E) b => τ₀ (z b)) :=
    contDiff_pi.mpr fun b => hτ.comp (contDiff_apply ℝ (fun _ => E) b)
  have hc1 : ContDiffAt ℝ 2 (fun z : ι → E => U (fun b => τ₀ (z b))) η := ContDiffAt.comp η hUζ hτ'.contDiffAt
  have hc3 : ContDiffAt ℝ 2 (fun z : ι → E => ∑ b, ψ (z b)) η :=
    ContDiffAt.sum fun b _ => (hψ.comp (contDiff_apply ℝ (fun _ => E) b)).contDiffAt
  set y : ι → E := fun b => fderiv ℝ τ₀ (η b) (v b) with hy
  have hsplit (b) : secondDeriv (fun z => U (fun b => τ₀ (z b)) + ∑ b, ψ (z b)) η (Pi.single b (v b)) v
      = secondDeriv U ζ (Pi.single b (y b)) y + fderiv ℝ U ζ (Pi.single b (secondDeriv τ₀ (η b) (v b) (v b)))
        + secondDeriv ψ (η b) (v b) (v b) := by
    rw [secondDeriv_add hc1 hc3, secondDeriv_comp (η := η) (Φ := U) hτ'.contDiffAt hUζ, fderiv_bondwise_map hτ,
      fderiv_bondwise_map hτ, secondDeriv_pi hτ, secondDeriv_separable (η := η) (ψ := ψ) (fun _ => hψ.contDiffAt)]
    have e1 := Pi.single_op (M := fun _ : ι => E) (N := fun _ => E)
      (fun i x => fderiv ℝ τ₀ (η i) x) (fun i => map_zero _) b (v b)
    have e2 := Pi.single_op (M := fun _ : ι => E) (N := fun _ => E)
      (fun i x => secondDeriv τ₀ (η i) x (v i)) (fun i => by simp [secondDeriv]) b (v b)
    rw [← e1, ← e2]
  simp only [hsplit]; have hf := hUform ζ hζin y
  have hbond (b) : m * ‖v b‖ ^ 2 ≤ m * ‖y b‖ ^ 2
      + (fderiv ℝ U ζ (Pi.single b (secondDeriv τ₀ (η b) (v b) (v b))) + secondDeriv ψ (η b) (v b) (v b)) := by
    by_cases hb : ‖η b‖ < r₀
    · have h1 := hid (η b) hb; have h4 : y b = v b := by simp [hy, h1.fderiv_eq, fderiv_id]
      have h3 : secondDeriv τ₀ (η b) (v b) (v b) = 0 := by
        have ev := h1.fderiv (𝕜 := ℝ)
        rw [show fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E from
          funext fun _ => fderiv_id] at ev
        rw [secondDeriv_eq_fderiv_fderiv hτ.contDiffAt, ev.fderiv_eq]; simp
      rw [h4, h3, Pi.single_zero, map_zero, zero_add]; exact le_add_of_nonneg_right (hψ0 _ _)
    · have h1 := hψ1 (η b) (v b) (not_lt.mp hb) (hη b)
      have h2 := abs_le.mp (hC ζ hζin (η b) (hη b) b (v b))
      nlinarith [(show 0 ≤ m * ‖y b‖ ^ 2 by positivity), h2.1]
  have hsum : m * ∑ b, w b * ‖v b‖ ^ 2 ≤ m * ∑ b, w b * ‖y b‖ ^ 2 + ∑ b, w b *
      (fderiv ℝ U ζ (Pi.single b (secondDeriv τ₀ (η b) (v b) (v b))) + secondDeriv ψ (η b) (v b) (v b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_; rw [mul_left_comm m (w b), mul_left_comm m (w b), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hbond b) (hw b)
  simp only [add_assoc, mul_add, Finset.sum_add_distrib] at hsum ⊢; exact hsum.trans (add_le_add hf le_rfl)
end
section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The exponential wall is small on the inner ball and has a positive radial Hessian everywhere. -/
def radialWall (B a r : ℝ) (x : E) := Real.exp (B + a * (‖x‖ ^ 2 - r ^ 2))
theorem secondDeriv_radialWall_ge (B a r : ℝ) (x v : E) :
    2 * a * radialWall B a r x * ‖v‖ ^ 2 ≤ secondDeriv (radialWall B a r) x v v := by
  let L := (2 * a) • innerSL ℝ v
  have hd (z : E) := ((((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const (r ^ 2)).const_mul a).const_add B).exp
  have h1 (z : E) : fderiv ℝ (radialWall B a r) z v = radialWall B a r z * L z := by
    unfold radialWall; rw [(hd z).fderiv]
    simp [L, real_inner_comm z v] <;> ring
  have e : (fun z => fderiv ℝ (radialWall B a r) z v) = fun z => radialWall B a r z * L z := funext h1
  unfold secondDeriv; rw [e]
  have h2 : fderiv ℝ (fun z => radialWall B a r z * L z) x = _ := ((hd x).mul L.hasFDerivAt).fderiv
  rw [h2]; unfold radialWall
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    L, innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm x v, two_smul]
  linarith only [mul_nonneg (Real.exp_pos (B + a * (‖x‖ ^ 2 - r ^ 2))).le (sq_nonneg (2 * a * inner ℝ x v))]
variable [FiniteDimensional ℝ E]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_convex_extension {U : (ι → E) → ℝ} {ρ ρ₀ r₀ r₁ Rb m Umin ε T : ℝ}
    (h0 : 0 < ρ₀) (h1 : ρ₀ < r₀) (h2 : r₀ < r₁) (h3 : r₁ < ρ) (hm : 0 < m) (hε : 0 < ε)
    (wf : ι → ι → ℝ) (hw : ∀ b₀ b, 0 ≤ wf b₀ b) (hU : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ < ρ) → ContDiffAt ℝ 2 U ζ)
    (hUform : ∀ b₀, ∀ ζ : ι → E, (∀ b, ‖ζ b‖ < ρ) → ∀ v : ι → E,
      m * ∑ b, wf b₀ b * ‖v b‖ ^ 2 ≤ ∑ b, wf b₀ b * secondDeriv U ζ (Pi.single b (v b)) v)
    (hmin : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ < ρ) → Umin ≤ U ζ) :
    ∃ Φ : (ι → E) → ℝ, ContDiff ℝ 2 Φ ∧ (∀ η : ι → E, (∀ b, ‖η b‖ ≤ ρ₀) → |Φ η - U η| ≤ ε) ∧
      (∀ η, Umin ≤ Φ η) ∧ (∀ η : ι → E, (∃ b, ρ ≤ ‖η b‖) → T ≤ Φ η) ∧
      (∀ b₀, ∀ η : ι → E, (∀ b, ‖η b‖ ≤ Rb) → ∀ v : ι → E,
        m * ∑ b, wf b₀ b * ‖v b‖ ^ 2 ≤ ∑ b, wf b₀ b * secondDeriv Φ η (Pi.single b (v b)) v) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hr₀ : 0 < r₀ := h0.trans h1
  let χ : ContDiffBump (0 : E) := ⟨r₀, r₁, hr₀, h2⟩
  let τ₀ : E → E := fun x => χ x • x
  have hτ : ContDiff ℝ 2 τ₀ := χ.contDiff.smul contDiff_id
  have hid (x : E) (hx : ‖x‖ < r₀) : τ₀ =ᶠ[𝓝 x] id := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.mpr hx)] with y hy using by simp [τ₀, hy]
  have hin (x) : ‖τ₀ x‖ ≤ r₁ := by
    rcases le_total ‖x‖ r₁ with hx | hx
    · rw [show τ₀ x = χ x • x from rfl, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hx
    · have hx' : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
      simpa [τ₀, hx'] using (hr₀.trans h2).le
  set S : Set (ι → E) := Set.pi univ fun _ => Metric.closedBall (0 : E) r₁ with hS
  have hSc : IsCompact S := isCompact_univ_pi fun _ => isCompact_closedBall 0 r₁
  have hmem : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ ≤ r₁) → ζ ∈ S := fun ζ h b _ => by simpa using h b
  have hUr : ∀ ζ : ι → E, (∀ b, ‖ζ b‖ ≤ r₁) → ContDiffAt ℝ 2 U ζ := fun ζ h => hU ζ fun b => lt_of_le_of_lt (h b) h3
  have hcont : ContinuousOn (fderiv ℝ U) S := fun ζ hζ => by
    have h4 (b) : ‖ζ b‖ ≤ r₁ := by simpa using hζ b (mem_univ b)
    exact ((hUr ζ h4).fderiv_right (by norm_num) : ContDiffAt ℝ 1 (fderiv ℝ U) ζ).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := hSc.exists_bound_of_continuousOn (E := (ι → E) →L[ℝ] ℝ) hcont
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ τ₀)) :=
    (hτ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  obtain ⟨C₃, hC₃⟩ := (isCompact_closedBall (0 : E) Rb).exists_bound_of_continuousOn
    (E := E →L[ℝ] E →L[ℝ] E) hD2.continuousOn
  set C₂ : ℝ := |C₁| * |C₃| with hC₂
  have hC (ζ : ι → E) (hζ : ∀ b, ‖ζ b‖ ≤ r₁) (x) (hx : ‖x‖ ≤ Rb) (b) (v) :
      |fderiv ℝ U ζ (Pi.single b (secondDeriv τ₀ x v v))| ≤ C₂ * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs, hC₂, mul_assoc, secondDeriv_eq_fderiv_fderiv hτ.contDiffAt]
    refine (fderiv ℝ U ζ).le_of_opNorm_le_of_le ((hC₁ ζ (hmem ζ hζ)).trans (le_abs_self _)) ?_
    rw [Pi.norm_single, sq, ← mul_assoc]
    exact (fderiv ℝ (fderiv ℝ τ₀) x).le_of_opNorm₂_le_of_le
      ((hC₃ x (by simpa using hx)).trans (le_abs_self _)) le_rfl le_rfl
  set ε' := ε / ((Fintype.card ι : ℝ) + 1) with hε'
  have hε'p : 0 < ε' := by positivity
  -- Choose the height for the two exterior constraints, then the slope for the interior error.
  let B := max (m + C₂) (T - Umin)
  let a := max 1 ((B - Real.log ε') / (r₀ ^ 2 - ρ₀ ^ 2))
  have ha : 1 ≤ a := le_max_left _ _
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let ψ : E → ℝ := radialWall B a r₀
  have hψc : ContDiff ℝ 2 ψ := by
    exact (contDiff_const.add (contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const))).exp
  have hψnn (x) : 0 ≤ ψ x := (Real.exp_pos _).le
  have hout (x : E) (hx : r₀ ≤ ‖x‖) : B ≤ ψ x := by
    refine le_trans ?_ (Real.add_one_le_exp (B + a * (‖x‖ ^ 2 - r₀ ^ 2)))
    linarith only [mul_nonneg ha0.le (sub_nonneg.mpr (pow_le_pow_left₀ hr₀.le hx 2))]
  have hτ' : ContDiff ℝ 2 (fun (z : ι → E) b => τ₀ (z b)) :=
    contDiff_pi.mpr fun b => hτ.comp (contDiff_apply ℝ (fun _ => E) b)
  have hinn (z : ι → E) (b) : ‖τ₀ (z b)‖ < ρ := lt_of_le_of_lt (hin _) h3
  refine ⟨fun z => U (fun b => τ₀ (z b)) + ∑ b, ψ (z b), ?_, @fun η hη => ?_, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun η => ?_
    have g1 : ContDiffAt ℝ 2 (fun z : ι → E => U (fun b => τ₀ (z b))) η :=
      ContDiffAt.comp η (hU _ (hinn η)) hτ'.contDiffAt
    suffices g2 : ContDiffAt ℝ 2 (fun z : ι → E => ∑ b, ψ (z b)) η from g1.add g2
    · exact ContDiffAt.sum fun b _ => (hψc.comp (contDiff_apply ℝ (fun _ => E) b)).contDiffAt
  · have g1 : (fun b => τ₀ (η b)) = η := funext fun b => (hid _ (lt_of_le_of_lt (hη b) h1)).self_of_nhds
    simp only [g1, add_sub_cancel_left]
    have g2 (b) : ψ (η b) ≤ ε' := by
      have hgap : 0 < r₀ ^ 2 - ρ₀ ^ 2 := by nlinarith
      have hs : B - Real.log ε' ≤ a * (r₀ ^ 2 - ρ₀ ^ 2) := (div_le_iff₀ hgap).mp (le_max_right _ _)
      unfold ψ radialWall; refine le_trans (Real.exp_le_exp.2 ?_) (Real.exp_log hε'p).le
      linarith only [hs, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hη b) 2) ha0.le]
    rw [abs_of_nonneg (Finset.sum_nonneg fun b _ => hψnn _)]
    refine (Finset.sum_le_card_nsmul _ _ ε' fun b _ => g2 b).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul, hε', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · exact fun η => (hmin _ (hinn η)).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => hψnn _))
  · rintro η ⟨b, hb⟩
    have g2 : ψ (η b) ≤ ∑ b, ψ (η b) :=
      Finset.single_le_sum (f := fun b => ψ (η b)) (fun b _ => hψnn _) (Finset.mem_univ b)
    have g3 : T - Umin ≤ ψ (η b) := (le_max_right _ _).trans (hout _ ((h2.trans h3).le.trans hb))
    exact (sub_le_iff_le_add'.mp g3).trans (add_le_add (hmin _ (hinn η)) g2)
  · intro b₀ η hη v
    refine extended_form_lower (r₀ := r₀) (r₁ := r₁) (Rb := Rb) (C₂ := C₂) (wf b₀) (hw b₀) hτ hψc hUr
      (fun ζ hζ v => hUform b₀ ζ (fun b => lt_of_le_of_lt (hζ b) h3) v) hin
      hid
      (fun x v => (mul_nonneg (mul_nonneg (show 0 ≤ 2 * a by positivity) (hψnn x)) (sq_nonneg ‖v‖)).trans
        (secondDeriv_radialWall_ge B a r₀ x v))
      ?_ hm.le hC η hη v
    intro x v hx _; have hb : m + C₂ ≤ ψ x := (le_max_left _ _).trans (hout x hx)
    exact (mul_le_mul_of_nonneg_right (hb.trans
      (le_mul_of_one_le_left (hψnn x) (show 1 ≤ 2 * a by linarith))) (sq_nonneg _)).trans
      (secondDeriv_radialWall_ge B a r₀ x v)
end
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem secondDeriv_nonneg_of_midpoint {Φ : E → ℝ} {S : Set E} (hS : IsOpen S) {x : E} (hx : x ∈ S)
    (hC : ∀ z ∈ S, ContDiffAt ℝ 2 Φ z) (hmid : ∀ y w, y - w ∈ S → y + w ∈ S →
    y ∈ S → 2 * Φ y ≤ Φ (y - w) + Φ (y + w)) (v : E) : 0 ≤ secondDeriv Φ x v v := by
  let f (u : E) (t : ℝ) := Φ (x + t • u)
  have hd (u) : ContDiffAt ℝ 2 (f u) 0 := (show ContDiffAt ℝ 2 Φ (x + (0 : ℝ) • u) by simpa using hC x hx).comp 0
      (show ContDiffAt ℝ 2 (fun t : ℝ => x + t • u) 0 by fun_prop)
  have hm : IsLocalMin (fun t => f (-v) t + f v t) 0 := by
    have hs : ∀ᶠ y in 𝓝 x, y ∈ S := hS.mem_nhds hx
    filter_upwards [LineCalculus.eventually_along_affineLine (d := -v) hs,
      LineCalculus.eventually_along_affineLine (d := v) hs] with t hm hp
    rw [smul_neg, ← sub_eq_add_neg] at hm
    simpa only [f, zero_smul, neg_zero, add_zero, smul_neg, sub_eq_add_neg, two_mul] using hmid x (t • v) hm hp hx
  have h2 (g : ℝ → ℝ) : iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
    simpa only [iteratedDeriv_one] using congrFun (iteratedDeriv_succ (n := 1) (f := g)) 0
  have hn := YangMills.Construction.Calculus.second_deriv_nonneg_of_local_min ((hd (-v)).add (hd v)) hm
  rw [← h2, iteratedDeriv_fun_add (hd (-v)) (hd v), h2, h2] at hn; unfold f at hn
  rw [LineCalculus.second_deriv_along_line (hC x hx), LineCalculus.second_deriv_along_line (hC x hx),
    map_neg, map_neg, _root_.neg_apply, neg_neg] at hn
  rw [secondDeriv_eq_fderiv_fderiv (hC x hx)]; linarith
section Cutoff
variable {ρ : ℝ} {p : ℝ → ℝ}
theorem contDiffAt_cutoff_norm (hρ : 0 < ρ) (hp : IsCutoff ρ p) {x : BondVector} (hx : ‖x‖ < ρ) :
    ContDiffAt ℝ 2 (fun z : BondVector => p ‖z‖) x := by
  by_cases h : ‖x‖ < 5 * ρ / 8
  · have ev : (fun z : BondVector => p ‖z‖) =ᶠ[𝓝 x] fun _ => 0 := by
      have : ∀ᶠ z in 𝓝 x, ‖z‖ < 5 * ρ / 8 := continuous_norm.continuousAt.eventually (gt_mem_nhds h)
      exact Filter.Eventually.mono this fun z hz => hp.vanish_small _ (norm_nonneg z) hz.le
    exact contDiffAt_const.congr_of_eventuallyEq ev
  · push Not at h; have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) h
    have hc : ContDiffOn ℝ 2 p (Ico 0 ρ) := by exact_mod_cast contDiffOn_infty.mp hp.smooth 2
    exact (hc.contDiffAt (Ico_mem_nhds hpos hx)).comp x (contDiffAt_norm ℝ (norm_pos_iff.mp hpos))
theorem secondDeriv_cutoff_norm_nonneg (hρ : 0 < ρ) (hp : IsCutoff ρ p) {x : BondVector} (hx : ‖x‖ < ρ) (v : BondVector) :
    0 ≤ secondDeriv (fun z : BondVector => p ‖z‖) x v v := by
  refine secondDeriv_nonneg_of_midpoint (S := Metric.ball 0 ρ) Metric.isOpen_ball (by simpa using hx)
    (fun z hz => contDiffAt_cutoff_norm hρ hp (by simpa using hz)) ?_ v
  intro y w h1 h2 h3; rw [Metric.mem_ball, dist_zero_right] at h1 h2
  have hc := hp.convex.2 ⟨norm_nonneg _, h1⟩ ⟨norm_nonneg _, h2⟩
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have ht : ‖y‖ ≤ 1 / 2 * ‖y - w‖ + 1 / 2 * ‖y + w‖ := by
    have htri := norm_add_le (y - w) (y + w)
    rw [show y - w + (y + w) = (2 : ℝ) • y by rw [two_smul]; abel, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    linarith
  have hm := cutoff_mono hρ hp (norm_nonneg y) ht (by linarith); linarith
end Cutoff
open MeasureTheory
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem weighted_hessian_lower {ρ m κ : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hd : IsPseudoMetricOnBonds d) (hΨ : IsUniformlyConvexDecaying ρ m κ d Ψ K)
    (b₀ : ι) (ζ : BondField ι) (hζ : ∀ b, ‖ζ b‖ < ρ) (v : BondField ι) : m * ∑ b, Real.exp
    (-(κ * d b₀ b)) ^ 2 * ‖v b‖ ^ 2 ≤ ∑ b, Real.exp (-(κ * d b₀ b)) ^ 2 * secondDeriv Ψ ζ (Pi.single b (v b)) v := by
  set a : ι → ℝ := fun b => Real.exp (-(κ * d b₀ b)) with ha
  have hapos (b) : 0 < a b := Real.exp_pos _
  have hC : ContDiffAt ℝ 2 Ψ ζ := (hΨ.smooth.of_le (by norm_num)).contDiffAt
  set y : BondField ι := fun b => a b • v b with hy
  have hsingle (b) : (Pi.single b (v b) : BondField ι) = (a b)⁻¹ • (Pi.single b (y b) : BondField ι) := by
    rw [← Pi.single_smul, hy]
    simp only; rw [smul_smul, inv_mul_cancel₀ (hapos b).ne', one_smul]
  have block (u : BondField ι) (b : ι) : secondDeriv Ψ ζ (Pi.single b (u b)) u =
      ∑ j, secondDeriv Ψ ζ (Pi.single b (u b)) (Pi.single j (u j)) := by
    simp only [secondDeriv, ← map_sum, Finset.univ_sum_single]
  set Hm : ι → ι → ℝ := fun b b' => secondDeriv Ψ ζ (Pi.single b (y b)) (Pi.single b' (y b')) with hHm
  have hfl := hΨ.floor ζ hζ y
  have hker (b b') : |Hm b b'| ≤ K b b' * ‖y b‖ * ‖y b'‖ := hΨ.kernel ζ hζ b b' (y b) (y b')
  have hK0 := ConvexMeasures.LocalCovariance.kernel_nonneg hρ hΨ
  set Gk : ι → ι → ℝ := fun b b' => Real.exp (2 * κ * d b b') - 1 with hGk
  have hr (b) (b') : |a b / a b' - 1| ≤ Gk b b' := by
    simp only [ha, hGk, ← Real.exp_sub]; apply ExponentialPowerBounds.abs_exp_sub_one_le_of_abs_le
    obtain ⟨h₁, h₂⟩ := And.intro (hd.triangle b₀ b' b) (hd.triangle b₀ b b'); rw [hd.symm b' b] at h₁
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁ hκ, mul_le_mul_of_nonneg_left h₂ hκ]
  have hG0 (b b') : 0 ≤ Gk b b' := (abs_nonneg _).trans (hr b b')
  set Y := ∑ b, ‖y b‖ ^ 2 with hY
  have herr : |(∑ b, a b ^ 2 * secondDeriv Ψ ζ (Pi.single b (v b)) v) - secondDeriv Ψ ζ y y| ≤ m * Y := by
    have hrow := secondDeriv_sum_left Finset.univ hC (fun b => Pi.single b (y b)) y
    rw [Finset.univ_sum_single] at hrow
    rw [hrow]; simp only [block, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply FinitePowerEstimates.abs_sum_sum_le_of_row_bound (K := fun b b' => K b b' * Gk b b')
      (g := fun b => ‖y b‖) (fun b b' => mul_nonneg (hK0 b b') (hG0 b b'))
      (fun b b' => by simp only [hGk]; rw [hΨ.symm b b', hd.symm b b']) hΨ.standingConstraints
    intro b b'
    have he : a b ^ 2 * secondDeriv Ψ ζ (Pi.single b (v b)) (Pi.single b' (v b')) - Hm b b' =
        (a b / a b' - 1) * Hm b b' := by
      rw [hsingle, hsingle b']
      simp only [hHm, secondDeriv_eq_fderiv_fderiv hC, map_smul, _root_.smul_apply, smul_eq_mul]
      field_simp [(hapos b).ne', (hapos b').ne']
      <;> ring
    rw [he, abs_mul]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul (hr b b') (hker b b') (abs_nonneg _) (hG0 b b')
  rw [show ∑ b, a b ^ 2 * ‖v b‖ ^ 2 = Y by simp [hY, hy, norm_smul, mul_pow]]
  change 2 * m * Y ≤ secondDeriv Ψ ζ y y at hfl; linarith only [hfl, (abs_le.mp herr).1]
def ballPotential (ρ : ℝ) (p : ℝ → ℝ) (Ψ : BondField ι → ℝ) (η : BondField ι) : ℝ := (∑ b, p ‖η b‖) + Ψ η
theorem contDiffAt_ballPotential {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (hΨ : ContDiff ℝ 3 Ψ) (ζ : BondField ι) (hζ : ∀ b, ‖ζ b‖ < ρ) : ContDiffAt ℝ 2 (ballPotential ρ p Ψ) ζ := by
  refine ContDiffAt.add (ContDiffAt.sum fun b _ => ?_) (hΨ.of_le (by norm_num)).contDiffAt
  exact ContDiffAt.comp (g := fun z : BondVector => p ‖z‖) ζ (contDiffAt_cutoff_norm hρ hp (hζ b))
    (contDiff_apply ℝ (fun _ => BondVector) b).contDiffAt
theorem ballPotential_form_lower {ρ m κ : ℝ} {p : ℝ → ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ} {K : ι → ι → ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hp : IsCutoff ρ p) (hd : IsPseudoMetricOnBonds d) (hΨ : IsUniformlyConvexDecaying ρ m κ d Ψ K)
    (b₀ : ι) (ζ : BondField ι) (hζ : ∀ b, ‖ζ b‖ < ρ) (v : BondField ι) :
    m * ∑ b, Real.exp (-(κ * d b₀ b)) ^ 2 * ‖v b‖ ^ 2
      ≤ ∑ b, Real.exp (-(κ * d b₀ b)) ^ 2 * secondDeriv (ballPotential ρ p Ψ) ζ (Pi.single b (v b)) v := by
  refine le_trans (weighted_hessian_lower hρ hκ hd hΨ b₀ ζ hζ v) (Finset.sum_le_sum fun b _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp' (i) := contDiffAt_cutoff_norm hρ hp (hζ i)
  have hc : ContDiffAt ℝ 2 (fun z : BondField ι => ∑ i, p ‖z i‖) ζ := ContDiffAt.sum fun i _ =>
    ContDiffAt.comp (g := fun z : BondVector => p ‖z‖) ζ (hp' i) (contDiff_apply ℝ (fun _ => BondVector) i).contDiffAt
  have hC : ContDiffAt ℝ 2 Ψ ζ := (hΨ.smooth.of_le (by norm_num)).contDiffAt
  unfold ballPotential; rw [secondDeriv_add hc hC, secondDeriv_separable (ψ := fun z : BondVector => p ‖z‖) hp']
  exact le_add_of_nonneg_left (secondDeriv_cutoff_norm_nonneg hρ hp (hζ b) (v b))
theorem exists_ballPotential_lower {ρ : ℝ} {p : ℝ → ℝ} {Ψ : BondField ι → ℝ} (hρ : 0 < ρ) (hp : IsCutoff ρ p)
    (hΨ : Continuous Ψ) : ∃ Umin : ℝ, ∀ ζ : BondField ι, (∀ b, ‖ζ b‖ < ρ) → Umin ≤ ballPotential ρ p Ψ ζ := by
  have hS : IsCompact (Set.pi univ fun _ : ι => Metric.closedBall (0 : BondVector) ρ) :=
    isCompact_univ_pi fun _ => isCompact_closedBall 0 ρ
  obtain ⟨c, hc⟩ := hS.bddBelow_image hΨ.continuousOn; refine ⟨c, fun ζ hζ => ?_⟩
  have hl : c ≤ Ψ ζ := hc ⟨ζ, fun b _ => by simpa using (hζ b).le, rfl⟩
  exact hl.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun b _ => hp.nonneg_of_lt (norm_nonneg _) (hζ b)))

def coordEquiv (ι : Type) [Fintype ι] [DecidableEq ι] : (ι × Fin 3 → ℝ) ≃ₗ[ℝ] BondField ι where
  toFun y b := WithLp.toLp 2 fun i => y (b, i)
  invFun η j := η j.1 j.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
def coordCLE (ι : Type) [Fintype ι] [DecidableEq ι] : (ι × Fin 3 → ℝ) ≃L[ℝ] BondField ι :=
  (coordEquiv ι).toContinuousLinearEquiv
def coordMap (ι : Type) [Fintype ι] [DecidableEq ι] : (ι × Fin 3 → ℝ) →L[ℝ] BondField ι :=
  (coordCLE ι : (ι × Fin 3 → ℝ) →L[ℝ] BondField ι)
theorem coordMap_apply (y : ι × Fin 3 → ℝ) (b : ι) (i : Fin 3) : (coordMap ι y b) i = y (b, i) := rfl
theorem norm_sq_coordMap (y : ι × Fin 3 → ℝ) (b : ι) : ‖coordMap ι y b‖ ^ 2 = ∑ i, y (b, i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl
theorem exists_haar_scale : ∃ c : ℝ, 0 < c ∧ ∀ G : BondField ι → ℝ, ∫ y, G (coordMap ι y) = c * ∫ x, G x := by
  set μ : Measure (BondField ι) := (volume : Measure (ι × Fin 3 → ℝ)).map (coordCLE ι) with hμ
  have : μ.IsAddHaarMeasure := (coordCLE ι).isAddHaarMeasure_map volume
  refine ⟨(Measure.addHaarScalarFactor μ volume : ℝ), ?_, fun G => ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  · have e1 : ∫ x, G x ∂μ = ∫ y, G (coordMap ι y) := (coordCLE ι).toHomeomorph.measurableEmbedding.integral_map G
    rw [← e1]
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
    rw [integral_smul_nnreal_measure]; rfl
theorem coordDir_coordMap (b : ι) (i : Fin 3) :
    coordDir (coordMap ι) (b, i) = Pi.single b (EuclideanSpace.single i 1) := by
  unfold coordDir; funext b'; ext i'
  rw [coordMap_apply]
  by_cases h : b' = b <;> simp [Pi.single_apply, h]
theorem bondGradSq_eq (f : BondField ι → ℝ) (b : ι) (x : BondField ι) :
    bondGradSq Prod.fst (coordMap ι) f b x = bondGradNorm f b x ^ 2 := by
  unfold bondGradSq bondGradNorm
  rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [EuclideanSpace.basisFun_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, coordDir_coordMap,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
theorem form_in_coords {Φ : BondField ι → ℝ} {x : BondField ι} (hC : ContDiffAt ℝ 2 Φ x) (w : ι → ℝ) {m : ℝ}
    (hform : ∀ v : BondField ι, m * ∑ b, w b * ‖v b‖ ^ 2 ≤ ∑ b, w b * secondDeriv Φ x (Pi.single b (v b)) v)
    (ξ : ι × Fin 3 → ℝ) :
    m * ∑ j, w j.1 * ξ j ^ 2 ≤ ∑ j, ∑ i, w j.1 * secondDeriv Φ x (coordDir (coordMap ι) j) (coordDir (coordMap ι) i) * ξ j * ξ i := by
  set v : BondField ι := coordMap ι ξ with hv
  have hsingle (b) : (Pi.single b (v b) : BondField ι) = ∑ i, ξ (b, i) • coordDir (coordMap ι) (b, i) := by
    let L := ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b
    simp only [coordDir_coordMap]; change L (v b) = ∑ i, ξ (b, i) • L (EuclideanSpace.single i 1)
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v b)]
    simp [map_sum, hv, coordMap_apply]
  have hsum : v = ∑ j, ξ j • coordDir (coordMap ι) j := by
    rw [Fintype.sum_prod_type]; simp only [← hsingle, Finset.univ_sum_single]
  have hsq : ∑ b, w b * ‖v b‖ ^ 2 = ∑ j, w j.1 * ξ j ^ 2 := by
    rw [Fintype.sum_prod_type]; simp only [hv, norm_sq_coordMap, Finset.mul_sum]
  refine (congrArg (m * ·) hsq.symm).le.trans ((hform v).trans_eq ?_)
  rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsingle b, hsum, secondDeriv_sum_left _ hC, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondDeriv_eq_fderiv_fderiv hC, map_sum, _root_.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [secondDeriv_eq_fderiv_fderiv hC, map_smul, _root_.smul_apply, smul_eq_mul]; ring
theorem exists_weight_ratio {J : Type} [Fintype J] (Dk : ι → J → ℝ) (hD : ∀ b j, 0 < Dk b j) :
    ∃ Wr : ℝ, ∀ b i j, Dk b j ^ 2 ≤ Wr * Dk b i ^ 2 := by
  let ratio := fun a : ι × J × J => Dk a.1 a.2.2 ^ 2 / Dk a.1 a.2.1 ^ 2
  obtain ⟨Wr, hWr⟩ := (Set.finite_range ratio).bddAbove
  exact ⟨Wr, fun b i j => (div_le_iff₀ (sq_pos_of_pos (hD b i))).mp (hWr ⟨(b, i, j), rfl⟩)⟩
theorem ballDensity_eq_exp {ρ : ℝ} {p : ℝ → ℝ} {Ψ η : _} (hη : ∀ b : ι, ‖η b‖ < ρ) :
    ballDensity (cutoffFactor ρ p) Ψ η = Real.exp (-ballPotential ρ p Ψ η) := by
  rw [ballDensity, radialWeightProd, ballPotential, neg_add, ← Finset.sum_neg_distrib, Real.exp_add, Real.exp_sum]
  congr 1; exact Finset.prod_congr rfl fun b _ => by simp [cutoffFactor, hη b]
theorem ballDensity_eq_zero {ρ : ℝ} {p : ℝ → ℝ} {Ψ η : _} (hη : ∃ b : ι, ρ ≤ ‖η b‖) :
    ballDensity (cutoffFactor ρ p) Ψ η = 0 :=
  _root_.YangMills.Construction.ColdStepAtMirrorFrames.CutoffExpectation.density_eq_zero_off (fun hin => hη.elim fun b hb => (not_lt_of_ge hb) (hin b))
theorem tendsto_one_div_add_two : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
theorem exists_large_of_not_mem_halfOpenBox {ρ : ℝ} {y : ι × Fin 3 → ℝ} (hy : y ∉ halfOpenBox (ι × Fin 3) ρ) :
    ∃ b, ρ ≤ ‖coordMap ι y b‖ := by
  unfold halfOpenBox at hy; simp only [Set.mem_pi, mem_univ, forall_true_left, not_forall] at hy
  obtain ⟨j, hj⟩ := hy; refine ⟨j.1, ?_⟩
  refine le_trans (b := |y j|) (le_of_not_gt fun h => hj ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩) ?_
  exact PiLp.norm_apply_le (coordMap ι y j.1) j.2
theorem norm_le_of_mem_image_closedCube {ρ : ℝ} (hρ : 0 < ρ) {x : BondField ι}
    (hx : x ∈ coordMap ι '' closedCube (ι × Fin 3) ρ) (b : ι) : ‖x b‖ ≤ 2 * ρ := by
  obtain ⟨y, hy, rfl⟩ := hx; apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * ρ)).mp
  rw [norm_sq_coordMap]; refine (Finset.sum_le_card_nsmul _ _ (ρ ^ 2) fun i _ => ?_).trans ?_
  · exact sq_le_sq' (hy (b, i) (mem_univ _)).1 (hy (b, i) (mem_univ _)).2
  · norm_num [nsmul_eq_mul]; nlinarith [sq_nonneg ρ]
end

theorem ballCovarianceBound_holds : BallCovarianceBound := by
  intro ι _ _ ρ m κ d Ψ K p hρ hm hκ hp hd hΨ f g hf hg
  have hΨc : Continuous Ψ := hΨ.smooth.continuous; obtain ⟨Umin, hUmin⟩ := exists_ballPotential_lower hρ hp hΨc
  set U := ballPotential ρ p Ψ with hU
  set wf : ι → ι → ℝ := fun b₀ b => Real.exp (-(κ * d b₀ b)) ^ 2 with hwf
  have hex (N : ℕ) : ∃ Φ : BondField ι → ℝ, ContDiff ℝ 2 Φ ∧
      (∀ η : BondField ι, (∀ b, ‖η b‖ ≤ ρ * (1 - 1 / ((N : ℝ) + 2))) → |Φ η - U η| ≤ 1 / ((N : ℝ) + 1)) ∧
      (∀ η, Umin ≤ Φ η) ∧ (∀ η : BondField ι, (∃ b, ρ ≤ ‖η b‖) → (N : ℝ) ≤ Φ η) ∧
      (∀ b₀, ∀ η : BondField ι, (∀ b, ‖η b‖ ≤ 2 * ρ) → ∀ v : BondField ι,
        m * ∑ b, wf b₀ b * ‖v b‖ ^ 2 ≤ ∑ b, wf b₀ b * secondDeriv Φ η (Pi.single b (v b)) v) := by
    set t : ℝ := 1 / ((N : ℝ) + 2) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 :=
      ht.symm ▸ one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ N from by positivity])
    exact exists_convex_extension (ρ := ρ) (ρ₀ := ρ * (1 - t)) (r₀ := ρ * (1 - t / 2)) (r₁ := ρ * (1 - t / 3))
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hm (by positivity) wf
      (fun _ _ => by positivity) (contDiffAt_ballPotential hρ hp hΨ.smooth)
      (fun b₀ ζ hζ v => ballPotential_form_lower hρ hκ hp hd hΨ b₀ ζ hζ v) hUmin
  choose Φ hΦ2 hnear hlow hhigh hform using hex
  set D : BondField ι → ℝ := ballDensity (cutoffFactor ρ p) Ψ with hD
  have hpt (η) : Tendsto (fun N => Real.exp (-Φ N η)) atTop (𝓝 (D η)) := by
    by_cases hO : ∀ b, ‖η b‖ < ρ
    · rw [hD, ballDensity_eq_exp hO]
      have e1 : ∀ᶠ N : ℕ in atTop, ∀ b, ‖η b‖ ≤ ρ * (1 - 1 / ((N : ℝ) + 2)) := eventually_all.mpr fun b => by
        have h1 : Tendsto (fun N : ℕ => ρ * (1 - 1 / ((N : ℝ) + 2))) atTop (𝓝 (ρ * (1 - 0))) :=
          (tendsto_const_nhds.sub tendsto_one_div_add_two).const_mul ρ
        simp only [sub_zero, mul_one] at h1; exact h1.eventually_const_le (hO b)
      suffices e3 : Tendsto (fun N => Φ N η) atTop (𝓝 (U η)) from (Real.continuous_exp.tendsto _).comp e3.neg
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
        (e1.mono fun N hN => hnear N η hN) tendsto_one_div_add_atTop_nhds_zero_nat
    · push Not at hO; rw [hD, ballDensity_eq_zero hO]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_mono (fun N => hhigh N η hO) tendsto_natCast_atTop_atTop)
  set J := ι × Fin 3; have hEc : Continuous (coordMap ι) := (coordMap ι).continuous
  obtain ⟨c, hc0, hc⟩ := exists_haar_scale (ι := ι)
  have hoff (h : BondField ι → ℝ) : ∫ y in halfOpenBox J ρ, D (coordMap ι y) * h (coordMap ι y)
      = c * ∫ x, D x * h x := by
    rw [← hc fun x => D x * h x]; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [hD, ballDensity_eq_zero (exists_large_of_not_mem_halfOpenBox hy), zero_mul]
  have hI (h : BondField ι → ℝ) (hh : Continuous h) : Tendsto (fun N => ∫ y in halfOpenBox J ρ,
    Real.exp (-Φ N (coordMap ι y)) * h (coordMap ι y)) atTop (𝓝 (c * ∫ x, D x * h x)) := by
    rw [← hoff h]
    refine tendsto_integral_of_dominated_convergence (fun y => Real.exp (-Umin) * ‖h (coordMap ι y)‖) ?_
      ((integrableOn_halfOpenBox (hh.comp hEc) ρ).integrable.norm.const_mul _) ?_ ?_
    · exact fun N => (((Real.continuous_exp.comp ((hΦ2 N).continuous.comp hEc).neg).mul
        (hh.comp hEc))).aestronglyMeasurable
    · refine fun N => Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hlow N _))) (norm_nonneg _)
    · exact Eventually.of_forall fun y => (hpt (coordMap ι y)).mul_const _
  have hI1 := hI (fun _ => 1) continuous_const; simp only [mul_one] at hI1
  have hpos : 0 < c * ∫ x, D x := mul_pos hc0 (ConvexMeasures.LocalCovariance.integral_ballDensity_pos hρ
    (cutoffFactor_isRadialCutoff ρ p hρ hp) hΨc)
  have hMn (h : BondField ι → ℝ) (hh : Continuous h) :
      Tendsto (fun N => boxMean (coordMap ι) (Φ N) ρ h) atTop (𝓝 (ballExpectation (cutoffFactor ρ p) Ψ h)) := by
    have h1 := (hI h hh).div hI1 hpos.ne'
    have e : (fun x => D x * h x) = fun x => h x * D x := funext fun _ => mul_comm _ _
    rwa [mul_div_mul_left _ _ hc0.ne', e] at h1
  set Dk : ι → ι → ℝ := fun b b' => Real.exp (-(κ * d b b')) with hDk
  have hDk0 : ∀ b b', 0 < Dk b b' := fun _ _ => Real.exp_pos _
  have hDk1 (b) : Dk b b = 1 := by simp [hDk, hd.self]
  obtain ⟨Wr, hWr⟩ := exists_weight_ratio (J := J) (fun b j => Dk b j.1) (fun b j => hDk0 b j.1)
  have hbox (N : ℕ) : CovarianceEstimate Prod.fst (coordMap ι) Dk f g (boxMean (coordMap ι) (Φ N) ρ) m 0 := by
    refine box_covariance (hΦ2 N) hf hg hρ Prod.fst (coordMap ι) Dk hDk0 hDk1 Wr m hm hWr ?_
    exact @fun b x hx ξ => form_in_coords (hΦ2 N).contDiffAt (wf b)
      (hform N b x fun b' => norm_le_of_mem_image_closedCube hρ hx b') ξ
  have hfinal := covariance_limit (β := Prod.fst) (Em := coordMap ι) (D := Dk) (M := fun N => boxMean (coordMap ι)
    (Φ N) ρ) hf hg hm hMn tendsto_const_nhds (tendsto_const_nhds (x := (0 : ℝ))) (Eventually.of_forall hbox)
  have hgrad (u : BondField ι → ℝ) (b : ι) :
      bondGradSq Prod.fst (coordMap ι) u b = fun x => bondGradNorm u b x ^ 2 := funext (bondGradSq_eq u b)
  simpa only [CovarianceEstimate, add_zero, hgrad, hDk, ballL2Norm, ballCovariance] using hfinal
end YangMills.Construction.ColdStepAtMirrorFrames.GridBochner
end
