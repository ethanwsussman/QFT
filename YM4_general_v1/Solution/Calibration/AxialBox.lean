import Solution.Minimizers.AxialLadder  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.TorusFields  namespace AxialBox  variable {n : ℕ} {G : Type} [Group G]
-- Attach one bond to each path ending one site back.
private def shift (W : TorusSite n → Fin 4 → G) (j : Fin 4) (v : TorusSite n → G) (x : TorusSite n) : G := v (x - unitStep n j) * W (x - unitStep n j) j
private def sweep (W : TorusSite n → Fin 4 → G) (a : Fin 4 → ℕ) : List (Fin 4) → TorusSite n → G
  | [] => 1
  | j :: js => (shift W j)^[a j] (sweep W a js)
private theorem eq_sweep (W : TorusSite n → Fin 4 → G) {a b : Fin 4 → ℕ} {js : List (Fin 4)} (h : ∀ j ∈ js, a j = b j) : sweep W a js = sweep W b js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [sweep, sweep, h j (by simp), ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
variable (D : G → G → ℝ) (refl : ∀ u, D u u = 0) (tri : ∀ u v w, D u w ≤ D u v + D v w) (left : ∀ g u v, D (g*u) (g*v) = D u v) (right : ∀ g u v, D (u*g) (v*g) = D u v) (W : TorusSite n → Fin 4 → G) {t : ℝ} (ht : 0 ≤ t) (hW : ∀ x i j, D (W x i * W (x + unitStep n i) j) (W x j * W (x + unitStep n j) i) ≤ t)
include refl tri left right hW in
private theorem commute_le (i j : Fin 4) (v : TorusSite n → G) (m : ℕ) (x : TorusSite n) : D (shift W i ((shift W j)^[m] v) x) ((shift W j)^[m] (shift W i v) x) ≤ m*t := by
  induction m generalizing x with
  | zero => simp [refl]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; let u := (shift W j)^[m] v; refine (tri _ (shift W j (shift W i u) x) _).trans ?_; rw [Nat.cast_succ, add_mul, one_mul, add_comm ((m:ℝ)*t)]; refine add_le_add ?_ ?_
    · let y := x - unitStep n i - unitStep n j; change D (shift W i (shift W j u) x) _ ≤ _; unfold shift; rw [sub_right_comm x (unitStep n j), mul_assoc, mul_assoc, left]
      simpa only [y, sub_add_cancel, sub_add_eq_add_sub, add_sub_cancel_right] using hW y j i
    · unfold shift; rw [right]; exact ih _
include right in
private theorem move_le (i : Fin 4) (v w : TorusSite n → G) {b : ℝ} (h : ∀ x, D (v x) (w x) ≤ b) (m : ℕ) (x : TorusSite n) : D ((shift W i)^[m] v x) ((shift W i)^[m] w x) ≤ b := by
  induction m generalizing x with
  | zero => exact h x
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shift, shift, right]; exact ih _
include refl tri left right ht hW in
private theorem add_step {a : Fin 4 → ℕ} {d : ℕ} (ha : ∀ j, a j ≤ d) (js : List (Fin 4)) (nd : js.Nodup) (i : Fin 4) (hi : i ∈ js) (x : TorusSite n) : D (shift W i (sweep W a js) x) (sweep W (a + Pi.single i 1) js x) ≤ js.length*d*t := by
  induction js generalizing x with
  | nil => simp at hi
  | cons j js ih =>
    obtain ⟨hj,nd⟩ := List.nodup_cons.mp nd; rw [sweep, sweep, Pi.add_apply, List.length_cons, Nat.cast_succ]; by_cases e : j = i
    · subst j
      suffices hh : sweep W (a + Pi.single i 1) js = sweep W a js by rw [hh, Pi.single_eq_same, Function.iterate_succ_apply', refl]; positivity
      apply eq_sweep; intro l hl; simp [Pi.single_eq_of_ne (show l ≠ i by rintro rfl; contradiction)]
    · rw [Pi.single_eq_of_ne e, add_zero]; have h := commute_le D refl tri left right W hW i j (sweep W a js) (a j) x; refine (tri _ _ _).trans ((add_le_add h (move_le D right W j _ _ (ih nd (by simpa [Ne.symm e] using hi)) (a j) x)).trans ?_); rw [add_mul, one_mul, add_mul, add_comm]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ha j) ht)
private def offset [NeZero n] (z x : TorusSite n) (r : ℕ) (i : Fin 4) := (x i - z i + (r : ZMod n)).val
private theorem offset_le [NeZero n] (z : TorusSite n) (r : ℕ) (w : Fin 4 → ℤ) (hw : ∀ j, (w j).natAbs ≤ r) (j : Fin 4) : offset z (z + siteOfInt w) r j ≤ 2*r := by let k := (w j + r).toNat; have he : ((k:ℕ) : ℤ) = w j + r := (by dsimp [k]; have := hw j; omega); unfold offset; rw [Pi.add_apply, add_sub_cancel_left]; change ((w j : ZMod n) + (r:ZMod n)).val ≤ _; have hk : ((k:ℕ) : ZMod n) = (w j : ZMod n) + (r:ZMod n) := (by exact_mod_cast congrArg (fun a : ℤ => (a : ZMod n)) he); rw [← hk, ZMod.val_natCast]; exact (Nat.mod_le _ _).trans (by have := hw j; omega)
private theorem offset_next [NeZero n] (z x : TorusSite n) (r : ℕ) (hn : 2*r+1 < n) (hx : ∀ j, offset z x r j ≤ 2*r) (i : Fin 4) : offset z (x + unitStep n i) r = offset z x r + Pi.single i 1 := by
  funext j; by_cases h : j = i
  · { subst j; have hb : offset z x r i + 1 < n := (by have := hx i; omega); simp only [offset, Pi.add_apply, unitStep, Pi.single_eq_same, add_sub_right_comm]; rw [add_right_comm _ (1:ZMod n)]; simpa only [Nat.cast_add, Nat.cast_one, offset, ZMod.natCast_zmod_val] using (ZMod.val_natCast_of_lt hb) }; · { simp [offset, unitStep, Pi.single_eq_of_ne h] }
/- On a box smaller than one period there is a gauge for which each bond
based in the box is controlled by the uniform plaquette bound. -/
include refl tri left right ht hW in
theorem gauge [NeZero n] (z : TorusSite n) (r : ℕ) (hn : 2*r+1 < n) : ∃ g : TorusSite n → G, ∀ (w : Fin 4 → ℤ), (∀ j, (w j).natAbs ≤ r) → ∀ i : Fin 4, let x := z + siteOfInt w
      D (g x * W x i * (g (x + unitStep n i))⁻¹) 1 ≤ 8*r*t := by
  let js : List (Fin 4) := List.finRange 4; refine ⟨fun x => sweep W (offset z x r) js x, fun w hw i => ?_⟩; let x := z + siteOfInt w; have hx := offset_le z r w hw; have H := add_step D refl tri left right W ht hW hx js (List.nodup_finRange _) i (by simp [js]) (x + unitStep n i); dsimp only; rw [← offset_next z x r hn hx i, shift, add_sub_cancel_right] at H; rw [← right (sweep W (offset z (x+unitStep n i) r) js (x+unitStep n i)), inv_mul_cancel_right, one_mul]; exact H.trans_eq (by simp only [js, List.length_finRange, Nat.cast_mul, Nat.cast_ofNat]; ring)
