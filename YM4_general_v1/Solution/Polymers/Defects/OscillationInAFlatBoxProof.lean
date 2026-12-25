import Solution.Minimizers.Chains.HomotopyFormulaProof  import Solution.Foundations.Analysis.RealClamping  import Solution.Polymers.Chains.SecondVariationOfTheWilsonActionProof  set_option autoImplicit false
open scoped Quaternion Classical  noncomputable section  namespace YangMills.Construction.ShellFilling  open BlockAverages LatticeFractionalIntegration ShellOrthant ShellFilling  open LeastQuarticGauge (distOne distOne_nonneg mem_bondsOf mem_orientedPlaquettesOf)  namespace Interpolation
abbrev Site : Type := Lattice4
-- The product norm on the lattice is the largest absolute coordinate.
theorem step_norm_bounds (x : Site) (j : Fin 4) : |‖x + basisVector j‖ - ‖x‖| ≤ 1 := by have hstep : ‖basisVector j‖ = 1 := (by rw [basisVector, Pi.norm_single, Int.norm_eq_abs]; norm_num); have h := abs_norm_sub_norm_le (x + basisVector j) x; rwa [add_sub_cancel_left, hstep] at h
theorem isBeyondSupDist_iff {r : ℝ} (hr : 0 < r) (x : Site) : IsBeyondSupDist 0 r x ↔ r ≤ ‖x‖ := by simp only [IsBeyondSupDist, Pi.zero_apply, sub_zero, ← not_lt, pi_norm_lt_iff hr, Int.norm_eq_abs, not_forall]
theorem isWithinSupDist_iff (r : ℝ) (x : Site) : IsWithinSupDist 0 r x ↔ ‖x‖ ≤ r := by simp only [IsWithinSupDist, Pi.zero_apply, sub_zero, pi_norm_le_iff_of_nonempty, Int.norm_eq_abs]
theorem isInShellOrthant_univ_iff (l : ℝ) (hl : 0 < l) (x : Site) : IsInShellOrthant l Finset.univ x ↔ 1.1 * l ≤ ‖x‖ ∧ ‖x‖ ≤ 1.9 * l := by rw [← isBeyondSupDist_iff (r := 1.1 * l) (by positivity), ← isWithinSupDist_iff, and_comm]; simp only [IsInShellOrthant, IsBeyondSupDist, IsWithinSupDist, orthantLower, Pi.zero_apply, Finset.mem_univ, if_true, sub_zero, abs_le]
-- Both the radial cutoff and the slab interpolation use a clipped linear ramp.
def rampWeight (a d t : ℝ) : ℝ := min 1 (max 0 ((t - a) / d))
theorem rampWeight_nonneg (a d t : ℝ) : 0 ≤ rampWeight a d t := le_min zero_le_one (le_max_left _ _)
theorem rampWeight_le_one (a d t : ℝ) : rampWeight a d t ≤ 1 := min_le_left _ _
theorem rampWeight_eq_zero {a d t : ℝ} (hd : 0 < d) (ht : t ≤ a) : rampWeight a d t = 0 := by rw [rampWeight, max_eq_left (show (t - a) / d ≤ 0 from div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le), min_eq_right zero_le_one]
theorem rampWeight_eq_one {a d t : ℝ} (hd : 0 < d) (ht : a + d ≤ t) : rampWeight a d t = 1 := by have h : 1 ≤ (t - a) / d := (le_div_iff₀ hd).mpr (by linarith); exact min_eq_left (h.trans (le_max_right _ _))
theorem rampWeight_lipschitz (a : ℝ) {d : ℝ} (hd : 0 < d) (t t' : ℝ) : |rampWeight a d t - rampWeight a d t'| ≤ |t - t'| / d := by exact (abs_min_max_sub_le _ _ _ _).trans_eq (by rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hd])
theorem sum_indicator_le {α : Type} [DecidableEq α] (R B : Finset α) (f : α → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ R, (if b ∈ B then f b else 0) ≤ ∑ b ∈ B, f b := by rw [← Finset.sum_filter]; exact Finset.sum_le_sum_of_subset_of_nonneg (@fun b hb => (Finset.mem_filter.1 hb).2) fun b _ _ => hf b
theorem card_le_of_norm_le (l : ℝ) (hl : 100 ≤ l) (P : Finset Site) (hP : ∀ x ∈ P, ‖x‖ ≤ 1.9 * l) : (P.card : ℝ) ≤ (4 * l) ^ 4 := by
  let r := ⌊1.9 * l⌋₊; have hsub : P ⊆ centredCube (2 * r + 1) := @fun x hx => (centredCube_mem_of_side_eq (r := r) rfl).mpr fun i => by rw [← Int.natCast_natAbs, Int.ofNat_le]; apply Nat.le_floor; simpa only [Nat.cast_natAbs, Int.cast_abs, Int.norm_eq_abs] using (norm_le_pi_norm x i).trans (hP x hx)
  have h := Finset.card_le_card hsub; rw [centredCube_card_of_odd (⟨r, rfl⟩ : Odd (2 * r + 1))] at h; refine (Nat.cast_le.mpr h : (P.card : ℝ) ≤ ((2 * r + 1) ^ 4 : ℕ)).trans ?_; push_cast; have hr : (r : ℝ) ≤ 1.9 * l := Nat.floor_le (by linarith); exact pow_le_pow_left₀ (by positivity) (by linarith) 4
theorem sq_le_three_mul (g G u v : ℝ) (hg : 0 ≤ g) (h : g ≤ G + u + v) : g ^ 2 ≤ 3 * G ^ 2 + 3 * u ^ 2 + 3 * v ^ 2 := by nlinarith [(show g ^ 2 ≤ (G + u + v) ^ 2 from pow_le_pow_left₀ hg h 2), sq_nonneg (G - u), sq_nonneg (G - v), sq_nonneg (u - v)]
end Interpolation  end YangMills.Construction.ShellFilling  namespace YangMills.Construction.OrthantGluing  open LatticeFractionalIntegration BlockAverages ShellOrthant ShellFilling FlatBoxes  open YangMills.Construction.ShellFilling.Interpolation (Site sum_indicator_le rampWeight rampWeight_nonneg rampWeight_le_one rampWeight_eq_zero rampWeight_eq_one rampWeight_lipschitz)  open LeastQuarticGauge (distOne distOne_nonneg distOne_inv mem_bondsOf mem_orientedPlaquettesOf)
def slicePoint (i : Fin 4) (τ : ℤ) (x : Site) : Site := Function.update x i τ
theorem slicePoint_apply_self (i : Fin 4) (τ : ℤ) (x : Site) : slicePoint i τ x i = τ := by simp [slicePoint]
theorem slicePoint_apply_of_ne {i k : Fin 4} (τ : ℤ) (x : Site) (h : k ≠ i) : slicePoint i τ x k = x k := by simp [slicePoint, Function.update_of_ne h]
theorem slicePoint_add_basisVector_self (i : Fin 4) (τ : ℤ) (x : Site) : slicePoint i τ (x + basisVector i) = slicePoint i τ x := funext fun k => by by_cases hk : k = i <;> simp [slicePoint, Function.update_apply, StaircaseHomotopy.basisVector_apply, hk]
theorem slicePoint_add_basisVector_of_ne {i j : Fin 4} (τ : ℤ) (x : Site) (hj : j ≠ i) : slicePoint i τ (x + basisVector j) = slicePoint i τ x + basisVector j := funext fun k => by by_cases hk : k = i <;> simp [slicePoint, Function.update_apply, StaircaseHomotopy.basisVector_apply, hk, hj.symm]
theorem isInShellOrthant_slicePoint (l : ℝ) (hl : 0 < l) (s : Finset (Fin 4)) (i : Fin 4) (τ : ℤ) (hτ : |(τ : ℝ)| ≤ l / 2) (x : Site) (hx : IsInShellOrthant l s x) (hxi : |(x i : ℝ)| ≤ l / 2) : IsInShellOrthant l s (slicePoint i τ x) := by
  obtain ⟨h1, j, hj⟩ := hx; refine ⟨fun k => ?_, j, ?_⟩
  · by_cases hk : k = i
    · rw [hk, slicePoint_apply_self]; obtain ⟨hlo, hhi⟩ := abs_le.mp hτ; unfold orthantLower
      split <;> constructor <;> linarith
    · simpa only [slicePoint_apply_of_ne τ x hk] using h1 k
  · suffices hji : j ≠ i by rwa [slicePoint_apply_of_ne τ x hji]
    rintro rfl; linarith
theorem sum_comp_slicePoint_le (i : Fin 4) (τ : ℤ) (h : ℕ) (S Y : Finset Site) (F : Site → ℝ) (hF : ∀ x, 0 ≤ F x) (hS : ∀ x ∈ S, τ - h ≤ x i ∧ x i ≤ τ) (hY : ∀ x ∈ S, slicePoint i τ x ∈ Y) : ∑ x ∈ S, F (slicePoint i τ x) ≤ ((h : ℝ) + 1) * ∑ y ∈ Y, F y := by
  have hi : Set.InjOn (fun x : Site => (x i, slicePoint i τ x)) S := by
    intro a _ b _ hab
    -- Restore the coordinate recorded before slicing.
    simpa only [slicePoint, Function.update_idem, Function.update_eq_self] using congrArg (fun p : ℤ × Site => Function.update p.2 i p.1) hab
  have hbound := FinitePowerEstimates.sum_comp_le_of_injOn (B := Finset.Icc (τ - h) τ ×ˢ Y) (g := fun p => F p.2) hi (fun x hx => Finset.mem_product.2 ⟨Finset.mem_Icc.2 (hS x hx), hY x hx⟩) (fun p _ => hF p.2); refine hbound.trans_eq ?_; have hh : (τ + 1 - (τ - (h : ℤ))).toNat = h + 1 := (by omega); simp only [Finset.sum_product, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, hh, Nat.cast_add, Nat.cast_one]
theorem add_basisVector_apply (x : Site) (j i : Fin 4) : (x + basisVector j) i = x i + if i = j then 1 else 0 := by simp [StaircaseHomotopy.basisVector_apply]
theorem card_le_of_isInShellOrthant (l : ℝ) (hl : 100 ≤ l) (s : Finset (Fin 4)) (P : Finset Site) (hP : ∀ x, x ∈ P ↔ IsInShellOrthant l s x) : (P.card : ℝ) ≤ (4 * l) ^ 4 := by refine ShellFilling.Interpolation.card_le_of_norm_le l hl P fun x hx => (pi_norm_le_iff_of_nonempty x).mpr fun i => ?_; obtain ⟨h₁, h₂⟩ := ((hP x).1 hx).1 i; rw [Int.norm_eq_abs, abs_le]; unfold orthantLower at h₁; split at h₁ <;> constructor <;> linarith
theorem glued_bound_le (l : ℝ) (hl : 100 ≤ l) (h : ℕ) (hh1 : l / 8 ≤ (h : ℝ)) (hh2 : (h : ℝ) ≤ l / 8 + 1) (A C1 : ℝ) (hA0 : 0 ≤ A) (hC1p : 1 ≤ C1) (Pc : ℕ) (hcard : (Pc : ℝ) ≤ (4 * l) ^ 4) (E4 : ℝ) (hE4 : E4 = 64 * A ^ 4 / l) : 9 * A ^ 4 + 256 * (Pc : ℝ) * (4 * (C1 * A) / h) ^ 4 + 65536 * ((h : ℝ) + 1) * E4 ≤ ((1 + (9 + 256 * (128 * C1) ^ 4 + 65536 * 64)) * A) ^ 4 := by
  set Q : ℝ := 9 + 256 * (128 * C1) ^ 4 + 65536 * 64 with hQ; have hQ0 : 0 < Q := (by positivity); have hhR : (0 : ℝ) < h := (by linarith); have t1 : 256 * (Pc : ℝ) * (4 * (C1 * A) / h) ^ 4 ≤ 256 * (128 * C1) ^ 4 * A ^ 4 := (by rw [mul_assoc, mul_assoc]; refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) ?_) (by norm_num); rw [← mul_pow, ← mul_pow, ← mul_div_assoc]; refine pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hhR).mpr ?_) 4; linarith [mul_le_mul_of_nonneg_right hh1 (show 0 ≤ C1 * A by positivity)]); have t2 : 65536 * ((h : ℝ) + 1) * E4 ≤ 65536 * 64 * A ^ 4 := by
    rw [hE4]
    calc _ ≤ 65536 * l * (64 * A ^ 4 / l) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp
  rw [mul_pow]; have hpow : Q ≤ (1 + Q) ^ 4 := (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (by linarith) (by norm_num)); have hb := mul_le_mul_of_nonneg_right hpow (show 0 ≤ A ^ 4 by positivity); rw [hQ] at hb ⊢; linarith only [t1, t2, hb]
end YangMills.Construction.OrthantGluing  namespace YangMills.Construction  open LatticeFractionalIntegration BlockAverages ShellOrthant ShellFilling  namespace OrthantSymmetry
abbrev Site : Type := LatticeFractionalIntegration.Lattice4
open LeastQuarticGauge (distOne distOne_inv mem_bondsOf mem_orientedPlaquettesOf)
-- The change of basepoint under reflection depends on the direction.
section Reflection  variable (k : Fin 4)
def reflectCoord (x : Site) : Site := Function.update x k (-x k)
theorem reflectCoord_apply (x : Site) (m : Fin 4) : reflectCoord k x m = if m = k then -x k else x m := by simp [reflectCoord, Function.update_apply]
theorem reflectCoord_reflectCoord (x : Site) : reflectCoord k (reflectCoord k x) = x := by simp [reflectCoord, Function.update_idem]
theorem reflectCoord_add_basis_of_ne {j : Fin 4} (hj : j ≠ k) (x : Site) : reflectCoord k (x + basisVector j) = reflectCoord k x + basisVector j := funext fun m => by by_cases h : m = k <;> simp [reflectCoord_apply, StaircaseHomotopy.basisVector_apply, h, hj.symm]
theorem reflectCoord_add_basis_self (x : Site) : reflectCoord k (x + basisVector k) = reflectCoord k x - basisVector k := funext fun m => by
  by_cases h : m = k <;> simp [reflectCoord_apply, StaircaseHomotopy.basisVector_apply, h] <;> ring
/-- The lower endpoint of a reflected edge moves by one step in the reversed
    direction. Apply this twice, once for each pair of opposite sides of a square. -/
def edgeShift (i : Fin 4) := if i = k then basisVector k else 0
theorem reflected_pair (P : Site → Prop) (x : Site) (i : Fin 4) (hx : P (reflectCoord k x)) (hy : P (reflectCoord k (x + basisVector i))) : P (reflectCoord k x - edgeShift k i) ∧ P (reflectCoord k x - edgeShift k i + basisVector i) := by by_cases hi : i = k; · { subst i; simpa only [edgeShift, if_true, reflectCoord_add_basis_self, sub_add_cancel] using And.intro hy hx }; · { simpa only [edgeShift, hi, if_false, reflectCoord_add_basis_of_ne k hi, sub_zero] using And.intro hx hy }
variable {k}
def plaquetteImage (k : Fin 4) (p : Site × Fin 4 × Fin 4) : Site × Fin 4 × Fin 4 := (reflectCoord k p.1 - (edgeShift k p.2.1 + edgeShift k p.2.2), p.2)
def bondImage (k : Fin 4) (b : Site × Fin 4) : Site × Fin 4 := (reflectCoord k b.1 - (if b.2 = k then basisVector k else 0), b.2)
end Reflection
/-- The positive orthant of the shell is the union of four boxes with the same upper corner and a common inner cube. -/ theorem positive_orthant_boxes (l : ℝ) (hl : 100 ≤ l) : ∃ (T : ℤ) (r : ℕ) (A : Finset Site), 1 ≤ r ∧ A.Nonempty ∧ (∀ a ∈ A, ∀ i, T - ((8 * r : ℕ) : ℤ) ≤ a i ∧ a i ≤ T + 1 - r) ∧ ∀ x, IsInShellOrthant l ∅ x ↔ (∀ i, x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i := by
  let r : ℕ := ⌈l / 3⌉₊; let T := ⌊1.9 * l⌋; let lo := ⌈-(l / 2)⌉; let outer := ⌈1.1 * l⌉; let corner (j : Fin 4) : Site := fun i => if i = j then outer else lo; have hr : l / 3 ≤ (r : ℝ) := Nat.le_ceil _; have hr' : (r : ℝ) < l / 3 + 1 := Nat.ceil_lt_add_one (by positivity); have hlow : T - ((8 * r : ℕ) : ℤ) ≤ lo := by
    exact_mod_cast (show (T : ℝ) - 8 * r ≤ lo by
      unfold T lo
      linarith [Int.floor_le (1.9 * l), Int.le_ceil (-(l / 2))])
  have hcut : outer ≤ T + 1 - r := by
    exact_mod_cast (show (outer : ℝ) ≤ T + 1 - r by
      unfold T outer
      linarith [Int.ceil_lt_add_one (1.1 * l), Int.lt_floor_add_one (1.9 * l)])
  have hle : lo ≤ outer := Int.ceil_le_ceil (by linarith); refine ⟨T, r, Finset.univ.image corner, by exact_mod_cast (show (1 : ℝ) ≤ r by linarith), Finset.univ_nonempty.image corner, ?_, fun x => ?_⟩
  · intro a ha i; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha; unfold corner
    split <;> omega
  simp only [IsInShellOrthant, orthantLower, Finset.notMem_empty, if_false]; refine ⟨fun ⟨hx, j, hj⟩ => ?_, fun ⟨hx, a, ha, he⟩ => ?_⟩
  · refine ⟨fun i => Int.le_floor.mpr (hx i).2, corner j, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun i => ?_⟩
    unfold corner; split
    · subst i; apply Int.ceil_le.mpr
      rcases le_abs'.mp hj with h | h <;> linarith [(hx j).1]
    · exact Int.ceil_le.mpr (hx i).1
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha; refine ⟨fun i => ⟨Int.ceil_le.mp ?_, Int.le_floor.mp (hx i)⟩, j, ?_⟩
    · suffices hi : lo ≤ corner j i from hi.trans (he i)
      unfold corner
      split <;> omega
    · exact (Int.ceil_le.mp (show ⌈1.1 * l⌉ ≤ x j by simpa only [corner, if_true, outer] using he j)).trans (le_abs_self _)
end OrthantSymmetry  end YangMills.Construction  namespace YangMills.Construction.FlatBoxes  open LatticeFractionalIntegration LatticePaths BlockAverages
abbrev LatticeSite : Type := Lattice4
def cornerBox (c : LatticeSite) (n : Fin 4 → ℕ) : Finset LatticeSite := Fintype.piFinset fun j => Finset.Ico (c j) (c j + n j)
theorem mem_cornerBox {c : LatticeSite} {n : Fin 4 → ℕ} {x : LatticeSite} : x ∈ cornerBox c n ↔ ∀ j, c j ≤ x j ∧ x j < c j + n j := by simp [cornerBox, Fintype.mem_piFinset]
theorem card_cornerBox (c : LatticeSite) (n : Fin 4 → ℕ) : (cornerBox c n).card = ∏ j, n j := by simp [cornerBox, Fintype.card_piFinset]
-- Moving a box sum along short coordinate paths costs at most one bound per edge.
private theorem box_lipschitz (lo hi : LatticeSite) (F : LatticeSite → ℍ[ℝ]) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ c ∈ boxBetween lo hi, ∀ j, c + basisVector j ∈ boxBetween lo hi → dist (F c) (F (c + basisVector j)) ≤ B) (m : ℕ) (x y : LatticeSite) (hx : x ∈ boxBetween lo hi) (hy : y ∈ boxBetween lo hi) (h : ∀ j, x j - y j ≤ m ∧ y j - x j ≤ m) : dist (F x) (F y) ≤ (4 : ℝ) * m * B := by
  let P := fun v => v ∈ boxBetween lo hi; have walk (l : List PathStep) (a : LatticeSite) (hp : AllAlong P a l) : dist (F a) (F (endpoint a l)) ≤ l.length * B := by
    induction l generalizing a with
    | nil => simp [endpoint]
    | cons st r ih =>
      have hn := allAlong_head hp.2; rw [endpoint, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ), add_mul, one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add (show dist (F a) (F (a + FlatPairing.stepDisplacement st)) ≤ B by
        obtain ⟨i, d⟩ := st
        cases d
        · rw [dist_comm]; have e : a + FlatPairing.stepDisplacement (i, false) + basisVector i = a := (by simp [FlatPairing.stepDisplacement]); simpa only [e] using hF _ hn i (e.symm ▸ hp.1)
        · exact hF a hp.1 i hn) (ih _ hp.2))
  obtain ⟨hp, he⟩ := axisPath_spec (y - x) 1; have hs := allAlong_add (w := x) hp; have ht := endpoint_add 0 x (axisPath (y - x) 1); rw [zero_add] at hs ht; rw [he, sub_add_cancel] at ht; have hb := length_axisPath_le_of_bounds (y - x) 1 (M := m) fun j => by have := h j; rw [Pi.sub_apply]; omega
  rw [← ht]; refine (walk _ x (allAlong_mono (fun v hv => mem_boxBetween_iff.mpr fun j => ?_) hs)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hB); have h1 := mem_boxBetween_iff.mp hx j; have h2 := mem_boxBetween_iff.mp hy j; have h3 := hv j; simp only [Pi.sub_apply, min_le_iff, le_max_iff] at h3; omega
-- At each scale take cubes smaller by a factor 256. Each endpoint contributes
-- a quarter of the target error, leaving half for the translated sums.
theorem flatBoxOscillation : flatBoxOscillationStatement := by
  refine ⟨(4 * 4096) ^ 4, by norm_num, fun i n lo hi f w E hn hlo hside hE hw hb hs => ?_⟩; have osc (K : ℕ) (hK : 256 ^ K ≤ 256 * n) : ∀ x ∈ boxBetween lo hi, ∀ y ∈ boxBetween lo hi, (∀ j, x j - y j ≤ 8 * ((256 : ℤ) ^ K - 1) ∧ y j - x j ≤ 8 * ((256 : ℤ) ^ K - 1)) → dist (f x) (f y) ≤ 4096 * 4 ^ K * E := by
    induction K with
    | zero =>
      intro x hx y hy h; have : x = y := funext fun j => by have := h j; norm_num at this; omega
      rw [this, dist_self]; positivity
    | succ K ih =>
      rw [pow_succ] at hK; specialize ih (by omega); let r : ℕ := 4 ^ K; have hr : 256 ^ K = r ^ 4 := by rw [show (256 : ℕ) = 4 ^ 4 by norm_num, pow_right_comm]
      obtain ⟨hr4, hz⟩ := (show 0 < r ^ 4 by positivity), (show (256 : ℤ) ^ K = (r : ℤ) ^ 4 by exact_mod_cast hr); have hrn : (r : ℤ) ^ 4 ≤ n := (by exact_mod_cast (show r ^ 4 ≤ n by omega)); let L (j : Fin 4) : ℕ := if j = i then 1 else r ^ 4; let U := cornerBox 0 L; have card : U.card = r ^ 12 := (by unfold U; rw [card_cornerBox, ← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i)]; have e : ∏ j ∈ Finset.univ.erase i, L j = ∏ _j ∈ Finset.univ.erase i, r ^ 4 := Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj); rw [e, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp [L, ← pow_mul]); have card' : (U.card : ℝ) = (r : ℝ) ^ 12 := (by exact_mod_cast card); let top : LatticeSite := fun j => hi j + 1 - L j; let c (x : LatticeSite) : LatticeSite := fun j => min (x j) (top j); have inside (x) (hx : x ∈ boxBetween lo hi) : c x ∈ boxBetween lo top := by refine mem_boxBetween_iff.2 fun j => ⟨le_min (mem_boxBetween_iff.1 hx j).1 ?_, min_le_right _ _⟩; open Classical in exact if hj : j = i then (by simp [top, L, hj, hlo]) else (by have := hside j hj; simp [top, L, hj]; omega)
      have add (a) (ha : a ∈ boxBetween lo top) (u) (hu : u ∈ U) : a + u ∈ boxBetween lo hi := mem_boxBetween_iff.2 fun j => by have h1 := mem_boxBetween_iff.1 ha j; have h2 := mem_cornerBox.1 hu j; simp only [top, Pi.zero_apply, Pi.add_apply] at h1 h2 ⊢; omega
      let F (a : LatticeSite) := ∑ u ∈ U, f (a + u); have step (a) (ha : a ∈ boxBetween lo top) (j) (hj : a + basisVector j ∈ boxBetween lo top) : dist (F a) (F (a + basisVector j)) ≤ (r : ℝ) ^ 9 * E := by rw [dist_comm]; unfold F; exact (dist_sum_sum_le_of_le U (d := fun u => w (a + u)) (by intro u hu; rw [dist_eq_norm, add_right_comm a]; exact hb _ (add a ha u hu) j (by rw [add_right_comm]; exact add _ hj u hu))).trans (by have sum : ∑ u ∈ U, w (a + u) ^ 4 ≤ E ^ 4 := (FinitePowerEstimates.sum_comp_le_of_injOn (T := fun u => a + u) (g := fun z => w z ^ 4) (fun _ _ _ _ e => add_left_cancel e) (add a ha) (fun z _ => by positivity)).trans hs; exact FinitePowerEstimates.sum_le_of_card_and_sum_pow_le (p := 3) (fun u _ => hw (a + u)) (by positivity) card'.le sum (le_of_eq (by ring)))
      have near (x) (hx : x ∈ boxBetween lo hi) : dist ((U.card : ℝ) • f x) (F (c x)) ≤ U.card * (4096 * (r : ℝ) * E) := by
        rw [Nat.cast_smul_eq_nsmul, ← Finset.sum_const]; unfold F; refine (dist_sum_sum_le_of_le U (d := fun _ => 4096 * (r : ℝ) * E) ?_).trans_eq (by simp); intro u hu
        simpa only [r, Nat.cast_pow, Nat.cast_ofNat] using (ih x hx _ (add _ (inside x hx) u hu) (by
          intro j; have h1 := mem_boxBetween_iff.1 hx j; have h2 := mem_cornerBox.1 hu j; have h3 : (L j : ℤ) ≤ (r : ℤ) ^ 4 := by exact_mod_cast (show L j ≤ r ^ 4 by unfold L; split <;> omega)
          simp only [Pi.zero_apply] at h2; simp only [Pi.add_apply, c, top, hz]
          omega))
      intro x hx y hy h
      have mid := box_lipschitz lo top F ((r : ℝ) ^ 9 * E) (by positivity) step (2048 * r ^ 4) _ _ (inside x hx) (inside y hy) fun j => by have := h j; rw [pow_succ, hz] at this; simp only [c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; omega
      have d := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add (near x hx) mid) ((dist_comm _ _).le.trans (near y hy))); rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ U.card), ← dist_eq_norm, card'] at d; apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < r ^ 12 by positivity)).mp; refine d.trans_eq ?_; unfold r; push_cast; rw [pow_succ (4 : ℝ) K]; ring
  intro x hx y hy; let k := Nat.log 256 n; have h1 : 256 ^ k ≤ n := Nat.pow_log_le_self 256 (by omega); have h2 : (n : ℤ) < 256 ^ (k + 1) := by exact_mod_cast (show n < 256 ^ (k + 1) from Nat.lt_pow_succ_log_self (by norm_num) n)
  have d := osc (k + 1) (by rw [pow_succ]; omega) x hx y hy (by
    intro j; have hu := mem_boxBetween_iff.1 hx j; have hv := mem_boxBetween_iff.1 hy j; by_cases hj : j = i
    · subst j; omega
    · have := hside j hj; omega)
  rw [dist_eq_norm] at d; have hn' : (256 : ℝ) ^ k ≤ n := (by exact_mod_cast h1); refine (pow_le_pow_left₀ (norm_nonneg _) d 4).trans ?_; have e : ((4096 : ℝ) * 4 ^ (k + 1) * E) ^ 4 = (4 * 4096) ^ 4 * 256 ^ k * E ^ 4 := (by rw [pow_succ, show (256 : ℝ) = 4 ^ 4 by norm_num, ← pow_mul, mul_comm 4 k, pow_mul]; ring); rw [e]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (by positivity)
