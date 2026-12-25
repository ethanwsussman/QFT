import Solution.Polymers.Chains.WeightChains  set_option autoImplicit false
namespace YangMills.Construction.ShellSlices  open FlatBoxes ShellOrthant LatticeFractionalIntegration
theorem shellSliceOscillation (hO : flatBoxOscillationStatement) : shellSliceOscillationStatement := by
  classical
  obtain ⟨Cosc, hC, hosc⟩ := hO; refine ⟨256 * Cosc, by positivity, fun l s i τ Y f w E hl hτ hY hE hw hb hsum => ?_⟩
  have onBox (A B : Fin 4 → ℝ) (hlen : ∀ k, k ≠ i → 0.8 * l ≤ B k - A k ∧ B k - A k ≤ 3.8 * l)
    (hsub : ∀ x : Lattice4, x i = τ → (∀ k, k ≠ i → A k ≤ x k ∧ (x k : ℝ) ≤ B k) → x ∈ Y) (x y : Lattice4) (hxi : x i = τ) (hyi : y i = τ) (hx : ∀ k, k ≠ i → A k ≤ x k ∧ (x k : ℝ) ≤ B k) (hy : ∀ k, k ≠ i → A k ≤ y k ∧ (y k : ℝ) ≤ B k) : ‖f x - f y‖ ^ 4 ≤ Cosc * l * E ^ 4 := by
    let n := ⌊l / 2⌋₊; obtain ⟨hn1, hn2⟩ := (show (n : ℝ) ≤ l / 2 from Nat.floor_le (by linarith)), (show l / 2 < (n : ℝ) + 1 from Nat.lt_floor_add_one _); have hn3 : 2 ≤ n := Nat.le_floor (by push_cast; linarith); set lo : Lattice4 := fun k => if k = i then τ else ⌈A k⌉ with hlo; set hi : Lattice4 := fun k => if k = i then τ else ⌊B k⌋ with hhi; have hmem (z : Lattice4) : z ∈ boxBetween lo hi ↔ z i = τ ∧ ∀ k, k ≠ i → A k ≤ z k ∧ (z k : ℝ) ≤ B k := by rw [mem_boxBetween_iff]; refine ⟨fun h => (by have hτ := h i; simp only [hlo, hhi, if_true] at hτ; exact ⟨le_antisymm hτ.2 hτ.1, fun k hk => by simpa [hlo, hhi, hk, Int.ceil_le, Int.le_floor] using h k⟩), ?_⟩; · rintro ⟨h1,h2⟩ k; exact if hk : k = i then by simp [hlo,hhi,hk,h1] else by simpa [hlo,hhi,hk,Int.ceil_le,Int.le_floor] using h2 k hk
    have hbox : boxBetween lo hi ⊆ Y := fun {z} hz => ((hmem z).mp hz).elim (hsub z)
    refine (hosc i n lo hi f w E hn3 (by simp [hlo, hhi]) ?_ hE hw (fun z hz j hzj => hb z (hbox hz) j (hbox hzj)) ((Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => w z ^ 4) hbox fun z _ _ => by positivity).trans hsum)
      x ((hmem x).2 ⟨hxi, hx⟩) y ((hmem y).2 ⟨hyi, hy⟩)).trans (by gcongr; linarith)
    · intro j hj; simp only [hlo, hhi, hj, if_false]; obtain ⟨h1, h2⟩ := hlen j hj; have a1 := Int.floor_le (B j); have a2 := Int.lt_floor_add_one (B j); have a3 := Int.le_ceil (A j); have a4 := Int.ceil_lt_add_one (A j); constructor
      · exact_mod_cast (show (n : ℝ) ≤ ((⌊B j⌋ : ℤ) : ℝ) - (⌈A j⌉ : ℤ) + 1 by linarith)
      · exact_mod_cast (show ((⌊B j⌋ : ℤ) : ℝ) - (⌈A j⌉ : ℤ) + 1 ≤ 8 * (n : ℝ) by linarith)
  have slab (j : Fin 4) (x) (hx : x ∈ Y) (y) (hy : y ∈ Y)
      (hj : 1.1 * l ≤ |(x j : ℝ)|) (hxy : x j = y j) : ‖f x - f y‖ ^ 4 ≤ Cosc * l * E ^ 4 := by
    obtain ⟨⟨h1, -⟩, h2⟩ := (hY x).1 hx; have hj' : j ≠ i := by rintro rfl; rw [h2] at hj; linarith
    -- On their common exterior face, restrict the j-th interval alone.
    obtain ⟨a, b, hab, hax, hxb, inside⟩ : ∃ a b : ℝ, b - a = 0.8 * l ∧ a ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ b ∧ ∀ r : ℝ, a ≤ r → r ≤ b → (orthantLower l s j ≤ r ∧ r ≤ 1.9 * l) ∧ 1.1 * l ≤ |r| := by
      obtain ⟨hlow, hupp⟩ := h1 j; unfold orthantLower at hlow ⊢; rcases le_abs'.1 hj with h | h
      · refine ⟨-(1.9 * l), -(1.1 * l), by ring, ?_, by linarith, fun r ha hb => ⟨⟨?_, by linarith⟩, (show 1.1 * l ≤ -r by linarith).trans (neg_le_abs _)⟩⟩ <;> split_ifs at hlow ⊢ <;> linarith
      · exact ⟨1.1 * l, 1.9 * l, by ring, h, hupp, fun r ha hb => ⟨⟨by split_ifs <;> linarith, hb⟩, ha.trans (le_abs_self _)⟩⟩
    let A (k) := if k = j then a else orthantLower l s k; let B (k) := if k = j then b else 1.9 * l; have hpt (z) (hz : z ∈ Y) (hze : x j = z j) (k) (_ : k ≠ i) : A k ≤ z k ∧ (z k : ℝ) ≤ B k := by open Classical in exact if hk : k = j then (by simpa only [hk, A, B, if_true, ← hze] using And.intro hax hxb) else (by simpa only [A, B, hk, if_false] using ((hY z).1 hz).1.1 k)
    refine onBox A B ?_ ?_ x y h2 ((hY y).1 hy).2 (hpt x hx rfl) (hpt y hy hxy)
    · intro k _; unfold A B orthantLower
      split_ifs <;> constructor <;> linarith
    · intro z hzi hzk; obtain ⟨ha, hb'⟩ := hzk j hj'; simp only [A, B, if_true] at ha hb'; obtain ⟨hjz, hfar⟩ := inside _ ha hb'; refine (hY _).2 ⟨⟨fun k => ?_, j, hfar⟩, hzi⟩; by_cases hki : k = i
      · rw [hki,hzi,← h2]; exact h1 i
      open Classical in refine if hkj : k = j then hkj.symm ▸ hjz else ?_
      simpa only [A, B, hkj, if_false] using hzk k hki
  -- In dimension four there is a free coordinate distinct from the slice
  -- direction and from both exterior witnesses. Move both points to one
  -- common outer face in this coordinate, giving a chain of three slabs.
  intro x hx y hy; obtain ⟨j, hj⟩ := ((hY x).1 hx).1.2; obtain ⟨j', hj'⟩ := ((hY y).1 hy).1.2; obtain ⟨k, hki, hkj, hkj'⟩ := (by decide : ∀ i j j' : Fin 4, ∃ k, k ≠ i ∧ k ≠ j ∧ k ≠ j') i j j'; let a := ⌈1.1 * l⌉; have hfar : 1.1 * l ≤ |(a : ℝ)| := (Int.le_ceil _).trans (le_abs_self _); have ha : orthantLower l s k ≤ a ∧ (a : ℝ) ≤ 1.9 * l := by unfold orthantLower a; split <;> constructor <;> linarith [Int.le_ceil (1.1 * l), Int.ceil_lt_add_one (1.1 * l)]
  let z (u : Lattice4) := Function.update u k a; have hz (u) (hu : u ∈ Y) : z u ∈ Y := by
    obtain ⟨⟨hsu, -⟩, hui⟩ := (hY u).1 hu; refine (hY _).2 ⟨⟨fun m => ?_, k, by simpa [z] using hfar⟩, ?_⟩
    · open Classical in exact if hm : m = k then (by simpa [z, hm] using ha) else (by simpa [z, Function.update_of_ne hm] using hsu m)
    · simpa [z, Function.update_of_ne hki.symm] using hui
  have h₁ := slab j x hx (z x) (hz x hx) hj (by simp [z, Function.update_of_ne hkj.symm]); have h₂ := slab k (z x) (hz x hx) (z y) (hz y hy) (by simpa [z] using hfar) (by simp [z]); have h₃ := slab j' y hy (z y) (hz y hy) hj' (by simp [z, Function.update_of_ne hkj'.symm]); have htri := dist_triangle4 (f x) (f (z x)) (f (z y)) (f y); rw [dist_comm (f (z y)) (f y)] at htri; simp only [dist_eq_norm] at htri; refine (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans ?_; have h₄ := @BlockAverages.GeneratorMeans.add_pow_four_le_eight_mul ‖f x - f (z x)‖ ‖f (z x) - f (z y)‖; have h₅ := @BlockAverages.GeneratorMeans.add_pow_four_le_eight_mul (‖f x - f (z x)‖ + ‖f (z x) - f (z y)‖) ‖f y - f (z y)‖; linarith [show 0 ≤ Cosc * l * E ^ 4 by positivity]
