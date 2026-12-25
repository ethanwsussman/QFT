import Solution.Polymers.Chains.WeightChains  import Solution.Polymers.Chains.CurlOfTheTopAverageProof  set_option autoImplicit false
section  open scoped Quaternion Classical  noncomputable section  namespace YangMills.Construction.LeastQuarticGauge  open BlockAverages LatticeFractionalIntegration
-- Group
def distOne (g : UnitQuaternion) : ℝ := ‖(g : ℍ[ℝ]) - 1‖
theorem distOne_nonneg (g : UnitQuaternion) : 0 ≤ distOne g := norm_nonneg _
theorem distOne_one : distOne 1 = 0 := by simp [distOne]
theorem distOne_mul_le (g h : UnitQuaternion) : distOne (g * h) ≤ distOne g + distOne h := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_mul_sub_one_le
theorem distOne_inv (g : UnitQuaternion) : distOne g⁻¹ = distOne g := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_inv_sub_one
theorem distOne_conj (a g : UnitQuaternion) : distOne (a * g * a⁻¹) = distOne g := by apply _root_.YangMills.Construction.BlockAverages.norm_coe_conj_sub_one
-- Growth
structure LayerStep (P' P'' : Finset Lattice4) (i : Fin 4) : Prop where
  subset : P' ⊆ P''
  newShift : ∀ x ∈ P'', x ∉ P' → x + basisVector i ∈ P'
  oldShift : ∀ y ∈ P', ∀ j, y + basisVector j ∈ P'' → y + basisVector j ∈ P'
  newSide : ∀ x ∈ P'', x ∉ P' → ∀ j, j ≠ i → x + basisVector j ∉ P'
theorem mem_bondsOf {P : Finset Lattice4} {b : Lattice4 × Fin 4} : b ∈ bondsOf P ↔ b.1 ∈ P ∧ b.1 + basisVector b.2 ∈ P := by simp [bondsOf]
theorem mem_orientedPlaquettesOf {P : Finset Lattice4} {p : Lattice4 × Fin 4 × Fin 4} : p ∈ orientedPlaquettesOf P ↔ p.1 ∈ P ∧ p.2.1 ≠ p.2.2 ∧ p.1 + basisVector p.2.1 ∈ P ∧ p.1 + basisVector p.2.2 ∈ P ∧ p.1 + basisVector p.2.1 + basisVector p.2.2 ∈ P := by simp [orientedPlaquettesOf]
theorem sum_pow_four_le_sq_sum (A : Finset (Lattice4 × Fin 4 × Fin 4)) (f : Lattice4 × Fin 4 × Fin 4 → ℝ) : ∑ p ∈ A, f p ^ 4 ≤ (∑ p ∈ A, f p ^ 2) ^ 2 := by simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) from rfl] using Finset.sum_sq_le_sq_sum_of_nonneg (s := A) (f := fun p => f p ^ 2) (fun _ _ => sq_nonneg _)
-- Extension
theorem sum_comp_le_of_injOn {α β : Type} [DecidableEq β] (T : Finset α) (φ : α → β) (B : Finset β) (f : β → ℝ) (hf : ∀ u, 0 ≤ f u) (hinj : Set.InjOn φ T) (hin : ∀ a ∈ T, f (φ a) ≠ 0 → φ a ∈ B) : ∑ a ∈ T, f (φ a) ≤ ∑ u ∈ B, f u := by rw [← Finset.sum_filter_ne_zero]; refine FinitePowerEstimates.sum_comp_le_of_injOn (T := φ) (g := f) (fun _ ha _ hb he => hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 he) ?_ (fun u _ => hf u); exact fun a ha => hin a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
-- Calculus
theorem expUnit_inv (w : imaginaryQuaternions) : (expUnit w)⁻¹ = expUnit (-w) := (YangMills.Construction.BlockAverages.expUnit_line_neg w).symm
-- Curl
-- APriori
theorem sum_kernel_curl_pow_four_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C C4 : ℝ} (h4 : CubicPotentialBound C4) (P : Finset Lattice4) (H : Lattice4 × Fin 4 → Lattice4 × Fin 4 × Fin 4 → ℝ) (hH : ∀ b p, |H b p| ≤ C * cubicKernel (b.1 - p.1)) (u : Lattice4 × Fin 4 × Fin 4 → E) : ∑ b ∈ bondsOf P, ‖∑ p ∈ orientedPlaquettesOf P, H b p • u p‖ ^ 4 ≤ C ^ 4 * C4 * (∑ p ∈ orientedPlaquettesOf P, ‖u p‖ ^ 2) ^ 2 := by
  have labels {α : Type} [Fintype α] {D : Finset (Lattice4 × α)} (ha : Fintype.card α ≤ 16)
      (hd : ∀ p ∈ D, p.1 ∈ P) : BoundedMultiplicity D Prod.fst := ⟨P, fun f hf => by
    have sub : D ⊆ P ×ˢ (Finset.univ : Finset α) := fun p hp => Finset.mem_product.2 ⟨hd p hp, Finset.mem_univ _⟩; refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => f p.1) sub (fun p _ _ => hf _)).trans ?_; rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_; change (∑ _ : α, f y) ≤ 16 * f y; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (hf y)⟩
  have hP : BoundedMultiplicity (orientedPlaquettesOf P) Prod.fst := labels (by simp) (fun p hp => (mem_orientedPlaquettesOf.mp hp).1); have hB : BoundedMultiplicity (bondsOf P) Prod.fst := labels (by simp) (fun b hb => (mem_bondsOf.mp hb).1); rw [mul_assoc]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (h4 hP hB (fun p => ‖u p‖) (fun _ => norm_nonneg _)) (by positivity : 0 ≤ C ^ 4)); rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_; rw [← mul_pow, Finset.mul_sum]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (by rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hH b p) (norm_nonneg _)))) 4
-- Main
inductive LayerReachable : Finset Lattice4 → Prop
  | single (x : Lattice4) : LayerReachable {x}
  | grow (P' P'' : Finset Lattice4) (i : Fin 4) : LayerReachable P' → LayerStep P' P'' i →
      (∃ l c, 1 ≤ l ∧ IsFilledToward l c P'') → LayerReachable P''
open Classical
/-- Intersect the family of boxes with a cube grown downwards from the common
    upper corner. A direction in U has just gained its next layer. -/
theorem layerReachable_of_boxFamily (T : ℤ) {r m : ℕ} (hr : 1 ≤ r) (hm : m ≤ 40 * r) {A P : Finset Lattice4} (hA : A.Nonempty) (hb : ∀ a ∈ A, ∀ i, T - m ≤ a i ∧ a i ≤ T + 1 - r) (hP : ∀ x, x ∈ P ↔ (∀ i, x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i) : LayerReachable P := by
  let cut (n : ℕ) (U : Finset (Fin 4)) (i : Fin 4) := if i ∈ U then T - n - 1 else T - n; let R (n : ℕ) (U : Finset (Fin 4)) := (Fintype.piFinset fun i => Finset.Icc (cut n U i) T).filter fun x => ∃ a ∈ A, ∀ i, a i ≤ x i; have mem (n U x) : x ∈ R n U ↔ (∀ i, cut n U i ≤ x i ∧ x i ≤ T) ∧ ∃ a ∈ A, ∀ i, a i ≤ x i := (by simp only [R, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]); have step (n) (U : Finset (Fin 4)) (i : Fin 4) (hi : i ∉ U) : LayerStep (R n U) (R n (insert i U)) i := by
    have old (x) : x ∈ R n U ↔ x ∈ R n (insert i U) ∧ T - n ≤ x i := by
      have low (j) : cut n U j ≤ x j ↔ cut n (insert i U) j ≤ x j ∧ (j = i → T - n ≤ x i) := by by_cases h : j = i <;> simp [cut, h, hi] <;> omega
      simp only [mem, low, forall_and, forall_eq, and_assoc, and_left_comm, and_comm]
    have rise (x : Lattice4) (j k : Fin 4) : x j ≤ (x + basisVector k) j := by by_cases h : j = k <;> simp [basisVector,h]
    refine ⟨fun x hx => ((old x).mp hx).1, @fun x hx hn => ?_, @fun x hx j hj => (old _).mpr ⟨hj, ((old x).mp hx).2.trans (rise x i j)⟩, ?_⟩
    · have hl : x i < T - n := lt_of_not_ge fun h => hn ((old x).mpr ⟨hx, h⟩); obtain ⟨h, a, ha, hax⟩ := (mem _ _ _).mp hx
      exact (mem _ _ _).mpr ⟨fun j => (by have hj := h j; by_cases e : j = i <;> simp [cut, basisVector, e, hi] at hj ⊢ <;> omega), a, ha, fun j => (hax j).trans (rise x j i)⟩
    · intro x hx hn j hj hy; exact hn ((old x).mpr ⟨hx, by simpa [basisVector, Ne.symm hj] using ((old _).mp hy).2⟩)
  have reach (n : ℕ) (hn : n ≤ m) : LayerReachable (R n ∅) := by
    induction n with
    | zero =>
      suffices eq : R 0 ∅ = {fun _ => T} by rw [eq]; exact LayerReachable.single _
      ext x; simp [mem, cut, Finset.mem_singleton, ← le_antisymm_iff]; constructor
      · exact fun h => funext fun i => (h.1 i).symm
      rintro rfl; obtain ⟨a, ha⟩ := hA; exact ⟨fun _ => rfl, a, ha, fun i => (hb a ha i).2.trans (show T + 1 - r ≤ T by omega)⟩
    | succ n ih =>
      have grow (U : Finset (Fin 4)) : LayerReachable (R n U) := by
        induction U using Finset.induction_on with
        | empty => exact ih (by omega)
        | insert i U hi ihU =>
          let l := min (n + 1) r; have hl : 1 ≤ l := (by unfold l; omega); refine LayerReachable.grow _ _ i ihU (step n U i hi) ⟨l, fun _ => T + 1 - l, hl, isFilledToward_of_upperCorners l _ (cut n (insert i U)) T A hA ?_ ?_ ?_ ?_ ?_⟩
          · intro a ha j; have := (hb a ha j).2; unfold l; omega
          all_goals intros; unfold l; first | omega | unfold cut; split <;> omega
      have eq : R n Finset.univ = R (n + 1) ∅ := (by simp [R, cut, sub_sub]); exact eq ▸ grow Finset.univ
  simpa only [(show P = R m ∅ by ext x; rw [hP, mem]; exact ⟨fun ⟨hx, a, ha, h⟩ => (⟨fun i => ⟨by simpa [cut] using (hb a ha i).1.trans (h i), hx i⟩, a, ha, h⟩), fun ⟨h, ha⟩ => ⟨fun i => (h i).2, ha⟩⟩)] using reach m le_rfl
end YangMills.Construction.LeastQuarticGauge  end  end  noncomputable section  open scoped Quaternion  open NormedSpace  namespace YangMills.Construction.BlockAverages.WilsonSecondVariation  variable {F : BlockFrame} {j : ℕ}
def bondsAlongPath : F.Site j → List PathStep → List (F.Site j × Fin 4)
  | _, [] => []
  | x, st :: r => (if st.2 then (x, st.1) else (x - unitStep j st.1, st.1)) ::
      bondsAlongPath (x + stepDisplacement j st) r
def edge₁ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1, p.2.1)
def edge₂ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1 + unitStep j p.2.1, p.2.2)
def edge₃ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1 + unitStep j p.2.2, p.2.1)
def edge₄ (p : F.Site j × Fin 4 × Fin 4) : F.Site j × Fin 4 := (p.1, p.2.2)
theorem bondsAlongPath_boundary (p : F.Site j × Fin 4 × Fin 4) : bondsAlongPath p.1 [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)] = [edge₁ p, edge₂ p, edge₃ p, edge₄ p] := by have e3 : p.1 + unitStep j p.2.1 + unitStep j p.2.2 - unitStep j p.2.1 = p.1 + unitStep j p.2.2 := (by abel); simp [bondsAlongPath, stepDisplacement, edge₁, edge₂, edge₃, edge₄, e3, (show p.1 + unitStep j p.2.1 + unitStep j p.2.2 + -unitStep j p.2.1 - unitStep j p.2.2 = p.1 by abel)]
abbrev boundarySteps (p : F.Site j × Fin 4 × Fin 4) : List PathStep := [(p.2.1, true), (p.2.2, true), (p.2.1, false), (p.2.2, false)]
