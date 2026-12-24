import YangMills.Polymers.Contours.AMoveReadAtZero
import YangMills.Polymers.Frames.DerivativesOfAWeightedMean
open scoped Classical
noncomputable section
namespace YangMills.Construction.ParametricIntegral
open MeasureTheory Filter Topology
def ContDiffOnIntegralStatement : Prop := ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (k N : ℕ) (U : Set
    (Fin k → ℝ)) (F : α → (Fin k → ℝ) → ℝ) (g : α → ℝ), IsOpen U → Integrable g μ → (∀ a, ContDiffOn ℝ N (F a) U) →
    (∀ x ∈ U, AEStronglyMeasurable (fun a => F a x) μ) → (∀ a, ∀ j ≤ N, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (F a) x‖ ≤ g a) →
    ContDiffOn ℝ N (fun x => ∫ a, F a x ∂μ) U ∧ ∀ j ≤ N, ∀ x ∈ U, ∀ h : α → ℝ, Integrable h μ →
    (∀ a, ‖iteratedFDeriv ℝ j (F a) x‖ ≤ h a) → ‖iteratedFDeriv ℝ j (fun x => ∫ a, F a x ∂μ) x‖ ≤ ∫ a, h a ∂μ
theorem contDiffOnIntegralStatement_holds : ContDiffOnIntegralStatement := by
  intro α _ μ k N U F g hU hg hF hm hb
  obtain ⟨hcont, hder⟩ := ColdStepAtMirrorFrames.GibbsMeanDerivatives.contDiffOn_integral_of_integrable_bound
    μ hU g hg N ℝ (fun x a => F a x) hm (Eventually.of_forall hF) (Eventually.of_forall hb)
  refine ⟨hcont, fun j hj x hx h hh hbd => ?_⟩
  have hnonneg : 0 ≤ ∫ a, h a ∂μ := integral_nonneg fun a => (norm_nonneg _).trans (hbd a)
  refine ContinuousMultilinearMap.opNorm_le_bound hnonneg fun v => ?_; rw [(hder x hx j hj v).2]
  calc ‖∫ a, iteratedFDeriv ℝ j (F a) x v ∂μ‖ ≤ ∫ a, h a * ∏ i, ‖v i‖ ∂μ :=
        norm_integral_le_of_norm_le (hh.mul_const _) (Eventually.of_forall fun a =>
          ContinuousMultilinearMap.le_of_opNorm_le (hbd a) v)
    _ = _ := integral_mul_const _ _
end YangMills.Construction.ParametricIntegral

namespace YangMills.Construction.PolymerCumulant
open MeasureTheory Filter Topology
def bondWeightedIntegral {α ι β : Type} [MeasurableSpace α] (μ : Measure α) {k : ℕ} (bonds : Finset ι → Finset β)
    (d : Finset ι → α → ℝ) (K : α → (Fin k → ℝ) → ℝ) (M : β → α → (Fin k → ℝ) → ℝ) (X : Finset ι)
    (x : Fin k → ℝ) : ℝ := ∫ a, d X a * K a x * ∏ b ∈ bonds X, M b a x ∂μ
structure BondExpansion {α ι β : Type} [MeasurableSpace α] [DecidableEq ι] (μ : Measure α) {k : ℕ} (N : ℕ)
    (U : Set (Fin k → ℝ)) (x₀ : Fin k → ℝ) (block : β → ι) (all near : Finset β) (bonds : Finset ι → Finset β)
    (d : Finset ι → α → ℝ) (K : α → (Fin k → ℝ) → ℝ) (M : β → α → (Fin k → ℝ) → ℝ) (P Q κ : ℝ) : Prop where
  isOpen : IsOpen U
  center_mem : x₀ ∈ U
  mem_bonds : ∀ X b, b ∈ bonds X ↔ b ∈ all ∧ block b ∈ X
  integral_pos : ∀ X, ∀ x ∈ U, 0 < bondWeightedIntegral μ bonds d K M X x
  integral_le_two_mul_insert : ∀ X Y, bondWeightedIntegral μ bonds d K M X x₀ ≤
    2 * bondWeightedIntegral μ bonds d K M (insert Y X) x₀
  weight_nonneg : ∀ X a, 0 ≤ d X a
  weight_antitone : ∀ X Z a, Z ⊆ X → d X a ≤ d Z a
  kernel_nonneg : ∀ a, ∀ x ∈ U, 0 ≤ K a x
  kernel_contDiffOn : ∀ a, ContDiffOn ℝ N (K a) U
  kernel_iteratedFDeriv_le : ∀ a, ∀ i ≤ N, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (K a) x‖ ≤ P ^ i * K a x
  kernel_le_center : ∀ a, ∀ x ∈ U, K a x ≤ κ * K a x₀
  mark_nonneg : ∀ b ∈ all, ∀ a, ∀ x ∈ U, 0 ≤ M b a x
  mark_le_one : ∀ b ∈ all, ∀ a, ∀ x ∈ U, M b a x ≤ 1
  mark_contDiffOn : ∀ b ∈ all, ∀ a, ContDiffOn ℝ N (M b a) U
  mark_iteratedFDeriv_le : ∀ b ∈ near, ∀ a, ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ U, ‖iteratedFDeriv ℝ i (M b a) x‖ ≤ Q
  mark_eq_center : ∀ b ∈ all, b ∉ near → ∀ a, ∀ x ∈ U, M b a x = M b a x₀
  one_le_rate : 1 ≤ P
  one_le_markBound : 1 ≤ Q
open scoped Nat
section
variable {α ι β : Type} [MeasurableSpace α] [DecidableEq ι] {μ : Measure α} {k N : ℕ}
  {U : Set (Fin k → ℝ)} {τ₀ : Fin k → ℝ} {block : β → ι} {all near : Finset β}
  {bonds : Finset ι → Finset β} {w : Finset ι → α → ℝ} {K : α → (Fin k → ℝ) → ℝ}
  {M : β → α → (Fin k → ℝ) → ℝ} {P Q κ : ℝ}
def touchedBonds (T near : Finset β) {j : ℕ} (p : Sym (Option β) j) : Finset β :=
  (T ∩ near).filter fun b => Multiset.count (some b) (p : Multiset (Option β)) ≠ 0
theorem card_touchedBonds_le (T near : Finset β) {j : ℕ} (p : Sym (Option β) j) : (touchedBonds T near p).card ≤ j := by
  have h1 : (touchedBonds T near p).image some ⊆ (p : Multiset (Option β)).toFinset := fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp ((Finset.mem_filter.mp hb).2))
  rw [← Finset.card_image_of_injective _ (Option.some_injective β)]
  exact (Finset.card_le_card h1).trans ((Multiset.toFinset_card_le _).trans_eq Sym.card_coe)
theorem bondWeightedIntegral_le_two_pow_mul_union
    (h : BondExpansion μ N U τ₀ block all near bonds w K M P Q κ) (D B : Finset ι) :
    bondWeightedIntegral μ bonds w K M B τ₀ ≤ 2 ^ D.card * bondWeightedIntegral μ bonds w K M (B ∪ D) τ₀ := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert Y D hY ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem hY, pow_succ]
    have := h.integral_le_two_mul_insert (B ∪ D) Y
    rw [mul_assoc]; exact ih.trans (mul_le_mul_of_nonneg_left this (by positivity))
theorem integrable_bondIntegrand (h : BondExpansion μ N U τ₀ block all near bonds w K M P Q κ)
    (A : Finset ι) {τ : Fin k → ℝ} (hτ : τ ∈ U) : Integrable (fun a => w A a * K a τ * ∏ b ∈ bonds A, M b a τ) μ :=
  Integrable.of_integral_ne_zero (h.integral_pos A τ hτ).ne'
theorem sum_sym_countPerms_eq_pow {γ : Type} [DecidableEq γ] (u : Finset γ) (j : ℕ) :
    ∑ p ∈ u.sym j, (((p : Multiset γ).countPerms : ℕ) : ℝ) = (u.card : ℝ) ^ j := by
  simpa using (Finset.sum_pow (s := u) (x := fun _ => (1 : ℝ)) j).symm
theorem norm_iteratedFDeriv_const_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 0 ≤ c) {f : E → ℝ} {j : ℕ} {τ : E} (hf : ContDiffAt ℝ j f τ) :
    ‖iteratedFDeriv ℝ j (fun σ => c * f σ) τ‖ = c * ‖iteratedFDeriv ℝ j f τ‖ := by
  have := iteratedFDeriv_const_smul_apply' (a := c) hf; simp only [smul_eq_mul] at this
  rw [this, norm_smul, Real.norm_of_nonneg hc]
/-- Leibniz leaves a marked integrand on all blocks not hit by a derivative.
We may keep any subset of those blocks. Keeping none gives an integrable
majorant on U, and keeping all of them gives the relative bound at the centre. -/
theorem norm_iteratedFDeriv_kernel_mul_prod_le (h : BondExpansion μ N U τ₀ block all near bonds w K M P Q κ)
    (a : α) {B : ℝ} (hB : 0 ≤ B) {J : (Fin k → ℝ) → ℝ} (hJ : ContDiffOn ℝ N J U)
    (hjJ : ∀ i ≤ N, ∀ σ ∈ U, ‖iteratedFDeriv ℝ i J σ‖ ≤ P ^ i * (B * K a σ))
    {A D : Finset ι} (hD : D ⊆ A) {τ : Fin k → ℝ} (hτ : τ ∈ U) {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun σ => w A a * J σ * ∏ b ∈ bonds A, M b a σ) τ‖ ≤
      B * ∑ p ∈ (Finset.insertNone (bonds A ∩ near)).sym j, ((p : Multiset (Option β)).countPerms : ℝ) *
        ((P * Q) ^ j * (let X := D \ (touchedBonds (bonds A) near p).image block;
                       w X a * K a τ * ∏ b ∈ bonds X, M b a τ)) := by
  set T := bonds A; set S := T ∩ near
  have hT : T ⊆ all := fun b hb => ((h.mem_bonds A b).mp hb).1
  let C := w A a * ∏ b ∈ T \ near, M b a τ
  have hn (b) (hb : b ∈ T) := h.mark_nonneg b (hT hb) a τ hτ
  have hC : 0 ≤ C := mul_nonneg (h.weight_nonneg _ _) (Finset.prod_nonneg fun b hb => hn b (Finset.mem_sdiff.mp hb).1)
  let f : Option β → (Fin k → ℝ) → ℝ := fun x => Option.elim x (fun σ => C * J σ) (fun b => M b a)
  have hf (x) (hx : x ∈ Finset.insertNone S) : ContDiffOn ℝ N (f x) U := by
    cases x with
    | none => exact contDiffOn_const.mul hJ
    | some b => exact h.mark_contDiffOn b (hT (Finset.mem_inter.mp (show b ∈ S by simpa using hx)).1) a
  have he : Set.EqOn (fun σ => w A a * J σ * ∏ b ∈ T, M b a σ)
      (fun σ => ∏ x ∈ Finset.insertNone S, f x σ) U := fun ⦃σ⦄ hσ => by
    have hfar : ∏ b ∈ T \ near, M b a σ = ∏ b ∈ T \ near, M b a τ := Finset.prod_congr rfl fun b hb =>
      let g := h.mark_eq_center b (hT (Finset.mem_sdiff.mp hb).1) (Finset.mem_sdiff.mp hb).2 a
      (g σ hσ).trans (g τ hτ).symm
    change w A a * J σ * ∏ b ∈ T, M b a σ = ∏ x ∈ Finset.insertNone S, f x σ
    rw [← Finset.prod_inter_mul_prod_sdiff T near, hfar, Finset.prod_insertNone]
    change _ = C * J σ * ∏ b ∈ T ∩ near, M b a σ; unfold C; ring
  rw [← iteratedFDerivWithin_of_isOpen j h.isOpen hτ, iteratedFDerivWithin_congr he hτ, Finset.mul_sum]
  refine (norm_iteratedFDerivWithin_prod_le hf h.isOpen.uniqueDiffOn hτ (n := j) (by exact_mod_cast hj)).trans
    (Finset.sum_le_sum fun p _ => ?_)
  have hP := h.one_le_rate; have hQ := h.one_le_markBound
  have hK := h.kernel_nonneg a τ hτ
  have hc (x) : Multiset.count x (p : Multiset (Option β)) ≤ j := (Multiset.count_le_card _ _).trans_eq Sym.card_coe
  set t := touchedBonds T near p; set X := D \ t.image block
  have hsub : bonds X ⊆ T \ t := fun b hb => by
    obtain ⟨hb, hh⟩ := (h.mem_bonds _ b).mp hb; obtain ⟨hd, hbt⟩ := Finset.mem_sdiff.mp hh
    exact Finset.mem_sdiff.mpr ⟨(h.mem_bonds A b).mpr ⟨hb, hD hd⟩, fun x => hbt (Finset.mem_image_of_mem _ x)⟩
  have hle : ∏ b ∈ T \ t, M b a τ ≤ ∏ b ∈ bonds X, M b a τ := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    (fun b hb => hn b (Finset.mem_sdiff.mp hb).1) fun b hb _ => h.mark_le_one b (hT (Finset.mem_sdiff.mp hb).1) a τ hτ
  have h1 : ‖iteratedFDerivWithin ℝ (Multiset.count none (p : Multiset (Option β))) (f none) U τ‖ ≤
      C * (P ^ j * (B * K a τ)) := by
    have hh := (hc none).trans hj; rw [iteratedFDerivWithin_of_isOpen _ h.isOpen hτ]
    refine (norm_iteratedFDeriv_const_mul hC ((hJ.of_le (by exact_mod_cast hh)).contDiffAt
      (h.isOpen.mem_nhds hτ))).trans_le (mul_le_mul_of_nonneg_left ((hjJ _ hh τ hτ).trans ?_) hC)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (hc none)) (by positivity)
  have h2 : ∏ b ∈ S, ‖iteratedFDerivWithin ℝ (Multiset.count (some b) (p : Multiset (Option β)))
      (f (some b)) U τ‖ ≤
      ∏ b ∈ S, (if Multiset.count (some b) (p : Multiset (Option β)) ≠ 0 then Q else M b a τ) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b hb => ?_
    rw [iteratedFDerivWithin_of_isOpen _ h.isOpen hτ]; split_ifs with hne
    · exact h.mark_iteratedFDeriv_le b (Finset.mem_inter.mp hb).2 a _
        (Nat.one_le_iff_ne_zero.mpr hne) ((hc _).trans hj) τ hτ
    · rw [not_not.mp hne, norm_iteratedFDeriv_zero]
      exact (Real.norm_of_nonneg (hn b (Finset.mem_inter.mp hb).1)).le
  rw [Finset.prod_ite, Finset.prod_const] at h2
  have hs : S.filter (fun b => ¬ Multiset.count (some b) (p : Multiset (Option β)) ≠ 0) = (T \ t) ∩ near := by
    ext b; simp [t, touchedBonds, S]; grind
  have ht : (T \ t) \ near = T \ near := by ext b; simp [t, touchedBonds]; grind
  rw [← Finset.prod_inter_mul_prod_sdiff (T \ t) near, ht, ← hs] at hle
  have hpow : Q ^ t.card ≤ Q ^ j := pow_le_pow_right₀ hQ (card_touchedBonds_le T near p)
  have hw := h.weight_antitone A X a (Finset.sdiff_subset.trans hD)
  have hx := h.weight_nonneg X a; have hw₀ := h.weight_nonneg A a
  have hp := Finset.prod_nonneg fun b hb => hn b (Finset.mem_sdiff.mp (show b ∈ T \ near from hb)).1
  have hq := Finset.prod_nonneg fun b hb => hn b (Finset.mem_inter.mp (Finset.mem_filter.mp (show b ∈ S.filter
    (fun b => ¬ Multiset.count (some b) (p : Multiset (Option β)) ≠ 0) from hb)).1).1
  rw [Finset.prod_insertNone]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (by positivity)) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm B]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold C; rw [mul_pow]
  -- Group the two products of untouched marks before dropping unneeded blocks.
  refine le_trans (b := B * (P ^ j * Q ^ t.card * (w A a * K a τ *
    ((∏ b ∈ S.filter (fun b => ¬ Multiset.count (some b) (p : Multiset (Option β)) ≠ 0), M b a τ) *
      ∏ b ∈ T \ near, M b a τ)))) (le_of_eq ?_) ?_
  · ring_nf; rfl
  · dsimp only
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_right hw hK) hle (by positivity) (by positivity))
      (by positivity) (by positivity)) hB
theorem bondWeightedIntegral_contDiffOn_and_iteratedFDeriv_le
    (h : BondExpansion μ N U τ₀ block all near bonds w K M P Q κ)
    (hD : ParametricIntegral.ContDiffOnIntegralStatement) (A : Finset ι)
    {B : ℝ} (hB : 0 ≤ B) {J : α → (Fin k → ℝ) → ℝ} (hJ : ∀ a, ContDiffOn ℝ N (J a) U)
    (hjJ : ∀ a, ∀ i ≤ N, ∀ σ ∈ U, ‖iteratedFDeriv ℝ i (J a) σ‖ ≤ P ^ i * (B * K a σ))
    (hmeas : ∀ σ ∈ U, AEStronglyMeasurable (fun a => w A a * J a σ * ∏ b ∈ bonds A, M b a σ) μ) :
    ContDiffOn ℝ N (bondWeightedIntegral μ bonds w J M A) U ∧ ∀ j ≤ N,
      ‖iteratedFDeriv ℝ j (bondWeightedIntegral μ bonds w J M A) τ₀‖ ≤
        (((near.card : ℝ) + 1) * (2 * P * Q)) ^ j * (B * bondWeightedIntegral μ bonds w K M A τ₀) := by
  have hU := h.isOpen
  have hP0 : 0 ≤ P := by linarith [h.one_le_rate]
  have hQ0 : 0 ≤ Q := by linarith [h.one_le_markBound]
  set T := bonds A with hTdef
  have hTall : T ⊆ all := fun b hb => ((h.mem_bonds A b).mp hb).1
  have hbot : bonds ∅ = ∅ := by ext b; simp [h.mem_bonds]
  have hcardU (j) : (((Finset.insertNone (T ∩ near)).card : ℕ) : ℝ) ^ j ≤ ((near.card : ℝ) + 1) ^ j := by
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ j; rw [Finset.card_insertNone]
    exact_mod_cast Nat.succ_le_succ (Finset.card_le_card Finset.inter_subset_right : (T ∩ near).card ≤ near.card)
  set W : ℝ := (((near.card : ℝ) + 1) * (P * Q)) with hW
  have hW1 : 1 ≤ W := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (one_le_mul_of_one_le_of_one_le h.one_le_rate h.one_le_markBound)
  let g : α → ℝ := fun a => W ^ N * (κ * (w ∅ a * K a τ₀))
  have hg : Integrable g μ := by
    have := integrable_bondIntegrand h ∅ h.center_mem
    simp only [hbot, Finset.prod_empty, mul_one] at this; exact (this.const_mul κ).const_mul _
  have hbound (a) (j) (hj : j ≤ N) (σ) (hσ : σ ∈ U) :
      ‖iteratedFDeriv ℝ j (fun σ => w A a * J a σ * ∏ b ∈ T, M b a σ) σ‖ ≤ B * g a := by
    refine (norm_iteratedFDeriv_kernel_mul_prod_le h a hB (hJ a) (hjJ a) (Finset.empty_subset A) hσ hj).trans ?_
    simp only [Finset.empty_sdiff, hbot, Finset.prod_empty, mul_one, ← Finset.sum_mul, sum_sym_countPerms_eq_pow]
    have hK0 := h.kernel_nonneg a σ hσ; have hw := h.weight_nonneg ∅ a
    refine mul_le_mul_of_nonneg_left ?_ hB
    calc _ ≤ W ^ j * (w ∅ a * K a σ) := by
            rw [hW, mul_pow ((near.card : ℝ) + 1), mul_assoc]
            exact mul_le_mul_of_nonneg_right (hcardU j) (by positivity)
         _ ≤ W ^ N * (w ∅ a * (κ * K a τ₀)) := by
            exact mul_le_mul (pow_le_pow_right₀ hW1 hj) (mul_le_mul_of_nonneg_left
              (h.kernel_le_center a σ hσ) hw) (by positivity) (by positivity)
         _ = g a := by unfold g; ring
  have hsmF (a) : ContDiffOn ℝ N (fun σ => w A a * J a σ * ∏ b ∈ T, M b a σ) U := by
    exact (contDiffOn_const.mul (hJ a)).mul (contDiffOn_prod fun b hb => h.mark_contDiffOn b (hTall hb) a)
  obtain ⟨c1, c2⟩ := hD μ k N U (fun a σ => w A a * J a σ * ∏ b ∈ T, M b a σ) (fun a => B * g a) hU (hg.const_mul B) hsmF hmeas hbound
  refine ⟨c1, fun j hj => ?_⟩
  let A' : Sym (Option β) j → Finset ι := fun p => A \ (touchedBonds T near p).image block
  let G : Sym (Option β) j → α → ℝ := fun p a => w (A' p) a * K a τ₀ * ∏ b ∈ bonds (A' p), M b a τ₀
  let hh : α → ℝ := fun a => ∑ p ∈ (Finset.insertNone (T ∩ near)).sym j,
    ((p : Multiset (Option β)).countPerms : ℝ) * ((P * Q) ^ j * G p a)
  have hGint (p) : Integrable (G p) μ := integrable_bondIntegrand h (A' p) h.center_mem
  have hhint : Integrable hh μ := integrable_finsetSum _ fun p _ => ((hGint p).const_mul _).const_mul _
  have hhb (a) : ‖iteratedFDeriv ℝ j (fun σ => w A a * J a σ * ∏ b ∈ T, M b a σ) τ₀‖ ≤ B * hh a := by
    exact norm_iteratedFDeriv_kernel_mul_prod_le h a hB (hJ a) (hjJ a) (Finset.Subset.refl A) h.center_mem hj
  have hfin := c2 j hj τ₀ h.center_mem (fun a => B * hh a) (hhint.const_mul B) hhb
  have hint : ∫ a, hh a ∂μ = ∑ p ∈ (Finset.insertNone (T ∩ near)).sym j, ((p : Multiset (Option β)).countPerms : ℝ) *
        ((P * Q) ^ j * bondWeightedIntegral μ bonds w K M (A' p) τ₀) := by
    simp only [hh]; rw [integral_finsetSum _ fun p _ => ((hGint p).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul, integral_const_mul]; rfl
  have hZ0 : 0 < bondWeightedIntegral μ bonds w K M A τ₀ := h.integral_pos A τ₀ h.center_mem
  have hAp (p) : bondWeightedIntegral μ bonds w K M (A' p) τ₀ ≤ 2 ^ j * bondWeightedIntegral μ bonds w K M A τ₀ := by
    have e1 := bondWeightedIntegral_le_two_pow_mul_union h (A ∩ (touchedBonds T near p).image block) (A' p)
    unfold A' at e1; rw [Finset.sdiff_union_inter] at e1
    have e3 : (A ∩ (touchedBonds T near p).image block).card ≤ j :=
      (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_image_le.trans (card_touchedBonds_le T near p))
    exact e1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) e3) hZ0.le)
  refine hfin.trans ?_
  rw [integral_const_mul, hint, mul_left_comm _ B (bondWeightedIntegral μ bonds w K M A τ₀)]
  refine mul_le_mul_of_nonneg_left ?_ hB
  refine (Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAp p) (by positivity)) (Nat.cast_nonneg _)).trans ?_
  rw [← Finset.sum_mul, sum_sym_countPerms_eq_pow]
  calc _ ≤ (((near.card : ℝ) + 1) ^ j) * ((P * Q) ^ j * (2 ^ j * bondWeightedIntegral μ bonds w K M A τ₀)) :=
        mul_le_mul_of_nonneg_right (hcardU j) (by positivity)
    _ = _ := by simp only [mul_pow]; ring
end
/-- Scaling a positive denominator to one makes the jet constant independent
of its value. We use this for both logarithms and reciprocals. -/
theorem normalized_comp_jets {k N : ℕ} {U : Set (Fin k → ℝ)} {x : Fin k → ℝ}
    {f : (Fin k → ℝ) → ℝ} {g : ℝ → ℝ} {D : ℝ} (hU : IsOpen U) (hx : x ∈ U) (hf : ContDiffOn ℝ N f U)
    (hg : ContDiffOn ℝ N g (Set.Ioi 0)) (hp : ∀ y ∈ U, 0 < f y) (hj : ∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ D ^ j * f x) :
    let w := fun y => (f x)⁻¹ * f y
    ContDiffOn ℝ N (g ∘ w) U ∧ ∀ j ≤ N, ‖iteratedFDerivWithin ℝ j (g ∘ w) U x‖ ≤
      N ! * (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) 1‖) * D ^ j := by
  intro w; have hz := hp x hx; have hw : ContDiffOn ℝ N w U := contDiffOn_const.mul hf
  have hmap : Set.MapsTo w U (Set.Ioi 0) := fun y hy => mul_pos (inv_pos.mpr hz) (hp y hy)
  have hscale (i) (hi : i ≤ N) : ‖iteratedFDerivWithin ℝ i w U x‖ ≤ D ^ i := by
    have ht := (hf.of_le (show (i : WithTop ℕ∞) ≤ N by exact_mod_cast hi)).contDiffAt (hU.mem_nhds hx)
    unfold w; rw [iteratedFDerivWithin_of_isOpen _ hU hx, norm_iteratedFDeriv_const_mul (inv_pos.mpr hz).le ht]
    exact (inv_mul_le_iff₀ hz).mpr ((hj i hi).trans_eq (mul_comm _ _))
  refine ⟨hg.comp hw hmap, fun j hjN => ?_⟩
  let C := ∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) 1‖
  have houter (i) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) (w x)‖ ≤ C := by
    rw [show w x = 1 from inv_mul_cancel₀ hz.ne']
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDerivWithin ℝ i g (Set.Ioi 0) 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  refine (norm_iteratedFDerivWithin_comp_le (n := j) hg hw (by exact_mod_cast hjN : (j : WithTop ℕ∞) ≤ N)
    isOpen_Ioi.uniqueDiffOn hU.uniqueDiffOn hmap hx houter (fun i _ hi => hscale i (hi.trans hjN))).trans ?_
  have hD : 0 ≤ D ^ j := (norm_nonneg _).trans (hscale j hjN)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le hjN) (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hD

theorem norm_iteratedFDeriv_log_le {k N j : ℕ} {U : Set (Fin k → ℝ)} {x : Fin k → ℝ} {F : (Fin k → ℝ) → ℝ}
    {D : ℝ} (hj1 : 1 ≤ j) (hjN : j ≤ N) (hU : IsOpen U) (hx : x ∈ U) (hs : ContDiffOn ℝ N F U) (hp : ∀ y ∈ U, 0 < F y)
    (hj : ∀ j ≤ N, ‖iteratedFDeriv ℝ j F x‖ ≤ D ^ j * F x) : ‖iteratedFDeriv ℝ j (fun y => Real.log (F y)) x‖ ≤
    N ! * (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖) * D ^ j := by
  have hz := hp x hx
  let f := fun y => (F x)⁻¹ * F y
  have hev : (fun y => Real.log (F y)) =ᶠ[𝓝 x] fun y => (Real.log ∘ f) y + Real.log (F x) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by
      simp only [f, Function.comp]
      rw [Real.log_mul (inv_pos.mpr hz).ne' (hp y hy).ne', Real.log_inv]; ring
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev j).eq_of_nhds, iteratedFDeriv_add_const_apply hj1,
    ← iteratedFDerivWithin_of_isOpen _ hU hx]
  have hlog : ContDiffOn ℝ N Real.log (Set.Ioi 0) := Real.contDiffOn_log.mono fun y hy => (ne_of_gt hy : y ≠ 0)
  exact (normalized_comp_jets hU hx hs hlog hp hj).2 _ hjN
def quotientConstant : ℝ :=
  2 ^ 40 * ((Nat.factorial 40 : ℝ) * ∑ i ∈ Finset.range 41, ‖iteratedFDerivWithin ℝ i (fun y : ℝ => y⁻¹) (Set.Ioi 0) 1‖)
theorem quotientConstant_nonneg : 0 ≤ quotientConstant := by unfold quotientConstant; positivity
theorem norm_iteratedFDeriv_div_le {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U) {x₀ : Fin k → ℝ} (hx₀ : x₀ ∈ U)
    {u z : (Fin k → ℝ) → ℝ} (hu : ContDiffOn ℝ 40 u U) (hz : ContDiffOn ℝ 40 z U) (hzp : ∀ x ∈ U, 0 < z x) {D B : ℝ}
    (huj : ∀ i ≤ 40, ‖iteratedFDeriv ℝ i u x₀‖ ≤ D ^ i * (B * z x₀))
    (hzj : ∀ i ≤ 40, ‖iteratedFDeriv ℝ i z x₀‖ ≤ D ^ i * z x₀) : ContDiffAt ℝ 40 (fun x => u x / z x) x₀ ∧ ∀ j ≤ 40,
      ‖iteratedFDeriv ℝ j (fun x => u x / z x) x₀‖ ≤ B * (quotientConstant * D ^ j) := by
  have hnh := hU.mem_nhds hx₀; have hz₀ := hzp x₀ hx₀
  refine ⟨(hu.contDiffAt hnh).div (hz.contDiffAt hnh) hz₀.ne', fun j hj => ?_⟩
  have hinv : ContDiffOn ℝ (40 : ℕ) (fun y : ℝ => y⁻¹) (Set.Ioi 0) := fun y hy =>
    (contDiffAt_inv ℝ (ne_of_gt hy)).contDiffWithinAt
  obtain ⟨hvs, hvj⟩ := PolymerCumulant.normalized_comp_jets hU hx₀ hz hinv hzp hzj
  let w (x) := (z x₀)⁻¹ * z x; let u' (x) := (z x₀)⁻¹ * u x
  have hu's : ContDiffOn ℝ 40 u' U := contDiffOn_const.mul hu
  have hu'j (i) (hi : i ≤ 40) : ‖iteratedFDerivWithin ℝ i u' U x₀‖ ≤ D ^ i * B := by
    have hat : ContDiffAt ℝ i u x₀ := (hu.of_le (by exact_mod_cast hi)).contDiffAt hnh
    unfold u'
    rw [iteratedFDerivWithin_of_isOpen i hU hx₀, PolymerCumulant.norm_iteratedFDeriv_const_mul
      (inv_pos.mpr hz₀).le hat, inv_mul_le_iff₀ hz₀]
    exact (huj i hi).trans_eq (by ring)
  have heq : (fun x => u x / z x) = fun x => u' x * ((fun y : ℝ => y⁻¹) ∘ w) x := funext fun x => by
    simp only [u', w, Function.comp, mul_inv, inv_inv]
    rw [div_eq_mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hz₀.ne', one_mul]
  rw [heq, ← iteratedFDerivWithin_of_isOpen j hU hx₀]
  let C := ∑ i ∈ Finset.range 41, ‖iteratedFDerivWithin ℝ i (fun y : ℝ => y⁻¹) (Set.Ioi 0) 1‖
  have hB : 0 ≤ D ^ j * B := (norm_nonneg _).trans (hu'j j hj)
  refine (FiniteProductEstimates.iteratedFDerivWithin_mul_le_pow_add hu's hvs hU.uniqueDiffOn hx₀
    (n := j) (by exact_mod_cast hj) (q := D) (G := (Nat.factorial 40 : ℝ) * C)
    (fun i hi => hu'j i (hi.trans hj))
    (fun i hi => (hvj i (hi.trans hj)).trans_eq (mul_comm _ _))).trans ?_
  rw [show D + D = 2 * D by ring, mul_pow, quotientConstant]
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (mul_nonneg hB (mul_nonneg (Nat.cast_nonneg (Nat.factorial 40)) hc))
  unfold C at h ⊢
  convert h using 1 <;> ring
end YangMills.Construction.PolymerCumulant
end
