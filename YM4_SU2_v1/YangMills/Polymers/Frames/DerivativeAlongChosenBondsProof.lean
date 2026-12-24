import YangMills.Polymers.Bounds.RimMomentsOfALaw
import YangMills.Polymers.Contours.AMoveReadAtZero
import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Frames.OffsetsInABlock
import YangMills.Polymers.Frames.FaaDiBrunoAtAPointProof
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Classical Topology
open BlockAverages
theorem FrameDensity.orderBound (f : ℕ → ℝ) (n : ℕ) : ∃ B, 1 ≤ B ∧ ∀ j ≤ n, f j ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_Iic n).image f).bddAbove
  exact ⟨max 1 B, le_max_left _ _, fun j hj => le_max_of_le_right (hB ⟨j, hj, rfl⟩)⟩
open BondMoves (directions directions_apply directions_single contDiffAt_of_directions)
namespace FlowDerivative
section VectorSpaces
variable {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
theorem iteratedFDeriv_comp_clm_zero (g : E₂ → E₃) (L : E₁ →L[ℝ] E₂) (n : ℕ) (hg : ContDiffAt ℝ n g 0)
    (v : Fin n → E₁) : iteratedFDeriv ℝ n (g ∘ L) 0 v = iteratedFDeriv ℝ n g 0 (fun l => L (v l)) := by
  have hc : ContDiffAt ℝ n g (L 0) := by simpa using hg
  simpa using congrArg (fun T => T v) (IteratedDerivative.iteratedFDeriv_comp_linearAt L hc)
theorem hasDerivAt_iteratedFDeriv_slice (ψ : ℝ × E₁ → E₃) (n : ℕ) (v : Fin n → E₁) (hψ : ContDiffAt ℝ (n + 1 : ℕ) ψ 0) :
    HasDerivAt (fun h : ℝ => iteratedFDeriv ℝ n (fun τ => ψ (h, τ)) 0 v)
      (iteratedFDeriv ℝ (n + 1) ψ 0 (Fin.cons ((1 : ℝ), (0 : E₁)) fun l => ((0 : ℝ), v l))) 0 := by
  let h := IteratedDerivative.derivAlongRulesHold_proof
  have hf : ContDiffAt ℝ (1 + n : ℕ) ψ ((0 : ℝ), 0) := by change ContDiffAt ℝ (1 + n : ℕ) ψ 0; rwa [Nat.add_comm]
  have hs := IteratedDerivative.contDiffAt_iteratedFDeriv_snd_slice h ψ 0 0 v hf
  apply (hs.differentiableAt (by norm_num)).hasDerivAt.congr_deriv
  change IteratedDerivative.derivAlong (fun x => iteratedFDeriv ℝ n (fun y => ψ (x, y)) 0 v) [1] 0 = _
  rw [IteratedDerivative.derivAlong_iteratedFDeriv_snd_slice h ψ 0 0 [1] v hf,
    (h.1 (ℝ × E₁) E₃).iteratedFDeriv_eq ψ 0 (n + 1) _ hψ]
  simp [List.ofFn_succ, List.map_ofFn, Function.comp_def]; rfl
section BondMotion
variable {ι P Q E : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
def bondMotion (Θ : ι → Q → imaginaryQuaternions) (ℓ : ι → P →L[ℝ] Q) (z : P) : ι → imaginaryQuaternions :=
  fun b => Θ b (ℓ b z)
theorem contDiffAt_bondMotion (Θ : ι → Q → imaginaryQuaternions) (ℓ : ι → P →L[ℝ] Q) (hΘ : ∀ b, ContDiffAt ℝ 3 (Θ b) 0) :
    ContDiffAt ℝ 3 (bondMotion Θ ℓ) 0 := contDiffAt_pi.mpr fun b => by
  have h0 : ContDiffAt ℝ 3 (Θ b) (ℓ b 0) := by rw [map_zero]; exact hΘ b
  exact ContDiffAt.comp (0 : P) h0 (ℓ b).contDiff.contDiffAt
theorem iteratedFDeriv_bondMotion_apply (Θ : ι → Q → imaginaryQuaternions) (ℓ : ι → P →L[ℝ] Q)
    (hΘ : ∀ b, ContDiffAt ℝ 3 (Θ b) 0) (n : ℕ) (hn : n ≤ 3) (w : Fin n → P) (b : ι) :
    iteratedFDeriv ℝ n (bondMotion Θ ℓ) 0 w b = iteratedFDeriv ℝ n (Θ b) 0 (fun l => ℓ b (w l)) := by
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => imaginaryQuaternions) b).iteratedFDeriv_comp_left
    (contDiffAt_bondMotion Θ ℓ hΘ) (i := n) (by exact_mod_cast hn)
  exact (congrArg (fun T => T w) h1).symm.trans
    (iteratedFDeriv_comp_clm_zero (Θ b) (ℓ b) n ((hΘ b).of_le (by exact_mod_cast hn)) w)
def sumNorm (Z : ι → imaginaryQuaternions) : ℝ := ∑ b, ‖Z b‖
/-- Restricting the expansion of a product of sums to constant choices
bounds the sum of the products along a single bond. -/
theorem sumNorm_bondMotion_le (Θ : Q → imaginaryQuaternions) (ℓ : ι → P →L[ℝ] Q) (C : ℝ)
    (hΘ : ContDiffAt ℝ 3 Θ 0) (hC : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j Θ 0‖ ≤ C) {n : ℕ} (hn : 0 < n) (hn3 : n ≤ 3)
    (w : Fin n → P) : sumNorm (iteratedFDeriv ℝ n (bondMotion (fun _ => Θ) ℓ) 0 w) ≤ C * ∏ l, ∑ b, ‖ℓ b (w l)‖ := by
  have pointwise (b : ι) : ‖iteratedFDeriv ℝ n (bondMotion (fun _ => Θ) ℓ) 0 w b‖ ≤ C * ∏ l, ‖ℓ b (w l)‖ := by
    rw [iteratedFDeriv_bondMotion_apply (fun _ => Θ) ℓ (fun _ => hΘ) n hn3]
    exact ContinuousMultilinearMap.le_of_opNorm_le (hC n hn3) _
  refine (Finset.sum_le_sum fun b _ => pointwise b).trans ?_
  rw [← Finset.mul_sum, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine mul_le_mul_of_nonneg_left ?_ ((norm_nonneg (iteratedFDeriv ℝ n Θ 0)).trans (hC n hn3))
  refine Finset.sum_le_sum_of_injOn (fun b (_ : Fin n) => b) ?_ (Finset.subset_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
  exact fun _ _ _ _ h => congrFun h ⟨0, hn⟩

theorem iteratedFDeriv_comp_bondMotion_bounds
    (J : (ι → imaginaryQuaternions) → E) (Θ : Q → imaginaryQuaternions) (ℓ : ι → P →L[ℝ] Q) (C S : ℝ)
    (M : ℕ → ℝ) (hJ : ContDiffAt ℝ 3 J 0) (hΘ : ContDiffAt ℝ 3 Θ 0) (hΘ0 : Θ 0 = 0)
    (hC : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j Θ 0‖ ≤ C) (hC1 : 1 ≤ C) (hM : ∀ l, 0 ≤ M l)
    (hJb : ∀ (n : ℕ) (Z : Fin n → ι → imaginaryQuaternions), 1 ≤ n → n ≤ 3 →
      ‖iteratedFDeriv ℝ n J 0 Z‖ ≤ M n * ∏ l, sumNorm (Z l))
    {n : ℕ} (hn : 0 < n) (hn3 : n ≤ 3) (w : Fin n → P) (hw : (∏ l, ∑ b, ‖ℓ b (w l)‖) ≤ S) :
    ‖iteratedFDeriv ℝ n (J ∘ bondMotion (fun _ => Θ) ℓ) 0 w‖ ≤ (∑ c : OrderedFinpartition n, M c.length * C ^ c.length) * S := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hα0 : bondMotion (fun _ => Θ) ℓ 0 = 0 := funext fun b => by simp [bondMotion, hΘ0]
  have hmc : ContDiffAt ℝ n (bondMotion (fun _ => Θ) ℓ) 0 :=
    (contDiffAt_bondMotion (fun _ => Θ) ℓ (fun _ => hΘ)).of_le (by exact_mod_cast hn3)
  have hJc : ContDiffAt ℝ n J (bondMotion (fun _ => Θ) ℓ 0) := by rw [hα0]; exact hJ.of_le (by exact_mod_cast hn3)
  rw [Calculus.iteratedFDeriv_comp_eq_sum hJc hmc, hα0, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  refine (hJb _ _ (c.length_pos hn) (c.length_le.trans hn3)).trans ?_
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hM _)
  refine (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun m _ =>
    sumNorm_bondMotion_le Θ ℓ C hΘ hC (c.partSize_pos m) ((c.partSize_le m).trans hn3) (w ∘ c.emb m))).trans ?_
  simp only [Function.comp_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    c.prod_sigma_eq_prod (fun l => ∑ b, ‖ℓ b (w l)‖)]
  exact mul_le_mul_of_nonneg_left hw (pow_nonneg hC0 _)
end BondMotion
end VectorSpaces
variable {F : BlockFrame}
theorem expFlow_add {j : ℕ} (B : F.Site j → Fin 4 → imaginaryQuaternions) (W : F.GaugeField j) (u h : ℝ) :
    expFlow B W (u + h) = leftTranslate (fun y i => h • B y i) (expFlow B W u) := funext fun y => funext fun i => by
  simp only [expFlow, leftTranslate]; rw [add_comm u h, expUnit_line_add, mul_assoc]
theorem coeffForm_eq_bondSpread {j k : ℕ} {T : Finset (F.Site j × Fin 4)} (c : Fin k → ↥T)
    (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) (b : ↥T) :
    directions c X τ b = bondSpread (fun l => (c l).1) X τ b.1.1 b.1.2 := by
  have he (l) : (c l).1 = (b.1.1, b.1.2) ↔ c l = b := Subtype.ext_iff.symm
  simp only [directions_apply, bondSpread, he]
def bondLinearMap {j k : ℕ} {T : Finset (F.Site j × Fin 4)} (c : Fin k → ↥T) (X : Fin k → imaginaryQuaternions)
    (Bh : ↥T → imaginaryQuaternions) (b : ↥T) :
    (ℝ × (Fin k → ℝ)) →L[ℝ] (imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥T => imaginaryQuaternions) b).comp (directions c X)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).smulRight (Bh b)).prod 0)
end FlowDerivative
open FlowDerivative in
theorem derivBoundAlongFlow_holds (hlog : ConjugatedExpLogSmooth) (hjet : FormCompositionJet) :
    DerivBoundAlongFlow := by
  obtain ⟨Θ, U, CΘ, hU, hCΘ, hdiag, hΘc, hexp, hΘ0, hb, -, -⟩ := hlog
  have hC1 : 1 ≤ 1 + CΘ := by linarith
  obtain ⟨D, hD, hpart⟩ := FrameDensity.orderBound (fun n => (Fintype.card (OrderedFinpartition n) : ℝ)) 3
  refine ⟨D * (1 + CΘ) ^ 3, by positivity, ?_⟩; intro E _ _ F j T G W B M hT hM hsm hbd k c X hk hX
  set C := 1 + CΘ with hCdef; let Bh : ↥T → imaginaryQuaternions := fun b => B b.1.1 b.1.2
  let c' : Fin k → ↥T := fun l => ⟨c l, hT _⟩
  set S := ∑ b ∈ T, ‖B b.1 b.2‖ with hS; have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hz0 : (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) ∈ U := hdiag 0
  have hΘ0' : Θ 0 = 0 := hΘ0 0; have hΘa : ContDiffAt ℝ 3 Θ 0 := hΘc.contDiffAt (hU.mem_nhds hz0)
  have hCb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j Θ 0‖ ≤ C := fun j hj =>
    (hb 0 j (by simp) hj).trans (by simp only [hCdef]; linarith)
  let φ : ℝ → E := fun u => bondDeriv G (expFlow B W u) c X
  have key (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : ∃ d, HasDerivAt φ d u ∧ ‖d‖ ≤ D * C ^ 3 * (M 1 + M 2 + M 3) * S := by
    obtain ⟨hJc, -, hJb0⟩ := hjet E F j T G (expFlow B W u) (hsm u h0 h1)
    let ℓ := bondLinearMap c' X Bh
    let ψ : ℝ × (Fin k → ℝ) → E := formComposition T G (expFlow B W u) ∘ bondMotion (fun _ => Θ) ℓ
    have hα0 : bondMotion (fun _ => Θ) ℓ 0 = 0 := funext fun b => by simp [bondMotion, hΘ0']
    have hψ : ContDiffAt ℝ 3 ψ 0 := ContDiffAt.comp 0 (g := formComposition T G (expFlow B W u))
        (by rw [hα0]; exact hJc) (contDiffAt_bondMotion (fun _ => Θ) ℓ (fun _ => hΘa))
    have hevU : ∀ᶠ z in 𝓝 (0 : ℝ × (Fin k → ℝ)), ∀ b, ℓ b z ∈ U :=
      Filter.eventually_all.mpr fun b => ((ℓ b).continuous.tendsto 0).eventually
        (by rw [map_zero]; exact hU.mem_nhds hz0)
    have hid : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : Fin k → ℝ)), ψ z =
        G (leftTranslate (bondSpread c X z.2) (leftTranslate (fun y i => z.1 • B y i) (expFlow B W u))) := by
      refine hevU.mono fun z hz => ?_
      show G (leftTranslate (extendByZero (bondMotion (fun _ => Θ) ℓ z)) (expFlow B W u)) = _
      congr 1; funext y i
      have hy : (y, i) ∈ T := hT _; simp only [leftTranslate, extendByZero, dif_pos hy]
      simp only [bondMotion]; rw [hexp _ (hz ⟨(y, i), hy⟩)]
      have h4 : ℓ ⟨(y, i), hy⟩ z = (bondSpread c X z.2 y i, z.1 • B y i, 0) := by
        rw [show ℓ ⟨(y, i), hy⟩ z = (directions c' X z.2 ⟨(y, i), hy⟩, z.1 • Bh ⟨(y, i), hy⟩, 0) from rfl,
          coeffForm_eq_bondSpread]
      rw [h4]; simp [BlockAverages.expUnit_at_zero, mul_assoc]
    have hφ : (fun h => φ (u + h)) =ᶠ[𝓝 0] fun h => iteratedFDeriv ℝ k (fun τ => ψ (h, τ)) 0 (fun l => Pi.single l 1) :=
      hid.curry_nhds.mono fun h hh => by
        show bondDeriv G (expFlow B W (u + h)) c X = _; rw [expFlow_add]; unfold bondDeriv
        have e : (fun τ => ψ (h, τ)) =ᶠ[𝓝 0]
            fun τ => G (leftTranslate (bondSpread c X τ) (leftTranslate (fun y i => h • B y i) (expFlow B W u))) := hh
        rw [← (Filter.EventuallyEq.iteratedFDeriv ℝ e k).self_of_nhds]
    have hk3 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show k + 1 ≤ 3 by omega)
    have hd := hasDerivAt_iteratedFDeriv_slice ψ k (fun l => Pi.single l 1) (hψ.of_le hk3)
    refine ⟨iteratedFDeriv ℝ (k + 1) ψ 0 (Fin.cons ((1 : ℝ), (0 : Fin k → ℝ))
      fun l => ((0 : ℝ), (Pi.single l 1 : Fin k → ℝ))), ?_, ?_⟩
    · have g := hd.congr_of_eventuallyEq hφ
      have g2 : HasDerivAt (fun h => φ (u + (h - u))) _ u :=
        HasDerivAt.comp_sub_const (f := fun h => φ (u + h)) u u (by simpa using g)
      simpa using g2
    · have hJb (n : ℕ) (Z : Fin n → ↥T → imaginaryQuaternions) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
          ‖iteratedFDeriv ℝ n (formComposition T G (expFlow B W u)) 0 Z‖ ≤ M n * ∏ l, sumNorm (Z l) := by
        have := hJb0 n (fun _ => M n) hn3 (fun _ => hM n) (fun c X hX => hbd u h0 h1 n _ X hn1 hn3 hX) Z
        refine this.trans (le_of_eq ?_); rw [← Finset.mul_sum]; congr 1
        unfold sumNorm; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      have hu : ∑ b, ‖ℓ b ((1 : ℝ), (0 : Fin k → ℝ))‖ ≤ S := by
        change ∑ b, ‖(directions c' X 0 b, (1 : ℝ) • Bh b, (0 : imaginaryQuaternions))‖ ≤ S
        simpa [Prod.norm_def, Bh, hS] using (Finset.sum_coe_sort T (fun b => ‖B b.1 b.2‖)).le
      have hv (l : Fin k) (b : ↥T) : ‖ℓ b ((0 : ℝ), (Pi.single l 1 : Fin k → ℝ))‖ =
          if b = c' l then 1 else 0 := by
        show ‖(directions c' X (Pi.single l 1) b, (0 : ℝ) • Bh b, (0 : imaginaryQuaternions))‖ = _
        rw [directions_single]
        by_cases e : b = c' l <;> simp [e, Prod.norm_def, hX l]
      have part : (∑ c : OrderedFinpartition (k + 1), M c.length * C ^ c.length) ≤ D * C ^ 3 * (M 1 + M 2 + M 3) := by
        refine (Finset.sum_le_card_nsmul _ _ ((M 1 + M 2 + M 3) * C ^ 3) (fun c _ => ?_)).trans ?_
        · have hc := c.length_pos (Nat.succ_pos _); have hc' := c.length_le
          refine mul_le_mul ?_ (pow_le_pow_right₀ hC1 (by omega)) (by positivity) (by positivity [hM 1, hM 2, hM 3])
          obtain h | h | h : c.length = 1 ∨ c.length = 2 ∨ c.length = 3 := by omega
          all_goals rw [h]; linarith [hM 1, hM 2, hM 3]
        · rw [nsmul_eq_mul, Finset.card_univ]
          exact (mul_le_mul_of_nonneg_right (hpart (k + 1) (by omega)) (by positivity [hM 1, hM 2, hM 3])).trans_eq (by ring)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right part hS0)
      refine iteratedFDeriv_comp_bondMotion_bounds (formComposition T G (expFlow B W u))
        Θ ℓ C S M hJc hΘa hΘ0' hCb hC1 hM hJb (Nat.succ_pos _) (by omega) _ ?_
      rw [Fin.prod_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ, hv, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.prod_const_one, mul_one] using hu
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ (deriv φ u) (Set.Icc 0 1) u := fun u hu =>
    Exists.elim (key u hu.1 hu.2) fun d ⟨h, _⟩ => h.differentiableAt.hasDerivAt.hasDerivWithinAt
  have hbd' : ∀ u ∈ Set.Ico (0 : ℝ) 1, ‖deriv φ u‖ ≤ D * C ^ 3 * (M 1 + M 2 + M 3) * S := fun u hu => by
    obtain ⟨d, h, hd⟩ := key u hu.1 hu.2.le; simpa only [h.deriv] using hd
  have e0 : expFlow B W 0 = W := by funext y i; simp [expFlow, leftTranslate, BlockAverages.expUnit_at_zero]
  simpa only [φ, e0] using norm_image_sub_le_of_norm_deriv_le_segment_01' hd hbd'

variable {F : BlockFrame}
theorem sum_singleBondForm {j : ℕ} {B : Finset (F.Site j × Fin 4)} (Z : ↥B → imaginaryQuaternions) :
    ∑ b, singleBondForm b (Z b) = Z := Finset.univ_sum_single Z
theorem singleBondForm_smul {j : ℕ} {B : Finset (F.Site j × Fin 4)} (b : ↥B) (r : ℝ) (X : imaginaryQuaternions) :
    singleBondForm b (r • X) = r • singleBondForm b X := by simp [singleBondForm, Pi.single_smul]
open FlowDerivative (coeffForm_eq_bondSpread)
private theorem extendByZero_coeffForm {j k : ℕ} {B : Finset (F.Site j × Fin 4)} (c : Fin k → ↥B) (X : Fin k →
    imaginaryQuaternions) (τ : Fin k → ℝ) : extendByZero (directions c X τ) = bondSpread (fun l => (c l).1) X τ := by
  funext y i; unfold extendByZero
  by_cases h : (y, i) ∈ B
  · rw [dif_pos h]; exact coeffForm_eq_bondSpread c X τ ⟨(y, i), h⟩
  · rw [dif_neg h]; symm
    refine Finset.sum_eq_zero fun l _ => ?_
    have e' : ¬ (c l).1 = (y, i) := fun q => h (q ▸ (c l).2); simp [e']
theorem norm_le_sum_of_unit_singles {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (m : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → imaginaryQuaternions) E)
    (e : (Fin k → ι) → ℝ) (he : ∀ (c : Fin k → ι) (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
    ‖m (fun l => Pi.single (c l) (X l))‖ ≤ e c) (Z : Fin k → ι → imaginaryQuaternions) :
    ‖m Z‖ ≤ ∑ c : Fin k → ι, e c * ∏ l, ‖Z l (c l)‖ := by
  have hZ : Z = fun l => ∑ b, (Pi.single b (Z l b) : ι → imaginaryQuaternions) :=
    funext fun l => (Finset.univ_sum_single (Z l)).symm
  conv_lhs => rw [hZ, m.map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_); rw [mul_comm]
  refine UnitSphereBounds.norm_le_prod_of_unit_slots
    (g := fun u : Fin k → imaginaryQuaternions => m fun l => Pi.single (c l) (u l))
    (UnitSphereBounds.exists_unit_smul_of_unit _ (BondMoves.norm_imaginaryBasis 0)) ?_ (he c) (fun l => Z l (c l))
  intro r u; simp only [Pi.single_smul, m.map_smul_univ]

theorem formCompositionJet_holds : FormCompositionJet := by
  intro E _ _ F j B G W hG
  have hf {k} (c : Fin k → ↥B) (X : Fin k → imaginaryQuaternions) : formComposition B G W ∘ directions c X =
        fun τ => G (leftTranslate (bondSpread (fun l => (c l).1) X τ) W) :=
    funext fun τ => by simp only [Function.comp, formComposition, extendByZero_coeffForm]
  have hC : ContDiffAt ℝ 3 (formComposition B G W) 0 := by
    refine contDiffAt_of_directions (order := 3) fun q c X => ?_; rw [hf]; exact hG q _ X
  have hE (k : ℕ) (c : Fin k → ↥B) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3) : iteratedFDeriv ℝ k
    (formComposition B G W) 0 (fun l => singleBondForm (c l) (X l)) = bondDeriv G W (fun l => (c l).1) X := by
    have h := FlowDerivative.iteratedFDeriv_comp_clm_zero (formComposition B G W) (directions c X)
      k (hC.of_le (by exact_mod_cast hk)) (fun l => Pi.single l 1)
    rw [hf] at h; unfold bondDeriv
    rw [h]; simp only [directions_single, singleBondForm]
  refine ⟨hC, hE, fun k e hk _ he Z => ?_⟩
  exact norm_le_sum_of_unit_singles _ e (fun c X hX => (congrArg norm (hE k c X hk)).le.trans (he c X hX)) Z

open Topology
namespace Subfamily
def subfamilyMap {k n : ℕ} (l : Fin n → Fin k) : (Fin n → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).smulRight (Pi.single (l i) 1)
theorem subfamilyMap_apply {k n : ℕ} (l : Fin n → Fin k) (τ : Fin n → ℝ) (a : Fin k) :
    subfamilyMap l τ a = ∑ i, if l i = a then τ i else 0 := by
  simp [subfamilyMap, Finset.sum_apply, Pi.single_apply, eq_comm]
theorem subfamilyMap_single {k n : ℕ} (l : Fin n → Fin k) (i : Fin n) :
    subfamilyMap l (Pi.single i 1) = Pi.single (l i) 1 := by simp [subfamilyMap, Pi.single_apply]
theorem sum_subfamilyMap_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {j r : ℕ}
    (q : Fin r → Fin j) (τ : Fin r → ℝ) (g : Fin j → E) : ∑ p, subfamilyMap q τ p • g p = ∑ l, τ l • g (q l) := by
  simp only [subfamilyMap_apply, Finset.sum_smul]; rw [Finset.sum_comm]; simp [ite_smul]
theorem bondSpread_comp {j k n : ℕ} (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (l : Fin n → Fin k) (τ : Fin n → ℝ) :
    bondSpread (c ∘ l) (X ∘ l) τ = bondSpread c X (subfamilyMap l τ) := funext fun y => funext fun i => by
  unfold bondSpread
  simpa only [Function.comp_apply, smul_ite, smul_zero] using
    (sum_subfamilyMap_smul l τ (fun a => if c a = (y, i) then X a else 0)).symm
theorem fderiv_bondSpread_single {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k : ℕ}
    (G : F.GaugeField j → E) (U : F.GaugeField j) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (l : Fin k) (h : DifferentiableAt ℝ (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) U)) 0) :
    fderiv ℝ (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) U)) 0 (Pi.single l 1) =
    bondDeriv G U (fun _ : Fin 1 => c l) (fun _ => X l) := by
  let q : Fin 1 → Fin k := fun _ => l
  let Φ : (Fin k → ℝ) → E := fun τ => G (leftTranslate (bondSpread c X τ) U)
  have e : (fun σ : Fin 1 → ℝ => G (leftTranslate (bondSpread (c ∘ q) (X ∘ q) σ) U)) =
      Φ ∘ subfamilyMap q := funext fun σ => by simp only [Φ, Function.comp, bondSpread_comp]
  have h0 : DifferentiableAt ℝ Φ (subfamilyMap q 0) := by simpa only [map_zero] using h
  change fderiv ℝ Φ 0 (Pi.single l 1) = bondDeriv G U (c ∘ q) (X ∘ q)
  rw [bondDeriv, iteratedFDeriv_one_apply, e, fderiv_comp (0 : Fin 1 → ℝ) h0 (subfamilyMap q).differentiableAt,
    map_zero, ContinuousLinearMap.fderiv]
  change _ = fderiv ℝ Φ 0 (subfamilyMap q (Pi.single 0 1)); rw [subfamilyMap_single]

theorem iteratedFDeriv_bondSpread_subfamily {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j k n : ℕ}
    (G : F.GaugeField j → E) (U : F.GaugeField j) (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions)
    (l : Fin n → Fin k) (h : ContDiffAt ℝ n (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) U)) 0) :
    iteratedFDeriv ℝ n (fun τ : Fin k → ℝ => G (leftTranslate (bondSpread c X τ) U)) 0
    (fun i => Pi.single (l i) 1) = bondDeriv G U (c ∘ l) (X ∘ l) := by
  set Φ : (Fin k → ℝ) → E := fun τ => G (leftTranslate (bondSpread c X τ) U) with hΦ
  have e : (fun τ : Fin n → ℝ => G (leftTranslate (bondSpread (c ∘ l) (X ∘ l) τ) U)) = Φ ∘ subfamilyMap l := funext fun τ => by
    simp only [hΦ, Function.comp, bondSpread_comp]
  rw [bondDeriv, e, FlowDerivative.iteratedFDeriv_comp_clm_zero Φ _ n h]; simp only [subfamilyMap_single]
end Subfamily
namespace FrameCurves
theorem iteratedFDeriv_comp_add_left_zero {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : E → H) (n : ℕ) (p : E) : iteratedFDeriv ℝ n (fun z => f (p + z)) 0 = iteratedFDeriv ℝ n f p := by
  rw [iteratedFDeriv_comp_add_left, add_zero]
end FrameCurves

namespace TwoFieldComparison
open Calculus
def lineCLM {k : ℕ} (v : Fin k → ℝ) : ℝ →L[ℝ] (Fin k → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight v
theorem lineCLM_apply {k : ℕ} (v : Fin k → ℝ) (s : ℝ) : lineCLM v s = s • v := by simp [lineCLM]
def restrictToParams {k : ℕ} (G : F.GaugeField F.top → ℝ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (W : F.GaugeField F.top) :
    (Fin k → ℝ) → ℝ := fun τ => G (leftTranslate (bondSpread c X τ) W)
theorem restrictToParams_line_shift {k : ℕ} (G : F.GaugeField F.top → ℝ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (v : Fin k → ℝ) (W : F.GaugeField F.top) (s : ℝ) :
    (fun z => restrictToParams G c X W ((s + z) • v)) =
      restrictToParams G c X (leftTranslate (bondSpread c X (s • v)) W) ∘ lineCLM v := funext fun z => by
  simp only [restrictToParams, Function.comp, lineCLM_apply]; rw [add_comm s z, leftTranslate_bondSpread_add]

theorem lineJet {k p : ℕ} {G : F.GaugeField F.top → ℝ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (v : Fin k → ℝ) {V : F.GaugeField F.top} {s : ℝ}
    (h : ContDiffAt ℝ p (restrictToParams G c X (leftTranslate (bondSpread c X (s • v)) V)) 0) :
    iteratedDeriv p (fun z : ℝ => restrictToParams G c X V (z • v)) s =
    iteratedFDeriv ℝ p (restrictToParams G c X (leftTranslate (bondSpread c X (s • v)) V)) 0 (fun _ => v) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, ← FrameCurves.iteratedFDeriv_comp_add_left_zero
    (fun z : ℝ => restrictToParams G c X V (z • v)) p s, restrictToParams_line_shift,
    FlowDerivative.iteratedFDeriv_comp_clm_zero _ _ p h]
  simp only [lineCLM_apply, one_smul]

/-- Only the derivatives along sublists of the given bonds are needed for the line estimate. -/
def JetOnList (p : ℕ) (B : ℝ) (G : F.GaugeField F.top → ℝ) {k : ℕ}
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (W : F.GaugeField F.top) : Prop :=
  ContDiffAt ℝ p (restrictToParams G c X W) 0 ∧ ∀ e : Fin p → Fin k, |bondDeriv G W (c ∘ e) (X ∘ e)| ≤ B

theorem JetOnList.line_bound {k K p : ℕ} {B : ℝ} {G : F.GaugeField F.top → ℝ}
    {c : Fin k → F.Site F.top × Fin 4} {X : Fin k → imaginaryQuaternions} {v : Fin k → ℝ}
    {V : F.GaugeField F.top} {s : ℝ} (hk : k ≤ K) (hB : 0 ≤ B) (hv : ∀ l, |v l| ≤ 1)
    (h : JetOnList p B G c X (leftTranslate (bondSpread c X (s • v)) V)) :
    ContDiffAt ℝ p (fun z : ℝ => restrictToParams G c X V (z • v)) s ∧
    |iteratedDeriv p (fun z : ℝ => restrictToParams G c X V (z • v)) s| ≤ (K : ℝ) ^ p * B := by
  constructor
  · have hc : ContDiffAt ℝ p (fun z => restrictToParams G c X V ((s + z) • v)) 0 := by
      rw [restrictToParams_line_shift]
      exact ContDiffAt.comp 0 (by rw [map_zero]; exact h.1) (lineCLM v).contDiff.contDiffAt
    have he : (fun z : ℝ => restrictToParams G c X V (z • v)) =
        (fun z => restrictToParams G c X V ((s + z) • v)) ∘ fun z => z - s := by ext; simp
    rw [he]
    exact ContDiffAt.comp s (by rw [sub_self]; exact hc) (contDiffAt_id.sub contDiffAt_const)
  rw [lineJet c X v h.1]; refine (abs_multilinear_le_prod_weightedNorm _ B (fun _ => 1) ?_ _).trans ?_
  · intro e; simp only [Finset.prod_const_one, mul_one]; unfold restrictToParams
    rw [Subfamily.iteratedFDeriv_bondSpread_subfamily G _ c X e h.1]; exact h.2 e
  · have hv' : Calculus.weightedNorm (fun _ => (1 : ℝ)) v ≤ K := by
      simp only [Calculus.weightedNorm, mul_one]
      refine (Finset.sum_le_sum fun i _ => hv i).trans ?_; simpa using (show (k : ℝ) ≤ K by exact_mod_cast hk)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [mul_comm _ B]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weightedNorm_nonneg (fun _ => zero_le_one) _) hv' p) hB

def LineBound (p : ℕ) (r M : ℝ) (f : ℝ → ℝ) : Prop := ∀ s, |s| ≤ r → ContDiffAt ℝ p f s ∧ |iteratedDeriv p f s| ≤ M

def LineInterpolationBound (p j : ℕ) (Cj : ℝ) : Prop := ∀ (g : ℕ → ℝ → ℝ) (t m b : ℝ), 0 < t → 0 < m → 0 ≤ b →
    (∀ i, i < p → ∀ s, |s| ≤ t → HasDerivAt (g i) (g (i + 1) s) s) →
    (∀ s, |s| ≤ t → |g 0 s| ≤ m) → (∀ s, |s| ≤ t → |g p s| ≤ b) →
    |g j 0| ≤ Cj * (m / t ^ j + m ^ (1 - (j : ℝ) / p) * b ^ ((j : ℝ) / p))

theorem interpolate_lines {p j : ℕ} {Cj r B δ : ℝ} {f g : ℝ → ℝ} (hj : j ≤ p) (hr : 0 < r) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hCj : LineInterpolationBound p j Cj) (hf : LineBound p r B f) (hg : LineBound p r B g)
    (h : ∀ s, |s| ≤ r → |f s - g s| ≤ δ) : |iteratedDeriv j f 0 - iteratedDeriv j g 0| ≤
      Cj * (δ / r ^ j + δ ^ (1 - (j : ℝ) / p) * (B+B) ^ ((j : ℝ) / p)) := by
  have h₀ : |(0:ℝ)| ≤ r := by simpa using hr.le
  have hj' : (j : WithTop ℕ∞) ≤ p := by exact_mod_cast hj
  rw [← iteratedDeriv_sub ((hf 0 h₀).1.of_le hj') ((hg 0 h₀).1.of_le hj')]
  refine hCj (fun i => iteratedDeriv i (f - g)) r δ (B+B) hr hδ (by positivity) ?_ ?_ ?_
  · intro i hi s hs; rw [iteratedDeriv_succ]
    have hd := ((hf s hs).1.sub (hg s hs).1).differentiableAt_iteratedFDeriv
      (show (i : WithTop ℕ∞) < p by exact_mod_cast hi)
    exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => ℝ) ℝ fun _ => 1).differentiableAt).comp s hd).hasDerivAt
  · simpa only [iteratedDeriv_zero, Pi.sub_apply] using h
  · intro s hs; rw [iteratedDeriv_sub (hf s hs).1 (hg s hs).1]
    exact (abs_sub _ _).trans (add_le_add (hf s hs).2 (hg s hs).2)

theorem diagonal_gap {F' : BlockFrame} {k K p j : ℕ} {Cj τ₀ M₀ B : ℝ}
    {G : F.GaugeField F.top → ℝ} {G' : F'.GaugeField F'.top → ℝ} {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    (c : Fin k → F.Site F.top × Fin 4) (c' : Fin k → F'.Site F'.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (v : Fin k → ℝ) (hk : k ≤ K) (hj : j ≤ p) (hv : ∀ l, |v l| ≤ 1)
    (hτ : 0 < τ₀) (hM : 0 < M₀) (hB0 : 0 ≤ B) (hCj : LineInterpolationBound p j Cj)
    (hG : ∀ s, |s| ≤ τ₀ → JetOnList p B G c X (leftTranslate (bondSpread c X (s • v)) V))
    (hG' : ∀ s, |s| ≤ τ₀ → JetOnList p B G' c' X (leftTranslate (bondSpread c' X (s • v)) V'))
    (hcomp : ∀ s, |s| ≤ τ₀ → |G (leftTranslate (bondSpread c X (s • v)) V) -
      G' (leftTranslate (bondSpread c' X (s • v)) V')| ≤ M₀) :
    |iteratedFDeriv ℝ j (restrictToParams G c X V) 0 (fun _ => v) -
      iteratedFDeriv ℝ j (restrictToParams G' c' X V') 0 (fun _ => v)| ≤
      Cj * (M₀ / τ₀ ^ j + M₀ ^ (1 - (j : ℝ) / p) * (2 * ((K : ℝ) ^ p * B)) ^ ((j : ℝ) / p)) := by
  have h0 : |(0 : ℝ)| ≤ τ₀ := by simpa using hτ.le
  have hj' : (j : WithTop ℕ∞) ≤ p := by exact_mod_cast hj
  have key := interpolate_lines (B := (K : ℝ) ^ p * B)
    (f := fun z : ℝ => restrictToParams G c X V (z • v))
    (g := fun z : ℝ => restrictToParams G' c' X V' (z • v))
    hj hτ (by positivity) hM hCj
    (fun s hs => JetOnList.line_bound hk hB0 hv (hG s hs)) (fun s hs => JetOnList.line_bound hk hB0 hv (hG' s hs)) hcomp
  rw [lineJet c X v ((hG 0 h0).1.of_le hj'), lineJet c' X v ((hG' 0 h0).1.of_le hj'),
    zero_smul, leftTranslate_bondSpread_at_zero, leftTranslate_bondSpread_at_zero] at key
  rwa [two_mul]

end TwoFieldComparison
end YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion Topology
namespace YangMills.Construction.ThirdDerivative
open BlockAverages ColdStepAtMirrorFrames IteratedDerivative
/-- Differentiate a first bond derivative along an inner translation. A local
parametrization of the two translations suffices, with the outer slot singled out. -/
theorem firstBondJet {F : BlockFrame} {j k : ℕ} {E H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : DerivAlongRulesHold) (G : F.GaugeField j → H) (W : F.GaugeField j)
    (c : F.Site j × Fin 4) (X : imaginaryQuaternions) (b : Fin k → F.Site j × Fin 4) (Y : Fin k → imaginaryQuaternions)
    (A : E → H) (L : (Fin k → ℝ) →L[ℝ] E) (v : E) (hA : ContDiffAt ℝ (k + 1 : ℕ) A 0)
    (he : ∀ τ σ, G (leftTranslate (bondSpread (fun _ : Fin 1 => c) (fun _ => X) σ)
      (leftTranslate (bondSpread b Y τ) W)) = A (L τ + σ 0 • v)) :
    ContDiffAt ℝ k (fun τ => bondDeriv G (leftTranslate (bondSpread b Y τ) W)
      (fun _ : Fin 1 => c) (fun _ => X)) 0 ∧
    bondDeriv (fun W' => bondDeriv G W' (fun _ : Fin 1 => c) (fun _ => X)) W b Y =
      derivAlong A (v :: List.ofFn (fun i : Fin k => L (Pi.single i 1))) 0 := by
  have R := h.1 E H
  have hd : ContDiffAt ℝ k (derivAlong A [v]) 0 := R.contDiffAt A 0 k [v] hA
  have hc : ContDiffAt ℝ k (derivAlong A [v] ∘ L) 0 :=
    ContDiffAt.comp (g := derivAlong A [v]) (f := L) 0 (by rw [map_zero]; exact hd) L.contDiff.contDiffAt
  have hev : (fun τ => bondDeriv G (leftTranslate (bondSpread b Y τ) W)
      (fun _ : Fin 1 => c) (fun _ => X)) =ᶠ[𝓝 0] derivAlong A [v] ∘ L := by
    let M := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight v
    have ht : Filter.Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [ht.eventually (hA.eventually (by simp))] with τ hτ
    have hs : ContDiffAt ℝ (1 : ℕ) A (L τ + M 0) := by rw [map_zero, add_zero]; exact hτ.of_le (by simp)
    rw [bondDeriv, funext (he τ)]
    change iteratedFDeriv ℝ 1 (fun σ => A (L τ + M σ)) 0 (fun i => Pi.single i 1) = _
    rw [iteratedFDeriv_affine_apply h A M (L τ) 0 _ hs]; simp [iteratedFDeriv_one_apply, M, derivAlong]
  refine ⟨hc.congr_of_eventuallyEq hev, ?_⟩
  rw [bondDeriv, (hev.iteratedFDeriv ℝ k).self_of_nhds, FlowDerivative.iteratedFDeriv_comp_clm_zero _ _ k hd,
    R.iteratedFDeriv_eq _ _ _ _ hd, ← R.append]
  exact R.perm _ _ _ _ (List.perm_append_singleton _ _) (by simpa using hA)

namespace MeanOverOrders
variable {F : BlockFrame} {j : ℕ}
abbrev TripleParam : Type := Fin 3 → ℝ
abbrev PairParam : Type := TripleParam × TripleParam
open FrameCurves (bondSpreadCLM bondSpreadCLM_apply)
def doubleTranslate (G : F.GaugeField j → ℝ) (W : F.GaugeField j) (c : Fin 3 → F.Site j × Fin 4)
    (X : Fin 3 → imaginaryQuaternions) (q : PairParam) : ℝ :=
  G (leftTranslate (bondSpread c X q.1) (leftTranslate (bondSpread c X q.2) W))
theorem contDiffAt_doubleTranslate (hL : Estimates.SmoothAlongMotion)
    (hLog : ColdStepAtMirrorFrames.ConjugatedExpLogSmooth)
    (G : F.GaugeField j → ℝ) (W : F.GaugeField j) (c : Fin 3 → F.Site j × Fin 4) (X : Fin 3 → imaginaryQuaternions)
    (hper : ∀ i, F.period j i ≠ 0) (hG : ∀ (q : ℕ) (c' : Fin q → F.Site j × Fin 4) (X' : Fin q → imaginaryQuaternions),
      ContDiffAt ℝ 3 (fun τ : Fin q → ℝ => G (leftTranslate (bondSpread c' X' τ) W)) 0) :
    ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (doubleTranslate G W c X) 0 := by
  classical
  obtain ⟨Θ, U, C₀, hU, hC₀, hdiag, hsm, hexp, hzero, -, -, -⟩ := hLog
  have h0U : (0 : imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions) ∈ U := hdiag 0
  have hs3 : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) Θ 0 := hsm.contDiffAt (hU.mem_nhds h0U)
  have hΘ0 : Θ 0 = 0 := hzero 0
  have hfin : Finite (F.Site j) := F.finite_site_of_neZero_period fun i => ⟨hper i⟩
  -- Work in the product of the two parameter spaces directly.
  let P (x : F.Site j) (i : Fin 4) : PairParam →L[ℝ] imaginaryQuaternions × imaginaryQuaternions × imaginaryQuaternions :=
    let A := bondSpreadCLM c X x i
    (A.comp (ContinuousLinearMap.fst ℝ TripleParam TripleParam)).prod
      ((A.comp (ContinuousLinearMap.snd ℝ TripleParam TripleParam)).prod 0)
  let α (q : PairParam) (x : F.Site j) (i : Fin 4) := Θ (P x i q)
  have hα (x) (i) : ContDiffAt ℝ 3 (fun q => α q x i) 0 :=
    ContDiffAt.comp (g := Θ) (f := P x i) 0 (by rw [map_zero]; exact hs3) (P x i).contDiff.contDiffAt
  have hS := hL F j 3 PairParam G W α hper hG hα (fun x i => by simp [α, hΘ0])
  have hnear : ∀ᶠ q in 𝓝 (0 : PairParam), ∀ y i, P y i q ∈ U := by
    refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun i => ?_
    exact (P y i).continuous.continuousAt.eventually (hU.mem_nhds (by simpa using h0U))
  refine hS.congr_of_eventuallyEq ?_; filter_upwards [hnear] with q hq
  unfold doubleTranslate; apply congrArg G; funext y i
  simp only [leftTranslate, α]; rw [hexp _ (hq y i)]
  simp only [P, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    _root_.zero_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    bondSpreadCLM_apply, BlockAverages.expUnit_at_zero, inv_one, mul_one, mul_assoc]
def diagonalLineCLM (v : TripleParam) : ℝ × ℝ →L[ℝ] PairParam :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v)
def sumLineCLM (v : TripleParam) : ℝ × ℝ →L[ℝ] TripleParam :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
theorem derivAlong_ordered_eq (hL : DerivAlongRulesHold) (G : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (c : Fin 3 → F.Site j × Fin 4) (X : Fin 3 → imaginaryQuaternions)
    (hA : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) (doubleTranslate G W c X) 0) (l₀ l₁ l₂ : Fin 3) :
    derivAlong (doubleTranslate G W c X) [((Pi.single l₀ 1 : TripleParam), (0 : TripleParam)),
      ((0 : TripleParam), (Pi.single l₁ 1 : TripleParam)), ((0 : TripleParam), (Pi.single l₂ 1 : TripleParam))] 0 =
    bondDeriv (fun W' => bondDeriv G W' (fun _ : Fin 1 => c l₀) (fun _ => X l₀)) W ![c l₁, c l₂] ![X l₁, X l₂] := by
  let q : Fin 2 → Fin 3 := ![l₁, l₂]
  let p : Fin 1 → Fin 3 := fun _ => l₀
  let L := (ContinuousLinearMap.inr ℝ TripleParam TripleParam).comp (Subfamily.subfamilyMap q)
  let v : PairParam := (Pi.single l₀ 1, 0)
  have he (τ : Fin 2 → ℝ) (σ : Fin 1 → ℝ) : G (leftTranslate (bondSpread (c ∘ p) (X ∘ p) σ)
        (leftTranslate (bondSpread (c ∘ q) (X ∘ q) τ) W)) = doubleTranslate G W c X (L τ + σ 0 • v) := by
    rw [Subfamily.bondSpread_comp, Subfamily.bondSpread_comp]
    have hp : Subfamily.subfamilyMap p σ = σ 0 • (Pi.single l₀ 1 : TripleParam) := by
      simp [Subfamily.subfamilyMap, p]
    change _ = doubleTranslate G W c X (((0 : TripleParam), Subfamily.subfamilyMap q τ) + σ 0 • v)
    simp only [doubleTranslate, hp, v, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      zero_add, smul_zero, add_zero]
  have h := (firstBondJet hL G W (c l₀) (X l₀) (c ∘ q) (X ∘ q) _ L v hA he).2
  have hq : c ∘ q = ![c l₁, c l₂] := by funext i; fin_cases i <;> rfl
  have hX : X ∘ q = ![X l₁, X l₂] := by funext i; fin_cases i <;> rfl
  rw [hq, hX] at h; simpa [List.ofFn_succ, L, Subfamily.subfamilyMap_single, v, q] using h.symm
end MeanOverOrders
open MeanOverOrders in
theorem thirdDerivEqMeanOverOrders (hL : DerivAlongRulesHold)
    (hM : Estimates.SmoothAlongMotion) (hLog : ColdStepAtMirrorFrames.ConjugatedExpLogSmooth) :
    ThirdDerivEqMeanOverOrders := fun F j G W c X hper hG => by
  set A := doubleTranslate G W c X with hAd
  have hA : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) A 0 := contDiffAt_doubleTranslate hM hLog G W c X hper hG
  set g : TripleParam → ℝ := fun τ => G (leftTranslate (bondSpread c X τ) W) with hgd
  have hg : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) g 0 := hG 3 c X
  have R := hL.1 PairParam ℝ; have R3 := hL.1 TripleParam ℝ
  let L : Fin 3 → TripleParam →L[ℝ] PairParam :=
    ![ContinuousLinearMap.inl ℝ _ _, ContinuousLinearMap.inr ℝ _ _, ContinuousLinearMap.inr ℝ _ _]
  let T := (iteratedFDeriv ℝ 3 A 0).compContinuousLinearMap L
  have hdiag (v) : T (fun _ => v) = iteratedFDeriv ℝ 3 g 0 (fun _ => v) := by
    have a1 := hL.2 PairParam (ℝ × ℝ) ℝ A (diagonalLineCLM v) 0 0
      [((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] (by simpa using hA)
    have a2 := hL.2 TripleParam (ℝ × ℝ) ℝ g (sumLineCLM v) 0 0
      [((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (1 : ℝ))] (by simpa using hg)
    have e : (fun t' : ℝ × ℝ => A (0 + diagonalLineCLM v t')) = fun t' => g (0 + sumLineCLM v t') := funext fun t' => by
      simp only [zero_add, diagonalLineCLM, sumLineCLM, hAd, hgd, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.smulRight_apply, _root_.add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      exact congrArg G (leftTranslate_bondSpread_add c X v t'.1 t'.2 W).symm
    rw [e, a2] at a1; change iteratedFDeriv ℝ 3 A 0 (fun i => L i v) = _
    rw [R.iteratedFDeriv_eq A 0 _ _ hA, R3.iteratedFDeriv_eq g 0 _ _ hg]
    simpa [List.ofFn_succ, L, diagonalLineCLM, sumLineCLM, Prod.mk_zero_zero] using a1.symm
  let e : Fin 3 → TripleParam := fun l => Pi.single l 1
  have ho (π : Equiv.Perm (Fin 3)) : T (fun i => e (π i)) = bondDeriv (fun W' =>
    bondDeriv G W' (fun _ : Fin 1 => c (π 0)) (fun _ => X (π 0))) W ![c (π 1), c (π 2)] ![X (π 1), X (π 2)] := by
    change iteratedFDeriv ℝ 3 A 0 (fun i => L i (e (π i))) = _; rw [R.iteratedFDeriv_eq A 0 _ _ hA]
    simpa [List.ofFn_succ, L, e] using derivAlong_ordered_eq hL G W c X hA (π 0) (π 1) (π 2)
  have hs (π : Equiv.Perm (Fin 3)) : iteratedFDeriv ℝ 3 g 0 (fun i => e (π i)) = bondDeriv G W c X :=
    iteratedFDeriv_perm hg e π
  -- Differentiating both identical diagonal polynomials symmetrizes the trilinear maps.
  have hp := T.iteratedFDeriv_comp_diagonal 0 e
  rw [funext hdiag, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal] at hp
  simp only [hs, ho, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hp; rw [← hp]
  norm_num [Nat.factorial]; ring
end YangMills.Construction.ThirdDerivative
end
