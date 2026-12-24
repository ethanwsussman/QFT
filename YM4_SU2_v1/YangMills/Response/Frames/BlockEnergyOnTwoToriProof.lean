import YangMills.Polymers.Frames.BlockEnergyOnTwoTori
import YangMills.Response.Observables.EntriesMoveByTheirKernelsProof
import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages Estimates
section
namespace SecondDerivAlongMotions
theorem norm_apply_le_of_single_bound {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (m : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → imaginaryQuaternions) E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (c : Fin k → ι) (X : Fin k → imaginaryQuaternions), AreUnitVectors X → ‖m fun l => Pi.single (c l) (X l)‖ ≤ C)
    (Z : Fin k → ι → imaginaryQuaternions) : ‖m Z‖ ≤ C * ∏ l, ∑ b, ‖Z l b‖ := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  exact norm_le_sum_of_unit_singles m (fun _ => C) h Z
end SecondDerivAlongMotions
open SecondDerivAlongMotions
namespace MotionComparison
section Matched
variable {κ β γ : Type} [Fintype κ] [Fintype β] [Fintype γ] [DecidableEq κ] [DecidableEq β] [DecidableEq γ] {k : ℕ}
private abbrev IQ := imaginaryQuaternions
private abbrev SlotForm (k : ℕ) (β : Type) [Fintype β] := ContinuousMultilinearMap ℝ (fun _ : Fin k => β → IQ) ℝ

-- Restrict each slot to the common labels, extending variations by zero.
private noncomputable def insertLabels (e : κ → β) : (κ → IQ) →L[ℝ] (β → IQ) := ∑ p,
    (ContinuousLinearMap.single ℝ (fun _ : β => IQ) (e p)).comp (ContinuousLinearMap.proj (φ := fun _ : κ => IQ) p)
private theorem insertLabels_single (e : κ → β) (p : κ) (u : IQ) :
    insertLabels e (Pi.single p u) = Pi.single (e p) u := by
  rw [insertLabels, _root_.sum_apply, Fintype.sum_eq_single p]
  · simp
  · intro q hq; simp [hq]
private noncomputable def labelled (M : SlotForm k β) (e : κ → β) : SlotForm k κ :=
  M.compContinuousLinearMap fun _ => insertLabels e
private theorem labelled_single (M : SlotForm k β) (e : κ → β) (c : Fin k → κ) (X : Fin k → IQ) :
    labelled M e (fun i => Pi.single (c i) (X i)) = M fun i => Pi.single (e (c i)) (X i) := by
  simp only [labelled, ContinuousMultilinearMap.compContinuousLinearMap_apply, insertLabels_single]
private theorem truncate_bound (M : SlotForm k β) (e : κ → β) (he : Function.Injective e) {ε K : ℝ} (hε : 0 ≤ ε)
    (hfar : ∀ (c : Fin k → β) (X : Fin k → IQ), AreUnitVectors X → (∃ l, c l ∉ Set.range e) →
      ‖M fun l => Pi.single (c l) (X l)‖ ≤ ε)
    (A : Fin k → β → IQ) (hA : ∀ l, ∑ b, ‖A l b‖ ≤ K) : ‖M A - labelled M e (fun l => A l ∘ e)‖ ≤ ε * K ^ k := by
  let R : (β → IQ) →L[ℝ] (κ → IQ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (e i)
  let N := (labelled M e).compContinuousLinearMap fun _ : Fin k => R
  have h (c : Fin k → β) (X : Fin k → IQ) (hX : AreUnitVectors X) : ‖(M - N) fun l => Pi.single (c l) (X l)‖ ≤ ε := by
    rw [_root_.sub_apply]; by_cases hc : ∀ l, c l ∈ Set.range e
    · change ∀ l, ∃ p, e p = c l at hc; choose d hd using hc
      have hr (l) : R (Pi.single (c l) (X l)) = Pi.single (d l) (X l) := funext fun q => by
        change Pi.single (M := fun _ => IQ) (c l) (X l) (e q) = _; simp [← hd l, Pi.single_apply, he.eq_iff]
      simp only [N, ContinuousMultilinearMap.compContinuousLinearMap_apply, hr, labelled_single,
        hd, sub_self, norm_zero, hε]
    · push Not at hc; obtain ⟨i, hi⟩ := hc
      have hz : R (Pi.single (c i) (X i)) = 0 := funext fun q => by
        exact Pi.single_eq_of_ne (M := fun _ => IQ) (fun h => hi ⟨q, h⟩) _
      rw [show N (fun l => Pi.single (c l) (X l)) = 0 from (labelled M e).map_coord_zero
        (m := fun l => R (Pi.single (c l) (X l))) i hz, sub_zero]
      exact hfar c X hX ⟨i, hi⟩
  refine (norm_apply_le_of_single_bound (M - N) ε hε h A).trans (mul_le_mul_of_nonneg_left ?_ hε)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun l _ => Finset.sum_nonneg fun b _ => norm_nonneg (A l b)) (fun l _ => hA l)

private theorem matched_mass (e : κ → β) (he : Function.Injective e) (A : β → IQ) : (∑ i, ‖A (e i)‖) ≤ ∑ b, ‖A b‖ := by
  rw [← Finset.sum_image (f := fun b => ‖A b‖) he.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _

private theorem compare_matched (M L : SlotForm k κ) {ε E K μ : ℝ} (hε : 0 ≤ ε) (hE : 0 ≤ E)
    (hnear : ∀ (c : Fin k → κ) (X : Fin k → IQ), AreUnitVectors X → ‖(M - L) fun l => Pi.single (c l) (X l)‖ ≤ ε)
    (hsize : ∀ (c : Fin k → κ) (X : Fin k → IQ), AreUnitVectors X → ‖L fun l => Pi.single (c l) (X l)‖ ≤ E)
    (X Y : Fin k → κ → IQ) (hx : ∀ i, ∑ p, ‖X i p‖ ≤ K) (hy : ∀ i, ∑ p, ‖Y i p‖ ≤ K)
    (hAB : ∀ i, ∑ p, ‖X i p - Y i p‖ ≤ μ) : |M X - L Y| ≤ ε * K ^ k + E * k * K ^ (k - 1) * μ := by
  refine (abs_sub_le (M X) (L X) (L Y)).trans (add_le_add ?_ ?_)
  · refine (norm_apply_le_of_single_bound (M - L) ε hε hnear X).trans (mul_le_mul_of_nonneg_left ?_ hε)
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun l _ => Finset.sum_nonneg fun p _ => norm_nonneg (X l p)) (fun l _ => hx l)
  · refine (Calculus.multilinear_variation (V := κ → IQ) (k := k) L (fun v => ∑ p, ‖v p‖)
      (fun v => Finset.sum_nonneg fun p _ => norm_nonneg (v p)) hE
      (fun A => norm_apply_le_of_single_bound L E hE hsize A) X Y
      (b := fun _ => K) (d := fun _ => μ) hx hy hAB).trans_eq ?_
    simp [Finset.card_erase_of_mem]; ring

end Matched

variable {F : BlockFrame}
theorem derivs_along_motion_eq_formComposition
    {j p : ℕ} (T : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → ℝ) (W : F.GaugeField j)
    (α : (Fin p → ℝ) → F.Site j → Fin 4 → imaginaryQuaternions) (hT : ∀ b, b ∈ T) (hG : ContDiffThreeAlongBonds G W)
    (h0 : ∀ x b, α 0 x b = 0) (hα : ∀ x b, ContDiffAt ℝ 3 (fun τ => α τ x b) 0) (i₀ i₁ : Fin p) :
    (∀ l : Fin p, iteratedFDeriv ℝ 1 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single l 1] =
      iteratedFDeriv ℝ 1 (formComposition T G W) 0 ![fun b : ↥T => motionComponent α ![l] b.1.1 b.1.2]) ∧
    iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α τ) W)) 0 ![Pi.single i₀ 1, Pi.single i₁ 1] =
      iteratedFDeriv ℝ 2 (formComposition T G W) 0
        ![fun b : ↥T => motionComponent α ![i₀] b.1.1 b.1.2, fun b : ↥T => motionComponent α ![i₁] b.1.1 b.1.2] +
      iteratedFDeriv ℝ 1 (formComposition T G W) 0 ![fun b : ↥T => motionComponent α ![i₀, i₁] b.1.1 b.1.2] := by
  obtain ⟨hJC, -, -⟩ := formCompositionJet_holds ℝ F j T G W hG
  set A : (Fin p → ℝ) → (↥T → imaginaryQuaternions) := fun τ b => α τ b.1.1 b.1.2 with hA
  have hA0 : A 0 = 0 := funext fun b => h0 _ _
  have hAC : ContDiffAt ℝ 3 A 0 := contDiffAt_pi.2 fun b => hα _ _
  have hext (τ) : extendByZero (A τ) = α τ := funext fun y => funext fun i => by
    unfold extendByZero; rw [dif_pos (hT (y, i))]
  have hcomp : (fun τ => G (leftTranslate (α τ) W)) = formComposition T G W ∘ A := funext fun τ => by
    simp only [Function.comp, formComposition, hext]
  have hC' := ChainRuleSteps.iteratedFDeriv_comp12 (formComposition T G W) A 0 (by simpa only [hA0] using hJC) hAC
  have component {k : ℕ} (hk : k ≤ 3) (r : Fin k → Fin p) : iteratedFDeriv ℝ k A 0
    (fun l => Pi.single (r l) 1) = fun b : ↥T => motionComponent α r b.1.1 b.1.2 := funext fun b =>
    FlowDerivative.iteratedFDeriv_bondMotion_apply (fun (c : ↥T) τ => α τ c.1.1 c.1.2)
    (fun _ => ContinuousLinearMap.id ℝ (Fin p → ℝ)) (fun c => hα _ _) k hk (fun l => Pi.single (r l) 1) b
  have hpart (l : Fin p) : iteratedFDeriv ℝ 1 A 0 ![Pi.single l 1] =
      fun b : ↥T => motionComponent α ![l] b.1.1 b.1.2 := by
    rw [← component (by decide) ![l]]
    congr 1; funext m; fin_cases m; rfl
  have hpart2 : iteratedFDeriv ℝ 2 A 0 ![Pi.single i₀ 1, Pi.single i₁ 1] =
      fun b : ↥T => motionComponent α ![i₀, i₁] b.1.1 b.1.2 := by
    rw [← component (by decide) ![i₀, i₁]]
    congr 1; funext m; fin_cases m <;> rfl
  refine ⟨fun l => by rw [hcomp, hC'.1, hA0, hpart], ?_⟩; rw [hcomp, hC'.2, hA0, hpart, hpart, hpart2]
end MotionComparison
open MotionComparison in
theorem twoMotionsCompare_proof (hJ : FormCompositionJet) : TwoMotionsCompare := by
  intro F F' j j' κ T T' G G' W W' I ι ι' ε₁ ε₂ E K μ α α' hT hT' hι hι' hG hG' hε₁ hε₂ hE hK hμ hEc h0 h0' hC₁ hC₁'
    hK1 hK1' hK2 hK2' hμ1 hμ2
  obtain ⟨-, hJe, -⟩ := hJ ℝ F j T G W hG; obtain ⟨-, hJe', -⟩ := hJ ℝ F' j' T' G' W' hG'
  let e : ↥I → ↥T := fun p => ⟨ι p, hT _⟩; let d : ↥I → ↥T' := fun p => ⟨ι' p, hT' _⟩
  have he : Function.Injective e := fun p q h => Subtype.ext (hι p.2 q.2 (congrArg Subtype.val h))
  have hd : Function.Injective d := fun p q h => Subtype.ext (hι' p.2 q.2 (congrArg Subtype.val h))
  have compare (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2)
      (A : Fin k → ↥T → imaginaryQuaternions) (B : Fin k → ↥T' → imaginaryQuaternions)
      (hA : ∀ l, ∑ b, ‖A l b‖ ≤ K) (hB : ∀ l, ∑ b, ‖B l b‖ ≤ K) (hAB : ∀ l, ∑ p, ‖A l (e p) - B l (d p)‖ ≤ μ) :
      |iteratedFDeriv ℝ k (formComposition T G W) 0 A - iteratedFDeriv ℝ k (formComposition T' G' W') 0 B| ≤
        ε₁ * K ^ k + 2 * ε₂ * K ^ k + E * k * K ^ (k - 1) * μ := by
    let M := iteratedFDeriv ℝ k (formComposition T G W) 0
    let N := iteratedFDeriv ℝ k (formComposition T' G' W') 0
    let U := fun i => A i ∘ e
    let V := fun i => B i ∘ d
    have left : ‖M A - labelled M e U‖ ≤ ε₂ * K ^ k := truncate_bound M e he hε₂ (by
      rintro c X hX ⟨l, hl⟩
      refine (congrArg norm (hJe k c X (by omega))).le.trans (hEc.unlabelled k _ X hk hk' hX ⟨l, ?_⟩)
      rintro ⟨p, hp, h⟩
      exact hl ⟨⟨p, hp⟩, Subtype.ext h⟩) A hA
    have right : ‖N B - labelled N d V‖ ≤ ε₂ * K ^ k := truncate_bound N d hd hε₂ (by
      rintro c X hX ⟨l, hl⟩
      refine (congrArg norm (hJe' k c X (by omega))).le.trans (hEc.unlabelled' k _ X hk hk' hX ⟨l, ?_⟩)
      rintro ⟨p, hp, h⟩
      exact hl ⟨⟨p, hp⟩, Subtype.ext h⟩) B hB
    have common := compare_matched (labelled M e) (labelled N d) hε₁ hE (by
      intro c X hX; rw [_root_.sub_apply, labelled_single, labelled_single]
      exact (congrArg norm (congrArg₂ (· - ·) (hJe k (e ∘ c) X (by omega))
        (hJe' k (d ∘ c) X (by omega)))).le.trans (hEc.labelled k c X hk hk' hX)) (by
      intro c X hX; rw [labelled_single]
      exact (congrArg norm (hJe' k (d ∘ c) X (by omega))).le.trans (hEc.bound k _ X hk hk' hX)) U V
      (fun i => (matched_mass e he (A i)).trans (hA i)) (fun i => (matched_mass d hd (B i)).trans (hB i)) hAB
    rw [Real.norm_eq_abs] at left right
    rw [abs_sub_comm (N B)] at right; change |M A - N B| ≤ _
    linarith only [common, left, right, abs_sub_le (M A) (labelled M e U) (N B),
      abs_sub_le (labelled M e U) (labelled N d V) (N B)]
  obtain ⟨x1, x2⟩ := derivs_along_motion_eq_formComposition T G W α hT hG h0 hC₁ 0 1
  obtain ⟨x1', x2'⟩ := derivs_along_motion_eq_formComposition T' G' W' α' hT' hG' h0' hC₁' 0 1
  let A {k : ℕ} (r : Fin k → Fin 2) := fun b : ↥T => motionComponent α r b.1.1 b.1.2
  let B {k : ℕ} (r : Fin k → Fin 2) := fun b : ↥T' => motionComponent α' r b.1.1 b.1.2
  simp only [← Finset.sum_coe_sort T] at hK1 hK2
  simp only [← Finset.sum_coe_sort T'] at hK1' hK2'
  simp only [← Finset.sum_coe_sort I] at hμ1 hμ2; refine ⟨fun l => ?_, ?_⟩
  · rw [x1 l, x1' l]
    simpa only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one] using!
      compare 1 le_rfl (by decide) ![A ![l]] ![B ![l]]
        (Fin.forall_fin_one.2 (hK1 l)) (Fin.forall_fin_one.2 (hK1' l))
        (Fin.forall_fin_one.2 (hμ1 l))
  · rw [x2, x2', add_sub_add_comm]
    have hp := compare 2 (by decide) le_rfl ![A ![0], A ![1]] ![B ![0], B ![1]] (Fin.forall_fin_two.2 ⟨hK1 0, hK1 1⟩)
      (Fin.forall_fin_two.2 ⟨hK1' 0, hK1' 1⟩) (Fin.forall_fin_two.2 ⟨hμ1 0, hμ1 1⟩)
    have hs := compare 1 le_rfl (by decide) ![A ![0, 1]] ![B ![0, 1]] (Fin.forall_fin_one.2 hK2)
      (Fin.forall_fin_one.2 hK2') (Fin.forall_fin_one.2 hμ2)
    refine (abs_add_le _ _).trans ((add_le_add hp hs).trans_eq ?_)
    norm_num <;> ring

open MotionComparison in
theorem secondDerivAlongMotionsClose_proof (hjet : FormCompositionJet) : SecondDerivAlongMotionsClose := by
  intro F j T G W W₀ ε E K μ hT hW hW₀ hε hE hK hμ hent hz hE2
  obtain ⟨-, hJe, -⟩ := hjet ℝ F j T G W hW; obtain ⟨-, hIe, hIb⟩ := hjet ℝ F j T G W₀ hW₀
  have n1 (Z : Fin 1 → ↥T → imaginaryQuaternions) : iteratedFDeriv ℝ 1 (formComposition T G W₀) 0 Z = 0 := by
    simpa using hIb 1 (fun _ => 0) (by decide) (fun _ => le_rfl) (fun c X hX => by simp [hz _ X hX]) Z
  have first (a : ↥T → imaginaryQuaternions) (ha : ∑ b, ‖a b‖ ≤ K) :
      |iteratedFDeriv ℝ 1 (formComposition T G W) 0 ![a]| ≤ ε * K := by
    refine (norm_apply_le_of_single_bound (iteratedFDeriv ℝ 1 (formComposition T G W) 0)
      ε hε ?_ ![a]).trans (mul_le_mul_of_nonneg_left ?_ hε)
    · intro c X hX; have h := hent 1 (fun l => (c l).1) X le_rfl (by decide) hX
      rw [hz _ X hX, sub_zero] at h; exact (congrArg norm (hJe 1 c X (by decide))).le.trans h
    · rwa [Fin.prod_univ_one]
  refine ⟨@fun α h0 hc hK1 => ?_, ?_⟩
  · rw [(derivs_along_motion_eq_formComposition T G W α hT hW h0 hc 0 0).1 0]
    exact first _ ((Finset.sum_coe_sort T fun b => ‖motionComponent α ![0] b.1 b.2‖).le.trans hK1)
  · intro α α₀ h0 h00 hc hc0 hKa hKb hK01 hμ'
    have h := (MotionComparison.derivs_along_motion_eq_formComposition T G W α hT hW h0 hc 0 1).2
    rw [h, (MotionComparison.derivs_along_motion_eq_formComposition T G W₀ α₀ hT hW₀ h00 hc0 0 1).2, n1, add_zero]
    let a (l : Fin 2) (b : ↥T) := motionComponent α ![l] b.1.1 b.1.2
    let b (l : Fin 2) (c : ↥T) := motionComponent α₀ ![l] c.1.1 c.1.2
    let a01 (c : ↥T) := motionComponent α ![0, 1] c.1.1 c.1.2
    simp only [← Finset.sum_coe_sort T] at hKa hKb hK01 hμ'
    have h2 : |iteratedFDeriv ℝ 2 (formComposition T G W) 0 ![a 0, a 1] -
        iteratedFDeriv ℝ 2 (formComposition T G W₀) 0 ![b 0, b 1]| ≤ ε * K ^ 2 + E * (2 : ℕ) * K ^ (2 - 1 : ℕ) * μ := by
      refine compare_matched (iteratedFDeriv ℝ 2 (formComposition T G W) 0) (iteratedFDeriv ℝ 2
        (formComposition T G W₀) 0) hε hE ?_ ?_ ![a 0, a 1] ![b 0, b 1] (Fin.forall_fin_two.2 ⟨hKa 0, hKa 1⟩)
        (Fin.forall_fin_two.2 ⟨hKb 0, hKb 1⟩) (Fin.forall_fin_two.2 ⟨hμ' 0, hμ' 1⟩)
      · intro c X hX; rw [_root_.sub_apply]
        exact (congrArg norm (congrArg₂ (· - ·) (hJe 2 c X (by decide)) (hIe 2 c X (by decide)))).le.trans
          (hent 2 _ X (by decide) le_rfl hX)
      · exact @fun c X hX => (congrArg norm (hIe 2 c X (by decide))).le.trans (hE2 _ X hX)
    rw [add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add h2 (first a01 hK01)).trans_eq ?_)
    norm_num <;> ring
end

open MotionComparison in
theorem secondOrderAlongMotionFormula_proof : SecondOrderAlongMotionFormula := by
  intro F j T G W α u₀ u₁ X₀ X₁ hT hG h1 h0 hα hp0 hp1
  obtain ⟨-, hJe, hJb⟩ := formCompositionJet_holds ℝ F j T G W hG
  have hF1 (Z : Fin 1 → ↥T → imaginaryQuaternions) : iteratedFDeriv ℝ 1 (formComposition T G W) 0 Z = 0 := by
    simpa using hJb 1 (fun _ => 0) (by decide) (fun _ => le_rfl) (fun c X hX => by simp [h1 _ X hX]) Z
  rw [(derivs_along_motion_eq_formComposition T G W α hT hG h0 hα 0 1).2, hF1, add_zero]
  conv_lhs =>
    rw [← sum_singleBondForm (fun b : ↥T => motionComponent α ![0] b.1.1 b.1.2),
      ← sum_singleBondForm (fun b : ↥T => motionComponent α ![1] b.1.1 b.1.2)]
  have hent (b k : ↥T) : iteratedFDeriv ℝ 2 (formComposition T G W) 0 ![singleBondForm b X₀, singleBondForm k X₁] =
      bondDeriv G W ![b.1, k.1] ![X₀, X₁] := by
    convert! hJe 2 ![b, k] ![X₀, X₁] (by norm_num) using 2 <;>
      funext l <;> fin_cases l <;> rfl
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hent ⊢
  rw [map_sum (fderiv ℝ (fderiv ℝ (formComposition T G W)) 0), _root_.sum_apply]
  simp only [map_sum, hp0, hp1, singleBondForm_smul, map_smul, _root_.smul_apply, smul_eq_mul, hent]
  simp only [← Finset.sum_coe_sort T]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion
open YangMills.Construction.BlockAverages
variable {F : BlockFrame}
namespace ChartedEnergyCoordinates
theorem sum_imaginaryCoord_smul_imaginaryUnit (w : imaginaryQuaternions) :
    ∑ α, imaginaryCoord α w • imaginaryUnit α = w := by
  rw [Fin.sum_univ_three]
  exact (Fin.sum_univ_three (fun d =>
    BondMoves.LocalReparametrization.imaginaryCoord d (w : ℍ[ℝ]) • BondMoves.imaginaryBasis d)).symm.trans
    (BondMoves.LocalReparametrization.sum_imaginaryCoord_smul_basis w)
theorem mem_sitesOfCells_top (hext : ∀ i, 2 ≤ F.extent i) (z : F.Cell) : z ∈ sitesOfCells (finiteCells F) F.top :=
  BlockAverages.mem_sitesOfCells_top.mpr (CellShares.mem_finiteCells hext z)
theorem mem_innerBonds_top (hext : ∀ i, 2 ≤ F.extent i) (b : F.Site F.top × Fin 4) :
    b ∈ innerBonds (finiteCells F) F.top := FrameTorusAction.mem_innerBonds_of_all_sites (mem_sitesOfCells_top hext) b
private theorem sum_bond_coord {α : Type} [DecidableEq α] (v : α → Fin 4 → imaginaryQuaternions)
    {B : Finset (α × Fin 4)} {y : α} {i : Fin 4} (hb : (y, i) ∈ B) :
    ∑ b : ↥B, ∑ j : Fin 3, imaginaryCoord j (v b.1.1 b.1.2) •
      (if b.1.1 = y ∧ b.1.2 = i then imaginaryUnit j else 0) = v y i := by
  rw [Finset.sum_eq_single_of_mem (⟨(y, i), hb⟩ : ↥B) (Finset.mem_univ _)]
  · simpa using sum_imaginaryCoord_smul_imaginaryUnit (v y i)
  · intro b _ hn
    have h : ¬ (b.1.1 = y ∧ b.1.2 = i) := fun e => hn (Subtype.ext (Prod.ext e.1 e.2)); simp [h]
theorem sum_directionMove_chartCoordinates (hext : ∀ i, 2 ≤ F.extent i)
    (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    (fun y i => ∑ l, chartCoordinates dw dv l • directionMove (chartDirections F l) y i) = dv := by
  funext y i; rw [← (chartCoordinateEquiv F).sum_comp, Fintype.sum_sum_type]
  simp only [chartCoordinates, chartDirections, Equiv.symm_apply_apply, coordinateOfIndex, directionOfIndex,
    directionMove, smul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
  exact sum_bond_coord dv (mem_innerBonds_top hext (y, i))
theorem sum_directionCoordinate_chartCoordinates (dw : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) (x : F.Site F.depth) (i : Fin 4) (hb : (x, i) ∈ chordBonds
    (finiteCells F)) : ∑ l, chartCoordinates dw dv l • directionCoordinate (chartDirections F l) x i = dw x i := by
  rw [← (chartCoordinateEquiv F).sum_comp, Fintype.sum_sum_type]
  simp only [chartCoordinates, chartDirections, Equiv.symm_apply_apply, coordinateOfIndex, directionOfIndex,
    directionCoordinate, smul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
  exact sum_bond_coord dw hb
/-- The coordinate identities hold for any observable ignoring the axial tree. -/
theorem inCoordinates (hext : ∀ i, 2 ≤ F.extent i)
    (G : (F.Site F.depth → Fin 4 → imaginaryQuaternions) → F.GaugeField F.top → ℝ)
    (hG : ∀ (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) V,
      (∀ b ∈ chordBonds (finiteCells F), w b.1 b.2 = w' b.1 b.2) → G w V = G w' V)
    (w dw : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (dv : F.Site F.top → Fin 4 → imaginaryQuaternions) :
    let R (p : F.Site F.depth → Fin 4 → imaginaryQuaternions) (σ : Fin (chartDimension F) → ℝ) :=
      G (fun x i => p x i + ∑ l, σ l • directionCoordinate (chartDirections F l) x i)
        (leftTranslate (fun y i => ∑ l, σ l • directionMove (chartDirections F l) y i) V)
    R w (chartCoordinates dw dv) = G (fun x i => w x i + dw x i) (leftTranslate dv V) ∧
      ∀ σ, R w (chartCoordinates dw (fun _ _ => 0) + σ) = R (fun x i => w x i + dw x i) σ := by
  dsimp only
  refine ⟨?_, fun σ => ?_⟩
  · rw [sum_directionMove_chartCoordinates hext]; refine hG _ _ _ fun b hb => ?_
    rw [sum_directionCoordinate_chartCoordinates dw dv _ _ hb]
  · have hm : (fun y i => ∑ l, (chartCoordinates dw (fun _ _ => 0) + σ) l • directionMove (chartDirections F l) y i) =
        fun y i => ∑ l, σ l • directionMove (chartDirections F l) y i := funext fun y => funext fun i => by
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [congrFun (congrFun (sum_directionMove_chartCoordinates hext dw (fun _ _ => 0)) y) i, zero_add]
    rw [hm]; refine hG _ _ _ fun b hb => ?_
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [sum_directionCoordinate_chartCoordinates dw _ _ _ hb, add_assoc]
end ChartedEnergyCoordinates
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
namespace TwoTori
open BlockOffsets
variable {F F' : BlockFrame}
abbrev LatticeOffset : Type := Fin 4 → ℤ
noncomputable def siteAtOffset (Y : F.Cell) (p : LatticeOffset) : F.Site F.depth := cellCentre F.depth Y + siteOfCoords F.depth p
def NearBox (L r : ℕ) (p : LatticeOffset) : Prop := ∀ i, |p i| ≤ (L : ℤ) * r + halfSide L
theorem cast_eq_two_mul_halfSide_add_one {L : ℕ} (hL : Odd L) : (L : ℤ) = 2 * halfSide L + 1 := by
  obtain ⟨k, hk⟩ := hL; simp [halfSide, hk]
theorem abs_quotient_le_of_nearBox {L : ℕ} (hL : Odd L) {r : ℕ} {x g q : ℤ} (hx : x = L * g + q)
    (hq1 : -halfSide L ≤ q) (hq2 : q ≤ halfSide L) (hn : |x| ≤ (L : ℤ) * r + halfSide L) : |g| ≤ (r : ℤ) := by
  have e := cast_eq_two_mul_halfSide_add_one hL
  by_contra! hc
  have h := mul_le_mul_of_nonneg_left (show (r : ℤ) + 1 ≤ |g| by omega) (Int.natCast_nonneg L)
  have he := abs_sub x q
  rw [show x - q = (L : ℤ) * g by omega, abs_mul, abs_of_nonneg (Int.natCast_nonneg L)] at he
  rw [mul_add, mul_one] at h
  have hq := abs_le.mpr (And.intro hq1 hq2); omega
theorem siteAtOffset_blockSplit (Y : F.Cell) (g q : LatticeOffset) : siteAtOffset Y (fun i =>
    (F.blockSide : ℤ) * g i + q i) = cellCentre F.depth (Y + siteOfCoords F.top g) + siteOfCoords F.depth q := by
  unfold siteAtOffset
  rw [cellCentre_add F.depth (by simp [BlockFrame.top]), top_sub_depth, add_assoc, ← siteOfCoords_add]
  congr 2; funext i; simp
theorem withinRadius_add_single {L r : ℕ} (hL : Odd L) {p g q : LatticeOffset} {j : Fin 4}
    (hp : ∀ i, p i = (L : ℤ) * g i + q i) (hq : q ∈ centredCube L) (hg : WithinRadius r g)
    (hp' : NearBox L r (p + Pi.single j 1)) (hqj : q j = halfSide L) : WithinRadius r (g + Pi.single j 1) := by
  have e := cast_eq_two_mul_halfSide_add_one hL
  intro i; rcases (open Classical in Decidable.em (i = j)) with rfl | hij
  · have h1 := hp' i; simp only [Pi.add_apply, Pi.single_eq_same] at h1 ⊢
    refine abs_quotient_le_of_nearBox hL (q := - halfSide L) ?_ le_rfl ?_ h1
    · rw [hp i, hqj]; linarith
    · have := (mem_centredCube_iff q).1 hq i; omega
  · simpa [Pi.single_eq_of_ne hij] using (hg i)
theorem refineSite_add_eq_siteAtOffset (Y : F.Cell) (g : LatticeOffset) : refineSite (Y + siteOfCoords F.top g) =
      siteAtOffset Y ((0 : LatticeOffset) + fun i => (F.blockSide : ℤ) * g i) := by
  rw [zero_add]
  exact (refineSite_add (F := F) F.depth le_rfl Y g).trans (by rw [GaugeFixing.refineSite_eq_cellCentre Y]; rfl)
theorem contourAverage_eq_of_agree {L : ℕ} (hF : F.blockSide = L) (hF' : F'.blockSide = L) (hL : Odd L)
    {Y : F.Cell} {Y' : F'.Cell} {X : F.GaugeField F.depth} {X' : F'.GaugeField F'.depth} (g : LatticeOffset) (d : Fin 4)
    (h : ∀ v k, (v - fun i => (L : ℤ) * g i) ∈ FlatPairing.twoBlockHull L d →
      (v + LatticeFractionalIntegration.basisVector k - fun i => (L : ℤ) * g i) ∈ FlatPairing.twoBlockHull L d →
      X (siteAtOffset Y v) k = X' (siteAtOffset Y' v) k) :
    contourAverage X ((Y + siteOfCoords F.top g, d) : F.Site (F.depth + 1) × Fin 4) =
      contourAverage X' ((Y' + siteOfCoords F'.top g, d) : F'.Site (F'.depth + 1) × Fin 4) := by
  simp only [contourAverage, hF, hF']; congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun π _ => ?_
  have hp := LatticePaths.allAlong_add (w := fun i => (L : ℤ) * g i) (LatticePaths.bondContour_spec π d hL.pos ha).1
  rw [refineSite_add_eq_siteAtOffset, refineSite_add_eq_siteAtOffset, hF, hF']
  exact congrArg (fun g : UnitQuaternion => (g : Quaternion ℝ))
    (ChartCoordinates.pathHolonomy_congr_of_offset_edges X X' (cellCentre F.depth Y) (cellCentre F'.depth Y') h _ _ hp)
theorem nearBox_of_mem_twoBlockHull {L r : ℕ} (hL : Odd L) {g v : LatticeOffset} {d : Fin 4}
    (hg : WithinRadius r g) (hg' : WithinRadius r (g + Pi.single d 1))
    (hv : (v - fun i => (L : ℤ) * g i) ∈ FlatPairing.twoBlockHull L d) :
    NearBox L r v := fun i => by
  have hL0 : (0 : ℤ) < L := by exact_mod_cast hL.pos
  have h1 := hv i
  have lower := mul_le_mul_of_nonneg_left (abs_le.1 (hg i)).1 hL0.le
  have upper := mul_le_mul_of_nonneg_left (abs_le.1 (hg' i)).2 hL0.le
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_one, mul_zero] at h1 upper
  rw [abs_le]; unfold halfSide
  constructor <;> linarith
section ChartAgreement
variable {L r : ℕ} (hF : F.blockSide = L) (hF' : F'.blockSide = L) (hL : Odd L)
    (hs : ∀ i, 2 ≤ F.extent i) (hs' : ∀ i, 2 ≤ F'.extent i)
    (hsr : ∀ i, 2 * r + 2 < F.extent i) (hsr' : ∀ i, 2 * r + 2 < F'.extent i)
    {w : F.Site F.depth → Fin 4 → imaginaryQuaternions} {w' : F'.Site F'.depth → Fin 4 → imaginaryQuaternions}
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top} {Y : F.Cell} {Y' : F'.Cell}
    (hV : ∀ b, BondWithinRadius r b → V (Y + siteOfCoords F.top b.1) b.2 = V' (Y' + siteOfCoords F'.top b.1) b.2)
    (hw : ∀ (g q : LatticeOffset) (j : Fin 4), WithinRadius r g → q ∈ centredCube L →
      fineBondAt Y g q j ∈ chordBonds (finiteCells F) → w (fineBondAt Y g q j).1 j = w' (fineBondAt Y' g q j).1 j)
include hF hF' hL hs hs' hV hw
theorem chartedField_eq (p : LatticeOffset) (j : Fin 4) (hp : NearBox L r p) (hp' : NearBox L r (p + Pi.single j 1)) :
    chartedField w V (siteAtOffset Y p) j = chartedField w' V' (siteAtOffset Y' p) j := by
  obtain ⟨g, q, hq, hpq⟩ := centredCube_exists_remainder hL p
  have hg : WithinRadius r g := fun i => by
    have := (mem_centredCube_iff q).1 hq i; exact abs_quotient_le_of_nearBox hL (hpq i) this.1 this.2 (hp i)
  have hpe : p = fun i => (L : ℤ) * g i + q i := funext hpq
  have splitAt {G : BlockFrame} (Z : G.Cell) (hG : G.blockSide = L) :
      siteAtOffset Z p = cellCentre G.depth (Z + siteOfCoords G.top g) + siteOfCoords G.depth q := by
    rw [hpe, ← hG]; exact siteAtOffset_blockSplit Z g q
  have hqF : q ∈ centredCube F.blockSide := by rw [hF]; exact hq
  have hqF' : q ∈ centredCube F'.blockSide := by rw [hF']; exact hq
  have hLF : Odd F.blockSide := by rw [hF]; exact hL
  have hLF' : Odd F'.blockSide := by rw [hF']; exact hL
  rw [splitAt Y hF, splitAt Y' hF']
  have c1 := isCrossingBond_iff hLF hs (Y + siteOfCoords F.top g) q hqF j; rw [hF] at c1
  obtain ⟨hc12, ht12⟩ := TwoTopLabels.bondKind_iff hLF hs hLF' hs' (hF'.trans hF.symm) Y Y' g g q hqF j
  have e1 := enclosingCell_offset hLF hs (Y + siteOfCoords F.top g) q hqF
  have e2 := enclosingCell_offset hLF' hs' (Y' + siteOfCoords F'.top g) q hqF'
  have hwq : ¬ IsAxialTreeBond (fineBondAt Y g q j) → w (fineBondAt Y g q j).1 j = w' (fineBondAt Y' g q j).1 j :=
    fun ht => hw g q j hg hq
      ((blocksCoverLowerLevel.mem_chordBonds_iff hLF (fun i => (by decide : 0 < 2).trans_le (hs i)) _).mpr ht)
  simp only [fineBondAt] at hwq; unfold chartedField
  by_cases hc : q j = halfSide L
  · rw [if_pos (c1.2 hc), if_pos (hc12.mp (c1.2 hc)), e1, e2, hwq (fun ht => ht.1 (c1.2 hc))]
    have := hV (g, j) ⟨hg, withinRadius_add_single hL hpq hq hg hp' hc⟩
    simp only at this; rw [this]
  · have hn := mt c1.mp hc; rw [if_neg hn, if_neg (mt hc12.mpr hn)]
    by_cases ht : IsAxialTreeBond (fineBondAt Y g q j)
    · simp only [fineBondAt] at ht; rw [if_pos ht, if_pos (ht12.mp ht)]
    · simp only [fineBondAt] at ht; rw [if_neg ht, if_neg (mt ht12.mpr ht), hwq ht]
theorem contourAverage_chartedField_eq
    (g : LatticeOffset) (d : Fin 4) (hg : WithinRadius r g) (hg' : WithinRadius r (g + Pi.single d 1)) :
    contourAverage (chartedField w V) ((Y + siteOfCoords F.top g, d) : F.Site (F.depth + 1) × Fin 4) =
      contourAverage (chartedField w' V') ((Y' + siteOfCoords F'.top g, d) : F'.Site (F'.depth + 1) × Fin 4) :=
  contourAverage_eq_of_agree hF hF' hL (Y := Y) (Y' := Y') (X := chartedField w V)
    (X' := chartedField w' V') g d
    (fun v k h1 h2 => chartedField_eq hF hF' hL hs hs' hV hw v k (nearBox_of_mem_twoBlockHull hL hg hg' h1)
      (nearBox_of_mem_twoBlockHull hL hg hg' h2))
theorem blockFit_eq_of_agree
    (g : LatticeOffset) (d : Fin 4) (hg : WithinRadius r g) (hg' : WithinRadius r (g + Pi.single d 1)) :
    blockFit (chartedField w V) V ((Y + siteOfCoords F.top g, d) : F.Site (F.depth + 1) × Fin 4) =
      blockFit (chartedField w' V') V' ((Y' + siteOfCoords F'.top g, d) : F'.Site (F'.depth + 1) × Fin 4) := by
  have hm := contourAverage_chartedField_eq hF hF' hL hs hs' hV hw g d hg hg'
  have hv := hV (g, d) ⟨hg, hg'⟩; simp only at hv
  unfold blockFit; simp only; rw [hm, hv]
omit hs hs'
include hsr hsr'
theorem chartedField_agree_near {s R : ℕ}
    {h o : LatticeOffset} (hh : WithinRadius s h) (ho : o ∈ centredCube L) (hR : R + L * s ≤ L * r) :
    AgreeOnBox (chartedField w V) (chartedField w' V') (fineBondAt Y h o 0).1 (fineBondAt Y' h o 0).1 R := by
  have hpos := hL.pos
  have hper {G : BlockFrame} (hG : G.blockSide = L) (hsG : ∀ i, 2 * r + 2 < G.extent i) (i) :
      2 * R + 2 < G.period G.depth i := by
    rw [period_depth, hG]
    exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (L * s)]) (Nat.mul_lt_mul_of_pos_right (hsG i) hpos)
  refine ⟨hper hF hsr, hper hF' hsr', fun b hb => ?_⟩
  let p : LatticeOffset := fun l => (L : ℤ) * h l + o l
  have hsite {G : BlockFrame} (Z : G.Cell) (hG : G.blockSide = L) :
      (fineBondAt Z h o 0).1 + siteOfCoords G.depth b.1 = siteAtOffset Z (p + b.1) := by
    have e : siteAtOffset Z p = (fineBondAt Z h o 0).1 := by
      unfold p; rw [← hG]; exact siteAtOffset_blockSplit Z h o
    rw [← e]; unfold siteAtOffset; rw [add_assoc, ← siteOfCoords_add]
  have near (v : LatticeOffset) (hv : WithinRadius R v) : NearBox L r (p + v) := fun l => by
    have a := abs_le.1 (hh l); have b₀ := (mem_centredCube_iff o).1 ho l
    have d := abs_le.1 (hv l); have lo := mul_le_mul_of_nonneg_left a.1 (Int.natCast_nonneg L)
    have hi := mul_le_mul_of_nonneg_left a.2 (Int.natCast_nonneg L)
    simp only [p, Pi.add_apply, abs_le]
    constructor <;> linarith
  rw [hsite Y hF, hsite Y' hF']
  refine chartedField_eq hF hF' hL (fun i => by have := hsr i; omega)
    (fun i => by have := hsr' i; omega) hV hw (p + b.1) b.2 (near _ hb.1) ?_
  have := near _ hb.2; rwa [← add_assoc] at this
end ChartAgreement
theorem sum_innerBonds_eq_of_support (hs : ∀ i, 2 ≤ F.extent i) (D : F.Site (F.depth + 1) × Fin 4 → ℝ)
    (Cx : F.Cell) (hD : ∀ c : F.Site (F.depth + 1) × Fin 4, Cx ≠ c.1 → Cx ≠ c.1 + unitStep F.top c.2 → D c = 0) :
    ∑ c ∈ innerBonds (finiteCells F) (F.depth + 1), D c = ∑ d : Fin 4, (D (Cx, d) + D (Cx - unitStep F.top d, d)) := by
  rw [← BlockOffsets.sum_bonds_touching hs Cx D]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun c hc hd => ?_
  exact hD c (fun h => hd (Finset.mem_filter.mpr ⟨hc, Or.inl h.symm⟩))
    (fun h => hd (Finset.mem_filter.mpr ⟨hc, Or.inr h.symm⟩))
theorem sharesAndContoursAgree (hch : ColdEstimatesAtEveryDepth) : ChartResponse.SharesAndContoursAgreeOnTwoTori := by
  intro a L c ha hodd hL40 hc; obtain ⟨N, hN0, hNc⟩ := hch a L c ha hodd hL40 hc
  have hσA : 0 < c.σA := hc.positivity.2.2.2.1
  let D := c.σA ^ 2 * N 0; have hD0 : 0 < D := mul_pos (sq_pos_of_pos hσA) (hN0 0)
  refine ⟨((centredCube L).card : ℝ) * D + 1, by positivity, ?_⟩
  intro F F' w w' V V' Y Y' r hr hT hT' ht hsm hsm' hag hww
  have hF := hT.1; have hF' := hT'.1
  have hs := hT.2.extent_ge (by decide : 2 ≤ 64)
  have hs' := hT'.2.extent_ge (by decide : 2 ≤ 64); obtain ⟨sd0, sd0', -, hV⟩ := hag
  have sd (i) : 2 * r + 2 < F.extent i := (sd0 i).resolve_left ((Nat.zero_lt_succ 1).trans_le (hs i)).ne'
  have sd' (i) : 2 * r + 2 < F'.extent i := (sd0' i).resolve_left ((Nat.zero_lt_succ 1).trans_le (hs' i)).ne'
  have hLpos : 0 < L := hodd.pos
  have hsh (o) (ho : o ∈ centredCube L) : |minimalSiteShare a (siteAtOffset Y o) (chartedField w V) -
        minimalSiteShare a (siteAtOffset Y' o) (chartedField w' V')| ≤ D * Real.exp (-(c.δ₁ * r)) := by
    have hag2 : AgreeOnBox (chartedField w V) (chartedField w' V') (siteAtOffset Y o) (siteAtOffset Y' o) r := by
      have h := chartedField_agree_near hF hF' hodd sd sd' hV hww (s := 0) (h := 0) (R := r)
        (by intro i; simp) ho (by simpa using Nat.le_mul_of_pos_left r hLpos)
      simpa only [fineBondAt, siteAtOffset, GaugeFixing.siteOfCoords_zero, add_zero] using h
    have hcmp := hNc.2 F F' c.σA _ _ _ _ r hT hT' ht hσA le_rfl hsm.small_curvature hsm'.small_curvature hag2
    have h1 := hcmp.siteShare_deriv_close 0 Fin.elim0 Fin.elim0 (fun l => l.elim0) (fun l => l.elim0)
    rw [bondDeriv_eq_of_order_zero, bondDeriv_eq_of_order_zero] at h1
    exact h1.trans (le_of_eq (by simp [D, derivativeScale]))
  refine ⟨?_, contourAverage_chartedField_eq hF hF' hodd hs hs' hV hww⟩
  have hLF : Odd F.blockSide := by rw [hF]; exact hodd
  have hLF' : Odd F'.blockSide := by rw [hF']; exact hodd
  have hfits : ∑ cb ∈ (innerBonds (finiteCells F) F.top).filter (fun cb => cb.1 = Y ∨ cb.1 + unitStep F.top cb.2 = Y),
    blockFit (chartedField w V) V cb = ∑ cb ∈ (innerBonds (finiteCells F') F'.top).filter
    (fun cb => cb.1 = Y' ∨ cb.1 + unitStep F'.top cb.2 = Y'), blockFit (chartedField w' V') V' cb := by
    rw [BlockOffsets.sum_bonds_touching hs Y, BlockOffsets.sum_bonds_touching hs' Y']
    refine Finset.sum_congr rfl fun d _ => ?_
    have hz : WithinRadius r (0 : LatticeOffset) := fun i => by simp
    have he : WithinRadius r (Pi.single d 1 : LatticeOffset) := fun i => by
      by_cases hi : i = d
      · simpa [hi] using (by exact_mod_cast hr : (1 : ℤ) ≤ r)
      · simp [Pi.single_eq_of_ne hi]
    have hne : WithinRadius r (-(Pi.single d 1) : LatticeOffset) := fun i => by simpa using he i
    have h0 := blockFit_eq_of_agree hF hF' hodd hs hs' hV hww 0 d hz (by simpa using he)
    have h1 := blockFit_eq_of_agree hF hF' hodd hs hs' hV hww (-(Pi.single d 1)) d hne (by simpa using hz)
    simp only [BlockAverages.siteOfCoords_zero, add_zero] at h0
    simp only [BlockAverages.siteOfCoords_neg, ← sub_eq_add_neg] at h1
    exact congrArg₂ (fun x y : ℝ => x + y) h0 h1
  unfold cellEnergyShare
  rw [hfits, BlockOffsets.sum_block_eq hLF hs, BlockOffsets.sum_block_eq hLF' hs', hF, hF', add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hsh).trans ?_)
  rw [nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le
end TwoTori
end YangMills.Construction.ColdStepAtMirrorFrames
