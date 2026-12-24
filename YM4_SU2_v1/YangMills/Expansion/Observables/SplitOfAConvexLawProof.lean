import YangMills.Expansion.Observables.SeparatedGasProductsProof
open MeasureTheory
namespace YangMills.Construction.ConvexDecoupling
open ResponseInTheExpansion (restrictCLM_congr)
open ClusterExpansionOfAStep ColdStepAtMirrorFrames ClusterExpansionOfAStep.BallLaws
set_option linter.unusedSectionVars false
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] {ρ m κ : ℝ}
open LocalCalculus FrozenPotentialFactorization in
/-- Integrate each factor on its own coordinates, filling the unused bonds by zero. -/
theorem exists_integral_mul_eq_of_separate (S : Finset ι) : ∃ (uf : (BondField ι → ℝ) → ℝ) (ug : (BondField ι → ℝ) → ℝ),
      (∀ f' g' : BondField ι → ℝ, (∀ η η' : BondField ι, (∀ b ∈ S, η b = η' b) → f' η = f' η') →
        (∀ η η' : BondField ι, (∀ b, b ∉ S → η b = η' b) → g' η = g' η') → ∫ η, f' η * g' η = uf f' * ug g') := by
  let i : {b // b ∈ S} → ι := Subtype.val
  let j : {b // b ∉ S} → ι := Subtype.val
  refine ⟨fun f => ∫ ξ, f (pushforwardField i ξ), fun g => ∫ ζ, g (pushforwardField j ζ), ?_⟩
  intro f g hf hg
  refine integral_eq_mul_of_factor_subtype S (fun ξ => f (pushforwardField i ξ))
    (fun ζ => g (pushforwardField j ζ)) _ fun η => congrArg₂ (· * ·) (hf η _ ?_) (hg η _ ?_)
  · exact fun b hb => (pushforwardField_apply_image i Subtype.val_injective (fun x => η (i x)) ⟨b, hb⟩).symm
  · exact fun b hb => (pushforwardField_apply_image j Subtype.val_injective (fun x => η (j x)) ⟨b, hb⟩).symm
theorem ratio_integral_mul_eq_of_product_density (S : Finset ι) (a b' f g : BondField ι → ℝ) (D : BondField ι → ℝ)
    (hD : ∀ η, D η = a η * b' η) (ha : ∀ η η' : BondField ι, (∀ b ∈ S, η b = η' b) → a η = a η')
    (hb : ∀ η η' : BondField ι, (∀ b, b ∉ S → η b = η' b) → b' η = b' η') (hf : ∀ η η' : BondField ι,
    (∀ b ∈ S, η b = η' b) → f η = f η') (hg : ∀ η η' : BondField ι, (∀ b, b ∉ S → η b = η' b) → g η = g η') :
    (∫ η, f η * g η * D η) / ∫ η, D η = ((∫ η, f η * D η) / ∫ η, D η) * ((∫ η, g η * D η) / ∫ η, D η) := by
  obtain ⟨uf, ug, h⟩ := exists_integral_mul_eq_of_separate S
  have hfa (η η' : BondField ι) (e : ∀ i ∈ S, η i = η' i) : f η * a η = f η' * a η' :=
    congrArg₂ (· * ·) (hf η η' e) (ha η η' e)
  have hgb (η η' : BondField ι) (e : ∀ i, i ∉ S → η i = η' i) : g η * b' η = g η' * b' η' :=
    congrArg₂ (· * ·) (hg η η' e) (hb η η' e)
  simp_rw [hD, mul_mul_mul_comm (f _) (g _), ← mul_assoc (f _), mul_left_comm (g _) (a _)]
  rw [h _ _ hfa hgb, h _ _ ha hb, h _ _ hfa hb, h _ _ ha hgb]
  by_cases h0 : uf a * ug b' = 0
  · simp [h0]
  · field_simp
theorem ballExpectation_prod_splitPotential {Ψ : BondField ι → ℝ} {p : ℝ → ℝ} {c : ℝ}
    (hρ : 0 < ρ) (hp : IsCutoff ρ p) {I : Finset α} {Lam X : α → Finset ι} {F : α → BondField ι → ℝ}
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Lam i) (Lam j)) (hX : ∀ i ∈ I, X i ⊆ Lam i)
    (hread : ∀ i ∈ I, ∀ η η' : BondField ι, (∀ b ∈ X i, η b = η' b) → F i η = F i η')
    (hcont : Continuous (splitPotential c I Lam Ψ)) (J : Finset α) (hJ : J ⊆ I) :
    ballExpectation (cutoffFactor ρ p) (splitPotential c I Lam Ψ) (fun η => ∏ i ∈ J, F i η) =
      ∏ i ∈ J, ballExpectation (cutoffFactor ρ p) (splitPotential c I Lam Ψ) (F i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h := ConvexObservables.integral_ballDensity_pos hρ hp hcont
    simp only [Finset.prod_empty]; simpa only [ballExpectation, one_mul] using! div_self h.ne'
  | insert i s hi ih =>
    have hiI : i ∈ I := hJ (Finset.mem_insert_self i s)
    have hsI : s ⊆ I := fun j hj => hJ (Finset.mem_insert_of_mem hj); rw [Finset.prod_insert hi, ← ih hsI]
    let S := Lam i
    let rest : BondField ι → ℝ := fun η =>
      ∑ j ∈ I.erase i, Ψ (restrictCLM (Lam j) η) + gaussianOn c (Finset.univ \ I.biUnion Lam) η
    have hoff : ∀ j ∈ I.erase i, ∀ b ∈ Lam j, b ∉ S := fun j hj b hb hbS =>
      match Finset.mem_erase.mp hj with | ⟨hne, hjI⟩ => Finset.disjoint_left.mp (hdis j hjI i hiI hne) hb hbS
    simp only [ballExpectation, Finset.prod_insert hi]
    refine ratio_integral_mul_eq_of_product_density S (fun η => (∏ b ∈ S, cutoffFactor ρ p ‖η b‖) * Real.exp
      (-Ψ (restrictCLM S η))) (fun η => (∏ b ∈ Finset.univ \ S, cutoffFactor ρ p ‖η b‖) * Real.exp (-rest η))
      (F i) (fun η => ∏ j ∈ s, F j η) _ ?_ ?_ ?_ ?_ ?_
    · intro η
      rw [ballDensity, radialWeightProd, ← Finset.prod_mul_prod_compl S, Finset.compl_eq_univ_sdiff,
        splitPotential, ← Finset.add_sum_erase I _ hiI, add_assoc, neg_add, Real.exp_add, mul_mul_mul_comm]
    · intro η η' e; rw [restrictCLM_congr S e]
      exact congrArg (· * _) (Finset.prod_congr rfl fun b hb => by rw [e b hb])
    · intro η η' e
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun b hb => by rw [e b (Finset.mem_sdiff.mp hb).2])
        (congrArg (fun x => Real.exp (-x)) ?_)
      unfold rest gaussianOn
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ?_)
        (congrArg (_ * ·) (Finset.sum_congr rfl fun b hb => ?_))
      · rw [restrictCLM_congr (Lam j) fun b hb => e b (hoff j hj b hb)]
      · rw [e b fun hbS => (Finset.mem_sdiff.mp hb).2 (Finset.mem_biUnion.mpr ⟨i, hiI, hbS⟩)]
    · exact fun η η' e => hread i hiI η η' fun b hb => e b (hX i hiI hb)
    · refine @fun η η' e => Finset.prod_congr rfl fun j hj => hread j (hsI hj) η η' fun b hb => e b ?_
      exact hoff j (Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj), hsI hj⟩) b (hX j (hsI hj) hb)
theorem productMeanNearMeanProduct_of_segment (hseg : ConvexLawSegmentBound) : ProductMeanNearMeanProduct := by
  intro ι α _ _ _ ρ m κ A c C₁ d Ψ K p hρ hm hκ hp hd H hA hc hf I Lam X F P B hdis hX hF hread hP hB1 hB2 G E hG hGle hGF
  have hc0 : 0 ≤ c := by linarith
  have hΦ := isUniformlyConvexDecaying_splitPotential hρ hd H hc hm hdis
  have hA₀ := sum_kernel_with_diagonal_le (c := c) hA
  have hcontΨ : Continuous Ψ := H.smooth.continuous
  have hcontΦ : Continuous (splitPotential c I Lam Ψ) := hΦ.smooth.continuous
  have hmem0 (b) : ‖(0 : BondField ι) b‖ < ρ := by simpa using hρ
  have hP0 : ∀ i ∈ I, 0 ≤ P i := fun i hi => (abs_nonneg _).trans (hP i hi 0 hmem0)
  set Z := I.biUnion X with hZ; set Sm := ∑ b ∈ Z, ∑ b', B b' * Real.exp (-(κ * d b b')) with hSm
  set e := 4 * ρ * (1 + A) * 2 * Sm with he
  -- Compare to the split law once for the product, and once for each factor.
  have seg (g f : BondField ι → ℝ) (M δ : ℝ) (hg : Measurable g) (hf' : Measurable f)
      (hread' : ∀ η η' : BondField ι, (∀ b ∈ Z, η b = η' b) → f η = f η')
      (h₁ : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |g η| ≤ M) (h₂ : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |f η| ≤ M)
      (hδ : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |g η - f η| ≤ δ * M) :
      |ballExpectation (cutoffFactor ρ p) Ψ g - ballExpectation (cutoffFactor ρ p) (splitPotential c I Lam Ψ) f| ≤
        (δ + e) * M := by
    have a := ConvexObservables.abs_ballExpectation_sub_le_of_measurableOnBalls
      ConvexObservables.normalizedBallLaw_isProbability hρ hp hcontΨ hg hf' (fun _ _ => rfl) (fun _ _ => rfl) h₁ h₂ hδ
    have b := hseg ι ρ m κ A (2 * M) d (splitPotential c I Lam Ψ) Ψ _ K p hρ hm hκ hp hd hΦ H hA₀ hA Z f B
      hf' hread' (fun x y hx hy => (abs_sub _ _).trans ((add_le_add (h₂ x hx) (h₂ y hy)).trans_eq (two_mul M).symm))
      (fun η hη b => bondGradNorm_sub_splitPotential_le hρ H hc0 hf hdis hB1 hB2 hη b)
    exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by rw [he]; ring))
  have bound (Y : α → BondField ι → ℝ) (hY : ∀ i ∈ I, ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |Y i η| ≤ P i)
      (η : BondField ι) (h : ∀ b, ‖η b‖ < ρ) : |∏ i ∈ I, Y i η| ≤ ∏ i ∈ I, P i := by
    rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hY i hi η h
  have T1 := seg (fun η => ∏ i ∈ I, G i η) (fun η => ∏ i ∈ I, F i η) (∏ i ∈ I, P i) (I.card * E)
    (Finset.measurable_fun_prod _ hG) (Finset.measurable_fun_prod _ hF) (fun η η' e =>
    Finset.prod_congr rfl fun i hi => hread i hi η η' fun b hb => e b (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩))
    (bound G hGle) (bound F hP) (fun η h => FiniteProductEstimates.norm_prod_sub_le_relative I (fun i => G i η)
    (fun i => F i η) P E (fun i hi => hGle i hi η h) (fun i hi => hP i hi η h) (fun i hi => hGF i hi η h))
  have T2 := FiniteProductEstimates.norm_prod_sub_le_relative I (fun i => ballExpectation (cutoffFactor ρ p) Ψ (G i))
    (fun i => ballExpectation (cutoffFactor ρ p) (splitPotential c I Lam Ψ) (F i)) P (E + e)
    (fun i hi => CutoffExpectation.abs_le (Ψ := Ψ) (p := p) (hP0 i hi) (hGle i hi))
    (fun i hi => CutoffExpectation.abs_le (Ψ := splitPotential c I Lam Ψ) (p := p) (hP0 i hi) (hP i hi))
    (fun i hi => seg (G i) (F i) (P i) E (hG i hi) (hF i hi)
      (fun η η' e => hread i hi η η' fun b hb => e b (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩))
      (hGle i hi) (hP i hi) (hGF i hi))
  rw [Real.norm_eq_abs, abs_sub_comm] at T2
  rw [ballExpectation_prod_splitPotential (c := c) hρ hp hdis hX hread hcontΦ I (Finset.Subset.refl I)] at T1
  refine (abs_sub_le _ _ _).trans ((add_le_add T1 T2).trans_eq ?_); rw [he, hSm, hZ]; ring
end YangMills.Construction.ConvexDecoupling
