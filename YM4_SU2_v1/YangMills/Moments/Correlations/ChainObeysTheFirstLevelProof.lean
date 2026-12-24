import YangMills.Moments.Correlations.MomentsNearAProductAtAFarLevelProof
import YangMills.Moments.Correlations.CumulantOfTheBottomCurvatureProof
import YangMills.Moments.Correlations.ChainIsBuiltDownwardProof

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open Filter TorusFields TorusLumps TorusPaths WeightedResponses ResponseInTheExpansion RenormalizationStepParameters
namespace LevelChainFirstOrder
open GaussianEnergy (levelEnergyForm map_levelEnergyForm levelEnergyForm_self)
attribute [local instance] TreeGaugeSubspace.levelBondFintype
section Energy
variable {L : ℕ} [NeZero L] {a : ℝ}

/-- The zero-defect extension represents the pullback of a linear observable from the lower chain. -/
private def liftZero {s n : ℕ} [NeZero n] (z : LevelChain L s (n * L)) : LevelChain L (s + 1) n :=
  attachTop z fun e c => MomentLaw.contourAverage L (chainTop s (n * L) z e) c
private theorem defect_liftZero {s n : ℕ} [NeZero n] (z : LevelChain L s (n * L)) (e : Fin 3) (c : TorusBond n) :
    chainDefect (liftZero z) e c = 0 := sub_self _
private theorem form_liftZero (ha : 0 ≤ a) {s n : ℕ} [NeZero n] (z : LevelChain L s (n * L)) (x : LevelChain L (s + 1) n) :
    levelEnergyForm ha (s + 1) n (liftZero z) x = levelEnergyForm ha s (n * L) z (chainLower x) := by
  rw [GaussianEnergy.levelEnergyForm_succ]
  simp only [defect_liftZero, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]; rfl

theorem canonicalGaussian_lower {s n : ℕ} [NeZero n] (ha : 0 ≤ a)
    {μ : Measure (LevelChain L (s + 1) n)} (hμ : IsCanonicalGaussian (levelEnergy a (s + 1) n) μ) :
    IsCanonicalGaussian (levelEnergy a s (n * L)) (μ.map chainLower) := by
  have := hμ.isProbabilityMeasure
  have hm := measurable_chainLower (L := L) s n
  have hB := GaussianEnergy.levelEnergyForm_psd (L := L) ha s (n * L)
  refine ⟨inferInstance, fun f hf => ?_⟩
  obtain ⟨w, hw⟩ := exists_representing_of_diagonal_kernel _ ⟨hB.comm⟩ f
    (fun x hx => hf x (by rwa [← levelEnergyForm_self ha]))
  have he : ⇑(levelEnergyForm ha s (n * L) w) ∘ chainLower = ⇑(levelEnergyForm ha (s + 1) n (liftZero w)) :=
    funext fun x => (form_liftZero ha w x).symm
  have hv := GaussianEnergy.variance_of_form hB w; simp only [levelEnergyForm_self] at hv
  rw [← hw, Measure.map_map (LinearMap.continuous_of_finiteDimensional _).measurable hm,
    he, map_levelEnergyForm ha hμ, form_liftZero, show chainLower (liftZero w) = w from rfl, hv, levelEnergyForm_self]

theorem canonicalGaussian_chainDescend (ha : 0 ≤ a) (s d n : ℕ) [NeZero n]
    {μ : Measure (LevelChain L (s + d) n)} (hμ : IsCanonicalGaussian (levelEnergy a (s + d) n) μ) :
    IsCanonicalGaussian (levelEnergy a s (fineSide L d n)) (μ.map (chainDescend s d n)) := by
  induction d generalizing n with
  | zero =>
    change IsCanonicalGaussian (levelEnergy (L := L) a s n) (μ.map id)
    rw [Measure.map_id]; exact hμ
  | succ d ih =>
    have h := ih (n * L) (canonicalGaussian_lower ha hμ)
    rwa [Measure.map_map (measurable_chainDescend s d _) (measurable_chainLower _ _)] at h

theorem curl_eq_zero_of_ordered {m : ℕ} [NeZero m] {A : TorusBond m → ℝ} (h : ∀ p ∈
    plaquettesIn (Finset.univ : Finset (TorusSite m)), curl A p = 0) (p : TorusPlaquette m) : curl A p = 0 := by
  obtain ⟨x, μ', ν⟩ := p
  rcases lt_trichotomy μ' ν with hl | he | hg
  · exact h _ (by simp [plaquettesIn, hl])
  · subst he; simp only [curl]; ring
  · have := h (x, ν, μ') (by simp [plaquettesIn, hg]); simp only [curl] at this ⊢; linarith
end Energy
section Noise
variable {L : ℕ} [NeZero L] {a ρ cK : ℝ} {n₀ : ℕ}
@[reducible] private def chainNoiseFintype (L : ℕ) [NeZero L] : (s n : ℕ) → [NeZero n] → Fintype (ChainNoise L s n)
  | 0, n, _ => inferInstanceAs (Fintype (Fin 3 × TorusPlaquette n))
  | s + 1, n, _ => by
    letI := chainNoiseFintype L s (n * L)
    exact inferInstanceAs (Fintype (ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n)))
attribute [local instance] chainNoiseFintype
private def noiseFunctional : (s n : ℕ) → [NeZero n] → ChainNoise L s n → LevelChain L s n →ₗ[ℝ] ℝ
  | 0, n, _, i =>
      let j : Fin 3 × TorusPlaquette n := i
      (curlAtLinear j.2).comp (LinearMap.proj j.1)
  | s + 1, n, _, i => Sum.elim (fun j => noiseFunctional s (n * L) j ∘ₗ chainLowerLinear s n)
      (fun j => TreeGaugeSubspace.chainDefectLinear s n j.1 j.2)
      (show ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n) from i)
private def baseNoise : (s n : ℕ) → Fin 3 → TorusPlaquette (fineSide L s n) → ChainNoise L s n
  | 0, _, e, p => (show Fin 3 × TorusPlaquette _ from (e, p))
  | s + 1, n, e, p => (show ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n) from Sum.inl (baseNoise s (n * L) e p))
private theorem noiseFunctional_baseNoise : ∀ (s n : ℕ) [NeZero n] (e : Fin 3)
    (p : TorusPlaquette (fineSide L s n)) (X : LevelChain L s n),
    noiseFunctional s n (baseNoise s n e p) X = curl (chainBottom s n X e) p
  | 0, _, _, _, _, _ => rfl
  | s + 1, n, _, e, p, X => noiseFunctional_baseNoise s (n * L) e p (chainLower X)

/-- Lift all representatives together. The new defects are orthogonal to the old
ones and have variance `a⁻¹`, while the curl coordinates only need a representative. -/
private theorem noise_representative (ha : 0 < a) : ∀ (s n : ℕ) [NeZero n] (i : ChainNoise L s n),
    ∃ w : LevelChain L s n, noiseFunctional s n i = levelEnergyForm ha.le s n w ∧ ((∀ e p, baseNoise s n e p ≠ i) →
        noiseFunctional s n i w = a⁻¹ ∧ ∀ j, j ≠ i → noiseFunctional s n j w = 0)
  | 0, n, _, i => by
    let j : Fin 3 × TorusPlaquette n := i
    have hB := GaussianEnergy.levelEnergyForm_psd (L := L) ha.le 0 n
    suffices ∀ X, levelEnergy (L := L) a 0 n X = 0 → noiseFunctional (L := L) 0 n i X = 0 by
      obtain ⟨w, hw⟩ := exists_representing_of_diagonal_kernel (levelEnergyForm (L := L) ha.le 0 n)
        ⟨hB.comm⟩ (noiseFunctional (L := L) 0 n i) (fun X hX => this X (by rwa [← levelEnergyForm_self ha.le]))
      exact ⟨w, hw.symm, fun h => absurd (Prod.eta j) (h j.1 j.2)⟩
    intro X hX
    change curl (chainTop 0 n X j.1) j.2 = 0
    refine curl_eq_zero_of_ordered (fun p hp => ?_) _
    simp only [levelEnergy, curlNorm_sq] at hX
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hX p hp
    exact (sq_eq_zero_iff).mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h j.1 (Finset.mem_univ _))
  | s + 1, n, _, i => by
    classical
    revert i
    show ∀ i : ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n), _; rintro (i | i)
    · obtain ⟨w, h, hd⟩ := noise_representative ha s (n * L) i
      refine ⟨liftZero w, LinearMap.ext fun x => ?_, fun hi => ?_⟩
      · rw [form_liftZero, ← h]; rfl
      obtain ⟨h₁, h₂⟩ := hd (fun e p h => hi e p (congrArg Sum.inl h)); refine ⟨h₁, ?_⟩
      show ∀ j : ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n), _; rintro (j | j) hj
      · exact h₂ j (fun e => hj (congrArg Sum.inl e))
      · exact defect_liftZero w _ _
    · let w : LevelChain L (s + 1) n := attachTop 0 fun e c => if (e, c) = i then a⁻¹ else 0
      have hw (e c) : chainDefect w e c = if (e, c) = i then a⁻¹ else 0 := by
        have h0 : chainDefect (0 : LevelChain L (s + 1) n) e c = 0 :=
          (TreeGaugeSubspace.chainDefectLinear s n e c).map_zero
        change 0 - MomentLaw.contourAverage L (chainTop s (n * L) 0 e) c = 0 at h0
        change (if (e, c) = i then a⁻¹ else 0) - MomentLaw.contourAverage L (chainTop s (n * L) 0 e) c = _
        rw [sub_eq_zero.mp h0 |>.symm, sub_zero]
      refine ⟨w, LinearMap.ext fun x => ?_, fun _ => (by
        refine ⟨(hw _ _).trans (if_pos (Prod.eta i)), ?_⟩
        show ∀ j : ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n), _; rintro (j | j) hj
        · exact (noiseFunctional s (n * L) j).map_zero
        · exact (hw _ _).trans (if_neg (fun e => hj (congrArg Sum.inr e))))⟩
      · rw [GaussianEnergy.levelEnergyForm_succ]
        change chainDefect x i.1 i.2 = levelEnergyForm ha.le s (n * L) 0 (chainLower x) + _
        have he (e : Fin 3) (c : TorusBond n) : ((e, c) = i) ↔ e = i.1 ∧ c = i.2 := Prod.ext_iff
        simp [hw, he, ite_and, ha.ne']
private def noiseWeight (a : ℝ) (w : ∀ m, PlaquetteWeight m) : (s n : ℕ) → [NeZero n] → ChainNoise L s n → ℝ
  | 0, _, _, _ => 0
  | s + 1, n, _, i => Sum.elim (noiseWeight a w s (n * L)) (fun j => a * bondBlockMean L (s + 1) n (w _) j.2)
      (show ChainNoise L s (n * L) ⊕ (Fin 3 × TorusBond n) from i)
private theorem noiseWeight_baseNoise (a : ℝ) (w : ∀ m, PlaquetteWeight m) :
    ∀ (s n : ℕ) [NeZero n] e p, noiseWeight (L := L) a w s n (baseNoise s n e p) = 0
  | 0, _, _, _, _ => rfl
  | s + 1, n, _, e, p => noiseWeight_baseNoise a w s (n * L) e p
private theorem sum_chainNoise_succ (s n : ℕ) [NeZero n] (f : ChainNoise L (s + 1) n → ℝ) :
    ∑ ι, f ι = ∑ j : ChainNoise L s (n * L), f (Sum.inl j) + ∑ j : Fin 3 × TorusBond n, f (Sum.inr j) :=
  Fintype.sum_sum_type (α₁ := ChainNoise L s (n * L)) (α₂ := Fin 3 × TorusBond n) f
private theorem cumulativeScores_eq (a : ℝ) (τ : ℕ) (w : ∀ m, PlaquetteWeight m) :
    ∀ (s n : ℕ) [NeZero n] (X : LevelChain L s n), s ≤ τ → CompletedForms.cumulativeScores a τ 0 w s n X =
      ∑ ι, noiseWeight a w s n ι * (1 / 2 * noiseFunctional s n ι X ^ 2 - 1 / (2 * a))
  | 0, n, _, X, _ => by simp only [CompletedForms.cumulativeScores, noiseWeight, zero_mul, Finset.sum_const_zero]
  | s + 1, n, _, X, hs => by
    rw [sum_chainNoise_succ, CompletedForms.cumulativeScores, Nat.zero_add, if_pos hs]
    have ih := cumulativeScores_eq a τ w s (n * L) (chainLower X) (by omega); refine congrArg₂ (· + ·) ih ?_
    symm; rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    show ∑ e : Fin 3, a * bondBlockMean L (s + 1) n (w _) c * (1 / 2 * chainDefect X e c ^ 2 - 1 / (2 * a)) = _
    simp only [Fin.sum_univ_three]; ring
private theorem baseObservable_eq {s n : ℕ} [NeZero n] (h : PlaquetteWeight (fineSide L s n)) (X : LevelChain L s n) :
    baseObservable (L := L) h X = 1 / 2 * ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite (fineSide L s n))),
      h p * ∑ e : Fin 3, noiseFunctional s n (baseNoise s n e p) X ^ 2 := by
  simp only [baseObservable, curlNorm_sq, noiseFunctional_baseNoise]

theorem map_defect {s n : ℕ} [NeZero n] (ha : 0 < a) {μ : Measure (LevelChain L (s + 1) n)}
    (hμ : IsCanonicalGaussian (levelEnergy a (s + 1) n) μ) (e : Fin 3) (c : TorusBond n) :
    μ.map (fun X => chainDefect X e c) = gaussianReal 0 (a⁻¹).toNNReal := by
  let j : ChainNoise L (s + 1) n := Sum.inr (e, c)
  obtain ⟨w, hw, hrow⟩ := noise_representative ha (s + 1) n j
  obtain ⟨he, _⟩ := hrow (fun _ _ => Sum.inl_ne_inr)
  change μ.map (noiseFunctional (s + 1) n j) = _; rw [hw, map_levelEnergyForm ha.le hμ, ← hw, he]

variable {V : Type} [MeasurableSpace V] {μ : Measure V}

open MvPolynomial
open scoped Classical
/-- The covariance row of a defect has just its diagonal entry. This is the
only part of the joint law needed to remove a centered defect square. -/
private theorem noiseStein (ha : 0 < a) {s n : ℕ} [NeZero n] {W : V → LevelChain L s n}
    (hW : Measurable W) (h : IsCanonicalGaussian (levelEnergy a s n) (μ.map W)) : ∃ E : MvPolynomial
    (ChainNoise L s n) ℝ →ₗ[ℝ] ℝ, (∀ P, E P = ∫ x, eval (fun i => noiseFunctional s n i (W x)) P ∂μ) ∧
    ∀ i, (∀ e p, baseNoise s n e p ≠ i) → ∀ P, E (X i * P) = a⁻¹ * E (pderiv i P) := by
  choose z hz hrow using noise_representative (L := L) ha s n
  obtain ⟨E, hE, hs⟩ := stein_of_energy_representatives hW ha.le h (noiseFunctional s n) z hz
  refine ⟨E, hE, fun i hb P => ?_⟩; obtain ⟨hd, hzero⟩ := hrow i hb
  rw [hs i P, Fintype.sum_eq_single i]
  · rw [← hz i, hd]
  · intro j hj; rw [(GaussianEnergy.levelEnergyForm_psd (L := L) ha.le s n).comm, ← hz j, hzero j hj, zero_mul]

private theorem integral_prod_completed_eq (ha : 0 < a) {s n : ℕ} [NeZero n] {W : V → LevelChain L s n}
    (hW : Measurable W) (h : IsCanonicalGaussian (levelEnergy a s n) (μ.map W)) {k : ℕ}
    (w : Fin k → ∀ m, PlaquetteWeight m)
    (hdis : ∀ (ι : ChainNoise L s n) i i', noiseWeight a (w i) s n ι ≠ 0 → noiseWeight a (w i') s n ι ≠ 0 → i = i')
    (J : Finset (Fin k)) :
    ∫ x, ∏ i ∈ J, (baseObservable (w i _) (W x) + CompletedForms.cumulativeScores a s 0 (w i) s n (W x)) ∂μ =
      ∫ x, ∏ i ∈ J, baseObservable (L := L) (w i _) (W x) ∂μ := by
  obtain ⟨E, hE, hs⟩ := noiseStein ha hW h
  let wt i := noiseWeight (L := L) a (w i) s n
  let T (j : ChainNoise L s n) : MvPolynomial (ChainNoise L s n) ℝ := C (1 / 2) * (X j * X j) - C (1 / (2 * a))
  let O (i : Fin k) : MvPolynomial (ChainNoise L s n) ℝ := C (1 / 2) * ∑ p ∈ plaquettesIn
    (Finset.univ : Finset (TorusSite (fineSide L s n))), C (w i _ p) * ∑ e : Fin 3, X (baseNoise s n e p) ^ 2
  let D i := ∑ j, C (wt i j) * T j
  -- In each term of the ordered product expansion the distinguished noise
  -- coordinate is absent from every other factor, so its centered square integrates to zero.
  have he : E (∏ i ∈ J, (O i + D i)) = E (∏ i ∈ J, O i) := by
    rw [Finset.prod_add_ordered J O D, map_add, add_eq_left, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_
    rw [mul_assoc]; let P := (∏ m ∈ J with m < i, (O m + D m)) * ∏ m ∈ J with i < m, O m
    change E ((∑ r, C (wt i r) * T r) * P) = 0; rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_; by_cases hw : wt i j = 0
    · simp [hw]
    have hb (e p) : baseNoise s n e p ≠ j := fun h => hw (h ▸ noiseWeight_baseNoise a (w i) s n e p)
    have hO (m) : pderiv j (O m) = 0 := by
      simp [O, pderiv_C_mul, map_sum, sq, pderiv_mul, pderiv_X, hb, fun e p => (hb e p).symm]
    have hD (m) (hm : m < i) : pderiv j (O m + D m) = 0 := by
      unfold D; rw [map_add, hO, zero_add, map_sum]
      refine Finset.sum_eq_zero fun r _ => ?_; by_cases hr : r = j
      · have hz : wt m j = 0 := Classical.byContradiction fun hn => hm.ne (hdis j m i hn hw); simp [hr, hz]
      · simp [T, pderiv_C_mul, pderiv_mul, pderiv_X, hr, Ne.symm hr]
    have hp : pderiv j P = 0 := by
      unfold P
      rw [pderiv_mul, MomentLaw.pderiv_finset_prod,
        Finset.sum_eq_zero (fun m hm => by rw [hD m (Finset.mem_filter.mp hm).2, zero_mul])]
      simp [MomentLaw.pderiv_finset_prod, hO]
    rw [mul_assoc, GaussianSquareCalculus.map_C_mul]; unfold T
    rw [sub_mul, mul_assoc, mul_assoc, map_sub, GaussianSquareCalculus.map_C_mul,
      GaussianSquareCalculus.map_C_mul, hs j hb, pderiv_mul, pderiv_X, hp]
    simp only [Pi.single_eq_same, one_mul, mul_zero, add_zero]
    field_simp
    <;> ring
  simp only [hE, map_prod, map_add, O, D, T, map_sum, map_mul, map_sub, map_pow, eval_C, eval_X] at he
  simpa only [fun i X => cumulativeScores_eq (L := L) a s (w i) s n X le_rfl, baseObservable_eq, wt, sq] using he
end Noise
section Descent
variable {L : ℕ} [NeZero L] {a ρ cK : ℝ} {n₀ : ℕ}
theorem baseObservable_descend (w : ∀ m, PlaquetteWeight m) (t : ℕ) :
    ∀ (d n : ℕ) [NeZero n] (X : LevelChain L (t + d) n),
    baseObservable (L := L) (s := t + d) (n := n) (w _) X =
      baseObservable (L := L) (s := t) (n := fineSide L d n) (w _) (chainDescend t d n X)
  | 0, _, _, _ => rfl
  | d + 1, n, _, X => baseObservable_descend w t d (n * L) (chainLower X)
private theorem noiseWeight_disjoint {ℓ : StepParameters} {x D : ℕ → ℝ} {k : ℕ} (w : Fin k → ∀ m, PlaquetteWeight m) :
    ∀ (s n : ℕ) [NeZero n], TransfersOffTheWalk.SeparatedAlongTower ℓ x D s n (fun j => w j _) →
      ∀ (ι : ChainNoise ℓ.side s n) (i i' : Fin k),
        noiseWeight a (w i) s n ι ≠ 0 → noiseWeight a (w i') s n ι ≠ 0 → i = i'
  | 0, _, _, _ => fun _ _ _ h => absurd rfl h
  | s + 1, n, _, hG => by
    show ∀ ι : ChainNoise ℓ.side s (n * ℓ.side) ⊕ (Fin 3 × TorusBond n), _; rintro (j | j) i i' h₁ h₂
    · exact noiseWeight_disjoint (ℓ := ℓ) w s (n * ℓ.side) hG.2 j i i' h₁ h₂
    · by_contra hne
      exact (bondMeans_disjoint (ℓ := ℓ) s n _ hG j.2 i i' hne).elim (right_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₂)
end Descent
-- Statement
variable {Λ : MomentParameters} (S : MomentPoint Λ)

theorem levelChainFirstOrder (hodd : Odd Λ.stepParams.side) (ha : 0 < Λ.stepParams.coupling)
    (d : ℕ) (hd : S.lastSeparated + d = S.data.windowLevel)
    (μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)))
    (hμ : IsCanonicalGaussian
      (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d) (S.data.period Λ.stepParams.side)) μ) :
    jointCumulant μ (fun i => S.completedAt d (S.data.period Λ.stepParams.side) i) =
      jointCumulant μ (fun i => S.observableAt (S.lastSeparated + d) (S.data.period Λ.stepParams.side) i) := by
  classical
  have hG := separatedAlongTower_of_separatedBelow S hodd id Function.injective_id (S.fineSide_period hd)
  have hdis := noiseWeight_disjoint (ℓ := Λ.stepParams) (a := Λ.stepParams.coupling) S.weight S.lastSeparated _ hG
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1; refine Finset.prod_congr rfl fun J _ => ?_
  have key := integral_prod_completed_eq ha (measurable_chainDescend _ _ _)
    (canonicalGaussian_chainDescend ha.le _ _ _ hμ) S.weight hdis J
  refine key.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => Finset.prod_congr rfl fun i _ => ?_))
  exact (baseObservable_descend (S.weight i) S.lastSeparated d _ x).symm
end LevelChainFirstOrder
end YangMills.Construction.MomentLaw
end
