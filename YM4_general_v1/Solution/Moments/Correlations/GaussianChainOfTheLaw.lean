import Solution.Expansion.Observables.OneStepOfTheLogarithmsProof  set_option autoImplicit false
noncomputable section  open MeasureTheory ProbabilityTheory  namespace YangMills.Construction.MomentLaw  section Canonical  variable {V : Type} [AddCommGroup V] [Module ℝ V] [MeasurableSpace V]
def gaussianVariance (E : V → ℝ) (f : V →ₗ[ℝ] ℝ) : ℝ := sSup {w | ∃ x, 0 < E x ∧ w = f x ^ 2 / E x}
theorem gaussianVariance_eq_of_attained_bound (E : V → ℝ) (f : V →ₗ[ℝ] ℝ) {v : ℝ} (hv : 0 ≤ v) (hle : ∀ x, f x ^ 2 ≤ v * E x) (hopt : ∃ x, E x = v ∧ f x = v) : gaussianVariance E f = v := by unfold gaussianVariance; have hup : ∀ t ∈ {t | ∃ x, 0 < E x ∧ t = f x ^ 2 / E x}, t ≤ v := (by rintro t ⟨x, hx, rfl⟩; exact (div_le_iff₀ hx).mpr (hle x)); refine le_antisymm (Real.sSup_le (by intro t ht; exact hup t ht) hv) ?_; rcases hv.eq_or_lt with h0 | hpos; · { rw [← h0]; apply Real.sSup_nonneg; rintro t ⟨x, hx, rfl⟩; exact div_nonneg (sq_nonneg _) hx.le }; · { obtain ⟨x, hE, hf⟩ := hopt; exact le_csSup ⟨v, by intro t ht; exact hup t ht⟩ ⟨x, by rwa [hE], by rw [hE, hf]; field_simp⟩ }
theorem exists_representing_of_diagonal_kernel [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (f : V →ₗ[ℝ] ℝ) (hf : ∀ x, B x x = 0 → f x = 0) : f ∈ LinearMap.range B := by rw [LinearMap.isSymm_iff_eq_flip.mp (LinearMap.BilinForm.isSymm_iff.mp hs), ← LinearMap.dualAnnihilator_ker_eq_range_flip]; exact (Submodule.mem_dualAnnihilator f).mpr fun x hx => hf x (by simp only [show B x = 0 from hx, LinearMap.zero_apply])
structure IsCanonicalGaussian (E : V → ℝ) (μ : Measure V) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  map_eq : ∀ f : V →ₗ[ℝ] ℝ, (∀ x, E x = 0 → f x = 0) → μ.map f = gaussianReal 0 (gaussianVariance E f).toNNReal
theorem gaussianReal_zero_eq_map_standard (v : NNReal) : gaussianReal 0 v = (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x) := by rw [gaussianReal_map_const_mul, mul_zero, mul_one]; exact congrArg (gaussianReal 0) (NNReal.eq (Real.sq_sqrt v.coe_nonneg).symm)
theorem IsCanonicalGaussian.exists_scalar_marginal_of_sq_le {E : V → ℝ} {μ : Measure V} (hμ : IsCanonicalGaussian E μ) (f : V →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (h₀ : ∀ x, E x = 0 → f x = 0) (h₂ : ∀ x, 0 < E x → f x ^ 2 ≤ C * E x) : ∃ v : NNReal, (v : ℝ) ≤ C ∧ μ.map f = gaussianReal 0 v := by refine ⟨(gaussianVariance E f).toNNReal, ?_, hμ.map_eq f h₀⟩; rw [Real.coe_toNNReal']; exact max_le (Real.sSup_le (by rintro w ⟨x, hx, rfl⟩; exact (div_le_iff₀ hx).2 (h₂ x hx)) hC) hC
theorem eLpNorm_id_gaussianReal_zero_scale (v : NNReal) (q : ENNReal) : eLpNorm id q (gaussianReal 0 v) = ENNReal.ofReal (Real.sqrt v) * eLpNorm id q (gaussianReal 0 1) := by
  conv_lhs => rw [gaussianReal_zero_eq_map_standard v]
  rw [eLpNorm_map_measure measurable_id.aestronglyMeasurable (by fun_prop)]; exact show eLpNorm (Real.sqrt v • (id : ℝ → ℝ)) q _ = _ by rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
end Canonical  section Chain  variable (L : ℕ) [NeZero L]
def LevelBond : ℕ → ℕ → Type
  | 0, n => TorusFields.TorusBond n
  | s + 1, n => LevelBond s (n * L) ⊕ TorusFields.TorusBond n
abbrev LevelChainFor (D L s n : ℕ) : Type := Fin D → LevelBond L s n → ℝ
abbrev LevelChain (s n : ℕ) := LevelChainFor 3 L s n
variable {L} {D : ℕ}
def chainLower {s n : ℕ} (X : LevelChainFor D L (s + 1) n) : LevelChainFor D L s (n * L) := fun e c => X e (Sum.inl c)
def attachTop {s n : ℕ} (B : LevelChainFor D L s (n * L)) (A : ColourFormFor D n) : LevelChainFor D L (s + 1) n := fun e => Sum.elim (B e) (A e)
def chainTop : (s n : ℕ) → LevelChainFor D L s n → ColourFormFor D n
  | 0, _, X => X
  | _ + 1, _, X => fun e b => X e (Sum.inr b)
def chainTopLinear (s n : ℕ) : LevelChainFor D L s n →ₗ[ℝ] ColourFormFor D n where
  toFun := chainTop s n
  map_add' _ _ := by cases s <;> rfl
  map_smul' _ _ := by cases s <;> rfl
def chainLowerLinear (s n : ℕ) : LevelChainFor D L (s + 1) n →ₗ[ℝ] LevelChainFor D L s (n * L) := LinearMap.pi fun e => (LinearMap.funLeft ℝ ℝ (Sum.inl : LevelBond L s (n*L) → LevelBond L (s+1) n)).comp (LinearMap.proj (φ := fun _ : Fin D => LevelBond L (s+1) n → ℝ) e)
def chainDescendLinear (s : ℕ) : (d n : ℕ) → LevelChainFor D L (s + d) n →ₗ[ℝ] LevelChainFor D L s (WeightedResponses.fineSide L d n)
  | 0, _ => LinearMap.id
  | d + 1, n => chainDescendLinear s d (n * L) ∘ₗ chainLowerLinear (L := L) (s + d) n
def chainDescend (s d n : ℕ) : LevelChainFor D L (s + d) n → LevelChainFor D L s (WeightedResponses.fineSide L d n) := chainDescendLinear (L := L) s d n
def levelFieldLinear (u d n : ℕ) : LevelChainFor D L (u + d) n →ₗ[ℝ] ColourFormFor D (WeightedResponses.fineSide L d n) := chainTopLinear (L := L) u _ ∘ₗ chainDescendLinear (L := L) u d n
def chainBottom : (s n : ℕ) → LevelChainFor D L s n → ColourFormFor D (WeightedResponses.fineSide L s n)
  | 0, _, X => X
  | s + 1, n, X => chainBottom s (n * L) (chainLower X)
theorem measurable_chainLower (s n : ℕ) : Measurable (chainLower (L := L) (D := D) (s := s) (n := n)) := measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun c => (measurable_pi_apply (Sum.inl c : LevelBond L s (n * L) ⊕ TorusFields.TorusBond n)).comp (measurable_pi_apply e)
theorem measurable_chainTop : ∀ (s n : ℕ), Measurable (chainTop (L := L) (D := D) s n)
  | 0, _ => measurable_id
  | s + 1, n => measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun b => (measurable_pi_apply (Sum.inr b : LevelBond L s (n * L) ⊕ TorusFields.TorusBond n)).comp (measurable_pi_apply e)
theorem measurable_chainBottom : ∀ (s n : ℕ), Measurable (chainBottom (L := L) (D := D) s n)
  | 0, _ => measurable_id
  | s + 1, n => (measurable_chainBottom s (n * L)).comp (measurable_chainLower s n)
theorem measurable_chainDescend (u : ℕ) : ∀ (d n : ℕ), Measurable (chainDescend (L := L) (D := D) u d n)
  | 0, _ => measurable_id
  | d + 1, n => (measurable_chainDescend u d (n * L)).comp (measurable_chainLower (u + d) n)
def chainDefect {s n : ℕ} [NeZero n] (X : LevelChainFor D L (s + 1) n) : ColourFormFor D n := fun e c => chainTop (s + 1) n X e c - contourAverage L (chainTop s (n * L) (chainLower X) e) c
def levelEnergy (a : ℝ) : (s n : ℕ) → [NeZero n] → LevelChainFor D L s n → ℝ
  | 0, n, _, X => ∑ p ∈ TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite n)),
      curlNorm (chainTop 0 n X) p ^ 2
  | s + 1, n, _, X => levelEnergy a s (n * L) (chainLower X) +
      a * ∑ c : TorusFields.TorusBond n, ∑ e : Fin D, chainDefect X e c ^ 2
def IsTreeGauge : (s n : ℕ) → [NeZero n] → LevelChainFor D L s n → Prop
  | 0, _, _, _ => True
  | s + 1, n, _, X => (∀ e, ∀ b ∉ StepCosts.chartBonds L n, chainTop s (n * L) (chainLower X) e b = 0) ∧
      IsTreeGauge s (n * L) (chainLower X)
def ChainNoise (D L : ℕ) : ℕ → ℕ → Type
  | 0, n => Fin D × TorusFields.TorusPlaquette n
  | s + 1, n => ChainNoise D L s (n * L) ⊕ (Fin D × TorusFields.TorusBond n)
def kineticForm (a : ℝ) (L u : ℕ) {n d : ℕ} [NeZero n] (X : ColourFormFor d n) : ℝ := colourEval (WeightedResponses.maxwellKernel a L u) X X
end Chain  section Fluctuations  variable (a ρA : ℝ) (L : ℕ) [NeZero L]
abbrev ChartBondIndex (u n : ℕ) : Type := ↥(BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells (TorusFields.torusFrame L u n)))
abbrev StepFluctuation (u n : ℕ) (D : ℕ := 3) : Type := EuclideanSpace ℝ (Fin D × ChartBondIndex L u n)
variable {L}
open Classical in
def extendChart {u n : ℕ} [NeZero n] (η : ChartBondIndex L u n → ℝ) : TorusFields.TorusBond (n * L) → ℝ := fun c => ∑ b : ChartBondIndex L u n, if (StepCosts.torusSiteInFrame (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).depth c.1, c.2) = b.1
    then η b else 0
open ResponseInTheExpansion.MaxwellStepProof in
theorem extendChart_read {u n : ℕ} [NeZero n] {c : TorusFields.TorusBond (n * L)} {b : ChartBondIndex L u n} (hb : frameBond L u c = b.1) (η : ChartBondIndex L u n → ℝ) : extendChart η c = η b := by classical rw [extendChart, Fintype.sum_eq_single b]; · { exact if_pos hb }; · { exact fun b' hne => if_neg fun h => hne (Subtype.ext (h.symm.trans hb)) }
open ResponseInTheExpansion.MaxwellStepProof in
theorem extendChart_read_cases {u n : ℕ} [NeZero n] (c : TorusFields.TorusBond (n * L)) : (∀ η : ChartBondIndex L u n → ℝ, extendChart η c = 0) ∨ ∃ b : ChartBondIndex L u n, frameBond L u c = b.1 ∧ ∀ η : ChartBondIndex L u n → ℝ, extendChart η c = η b := by classical by_cases h : ∃ b : ChartBondIndex L u n, frameBond L u c = b.1; · { obtain ⟨b, hb⟩ := h; exact Or.inr ⟨b, hb, extendChart_read hb⟩ }; · { exact Or.inl fun η => Finset.sum_eq_zero fun b _ => if_neg fun e => h ⟨b, e⟩ }
theorem extendChart_of_not_mem {u n : ℕ} [NeZero n] (hL : Odd L) (hn : 2 ≤ n) (η : ChartBondIndex L u n → ℝ) {c : TorusFields.TorusBond (n * L)} (hc : c ∉ StepCosts.chartBonds L n) : extendChart η c = 0 := by rcases extendChart_read_cases (u := u) c with h | ⟨b, hb, _⟩; · { exact h η }; · { exact (hc ((ResponseInTheExpansion.SharedEstimates.mem_chartBonds_iff hL hn u c).mpr (hb.symm ▸ b.2))).elim }
def extendChartLinear (u n : ℕ) [NeZero n] : (ChartBondIndex L u n → ℝ) →ₗ[ℝ] (TorusFields.TorusBond (n * L) → ℝ) where
  toFun := extendChart
  map_add' f g := funext fun c => by
    rcases extendChart_read_cases (L := L) (u := u) c with h | ⟨b, _, h⟩ <;> simp [h]
  map_smul' a f := funext fun c => by
    rcases extendChart_read_cases (L := L) (u := u) c with h | ⟨b, _, h⟩ <;> simp [h]
variable {D : ℕ}
def extendFluctuation {u n : ℕ} [NeZero n] (η : StepFluctuation L u n D) : ColourFormFor D (n * L) := fun e => extendChart fun b => η (e, b)
def GaussianDescent.extendLin (u n : ℕ) [NeZero n] : StepFluctuation L u n D →ₗ[ℝ] ColourFormFor D (n * L) := LinearMap.pi fun e => (extendChartLinear (L := L) u n).comp (LinearMap.pi fun b => (EuclideanSpace.proj (𝕜 := ℝ) (e,b)).toLinearMap)
def chartValues {u n : ℕ} [NeZero n] (X : ColourFormFor D (n * L)) (e : Fin D) (b : ChartBondIndex L u n) : ℝ := X e (ResponseInTheExpansion.MaxwellStepProof.torusBond L u n b)
variable (L)
open Classical in
def fluctuationCov (x : ℝ) (u n : ℕ) (D : ℕ := 3) : Matrix (Fin D × ChartBondIndex L u n) (Fin D × ChartBondIndex L u n) ℝ := fun i j => if i.1 = j.1 then x⁻¹ * (WeightedResponses.trivialHessian a L u n)⁻¹ i.2 j.2 else 0
open Classical in
def fluctuationGaussian (x : ℝ) (u n : ℕ) (D : ℕ := 3) : Measure (StepFluctuation L u n D) := multivariateGaussian 0 (fluctuationCov a L x u n D)
def FluctuationSample (t : ℕ) : ℕ → ℕ → optParam ℕ 3 → Type
  | 0, _, _ => Unit
  | d + 1, n, D => StepFluctuation L (t + d) n D × FluctuationSample t d (n * L) D
instance instMeasurableSpaceFluctuationSample (t : ℕ) : (d n D : ℕ) → MeasurableSpace (FluctuationSample L t d n D)
  | 0, _, _ => inferInstanceAs (MeasurableSpace Unit)
  | d + 1, n, D =>
    letI := instMeasurableSpaceFluctuationSample t d (n * L) D
    inferInstanceAs (MeasurableSpace (StepFluctuation L (t + d) n D × FluctuationSample L t d (n * L) D))
def fluctuationSampleLaw (t : ℕ) : (d n : ℕ) → (D : optParam ℕ 3) → Measure (FluctuationSample L t d n D)
  | 0, _, _ => Measure.dirac ()
  | d + 1, n, D => (fluctuationGaussian a L 1 (t + d) n D).prod (fluctuationSampleLaw t d (n * L) D)
variable {L}
def descendWithNoise (t : ℕ) (c : ℝ) : (d n : ℕ) → [NeZero n] → ColourFormFor D n → FluctuationSample L t d n D → ColourFormFor D (WeightedResponses.fineSide L d n)
  | 0, _, _, A, _ => A
  | d + 1, n, _, A, w => descendWithNoise t c d (n * L)
      (fun e b => pushColours a ρA L (t + d) A e b + c * extendFluctuation w.1 e b) w.2
def descend (t : ℕ) : (d n : ℕ) → [NeZero n] → ColourFormFor D n →L[ℝ] ColourFormFor D (WeightedResponses.fineSide L d n)
  | 0, n, _ => ContinuousLinearMap.id ℝ (ColourFormFor D n)
  | d + 1, n, _ => (descend t d (n * L)).comp
      (pushColoursLinear (d := D) (n := n) a ρA L (t + d)).toContinuousLinearMap
