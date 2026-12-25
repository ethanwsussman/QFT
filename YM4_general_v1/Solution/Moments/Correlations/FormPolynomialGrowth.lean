import Solution.Moments.Correlations.GaussianChainOfTheLaw  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  set_option autoImplicit false
noncomputable section  namespace YangMills.Construction.MomentLaw  namespace GaussianDescent  open MeasureTheory ProbabilityTheory TorusFields WeightedResponses MomentMethod  variable {D : ℕ}  section Linear  variable (a ρA : ℝ) {L : ℕ} [NeZero L]
theorem descendWithNoise_eq (t : ℕ) : ∀ (d n : ℕ) [NeZero n] (c : ℝ) (A : ColourFormFor D n) (w : FluctuationSample L t d n D), descendWithNoise a ρA t c d n A w = descend (D := D) (L := L) a ρA t d n A + c • descendWithNoise a ρA t 1 d n 0 w
  | 0, n, _, c, A, w => by change A = A + c • (0 : ColourFormFor D n); rw [smul_zero, add_zero]
  | d + 1, n, _, c, A, w => by
    let X := pushColours a ρA L (t + d) A; let η := extendFluctuation w.1
    have hz : pushColours a ρA L (t + d) (0 : ColourFormFor D n) = 0 := (pushColoursLinear (d := D) (n := n) a ρA L (t + d)).map_zero
    change descendWithNoise a ρA t c d (n * L) (X + c • η) w.2 = descend (D := D) a ρA t d (n * L) X + c • descendWithNoise a ρA t 1 d (n * L) (pushColours a ρA L (t + d) (0 : ColourFormFor D n) + (1 : ℝ) • η) w.2
    rw [hz, zero_add, one_smul, descendWithNoise_eq t d (n * L) c (X + c • η) w.2, descendWithNoise_eq t d (n * L) 1 η w.2, map_add, map_smul, one_smul, smul_add, add_assoc] <;> rfl
theorem descendWithNoise_eq_add (t : ℕ) (c : ℝ) (d n : ℕ) [NeZero n] (A : ColourFormFor D n) (w : FluctuationSample L t d n D) : descendWithNoise a ρA t c d n A w = descend (D := D) (L := L) a ρA t d n A + descendWithNoise a ρA t c d n 0 w := by rw [descendWithNoise_eq a ρA t d n c A w, descendWithNoise_eq a ρA t d n c 0 w, map_zero, zero_add]
end Linear  variable (a ρA : ℝ) (L : ℕ) [NeZero L]
omit [NeZero L] in
theorem fluctuationGaussian_prob (x : ℝ) (u n : ℕ) (D : ℕ := 3) : IsProbabilityMeasure (fluctuationGaussian a L x u n D) := by unfold fluctuationGaussian; infer_instance
omit [NeZero L] in
theorem fluctuationSampleLaw_prob (t : ℕ) : ∀ (d n : ℕ) (D : optParam ℕ 3), IsProbabilityMeasure (fluctuationSampleLaw a L t d n D)
  | 0, _, _ => Measure.dirac.isProbabilityMeasure
  | d + 1, n, D => by
    have := fluctuationGaussian_prob a L 1 (t + d) n D
    have := fluctuationSampleLaw_prob t d (n * L) D
    exact Measure.prod.instIsProbabilityMeasure _ _
theorem descendWithNoise_zero_succ (t : ℕ) (c : ℝ) (d n : ℕ) [NeZero n] (w : FluctuationSample L t (d + 1) n D) : descendWithNoise a ρA t c (d + 1) n 0 w = descend (D := D) (L := L) a ρA t d (n * L) (c • extendFluctuation w.1) + descendWithNoise a ρA t c d (n * L) 0 w.2 := by have h0 : pushColours a ρA L (t + d) (0 : ColourFormFor D n) = 0 := (pushColoursLinear (d := D) (n := n) a ρA L (t + d)).map_zero; change descendWithNoise a ρA t c d (n * L) (pushColours a ρA L (t + d) (0 : ColourFormFor D n) + c • extendFluctuation w.1) w.2 = _; rw [h0, zero_add, descendWithNoise_eq_add a ρA t c d (n * L)]
theorem descended_noise_gaussian (t : ℕ) (c : ℝ) : ∀ (d n : ℕ) [NeZero n] (D : optParam ℕ 3), Measurable (descendWithNoise (D := D) (L := L) a ρA t c d n 0) ∧ IsGaussian ((fluctuationSampleLaw a L t d n D).map (descendWithNoise a ρA t c d n 0))
  | 0, n, _, D => by
    refine ⟨measurable_const, ?_⟩
    change IsGaussian ((Measure.dirac ()).map (fun _ => (0 : ColourFormFor D n)))
    rw [Measure.map_dirac' measurable_const]; infer_instance
  | d + 1, n, _, D => by
    obtain ⟨hη, hGauss⟩ := descended_noise_gaussian t c d (n * L) D
    let U := ColourFormFor D (fineSide L d (n * L)); let F : StepFluctuation L (t + d) n D →L[ℝ] U := (descend (D := D) a ρA t d (n * L)).comp (c • (extendLin (L := L) (t + d) n).toContinuousLinearMap)
    let G := descendWithNoise (D := D) (L := L) a ρA t c d (n * L) 0; let add (w : U × U) := w.1 + w.2; have ha : Measurable add := measurable_fst.add measurable_snd
    let μ := fluctuationGaussian a L 1 (t + d) n D; let ν := fluctuationSampleLaw a L t d (n * L) D
    have hm : Measurable F := F.continuous.measurable
    haveI : IsGaussian μ := by unfold μ fluctuationGaussian; infer_instance
    haveI : IsProbabilityMeasure ν := fluctuationSampleLaw_prob a L t d (n * L) D
    haveI : IsGaussian (ν.map G) := hGauss
    have e : descendWithNoise a ρA t c (d + 1) n 0 = add ∘ Prod.map F G := funext (descendWithNoise_zero_succ a ρA L t c d n)
    have hg : Measurable G := hη; exact ⟨e.symm ▸ ha.comp (hm.prodMap hg), (by simpa only [e] using! (show IsGaussian ((μ.prod ν).map (add ∘ Prod.map F G)) by rw [← Measure.map_map ha (hm.prodMap hg), ← Measure.map_prod_map μ ν hm hg]; exact isGaussian_conv))⟩
end GaussianDescent  namespace FormPolynomials  open TorusFields MeasureTheory WeightedResponses GaussianDescent  open Function (HasTemperateGrowth)
/-- After translation, each term factors into a function of the input and a function of the noise. Integration acts only on the latter. -/ inductive Separated {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] : (W → W → ℝ) → Prop
  | product {f g : W → ℝ} (hf : HasTemperateGrowth f) (hg : HasTemperateGrowth g) :
      Separated (fun x y => f x * g y)
  | add {f g : W → W → ℝ} (hf : Separated f) (hg : Separated g) :
      Separated (fun x y => f x y + g x y)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
def PolyGrowth (f : W → ℝ) : Prop := Separated (fun x y => f (x + y))
private theorem Separated.mul {f g : W → W → ℝ} (hf : Separated f) (hg : Separated g) : Separated (fun x y => f x y * g x y) := by
  induction hf with
  | add _ _ ih₁ ih₂ => simp only [add_mul]; exact ih₁.add ih₂
  | @product a b ha hb =>
    induction hg with
    | add _ _ ih₁ ih₂ => simp only [mul_add]; exact ih₁.add ih₂
    | @product c d hc hd =>
      convert Separated.product (ha.mul hc) (hb.mul hd) using 1; funext x y; exact mul_mul_mul_comm _ _ _ _
private theorem PolyGrowth.const (c : ℝ) : PolyGrowth (fun _ : W => c) := by unfold PolyGrowth; simpa only [mul_one] using Separated.product (W := W) (Function.HasTemperateGrowth.const c) (Function.HasTemperateGrowth.const (1 : ℝ))
private theorem PolyGrowth.clm (L : W →L[ℝ] ℝ) : PolyGrowth (fun z => L z) := by have h1 : HasTemperateGrowth (fun _ : W => (1 : ℝ)) := Function.HasTemperateGrowth.const 1; unfold PolyGrowth; simpa only [map_add, mul_one, one_mul] using (Separated.product L.hasTemperateGrowth h1).add (.product h1 L.hasTemperateGrowth)
private theorem PolyGrowth.mul {f g : W → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) : PolyGrowth (fun z => f z * g z) := Separated.mul hf hg
private theorem PolyGrowth.sum {α : Type} (s : Finset α) (f : α → W → ℝ) (h : ∀ a ∈ s, PolyGrowth (f a)) : PolyGrowth (fun z => ∑ a ∈ s, f a z) := by simpa only [← Finset.sum_apply] using Finset.sum_induction f PolyGrowth (fun _ _ hf hg => Separated.add hf hg) (PolyGrowth.const 0) h
private theorem PolyGrowth.prod {α : Type} (s : Finset α) (f : α → W → ℝ) (h : ∀ a ∈ s, PolyGrowth (f a)) : PolyGrowth (fun z => ∏ a ∈ s, f a z) := by simpa only [← Finset.prod_apply] using Finset.prod_induction f PolyGrowth (fun _ _ => PolyGrowth.mul) (PolyGrowth.const 1) h
section ColourFormsAsPolynomials  variable {N d : ℕ} [NeZero N]
def coordCLM (e : Fin d) (b : TorusBond N) : ColourFormFor d N →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusBond N => ℝ) b).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => TorusBond N → ℝ) e)
theorem polyGrowth_colourEval (q : BondBilinear N) : PolyGrowth (fun Z : ColourFormFor d N => colourEval q Z Z) := by refine PolyGrowth.sum _ _ fun e _ => PolyGrowth.sum _ _ fun b _ => PolyGrowth.sum _ _ fun b' _ => ?_; exact ((PolyGrowth.clm (coordCLM e b)).mul (PolyGrowth.const (q b b'))).mul (PolyGrowth.clm (coordCLM e b'))
theorem polyGrowth_weightedProduct {ι : Type} (Q : ι → BondBilinear N) (c : ℝ) (B : Finset ι) : PolyGrowth (fun Z : ColourFormFor d N => ∏ i ∈ B, c * colourEval (Q i) Z Z) := PolyGrowth.prod B _ fun i _ => (PolyGrowth.const c).mul (polyGrowth_colourEval (Q i))
end ColourFormsAsPolynomials
private theorem Separated.integral [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [CompleteSpace W] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → W) (hξ : Measurable ξ) [ProbabilityTheory.IsGaussian (μ.map ξ)] {G : W → W → ℝ} (hG : Separated G) : (∀ x, Integrable (fun w => G x (ξ w)) μ) ∧ HasTemperateGrowth (fun x => ∫ w, G x (ξ w) ∂μ) := by
  induction hG with
  | @product f g hf hg => have hi := (MomentMethod.integrable_temperate (μ.map ξ) hg).comp_measurable hξ; exact ⟨fun x => hi.const_mul _, by simp only [integral_const_mul]; exact hf.mul (Function.HasTemperateGrowth.const _)⟩
  | @add f g _ _ ih₁ ih₂ => exact ⟨fun x => (ih₁.1 x).add (ih₂.1 x), by simp_rw [fun x => integral_add (ih₁.1 x) (ih₂.1 x)]; exact ih₁.2.add ih₂.2⟩
theorem PolyGrowth.descend_facts {D : ℕ} {a ρA : ℝ} {L : ℕ} [NeZero L] {t d n : ℕ} [NeZero n] {G : ColourFormFor D (fineSide L d n) → ℝ} (hG : PolyGrowth G) (c : ℝ) : (∀ A, Integrable (fun w => G (descendWithNoise a ρA t c d n A w)) (fluctuationSampleLaw a L t d n D)) ∧ HasTemperateGrowth (fun A => ∫ w, G (descendWithNoise a ρA t c d n A w) ∂fluctuationSampleLaw a L t d n D) := by
  obtain ⟨hξ, hGaussian⟩ := descended_noise_gaussian a ρA L t c d n D; obtain ⟨hi, hg⟩ := Separated.integral (fluctuationSampleLaw a L t d n D) _ hξ hG; let T := descend (D := D) (L := L) a ρA t d n
  rw [(show descendWithNoise (D := D) (L := L) a ρA t c d n = fun A w => T A + descendWithNoise a ρA t c d n 0 w from funext fun A => funext fun w => descendWithNoise_eq_add a ρA t c d n A w)]; exact ⟨fun A => hi (T A), hg.comp T.hasTemperateGrowth⟩
