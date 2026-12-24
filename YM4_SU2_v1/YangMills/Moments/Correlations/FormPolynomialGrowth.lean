import YangMills.Moments.Correlations.GaussianChainOfTheLaw
import YangMills.Polymers.States.FiniteGaussianIntegrationByParts
noncomputable section
namespace YangMills.Construction.MomentLaw
namespace GaussianDescent
open MeasureTheory ProbabilityTheory TorusFields WeightedResponses MomentMethod
section Linear
variable (a ρA : ℝ) {L : ℕ} [NeZero L]
theorem descendWithNoise_eq (t : ℕ) : ∀ (d n : ℕ) [NeZero n] (c : ℝ) (A : ColourForm n) (w : FluctuationSample L t d n),
    descendWithNoise a ρA t c d n A w = descend (L := L) a ρA t d n A + c • descendWithNoise a ρA t 1 d n 0 w
  | 0, n, _, c, A, w => by change A = A + c • (0 : ColourForm n); rw [smul_zero, add_zero]
  | d + 1, n, _, c, A, w => by
    let X := pushColours a ρA L (t + d) A; let η := extendFluctuation w.1
    have hz : pushColours a ρA L (t + d) (0 : ColourForm n) = 0 := (pushColoursLinear (n := n) a ρA L (t + d)).map_zero
    change descendWithNoise a ρA t c d (n * L) (X + c • η) w.2 = descend a ρA t d (n * L) X + c •
        descendWithNoise a ρA t 1 d (n * L) (pushColours a ρA L (t + d) (0 : ColourForm n) + (1 : ℝ) • η) w.2
    rw [hz, zero_add, one_smul, descendWithNoise_eq t d (n * L) c (X + c • η) w.2,
      descendWithNoise_eq t d (n * L) 1 η w.2, map_add, map_smul, one_smul, smul_add, add_assoc] <;> rfl

theorem descendWithNoise_eq_add (t : ℕ) (c : ℝ) (d n : ℕ) [NeZero n]
    (A : ColourForm n) (w : FluctuationSample L t d n) :
    descendWithNoise a ρA t c d n A w = descend (L := L) a ρA t d n A + descendWithNoise a ρA t c d n 0 w := by
  rw [descendWithNoise_eq a ρA t d n c A w, descendWithNoise_eq a ρA t d n c 0 w, map_zero, zero_add]
end Linear

section Samples
variable (a ρA : ℝ) (L : ℕ) [NeZero L]
omit [NeZero L] in
theorem fluctuationGaussian_prob (x : ℝ) (u n : ℕ) : IsProbabilityMeasure (fluctuationGaussian a L x u n) := by
  unfold fluctuationGaussian; infer_instance

omit [NeZero L] in
theorem fluctuationSampleLaw_prob (t : ℕ) : ∀ (d n : ℕ), IsProbabilityMeasure (fluctuationSampleLaw a L t d n)
  | 0, _ => Measure.dirac.isProbabilityMeasure
  | d + 1, n => by
    have := fluctuationGaussian_prob a L 1 (t + d) n
    have := fluctuationSampleLaw_prob t d (n * L)
    exact Measure.prod.instIsProbabilityMeasure _ _

theorem descendWithNoise_zero_succ (t : ℕ) (c : ℝ) (d n : ℕ) [NeZero n] (w : FluctuationSample L t (d + 1) n) :
    descendWithNoise a ρA t c (d + 1) n 0 w =
      descend (L := L) a ρA t d (n * L) (c • extendFluctuation w.1) + descendWithNoise a ρA t c d (n * L) 0 w.2 := by
  have h0 : pushColours a ρA L (t + d) (0 : ColourForm n) = 0 := (pushColoursLinear (n := n) a ρA L (t + d)).map_zero
  change descendWithNoise a ρA t c d (n * L)
    (pushColours a ρA L (t + d) (0 : ColourForm n) + c • extendFluctuation w.1) w.2 = _
  rw [h0, zero_add, descendWithNoise_eq_add a ρA t c d (n * L)]

theorem descended_noise_gaussian (t : ℕ) (c : ℝ) : ∀ (d n : ℕ) [NeZero n],
    Measurable (descendWithNoise (L := L) a ρA t c d n 0) ∧
      IsGaussian ((fluctuationSampleLaw a L t d n).map (descendWithNoise a ρA t c d n 0))
  | 0, n, _ => by
    refine ⟨measurable_const, ?_⟩
    change IsGaussian ((Measure.dirac ()).map (fun _ => (0 : ColourForm n)))
    rw [Measure.map_dirac' measurable_const]; infer_instance
  | d + 1, n, _ => by
    obtain ⟨hη, hGauss⟩ := descended_noise_gaussian t c d (n * L)
    let U := ColourForm (fineSide L d (n * L))
    let F : StepFluctuation L (t + d) n →L[ℝ] U :=
      (descend a ρA t d (n * L)).comp (c • (extendLin (L := L) (t + d) n).toContinuousLinearMap)
    let G := descendWithNoise (L := L) a ρA t c d (n * L) 0
    let add (w : U × U) := w.1 + w.2; have ha : Measurable add := measurable_fst.add measurable_snd
    let μ := fluctuationGaussian a L 1 (t + d) n; let ν := fluctuationSampleLaw a L t d (n * L)
    have hm : Measurable F := F.continuous.measurable
    haveI : IsGaussian μ := by unfold μ fluctuationGaussian; infer_instance
    haveI : IsProbabilityMeasure ν := fluctuationSampleLaw_prob a L t d (n * L)
    haveI : IsGaussian (ν.map G) := hGauss
    have e : descendWithNoise a ρA t c (d + 1) n 0 = add ∘ Prod.map F G :=
      funext (descendWithNoise_zero_succ a ρA L t c d n)
    have hg : Measurable G := hη; refine ⟨e.symm ▸ ha.comp (hm.prodMap hg), ?_⟩
    suffices hmapped : IsGaussian ((μ.prod ν).map (add ∘ Prod.map F G)) by simpa only [e] using! hmapped
    rw [← Measure.map_map ha (hm.prodMap hg), ← Measure.map_prod_map μ ν hm hg]; exact isGaussian_conv

end Samples
end GaussianDescent

namespace FormPolynomials
open TorusFields MeasureTheory WeightedResponses GaussianDescent
open Function (HasTemperateGrowth)
/-- After translation, each term factors into a function of the input
and a function of the noise. Integration acts only on the latter. -/
inductive Separated {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] : (W → W → ℝ) → Prop
  | product {f g : W → ℝ} (hf : HasTemperateGrowth f) (hg : HasTemperateGrowth g) :
      Separated (fun x y => f x * g y)
  | add {f g : W → W → ℝ} (hf : Separated f) (hg : Separated g) :
      Separated (fun x y => f x y + g x y)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
def PolyGrowth (f : W → ℝ) : Prop := Separated (fun x y => f (x + y))

private theorem Separated.mul {f g : W → W → ℝ} (hf : Separated f) (hg : Separated g) :
    Separated (fun x y => f x y * g x y) := by
  induction hf with
  | add _ _ ih₁ ih₂ => simp only [add_mul]; exact ih₁.add ih₂
  | @product a b ha hb =>
    induction hg with
    | add _ _ ih₁ ih₂ => simp only [mul_add]; exact ih₁.add ih₂
    | @product c d hc hd =>
      have eq : (fun x y => a x * b y * (c x * d y)) = fun x y => a x * c x * (b y * d y) :=
        funext fun x => funext fun y => mul_mul_mul_comm _ _ _ _
      rw [eq]; exact .product (ha.mul hc) (hb.mul hd)

private theorem PolyGrowth.const (c : ℝ) : PolyGrowth (fun _ : W => c) := by
  unfold PolyGrowth
  simpa only [mul_one] using Separated.product (W := W)
    (Function.HasTemperateGrowth.const c) (Function.HasTemperateGrowth.const (1 : ℝ))
private theorem PolyGrowth.clm (L : W →L[ℝ] ℝ) : PolyGrowth (fun z => L z) := by
  have h1 : HasTemperateGrowth (fun _ : W => (1 : ℝ)) := Function.HasTemperateGrowth.const 1
  unfold PolyGrowth
  simpa only [map_add, mul_one, one_mul] using
    (Separated.product L.hasTemperateGrowth h1).add (.product h1 L.hasTemperateGrowth)
private theorem PolyGrowth.mul {f g : W → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun z => f z * g z) := Separated.mul hf hg
private theorem PolyGrowth.sum {α : Type} (s : Finset α) (f : α → W → ℝ) (h : ∀ a ∈ s, PolyGrowth (f a)) :
    PolyGrowth (fun z => ∑ a ∈ s, f a z) := by
  simpa only [← Finset.sum_apply] using
    Finset.sum_induction f PolyGrowth (fun _ _ hf hg => Separated.add hf hg) (PolyGrowth.const 0) h
private theorem PolyGrowth.prod {α : Type} (s : Finset α) (f : α → W → ℝ) (h : ∀ a ∈ s, PolyGrowth (f a)) :
    PolyGrowth (fun z => ∏ a ∈ s, f a z) := by
  simpa only [← Finset.prod_apply] using
    Finset.prod_induction f PolyGrowth (fun _ _ => PolyGrowth.mul) (PolyGrowth.const 1) h
section ColourFormsAsPolynomials
variable {N : ℕ} [NeZero N]
def coordCLM (e : Fin 3) (b : TorusBond N) : ColourForm N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusBond N => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => TorusBond N → ℝ) e)
theorem polyGrowth_colourEval (q : BondBilinear N) : PolyGrowth (fun Z : ColourForm N => colourEval q Z Z) := by
  refine PolyGrowth.sum _ _ fun e _ => PolyGrowth.sum _ _ fun b _ => PolyGrowth.sum _ _ fun b' _ => ?_
  exact ((PolyGrowth.clm (coordCLM e b)).mul (PolyGrowth.const (q b b'))).mul (PolyGrowth.clm (coordCLM e b'))
end ColourFormsAsPolynomials
theorem polyGrowth_formProduct {Λ : MomentParameters} (S : MomentPoint Λ)
    (t n : ℕ) [NeZero n] (B : Finset (Fin Λ.k)) : PolyGrowth (S.formProduct t n B) :=
  PolyGrowth.prod B _ fun i _ => (PolyGrowth.const _).mul (polyGrowth_colourEval _)

private theorem Separated.integral [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [CompleteSpace W]
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → W) (hξ : Measurable ξ) [ProbabilityTheory.IsGaussian (μ.map ξ)]
    {G : W → W → ℝ} (hG : Separated G) :
    (∀ x, Integrable (fun w => G x (ξ w)) μ) ∧ HasTemperateGrowth (fun x => ∫ w, G x (ξ w) ∂μ) := by
  induction hG with
  | @product f g hf hg =>
    have hi := (MomentMethod.integrable_temperate (μ.map ξ) hg).comp_measurable hξ
    refine ⟨fun x => hi.const_mul _, ?_⟩
    simp only [integral_const_mul]; exact hf.mul (Function.HasTemperateGrowth.const _)
  | @add f g _ _ ih₁ ih₂ =>
    refine ⟨fun x => (ih₁.1 x).add (ih₂.1 x), ?_⟩
    simp_rw [fun x => integral_add (ih₁.1 x) (ih₂.1 x)]; exact ih₁.2.add ih₂.2

theorem PolyGrowth.descend_facts {a ρA : ℝ} {L : ℕ} [NeZero L] {t d n : ℕ} [NeZero n]
    {G : ColourForm (fineSide L d n) → ℝ} (hG : PolyGrowth G) (c : ℝ) :
    (∀ A, Integrable (fun w => G (descendWithNoise a ρA t c d n A w)) (fluctuationSampleLaw a L t d n)) ∧
    HasTemperateGrowth (fun A => ∫ w, G (descendWithNoise a ρA t c d n A w) ∂fluctuationSampleLaw a L t d n) := by
  obtain ⟨hξ, hGaussian⟩ := descended_noise_gaussian a ρA L t c d n
  obtain ⟨hi, hg⟩ := Separated.integral (fluctuationSampleLaw a L t d n) _ hξ hG
  let T := descend (L := L) a ρA t d n
  have split : descendWithNoise (L := L) a ρA t c d n = fun A w => T A + descendWithNoise a ρA t c d n 0 w :=
    funext fun A => funext fun w => descendWithNoise_eq_add a ρA t c d n A w
  rw [split]; exact ⟨fun A => hi (T A), hg.comp T.hasTemperateGrowth⟩

theorem formProductMean_regular {Λ : MomentParameters} (S : MomentPoint Λ) (d n : ℕ) [NeZero n]
    (B : Finset (Fin Λ.k)) : HasTemperateGrowth (S.formProductMean d n B) :=
  ((polyGrowth_formProduct S S.lastSeparated _ B).descend_facts (a := Λ.stepParams.coupling) (ρA := Λ.table.ρA)
    (L := Λ.stepParams.side) (t := S.lastSeparated) (d := d) (n := n) (S.scaleCoupling ^ (-(1 / 2) : ℝ))).2

theorem formProductMean_contDiff {Λ : MomentParameters} (S : MomentPoint Λ) (d n : ℕ) [NeZero n]
    (B : Finset (Fin Λ.k)) : ContDiff ℝ 2 (S.formProductMean d n B) :=
  by simpa using contDiff_infty.mp (formProductMean_regular S d n B).1 2
end FormPolynomials
end YangMills.Construction.MomentLaw
end
