import YangMills.Polymers.Contours.SitesOfTheTopOfAStep
import YangMills.Polymers.Observables.ScoresOfABond
import YangMills.Polymers.Contours.TheKernelOfABondProof
import YangMills.Polymers.Chains.RatesOfTheTerms
noncomputable section
open scoped Quaternion
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusLumps TorusFields StepCosts BlockAverages LumpContours
theorem eq_haarUnit_of_isMulLeftInvariant (μ : Measure UnitQuaternion) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] : μ = haarUnit :=
  ((Measure.haarMeasure_eq_iff ⊤ μ).mpr (by simp)).symm
instance : haarUnit.IsMulRightInvariant := ⟨fun g => eq_haarUnit_of_isMulLeftInvariant (haarUnit.map (· * g))⟩
variable {n : ℕ}
theorem integral_eq_integral_resampleBond [NeZero n] (c : TorusBond n) (F : TorusField n → ℝ) (hF : Continuous F) :
    ∫ V, F V ∂(fieldHaar n) = ∫ V, ∫ g, F (fieldAtBond V c g) ∂haarUnit ∂(fieldHaar n) := by
  let e (g : UnitQuaternion) : TorusField n := Pi.mulSingle c.1 (Pi.mulSingle c.2 g)
  have hrow : (Measure.pi fun _ : Fin 4 => haarUnit).IsMulLeftInvariant := Measure.pi.isMulLeftInvariant _
  have hπ : (fieldHaar n).IsMulLeftInvariant :=
    Measure.pi.isMulLeftInvariant (fun _ : TorusSite n => Measure.pi fun _ : Fin 4 => haarUnit)
  have hec : Continuous e := (continuous_mulSingle (A := fun _ => Fin 4 → UnitQuaternion) c.1).comp
    (continuous_mulSingle (A := fun _ => UnitQuaternion) c.2)
  have hcont : Continuous (Function.uncurry fun g (V : TorusField n) => F (e g * V)) :=
    hF.comp ((hec.comp continuous_fst).mul continuous_snd)
  have hint : Integrable (Function.uncurry fun g (V : TorusField n) => F (e g * V))
    (haarUnit.prod (fieldHaar n)) := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_integral_swap hint
  simp only [integral_mul_left_eq_self F, integral_const, probReal_univ, one_smul] at h
  rw [h]; refine integral_congr_ae (ae_of_all _ fun V => ?_)
  have he (g) : e g * V = fieldAtBond V c (g * V c.1 c.2) := funext fun z => funext fun i => by
    by_cases hz : z = c.1 <;> by_cases hi : i = c.2 <;>
      simp [e, fieldAtBond, hz, hi]
  simp_rw [he]; exact integral_mul_right_eq_self (μ := haarUnit) (fun g => F (fieldAtBond V c g)) (V c.1 c.2)
theorem fieldAtBond_apply_self (V : TorusField n) (c : TorusBond n) (g : UnitQuaternion) :
    fieldAtBond V c g c.1 c.2 = g := by simp [fieldAtBond]
theorem fieldAtBond_apply_of_ne (V : TorusField n) (c c' : TorusBond n) (g : UnitQuaternion) (h : c' ≠ c) :
    fieldAtBond V c g c'.1 c'.2 = V c'.1 c'.2 := by
  if hz : c'.1 = c.1 then ?pos else simp [fieldAtBond, hz]
  · simp [fieldAtBond, hz, (show c'.2 ≠ c.2 from fun hi => h (Prod.ext hz hi))]
theorem stepBlockFrame_period_one {L : ℕ} (i : Fin 4) : (stepBlockFrame L n).period 1 i = n := by
  simp [BlockFrame.period, stepBlockFrame, BlockFrame.top]
theorem readAtLevel_torusSiteInFrame [NeZero n] {L : ℕ} [NeZero L] (V : TorusField n) (z : TorusSite n) (i : Fin 4) :
    readAtLevel (stepBlockFrame L n) 1 V (torusSiteInFrame (stepBlockFrame L n) 1 z) i = V z i :=
  TopLevelSites.readAtLevel_torusSiteInFrame stepBlockFrame_period_one V z i
def bondMean (p : StepParameters) (w : (stepBlockFrame p.side n).GaugeField 0) (b : BaseChoice p.side n)
    (c : TorusBond n) : ℍ[ℝ] := contourMean p.baseDepth (hotLumps p.grid p.threshold
    (levelSites (stepBlockFrame p.side n) 0) w) b w (torusSiteInFrame (stepBlockFrame p.side n) 1 c.1, c.2)
def kernelOfElement (p : StepParameters) (x : ℝ) (w : (stepBlockFrame p.side n).GaugeField 0)
    (b : BaseChoice p.side n) (c : TorusBond n) (g : UnitQuaternion) : ℝ := Real.exp (p.coupling *
    x * (bondMean p w b c * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) / partitionFn (p.coupling * x * ‖bondMean p w b c‖)
def fitOfElement (p : StepParameters) (w : (stepBlockFrame p.side n).GaugeField 0) (b : BaseChoice p.side n)
    (c : TorusBond n) (g : UnitQuaternion) : ℝ :=
  ‖bondMean p w b c‖ - (bondMean p w b c * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re
theorem continuous_re_mul_inv (q : ℍ[ℝ]) :
    Continuous fun g : UnitQuaternion => (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re :=
  Quaternion.continuous_re.comp (continuous_const.mul (continuous_subtype_val.comp continuous_inv))
theorem continuous_kernelOfElement (p : StepParameters) (x : ℝ) (w : (stepBlockFrame p.side n).GaugeField 0)
    (b : BaseChoice p.side n) (c : TorusBond n) : Continuous (kernelOfElement p x w b c) :=
  Continuous.div_const (Real.continuous_exp.comp (continuous_const.mul (continuous_re_mul_inv _))) _
theorem continuous_fitOfElement (p : StepParameters) (w : (stepBlockFrame p.side n).GaugeField 0)
    (b : BaseChoice p.side n) (c : TorusBond n) : Continuous (fitOfElement p w b c) :=
  continuous_const.sub (continuous_re_mul_inv _)
theorem bondKernelAt_eq_kernelOfElement [NeZero n] (p : StepParameters) (x : ℝ) (W : TorusField (n * p.side))
    (V : TorusField n) (b : BaseChoice p.side n) (c : TorusBond n) :
    bondKernelAt p x W V b c = kernelOfElement p x (readAtLevel (stepBlockFrame p.side n) 0 W) b c (V c.1 c.2) := by
  simp only [bondKernelAt, bondKernel, kernelOfElement, bondMean, readAtLevel_torusSiteInFrame]
theorem prod_bondKernel_eq [NeZero n] (p : StepParameters) (x : ℝ) (W : TorusField (n * p.side))
    (V : TorusField n) (b : BaseChoice p.side n) : ∏ c : (stepBlockFrame p.side n).Cell × Fin 4,
        bondKernel p x (readAtLevel (stepBlockFrame p.side n) 0 W) (readAtLevel (stepBlockFrame p.side n) 1 V) b c =
      ∏ c : TorusBond n, kernelOfElement p x (readAtLevel (stepBlockFrame p.side n) 0 W) b c (V c.1 c.2) := by
  let e : TorusSite n ≃ (stepBlockFrame p.side n).Cell :=
    TopLevelSites.torusSiteEquiv (F := stepBlockFrame p.side n) (j := 1) stepBlockFrame_period_one
  rw [← (e.prodCongr (Equiv.refl (Fin 4))).prod_comp]
  exact Finset.prod_congr rfl fun c _ => bondKernelAt_eq_kernelOfElement p x W V b c
theorem bondFit_eq_fitOfElement [NeZero n] (p : StepParameters) (W : TorusField (n * p.side)) (V : TorusField n)
    (b : BaseChoice p.side n) (c : TorusBond n) :
    bondFit p W V b c = fitOfElement p (readAtLevel (stepBlockFrame p.side n) 0 W) b c (V c.1 c.2) := by
  simp only [bondFit, stepHotLumps, contourFit, fitOfElement, bondMean, readAtLevel_torusSiteInFrame]; rfl
end YangMills.Construction.WeightedResponses
end

namespace YangMills.Construction.ResponseInTheExpansion
open TorusFields TorusLumps StepCosts BlockAverages WeightedResponses
def BondScoreGaugeInvariantStatement : Prop := ∀ (ℓ : StepParameters), ℓ.Admissible → ∀ (x : ℝ) (n : ℕ) [NeZero n]
    (g : TorusSite n → UnitQuaternion) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n)
    (c : TorusBond n), b ∈ baseChoices ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 W) → bondScore ℓ x
    (gaugeTransform (fun z => g (parentBlock ℓ.side z)) W) (gaugeTransform g V) b c = bondScore ℓ x W V b c

end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open MeasureTheory TorusFields TorusLumps StepCosts BlockAverages LumpContours
def BondScoreProperties : Prop :=
  ∀ (p : StepParameters), p.Admissible → ∀ (x : ℝ) (n : ℕ) [NeZero n] (b : BaseChoice p.side n) (c : TorusBond n),
    (∀ W : TorusField (n * p.side), fitConditionalMean p x W b c =
      meanNorm p W b c * deriv logPartitionGap (p.coupling * x * meanNorm p W b c)) ∧
    (∀ (W : TorusField (n * p.side)) (V : TorusField n), bondScore p x W V b c =
      meanNorm p W b c * (deriv partitionFn (p.coupling * x * meanNorm p W b c) /
          partitionFn (p.coupling * x * meanNorm p W b c)) -
        (bondMean p (readAtLevel (stepBlockFrame p.side n) 0 W) b c * ((V c.1 c.2)⁻¹ : UnitQuaternion)).re) ∧
    (∀ (W : TorusField (n * p.side)) (V : TorusField n), |bondScore p x W V b c| ≤ 2) ∧
    Measurable fun q : TorusField (n * p.side) × TorusField n => bondScore p x q.1 q.2 b c

theorem BondScoreProperties.abs_incidentBondScores_le (hS : BondScoreProperties)
    {p : StepParameters} (hf : p.Admissible) (x : ℝ) {n : ℕ} [NeZero n]
    (W : TorusField (n * p.side)) (V : TorusField n) (b : BaseChoice p.side n) (Y : TorusSite n) :
    |∑ i : Fin 4, (bondScore p x W V b (Y, i) + bondScore p x W V b (Y - TorusFields.unitStep n i, i))| ≤ 16 := by
  have bound (c : TorusBond n) := (hS p hf x n b c).2.2.1 W V
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (2 + 2 : ℝ) (fun i _ => ?_)).trans_eq ?_
  · exact (abs_add_le _ _).trans (add_le_add (bound (Y, i)) (bound (Y - TorusFields.unitStep n i, i)))
  · norm_num [nsmul_eq_mul]

theorem BondScoreProperties.measurable_incidentBondScores (hS : BondScoreProperties) {p : StepParameters}
    (hf : p.Admissible) (x : ℝ) {n : ℕ} [NeZero n] (b : BaseChoice p.side n) (Y : TorusSite n) :
    Measurable fun q : TorusField (n * p.side) × TorusField n => ∑ i : Fin 4, (bondScore p x q.1 q.2 b
    (Y, i) + bondScore p x q.1 q.2 b (Y - TorusFields.unitStep n i, i)) := Finset.measurable_sum _ fun i _ =>
    ((hS p hf x n b (Y, i)).2.2.2).add (hS p hf x n b (Y - TorusFields.unitStep n i, i)).2.2.2
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.ResponseInTheExpansion.ScoreProducts
open scoped Quaternion
open MeasureTheory TorusFields TorusLumps StepCosts BlockAverages WeightedResponses
variable {n : ℕ}
theorem integral_prod_affine_mul_kernels [NeZero n] {m : ℕ} (k s : TorusBond n → UnitQuaternion → ℝ) (hkc : ∀ c,
    Continuous (k c)) (hsc : ∀ c, Continuous (s c)) (hk : ∀ c, ∫ g, k c g ∂haarUnit = 1) (hs : ∀ c, ∫ g, s c g *
    k c g ∂haarUnit = 0) (a : Fin m → ℝ) (v : Fin m → TorusBond n → ℝ) (hv : ∀ (c : TorusBond n) (i i' : Fin m),
    i ≠ i' → v i c = 0 ∨ v i' c = 0) (J : Finset (Fin m)) : ∫ V : TorusField n, (∏ i ∈ J, (a i + ∑ c : TorusBond n,
    v i c * s c (V c.1 c.2))) * ∏ c : TorusBond n, k c (V c.1 c.2) ∂(fieldHaar n) = ∏ i ∈ J, a i := by
  classical
  set K : TorusField n → ℝ := fun V => ∏ c : TorusBond n, k c (V c.1 c.2) with hKdef
  set f : Fin m → TorusField n → ℝ := fun i V => a i + ∑ c : TorusBond n, v i c * s c (V c.1 c.2) with hf
  have hKc : Continuous K := by unfold K; fun_prop
  have hfc (i) : Continuous (f i) := by unfold f; fun_prop
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_mul, Fintype.prod_prod_type, fieldHaar]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : TorusSite n => Measure.pi fun _ : Fin 4 => haarUnit)
      (f := fun z v => ∏ i : Fin 4, k (z, i) (v i))]
    refine Finset.prod_eq_one fun z _ => ?_
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin 4 => haarUnit) (f := fun i g => k (z, i) g)]
    exact Finset.prod_eq_one fun i _ => hk _
  | insert j J hj ih =>
    set H : TorusField n → ℝ := fun V => ∏ i ∈ J, f i V with hH
    have hHc : Continuous H := continuous_finsetProd _ fun i _ => hfc i
    have hsplit (V : TorusField n) : (∏ i ∈ insert j J, f i V) * K V =
        a j * (H V * K V) + ∑ c : TorusBond n, v j c * (s c (V c.1 c.2) * H V * K V) := by
      simp only [Finset.prod_insert hj, hf, hH, add_mul, Finset.sum_mul, mul_assoc]
    have hT (c : TorusBond n) : Continuous fun V : TorusField n => s c (V c.1 c.2) * H V * K V := by fun_prop
    have hzero (c : TorusBond n) : v j c * ∫ V, s c (V c.1 c.2) * H V * K V ∂(fieldHaar n) = 0 := by
      by_cases hc : v j c = 0
      · simp [hc]
      have hread (V : TorusField n) (g : UnitQuaternion) : H (fieldAtBond V c g) = H V := Finset.prod_congr rfl fun i hi => by
        simp only [hf]; congr 1
        refine Finset.sum_congr rfl fun c' _ => ?_
        rcases eq_or_ne c' c with rfl | hcc
        · simp [(hv c' j i (fun h => hj (h ▸ hi))).resolve_left hc]
        · rw [fieldAtBond_apply_of_ne V c c' g hcc]
      have hKsplit (V : TorusField n) (g : UnitQuaternion) : K (fieldAtBond V c g) =
          k c g * ∏ c' ∈ Finset.univ.erase c, k c' (V c'.1 c'.2) := by
        simp only [hKdef]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), fieldAtBond_apply_self]; congr 1
        exact Finset.prod_congr rfl fun c' hc' => (by rw [fieldAtBond_apply_of_ne V c c' g (Finset.ne_of_mem_erase hc')])
      rw [integral_eq_integral_resampleBond c _ (hT c)]
      simp only [hread, hKsplit, fieldAtBond_apply_self, mul_mul_mul_comm _ (H _) _ _,
        integral_mul_const, hs, zero_mul, integral_zero, mul_zero]
    have hIntHK : Integrable (fun V : TorusField n => H V * K V) (fieldHaar n) :=
      Continuous.integrable_of_hasCompactSupport (hHc.mul hKc) (HasCompactSupport.of_compactSpace _)
    have hIntT (c : TorusBond n) : Integrable (fun V : TorusField n => v j c * (s c (V c.1 c.2) * H V * K V))
      (fieldHaar n) := ((hT c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    have ih' : ∫ V, H V * K V ∂(fieldHaar n) = ∏ i ∈ J, a i := ih
    show ∫ V, (∏ i ∈ insert j J, f i V) * K V ∂(fieldHaar n) = _; simp only [hsplit]
    rw [integral_add (hIntHK.const_mul _) (integrable_finsetSum _ fun c _ => hIntT c),
      integral_const_mul, integral_finsetSum _ fun c _ => hIntT c]
    simp only [integral_const_mul, hzero, Finset.sum_const_zero, add_zero]; rw [Finset.prod_insert hj, ih']
theorem integral_kernelOfElement_eq_one (ℓ : StepParameters) (x : ℝ) (w : (stepBlockFrame ℓ.side n).GaugeField 0)
    (b : BaseChoice ℓ.side n) (c : TorusBond n) : ∫ g, kernelOfElement ℓ x w b c g ∂haarUnit = 1 := by
  unfold kernelOfElement
  rw [integral_div, integral_exp_re_mul_inv, div_self (KernelMass.zero_lt_partitionFn _).ne']
theorem fitConditionalMean_eq_integral [NeZero n] (ℓ : StepParameters) (x : ℝ) (W : TorusField (n * ℓ.side))
    (b : BaseChoice ℓ.side n) (c : TorusBond n) :
    fitConditionalMean ℓ x W b c = ∫ g, fitOfElement ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 W) b c g *
      kernelOfElement ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W) b c g ∂haarUnit := by
  simp only [fitConditionalMean, bondFit_eq_fitOfElement, bondKernelAt_eq_kernelOfElement, fieldAtBond_apply_self]
theorem meanOfScoreProducts :
  ∀ (ℓ : StepParameters) (x : ℝ) (n : ℕ) [NeZero n] (W : TorusField (n * ℓ.side)) (b : BaseChoice ℓ.side n) (m : ℕ)
    (a : Fin m → ℝ) (v : Fin m → TorusBond n → ℝ),
    (∀ (c : TorusBond n) (i j : Fin m), i ≠ j → v i c = 0 ∨ v j c = 0) →
    ∫ V : TorusField n, (∏ i, (a i + ∑ c : TorusBond n, v i c * bondScore ℓ x W V b c)) *
        ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
          bondKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b c
      ∂(fieldHaar n) = ∏ i, a i := fun ℓ x n _ W b m a v hv => by
  set w := readAtLevel (stepBlockFrame ℓ.side n) 0 W with hw
  set k : TorusBond n → UnitQuaternion → ℝ := fun c => kernelOfElement ℓ x w b c with hk
  set s : TorusBond n → UnitQuaternion → ℝ := fun c g => fitOfElement ℓ w b c g - fitConditionalMean ℓ x W b c with hs
  have hk1 (c) : ∫ g, k c g ∂haarUnit = 1 := integral_kernelOfElement_eq_one ℓ x w b c
  have hkc (c) : Continuous (k c) := continuous_kernelOfElement ℓ x w b c
  have hsc (c) : Continuous (s c) := (continuous_fitOfElement ℓ w b c).sub continuous_const
  have hs0 (c) : ∫ g, s c g * k c g ∂haarUnit = 0 := by
    simp only [hs, sub_mul]
    rw [integral_sub (f := fun g => fitOfElement ℓ w b c g * k c g)
      (integrable_of_continuous_unitQuaternion ((continuous_fitOfElement ℓ w b c).mul (hkc c)))
      ((integrable_of_continuous_unitQuaternion (hkc c)).const_mul _), integral_const_mul, hk1, mul_one]
    exact sub_eq_zero.mpr (fitConditionalMean_eq_integral ℓ x W b c).symm
  have hscore (V : TorusField n) (c : TorusBond n) : bondScore ℓ x W V b c = s c (V c.1 c.2) := by
    simp only [bondScore, hs, bondFit_eq_fitOfElement, hw]
  have hprod (V : TorusField n) : ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4, bondKernel ℓ x w (readAtLevel
    (stepBlockFrame ℓ.side n) 1 V) b c = ∏ c : TorusBond n, k c (V c.1 c.2) := prod_bondKernel_eq ℓ x W V b
  simp only [hscore, hprod]; simpa using integral_prod_affine_mul_kernels k s hkc hsc hk1 hs0 a v hv Finset.univ
end YangMills.Construction.ResponseInTheExpansion.ScoreProducts
open scoped Quaternion
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps StepCosts BlockAverages LumpContours
theorem norm_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := CStarRing.norm_coe_unitary g
theorem abs_re_mul_inv_le (q : ℍ[ℝ]) (g : UnitQuaternion) : |(q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ])).re| ≤ ‖q‖ :=
  (VariationRates.quaternion_abs_re_le_norm _).trans (by rw [norm_mul, norm_unitQuaternion, mul_one])
theorem norm_contourMean_le {F : BlockFrame} (J₀ : ℕ) (h : Finset (Finset (F.Site F.depth)))
    (b : F.Cell → F.Site F.depth) (w : F.GaugeField F.depth) (c : F.Cell × Fin 4) : ‖contourMean J₀ h b w c‖ ≤ 1 := by
  unfold contourMean; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  refine inv_mul_le_one_of_le₀ ?_ (by positivity); exact (norm_sum_le _ _).trans (by simp [norm_unitQuaternion])
theorem norm_bondMean_le {n : ℕ} (p : StepParameters) (w : (stepBlockFrame p.side n).GaugeField 0)
    (b : BaseChoice p.side n) (c : TorusBond n) : ‖bondMean p w b c‖ ≤ 1 := norm_contourMean_le _ _ _ _ _
private theorem abs_mul_le_of_unit_bound (a : ℝ) {b : ℝ} (hb : |b| ≤ 1) : |a * b| ≤ |a| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
open MeasureTheory
theorem exp_neg_abs_le_partitionFn (s : ℝ) : Real.exp (-|s|) ≤ partitionFn s := by
  unfold partitionFn
  have hc : Continuous fun g : UnitQuaternion => Real.exp (s * ((g : UnitQuaternion) : ℍ[ℝ]).re) :=
    Real.continuous_exp.comp (continuous_const.mul (Quaternion.continuous_re.comp continuous_subtype_val))
  have h := integral_mono (μ := haarUnit) (integrable_const (Real.exp (-|s|)))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g => by
      have h1 : |((g : UnitQuaternion) : ℍ[ℝ]).re| ≤ 1 := (VariationRates.quaternion_abs_re_le_norm _).trans (norm_unitQuaternion g).le
      exact Real.exp_le_exp.mpr ((neg_le_neg (abs_mul_le_of_unit_bound s h1)).trans (neg_abs_le _))
  simpa using h
variable {n : ℕ} [NeZero n]
theorem bondKernel_le_exp (p : StepParameters) (x : ℝ) (w : (stepBlockFrame p.side n).GaugeField 0)
    (v : (stepBlockFrame p.side n).GaugeField 1)
    (b : BaseChoice p.side n) (c : (stepBlockFrame p.side n).Cell × Fin 4) :
    bondKernel p x w v b c ≤ Real.exp (2 * |p.coupling * x|) := by
  unfold bondKernel
  simp only
  set q := contourMean p.baseDepth (hotLumps p.grid p.threshold (levelSites (stepBlockFrame p.side n) 0) w) b w c with hq
  have hq1 : ‖q‖ ≤ 1 := norm_contourMean_le _ _ _ _ _
  set y := p.coupling * x with hy
  have hz : Real.exp (-|y|) ≤ partitionFn (y * ‖q‖) :=
    (Real.exp_le_exp.mpr (neg_le_neg (abs_mul_le_of_unit_bound y
      (by rwa [abs_of_nonneg (norm_nonneg q)] : |‖q‖| ≤ 1)))).trans (exp_neg_abs_le_partitionFn _)
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hz)]
  have hre := (abs_re_mul_inv_le q (v c.1 c.2)).trans hq1
  refine (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_mul_le_of_unit_bound y hre))).trans ?_
  calc Real.exp |y| = Real.exp (2 * |y|) * Real.exp (-|y|) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * |y|) * partitionFn (y * ‖q‖) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
end YangMills.Construction.WeightedResponses
