import YangMills.Polymers.Observables.WilsonResponses
import YangMills.Polymers.Observables.ChainStatesAndDensities
import YangMills.Polymers.Contours.CountFloorCanBeMet
import YangMills.Polymers.Observables.SizeOfTheMeanOfABond
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory ProbabilityTheory
open TorusLumps TorusFields StepCosts PeriodicLattice WeightedResponses ColdStepAtMirrorFrames
def MarkedChainFacts : Prop :=
  ∀ (ℓ : TorusLumps.StepParameters), ℓ.Admissible → 11 * 2 ^ 12 * ℓ.baseDepth < ℓ.side → ∀ T : StageTower ℓ,
    IsCutoff (ℓ.threshold / 64) T.base.barrierFn → T.MarksMeasurable → ∀ (β : ℝ) (_ : ℕ → ℝ) (s n : ℕ) [NeZero n],
      IsProbabilityMeasure (markedSampleLaw T β s n) ∧ stageSigma T s n ≤ markedSampleMeasurableSpace ℓ s n ∧
      Measure.map (bottomField ℓ s n) (markedSampleLaw T β s n) = wilsonLaw β (fineSide ℓ.side s n)
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.WeightedResponses
open MeasureTheory TorusFields TorusLumps StepCosts
noncomputable def initialMass (p : StepParameters) (β : ℝ) (s n : ℕ) [NeZero n] : ℝ :=
  ∫ W, wilsonWeight β (fineSide p.side s n) W ∂(fieldHaar (fineSide p.side s n))
def ChainIsProbabilityLaw : Prop := ∀ (p : StepParameters), p.Admissible → 11 * 2 ^ 12 * p.baseDepth < p.side →
    ∀ (β : ℝ) (x : ℕ → ℝ) (s n : ℕ) [NeZero n], 0 < initialMass p β s n ∧ Measurable (chainFunctional p β x s n) ∧
    (∀ V, 0 < chainFunctional p β x s n V) ∧ (∃ C : ℝ, ∀ V, chainFunctional p β x s n V ≤ C) ∧
    ∫ V, chainFunctional p β x s n V ∂(fieldHaar n) = initialMass p β s n

def ScoreProductStepMean : Prop := ∀ (p : StepParameters), p.Admissible → 11 * 2 ^ 12 * p.baseDepth <
    p.side → ∀ (y : ℝ) (n : ℕ) [NeZero n] (W : TorusField (n * p.side)) (m : ℕ) (a : Fin m → ℝ)
    (v : Fin m → TorusBond n → ℝ), (∀ (c : TorusBond n) (i j : Fin m), i ≠ j → v i c = 0 ∨ v j c = 0) →
    ∑ b : BaseChoice p.side n, ∫ V : TorusField n, (∏ i, (a i + ∑ c : TorusBond n, v i c * bondScore p y W V b c)) *
    stepTransitionDensity p y W b V ∂(fieldHaar n) = ∏ i, a i
end YangMills.Construction.WeightedResponses
namespace YangMills.Construction.WeightedResponses
open MeasureTheory TorusFields TorusLumps StepCosts BlockAverages
theorem ChainLaw.wilsonWeight_eq_exp (β : ℝ) (m : ℕ) [NeZero m] :
    wilsonWeight β m = fun U => Real.exp (-β * TorusFields.wilsonAction Finset.univ U) := funext fun U => by
  simp [wilsonWeight, NeZero.ne m]
theorem continuous_wilsonWeight (β : ℝ) (n : ℕ) [NeZero n] : Continuous (wilsonWeight β n) := by
  rw [ChainLaw.wilsonWeight_eq_exp]
  exact Real.continuous_exp.comp (continuous_const.mul (TorusFields.continuous_wilsonAction _))
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.WeightedResponses.ChainLaw
open MeasureTheory TorusLumps TorusFields StepCosts
variable {ℓ : StepParameters} {n : ℕ} [NeZero n]
theorem wilsonWeight_pos (β : ℝ) (m : ℕ) [NeZero m] (U : TorusField m) : 0 < wilsonWeight β m U := by
  rw [wilsonWeight_eq_exp]; exact Real.exp_pos _
theorem integral_wilsonWeight_pos (β : ℝ) (m : ℕ) [NeZero m] : 0 < ∫ U, wilsonWeight β m U ∂(fieldHaar m) := by
  have hi : Integrable (wilsonWeight β m) (fieldHaar m) :=
    (WeightedResponses.continuous_wilsonWeight β m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wilsonWeight_eq_exp] at hi ⊢; exact integral_exp_pos hi
theorem sum_integral_stepTransitionDensity (hO : ScoreProductStepMean) (hfit : ℓ.Admissible) (y : ℝ)
    (W : TorusField (n * ℓ.side)) :
    ∑ b : BaseChoice ℓ.side n, ∫ V : TorusField n, stepTransitionDensity ℓ y W b V ∂(fieldHaar n) = 1 := by
  simpa using (hO ℓ hfit hfit.depth_lt y n W 0 (fun i => i.elim0) (fun i => i.elim0) (fun _ i => i.elim0) :)
theorem chainIsProbabilityLaw (hO : ScoreProductStepMean)
    (hS : StepTransitionDensityBounds) (hB : BondKernelBorel) (hBs : BaseChoicesNonempty) : ChainIsProbabilityLaw := by
  intro ℓ hfit hLam β x s
  induction s with
  | zero =>
    intro n _; have hc := WeightedResponses.continuous_wilsonWeight β n
    refine ⟨integral_wilsonWeight_pos β _, hc.measurable, wilsonWeight_pos β n, ?_, rfl⟩
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨C, fun V => (le_abs_self _).trans ?_⟩
    change |wilsonWeight β n V| ≤ C; simpa only [Real.norm_eq_abs] using hC V (Set.mem_univ V)
  | succ s ih =>
    intro n _; obtain ⟨hZ, hm, h0, ⟨C, hC⟩, hmass⟩ := ih (n * ℓ.side)
    obtain ⟨B, hBnd⟩ := (hS ℓ (x s) n).2; let K := ∑ _b : BaseChoice ℓ.side n, B
    let F (V : TorusField n) (W : TorusField (n * ℓ.side)) := chainFunctional ℓ β x s (n * ℓ.side) W *
        averagedKernel ℓ (x s) (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V)
    have hform : chainFunctional ℓ β x (s + 1) n = fun V => ∫ W, F V W ∂fieldHaar (n * ℓ.side) := funext fun V => by
      change kernelImage ℓ (x s) (chainFunctional ℓ β x s) n V = _
      simp only [kernelImage, NeZero.ne n, dite_false, F]
    have hker := (hB.average ℓ (x s) n).comp measurable_swap
    have hjoint : Measurable (Function.uncurry F) := (hm.comp measurable_snd).mul hker
    have hC0 : 0 ≤ C := (h0 (trivialField _)).le.trans (hC _)
    have hp (V W) : 0 < F V W := by
      have hne := hBs ℓ hfit hLam n (readAtLevel (stepBlockFrame ℓ.side n) 0 W)
      unfold F averagedKernel
      refine mul_pos (h0 W) (mul_pos (by positivity) (Finset.sum_pos (fun b _ => Finset.prod_pos fun c _ => ?_) hne))
      exact (bondKernel_pos_log ℓ (x s) n _ _ b c).1
    have hb (V W) : ‖F V W‖ ≤ C * K := by
      rw [Real.norm_eq_abs, abs_of_pos (hp V W)]
      unfold F; rw [averagedKernel_eq_sum_transition]
      exact mul_le_mul (hC W) (Finset.sum_le_sum fun b _ => (hBnd W b V).2)
        (Finset.sum_nonneg fun b _ => (hBnd W b V).1) hC0
    rw [hform]
    refine ⟨hZ, hjoint.stronglyMeasurable.integral_prod_right.measurable, fun V => ?_, ⟨C * K, fun V => ?_⟩, ?_⟩
    · have hi : Integrable (F V) (fieldHaar (n * ℓ.side)) := Integrable.of_bound (hjoint.comp
        (measurable_prodMk_left (x := V))).aestronglyMeasurable (C * K) (Filter.Eventually.of_forall (hb V))
      rw [integral_pos_iff_support_of_nonneg (fun W => (hp V W).le) hi]
      have hsup : Function.support (F V) = Set.univ := Set.eq_univ_of_forall fun W => (hp V W).ne'; simp [hsup]
    · refine (le_abs_self _).trans ?_
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := fieldHaar (n * ℓ.side)) (Filter.Eventually.of_forall (hb V))
    · have hi : Integrable (Function.uncurry F) ((fieldHaar n).prod (fieldHaar (n * ℓ.side))) :=
        Integrable.of_bound hjoint.aestronglyMeasurable (C * K) (Filter.Eventually.of_forall fun q => hb q.1 q.2)
      refine (integral_integral_swap hi).trans (Eq.trans ?_ hmass)
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_); dsimp only [F]
      have hnorm := sum_integral_weightedStepTransitionDensity_eq hS (p := ℓ) (n := n)
        (x s) W (G := fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      simp only [one_mul] at hnorm
      rw [integral_const_mul, ← hnorm, sum_integral_stepTransitionDensity hO hfit, mul_one]
end YangMills.Construction.WeightedResponses.ChainLaw

namespace YangMills.Construction.WeightedResponses
open MeasureTheory TorusLumps TorusFields StepCosts
open ResponseInTheExpansion.ScoreProducts (meanOfScoreProducts) in
theorem scoreProductStepMean_holds (hB : BaseChoicesNonempty) : ScoreProductStepMean := by
  intro ℓ hfit hLam y n _ W m a v hv
  classical
  set B := baseChoices ℓ (readAtLevel (stepBlockFrame ℓ.side n) 0 W) with hBdef
  have hne : B.Nonempty := hB ℓ hfit hLam n _
  have hcard : (B.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hne).ne'
  have hterm (b : BaseChoice ℓ.side n) : ∫ V : TorusField n,
      (∏ i, (a i + ∑ c : TorusBond n, v i c * bondScore ℓ y W V b c)) *
      stepTransitionDensity ℓ y W b V ∂(fieldHaar n) = if b ∈ B then (1 / (B.card : ℝ)) * ∏ i, a i else 0 := by
    by_cases hb : b ∈ B
    · rw [if_pos hb, ← meanOfScoreProducts ℓ y n W b m a v hv, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      simp only [stepTransitionDensity, ← hBdef, if_pos hb]; rw [mul_left_comm]
    · simp [stepTransitionDensity, ← hBdef, hb]
  simp only [hterm]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]; field_simp
end YangMills.Construction.WeightedResponses
