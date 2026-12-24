import YangMills.Lattice.GaugeGroup.FiniteProductOfSpecialUnitary
import YangMills.Gibbs.Chessboard.TraceFormula
open MeasureTheory
noncomputable section
namespace YangMills.Construction.ChessboardTori.KernelExpansion
open TransferSetup YangMills.Construction.Conventions YangMills.Construction.Matrices
theorem boltzmannFactor_mul_comm (D : ChessboardSetup) (x y : StandingParameters.gaugeGroup) :
    boltzmannFactor D (x * y) = boltzmannFactor D (y * x) := by
  simp only [boltzmannFactor, Submonoid.coe_mul, ComplexMatrix2.fullTrace]; rw [Matrix.trace_mul_comm]

theorem wordSeriesTerm_hasSum (D : ChessboardSetup) (u u' : StandingParameters.gaugeGroup) :
    HasSum (wordSeriesTerm D u u') (boltzmannFactor D (u⁻¹ * u')) := by
  have he : (Real.exp (-D.β) : ℂ) * ReflectionPositivity.CrossingWeight.weightAt D.β (u',u) =
      boltzmannFactor D (u⁻¹ * u') := by
    rw [boltzmannFactor_mul_comm D u⁻¹ u', boltzmannFactor]
    simp only [ReflectionPositivity.CrossingWeight.weightAt, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_div, fullTrace_real]
    rw [← Complex.exp_add]; congr 1
    push_cast; ring
  have h := (ReflectionPositivity.CrossingWeight.hasSum_wordSummand D.beta_pos.le (u',u)).mul_left (Real.exp (-D.β) : ℂ)
  rw [he] at h; refine h.congr_fun fun γ => ?_
  simp only [wordSeriesTerm, ReflectionPositivity.CrossingWeight.wordSummand, poissonWeight, Complex.ofReal_mul]
  ring

section
variable {D : ChessboardSetup} (T : TransferSetup D)

-- Index
theorem indexSeriesTerm_hasSum (ξ ξ' : T.EdgeField) : HasSum (indexSeriesTerm T ξ ξ')
      (∏ b : T.PositiveTransverseEdge, boltzmannFactor D ((ξ b)⁻¹ * ξ' b)) := by
  have hw (b) := wordSeriesTerm_hasSum D (ξ b) (ξ' b)
  have h := (LatticeProductSums.hasSum_pi_prod_fintype
    (fun b => wordSeriesTerm D (ξ b) (ξ' b)) (fun b => (hw b).summable.norm)).2
  simp only [(hw _).tsum_eq] at h; refine h.congr_fun fun α => ?_
  simp only [indexSeriesTerm, wordSeriesTerm, TransferSetup.indexWeight,
    TransferSetup.indexMonomial, Finset.prod_mul_distrib, map_prod, Complex.ofReal_prod]
theorem norm_indexMonomial_le_one (α : T.WordIndex) (ξ : T.EdgeField) : ‖T.indexMonomial α ξ‖ ≤ 1 := by
  rw [TransferSetup.indexMonomial, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ =>
    ReflectionPositivity.CrossingWeight.norm_wordMonomial_le _ _
-- Expansion
theorem continuous_indexMonomial_comp {X : Type*} [TopologicalSpace X] (α : T.WordIndex)
    {Ψ : X → T.EdgeField} (hΨ : Continuous Ψ) : Continuous fun x => T.indexMonomial α (Ψ x) := by
  unfold TransferSetup.indexMonomial
  exact continuous_finsetProd _ fun b _ =>
    (ReflectionPositivity.CrossingWeight.continuous_wordMonomial (α b)).comp ((continuous_apply b).comp hΨ)
theorem continuous_gaugeAct {X : Type*} [TopologicalSpace X] {Φ : X → T.SiteField}
    {Ψ : X → T.EdgeField} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) :
    Continuous fun x => T.gaugeAct (Φ x) (Ψ x) := by unfold TransferSetup.gaugeAct; fun_prop
theorem continuous_normalizedMonomial (α : T.WordIndex) : Continuous (T.normalizedMonomial α) := by
  have h : Continuous (Function.uncurry fun (ξ : T.EdgeField) (V : T.SiteField) =>
      T.indexMonomial α (T.gaugeAct V ξ)) :=
    continuous_indexMonomial_comp T α (continuous_gaugeAct T continuous_snd continuous_fst)
  unfold TransferSetup.normalizedMonomial TransferSetup.averagedMonomial; refine continuous_const.mul ?_
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := T.siteHaar) h isCompact_univ
-- Kernel
theorem boltzmannFactor_gaugeAct_eq (ξ ξ' : T.EdgeField) (V₁ V₂ : T.SiteField) (b : T.PositiveTransverseEdge) :
    boltzmannFactor D ((T.gaugeAct V₁ ξ b)⁻¹ * T.gaugeAct V₂ ξ' b) =
      boltzmannFactor D (T.axialHolonomy ξ ξ' (fun y => (V₁ y)⁻¹ * V₂ y) b) := by
  unfold TransferSetup.gaugeAct TransferSetup.axialHolonomy; symm
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ (V₁ b.1.target) (ξ b)⁻¹, boltzmannFactor_mul_comm]
  apply congrArg (boltzmannFactor D); group
theorem integral_indexSeriesTerm (ξ ξ' : T.EdgeField) (α : T.WordIndex) : ∫ p : T.SiteField × T.SiteField,
    indexSeriesTerm T (T.gaugeAct p.1 ξ) (T.gaugeAct p.2 ξ') α ∂T.siteHaar.prod T.siteHaar =
    starRingEnd ℂ (T.normalizedMonomial α ξ) * T.normalizedMonomial α ξ' := by
  have hc := T.indexWeight_nonneg α
  have hs : ((Real.sqrt (T.indexWeight α) : ℝ) : ℂ) * (Real.sqrt (T.indexWeight α) : ℝ) =
      (T.indexWeight α : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have h := integral_prod_mul (μ := T.siteHaar) (ν := T.siteHaar) (fun V : T.SiteField => (T.indexWeight α : ℂ) *
    starRingEnd ℂ (T.indexMonomial α (T.gaugeAct V ξ))) (fun V : T.SiteField => T.indexMonomial α (T.gaugeAct V ξ'))
  simp only [integral_const_mul, integral_conj] at h; unfold indexSeriesTerm; rw [h]
  unfold TransferSetup.normalizedMonomial TransferSetup.averagedMonomial
  rw [map_mul, Complex.conj_ofReal, ← hs]; ring
end
theorem statement_holds : Statement := by
  refine @fun D T => ⟨continuous_normalizedMonomial T, fun ξ ξ' => ?_⟩
  have hA : Continuous fun p : T.SiteField × T.SiteField => T.gaugeAct p.1 ξ :=
    continuous_gaugeAct T continuous_fst continuous_const
  have hB : Continuous fun p : T.SiteField × T.SiteField => T.gaugeAct p.2 ξ' :=
    continuous_gaugeAct T continuous_snd continuous_const
  let F (α : T.WordIndex) (p : T.SiteField × T.SiteField) := indexSeriesTerm T (T.gaugeAct p.1 ξ) (T.gaugeAct p.2 ξ') α
  have hm (α) : Measurable (F α) :=
    ((continuous_const.mul (Complex.continuous_conj.comp
      (continuous_indexMonomial_comp T α hA))).mul (continuous_indexMonomial_comp T α hB)).measurable
  have h := CyclicTraceFormula.integrate_series (μ := T.siteHaar.prod T.siteHaar)
    hm (CyclicTraceFormula.summable_indexWeight T) (fun α p => by
      dsimp only [F, indexSeriesTerm]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (T.indexWeight_nonneg α), RCLike.norm_conj]
      exact (mul_le_of_le_one_right (mul_nonneg (T.indexWeight_nonneg α) (norm_nonneg _))
        (norm_indexMonomial_le_one T α _)).trans
        (mul_le_of_le_one_right (T.indexWeight_nonneg α) (norm_indexMonomial_le_one T α _)))
  -- The crossing weight depends only on the relative gauge V₁⁻¹ V₂.
  have he (p : T.SiteField × T.SiteField) : ∑' α, F α p = CyclicTraceFormula.edgeWeight T ξ ξ' (p.1⁻¹ * p.2) :=
    (indexSeriesTerm_hasSum T _ _).tsum_eq.trans
      (Finset.prod_congr rfl fun b _ => boltzmannFactor_gaugeAct_eq T ξ ξ' p.1 p.2 b)
  have : T.siteHaar.IsHaarMeasure := ComplexMatrix2.pi_haar T.TransverseSite
  have hK := (measurePreserving_prod_inv_mul T.siteHaar T.siteHaar).integral_comp
    (MeasurableEquiv.shearMulRight T.SiteField).symm.measurableEmbedding
    (fun p => CyclicTraceFormula.edgeWeight T ξ ξ' p.2)
  rw [integral_fun_snd, probReal_univ, one_smul] at hK
  simp only [he, hK] at h; simpa only [F, integral_indexSeriesTerm] using! h
end YangMills.Construction.ChessboardTori.KernelExpansion
end
