import YangMills.Moments.Correlations.MomentsNearAProductAtAFarLevelProof
set_option autoImplicit false  noncomputable section  open MeasureTheory ProbabilityTheory  namespace YangMills.Construction.MomentLaw
/-- The space of marks can change from step to step. Only neighbouring levels ever have to be coupled on a common probability space. -/
structure MarkedLevel (k : ℕ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  r : Fin k → Ω → ℝ
  products : ∀ I : Finset (Fin k), Integrable (fun w => ∏ i ∈ I, r i w) μ
attribute [instance] MarkedLevel.space
namespace MarkedLevel  variable {k : ℕ} (R : MarkedLevel k)
def atShift (v : Fin k → ℝ) (J : Finset (Fin k)) (w : R.Ω) : ℝ := ∏ i ∈ J, (R.r i w + v i)
theorem shift_integrable (v : Fin k → ℝ) (J : Finset (Fin k)) : Integrable (R.atShift v J) R.μ := by unfold atShift; simp_rw [Finset.prod_add (fun i => R.r i _) v]; exact integrable_finsetSum _ fun I _ => (R.products I).mul_const _
