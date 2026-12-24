import YangMills.Polymers.Contours.WilsonWeightHasTheExpansionProof
open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps
def wilsonWeightSingleLabelStatement : Prop :=
  ∃ C₀ : ℝ, ∀ P : StepParameters, P.Admissible → C₀ ≤ P.derivBound → ∀ β : ℝ, P.y₁ ≤ β →
    ∃ (Λ : LabelSpace) (point : Λ.Ω) (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
      (Φ : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → Finset (TorusSite n) → ℝ),
      (∀ ω : Λ.Ω, ω = point) ∧ Λ.μ {point} = 1 ∧
      (∀ (n : ℕ) [NeZero n] (W : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω),
        Dq n W Y ω = open Classical in
          if Y = thickening (2 * clusterRange β) (torusHotSites P W) then wilsonWeight β n W else 0) ∧
      ColdExpansion P 0 β (wilsonWeight β) (fun _ _ _ => 0) ∧
      HullExpansion P 0 β (wilsonWeight β) (fun _ _ _ => 0) Λ Dq Φ (fun _ _ _ _ _ => 0)
open WilsonDerivatives WilsonExpansion
theorem wilsonWeightSingleLabelStatement_of_boundedDerivatives
    (hD : BoundedDerivativesOfWilsonAction) : wilsonWeightSingleLabelStatement := by
  classical
  obtain ⟨C, hC0, hC⟩ := hD; refine ⟨C, fun ℓ hfit hCd β hβ => ?_⟩
  have hr : 2 ^ 16 ≤ clusterRange β := hfit.range_ge.trans (clusterRange_mono (by linarith [hfit.y₁_ge]) hβ)
  refine ⟨pointLabelSpace, (), wilsonHullWeight ℓ β, wilsonComponentFactor ℓ β, fun _ => rfl, ?_, fun n _ W Y ω => ?_,
    wilsonWeight_coldExpansion hfit, wilsonWeight_hullExpansion hfit hr (hfit.y₁_ge.trans hβ) C hCd hfit.Cder_ge hC⟩
  · show (Measure.dirac () : Measure Unit) {()} = 1; simp
  · rw [wilsonHullWeight_eq]; rfl
end YangMills.Construction.WeightedResponses
