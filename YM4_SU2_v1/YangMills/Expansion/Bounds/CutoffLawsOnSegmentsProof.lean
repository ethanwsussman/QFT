import YangMills.Polymers.Contours.LawsOnProductsOfBalls
import YangMills.Polymers.Bounds.PropertiesOfIntermediateFrames
namespace YangMills.Construction
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation TorusComparison ConvexObservables FamilyNorms
namespace WeightedResponses.GradientMoves
variable {ι : Type} [Fintype ι] [DecidableEq ι]
structure AdmissibleBallLaw (ρ : ℝ) (p : ℝ → ℝ) (x c : ℝ) (Φ : BondField ι → ℝ) (μ : Measure (BondField ι)) : Prop where
  isProbability : IsProbabilityMeasure μ
  expectation_eq : ∀ f : BondField ι → ℝ, ballExpectation (cutoffFactor ρ p) Φ f = ∫ η, f η ∂μ
  integrable_iff : ∀ f : BondField ι → ℝ,
    Integrable f μ ↔ Integrable fun η => f η * ballDensity (cutoffFactor ρ p) Φ η
  ae_mem_ball : ∀ᵐ η ∂μ, ∀ b, ‖η b‖ < ρ
  moment_le : ∀ b, ∫ η, ‖η b‖ ^ 2 ∂μ ≤ c / x

theorem exists_admissibleBallLaw (hLaw : normalizedBallLawIsProbabilityStatement) {ρ x lam κ C C' : ℝ} {p : ℝ → ℝ}
    {Cq : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} {d : ι → ι → ℝ} {Φ : BondField ι → ℝ} (hρ : 0 < ρ) (hcut : IsCutoff ρ p)
    (hx : 0 < x) (hconv : HasUniformlyConvexLaw ρ lam x κ C d Φ) (hm : LawMomentBounds ρ x κ C' p Cq Cr d Φ) :
    ∃ μ, AdmissibleBallLaw ρ p x |Cq 1| Φ μ := by
  obtain ⟨Ψ, K, hΦ, hc, -⟩ := hconv
  obtain ⟨hp, hi, hw, ha, -⟩ := hLaw ι ρ p Ψ hρ hcut hc.smooth.continuous
  have hd : ballDensity (cutoffFactor ρ p) Φ = ballDensity (cutoffFactor ρ p) Ψ :=
    (CutoffExpectation.density_congr (p := p) hΦ).symm
  have he (f : BondField ι → ℝ) :
      ballExpectation (cutoffFactor ρ p) Φ f = ∫ η, f η ∂normalizedBallLaw (cutoffFactor ρ p) Ψ := by
    rw [hi, ballExpectation, ballExpectation, hd]
  refine ⟨_, hp, he, fun f => by rw [hd]; exact hw f, ha, fun b => ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) hx.le)
  simpa [← he, div_eq_mul_inv] using hm.moments 1 b
variable {ρ x c : ℝ} {p : ℝ → ℝ} {Φ : BondField ι → ℝ} {μ : Measure (BondField ι)}
theorem AdmissibleBallLaw.aestronglyMeasurable (h : AdmissibleBallLaw ρ p x c Φ μ) {H : BondField ι → ℝ}
    (hH : ContinuousOn H {η | ∀ b, ‖η b‖ < ρ}) : AEStronglyMeasurable H μ :=
  aestronglyMeasurable_of_continuousOn_ae_open (YangMills.isOpen_coordinateNorm_lt ρ) h.ae_mem_ball hH
theorem AdmissibleBallLaw.integrable_of_bound (h : AdmissibleBallLaw ρ p x c Φ μ) {H : BondField ι → ℝ}
    (hH : ContinuousOn H {η | ∀ b, ‖η b‖ < ρ}) {M : ℝ} (hM : ∀ η, (∀ b, ‖η b‖ < ρ) → |H η| ≤ M) :
    Integrable H μ := by
  have := h.isProbability
  exact Integrable.of_bound (h.aestronglyMeasurable hH) M (h.ae_mem_ball.mono fun η hη => by simpa using hM η hη)
theorem AdmissibleBallLaw.integrable_norm_sq (h : AdmissibleBallLaw ρ p x c Φ μ) (i : ι) :
    Integrable (fun η : BondField ι => ‖η i‖ ^ 2) μ := by
  refine h.integrable_of_bound (M := ρ ^ 2) ((continuous_norm.comp (continuous_apply i)).pow 2).continuousOn
    fun η hη => ?_
  rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hη i).le 2
theorem weighted_integral_sum_le {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {ν : Measure Ω} {f : J → Ω → ℝ} {w : J →
    ℝ} {B W : ℝ} (hB : 0 ≤ B) (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≤ W) (hf : ∀ i, Integrable (f i) ν) (hbound : ∀ i,
    ∫ ξ, f i ξ ∂ν ≤ B) : Integrable (fun ξ => ∑ i, w i * f i ξ) ν ∧ ∫ ξ, (∑ i, w i * f i ξ) ∂ν ≤ W * B := by
  have hi (i : J) : Integrable (fun ξ => w i * f i ξ) ν := (hf i).const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩; rw [integral_finsetSum _ (fun i _ => hi i)]
  calc
    ∑ i, ∫ ξ, w i * f i ξ ∂ν ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
      simpa only [integral_const_mul] using! mul_le_mul_of_nonneg_left (hbound i) (hw i)
    _ = (∑ i, w i) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ W * B := mul_le_mul_of_nonneg_right hW hB

/-- A comparison only needs an admissible exponent at each endpoint.
The exponent may come from either a local family or a weight. -/
structure Endpoint (T : StepParameters) (t : ℕ) (x : ℝ) {F : BlockFrame}
    (V : F.GaugeField F.top) (Ψ : StepVariable (finiteCells F) → ℝ) : Prop where
  torus : IsCubicTopTorus T.L t T.n₀ F
  small : IsSmallCurvature (5 / 4 * T.σ) V
  law : IsIntermediateLaw T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x)
    (IsNormBoundedLocalFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio) V Ψ

variable {F F' : BlockFrame} {T : StepParameters} {Cq Cz : ℕ → ℝ} {Cr : ℕ → ℕ → ℕ → ℝ} {t : ℕ}
-- Both freezing and comparison are segments of laws on a common set of bonds.
theorem segment_law (hLaw : normalizedBallLawIsProbabilityStatement) (hρ : 0 < T.ballRadius)
    (hcut : IsCutoff T.ballRadius T.p) (FB : InterpolatedFrameBoundsAt T Cq Cz Cr t x) (hx : 0 < x)
    {V : F.GaugeField F.top} {V' : F'.GaugeField F'.top}
    {Ψ : StepVariable (finiteCells F) → ℝ} {Ψ' : StepVariable (finiteCells F') → ℝ}
    (hs : Endpoint T t x V Ψ) (hs' : Endpoint T t x V' Ψ')
    {j : ι → FrameChordBond F} {j' : ι → FrameChordBond F'} (hj : Function.Injective j) (hj' : Function.Injective j')
    (hdist : ∀ i i', cellSupDist (enclosingCell (j i).1.1) (enclosingCell (j i').1.1) =
      cellSupDist (enclosingCell (j' i).1.1) (enclosingCell (j' i').1.1))
    (Λ Λ' : Finset ι) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    {Φ : BondField ι → ℝ} (hΦ : ∀ ζ, Φ ζ = s * frozenExponent T.chainParams.lam x j Λ Ψ ζ +
      (1 - s) * frozenExponent T.chainParams.lam x j' Λ' Ψ' ζ) :
    ∃ μ, AdmissibleBallLaw T.ballRadius T.p x |Cq 1| Φ μ := by
  let d : ι → ι → ℝ := fun i i' => cellSupDist (enclosingCell (j i).1.1) (enclosingCell (j i').1.1)
  let M : Fin 2 → LawOnBondVariables ι := ![⟨F, V, j, Λ, Ψ⟩, ⟨F', V', j', Λ', Ψ'⟩]
  have e : convexCombinationExponent T.chainParams.lam x ![s, 1 - s] M = Φ := funext fun ζ => by
    simp [hΦ, convexCombinationExponent, Fin.sum_univ_two, M, LawOnBondVariables.exponent]
  have hd : PreservesCellDist j' d := fun i i' => congrArg (fun n : ℕ => (n : ℝ)) (hdist i i')
  obtain ⟨hc, hm, -⟩ := FB.laws ι d 2 ![s, 1 - s] M
    ⟨Fin.forall_fin_two.2 ⟨h0, by simpa using h1⟩, by simp⟩
    (Fin.forall_fin_two.2 ⟨⟨hs.torus, hs.small, hs.law, hj, fun _ _ => rfl⟩, ⟨hs'.torus, hs'.small, hs'.law, hj', hd⟩⟩)
  rw [e] at hc hm; exact exists_admissibleBallLaw hLaw hρ hcut hx hc hm
end WeightedResponses.GradientMoves
end YangMills.Construction
