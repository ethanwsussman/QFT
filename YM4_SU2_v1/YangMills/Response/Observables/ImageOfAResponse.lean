import YangMills.Response.Observables.ColdConditionsOfAResponse
import YangMills.Response.Observables.ResponseOfAStep
import YangMills.Polymers.Contours.MassOfASetting
namespace YangMills.Construction.WeightedResponses
open TorusLumps StepSettings ClusterExpansionOfAStep
open MeasureTheory TorusFields BlockAverages StepCosts
theorem weightNorm_nonneg (L t : ℕ) {m : ℕ} (h : PlaquetteWeight m) : 0 ≤ weightNorm L t h :=
  le_max_of_le_left (Real.iSup_nonneg fun _ => abs_nonneg _)

namespace ResponseParameters.Admissible
variable {K : ResponseParameters} {ℓ : StepParameters} (h : K.Admissible ℓ)
include h
theorem C₀_ge : 14 + 40 * ℓ.coupling ≤ K.C₀ := by linarith only [h.C₀_eq, h.N₀_nonneg, h.Kc_ge]
theorem one_le_C₀ (ha : 1 ≤ ℓ.coupling) : 1 ≤ K.C₀ := by linarith only [h.C₀_ge, ha]
theorem s₁_pos (ha : 1 ≤ ℓ.coupling) : 0 < K.s₁ := by
  have hC₀ : 0 ≤ K.C₀ := zero_le_one.trans (h.one_le_C₀ ha)
  rw [h.s₁_eq]; exact add_pos_of_nonneg_of_pos (by positivity) (by linarith)
end ResponseParameters.Admissible

-- Constant-weight isometries suffice for the unweighted block term.
-- The induction never translates arbitrary weighted test functions.
structure ResponseShape (ℓ : StepParameters) (t : ℕ) (x : ℝ) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (P : ColdResponse ℓ.side t) (Q : HullResponse ℓ.side t Λ.Ω) : Prop where
  hull_linear : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (U : TorusField n) (Y : Finset (TorusSite n))
    (ω : Y → Λ.Ω), IsLiveState ℓ x Dq U Y ω → ∀ (c : ℝ) (f f' : PlaquetteWeight (fineSide ℓ.side t n)),
    Q n y U Y ω (c • f + f') = c * Q n y U Y ω f + Q n y U Y ω f'
  hull_reads : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (U : TorusField n) (Y : Finset (TorusSite n))
    (ω : Y → Λ.Ω), IsLiveState ℓ x Dq U Y ω → ∀ f f' : PlaquetteWeight (fineSide ℓ.side t n),
    (∀ p, IsPlaquetteAt ℓ.side t y p → f p = f' p) → Q n y U Y ω f = Q n y U Y ω f'
  hull_borel : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (Y : Finset (TorusSite n))
    (f : PlaquetteWeight (fineSide ℓ.side t n)),
    (open Classical in Measurable fun p : TorusField n × (Y → Λ.Ω) =>
      if IsLiveState ℓ x Dq p.1 Y p.2 then Q n y p.1 Y p.2 f else 0)
  cold_gauge : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion) (U : TorusField n),
    IsCold ℓ.threshold U → ∀ f : PlaquetteWeight (fineSide ℓ.side t n), P n y (gaugeTransform g U) f = P n y U f
  hull_gauge : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (g : TorusSite n → UnitQuaternion)
    (U : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → Λ.Ω), IsLiveState ℓ x Dq U Y ω →
    ∀ f : PlaquetteWeight (fineSide ℓ.side t n), Q n y (gaugeTransform g U) Y (Λ.act Y g ω) f = Q n y U Y ω f
  empty : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (y : TorusSite n) (U : TorusField n)
    (ω : (∅ : Finset (TorusSite n)) → Λ.Ω), IsLiveState ℓ x Dq U ∅ ω →
    ∀ f : PlaquetteWeight (fineSide ℓ.side t n), Q n y U ∅ ω f = P n y U f
structure ResponseControl (ℓ : StepParameters) (K : ResponseParameters) (t : ℕ) (x al : ℝ) (Λ : LabelSpace)
    (Dq : (n : ℕ) → TorusField n → (Y : Finset (TorusSite n)) → (Y → Λ.Ω) → ℝ) (s : Λ.Ω → ℝ)
    (P : ColdResponse ℓ.side t) (Q : HullResponse ℓ.side t Λ.Ω) (Ra Rb : LocalDensity) : Prop extends
    ResponseShape ℓ t x Λ Dq P Q, ResponseDecayBounds ℓ t x Λ Dq s P Q,
    ResponseSizeBounds ℓ K t x Λ Dq s P Q, ColdResponseBounds ℓ K t x al P Ra Rb where
  mass_carried : ∀ n [NeZero n], IsBlockTorusSide ℓ n → ∀ (g : TorusIsometry) (y : TorusSite n)
    (W W' : TorusField n), g.Transports W W' →
    responseMass ℓ t x Λ Dq Q n (g.mapSite y) W' = responseMass ℓ t x Λ Dq Q n y W
  cold_carried : ∀ n [NeZero n], ℓ.n₀ ≤ n → ∀ (g : TorusIsometry) (y : TorusSite n) (W W' : TorusField n),
    IsCold ℓ.threshold W → g.Transports W W' → P n (g.mapSite y) W' (constOneWeight _) = P n y W (constOneWeight _)
structure ResponseSetup.HasControl {R : StepSettings.StepSetup} (A : ResponseSetup R) : Prop where
  params_admissible : A.responseParams.Admissible R.params
  price : PriceBoundsScore R.params R.coupling R.labels R.clusterFactor R.siteDensity A.score
  bounds : ResponseControl R.params A.responseParams R.depth R.coupling A.coeff R.labels R.labelWeight A.score
    A.cold A.hull A.siteRemainder A.totalRemainder
  abs_coeff_le : |A.coeff| ≤ 2
structure ControlledStep (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) {R : StepSettings.StepSetup} (A : ResponseSetup R) :
    Prop where
  onFamily : R.OnParameters T y
  abs_sub_le : |R.nextCoupling - R.coupling| ≤ 2 * T.B
  admissible : A.HasControl
  N₀_eq : A.responseParams.N₀ = T.N 0
theorem ControlledStep.nextCoupling_le {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
    {R : StepSettings.StepSetup} {A : ResponseSetup R} (h : ControlledStep T y A)
    (hB : 200 * T.B ≤ R.coupling) : R.nextCoupling ≤ 1.01 * R.coupling := by linarith [(abs_le.mp h.abs_sub_le).2]
def AtEveryControlledStep (P : RenormalizationStepParameters.ParameterAssignment → ∀ R : StepSettings.StepSetup, ResponseSetup R → Prop) : Prop :=
  AtSmallStepRate fun T =>
    ∀ K : ResponseParameters, ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ (R : StepSettings.StepSetup) (A : ResponseSetup R),
      A.responseParams = K → ControlledStep T y A → P T R A
theorem atEveryControlledStep_mono {P Q : RenormalizationStepParameters.ParameterAssignment → ∀ R : StepSettings.StepSetup, ResponseSetup R → Prop}
    (hP : AtEveryControlledStep P) (h : ∀ (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) (R : StepSettings.StepSetup) (A : ResponseSetup R),
      ControlledStep T y A → P T R A → Q T R A) : AtEveryControlledStep Q := by
  obtain ⟨r, hr, hP⟩ := hP; refine ⟨r, hr, fun T hT hrt K => ?_⟩
  exact match hP T hT hrt K with | ⟨y₀, hy⟩ => ⟨y₀, fun y hy' R A hK hA => h T y R A hA (hy y hy' R A hK hA)⟩
theorem atEveryControlledStep_and
    {P Q : RenormalizationStepParameters.ParameterAssignment → ∀ R : StepSettings.StepSetup, ResponseSetup R → Prop}
    (hP : AtEveryControlledStep P) (hQ : AtEveryControlledStep Q) : AtEveryControlledStep fun T R A => P T R A ∧ Q T R A := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hP hQ) ?_; rintro T _ ⟨H₁, H₂⟩ K
  obtain ⟨y₁, Y₁⟩ := H₁ K; obtain ⟨y₂, Y₂⟩ := H₂ K
  exact ⟨max y₁ y₂, fun y hy R A hK hA => ⟨Y₁ y ((le_max_left _ _).trans hy) R A hK hA,
    Y₂ y ((le_max_right _ _).trans hy) R A hK hA⟩⟩

def StepHasResponseBounds (R : StepSetup) (A : ResponseSetup R) (hL : CoarseLabelFacts R) (c : ℝ) : Prop :=
  ∃ Ra Rb : LocalDensity,
    ResponseControl R.params A.responseParams (R.depth + 1) R.nextCoupling c (coarseLabelSpace R hL)
      (coarseWeightExpansion R) (coarseLabelScore A.responseParams.s₁ A.score) A.coldStep A.hullStep Ra Rb
def StepIsScored (lam : ℝ) (R : StepSetup) (A : ResponseSetup R) (hL : CoarseLabelFacts R) : Prop :=
  ColdExpansion R.params (R.depth + 1) R.nextCoupling (kernelImage R.params R.coupling R.functional)
      (R.renormalizedDensity lam) ∧
  HullExpansion R.params (R.depth + 1) R.nextCoupling (kernelImage R.params R.coupling R.functional)
    (R.renormalizedDensity lam) (coarseLabelSpace R hL) (coarseWeightExpansion R)
    (coarseFactorExpansion R) (R.stateDensity lam) ∧
  PriceBoundsScore R.params R.nextCoupling (coarseLabelSpace R hL) (coarseFactorExpansion R) (R.stateDensity lam)
    (coarseLabelScore A.responseParams.s₁ A.score)
end YangMills.Construction.WeightedResponses
