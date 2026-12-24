import YangMills.Response.Observables.ImageOfAResponse
import YangMills.Polymers.Observables.ChainStatesAndDensities
import YangMills.Polymers.Observables.WilsonResponses
import YangMills.Response.Observables.SeveralSupportsInOneStep
import YangMills.Polymers.Contours.ZonesOfAGround
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
open TorusLumps StepSettings WeightedResponses ClusterExpansionOfAStep
open scoped Classical
variable {ℓ : StepParameters}
def nextStage (hL : ∀ c : ChainStage ℓ, CoarseLabelFacts c.toStepSetup) (lam x'' : ℝ) (c : ChainStage ℓ) :
    ChainStage ℓ := c.next (hL c) x'' (c.toStepSetup.renormalizedDensity lam) (c.toStepSetup.stateDensity lam)
def nextResponseSetup (hL : ∀ c : ChainStage ℓ, CoarseLabelFacts c.toStepSetup) (lam x'' : ℝ) {c : ChainStage ℓ}
    (A : ResponseSetup c.toStepSetup) (α : ℝ) (ρ₁ ρ₂ : LocalDensity) :
    ResponseSetup (nextStage hL lam x'' c).toStepSetup where
  responseParams := A.responseParams
  coeff := α
  score := coarseLabelScore A.responseParams.s₁ A.score
  cold := A.coldStep
  hull := A.hullStep
  siteRemainder := ρ₁
  totalRemainder := ρ₂
abbrev StageWithResponse (ℓ : StepParameters) : Type 1 := Σ c : ChainStage ℓ, ResponseSetup c.toStepSetup
-- Minimize the integer cost of a response step. All estimates then follow
-- from a single witness, independently of any uniqueness of its coefficient.
def AdmitsCost (R : StepSetup) (A : ResponseSetup R) (h : CoarseLabelFacts R) (k : ℕ) : Prop :=
  ∃ α, |α - A.coeff| ≤ (k : ℝ) * R.coupling ^ (-(3 / 2) : ℝ) ∧ StepHasResponseBounds R A h α
def nextCoeff (R : StepSetup) (A : ResponseSetup R) (h : CoarseLabelFacts R) : ℝ :=
  if hn : ∃ k, AdmitsCost R A h k then (Nat.find_spec hn).choose else 0
theorem nextCoeff_of_cost {R : StepSetup} {A : ResponseSetup R} {h : CoarseLabelFacts R} {k : ℕ}
    (hk : AdmitsCost R A h k) (hx : 0 ≤ R.coupling) :
    |nextCoeff R A h - A.coeff| ≤ (k : ℝ) * R.coupling ^ (-(3 / 2) : ℝ) ∧
      StepHasResponseBounds R A h (nextCoeff R A h) := by
  have hn : ∃ j, AdmitsCost R A h j := ⟨k, hk⟩; rw [nextCoeff, dif_pos hn]
  obtain ⟨hb, hr⟩ := (Nat.find_spec hn).choose_spec
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_min' hn hk)) (Real.rpow_nonneg hx _)), hr⟩
def nextSiteRemainder (R : StepSetup) (A : ResponseSetup R) (h : CoarseLabelFacts R) : LocalDensity :=
  if hn : StepHasResponseBounds R A h (nextCoeff R A h) then hn.choose else fun _ _ _ => 0
def nextTotalRemainder (R : StepSetup) (A : ResponseSetup R) (h : CoarseLabelFacts R) : LocalDensity :=
  if hn : StepHasResponseBounds R A h (nextCoeff R A h) then hn.choose_spec.choose else fun _ _ _ => 0
theorem nextRemainders {R : StepSetup} {A : ResponseSetup R} {h : CoarseLabelFacts R}
    (hs : StepHasResponseBounds R A h (nextCoeff R A h)) : ResponseControl R.params A.responseParams
    (R.depth + 1) R.nextCoupling (nextCoeff R A h) (coarseLabelSpace R h) (coarseWeightExpansion R)
    (coarseLabelScore A.responseParams.s₁ A.score) A.coldStep A.hullStep
    (nextSiteRemainder R A h) (nextTotalRemainder R A h) := by
  rw [nextSiteRemainder, nextTotalRemainder, dif_pos hs, dif_pos hs]; exact hs.choose_spec.choose_spec
def nextStageWithResponse (hL : ∀ c : ChainStage ℓ, CoarseLabelFacts c.toStepSetup) (lam x'' : ℝ)
    (z : StageWithResponse ℓ) : StageWithResponse ℓ :=
  ⟨nextStage hL lam x'' z.1, nextResponseSetup hL lam x'' z.2 (nextCoeff z.1.toStepSetup z.2 (hL z.1))
    (nextSiteRemainder z.1.toStepSetup z.2 (hL z.1)) (nextTotalRemainder z.1.toStepSetup z.2 (hL z.1))⟩
def stagesFrom (hL : ∀ c : ChainStage ℓ, CoarseLabelFacts c.toStepSetup) (lam : ℝ) (x : ℕ → ℝ)
    (z₀ : StageWithResponse ℓ) : ℕ → StageWithResponse ℓ
  | 0 => z₀
  | t + 1 => nextStageWithResponse hL lam (x (t + 2)) (stagesFrom hL lam x z₀ t)

def couplingsAlongFlow (ℓ : TorusLumps.StepParameters) (β : ℝ) (j : ℕ) : ℝ := (TorusLumps.couplingFlow ℓ β j).1
structure StageOnFlow (T : RenormalizationStepParameters.ParameterAssignment) (K : WeightedResponses.ResponseParameters) (y β : ℝ) (t : ℕ)
    (z : StageWithResponse (T.stepParameters y)) : Prop where
  depth_eq : z.1.depth = t
  coupling_eq : z.1.coupling = couplingsAlongFlow (T.stepParameters y) β t
  nextCoupling_eq : z.1.nextCoupling = couplingsAlongFlow (T.stepParameters y) β (t + 1)
  functional_eq : z.1.functional = (TorusLumps.couplingFlow (T.stepParameters y) β t).2
  params_eq : z.2.responseParams = K
  onFamily : WeightedResponses.ControlledStep T y z.2
  isSymmetricWeight : z.1.toStepSetup.IsSymmetricWeight
  nextCoupling_eq_shifted : z.1.nextCoupling = z.1.toStepSetup.shiftedCoupling T.lam
def initialStage (T : RenormalizationStepParameters.ParameterAssignment) (y β : ℝ) (K : WeightedResponses.ResponseParameters)
    (f : TorusLumps.LocalDensity) (Λ : TorusLumps.LabelSpace)
    (Dq : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) →
      Finset (TorusFields.TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusFields.TorusSite n → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) →
      (Y → Λ.Ω) → ℝ) : StageWithResponse (T.stepParameters y) :=
  ⟨{ depth := 0, coupling := β, nextCoupling := couplingsAlongFlow (T.stepParameters y) β 1,
     functional := TorusLumps.wilsonWeight β, density := f, labels := Λ, labelWeight := Dq, clusterFactor := Φ,
     siteDensity := φ, anchorRadius := T.ρA, barrierFn := T.cutoff },
   { responseParams := K, coeff := 1, score := fun _ => 0, cold := wilsonColdResponse (T.stepParameters y).side,
     hull := wilsonHullResponse (T.stepParameters y).side Λ.Ω, siteRemainder := fun _ _ _ => 0,
     totalRemainder := fun _ _ _ => 0 }⟩
structure IsInitialStage (T : RenormalizationStepParameters.ParameterAssignment) (y β : ℝ) (z : StageWithResponse (T.stepParameters y)) : Prop where
  isWilson : ∃ (K : WeightedResponses.ResponseParameters) (f : TorusLumps.LocalDensity) (Λ : TorusLumps.LabelSpace)
    (Dq : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) → ℝ)
    (Φ : (n : ℕ) → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) → (Y → Λ.Ω) →
      Finset (TorusFields.TorusSite n) → ℝ)
    (φ : (n : ℕ) → TorusFields.TorusSite n → TorusFields.TorusField n → (Y : Finset (TorusFields.TorusSite n)) →
      (Y → Λ.Ω) → ℝ),
    z = initialStage T y β K f Λ Dq Φ φ
  anchorRadius_eq : z.1.anchorRadius = T.ρA
  barrierFn_eq : z.1.barrierFn = T.cutoff
  depth_eq : z.1.depth = 0
  coupling_eq : z.1.coupling = β
  functional_eq : z.1.functional = TorusLumps.wilsonWeight β
  nextCoupling_eq : z.1.nextCoupling = couplingsAlongFlow (T.stepParameters y) β 1
  score_eq : ∀ w, z.2.score w = 0
  coeff_eq : z.2.coeff = 1
abbrev flowStages (T : RenormalizationStepParameters.ParameterAssignment) (y β : ℝ)
    (hL : ∀ c : WeightedResponses.ChainStage (T.stepParameters y), ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup)
    (z₀ : StageWithResponse (T.stepParameters y)) : ℕ → StageWithResponse (T.stepParameters y) :=
  stagesFrom hL T.lam (couplingsAlongFlow (T.stepParameters y) β) z₀
def StageEstimate (T : RenormalizationStepParameters.ParameterAssignment) (K : WeightedResponses.ResponseParameters)
    (C y β : ℝ) (t : ℕ) (z : StageWithResponse (T.stepParameters y)) : Prop :=
  StageOnFlow T K y β t z ∧ |z.2.coeff - 1| ≤ C * couplingsAlongFlow (T.stepParameters y) β t ^ (-(1 / 2) : ℝ)
def StagesOnFlowUpTo (T : RenormalizationStepParameters.ParameterAssignment) (K : WeightedResponses.ResponseParameters) (y β : ℝ)
    (hL : ∀ c : WeightedResponses.ChainStage (T.stepParameters y), ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup)
    (z₀ : StageWithResponse (T.stepParameters y)) (s : ℕ) : Prop :=
  ∀ t ≤ s, StageOnFlow T K y β t (flowStages T y β hL z₀ t)

open MeasureTheory BlockAverages TorusFields StepGas
-- One Step
section
variable {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n]
def supportResponseTotal (f : PlaquetteWeight (fineSide R.params.side R.depth n)) (W : TorusField n)
    (Y : Finset (TorusSite n)) (ω : Y → R.labels.Ω) : ℝ :=
  ∑ y ∈ weightSupportSites R.params.side R.depth n f, centeredHullResponse A.cold A.hull n y W Y ω f
def stepMeanShift (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : ℝ :=
  caseMean R ∅ (trivialField n) (emptyCoarseState R) (supportResponseSum A (trivialField n) f)
def centeredStepScore (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (W : TorusField (n * R.params.side)) (b : StepCosts.BaseChoice R.params.side n) : ℝ :=
  R.params.coupling / 2 * A.coeff * (∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
      blockMean R.params.side (R.depth + 1) n Y f * blockBondScores W V b Y) - stepMeanShift A f
theorem centeredSupportResponse_eq_total_add_stepScore (V : TorusField n)
    (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (W : TorusField (n * R.params.side))
    (Yt : Finset (TorusSite (n * R.params.side))) (ω : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side)))
    (b : StepCosts.BaseChoice R.params.side n) : centeredSupportResponse A V f W Yt ω bad b =
    supportResponseTotal A f W Yt ω + centeredStepScore A V f W b := add_sub_assoc _ _ _
end

theorem scoreProductMajorant_mono {a b : ℕ} (h : a ≤ b) (x : ℝ) : Real.exp ((a : ℝ) * Real.exp x) ≤ Real.exp
    ((b : ℝ) * Real.exp x) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Real.exp_pos _).le)
def ScoreProductEstimate (ch : ℝ) {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
    (A : ResponseSetup R) (G : GasGround R n) {ι : Type} (I J : Finset ι)
    (B : ι → Finset (TorusSite (n * R.params.side))) : Prop :=
  CaseIntegrable R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ J, meanSiteScore A.score (B i) Yt ωt) ∧
    caseMean R G.cut G.coarse G.state (fun _ Yt ωt _ _ => ∏ i ∈ J, meanSiteScore A.score (B i) Yt ωt) ≤
      Real.exp ((I.card : ℝ) * Real.exp (-(7 * ch * R.coupling))) *
        ∏ i ∈ I, meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score)
          (open Classical in (B i).image (parentBlock R.params.side)) G.state.1 G.state.2
theorem scoreProductEstimate_of_subsets {ch : ℝ} {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
    {A : ResponseSetup R} {G : GasGround R n} {ι : Type} {I J : Finset ι}
    {B : ι → Finset (TorusSite (n * R.params.side))} (hJI : J ⊆ I)
    (hM : ∀ K, (∀ i ∈ K, (B i).Nonempty) → ScoreProductEstimate ch A G K K B)
    (hC : ∀ w, 0 ≤ coarseLabelScore (L := R.params.side) A.responseParams.s₁ A.score w) : ScoreProductEstimate ch A G I J B := by
  let J' := J.filter fun i => (B i).Nonempty
  have hsub : J' ⊆ I := (Finset.filter_subset _ _).trans hJI
  have hprod (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) :
      ∏ i ∈ J', meanSiteScore A.score (B i) Yt ωt = ∏ i ∈ J, meanSiteScore A.score (B i) Yt ωt := by
    refine Finset.prod_subset (Finset.filter_subset _ _) fun i hi hn => ?_
    simp [meanSiteScore, Finset.not_nonempty_iff_eq_empty.1 (fun hne => hn (Finset.mem_filter.mpr ⟨hi, hne⟩))]
  have h := hM J' (fun _ hi => (Finset.mem_filter.mp hi).2); unfold ScoreProductEstimate at h ⊢
  simp_rw [hprod] at h
  have hx (i) : 1 ≤ meanSiteScore (coarseLabelScore A.responseParams.s₁ A.score)
    ((B i).image (parentBlock R.params.side)) G.state.1 G.state.2 := one_le_meanSiteScore_of_nonneg hC _ _ _
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul (scoreProductMajorant_mono (Finset.card_le_card hsub) (-(7 * ch * R.coupling)))
    (Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun i _ => zero_le_one.trans (hx i)) (fun i _ _ => hx i))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (hx i)) (Real.exp_pos _).le
end YangMills.Construction.ResponseInTheExpansion
end
