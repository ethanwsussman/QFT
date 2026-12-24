import YangMills.Polymers.Contours.GroundsAndGas
import YangMills.Polymers.Observables.ExpansionOfTheResponse
import YangMills.Polymers.Observables.ScoresOfABond
import YangMills.Polymers.Contours.StepAtFixedParameters
noncomputable section
open MeasureTheory

namespace YangMills.Construction.WeightedResponses
variable {n : ℕ}
structure ResponseSetup (R : StepSettings.StepSetup) where
  responseParams : ResponseParameters
  coeff : ℝ
  score : R.labels.Ω → ℝ
  cold : ColdResponse R.params.side R.depth
  hull : HullResponse R.params.side R.depth R.labels.Ω
  siteRemainder : TorusLumps.LocalDensity
  totalRemainder : TorusLumps.LocalDensity
abbrev CaseFunction (R : StepSettings.StepSetup) (n : ℕ) : Type :=
  (W : TorusFields.TorusField (n * R.params.side)) → (Yt : Finset (TorusFields.TorusSite (n * R.params.side))) →
    (Yt → R.labels.Ω) → Finset (TorusFields.TorusBond (n * R.params.side)) → StepCosts.BaseChoice R.params.side n → ℝ
section Mean
variable (R : StepSettings.StepSetup) [NeZero n]
def caseTerm (C : Finset (TorusFields.TorusSite n)) (V : TorusFields.TorusField n) (q : StepSettings.CoarseState R n)
    (F : CaseFunction R n) (bad : Finset (TorusFields.TorusBond (n * R.params.side)))
    (Yt : Finset (TorusFields.TorusSite (n * R.params.side))) (b : StepCosts.BaseChoice R.params.side n)
    (W : TorusFields.TorusField (n * R.params.side)) (ν : q.unlabelled Yt → R.labels.Ω) : ℝ :=
  open Classical in
  if TorusLumps.IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt ∧
      StepSettings.coarseStateOf R C (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b = q then
    F (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b *
      StepSettings.stepWeight R C V (q.fieldWithStoredLinks W) Yt (q.fillLabels Yt ν) bad b
  else 0
def caseIntegral (C : Finset (TorusFields.TorusSite n)) (V : TorusFields.TorusField n)
    (q : StepSettings.CoarseState R n) (F : CaseFunction R n) : ℝ :=
  ∑ bad ∈ (StepSettings.markedBonds R C).powerset, ∑ Yt : Finset (TorusFields.TorusSite (n * R.params.side)),
    ∑ b : StepCosts.BaseChoice R.params.side n, ∫ W, ∫ ν : q.unlabelled Yt → R.labels.Ω, caseTerm R C V q F bad Yt b W ν
      ∂(Measure.pi fun _ => R.labels.μ) ∂(TorusFields.fieldHaar (n * R.params.side))
def caseMean (C : Finset (TorusFields.TorusSite n)) (V : TorusFields.TorusField n) (q : StepSettings.CoarseState R n)
    (F : CaseFunction R n) : ℝ := caseIntegral R C V q F / StepSettings.coarseStateWeight R C V q
def CaseIntegrable (C : Finset (TorusFields.TorusSite n)) (V : TorusFields.TorusField n)
    (q : StepSettings.CoarseState R n) (F : CaseFunction R n) : Prop :=
  ∀ bad ∈ (StepSettings.markedBonds R C).powerset, ∀ (Yt : Finset (TorusFields.TorusSite (n * R.params.side)))
    (b : StepCosts.BaseChoice R.params.side n),
    Integrable (fun p : TorusFields.TorusField (n * R.params.side) × (q.unlabelled Yt → R.labels.Ω) =>
        caseTerm R C V q F bad Yt b p.1 p.2)
      ((TorusFields.fieldHaar (n * R.params.side)).prod (Measure.pi fun _ => R.labels.μ))
end Mean
section Response
variable {R : StepSettings.StepSetup} (A : ResponseSetup R) [NeZero n]
def blockBondScores (W : TorusFields.TorusField (n * R.params.side)) (V : TorusFields.TorusField n)
    (b : StepCosts.BaseChoice R.params.side n) (Y : TorusFields.TorusSite n) : ℝ :=
  ∑ i : Fin 4, (bondScore R.params R.coupling W V b (Y, i) +
    bondScore R.params R.coupling W V b (Y - TorusFields.unitStep n i, i))
def caseResponse (V : TorusFields.TorusField n) (Y : TorusFields.TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : CaseFunction R n := fun W Yt ωt _ b =>
    ∑ y ∈ TorusLumps.sitesInBlocks R.params.side {Y}, A.hull (n * R.params.side) y W Yt ωt h +
    R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h * blockBondScores W V b Y
end Response
def ResponseSetup.coldStep {R : StepSettings.StepSetup} (A : ResponseSetup R) : ColdResponse R.params.side
    (R.depth + 1) := fun n _ Y V h => caseMean R ∅ V (StepGas.emptyCoarseState R) (caseResponse A V Y h)
def ResponseSetup.hullStep {R : StepSettings.StepSetup} (A : ResponseSetup R) :
    HullResponse R.params.side (R.depth + 1) (TorusLumps.CoarseLabel R.labels.Ω R.params.side) :=
  fun n _ Y V Y' ω' h => caseMean R (StepSettings.hotCoreSites R V) V ⟨Y', ω'⟩ (caseResponse A V Y h)
def coarseLabelScore {Ω : Type} {L : ℕ} (s₁ : ℝ) (s : Ω → ℝ) : TorusLumps.CoarseLabel Ω L → ℝ
  | Sum.inl _ => s₁
  | Sum.inr st => s₁ + ∑ o : TorusLumps.BlockOffset L, Sum.elim (fun _ => 0) s (st.siteLabel o)
section CaseCalculus
open StepSettings StepCosts TorusFields TorusLumps
variable {R : StepSetup} [NeZero n] {C : Finset (TorusSite n)} {V : TorusField n} {q : CoarseState R n}
theorem caseIntegrable_add {F G : CaseFunction R n} (hF : CaseIntegrable R C V q F) (hG : CaseIntegrable R C V q G) :
    CaseIntegrable R C V q (fun a c d e g => F a c d e g + G a c d e g) := fun bad hbad Yt b => by
  refine ((hF bad hbad Yt b).add (hG bad hbad Yt b)).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply, caseTerm, add_mul, ite_add_ite, add_zero]
theorem caseIntegrable_const_mul (k : ℝ) {F : CaseFunction R n} (hF : CaseIntegrable R C V q F) :
    CaseIntegrable R C V q (fun a c d e g => k * F a c d e g) := fun bad hbad Yt b => by
  refine ((hF bad hbad Yt b).const_mul k).congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [caseTerm, mul_assoc, mul_ite_zero]
theorem caseIntegral_eq_sum_integral {F : CaseFunction R n} (hF : CaseIntegrable R C V q F) :
    caseIntegral R C V q F = ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
      ∑ b : BaseChoice R.params.side n, ∫ p, caseTerm R C V q F bad Yt b p.1 p.2 ∂((fieldHaar (n * R.params.side)).prod
        (Measure.pi fun _ => R.labels.μ)) := by
  refine Finset.sum_congr rfl fun bad hbad => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  exact (integral_prod _ (hF bad hbad Yt b)).symm
open Filter Topology in
theorem tendsto_caseMean_of_dominated {G : ℕ → CaseFunction R n} {F : CaseFunction R n}
    (hF : CaseIntegrable R C V q F) (hG : ∀ k, CaseIntegrable R C V q (G k))
    (hbound : ∀ k W Y ω bad b, |G k W Y ω bad b| ≤ |F W Y ω bad b|)
    (hlim : ∀ W Y ω bad b, Tendsto (fun k => G k W Y ω bad b) atTop (𝓝 (F W Y ω bad b))) :
    Tendsto (fun k => caseMean R C V q (G k)) atTop (𝓝 (caseMean R C V q F)) := by
  unfold caseMean
  have hk (k : ℕ) : caseIntegral R C V q (G k) = _ := caseIntegral_eq_sum_integral (hG k)
  simp only [hk, caseIntegral_eq_sum_integral hF]; refine Tendsto.div_const ?_ _
  refine tendsto_finsetSum _ fun bad hb => tendsto_finsetSum _ fun Y _ => tendsto_finsetSum _ fun b _ => ?_
  refine tendsto_integral_of_dominated_convergence (fun p => |caseTerm R C V q F bad Y b p.1 p.2|)
    (fun k => (hG k bad hb Y b).aestronglyMeasurable) (hF bad hb Y b).abs
    (fun k => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · unfold caseTerm; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound k _ _ _ _ _) (abs_nonneg _)
    · simp
  · unfold caseTerm; split_ifs
    · exact (hlim _ _ _ _ _).mul_const _
    · exact tendsto_const_nhds

theorem caseMean_add_fn {F G : CaseFunction R n} (hF : CaseIntegrable R C V q F) (hG : CaseIntegrable R C V q G) :
    caseMean R C V q (fun a c d e g => F a c d e g + G a c d e g) = caseMean R C V q F + caseMean R C V q G := by
  unfold caseMean; rw [← add_div]; congr 1
  rw [ caseIntegral_eq_sum_integral (caseIntegrable_add hF hG), caseIntegral_eq_sum_integral hF,
    caseIntegral_eq_sum_integral hG]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bad hbad => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← integral_add (hF bad hbad Yt b) (hG bad hbad Yt b)]
  simp only [caseTerm, add_mul, ite_add_ite, add_zero]
theorem caseMean_const_mul_fn (k : ℝ) {F : CaseFunction R n} (hF : CaseIntegrable R C V q F) :
    caseMean R C V q (fun a c d e g => k * F a c d e g) = k * caseMean R C V q F := by
  simp only [caseMean, caseIntegral, caseTerm, mul_assoc, ← mul_ite_zero, integral_const_mul,
    ← Finset.mul_sum, mul_div_assoc]
end CaseCalculus
end YangMills.Construction.WeightedResponses

namespace YangMills.Construction.WeightedResponses
variable {R : StepSettings.StepSetup} {n : ℕ} [NeZero n]
def chartDensity (s : StepSettings.ChartSetting R n) (η : StepSettings.FreeCoords s.free) : ℝ :=
  s.cutoffProduct η * Real.exp (-s.potential η)
def chartResponse (A : ResponseSetup R) (s : StepSettings.ChartSetting R n) (y : TorusFields.TorusSite (n * R.params.side))
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) : ℝ :=
  StepSettings.weightedMean (chartDensity s) fun η =>
    centeredHullResponse A.cold A.hull (n * R.params.side) y (s.field η) s.support s.labelling h
def chartBondScore (s : StepSettings.ChartSetting R n) (c : TorusFields.TorusBond n) : ℝ :=
  StepSettings.weightedMean (chartDensity s) fun η => bondScore R.params R.coupling (s.field η) s.coarse s.bases c
def chartSiteScore (A : ResponseSetup R) (s : StepSettings.ChartSetting R n) (y : TorusFields.TorusSite (n * R.params.side)) :
    ℝ := siteScore A.score s.support s.labelling y
def recordedSiteScore (A : ResponseSetup R) (G : StepGas.GasGround R n) (y : TorusFields.TorusSite (n * R.params.side)) : ℝ :=
  siteScore A.score G.recordedSites G.recordedLabel y
def spinScore (A : ResponseSetup R) {G : StepGas.GasGround R n} (i : G.GasSpin) : G.SpinValue i → ℝ
  | Sum.inl _ => 0
  | Sum.inr v => ∑ z : i.1.2, A.score (v.1.2.1 z)
def configSetting (G : StepGas.GasGround R n) (σ : G.Config) : StepSettings.ChartSetting R n := G.settingOf (G.familyOf σ)
def gasResponseShift (A : ResponseSetup R) (G : StepGas.GasGround R n) (y : TorusFields.TorusSite (n * R.params.side))
    (h : PlaquetteWeight (fineSide R.params.side R.depth (n * R.params.side))) : ℝ :=
  G.expectation ∅ (fun σ => chartResponse A (configSetting G σ) y h) - chartResponse A G.groundSetting y h
def gasBondScoreShift (G : StepGas.GasGround R n) (c : TorusFields.TorusBond n) : ℝ :=
  G.expectation ∅ (fun σ => chartBondScore (configSetting G σ) c) - chartBondScore G.groundSetting c
omit [NeZero n] in
def IsBondAtOrigin (c : (Fin 4 → ℤ) × Fin 4) : Prop := c.1 = 0 ∨ c.1 = -Pi.single c.2 1
end YangMills.Construction.WeightedResponses
