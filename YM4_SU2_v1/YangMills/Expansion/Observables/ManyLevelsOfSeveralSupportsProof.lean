import YangMills.Expansion.Observables.WilsonWeightHasTheExpansionOfTheResponseProof
import YangMills.Expansion.FreeEnergy.MeansOverTheCases
namespace YangMills.Construction.ResponseInTheExpansion.StateMass
open MeasureTheory
open StepSettings TorusLumps TorusFields RenormalizationStepParameters WeightedResponses StepFloors StepCosts ClusterExpansionOfAStep
theorem eventually_wellPosed {T : ParameterAssignment}
    (hT : T.Admissible) : ∃ z : ℝ, ∀ {y : ℝ}, z ≤ y → ∀ {R : StepSetup}, R.OnParameters T y →
      |R.nextCoupling - R.coupling| ≤ 2 * T.B → R.IsSymmetricWeight → R.IsWellPosed := by
  have hC : (0 : ℝ) < 2 ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17 := by positivity
  obtain ⟨z, hF⟩ := StepFloors.eventuallyAbove T hT _ 1 hC one_pos
  refine ⟨max (max T.floorMin 1) z, fun {y} hy {R} hon hmove hsym => ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (max_le_iff.mp hy).imp max_le_iff.mp id
  exact ImageDensities.wellPosed_of_floor hT h₁ h₂ hon hmove hsym (hF _ (h₃.trans hon.le_coupling))
end YangMills.Construction.ResponseInTheExpansion.StateMass

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory
open WeightedResponses StepSettings RenormalizationStepParameters StepGas TorusLumps TorusFields StepFloors BlockAverages
  ColdStepAtMirrorFrames
theorem stepResponseIsometryInvariant_holds (hC : responseEqCaseIntegralStatement)
    (hI : blockResponseIntegralIsometryInvariantStatement) (hS : coldFieldStateStatement)
    (hA : KernelImageIsDensity) : StepResponseIsometryInvariant := by
  unfold StepResponseIsometryInvariant AtEveryControlledStep
  refine ⟨fun _ => 1, fun _ => one_pos, fun T hT _ K => ?_⟩
  obtain ⟨yF, hWell⟩ := StateMass.eventually_wellPosed hT; refine ⟨yF, fun y hy R A _ hAt hL hsym => ?_⟩
  have hR := hWell hy hAt.onFamily hAt.abs_sub_le hsym; have hresp := hAt.admissible
  have hL1 : 1 ≤ R.params.side := Nat.one_le_iff_ne_zero.mpr (NeZero.ne R.params.side)
  obtain ⟨c2, c3⟩ := hC R A hL hR hresp
  refine ⟨fun n _ hn g y W W' hW => ?_, fun n _ hn g y W W' _ hW => ?_⟩
  · have hn₀ : R.params.n₀ ≤ n := (Nat.le_mul_of_pos_left _ (by omega)).trans hn.2
    simpa only [c2 n hn] using! hI R A hR hresp n hn₀ g y W W' hW
  · have hexp : HasExpansion R.params R.depth R.coupling R.functional := ⟨hR.functional_spec,
      R.density, hR.hasExpansions.1, R.labels, R.labelWeight, R.clusterFactor, R.siteDensity, hR.hasExpansions.2⟩
    have hker := hA R.params hR.admissible R.depth R.coupling R.functional hR.coupling_pos hR.range_ge_base hexp n hn
    have e (V : TorusField n) : coarseStateWeight R ∅ V (emptyCoarseState R) =
      kernelImage R.params R.coupling R.functional n V := (hS R hR n hn).1 V _
    show caseMean R ∅ W' (emptyCoarseState R) (caseResponse A W' (g.mapSite y) (constOneWeight _)) =
      caseMean R ∅ W (emptyCoarseState R) (caseResponse A W y (constOneWeight _))
    unfold caseMean; rw [c3 n hn, c3 n hn, e, e, hI R A hR hresp n hn g y W W' hW, hker.2.2.2.2 g W W' hW]
end YangMills.Construction.ResponseInTheExpansion
namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory Dobrushin StepSettings StepGas TorusFields CoreColumns
noncomputable section
variable {R : StepSetup} {n : ℕ} [NeZero n]
open Classical in
def spinLabelScore (s : R.labels.Ω → ℝ) (G : GasGround R n) (i : G.GasSpin) (y : TorusSite (n * R.params.side)) :
    G.SpinValue i → ℝ :=
  Sum.elim (fun _ => 0) fun w => if h : y ∈ i.1.2 then s (w.1.2.1 ⟨y, h⟩) else 0
end

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open WeightedResponses FreeEnergies TorusLumps StepCosts
theorem measurable_siteScore {Ω : Type} [MeasurableSpace Ω] {s : Ω → ℝ} (hs : Measurable s) {m : ℕ}
    (Y : Finset (TorusSite m)) (y : TorusSite m) : Measurable fun ω : Y → Ω => siteScore s Y ω y := by
  unfold siteScore; by_cases hy : y ∈ Y
  · simp only [hy, dite_true]; exact hs.comp (measurable_pi_apply _)
  · simp only [hy, dite_false]; exact measurable_const
theorem measurable_meanSiteScore {Ω : Type} [MeasurableSpace Ω] {s : Ω → ℝ} (hs : Measurable s) {m : ℕ}
    (B Y : Finset (TorusSite m)) : Measurable fun ω : Y → Ω => meanSiteScore s B Y ω := by
  unfold meanSiteScore
  exact measurable_const.add (measurable_const.mul (Finset.measurable_sum _ fun y _ => measurable_siteScore hs Y y))

def CenteredSupportResponseBoundsAt (R : StepSetup) (A : ResponseSetup R) : Prop :=
  ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)),
    weightNorm R.params.side R.depth f ≤ 1 → (upperSites f).Nonempty →
    (∀ (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
        (b : BaseChoice R.params.side n),
      Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) =>
        liveCaseFunction (centeredSupportResponse A V f) p.1 Yt p.2 bad b) ∧
    IsGaugeInvariantCase (liveCaseFunction (centeredSupportResponse A V f)) ∧
    ∀ (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
      (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n),
      IsLiveState R.params R.coupling R.labelWeight W Yt ωt → |centeredSupportResponse A V f W Yt ωt bad b| ≤
        4 * lowerSizeConst A f * meanSiteScore A.score (lowerSites f) Yt ωt
def centeredSupportResponseBounds : Prop := AtEveryControlledStep fun _ R A => CenteredSupportResponseBoundsAt R A

variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def spinScore (A : ResponseSetup R) (G : GasGround R n) (S : Finset (TorusSite (n * R.params.side)))
    (σ : G.Config) : ℝ :=
  1 + (S.card : ℝ)⁻¹ * ∑ y ∈ S, (recordedSiteScore A G y + ∑ i, spinLabelScore A.score G i y (σ i))
def GasSupportFarSpinBoundsAt (A : ResponseSetup R) (G : GasGround R n)
    (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : Prop :=
  (open Classical in Measurable fun σ : G.Config =>
    if G.pairConstraint.IsAdmissible σ then gasSupportMean A G f σ else 0) ∧
  (∀ σ, G.pairConstraint.IsAdmissible σ →
    |gasSupportMean A G f σ| ≤ 4 * lowerSizeConst A f * spinScore A G (lowerSites f) σ) ∧
  ∀ (σ σ' : G.Config) (i : G.GasSpin) (m : ℕ), G.pairConstraint.IsAdmissible σ → G.pairConstraint.IsAdmissible σ' →
    (∀ j, j ≠ i → σ j = σ' j) → (R.range : ℝ) / (4 * R.params.side) ≤ m →
    (∀ Y ∈ upperSites f, m + 2 ≤ setGap {Y} i.1.core) → |gasSupportMean A G f σ - gasSupportMean A G f σ'| ≤
      4 * lowerSizeConst A f * spinScore A G (lowerSites f) σ' * Real.exp (-(R.params.rt * m / 2 ^ 5))
end YangMills.Construction.ResponseInTheExpansion

noncomputable section
open MeasureTheory
namespace YangMills.Construction.GasResponse
theorem abs_expansion_sub_le {κ₁ κ₂ : Type} (As : Finset κ₁) (Ap : Finset κ₂) (a b t₁ : κ₁ → ℝ)
    (u v u' v' : κ₂ → Fin 4 → ℝ) (hh : κ₂ → ℝ) (cc vv t₂ : ℝ) (h1 : ∀ y ∈ As, |a y - b y| ≤ t₁ y)
    (h2 : ∀ Y ∈ Ap, ∀ i, |u Y i - v Y i| ≤ t₂ ∧ |u' Y i - v' Y i| ≤ t₂) (hhat : ∀ Y ∈ Ap, |hh Y| ≤ 1) :
    |(∑ y ∈ As, a y + cc * ∑ Y ∈ Ap, hh Y * ∑ i : Fin 4, (u Y i + u' Y i) - vv) -
        (∑ y ∈ As, b y + cc * ∑ Y ∈ Ap, hh Y * ∑ i : Fin 4, (v Y i + v' Y i) - vv)| ≤
      ∑ y ∈ As, t₁ y + |cc| * (Ap.card * (8 * t₂)) := by
  rw [sub_sub_sub_cancel_right, add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  · rw [abs_mul]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _Y ∈ Ap, 8 * t₂ := Finset.sum_le_sum fun Y hY => by
          rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
          refine (mul_le_of_le_one_left (abs_nonneg _) (hhat Y hY)).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          calc _ ≤ ∑ _i : Fin 4, (2 * t₂) := Finset.sum_le_sum fun i _ => by
                rw [add_sub_add_comm, two_mul]
                exact (abs_add_le _ _).trans (add_le_add (h2 Y hY i).1 (h2 Y hY i).2)
            _ = _ := by simp; ring
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
end YangMills.Construction.GasResponse
end

namespace YangMills.Construction.ResponseInTheExpansion
open MeasureTheory Dobrushin WeightedResponses StepGas StepSettings RenormalizationStepParameters
open TorusFields TorusLumps CoreColumns BlockAverages FreeEnergies
open scoped Classical
noncomputable section
def HoldsAtEveryStepWithConstant (P : ℝ → ParameterAssignment → ∀ R : StepSetup, ResponseSetup R → Prop) :
    Prop := AtSmallStepRate fun T => ∀ K : ResponseParameters, ∃ y₀ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y →
    ∀ (R : StepSetup) (A : ResponseSetup R), A.responseParams = K → ControlledStep T y A → P C T R A
variable {R : StepSetup} {n : ℕ} [NeZero n]
structure SeparatedWeights {ι : Type} (I : Finset ι) (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (D : ℕ) : Prop where
  weightNorm_le : ∀ i ∈ I, weightNorm R.params.side R.depth (f i) ≤ 1
  nonempty : ∀ i ∈ I, (upperSites (f i)).Nonempty
  range_le : 2 ^ 10 * R.range ≤ D
  eight_lt : 8 < D
  separated : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Y ∈ thickening 2 (upperSites (f i)),
    ∀ Y' ∈ thickening 2 (upperSites (f j)), D ≤ supDist Y Y'
-- Sites
theorem lowerSites_nonempty {f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)}
    (h : (upperSites f).Nonempty) : (lowerSites f).Nonempty := by
  rw [← parentBlocks_lowerSites] at h; exact (Finset.image_nonempty.mp h)
theorem lowerSites_disjoint {ι : Type} {I : Finset ι} {f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)}
    {D : ℕ} (h : SeparatedWeights I f D) :
    ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (lowerSites (f i)) (lowerSites (f j)) := by
  refine @fun i hi j hj hij => Finset.disjoint_left.mpr fun y hy hy' => ?_
  have mem (a : ι) (ha : y ∈ lowerSites (f a)) : parentBlock R.params.side y ∈ thickening 2 (upperSites (f a)) := by
    rw [← parentBlocks_lowerSites]; exact TorusLumps.subset_thickening_self _ 2 (Finset.mem_image_of_mem _ ha)
  have hsep := h.separated i hi j hj hij _ (mem i hy) _ (mem j hy')
  rw [supDist_self] at hsep; exact (lt_trans (by decide : 0 < 8) h.eight_lt).not_ge hsep
def totalLowerSites {ι : Type} (I : Finset ι) (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : ℝ :=
  ∑ i ∈ I, ((lowerSites (f i)).card : ℝ)
def lowerMajorant (A : ResponseSetup R) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω) : ℝ :=
  4 * lowerSizeConst A f * meanSiteScore A.score (lowerSites f) Yt ωt
def decayFromSet (G : GasGround R n) (Q : Finset (TorusSite n)) (i : G.GasSpin) : ℝ :=
  (i.1.core.card : ℝ) * Real.exp (-(R.params.rt / 2 ^ 6 * (setGap Q i.1.core : ℝ)))
def nearBlockCost (R : StepSetup) : ℝ := Real.exp (R.params.rt / 2 ^ 6 * (10 * (R.range : ℝ) / R.params.side + 8))
end

def separatedProductInChartStatement : Prop :=
  HoldsAtEveryStepWithConstant fun C _ R A => ∀ (n : ℕ) [NeZero n] (s : ChartSetting R n), R.params.n₀ ≤ n → s.IsAdmissible →
    ∀ (bad : Finset (TorusBond (n * R.params.side))) (ι : Type) (I : Finset ι)
      (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (D : ℕ),
      I.Nonempty → SeparatedWeights I f D →
      |settingMean s bad (fun W Yt ωt bad b => ∏ i ∈ I, liveCaseFunction (centeredSupportResponse A s.coarse (f i)) W Yt ωt bad b) -
          ∏ i ∈ I, settingMean s bad (liveCaseFunction (centeredSupportResponse A s.coarse (f i)))| ≤
        C * I.card * totalLowerSites I f * Real.exp (-(R.params.rt * D / 2 ^ 4)) *
          ∏ i ∈ I, lowerMajorant A (f i) s.support s.labelling

def severalSupportsStepDecorrelation : Prop :=
  AtSmallStepRate fun T => ∀ K : ResponseParameters, ∃ y₀ : ℝ, ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y →
    ∀ (R : StepSetup) (A : ResponseSetup R), A.responseParams = K → ControlledStep T y A →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
    ∀ (ι : Type) (I : Finset ι) (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (D : ℕ),
      I.card ≤ p → (∀ i ∈ I, weightNorm R.params.side R.depth (f i) ≤ 1) → 2 ^ 10 * R.range ≤ D → 8 < D →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ Y ∈ thickening 2 (upperSites (f i)),
        ∀ Y' ∈ thickening 2 (upperSites (f j)), D ≤ supDist Y Y') →
      CaseIntegrable R G.cut G.coarse G.state
        (fun W Yt ωt bad b => ∏ i ∈ I, centeredSupportResponse A G.coarse (f i) W Yt ωt bad b) ∧
      |caseMean R G.cut G.coarse G.state
          (fun W Yt ωt bad b => ∏ i ∈ I, centeredSupportResponse A G.coarse (f i) W Yt ωt bad b) -
          ∏ i ∈ I, caseMean R G.cut G.coarse G.state (centeredSupportResponse A G.coarse (f i))| ≤
        (C * (totalLowerSites I f) ^ 2 * Real.exp (-(R.params.rt * D / 2 ^ 7)) *
          ∏ i ∈ I, (4 * (K.C₀ * ((lowerSites (f i)).card : ℝ)))) *
          ∏ i ∈ I, meanSiteScore (coarseLabelScore K.s₁ A.score) (upperSites (f i)) G.state.1 G.state.2

def GasSupportMeansDecorrelate : Prop :=
  AtSmallStepRate fun T =>
    ∀ K : ResponseParameters, ∃ y₀ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y →
    ∀ (R : StepSetup) (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
    ∀ (ι : Type) (I : Finset ι) (A : ResponseSetup R)
      (f : ι → PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (D : ℕ), I.Nonempty →
      A.responseParams = K → ControlledStep T y A → SeparatedWeights I f D →
      Integrable (fun σ => ∏ i ∈ I, gasSupportMean A G (f i) σ) (G.gibbsLaw ∅) ∧
      |G.expectation ∅ (fun σ => ∏ i ∈ I, gasSupportMean A G (f i) σ) -
          ∏ i ∈ I, G.expectation ∅ (gasSupportMean A G (f i))| ≤
        C * (I.card : ℝ) ^ 2 * Real.exp (2 * I.card) * totalLowerSites I f * Real.exp (-(R.params.rt * D / 2 ^ 7)) *
          (∏ i ∈ I, (4 * (K.C₀ * ((lowerSites (f i)).card : ℝ)))) *
          ∏ i ∈ I, meanSiteScore (coarseLabelScore K.s₁ A.score) (upperSites (f i)) G.state.1 G.state.2

namespace GasInfluence
variable {R : StepSetup} {n : ℕ} [NeZero n] {G : GasGround R n}
private theorem le_gap_add_diam_add_gap {S Q : Finset (TorusSite n)} (hS : S.Nonempty) (hQ : Q.Nonempty) {D : ℕ}
    (hD : ∀ Y ∈ S, ∀ Y' ∈ Q, D ≤ supDist Y Y') (i : G.GasSpin) :
    D ≤ setGap S i.1.core + siteDiameter i.1.core + setGap Q i.1.core := by
  obtain ⟨y, hy, a, ha, e₁⟩ := CoreColumns.setGap_attained hS (core_nonempty_of_gasSpin G i)
  obtain ⟨Y', hY', a', ha', e₂⟩ := CoreColumns.setGap_attained hQ (core_nonempty_of_gasSpin G i)
  have h1 := hD y hy Y' hY'; have h2 := supDist_triangle y a Y'
  have h3 := supDist_triangle a a' Y'
  have h4 := CoreColumns.supDist_le_siteDiameter ha ha'
  rw [supDist_comm a' Y'] at h3; omega

/-- The product of the two distance weights pays for both near-block factors
and leaves one eighth of the distance for summation around the source. -/
theorem sum_le_source (hgas : GasSumNearBlockBound) {c : ℝ} (hfit : R.params.Admissible) (hc : 0 < c)
    (hcf : R.params.RangeFloor c) (hy : R.params.y₁ ≤ R.coupling) {Y : TorusSite n} {Q : Finset (TorusSite n)}
    {D : ℕ} (hQ : Q.Nonempty) (hDr : 2 ^ 10 * R.range ≤ D) (hD : ∀ y ∈ Q, D ≤ supDist Y y) :
    nearBlockCost R ^ 2 * (∑ i : G.GasSpin, decayFromSet G {Y} i * (G.spinActivity c i * decayFromSet G Q i)) ≤
    Real.exp (-(3 * (R.params.rt * D / 2 ^ 8))) * (2 / (1 - Real.exp (-(R.params.rt / 2 ^ 9 / 4)))) ^ 4 := by
  have hrt := hfit.rt_pos
  have hx := zero_lt_one.trans_le (hfit.y₁_ge.trans hy)
  have hL : (1 : ℝ) ≤ R.params.side := by exact_mod_cast NeZero.pos R.params.side
  have hr : (1 : ℝ) ≤ R.range := hL.trans (by exact_mod_cast (hcf _ hy).1)
  have hcost : 2 * (10 * (R.range : ℝ) / R.params.side + 8) ≤ D / (8 : ℝ) := by
    have hd : (2 : ℝ) ^ 10 * R.range ≤ D := by exact_mod_cast hDr
    linarith only [hd, hr, div_le_self (show 0 ≤ 10 * (R.range : ℝ) by positivity) hL]
  rw [Finset.mul_sum]
  refine (hgas R n G c (R.params.rt / 2 ^ 9)
    (Real.exp (-(3 * (R.params.rt * D / 2 ^ 8)))) Y Finset.univ _ hfit hc hcf hy
    (by positivity) (by positivity) (@fun i _ => ?_)).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (by positivity))
  let g : ℝ := setGap {Y} i.1.core; let l : ℝ := setGap Q i.1.core
  let m : ℝ := i.1.coreDiam; let N : ℝ := i.1.core.card
  let r := R.params.rt / 2 ^ 6
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast (core_nonempty_of_gasSpin G i).card_pos
  have hz : 0 ≤ G.spinActivity c i := (Real.exp_pos _).le
  have hd := le_gap_add_diam_add_gap (G := G) (Finset.singleton_nonempty Y) hQ (D := D) (by simpa using hD) i
  have hd' : (D : ℝ) ≤ g + m + l := by dsimp [g, l, m]; exact_mod_cast hd
  have hexp : nearBlockCost R ^ 2 * Real.exp (-(r * g)) * Real.exp (-(r * l)) ≤ Real.exp
    (-(3 * (R.params.rt * D / 2 ^ 8))) * Real.exp (2 * R.params.rt * m) * Real.exp (-(R.params.rt / 2 ^ 9 * g)) := by
    rw [nearBlockCost, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr; dsimp only [r]
    nlinarith only [mul_le_mul_of_nonneg_left hcost hrt.le, mul_le_mul_of_nonneg_left hd' hrt.le,
      mul_nonneg hrt.le (show 0 ≤ l from Nat.cast_nonneg _),
      mul_nonneg hrt.le (show 0 ≤ m from Nat.cast_nonneg _)]
  have hN4 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by decide)
  have hN0 := zero_le_one.trans hN; have hbr : 0 ≤ nearBlockCost R := (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (mul_le_mul hN4 hexp (by positivity) (by positivity)) hz
  dsimp only [N, m, g, l, r] at h; unfold decayFromSet
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> ring
end GasInfluence

end YangMills.Construction.ResponseInTheExpansion
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory
namespace YangMills.Construction.ResponseInTheExpansion.MultiScaleMoments
open StepSettings TorusLumps TorusFields StepGas WeightedResponses RenormalizationStepParameters StepCosts BlockAverages
open scoped Classical
section
variable {R : StepSetup} {n : ℕ} [NeZero n] {C : Finset (TorusSite n)} {V : TorusField n} {q : CoarseState R n}
-- Calculus
theorem cases_sum {κ : Type} (S : Finset κ) {F : κ → CaseFunction R n} (hF : ∀ k ∈ S, CaseIntegrable R C V q (F k)) :
    CaseIntegrable R C V q (fun a c d e g => ∑ k ∈ S, F k a c d e g) ∧
    caseMean R C V q (fun a c d e g => ∑ k ∈ S, F k a c d e g) = ∑ k ∈ S, caseMean R C V q (F k) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨caseIntegrable_zero, caseMean_zero_fn⟩
  | insert k S hk ih =>
    obtain ⟨hi, hm⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have h := hF k (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hk]; exact ⟨caseIntegrable_add h hi, by rw [caseMean_add_fn h hi, hm]⟩
end
section Sites
variable {L : ℕ} [NeZero L]
theorem weightLipschitz_mono (hL : 1 ≤ L) (t : ℕ) {m : ℕ} [NeZero m] (h : PlaquetteWeight m) :
    weightLipschitz L t h ≤ weightLipschitz L (t + 1) h := WeightedResponses.weightLipschitz_le_succ hL t h
end Sites
section Facts
variable {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n]
theorem _root_.YangMills.SharedProofs.one_le_meanSiteScore {Ω : Type} {s : Ω → ℝ} (hs : ∀ w, 0 ≤ s w) (B Y : Finset (TorusSite n))
    (ω : Y → Ω) : 1 ≤ meanSiteScore s B Y ω :=
  _root_.YangMills.Construction.ResponseInTheExpansion.one_le_meanSiteScore_of_nonneg hs B Y ω
private noncomputable def weightedScoreTerm (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) : ℝ :=
  R.params.coupling / 2 * A.coeff * (∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
    blockMean R.params.side (R.depth + 1) n Y f * blockBondScores W V b Y)
theorem abs_weightedScoreTerm_le (hS : BondScoreProperties) (hW : WeightsCloseToBlockMeans)
    (hf : R.params.Admissible) (hal : |A.coeff| ≤ 2) (V : TorusField n)
    (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) (hs : weightSup f ≤ 1)
    (W : TorusField (n * R.params.side)) (b : BaseChoice R.params.side n) :
    |weightedScoreTerm A V f W b| ≤ 16 * R.params.coupling * ((FreeEnergies.lowerSites f).card : ℝ) := by
  have hcard := (Nat.cast_le (α := ℝ)).mpr (FreeEnergies.card_upperSites_le (R := R) f)
  refine le_trans (b := 16 * R.params.coupling * ((weightSupportSites R.params.side (R.depth + 1) n f).card : ℝ)) ?_
    (mul_le_mul_of_nonneg_left hcard (by linarith [hf.a_ge]))
  unfold weightedScoreTerm; have ha : 0 < R.params.coupling := by linarith [hf.a_ge]
  have hterm (Y) : |blockMean R.params.side (R.depth + 1) n Y f * blockBondScores W V b Y| ≤ 16 := by
    rw [abs_mul]; have h1 := ((hW R.params.side hf.L_odd (R.depth + 1) n Y).1 f).trans hs
    have h2 := hS.abs_incidentBondScores_le hf R.coupling W V b Y
    exact le_of_le_of_eq (b := 1 * 16) (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (by norm_num)
  have hsum : |∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f,
      blockMean R.params.side (R.depth + 1) n Y f * blockBondScores W V b Y| ≤
      ((weightSupportSites R.params.side (R.depth + 1) n f).card : ℝ) * 16 := by
    rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun Y _ => hterm Y)
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < R.params.coupling / 2)]
  calc R.params.coupling / 2 * |A.coeff| * _ ≤ R.params.coupling / 2 * 2 *
        (((weightSupportSites R.params.side (R.depth + 1) n f).card : ℝ) * 16) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hal (by positivity)) hsum (abs_nonneg _) (by positivity)
    _ = _ := by ring
theorem _root_.YangMills.SharedProofs.abs_supportResponseTotal_le (hI : A.HasControl) (hC : 1 ≤ A.responseParams.C₀) {m : ℕ} [NeZero m]
    (hb : IsBlockTorusSide R.params m) (f : PlaquetteWeight (fineSide R.params.side R.depth m))
    (hs : weightNorm R.params.side R.depth f ≤ 1) (W : TorusField m) (Y : Finset (TorusSite m)) (ω : Y → R.labels.Ω)
    (hl : IsLiveState R.params R.coupling R.labelWeight W Y ω) :
    |supportResponseTotal A f W Y ω| ≤ A.responseParams.C₀ * ((weightSupportSites R.params.side R.depth m f).card : ℝ) *
      meanSiteScore A.score (weightSupportSites R.params.side R.depth m f) Y ω := by
  have hnn (y) : 0 ≤ siteScore A.score Y ω y := by
    exact _root_.YangMills.Construction.WeightedResponses.siteScore_nonneg_of_nonneg hI.price.nonneg _ _ _
  set S := weightSupportSites R.params.side R.depth m f with hS
  have hterm : ∀ y ∈ S, |centeredHullResponse A.cold A.hull m y W Y ω f| ≤
      A.responseParams.C₀ + siteScore A.score Y ω y := fun y _ => by
    have h0 : 0 ≤ A.responseParams.C₀ + siteScore A.score Y ω y := by linarith [hnn y]
    exact (hI.bounds.size_hull m hb y W Y ω hl f).trans (by nlinarith)
  have h1 : |supportResponseTotal A f W Y ω| ≤ A.responseParams.C₀ * (S.card : ℝ) + ∑ y ∈ S, siteScore A.score Y ω y := by
    unfold supportResponseTotal
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib]; simp [mul_comm]
  have hsum : 0 ≤ ∑ y ∈ S, siteScore A.score Y ω y := Finset.sum_nonneg fun y _ => hnn y
  rcases S.eq_empty_or_nonempty with he | hne
  · have : ∑ y ∈ S, siteScore A.score Y ω y = 0 := by simp [he]
    rw [this] at h1; simpa [he, meanSiteScore] using h1
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
    unfold meanSiteScore
    have e : A.responseParams.C₀ * (S.card : ℝ) * (1 + (S.card : ℝ)⁻¹ * ∑ y ∈ S, siteScore A.score Y ω y) =
        A.responseParams.C₀ * (S.card : ℝ) + A.responseParams.C₀ * ∑ y ∈ S, siteScore A.score Y ω y := by
      field_simp
    exact e.symm ▸ (by nlinarith)
end Facts
section Ground
variable {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n]
variable {A}
theorem supportResponseSum_eq_of_bounds (hI : ResponseControl R.params A.responseParams R.depth R.coupling A.coeff R.labels R.labelWeight
      A.score A.cold A.hull A.siteRemainder A.totalRemainder) (hb : IsBlockTorusSide R.params (n * R.params.side))
    (V : TorusField n) (f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (hl : IsLiveState R.params R.coupling R.labelWeight W Yt ωt) : supportResponseSum A V f W Yt ωt bad b =
      ∑ Y ∈ weightSupportSites R.params.side (R.depth + 1) n f, caseResponse A V Y f W Yt ωt bad b -
        ∑ y ∈ weightSupportSites R.params.side R.depth (n * R.params.side) f,
          A.cold (n * R.params.side) y (trivialField _) f := by
  set S := weightSupportSites R.params.side R.depth (n * R.params.side) f with hSdef
  set S' := weightSupportSites R.params.side (R.depth + 1) n f with hS'def
  have hmaps : ∀ y ∈ S, parentBlock R.params.side y ∈ S' := fun y hy => by
    rw [hS'def, ← image_weightSupportSites]; exact Finset.mem_image_of_mem _ hy
  have hQ : ∑ Y ∈ S', ∑ y ∈ sitesInBlocks R.params.side {Y}, A.hull (n * R.params.side) y W Yt ωt f =
      ∑ y ∈ S, A.hull (n * R.params.side) y W Yt ωt f := by
    rw [TorusLumps.sum_sitesInBlocks_fibres]; symm
    refine Finset.sum_subset (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaps y hy⟩) fun y _ hy => ?_
    have hread := hI.hull_reads _ hb y W Yt ωt hl f 0 (fun p hp => by
      simpa using show f p = 0 from Decidable.byContradiction fun hne =>
        hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hne⟩))
    have hzero := hI.hull_linear _ hb y W Yt ωt hl 1 0 0; simp only [one_smul, add_zero, one_mul] at hzero
    rw [hread]; linarith
  unfold supportResponseSum caseResponse centeredHullResponse
  rw [Finset.sum_add_distrib, hQ, Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [mul_assoc]; abel
end Ground
-- Means
variable {R : StepSetup} {A : ResponseSetup R} {n : ℕ} [NeZero n] {ch : ℝ}
def centeredStepScoreBound : Prop := AtEveryControlledStep fun _ R A => ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ f : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n), weightNorm R.params.side R.depth f ≤ 1 →
    ∀ (W : TorusField (n * R.params.side)) (V : TorusField n) (b : BaseChoice R.params.side n),
      |centeredStepScore A V f W b| ≤ 2 * (A.responseParams.C₀ * ((FreeEnergies.lowerSites f).card : ℝ))
end YangMills.Construction.ResponseInTheExpansion.MultiScaleMoments
