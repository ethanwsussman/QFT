import YangMills.Foundations.Analysis.FiniteInversePowerSums
import YangMills.Response.Observables.ColdConditionsHaveOneConstantProof
import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
import YangMills.Expansion.FreeEnergy.WilsonResponseOnEverySplittingProof
import YangMills.Response.Observables.WilsonWeightAtOneLabel
import YangMills.Expansion.FreeEnergy.LevelsFromAnExpansionWhereTheResponseReturns
namespace YangMills.Construction.ResponseCoefficient
open BlockAverages TorusFields TorusLumps
def HasControlledSecondJet (n : ℕ) [NeZero n] (h : LocalDensity) (M θ : ℝ) : Prop :=
  (∀ (y : TorusSite n) (c : Fin 2 → TorusBond n),
    ContDiffAt ℝ 2 (fun τ => h n y (perturb c ![quaternionI, quaternionI] τ (trivialField n))) 0) ∧
  ∀ (y : TorusSite n) (c c' : TorusBond n),
    |mixedDeriv (h n y) (trivialField n) ![c, c'] ![quaternionI, quaternionI]| ≤
      M * Real.exp (-(θ * supportDiam y ![c, c']))

end YangMills.Construction.ResponseCoefficient

namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses RenormalizationStepParameters StepSettings TorusLumps BlockAverages
/-- One pair of half bounds with the same curvature coefficient suffices for the step. -/
def responseCurvatureCoeffStatement : Prop :=
  ∃ r : ChainParameters → ℝ, (∀ c, 0 < r c) ∧ ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds →
    T.HoldsFrom ColdRegimeEstimatesAt → T.rt ≤ r T.toChainParameters →
    ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ K : ResponseParameters, C₂ ≤ K.Ka → C₂ ≤ K.Kb →
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ (S : StepSetup) (A : ResponseSetup S),
      A.responseParams = K → ControlledStep T y A → S.IsSymmetricWeight →
      ∃ b : ℝ, |b| ≤ C * S.coupling ^ (-(3 / 2) : ℝ) ∧
        HalfDensityBounds S.params (K.Ka * S.nextCoupling ^ (-(1 / 2) : ℝ)) K.η₃
          (responseSubShare S.params.coupling A.coldStep A.coeff) ∧
        HasCurvatureForm (responseSubShare S.params.coupling A.coldStep A.coeff) b ∧
        ∃ G : LocalDensity, HalfDensityBounds S.params (K.Kb * S.nextCoupling⁻¹) K.η₃ G ∧
          IsTotalRemainder S.params A.coldStep A.coeff G ∧ HasCurvatureForm G b

def coldResponseCoefficient : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ), (∀ c, 0 < rt₀ c) ∧
    ∀ T : ParameterAssignment, T.coupling = a → L₀ ≤ T.side → T.Admissible → T.ColdStepHolds → T.HoldsFrom ColdRegimeEstimatesAt →
    T.rt ≤ rt₀ T.toChainParameters → ∃ C₁ C₂ C₃ : ℝ,
    ∀ K : ResponseParameters, C₁ ≤ K.Kc → C₂ ≤ K.Ka → C₃ ≤ K.Kb → ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y →
      ∀ (R : StepSetup) (A : ResponseSetup R), A.responseParams = K → ControlledStep T y A → R.IsSymmetricWeight →
        ∃ c' : ℝ, |c' - A.coeff| ≤ C * R.coupling ^ (-(3 / 2) : ℝ) ∧
          ∃ Ra Rb : LocalDensity, ColdResponseBounds R.params K (R.depth + 1) R.nextCoupling c' A.coldStep Ra Rb

open ColdStepAtMirrorFrames FamilyNorms TorusFields
/-- The linear part has the same centered sum as a density with a controlled second derivative. -/
def LinearCorrection (T : ParameterAssignment) {R : StepSetup} (A : ResponseSetup R) : Prop :=
  ∃ r : TorusLumps.LocalDensity, ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    _root_.YangMills.Construction.ResponseCoefficient.HasControlledSecondJet n r
      (|A.coeff| * (|T.CE| * R.coupling ^ (-(3 / 2) : ℝ))) (T.rt / 2 ^ 10) ∧
    ∀ V : TorusField n, IsCold R.params.threshold V →
      ∑ Y, TorusLumps.centered (linearTerm A) n Y V = ∑ Y, TorusLumps.centered r n Y V

def sumOfTermsStatement : Prop := ∃ rtMax : ChainParameters → ℝ, (∀ c, 0 < rtMax c) ∧
    ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → T.HoldsFrom ColdRegimeEstimatesAt →
    T.rt ≤ rtMax T.toChainParameters → ∀ K : ResponseParameters, ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤
    y → ∀ (R : StepSetup) (A : ResponseSetup R), A.responseParams = K → ControlledStep T y A →
    LinearCorrection T A ∧ IsTotalRemainder R.params A.coldStep A.coeff (totalRemainderOfTerms A)

def meanOfFamilyAtStepStatement : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → T.HoldsFrom ColdRegimeEstimatesAt → ∃ C y₀ : ℝ, 0 ≤ C ∧
    ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    ∀ (ε : ℝ) (h : LocalDensity), 0 < ε → ColdDensityBounds R.params ε (ε / T.η₃) h →
      TermBounds R.params (2⁻¹ ^ 5 * ε) (2⁻¹ ^ 5 * (ε / T.η₃)) (2⁻¹ ^ 4 * ε)
        (densityOfTopFamily R.params.side R.depth (blockConditionalMean R h)) ∧
      ∃ v, HasUnitPlaneValue (densityOfTopFamily R.params.side R.depth (blockConditionalMean R h)) v ∧
        |v| ≤ C * ε * R.coupling ^ (-(1 / 2) : ℝ)

def smoothTermsBoundsStatement : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → T.HoldsFrom ColdRegimeEstimatesAt →
    ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y : ℝ, y₀ ≤ y → ∀ (R : StepSetup) (A : ResponseSetup R), R.OnParameters T y → |A.coeff| ≤ 2 →
    TermBounds R.params (C * R.coupling ^ (-(3 / 2) : ℝ)) (C * R.coupling ^ (-(3 / 2) : ℝ))
      (C * R.coupling ^ (-(3 / 2) : ℝ)) (frameTerm A) ∧
    TermBounds R.params (C / R.coupling) (C / R.coupling) (C / R.coupling) (linearTerm A) ∧
    TermBounds R.params (C * R.coupling ^ (-(1 / 2) : ℝ)) (C * R.coupling ^ (-(1 / 2) : ℝ))
      (C * R.coupling ^ (-(1 / 2) : ℝ)) (incrementTerm A) ∧
    TermBounds R.params (C * R.coupling ^ (-(3 / 2) : ℝ)) (C * R.coupling ^ (-(3 / 2) : ℝ))
      (C * R.coupling ^ (-(3 / 2) : ℝ)) (scoreTailTerm A)
end YangMills.Construction.ResponseInTheExpansion

namespace YangMills.Construction.ResponseInTheExpansion.ColdResponseCoefficient
open FiniteInversePowerSums (rpow_neg_half_eq_inv_sqrt rpow_neg_three_halves_eq_inv_mul_inv_sqrt)
theorem mul_rpow_neg_half_le_quarter {x M : ℝ} (hx0 : 0 < x) (hx : (4 * M) ^ 2 ≤ x) :
    M * x ^ (-(1 / 2) : ℝ) ≤ 1 / 4 := by
  rw [rpow_neg_half_eq_inv_sqrt hx0, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hx0)]
  linarith only [Real.le_sqrt_of_sq_le hx]
theorem mul_rpow_neg_three_halves_le_site {x x' c Ka : ℝ} (hx : 0 < x) (hx'0 : 0 < x') (hx' : x' ≤ 4 * x)
    (hKa : 0 < Ka) (hc : 0 ≤ c) (hfl : 4 * c / Ka ≤ x) : c * x ^ (-(3 / 2) : ℝ) ≤ Ka * x' ^ (-(1 / 2) : ℝ) / 2 := by
  have hs : Real.sqrt x' ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hx', Real.sq_sqrt hx.le]
  rw [rpow_neg_half_eq_inv_sqrt hx'0, rpow_neg_three_halves_eq_inv_mul_inv_sqrt hx]; field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hc,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hKa).1 hfl) (Real.sqrt_nonneg x)]
theorem mul_rpow_neg_three_halves_le_total {x x' c Kb : ℝ} (hx : 0 < x) (hx'0 : 0 < x') (hx' : x' ≤ 4 * x)
    (hKb : 0 < Kb) (hc : 0 ≤ c) (hfl : (8 * c / Kb) ^ 2 ≤ x) : c * x ^ (-(3 / 2) : ℝ) ≤ Kb * x'⁻¹ / 2 := by
  rw [rpow_neg_three_halves_eq_inv_mul_inv_sqrt hx]; field_simp
  linarith only [mul_le_mul_of_nonneg_left hx' hc,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hKb).1 (Real.le_sqrt_of_sq_le hfl)) hx.le]
theorem levelShareBounds_of_admissible {T : RenormalizationStepParameters.ParameterAssignment} (hT : T.Admissible) {y : ℝ}
    (hy : T.floorMin ≤ y) (t : ℕ) (hSh : ShareFamilies.LevelSharesFormCurvatureFamily)
    (hForm : TorusLumps.HasCurvatureForm (ShareFamilies.levelShareFamily T.coupling T.side (t + 1)) 1)
    (hFlat : BlockAverages.flatTopVanishingStatement) : WeightedResponses.LevelShareBounds (T.stepParameters y) t
      (TorusLumps.weightGrowthSup T.rt T.n₁ * TorusLumps.maxOfFirstFour T.N) := by
  obtain ⟨h₁, -, h₃⟩ := hSh T hT y hy t
  have hfit := hT.fits y hy; refine ⟨h₁, hForm, h₃, fun n _ _ z => ?_⟩
  exact (hFlat (TorusFields.torusFrame T.side t n) T.coupling
    (TorusFields.cellsOfSites (TorusFields.torusFrame T.side t n) Finset.univ)
    (by have : (1 : ℝ) ≤ T.coupling := hfit.a_ge; linarith) hfit.L_odd).2.2 _
end YangMills.Construction.ResponseInTheExpansion.ColdResponseCoefficient
namespace YangMills.Construction.ResponseInTheExpansion.ResponseAlongFlow
open WeightedResponses StepSettings TorusLumps RenormalizationStepParameters StepReturn ClusterExpansionOfAStep
open FiniteInversePowerSums (sum_rpow_le_of_linear_descent)
alias mul_rpow_neg_half_le_quarter := _root_.YangMills.Construction.FiniteInversePowerSums.mul_rpow_neg_half_le_quarter
theorem _root_.YangMills.Construction.HullTrees.stagesFromReturningExpansion_holds
    (hT2 : FreeEnergiesOfTheFlow.WilsonResponseEverySplitting) (hSl : FlowDescendsAtSelectedParameters)
    (hCI : ImageColdExpansion.ImageHasColdExpansion) : HullTrees.stagesFromReturningExpansionStatement := by
  intro a ha; obtain ⟨L₁, r₁, hr₁, g₁⟩ := hSl a ha
  obtain ⟨⟨r₂, hr₂, g₂⟩, ⟨M₂, g₀⟩⟩ := hCI, hT2
  refine ⟨L₁, fun c => min (r₁ c) (r₂ c), fun c => lt_min (hr₁ c) (hr₂ c),
    fun L hLo hL T hTa hTL hT hCS hOn hrt => ?_⟩
  obtain ⟨hrt₁, hrt₂⟩ := le_min_iff.mp hrt; obtain ⟨lam, c₅, hlam, g₁⟩ := g₁ L hLo hL
  refine ⟨M₂ * T.weight 2, fun K hMK hN hFit hRet₀ => ?_⟩
  obtain ⟨Cs, y₃, hCs, g₃⟩ := hRet₀; obtain ⟨y₁, g₁⟩ := g₁ T hTa hTL hT hOn hrt₁
  obtain ⟨y₂, g₂⟩ := g₂ T hT hCS hrt₂; obtain ⟨y₄, g₄⟩ := StepFloors.eventuallyAbove T hT 1 1 one_pos one_pos
  refine ⟨Cs * (6 / lam), max (max (max y₁ y₂) (max y₃ y₄)) (max T.floorMin (max (2 * c₅) (max 1 ((24 * Cs / lam) ^ 2)))),
    fun y hy hR hW β hLf z₀ hyβ hfirst hzK hrow => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨e₁, e₂⟩, e₃, e₄⟩, e₅, e₆, e₇, e₈⟩ := hy
  have hy0 : 0 < y := by linarith
  have hS : HasLinearDescent (T.stepParameters y) lam c₅ := g₁ y e₁ hR hW
  have hRet := g₃ y e₃; have hCold := fun R h₁ h₂ => (g₂ y e₂ R h₁ h₂).1
  have hnum : ∀ x : ℝ, y ≤ x → Cs * (6 / lam * x ^ (-(1 / 2) : ℝ)) ≤ 1 / 4 :=
    fun x hx => mul_rpow_neg_half_le_quarter hCs hlam (hy0.trans_le hx) (e₈.trans hx)
  have hfit := hT.fits y e₅
  have hresp : z₀.2.HasControl := by
    obtain ⟨K', f, Λ, Dq, Φ, φ, hz⟩ := hfirst.isWilson
    subst hz; obtain ⟨h₁, h₂⟩ := g₀ (T.stepParameters y) K hfit (hFit y) hMK β hyβ f Λ Dq Φ φ hrow.2
    obtain rfl : K' = K := hzK; exact ⟨hFit y, h₁, h₂, by show |(1 : ℝ)| ≤ 2; norm_num⟩
  have sum_bound (t : ℕ) (hst : FlowStaysAbove (T.stepParameters y) β (t + 1)) :
      Cs * ∑ j ∈ Finset.range t, couplingsAlongFlow (T.stepParameters y) β j ^ (-(3 / 2) : ℝ) ≤
        Cs * (6 / lam * couplingsAlongFlow (T.stepParameters y) β t ^ (-(1 / 2) : ℝ)) := by
    have hxt := hst t (by omega)
    have hslope := sum_rpow_le_of_linear_descent (x := couplingsAlongFlow (T.stepParameters y) β) (t := t)
      (c₅ := c₅) hlam (hy0.trans_le hxt) (e₆.trans hxt) (hS β hyβ t (fun k hk => hst k (by omega)))
    exact mul_le_mul_of_nonneg_left hslope hCs
  -- A stage only has to carry its response data. Expansion and the coupling
  -- increment come from the underlying flow, including at the initial stage.
  have ready (t : ℕ) (z : StageWithResponse (T.stepParameters y)) (hst : FlowStaysAbove (T.stepParameters y) β
    (t + 1)) (ha : z.1.anchorRadius = T.ρA) (hp : z.1.barrierFn = T.cutoff) (hd : z.1.depth = t) (hx : z.1.coupling =
    couplingsAlongFlow (T.stepParameters y) β t) (hn : z.1.nextCoupling = couplingsAlongFlow (T.stepParameters y) β
    (t + 1)) (hf : z.1.functional = (couplingFlow (T.stepParameters y) β t).2) (hk : z.2.responseParams = K)
    (he : z.1.toStepSetup.HasExpansions) (had : z.2.HasControl) : StageOnFlow T K y β t z := by
    have row := SmallTorusCopies.hasExpansion_couplingFlow hR (hW β hyβ) t fun j hj => hst j (by omega)
    obtain ⟨-, move, unique⟩ := SmallTorusCopies.expansionCoupling_of_returns hR (hst t (by omega)) row
    have hmv : |z.1.nextCoupling - z.1.coupling| ≤ 2 * T.B := by rw [hn, hx]; exact move
    have hxt : y ≤ z.1.coupling := by rw [hx]; exact hst t (by omega)
    obtain ⟨h₁, -, h₂, -⟩ := (g₄ _ (e₄.trans hxt)).stable_nearby.2 _ hmv
    have hAt : ControlledStep T y z.2 := ⟨⟨rfl, ha, hp, hxt, he, h₁, h₂⟩, hmv, had, by rw [hk]; exact hN⟩
    have e : z.1.toStepSetup.functional = _ := hf
    have hArr : z.1.toStepSetup.IsSymmetricWeight := by
      intro n _ h; show _ ∧ _; exact e.symm ▸ row.1 n h
    refine ⟨hd, hx, hn, hf, hk, hAt, hArr, ?_⟩
    have hc := hCold z.1.toStepSetup hAt.onFamily hArr
    rw [show z.1.toStepSetup.depth = t from hd, show z.1.toStepSetup.coupling = _ from hx, e,
        (rfl : z.1.toStepSetup.params = T.stepParameters y)] at hc
    exact hn.trans (unique _ _ hc).symm
  have propagate : ∀ t : ℕ, FlowStaysAbove (T.stepParameters y) β (t + 1) →
      StageOnFlow T K y β t (stagesFrom hLf T.lam (couplingsAlongFlow (T.stepParameters y) β) z₀ t) ∧
      |(stagesFrom hLf T.lam (couplingsAlongFlow (T.stepParameters y) β) z₀ t).2.coeff - 1| ≤
        Cs * ∑ j ∈ Finset.range t, couplingsAlongFlow (T.stepParameters y) β j ^ (-(3 / 2) : ℝ) := fun t => by
    induction t with
    | zero =>
      exact fun hs => ⟨ready 0 z₀ hs hfirst.anchorRadius_eq hfirst.barrierFn_eq hfirst.depth_eq hfirst.coupling_eq
          hfirst.nextCoupling_eq hfirst.functional_eq hzK hrow hresp,
        by simp [stagesFrom, hfirst.coeff_eq]⟩
    | succ t ih =>
      intro hst; have hst' : FlowStaysAbove (T.stepParameters y) β (t + 1) := fun k hk => hst k (by omega)
      obtain ⟨hI, hal⟩ := ih hst'
      set z := stagesFrom hLf T.lam (couplingsAlongFlow (T.stepParameters y) β) z₀ t with hz
      obtain ⟨⟨c₁, c₂, c₃⟩, hal', hresp⟩ :=
        hRet z.1.toStepSetup z.2 (hLf z.1) hI.params_eq hI.onFamily hI.isSymmetricWeight hI.nextCoupling_eq_shifted
      let al' := nextCoeff z.1.toStepSetup z.2 (hLf z.1)
      have hsum : |al' - 1| ≤
          Cs * ∑ j ∈ Finset.range (t + 1), couplingsAlongFlow (T.stepParameters y) β j ^ (-(3 / 2) : ℝ) := by
        rw [Finset.sum_range_succ, mul_add]; rw [show z.1.toStepSetup.coupling = _ from hI.coupling_eq] at hal'
        rw [add_comm]; exact (abs_sub_le al' z.2.coeff 1).trans (add_le_add hal' hal)
      have hle := (hsum.trans (sum_bound (t + 1) hst)).trans (hnum _ (hst (t + 1) (by omega)))
      have hal2 : |al'| ≤ 2 := by
        have h3 := abs_sub_abs_le_abs_sub al' 1; simp only [abs_one] at h3; linarith
      let z' := nextStageWithResponse hLf T.lam (couplingsAlongFlow (T.stepParameters y) β (t + 2)) z
      have hf : z'.1.functional = (couplingFlow (T.stepParameters y) β (t + 1)).2 := by
        show kernelImage (T.stepParameters y) z.1.coupling z.1.functional = _
        rw [hI.coupling_eq, hI.functional_eq]; rfl
      exact ⟨ready (t + 1) z' hst hI.onFamily.onFamily.anchorRadius_eq hI.onFamily.onFamily.barrierFn_eq
        (congrArg Nat.succ hI.depth_eq) hI.nextCoupling_eq rfl hf hI.params_eq ⟨c₁, c₂⟩
        ⟨hI.onFamily.admissible.params_admissible, c₃, nextRemainders hresp, hal2⟩, hsum⟩
  intro t hst; obtain ⟨stage, bound⟩ := propagate t hst
  exact ⟨stage, by rw [mul_assoc Cs]; exact (bound.trans (sum_bound t hst))⟩

theorem responseAlongFlow (hT3 : responseReturnsStatement) (hLabel : wilsonWeightSingleLabelStatement)
    (hStages : HullTrees.stagesFromReturningExpansionStatement) : responseAlongFlowStatement := by
  intro a ha; obtain ⟨L₃, r₃, hr₃, g₃⟩ := hT3 a ha
  obtain ⟨L₁, r₁, hr₁, stages⟩ := hStages a ha; obtain ⟨C₀, hstart⟩ := hLabel
  refine ⟨max L₃ L₁, fun c => min (r₃ c) (r₁ c), C₀, fun c => lt_min (hr₃ c) (hr₁ c),
    fun L hLo hL T hTa hTL hT hCS hOn hrt hC M => ?_⟩
  obtain ⟨hL₃, hL₁⟩ := max_le_iff.mp hL; obtain ⟨hrt₃, hrt₁⟩ := le_min_iff.mp hrt
  obtain ⟨M₁, hstages⟩ := stages L hLo hL₁ T hTa hTL hT hCS hOn hrt₁
  obtain ⟨K, hMK, hη, hN, hFit, hRet⟩ :=
    g₃ T hTa (hTL.symm ▸ hL₃) hT hCS (basicColdRegime_of_selected hOn) hrt₃ (max M M₁)
  obtain ⟨hM, hM₁⟩ := max_le_iff.mp hMK; obtain ⟨C, y₀, hy₀⟩ := hstages K hM₁ hN hFit hRet
  refine ⟨K, hM, hη, hN, hFit, C, max y₀ T.floorMin, fun y hy hR hW β hLf hyβ => ?_⟩
  obtain ⟨hbase, hfloor⟩ := max_le_iff.mp hy
  obtain ⟨Λ, point, Dq, Φ, hpoint, hmass, hlabel, hcold, hhull⟩ :=
    hstart (T.stepParameters y) (hT.fits y hfloor) hC β hyβ
  let z₀ := initialStage T y β K (fun _ _ _ => 0) Λ Dq Φ (fun _ _ _ _ _ => 0)
  have hfirst : IsInitialStage T y β z₀ :=
    ⟨⟨K, fun _ _ _ => 0, Λ, Dq, Φ, fun _ _ _ _ _ => 0, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  exact ⟨z₀, ⟨hfirst, point, hpoint, hmass, hlabel⟩, hy₀ y hbase hR hW β hLf z₀ hyβ hfirst rfl ⟨hcold, hhull⟩⟩
end YangMills.Construction.ResponseInTheExpansion.ResponseAlongFlow
