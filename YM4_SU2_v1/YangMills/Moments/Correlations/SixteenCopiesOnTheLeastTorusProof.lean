import YangMills.Polymers.Chessboard.ChessboardRatioBounds
import YangMills.Expansion.Correlations.TheInequalityAtEveryDatum
import YangMills.Flow.FreeEnergy.FiltersOnAssignments
import YangMills.Response.Observables.MarkedStepDisintegration
import YangMills.Moments.Correlations.CopiesAtTheLevelOfTheirRadius
import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
open MeasureTheory Filter YangMills.Construction.RenormalizationStepParameters
namespace YangMills.Construction.SmallTorusCopies
-- At a failed level the radius is at most one range in units of the mesh,
-- up to the fixed factor 2¹¹. The preceding mesh costs one extra block side.
private theorem ratio_le {ℓ : TorusLumps.StepParameters} {β ρ C : ℝ} {K s t : ℕ}
    (hL : 1 ≤ ℓ.side) (hρ : 0 < ρ) (hts : t ≤ s + 1) (hn : ¬ FitsAtLevel ℓ β K ρ t) (hr : rangeAtLevel ℓ β t ^ 4 ≤ C) :
    (ρ / levelSpacing ℓ.side K s) ^ 4 ≤ (2 ^ 11 * (ℓ.side : ℝ)) ^ 4 * C := by
  have hside : (1 : ℝ) ≤ ℓ.side := by exact_mod_cast hL
  have ha : 0 < levelSpacing ℓ.side K s := zpow_pos (zero_lt_one.trans_le hside) _
  have hs : levelSpacing ℓ.side K t ≤ ℓ.side * levelSpacing ℓ.side K s := by
    unfold levelSpacing
    have hstep : (ℓ.side : ℝ) * (ℓ.side : ℝ) ^ ((s : ℤ) - K) = (ℓ.side : ℝ) ^ (1 + ((s : ℤ) - K)) := by
      rw [zpow_add₀ (zero_lt_one.trans_le hside).ne', zpow_one]
    rw [hstep]; exact zpow_le_zpow_right₀ hside (by omega)
  have hq : ρ / levelSpacing ℓ.side K s ≤ 2 ^ 11 * (ℓ.side : ℝ) * rangeAtLevel ℓ β t := by
    rw [div_le_iff₀ ha]; refine ((not_le.mp hn).le.trans (mul_le_mul_of_nonneg_left hs ?_)).trans_eq (by ring)
    unfold rangeAtLevel; positivity
  refine (pow_le_pow_left₀ (by positivity) hq 4).trans ?_
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left hr (by positivity)
theorem reflectedMeanBoundOnTwoCellTorus_holds (hCor : ResponseInTheExpansion.responseAlongFlowStatement)
    (hLab : ClusterExpansionOfAStep.CoarseLabelsStandard) (hLevel : reflectedMeanAtRadiusLevelStatement)
    (hMean : scoreMeanBoundStatement) (hNone : reflectedMeanWithoutLevelStatement)
    (hCoup : couplingAtRadiusLevelStatement) : reflectedMeanBoundOnTwoCellTorus := by
  specialize hLevel hMean; change ∀ᶠ T in assignmentFilter, _ at hCor hLevel hCoup ⊢
  filter_upwards [hCor, hLevel, hCoup, assignmentFilter_admissible]
    with T gC gL gK hT
  obtain ⟨RK, -, -, -, hFit, _, gC⟩ := gC 0
  apply eventually_atTop.1
  filter_upwards [eventually_atTop.2 gC, eventually_atTop.2 (gL RK),
    eventually_atTop.2 gK,
    eventually_ge_atTop T.floorMin] with y gC gL gK hy0
  intro hR hW; have hL2 : 2 ≤ (T.stepParameters y).side := le_trans (by norm_num) (hT.fits y hy0).L_ge
  intro Ξ hΞ; obtain ⟨Cl, hCl, gL⟩ := gL ⟨hR, hW⟩ (hFit y) Ξ hΞ
  obtain ⟨Cx, hCx, gK⟩ := gK hR hW Ξ hΞ
  let C := max Cl (2 * 5 ^ 4); let A := (2 ^ 11 * (T.side : ℝ)) ^ 4 * Cx
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 2 * 5 ^ 4).trans (le_max_right _ _)
  refine ⟨C * (2 + A), one_le_mul_of_one_le_of_one_le hC (by linarith), fun β K hd => ?_⟩
  have hLf : ∀ c : WeightedResponses.ChainStage (T.stepParameters y), ClusterExpansionOfAStep.CoarseLabelFacts c.toStepSetup :=
    fun c => hLab c.toStepSetup hL2
  obtain ⟨z₀, hfirst, hs⟩ := gC hR hW β hLf (hd.coupling_ge 0 (Nat.zero_le _))
  have hst : ResponseInTheExpansion.StagesOnFlowUpTo T RK y β hLf z₀ K := fun t ht => (hs t fun k hk => hd.coupling_ge k (by omega)).1
  intro κ hκ ρ H Λ h hρ hρl hsrc
  refine ⟨if radiusLevel (T.stepParameters y) β K ρ = none then 0 else
    wilsonCentre β (levelSpacing T.side K 0) (T.side ^ κ) h, fun z => ?_⟩
  have hH : 0 ≤ H := (abs_nonneg _).trans (hsrc.abs_le 0)
  have hHN : H ≤ sourceNorm ρ H Λ := le_max_left _ _; have hN0 : 0 ≤ sourceNorm ρ H Λ := hH.trans hHN
  set W := TorusBound.logPos (1 / ρ) ^ ((1 : ℝ) / 20); have hW0 : 0 ≤ W := Real.rpow_nonneg (le_max_right _ _) _
  let l := cellLength T.side K κ; have hρl₂ : ρ ≤ l / 4 := hρl
  have hρ4 : ρ ^ 4 ≤ l ^ 4 := pow_le_pow_left₀ hρ.le (by linarith) 4
  have hE : Real.exp W ≤ Real.exp (l ^ 4 + W) := Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))
  have hl : l ^ 4 ≤ Real.exp (l ^ 4 + W) := by linarith [Real.add_one_le_exp (l ^ 4 + W)]
  have h1 : 1 ≤ Real.exp (l ^ 4 + W) := Real.one_le_exp (by positivity)
  have small (s t) (ht : t ≤ K) (hts : t ≤ s + 1) (hn : ¬ FitsAtLevel (T.stepParameters y) β K ρ t) :
      (ρ / levelSpacing T.side K s) ^ 4 ≤ A * Real.exp (l ^ 4 + W) := by
    have h := ratio_le (one_le_two.trans hL2) hρ hts hn (gK β K ρ hd hρ t ht hn)
    rw [← mul_assoc] at h; exact h.trans (mul_le_mul_of_nonneg_left hE hA)
  have finish (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ C) (s : ℕ) (hr : (ρ / levelSpacing T.side K s) ^ 4 ≤ A *
    Real.exp (l ^ 4 + W) + l ^ 4) : (c * (1 + (ρ / levelSpacing T.side K s) ^ 4) * sourceNorm ρ H Λ) ^ 16 ≤
    (C * (2 + A) * Real.exp (l ^ 4 + W) * sourceNorm ρ H Λ) ^ 16 := by
    rw [mul_assoc C]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (mul_le_mul hc' (by linarith only [hr, hl, h1]) (by positivity) (zero_le_one.trans hC)) hN0) 16
  unfold ReflectedMeanBounded ReflectedCopies.copySize; rw [one_mul, one_mul]
  have ha₀ : 0 < levelSpacing T.side K 0 := zpow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  rcases hlev : radiusLevel (T.stepParameters y) β K ρ with _ | s
  · rw [if_pos rfl]
    exact (hNone β _ (T.side ^ κ) _ _ _ _ h ha₀ hρ hsrc z).trans
      (finish (2 * 5 ^ 4) (by positivity) (le_max_right _ _) 0
        ((small 0 0 (Nat.zero_le _) (by omega) (radiusLevel_none hlev)).trans (le_add_of_nonneg_right (by positivity))))
  · rw [if_neg (by simp)]
    refine (gL β hLf z₀ hfirst K κ s ρ H Λ h hd hκ hρ hρl hsrc hlev hst z).trans (finish Cl hCl (le_max_left _ _) s ?_)
    obtain ⟨hs, _, hn⟩ := radiusLevel_spec hlev; rcases hs.eq_or_lt with h | hs
    · rw [h, show levelSpacing T.side K K = 1 by simp [levelSpacing], div_one]
      exact hρ4.trans (le_add_of_nonneg_left (by positivity))
    · exact (small s (s + 1) hs le_rfl (hn hs)).trans (le_add_of_nonneg_right (by positivity))
open ReflectedCopies
theorem copyInequalityForAdmissibleFlows_of_bounds (h₁ : sixteenCopyBoundForAdmissibleFlows)
    (h₂ : SixteenCopiesImpliesInequality) (h₃ : TorusRatioBoundedStatement) : copyInequalityForAdmissibleFlows := by
  intro a ha; obtain ⟨L₀, rt₀, C₀, hpos, hS⟩ := h₁ a ha
  obtain ⟨rt₁, hpos₁, hR⟩ := h₃
  refine ⟨L₀, fun c => min (rt₀ c) (rt₁ c), C₀, fun c => lt_min (hpos c) (hpos₁ c), ?_⟩
  intro L hodd hL T hTa hTL hD hC hOn hrt hCder
  obtain ⟨y₀, hy₀⟩ := hS L hodd hL T hTa hTL hD hC hOn (hrt.trans (min_le_left _ _)) hCder
  obtain ⟨y₁, hy₁⟩ := hR T hD hC (hrt.trans (min_le_right _ _))
  refine ⟨max y₀ y₁, fun y hy hret hrow Ξ hΞ => ?_⟩
  obtain ⟨A₀, hA₀, hSix⟩ := hy₀ y (le_of_max_le_left hy) hret hrow Ξ hΞ
  obtain ⟨b₁, hb₁, hB⟩ := hy₁ y (le_of_max_le_right hy) ⟨hret, hrow⟩ Ξ
  refine ⟨A₀, 1 + b₁, hA₀, le_add_of_nonneg_right hb₁, fun D hDL hd => ?_⟩
  have hd' : ReflectedCopies.IsAdmissibleSetup (T.stepParameters y) Ξ D := ⟨hDL, hd.coupling_ge, hd.coupling_le⟩
  exact h₂ D A₀ 1 b₁ (zero_le_one.trans hA₀) zero_le_one hb₁ (hSix D hDL hd) (hB D hd')
end YangMills.Construction.SmallTorusCopies
