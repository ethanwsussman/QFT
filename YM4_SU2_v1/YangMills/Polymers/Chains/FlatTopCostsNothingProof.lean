import YangMills.Polymers.CurvesOfFieldsAtOne
namespace YangMills.Construction.BlockAverages
namespace FlatTop
variable {F : BlockFrame}
theorem minimalAction_flatField (hV : minimalChainExistenceStatement) (a : ℝ) (ha : 0 ≤ a)
    (hL : Odd F.blockSide) (S : Finset F.Cell) : ∀ j, minimalAction a S j (flatField F j) = 0 := by
  intro j
  refine le_antisymm ((MinimalChain.minimalAction_le_partialChainAction a S (flatField F) j).trans ?_)
    ((hV F a S ha).2.1 j _)
  simp only [ColdInduction.cost, wilsonAction, plaquetteHolonomy, LowCostPatch.pathHolonomy_trivialField,
    blockFit, LowCostPatch.contourAverage_trivialField hL]
  simp [flatField]
end FlatTop
theorem flatTopVanishing (hV : minimalChainExistenceStatement) : flatTopVanishingStatement := fun F a S ha hL => by
  have hleast := FlatTop.minimalAction_flatField hV a ha hL S
  refine ⟨@fun j s hs p _ => ?_, hleast, fun Y => ?_⟩
  · unfold plaquetteDefect plaquetteHolonomy; simp [LowCostPatch.pathHolonomy_trivialField, hs]
  · classical
    unfold minimalCellShare
    split
    case isFalse => rfl
    rename_i hex
    set X := hex.choose
    have htot : chainAction a S X = 0 := (MinimalChain.cost_eq_of_minimizing (a := a) (S := S) (X := X)
      (j := F.top) hex.choose_spec.1 hex.choose_spec.2).trans (hleast F.top)
    -- Each local cost must vanish when their nonnegative sum vanishes.
    have hp (p) := MinimalChain.one_sub_re_nonneg (plaquetteHolonomy (X 0) p)
    have hW : 0 ≤ wilsonAction S (X 0) := Finset.sum_nonneg fun p _ => hp p
    have hb (j) := MinimalChain.sum_blockFit_nonneg S j (X j) (X (j + 1))
    have hB := Finset.sum_nonneg (s := Finset.range F.top) (fun j _ => hb j)
    obtain ⟨hw, hfit⟩ := (add_eq_zero_iff_of_nonneg hW (mul_nonneg ha hB)).mp htot
    unfold wilsonAction at hw; have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hp p).mp hw
    refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add (0 : ℝ))
    · exact Finset.sum_eq_zero fun p h => mul_eq_zero_of_right _ (hw0 p h)
    rcases mul_eq_zero.mp hfit with ha0 | h0
    · exact mul_eq_zero_of_left ha0 _
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
    have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      MinimalChain.blockFit_nonneg (X j) (X (j + 1)) c).mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hb k).mp h0 j hj)
    exact Finset.sum_eq_zero fun c hc => mul_eq_zero_of_right _ (hc0 c hc)
end YangMills.Construction.BlockAverages
