import YangMills.Polymers.Chains.CurveOfAChartCoordinateProof
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
import YangMills.Polymers.Frames.ThroughTheMovedChart
open YangMills.Construction.BlockAverages Filter Topology
namespace YangMills.Construction.ColdStepAtMirrorFrames
theorem minimalOfCriticalJet_holds (hLog : ConjugatedExpLogSmooth) : MinimalOfCriticalJet := by
  classical
  intro F a lam ρ σ S V u₀ u₁ ha hlam hAll hFloor hz₀ hz₁ hSeg hFits hJet
  have hgap : 0 ≤ lam * (∑ b ∈ chordBonds S, ‖u₁ b.1 b.2 - u₀ b.1 b.2‖ ^ 2) / 2 := by
    exact div_nonneg (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  refine le_trans (le_add_of_nonneg_right hgap)
    (chartCriticalPointIsMinimal F a lam ρ σ S V u₀ u₁ hlam hFloor hz₀ hz₁ hSeg ?_)
  obtain ⟨_, _, hShift⟩ := ExpShiftCurves.shiftCurves hLog
  set B := innerBonds S F.depth with hB; set G₀ := chartedField u₀ V with hG₀
  set δ : F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => u₁ x i - u₀ x i with hδ
  set J := formComposition B (minimalAction a S F.depth) G₀ with hJ
  choose η hη hzero hNear _ using fun b : ↥B => hShift (u₀ b.1.1 b.1.2) (δ b.1.1 b.1.2)
  let X : ℝ → ↥B → imaginaryQuaternions := fun s b => η b s; have hXzero : X 0 = 0 := funext hzero
  have hXa : AnalyticAt ℝ X 0 := analyticAt_pi_iff.2 hη
  have hJX : HasDerivAt (fun s => J (X s)) 0 0 := by
    have hJ' : HasFDerivAt J (0 : (↥B → imaginaryQuaternions) →L[ℝ] ℝ) (X 0) := by rw [hXzero]; exact hJet
    have h := hJ'.comp_hasDerivAt (0 : ℝ) hXa.differentiableAt.hasDerivAt
    simp only [_root_.zero_apply] at h; exact h
  have hChart : ∀ᶠ s : ℝ in 𝓝 0,
      chartedField (fun x i => u₀ x i + s • δ x i) V = leftTranslate (extendByZero (X s)) G₀ := by
    filter_upwards [eventually_all.2 hNear] with s hs
    funext x i; have hxi : (x, i) ∈ B := hAll _
    have hStep : expUnit (u₀ x i + s • δ x i) = expUnit (X s ⟨(x, i), hxi⟩) * expUnit (u₀ x i) :=
      (hs ⟨(x, i), hxi⟩).symm
    unfold leftTranslate extendByZero
    rw [dif_pos hxi, hG₀]; unfold chartedField
    if hc : IsCrossingBond (x, i) then rw [if_pos hc, if_pos hc, hStep, mul_assoc] else ?neg
    · rw [if_neg hc, if_neg hc]
      if ht : IsAxialTreeBond (x, i) then ?pos else rw [if_neg ht, if_neg ht, hStep]
      · rw [if_pos ht, if_pos ht]
        have hNot : (x, i) ∉ chordBonds S := by
          rw [chordBonds, Finset.mem_filter]; exact fun h => h.2 ht
        have e₀ : u₀ x i = 0 := hz₀ _ hNot; have e₁ : u₁ x i = 0 := hz₁ _ hNot
        simpa [hδ, e₀, e₁, TorusFields.expUnit_zero] using hStep
  have hAtZero : chartEnergyOnSegment a S V u₀ δ 0 = J (X 0) := by
    unfold chartEnergyOnSegment blockEnergy
    change _ = minimalAction a S F.depth (leftTranslate (extendByZero (X 0)) G₀)
    rw [← hChart.self_of_nhds]; simp only [zero_smul, add_zero]
    rw [(rfl : (fun x i => u₀ x i) = u₀), Finset.sum_eq_zero (fun c hc => hFits c hc), mul_zero, add_zero]
  refine ⟨fun s => J (X s), hJX, ?_⟩; filter_upwards [hChart] with s hs
  change chartEnergyOnSegment a S V u₀ δ 0 - J (X 0) ≤ chartEnergyOnSegment a S V u₀ δ s - J (X s)
  rw [hAtZero, sub_self, sub_nonneg]; unfold chartEnergyOnSegment blockEnergy; rw [hs]
  exact le_add_of_nonneg_right (mul_nonneg ha (Finset.sum_nonneg fun c _ => MinimalChain.blockFit_nonneg _ _ c))
end YangMills.Construction.ColdStepAtMirrorFrames
