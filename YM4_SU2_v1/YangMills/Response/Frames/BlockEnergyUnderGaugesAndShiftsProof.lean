import YangMills.Response.Frames.BlockEnergyOnTwoToriProof
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Response.Frames.GaugeOfTheLeastChartProof
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
theorem CellEnergyShareInvariance.cellEnergyShareInvariant_holds (hch : ColdEstimatesAtEveryDepth) :
    CellEnergyShareInvariant := by
  classical
  intro a L c ha hLo hL40 hc F w w' V hF hsm Y
  obtain ⟨N, hN0, hNc⟩ := hch a L c ha hLo hL40 hc
  have hold := hNc.1 F c.σA (chartedField w V) hF hc.positivity.2.2.2.1 le_rfl hsm.small_curvature
  have hs := hF.2.extent_ge (by decide : 2 ≤ 64)
  have hL : Odd F.blockSide := hF.1.symm ▸ hLo
  have he := chartEquivarianceStatement_holds BlockAverages.gaugeCovarianceStatement_holds F a hL hs
  refine ⟨fun γ hw => ?_, fun h hw => ?_⟩
  · have hdown := SiteCellDistance.enclosingCell_refineSite (F := F) hL
    unfold cellEnergyShare; rw [he.gauge_on_chords γ w w' V (fun b hb => Subtype.ext (hw b hb))]
    refine congrArg₂ (· + ·) ?_ (congrArg (fun u => a / 2 * u) ?_)
    · exact Finset.sum_congr rfl fun y _ => hold.siteShare_gauge_invariant y (blockConstantGauge γ)
    · refine Finset.sum_congr rfl fun c' _ => ?_
      exact (BlockAverages.gaugeCovarianceStatement_holds F F.depth (Nat.lt_succ_self _) hL.pos).2.2.2
        (blockConstantGauge γ) γ _ V c' (by simp only [blockConstantGauge, hdown])
        (by simp only [blockConstantGauge, hdown])
  · unfold cellEnergyShare; rw [he.translate_on_chords h w w' V hw]; symm
    refine congrArg₂ (· + ·) ?_ (congrArg (fun u => a / 2 * u) ?_)
    · refine Finset.sum_equiv (Equiv.addRight (cellCentre F.depth h)) ?_ fun y _ =>
        (hold.siteShare_translate y (cellCentre F.depth h)).symm
      intro y
      simp only [Finset.mem_filter, he.depth_sites, true_and, Equiv.coe_addRight,
        he.enclosingCell_translate, add_left_inj]
    · refine Finset.sum_equiv ((Equiv.addRight h).prodCongr (Equiv.refl (Fin 4))) ?_ fun b _ => ?_
      · intro b
        simp only [Finset.mem_filter, he.top_bonds, true_and, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight,
          Equiv.refl_apply, add_right_comm b.1 h, add_left_inj]
      · simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply, blockFit,
          he.contourAverage_translate, translateField, add_sub_cancel_right, Prod.mk.eta]
end YangMills.Construction.ColdStepAtMirrorFrames
