import YangMills.Polymers.Defects.DistancesBlocksAndLumpsProof
import YangMills.Polymers.Chains.LeastQuarticGaugeProof
import YangMills.Minimizers.Chains.HomotopyFormulaProof
variable {F : YangMills.Construction.BlockAverages.BlockFrame}
namespace YangMills.Construction.LumpContours.WholeCellCost
open BlockAverages
theorem wholeCellCost_eq_minimalAction : WholeCellCostEqualsMinimalAction := fun F a S hL _ => by
  have hc (j) (hj : j ≤ F.top) (V : F.GaugeField j) :
      cutEffectiveAction a j (cutBelow j S) V = minimalAction a S j V := by
    rw [BlockLevels.cutBelow_eq_sitesOfCells]; exact CutAction.cutEffectiveAction_eq_minimalAction a hL S hj V
  refine ⟨fun j _ => BlockLevels.cutBelow_eq_sitesOfCells j S, hc, fun W V => ?_⟩
  unfold plainBlockEnergy blockEnergy; rw [hc F.depth (Nat.le_succ _) W]; congr 2
  simp only [innerBonds, cutBonds, show sitesOfCells S (F.depth + 1) = S from sitesOfCells_at_top]
end YangMills.Construction.LumpContours.WholeCellCost

namespace YangMills.Construction.BlockTrees
open scoped Quaternion Classical
open BlockAverages LatticeFractionalIntegration LumpContours LatticePaths

/-- In a single block the quartic gauge gives simultaneous control on each edge.
    For large curvature the diameter of the unit sphere suffices. -/
theorem exists_blockGaugeBound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : BlockFrame) (Wp : F.GaugeField F.depth)
    (y : F.Cell) (κ : ℝ), Odd F.blockSide → blockCurvatureNorm Wp y ≤ κ → ∃ γ : F.Site F.depth →
    UnitQuaternion, ∀ v i, v ∈ centredCube F.blockSide → v + basisVector i ∈ centredCube F.blockSide →
    ‖(gaugeTransform γ Wp (refineSite y + siteOfCoords F.depth v) i : ℍ[ℝ]) - 1‖ ≤ K * κ := by
  obtain ⟨C, c, hC, hc, hg⟩ := LeastQuarticGauge.quarticGaugeStatement_holds
    randomStaircaseHomotopy hardyLittlewoodSobolev
  refine ⟨max 1 (max (2 * C) (4 / c)), le_max_left _ _, fun F Wp y κ hL hκ => ?_⟩
  obtain ⟨hk, he⟩ := Real.sqrt_le_iff.mp hκ
  by_cases hs : 2 * κ ≤ c
  · let E (v : Lattice4) : F.Site F.depth := refineSite y + siteOfCoords F.depth v
    let off (x : F.Site F.depth) := fun i => ((x - refineSite y) i).valMinAbs
    have left (v) (hv : v ∈ centredCube F.blockSide) : off (E v) = v := centeredOffset_after_translation _ hv
    have step (v i) : E (v + basisVector i) = E v + unitStep F.depth i := by
      unfold E; rw [GaugeFixing.siteOfCoords_add, ← add_assoc]; rfl
    have pull := HoleFilling.plaquetteDefect_pullback_le Wp (centredCube F.blockSide) (sitesBelow F.depth y) E step
      (fun v hv w hw e => (left v hv).symm.trans ((congrArg off e).trans (left w hw)))
      (fun v hv => BlockLevels.refineSite_add_mem_sitesBelow _ _ (centredCube_mem_abs.1 hv))
    let T := ((F.blockSide : ℤ) - 1) / 2; have odd := two_mul_half_pred_add_one_of_odd hL
    obtain ⟨g, hb⟩ := hg T F.blockSide F.blockSide {fun _ => -T} (centredCube F.blockSide)
      (fun v i => Wp (E v) i) (2 * κ) hL.pos (by omega) (Finset.singleton_nonempty _)
      (by simp only [Finset.mem_singleton, forall_eq]; intro i; unfold T; omega)
      (by intro x; simp [centredCube_mem_abs, abs_le, forall_and, and_comm, T])
      (by positivity) hs (pull.trans (by nlinarith [sq_nonneg κ]))
    refine ⟨g ∘ off, fun v i hv hw => ?_⟩
    change ‖(((g (off (E v)) * Wp (E v) i * (g (off (E v + unitStep F.depth i)))⁻¹) :
      UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ _
    rw [← step, left _ hv, left _ hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_left (2 * C) (4 / c)).trans (le_max_right 1 _)) hk)
    rw [mul_assoc 2 C, mul_left_comm]; refine le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity) ?_
    exact (Finset.single_le_sum (f := fun b : Lattice4 × Fin 4 =>
      ‖(latticeGaugeTransform g (fun v i => Wp (E v) i) b.1 b.2 : ℍ[ℝ]) - 1‖ ^ 4)
      (fun _ _ => by positivity) ((LeastQuarticGauge.mem_bondsOf (P := centredCube F.blockSide) (b := (v, i))).mpr ⟨hv, hw⟩)).trans hb
  · refine ⟨fun _ => 1, fun v i _ _ => (norm_sub_le _ _).trans ?_⟩; rw [norm_coe_unitQuaternion, norm_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right (2 * C) (4 / c)).trans (le_max_right 1 _)) hk)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

noncomputable def blockGaugeBound : ℝ := exists_blockGaugeBound.choose
theorem one_le_blockGaugeBound : 1 ≤ blockGaugeBound := exists_blockGaugeBound.choose_spec.1

theorem axisPath_in_block_gauge (Wp : F.GaugeField F.depth) (y : F.Cell)
    (γ : F.Site F.depth → UnitQuaternion) {κ : ℝ} (hk : 0 ≤ κ)
    (hγ : ∀ v i, v ∈ centredCube F.blockSide → v + basisVector i ∈ centredCube F.blockSide →
      ‖(gaugeTransform γ Wp (refineSite y + siteOfCoords F.depth v) i : ℍ[ℝ]) - 1‖ ≤ blockGaugeBound * κ)
    {o o' : Lattice4} (ho : o ∈ centredCube F.blockSide) (ho' : o' ∈ centredCube F.blockSide)
    (π : Equiv.Perm (Fin 4)) : ‖((γ (refineSite y + siteOfCoords F.depth o) *
      pathHolonomy Wp (refineSite y + siteOfCoords F.depth o) (axisPath (o' - o) π) *
      (γ (refineSite y + siteOfCoords F.depth o'))⁻¹ : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤
        4 * blockGaugeBound * (F.blockSide : ℝ) * κ := by
  have path := allAlong_add (w := o) (PathHolonomy.axisPath_between
    (centredCube_mem_abs.1 ho) (centredCube_mem_abs.1 ho') π)
  have hp : AllAlong (fun v => v ∈ centredCube F.blockSide) o (axisPath (o' - o) π) := by
    simpa only [zero_add, add_sub_cancel] using path
  have hlen : ((axisPath (o' - o) π).length : ℝ) ≤ 4 * (F.blockSide : ℝ) := by
    suffices (axisPath (o' - o) π).length ≤ 4 * F.blockSide by exact_mod_cast this
    apply length_axisPath_le_of_bounds
    intro i; have h2 := abs_le.1 (centredCube_mem_abs.1 ho i)
    have h3 := abs_le.1 (centredCube_mem_abs.1 ho' i)
    rw [Pi.sub_apply]; omega
  have h := ChartCoordinates.pathHolonomy_comparison_of_offset_edges (gaugeTransform γ Wp)
    (fun _ _ => (1 : UnitQuaternion) : F.GaugeField F.depth) (refineSite y) (refineSite y)
    (P := fun v => v ∈ centredCube F.blockSide) hγ _ _ hp
  rw [ChartOverTop.pathHolonomy_one, Submonoid.coe_one, GaugeFixing.pathHolonomy_gaugeTransform,
    GaugeFixing.pathDisplacement_axisPath, add_assoc, ← GaugeFixing.siteOfCoords_add, add_sub_cancel] at h
  have := one_le_blockGaugeBound
  exact h.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans_eq (by ring))
end YangMills.Construction.BlockTrees
