import YangMills.Polymers.Contours.WilsonWeightHasTheExpansionProof
import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Flow.FreeEnergy.FreeEnergyBeforeTheFloor
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
open MeasureTheory
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps RenormalizationStepParameters ClusterExpansionOfAStep WeightedResponses
theorem freeEnergyUpperBound_of_flow (hM : flowFunctionalIntegral) (h3 : ExpansionBasicBounds) {ℓ : StepParameters}
    (hadm : ℓ.Admissible) (hrange₀ : 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange ℓ.y₁) (hS : ExpansionHolds ℓ) {β : ℝ}
    {t : ℕ} (hr : CouplingsAboveFloor ℓ β t) {n : ℕ} [NeZero n] (hn : IsBlockTorusSide ℓ n) : Real.log
    (torusPartition ℓ β t n) ≤ Real.log (flowFunctionalAtTrivial ℓ β t n) + (Real.log 2 + 2 * ℓ.E) * (n : ℝ) ^ 4 := by
  obtain ⟨hI, hpos, hmass, hZ⟩ := hM ℓ hadm β t n
  obtain ⟨-, f, hf, Λ, Dq, Φ, φ, hH⟩ := (hS.at_level hr le_rfl).1
  have hy1 := hadm.y₁_ge
  have hrange : 4 * ℓ.n₀ + 2 ^ 16 ≤ clusterRange (flowCoupling ℓ β t) :=
    hrange₀.trans (WilsonExpansion.clusterRange_mono (by linarith) (hr t le_rfl))
  obtain ⟨-, -, h23⟩ := h3 ℓ t _ _ f Λ Dq Φ φ hadm hadm.E_ge
    (zero_lt_one.trans_le (hy1.trans (hr t le_rfl))) hrange hf hH
  have hv : 0 < flowFunctionalAtTrivial ℓ β t n := hpos (trivialField n)
  set N : ℕ := Fintype.card (TorusSite n) with hN
  have hcard : (N : ℝ) = (n : ℝ) ^ 4 := by simp [hN, TorusSite, ZMod.card]
  have hZle : torusPartition ℓ β t n ≤ flowFunctionalAtTrivial ℓ β t n * 2 ^ N * Real.exp (2 * ℓ.E * N) := by
    rw [← hmass]
    have h1 : ∫ V, flowFunctional ℓ β t n V ∂(fieldHaar n) ≤ ∫ _V : TorusField n, flowFunctionalAtTrivial ℓ β t n *
      2 ^ N * Real.exp (2 * ℓ.E * N) ∂(fieldHaar n) := integral_mono hI (integrable_const _) (h23 n hn)
    simpa using h1
  have h2 : (0 : ℝ) < 2 ^ N := by positivity
  calc Real.log (torusPartition ℓ β t n)
        ≤ Real.log (flowFunctionalAtTrivial ℓ β t n * 2 ^ N * Real.exp (2 * ℓ.E * N)) :=
        Real.log_le_log hZ hZle
    _ = Real.log (flowFunctionalAtTrivial ℓ β t n) + (Real.log 2 + 2 * ℓ.E) * (n : ℝ) ^ 4 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hv.ne' h2.ne', Real.log_pow,
        Real.log_exp, hcard]
      ring
theorem partitionPowerBound_of_bounds (hBasic : ExpansionBasicBounds) (hLower : HullTrees.freeEnergyLowerBoundStatement)
    (hTrivial : logFlowAtTrivialTwoTori) (hIntegral : flowFunctionalIntegral) : partitionPowerBound := by
  obtain ⟨r, hr, hF⟩ := hTrivial; refine ⟨r, hr, fun T hT hCold hrt => ?_⟩
  obtain ⟨C₁, y₁, hy₁⟩ := hLower T hT; obtain ⟨y₂, hy₂⟩ := hF T hT hCold hrt
  refine ⟨max (max y₁ y₂) (max T.floorMin (((4 * T.n₀ + 2 ^ 16 : ℕ) : ℝ) ^ 100)), fun y hy hS => ?_⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp; have hadm := hT.fits y h3
  obtain ⟨Sum, hTriv⟩ := hy₂ y h2 hS
  set c₀ : ℝ := Real.log 2 + 2 * (T.stepParameters y).E with hc₀
  refine ⟨|Sum| + |c₀| + |C₁| + 6, by positivity, fun β t hr n n' _ _ hb hb' hnn hside => ?_⟩
  have hZ := (hIntegral _ hadm β t n).2.2.2; have hZ' := (hIntegral _ hadm β t n').2.2.2
  have hrange : 4 * (T.stepParameters y).n₀ + 2 ^ 16 ≤ clusterRange (T.stepParameters y).y₁ := ClusterExpansionOfAStep.BlockActivityMeasurability.le_clusterRange h4
  have a1 := freeEnergyUpperBound_of_flow hIntegral hBasic hadm hrange hS hr hb
  have b2 := hy₁ y h1 hS β t hr n' hb'; have f1 := hTriv β t hr n n' hb hb' hnn hside
  set lx := Real.log (flowCoupling (T.stepParameters y) β t) with hlxdef
  have hlx : 0 ≤ lx := Real.log_nonneg (hadm.y₁_ge.trans (hr t le_rfl))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn'0 : (0 : ℝ) < n' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n')
  have hn : 0 < (n : ℝ) ^ 4 := by positivity
  have hn' : 0 < (n' : ℝ) ^ 4 := by positivity
  have hlog : (n' : ℝ) ^ 4 / (n : ℝ) ^ 4 * Real.log (torusPartition (T.stepParameters y) β t n) ≤
      (|Sum| + |c₀| + |C₁| + 6) * (1 + lx) * (n' : ℝ) ^ 4 + Real.log (torusPartition (T.stepParameters y) β t n') := by
    have hsmall := div_le_div_of_nonneg_right a1 hn.le
    have hlarge := div_le_div_of_nonneg_right b2 hn'.le
    rw [add_div, mul_div_cancel_right₀ _ hn.ne'] at hsmall
    rw [sub_div, mul_div_cancel_right₀ _ hn'.ne'] at hlarge
    have hscale (a : ℝ) : ((n' : ℝ) ^ 4 / (n : ℝ) ^ 4 * a) / (n' : ℝ) ^ 4 = a / (n : ℝ) ^ 4 := by field_simp
    rw [← sub_le_iff_le_add, ← div_le_iff₀ hn', sub_div, hscale]
    linarith only [hsmall, hlarge, f1, hc₀, hlxdef, le_abs_self Sum, le_abs_self c₀, le_abs_self C₁,
      mul_nonneg (show 0 ≤ |Sum| + |c₀| + |C₁| by positivity) hlx]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_add, Real.exp_log hZ', mul_comm ((n' : ℝ) ^ 4 / (n : ℝ) ^ 4), ← Real.rpow_def_of_pos hZ] at hexp
end YangMills.Construction.FreeEnergies
