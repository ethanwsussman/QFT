import YangMills.Lattice.Coordinates.HolomorphyAndPowerSeries
import YangMills.Foundations.Analysis.FiniteMoments
import YangMills.Minimizers.Chains.HolomorphicFixedPoint
open Filter Topology
namespace YangMills.Construction.Analytic
theorem holomorphicFixedPointProperty_holds : HolomorphicFixedPointProperty := by
  intro m k Y Φ Ω R hR hΩ hdef han h0 hlip
  have hcont : Continuous Y := continuousOn_univ.mp (Y.convexOn.continuousOn isOpen_univ)
  obtain ⟨c, _, hc, _, hlow⟩ : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t, c * ‖t‖ ≤ Y t ∧ Y t ≤ C * ‖t‖ := by
    simpa only [zero_add, pow_one] using FinitePowerEstimates.bounds_of_positive_homogeneous 0
      hcont (fun t ht => lt_of_le_of_ne (apply_nonneg Y t) fun he => ht (hdef t he.symm))
      (fun s t hs => by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs, zero_add, pow_one])
  let x (n : ℕ) (z : Fin k → ℂ) := (fun t => Φ (t, z))^[n] 0
  have hx (n z) : x (n + 1) z = Φ (x n z, z) := Function.iterate_succ_apply' _ _ _
  have hR' (n : ℕ) (z) (hz : z ∈ Ω) : Y (x n z) ≤ R := by
    induction n with
    | zero => exact (map_zero Y).le.trans hR.le
    | succ n ih =>
      have hd := hlip z hz (x n z) 0 ih ((map_zero Y).le.trans hR.le); rw [sub_zero] at hd
      have ht := map_add_le_add Y (Φ (x n z, z) - Φ (0, z)) (Φ (0, z)); rw [sub_add_cancel] at ht
      rw [hx]; linarith [h0 z hz]
  have ha (n : ℕ) : AnalyticOnNhd ℂ (x n) Ω := by
    intro z hz
    induction n with
    | zero => exact analyticAt_const
    | succ n ih =>
      rw [show x (n + 1) = Φ ∘ (fun w => (x n w, w)) from funext (hx n)]
      exact (han z hz _ (hR' n z hz)).comp (f := fun w => (x n w, w)) (ih.prod analyticAt_id)
  -- The geometric bound on consecutive iterates is uniform over the parameter domain.
  let Δ (n : ℕ) (z : Fin k → ℂ) := x (n + 1) z - x n z
  have hstep (z) (hz : z ∈ Ω) (n : ℕ) : Y (Δ n z) ≤ (1 / 2) ^ n * (R / 4) := by
    induction n with
    | zero => change Y (Φ (0, z) - 0) ≤ _; simpa using h0 z hz
    | succ n ih =>
      have hd := hlip z hz _ _ (hR' (n + 1) z hz) (hR' n z hz); rw [← hx, ← hx] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring))
  let w z := ∑' n, Δ n z
  have hu : TendstoUniformlyOn x w atTop Ω := by
    have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right (R / 4 / c)
    have hb (n) (z) (hz : z ∈ Ω) : ‖Δ n z‖ ≤ (1 / 2) ^ n * (R / 4 / c) := by
      rw [← mul_div_assoc, le_div_iff₀ hc, mul_comm]; exact (hlow _).1.trans (hstep z hz n)
    refine (tendstoUniformlyOn_tsum_nat hs hb).congr (Eventually.of_forall fun n z _ => ?_)
    exact (Finset.sum_range_sub (fun i => x i z) n).trans (sub_zero _)
  have hw := Coordinates.ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_limit
    hΩ (fun n => (ha n).differentiableOn) hu.tendstoLocallyUniformlyOn
  refine ⟨w, fun z hz => ?_⟩; have ht := hu.tendsto_at hz
  have hb := le_of_tendsto ((hcont.tendsto _).comp ht) (Eventually.of_forall fun n => hR' n z hz)
  refine ⟨hw z hz, ?_, hb, fun C hC hC0 hinv => ?_⟩
  · have hc := (han z hz (w z) hb).continuousAt
    have hs : Tendsto (fun n => x (n + 1) z) atTop (𝓝 (w z)) := ht.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique (hc.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)) (hs.congr (fun n => hx n z))
  · refine hC.mem_of_tendsto ht (Eventually.of_forall fun n => ?_)
    induction n with
    | zero => exact hC0
    | succ n ih => rw [hx]; exact hinv _ ih (hR' n z hz)
end YangMills.Construction.Analytic
