import YangMills.Calibration.ReferenceOnSmallTori
import YangMills.Assembly.NonGaussianLimit
import YangMills.Calibration.TuningAtAdmissibleTables
namespace YangMills.BranchHot
section
open Filter Set Construction
open scoped Topology
open Construction.TestFunctions Construction.PeriodicLattice
/-- Evaluate a single family of trials at depth `k + R`. The same shift `R`
makes the reference separation small enough at every cutoff. -/
theorem all_cutoff_trial_of_finitePairLowerBound {p : TorusLumps.StepParameters} {Bs G : ℝ} {L : ℕ}
    (hLadm : Conventions.IsAdmissibleBlockingFactor L) (hs : L = p.side)
    (hPair : ∃ mFloor : ℕ, FiniteReferencePairLowerBoundAt p Bs G mFloor)
    (b : ℕ → ℝ) (hBounded : ∀ K, TotalDensitySystem.BoundedDatum p Bs G K (b K)) :
    ∃ (m : ℕ+) (R : ℕ), ∃ ρ > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ρ < referenceResponse L ((m : ℕ) + R) k (b (k + R)) := by
  subst L
  obtain ⟨mFloor, d₀, hd₀, hBound⟩ := hPair; let m : ℕ+ := ⟨mFloor + 1, Nat.succ_pos _⟩
  have hLR : 1 < (p.side:ℝ) := by exact_mod_cast (show 1 < 13 by decide).trans_le hLadm.2
  obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt ((6/5 : ℝ) / d₀) hLR
  obtain ⟨ρ, hρ, k₀, hFinite⟩ := hBound m (Nat.le_succ _) R (by
    rw [meshSize, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact ⟨by positivity, ((div_lt_iff₀' (by positivity)).2 ((div_lt_iff₀ hd₀.1).1 hR)).le⟩)
  refine ⟨m, R, ρ / 2, half_pos hρ, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop 1] with k hk hk1
  have hshift : k ≤ k + R := Nat.le_add_right ..
  have href : ρ ≤ referenceResponse p.side ((m : ℕ) + R) (k + R - R) (b (k + R)) :=
    hFinite ⟨k + R, hk1.trans hshift⟩ _ (hk.trans hshift) (hBounded (k + R))
  rw [Nat.add_sub_cancel] at href; exact (half_lt_self hρ).trans_le href
end

open Filter Set Construction ContinuumLimit Solution
open scoped Topology
open Construction.PeriodicLattice Construction.TheStatementsProvedTogether Construction.ResponseInTheExpansion

/-- The physical coupling fixes a least positive bare root at every fine
cutoff. Every step of the corresponding run, including the endpoint,
lies above the common floor. -/
theorem calibrated_roots_above_floor {Q : RenormalizationStepParameters.ParameterAssignment → ℝ → Prop}
    (hQ : TotalDensities.HoldsAtAdmissibleParameters Q) : ∃ L₀ : ℕ, ∀ L : ℕ, Odd L → L₀ ≤ L →
      ∃ (T : RenormalizationStepParameters.ParameterAssignment) (y cr γ : ℝ),
        (T.stepParameters y).side = L ∧ RunTable T y cr ∧ Q T y ∧ 0 < γ ∧
        (∀ g ∈ Ioc (0:ℝ) γ, TotalDensitySystem.CouplingConditions (T.stepParameters y) (2*T.B) g) ∧
        ∃ (M : ℕ+) (δ : ℝ), 8 ≤ torusSide L M ∧ 0 < δ ∧ ∀ᶠ K : ℕ in atTop, ∀ g₀ ∈ Ioo (0:ℝ) δ,
            let g := renormalizedBareCoupling L M K g₀
            IsLeast {t : ℝ | 0 < t ∧ referenceResponse L M K (t ^ 2)⁻¹ = fixedPhysicalLevel g₀} g ∧
              ∀ i ≤ K, y ≤ flowCouplings (T.stepParameters y) (g ^ 2)⁻¹ i := by
  obtain ⟨Lstar, top⟩ := TopAux.TopWithFlowBound.holds_at step_parameters_exist volume_limits_and_constants
      exists_coupling_flow_bound (TotalDensities.HoldsAtAdmissibleParameters.and run_table_at_admissible_tables hQ)
  refine ⟨max Lstar 13, fun L hodd hlarge => ?_⟩
  obtain ⟨T, y, γ, hL, hBs, hγ, ⟨⟨cr, hRun⟩, hQT⟩, htop⟩ := top L hodd ((le_max_left ..).trans hlarge)
  let Bs := 2 * T.B; refine ⟨T, y, cr, γ, hL, hRun, hQT, hγ, htop, ?_⟩
  obtain ⟨a, ha, habove⟩ := TopAux.TopWithFlowBound.intervalAboveFloor (runFloor T y cr); let G := min a γ
  have hG : G ∈ Ioc (0:ℝ) γ := ⟨lt_min ha.1 hγ, min_le_right ..⟩; have hc := htop G hG
  let P := WeightedResponses.terminalCap Bs G
  have hfloor : runFloor T y cr ≤ P :=
    (habove G ⟨hG.1, min_le_left ..⟩).trans (le_add_of_nonneg_right (by linarith [hBs] : 0 ≤ 2 * T.B))
  choose b hb using fun k => tuned_at_runFloor hRun k P hfloor
  have h13 : 13 ≤ L := (le_max_right ..).trans hlarge
  have hyP : y ≤ P - cr := by unfold runFloor at hfloor; linarith only [hfloor, hRun.adm.B_ge, le_abs_self cr]
  -- The whole colder tail is controlled. No monotonicity of the covariance is required.
  have htail (K : ℕ) (β : ℝ) (hβ : b K ≤ β) (i : ℕ) (hi : i ≤ K) : y ≤ flowCouplings (T.stepParameters y) β i := by
    obtain ⟨hD, hP⟩ := (hb K).2 β hβ
    exact hyP.trans ((sub_le_sub hP le_rfl).trans (hRun.lower (above_of_mem_domain hRun hD) hi))
  have hBounded (K) : TotalDensitySystem.BoundedDatum (T.stepParameters y) Bs G K (b K) :=
    ⟨htail K _ le_rfl, (hb K).1.le⟩
  obtain ⟨_, _, _, _, hPair, _⟩ := hc.constants
  obtain ⟨m, R, ρ, hρ, hhot⟩ := all_cutoff_trial_of_finitePairLowerBound ⟨hodd, h13⟩ hL.symm hPair b hBounded
  let M : ℕ+ := ⟨(m : ℕ) + R, m.pos.trans_le (Nat.le_add_right ..)⟩
  let sM : Conventions.StandingParameters := ⟨L, ⟨hodd, h13⟩, 1, M⟩
  obtain ⟨δ,hδ,hsmall⟩ := fixedPhysicalLevel_small hρ; refine ⟨M,δ,?_,hδ,?_⟩
  · unfold torusSide; have hp : L ≤ L ^ (M : ℕ) := Nat.le_self_pow M.pos.ne' _
    exact_mod_cast (show 8 ≤ 2 * L ^ (M : ℕ) by omega)
  filter_upwards [hhot, eventually_ge_atTop 1] with k hcross hk
  intro g₀ hg₀; let bk := b (k+R)
  have hbk : 0 < bk := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (hRun.adm.fits y hRun.floor).y₁_ge)
    (htail (k+R) bk le_rfl 0 (Nat.zero_le _))
  let f := referenceResponse L M k
  have hcont : ContinuousOn f (Ioi 0) := (ReferenceCalibration.SmallBox.reference_continuous sM ⟨k,hk⟩).continuousOn
  have hcold : Tendsto f atTop (𝓝 0) := by
    refine ReferenceCalibration.SmallBox.referenceResponse_cold_of_small_side
      sM (fun _ : ℝ => (⟨k,hk⟩ : ℕ+)) id tendsto_id (A := 2 * (L : ℝ) ^ ((M : ℕ) + k)) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with j hj
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hj (by norm_num))
  have hr := hsmall g₀ hg₀
  obtain ⟨hmin, hm⟩ := leastBareAt_of_trial (F:=f) hbk hr.1 (hr.2.le.trans hcross.le) hcont hcold
  let g := renormalizedBareCoupling L M k g₀; have hg : 0 < g := hmin.1.1
  have hlargeβ : bk ≤ (g^2)⁻¹ := by
    simpa [inv_pow,Real.sq_sqrt hbk.le] using (inv_anti₀ (sq_pos_of_pos hg) (pow_le_pow_left₀ hg.le hm 2))
  exact ⟨hmin, fun i hi => htail (k+R) _ hlargeβ i (hi.trans (Nat.le_add_right ..))⟩
end YangMills.BranchHot
