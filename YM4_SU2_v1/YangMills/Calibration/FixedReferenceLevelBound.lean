import YangMills.Calibration.CovarianceAtTheStoppingLevel
import YangMills.Calibration.ReferencePairRescaling
import YangMills.Calibration.StoppingLevel
import YangMills.Calibration.ReferenceRoots
open Filter MeasureTheory ProbabilityTheory
namespace YangMills.BranchHot
open Construction RenormalizationStepParameters WeightedResponses ResponseInTheExpansion
open TheStatementsProvedTogether FreeEnergies TorusLumps PeriodicLattice ContinuumLimit

/-- For each positive reference level, a single cap controls the endpoint
of every sufficiently fine run that stays above the floor. -/
def UniformCapAt (T : ParameterAssignment) (y : ℝ) : Prop := ∀ (cr : ℝ), RunTable T y cr →
    ∀ (M : ℕ+) (r : ℝ), 0 < r → ∃ n : ℕ, ∀ K ≥ n, ∀ b : ℝ, (∀ i ≤ K, y ≤ flowCouplings (T.stepParameters y) b i) →
      referenceResponse T.side M K b = r → flowCouplings (T.stepParameters y) b K ≤ (n : ℝ)

set_option maxRecDepth 4096 in
/-- A violation at each threshold would force the prescribed covariance to vanish. -/
theorem uniform_cap (h : AtResponseParameters StageDecayAt) :
    TotalDensities.HoldsAtAdmissibleParameters UniformCapAt := by
  apply response_parameters_admissible
  have hTowers := exists_scoredTower; change ∀ᶠ T in assignmentFilter, _ at hTowers h ⊢
  filter_upwards [hTowers, h] with Tb hTw hStages
  obtain ⟨Kr, y₁, hTw⟩ := hTw; obtain ⟨y₂, hStages⟩ := hStages Kr
  refine ⟨max y₁ y₂, fun y hy hret hwil cr H M => ?_⟩
  have hExp : ExpansionHolds (Tb.stepParameters y) := ⟨hret, hwil⟩
  have hdecay := hStages y ((le_max_right ..).trans hy) hExp; let p := Tb.stepParameters y
  have hL : 32 ≤ Tb.side := by have := H.adm.L_ge; omega
  let : NeZero Tb.side := ⟨by omega⟩; let ell := torusSide Tb.side M
  have hM : 1 ≤ (M:ℕ) := M.property
  have hbox : 4 * (4+1) ≤ (Tb.side:ℝ)^(M:ℕ) := by
    exact_mod_cast (show 4 * (4+1) ≤ (32 : ℕ) by decide).trans (hL.trans (Nat.le_self_pow M.pos.ne' _))
  have hell : 8 ≤ ell := by unfold ell torusSide; linarith only [hbox]
  obtain ⟨a, ha, hshape⟩ := StoppedReference.normalized
  intro r hr; by_contra! bad
  choose K hK b hab hlevel hfail using fun j => bad (j+1)
  let K' (j : ℕ) : ℕ+ := ⟨K j, (Nat.succ_pos j).trans_le (hK j)⟩
  let x (j i : ℕ) := flowCouplings p (b j) i
  have hhot : Tendsto (fun j => x j (K j)) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.cast_le.mpr (Nat.le_succ j)).trans (hfail j).le) tendsto_natCast_atTop_atTop
  have hbound (j i : ℕ) (hi : i ≤ K j) : x j (K j) - cr ≤ x j i :=
    H.lower (β := b j) ⟨hab j 0 (Nat.zero_le _), fun k hk => hab j k hk.le⟩ hi
  have hβ : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun j => hbound j 0 (Nat.zero_le _)) (tendsto_atTop_add_const_right _ (-cr) hhot)
  let A := (Tb.side:ℝ)^92 + |cr| + 2*Tb.B
  have hA : 1 ≤ A := by dsimp [A]; linarith [H.adm.B_ge, abs_nonneg cr, pow_nonneg (Nat.cast_nonneg (α:=ℝ) Tb.side) 92]
  have hpos' : 0 < a^2 * r := by positivity
  obtain ⟨N,hdec⟩ := eventually_atTop.1 (hdecay ell A hell hA (a^2*r/2) (half_pos hpos'))
  -- Choose the observation scale from the terminal value alone.
  let D := max (cr+1) (A * (N:ℝ)^92 + cr)
  have hlarge : ∃ j, D < x j (K j) ∧ b j < ((Tb.side:ℝ)^K j)^92 := by
    by_contra! hsmall; let s : Conventions.StandingParameters := ⟨Tb.side, ⟨H.adm.L_odd, by omega⟩, 1, M⟩
    have hs : ∀ᶠ j in atTop, 2 * (Tb.side:ℝ)^(M + K' j : ℕ) ≤ ell * b j ^ (1/92:ℝ) := by
      filter_upwards [hhot.eventually_gt_atTop D] with j h
      have hx := Real.rpow_le_rpow (by positivity) (hsmall j h) (show (0:ℝ) ≤ 1/92 by norm_num)
      rw [← Real.rpow_natCast_mul (by positivity)] at hx; norm_num at hx
      simpa [ell, torusSide, K', pow_add, mul_assoc] using mul_le_mul_of_nonneg_left hx (show 0 ≤ ell by linarith)
    have hz := ReferenceCalibration.SmallBox.referenceResponse_cold_of_small_side s K' b hβ hs
    obtain ⟨j,h⟩ := (hz.eventually_lt_const hr).exists; exact (hlevel j).not_lt h
  obtain ⟨j,hterm,hinit⟩ := hlarge; obtain ⟨hone,hbig⟩ := max_lt_iff.mp hterm
  have hstep := SmallTorusCopies.couplingFlow_step_of_floor H.returns (H.bare (b j)) (hab j)
  obtain ⟨u,hu,hlo',hhi'⟩ := ReferenceCalibration.exists_reference_scale
    (x:=x j) (L:=Tb.side) (B:=2*Tb.B) (c:=cr) (K:=K j) (by omega) (by linarith [H.adm.B_ge])
    (by linarith only [hone]) hinit (hbound j)
    (fun k hk => flowCouplings_abs_sub_le p (b j) hk (fun i _ hi => hstep i hi))
  let k := K j - u; have hk : k ≤ K j := Nat.sub_le ..
  let q := Tb.side^u; have hcast : (q:ℝ) = (Tb.side:ℝ)^u := Nat.cast_pow ..
  have hlo : (q:ℝ)^92 ≤ x j k := by rwa [hcast]
  have hhi : x j k ≤ A*(q:ℝ)^92 := by rwa [hcast]
  have hq : N ≤ q := by
    by_contra! h; have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) q) (Nat.cast_le.mpr h.le) 92
    have hsmall := hhi.trans (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hA))
    exact hbig.not_ge (by linarith only [hbound j k hk, hsmall])
  have hfloor : CouplingsAboveFloor p (b j) k := fun i hi => hab j i (hi.trans hk)
  obtain ⟨T,S,hKr,hFlow,hImage⟩ := hTw y ((le_max_left ..).trans hy) hExp (b j) k hfloor
  let m := (M:ℕ) + u; let f := StoppedReference.source Tb.side M (k + u) a
  have hside : ((2*Tb.side^m:ℕ):ℝ) = ell * (q:ℝ) := by simp [m,q,ell,torusSide,pow_add,mul_assoc]
  have hdiv : 2*Tb.side ∣ 2*Tb.side^m :=
    Nat.mul_dvd_mul_left _ (dvd_pow_self _ (ne_of_gt (hM.trans (Nat.le_add_right _ _))))
  have he : k + u = K j := Nat.sub_add_cancel hu
  have hsep : StoppedWeights Tb.side k m ((6/5:ℝ)*(q:ℝ)) f := by
    rw [hcast]; exact StoppedReference.stoppedWeights (k:=k) (r:=u) H.adm.L_odd (by omega) hbox hshape
  have hbound := hdec q hq T S (b j) k m hKr hFlow hImage hfloor hside hdiv hlo hhi f hsep
  have hcov := StoppedReference.reference_eq_covariance (L:=Tb.side) (M:=(M:ℕ)) (k:=k) (r:=u)
    torus_ursell_eq_weighted_curvature (by omega) hM hbox hshape ha (b j)
  have hvalue := (congrArg abs hcov).trans_le hbound
  rw [he,hlevel j,abs_of_pos hpos'] at hvalue; linarith only [hvalue, hpos']

end YangMills.BranchHot
