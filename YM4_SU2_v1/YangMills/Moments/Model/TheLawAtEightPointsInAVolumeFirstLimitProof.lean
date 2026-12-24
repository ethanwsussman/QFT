import YangMills.Moments.Correlations.FiniteMomentComparisonProof
import YangMills.Moments.Model.TheTopAtTheExpansion
import YangMills.Moments.Model.FiniteReferenceCalibrationAtFlowProof
import YangMills.Response.States.MomentsAndCumulantsOnGrowingTori
open MeasureTheory Filter ProbabilityTheory
open scoped Topology
noncomputable section
namespace YangMills.Construction.DensitySupply
def rescaled (L K s : ℕ) (φ : TestFunctions.EuclideanFourSpace → ℝ) (x : InfiniteLattice.AmbientSpace) : ℝ :=
  φ (WithLp.toLp 2 fun a => (L : ℝ) ^ K / (L : ℝ) ^ s * x a)
abbrev flowSequence (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) : ℝ → ℕ → ℝ := ClusterExpansionOfAStep.flowCoupling (T.stepParameters y)
def MomentPointsExist (T : RenormalizationStepParameters.ParameterAssignment) (Kr : WeightedResponses.ResponseParameters) (y : ℝ) : Prop :=
  ∀ g : ℝ, 0 < g → y ≤ (g ^ 2)⁻¹ → ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d →
    ∀ (P : LevelTestFunctions.LevelData k) (β : ℝ), P.SupAdmissible (T.stepParameters y).side R d →
      (T.stepParameters y).side * (T.stepParameters y).n₀ ≤ P.period (T.stepParameters y).side →
      WeightedResponses.IsBoundedFlow (T.stepParameters y)
        (WeightedResponses.couplingWindowTop (T.stepParameters y) g) β P.windowLevel →
      ∃ S : MomentLaw.MomentPoint ⟨T, Kr, y, g, k, R, d⟩, S.data = P ∧ S.β = β
end YangMills.Construction.DensitySupply
end

namespace YangMills.Construction.TotalDensitySystem
open LevelTestFunctions (centeredLevelData scaledFamily)
private abbrev E4 : Type := TestFunctions.EuclideanFourSpace
section CyclicFormulaScaling
variable {n : ℕ} [NeZero n]
private theorem cycleKernel_smul {r : ℝ} (hr : 0 < r) (σ : Equiv.Perm (Fin n)) (x : Fin n → E4) :
    CyclicFormula.cycleKernel σ (r • x) = ((r ^ 4) ^ n)⁻¹ * CyclicFormula.cycleKernel σ x := by
  simp only [CyclicFormula.cycleKernel, Pi.smul_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr.le, CyclicFormula.inversionMatrix_properties.2.2.1 r _ hr.ne',
    mul_pow, mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  ring

theorem cyclicMomentFormula_scaledFamily {r : ℝ} (hr : 0 < r) (c : ℝ) (f : Fin n → (Fin 4 → ℝ) → ℝ) :
    CyclicFormula.cyclicMomentFormula n (scaledFamily c r f) = c ^ n * TotalDensities.shortDistanceLimit f := by
  let φ := fun i (x : E4) => f i (WithLp.ofLp x)
  change CyclicFormula.cyclicMomentFormula n (fun i x => c * φ i (r • x)) =
    c ^ n * CyclicFormula.cyclicMomentFormula n φ
  unfold CyclicFormula.cyclicMomentFormula; rw [mul_left_comm (c ^ n)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
  let G : (Fin n → E4) → ℝ := fun z => (∏ i, φ i (z i)) * CyclicFormula.cycleKernel σ z
  have hG (x : Fin n → E4) : (∏ i, c * φ i (r • x i)) * CyclicFormula.cycleKernel σ x =
      c ^ n * (r ^ 4) ^ n * G (r • x) := by
    unfold G; rw [cycleKernel_smul hr]
    simp only [Pi.smul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  have hf : Module.finrank ℝ (Fin n → E4) = 4 * n := by rw [Module.finrank_pi_fintype]; simp [mul_comm]
  refine (integral_congr_ae (Eventually.of_forall hG)).trans ?_
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume G r (hR := hr.le),
    hf, pow_mul, smul_eq_mul, mul_assoc, ← mul_assoc ((r ^ 4) ^ n), mul_inv_cancel₀ (by positivity), one_mul]
end CyclicFormulaScaling
private theorem rescaled_scaledFamily {n : ℕ} {L K s m i : ℕ} (hL : 0 < L) (hK : K = s + m) (c : ℝ) (f : Fin n → (Fin 4 → ℝ) → ℝ) (k : Fin n) :
    DensitySupply.rescaled L K s (scaledFamily c ((2 : ℝ) ^ i / (L : ℝ) ^ m) f k) = fun x => c * TotalDensities.dyadicRescale i f k x := by
  funext x; have : 0 < (L : ℝ) := by exact_mod_cast hL
  change c * f k (((2 : ℝ) ^ i / (L : ℝ) ^ m) • (((L : ℝ) ^ K / (L : ℝ) ^ s) • x)) = c * f k ((2 : ℝ) ^ i • x)
  rw [smul_smul, hK, pow_add, mul_div_cancel_left₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
theorem ursell_scaledFamily {n : ℕ} {L K s m i : ℕ} (hL : 0 < L) (hK : K = s + m) {c : ℝ} (hc : c ≠ 0) {f : Fin n →
    (Fin 4 → ℝ) → ℝ} {ρ : Measure (InfiniteLattice.RefinedGaugeField L K)} : InfiniteLattice.smearedEnergyCumulant ρ
    (fun k => DensitySupply.rescaled L K s (scaledFamily c ((2 : ℝ) ^ i / (L : ℝ) ^ m) f k)) =
    (c : ℂ) ^ n * InfiniteLattice.smearedEnergyCumulant ρ (TotalDensities.dyadicRescale i f) := by
  unfold InfiniteLattice.smearedEnergyCumulant
  have hs (k : Fin n) (U : InfiniteLattice.RefinedGaugeField L K) :
      InfiniteLattice.smearedEnergy (fun x => c * TotalDensities.dyadicRescale i f k x) U =
      c * InfiniteLattice.smearedEnergy (TotalDensities.dyadicRescale i f k) U := by
    simp only [InfiniteLattice.smearedEnergy, smul_eq_mul, mul_finsum]
    exact finsum_congr fun p => mul_left_comm _ _ _
  simp_rw [rescaled_scaledFamily hL hK, hs]
  simpa using SchwingerFunctions.mixedCumulant_diagonal ρ
    (fun k U => InfiniteLattice.smearedEnergy (TotalDensities.dyadicRescale i f k) U) (fun _ => c) (fun _ => hc)
open InfiniteLattice PeriodicLattice MomentLaw SystemsWithFiveBounds LimitTheorem
structure LiftData : Prop where
  cover : CutoffCoverLift.Statement
  fields : FieldsAtSpacing.LinkFunctionsStatement
  wilson : WilsonWeightGaugeInvariance.statement
  prob : WilsonLaw.LiftedWilsonMeasureIsProbability
  read : FourPointCondition.torusUrsellEqWeightedCurvatureStatement
  inheritLimit : GibbsLimitInheritance.InheritanceTheorem
  identify : CutoffRepresentatives.IdentificationsHold

noncomputable def MomentBound (Λ : MomentParameters) (C C₁ X₀ : ℝ) := ∀ S : MomentPoint Λ, X₀ ≤ S.scaleCoupling →
    ‖(S.scaleCoupling : ℂ) ^ Λ.k * S.torusCumulant - (S.cyclicLimit : ℂ)‖ ≤
      C * S.scaleCoupling ^ (-(1 / 100 : ℝ)) + C₁ * (Λ.stepParams.side : ℝ) ^ (-(S.data.scaleLevel : ℝ))

open scoped Classical
private theorem torus_read (h : LiftData) {L K m : ℕ} [NeZero L] (hL : Conventions.IsAdmissibleBlockingFactor L)
    (hK : 0 < K) (hm : 0 < m) {β : ℝ} (hβ : 0 < β) {n s : ℕ} (hs : s ≤ K)
    {R d : ℝ} (hR : 0 ≤ R) (hsize : 4 * (R + 1) ≤ (L : ℝ) ^ m) {φ : Fin n → E4 → ℝ} (hφ : IsSupTestFamily R d φ) :
    smearedEnergyCumulant (liftedWilsonMeasure L m K β)
      (fun i => DensitySupply.rescaled L K s (φ i)) =
      WeightedResponses.connectedCurvature β (WeightedResponses.fineSide L K (2 * L ^ m))
        fun i => (centeredLevelData K s m φ).testWeight L i _ := by
  have hL0 := hL.pos
  have hc (i) : HasCompactSupport (DensitySupply.rescaled L K s (φ i)) :=
    ((hφ.hasCompactSupport i).comp_homeomorph (EuclideanSpace.equiv (Fin 4) ℝ).symm.toHomeomorph)
      |>.comp_homeomorph (Homeomorph.smulOfNeZero ((L:ℝ)^K / (L:ℝ)^s) (by positivity))
  refine (FamiliesOfLimits.cumulant_liftedWilson_eq h.cover h.fields h.wilson ⟨L, hL, ⟨K,hK⟩, ⟨m,hm⟩⟩ hβ _ hc).trans ?_
  refine (h.read L m K n β ((by decide : 3 ≤ 13).trans hL.2) hm _).trans ?_
  congr 1; funext i p
  refine (LevelTestFunctions.levelData_testWeight_eq_periodized (centeredLevelData K s m φ) hL.pos rfl i ?_ p).symm
  intro x hx j; have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by decide : 1 ≤ 2).trans hL.two_le
  have hxl := hφ.abs_coord_le i _ (subset_tsupport _ hx) j; change |(L : ℝ) ^ K / (L : ℝ) ^ s * x j| ≤ R at hxl
  rw [abs_mul, abs_of_pos (by positivity : 0 < (L : ℝ) ^ K / (L : ℝ) ^ s)] at hxl
  have hl : 1 ≤ (L : ℝ) ^ K / (L : ℝ) ^ s := (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hL1 hs)
  have hj := (le_mul_of_one_le_left (abs_nonneg _) hl).trans hxl
  show |x j| < ((2 * L ^ m : ℕ) : ℝ) / 2; push_cast; linarith
attribute [local irreducible] CyclicFormula.cyclicMomentFormula in
private theorem law_bound_of_state (h : LiftData) {T : RenormalizationStepParameters.ParameterAssignment} {Kr : WeightedResponses.ResponseParameters}
    {y g : ℝ} (hL : 1 < T.side) (hpts : DensitySupply.MomentPointsExist T Kr y) (hg : 0 < g) (hyg : y ≤ (g ^ 2)⁻¹) {n : ℕ} [NeZero n] (h2 : 2 ≤ n)
    (h8 : n ≤ 8) {R d c C C₁ X₀ : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (hc : 0 < c) {K s m i : ℕ} (hK : K = s + m) {β : ℝ}
    (hp : WeightedResponses.IsBoundedFlow (T.stepParameters y) (WeightedResponses.couplingWindowTop (T.stepParameters y) g) β K)
    {f : Fin n → (Fin 4 → ℝ) → ℝ} (hφ : MomentLaw.IsSupTestFamily R d (scaledFamily c ((2 : ℝ) ^ i / (T.side : ℝ) ^ m) f))
    (hr : 0 < (2 : ℝ) ^ i / (T.side : ℝ) ^ m)
    (hLad : Conventions.IsAdmissibleBlockingFactor T.side) (hK₀ : 0 < K) {v : ℕ} (hv₀ : 0 < v)
    (hv : max (4 * (R + 1)) ((T.side : ℝ) * T.n₀) ≤ (T.side : ℝ) ^ v) (hb : 0 < β)
    (hLarge : X₀ ≤ DensitySupply.flowSequence T y β s) (hρ : MomentBound ⟨T, Kr, y, g, n, R, d⟩ C C₁ X₀) :
    ‖(DensitySupply.flowSequence T y β s : ℂ) ^ n * smearedEnergyCumulant
      (liftedWilsonMeasure T.side v K β) (TotalDensities.dyadicRescale i f) - (TotalDensities.shortDistanceLimit f : ℂ)‖ ≤
      (c ^ n)⁻¹ * (C * DensitySupply.flowSequence T y β s ^ (-(1 / 100) : ℝ) + C₁ * (T.side : ℝ) ^ (-(s : ℝ))) := by
  have hL0 := zero_lt_one.trans hL
  have hs : s ≤ K := hK ▸ Nat.le_add_right _ _
  let φ := scaledFamily c ((2 : ℝ) ^ i / (T.side : ℝ) ^ m) f
  obtain ⟨hpage,hside⟩ := TotalDensities.centeredLevel_admissible hL hφ hs hR hv
  obtain ⟨S, hP, hSβ⟩ := hpts g hg hyg n h2 h8 R d hd _ β hpage hside hp
  let : NeZero T.side := ⟨hL0.ne'⟩
  have hRead := torus_read (s := s) (φ := φ) h hLad hK₀ hv₀ hb hs hR
    (le_max_left _ _ |>.trans hv) hφ
  have hu := hρ S
  obtain ⟨P,b,_⟩ := S; change P = _ at hP
  change b = _ at hSβ; subst P b
  have bound : ‖(DensitySupply.flowSequence T y β s : ℂ) ^ n * smearedEnergyCumulant
      (liftedWilsonMeasure T.side v K β) (fun i => DensitySupply.rescaled T.side K s (φ i)) -
      (CyclicFormula.cyclicMomentFormula n φ : ℂ)‖ ≤
      C * DensitySupply.flowSequence T y β s ^ (-(1 / 100) : ℝ) + C₁ * (T.side : ℝ) ^ (-(s : ℝ)) := by
    rw [hRead]; exact hu hLarge
  unfold φ at bound
  rw [ursell_scaledFamily hL0 hK hc.ne', cyclicMomentFormula_scaledFamily hr, Complex.ofReal_mul, Complex.ofReal_pow,
    mul_left_comm, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le] at bound
  exact (le_inv_mul_iff₀ (pow_pos hc n)).mpr bound

private theorem law_at_admissible_parameters (h : LiftData)
    {T : RenormalizationStepParameters.ParameterAssignment} {Kr : WeightedResponses.ResponseParameters} {y g : ℝ}
    (hPts : DensitySupply.MomentPointsExist T Kr y)
    (D : TrajectoryData.TrajectoryParameters T y) (hFit : D.Admissible) (hg : 0 < g) (hyg : y ≤ (g ^ 2)⁻¹)
    (Q : SystemsWithFiveBounds.PairSequence (T.stepParameters y).side (BoundedPair (T.stepParameters y) (2 * T.B) g))
    (S : LimitTheorem.CumulantFamily) (hQ : Q.Defines S) (n : ℕ) [NeZero n] (hn : 2 ≤ n) (h8 : n ≤ 8)
    (X : TestSpaces.SepTupleOfCard n) (Y : ℕ → TestSpaces.SepTupleOfCard n)
    (hY : ∀ i, (Y i).1 = TotalDensities.dyadicRescale i X.1)
    (law : ∀ R d : ℝ, 0 < d → ∃ C C₁ X₀ : ℝ, MomentBound ⟨T, Kr, y, g, n, R, d⟩ C C₁ X₀) :
    Tendsto (fun p => (TrajectoryData.logSlope * Real.log ((2 : ℝ) ^ p)) ^ n *
      LimitTheorem.connectedFn (centredOf S) (Y p)) atTop
      (𝓝 (TotalDensities.shortDistanceLimit X.1)) := by
  obtain ⟨e, he, hdist⟩ := TrajectoryData.couplingAtScale hFit g
  have hDr := hFit.errorMargin.admissible
  have hL : 1 < T.side := lt_of_lt_of_le (by norm_num) hDr.L_ge
  have hLr : (1 : ℝ) < (T.side : ℝ) := by exact_mod_cast hL
  have hLp := zero_lt_one.trans hLr
  obtain ⟨c, R, d, hc, hR, hd, hT⟩ := LevelTestFunctions.exists_scaling_constants X hLr.le
  obtain ⟨C, C₁, X₀, hρ⟩ := law R d hd
  have hS : Conventions.IsAdmissibleBlockingFactor T.side := ⟨hDr.L_odd, le_trans (by norm_num) hDr.L_ge⟩
  obtain ⟨V, hV, hlim⟩ := FamiliesOfLimits.cumulants_along_tori h.fields h.prob h.inheritLimit h.identify hS Q S hQ
  -- Round the dyadic magnification up to a blocking scale. The remaining
  -- factor lies between 1 / L and 1, as required by the test estimates.
  have scales (i : ℕ) : ∃ k : ℕ, (2:ℝ)^i ≤ (T.side:ℝ)^k ∧ (T.side:ℝ)^k ≤ T.side * (2:ℝ)^i := by
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)) hLr
    exact ⟨j+1, hj'.le, by rw [pow_succ']; exact mul_le_mul_of_nonneg_left hj hLp.le⟩
  choose m hm using scales
  let r (i : ℕ) := (2 : ℝ) ^ i / (T.side : ℝ) ^ m i
  have hr (i) : 1 / (T.side : ℝ) ≤ r i := by
    refine (div_le_div_iff₀ hLp (by positivity)).2 ?_; simpa only [one_mul, mul_comm (2 ^ i : ℝ)] using (hm i).2
  -- At each fixed dyadic scale the cutoff first tends to infinity.
  let F := (atTop : Filter ℕ).curry (atTop : Filter ℕ+)
  let s (p : ℕ × ℕ+) := (Q.cutoff p.2 : ℕ) - m p.1
  let x (p : ℕ × ℕ+) := DensitySupply.flowSequence T y (Q.coupling p.2) (s p)
  let z (p : ℕ × ℕ+) := smearedEnergyCumulant (liftedWilsonMeasure T.side (V p.2) (Q.cutoff p.2) (Q.coupling p.2))
    (TotalDensities.dyadicRescale p.1 X.1)
  let B (i : ℕ) := TrajectoryData.logSlope * Real.log ((2 : ℝ) ^ i)
  have hf : Tendsto Prod.fst F atTop := tendsto_fst.mono_left curry_le_prod
  have hcut := Q.tendsto_cutoff
  have hlevel : ∀ᶠ p in F, m p.1 ≤ (Q.cutoff p.2 : ℕ) :=
    eventually_curry_iff.mpr (.of_forall fun i => hcut.eventually_ge_atTop (m i))
  have hs : Tendsto s F atTop := Tendsto.curry (f := fun i l => s (i,l))
    (.of_forall fun i => (tendsto_sub_atTop_nat (m i)).comp hcut)
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hBt : Tendsto (fun p : ℕ × ℕ+ => B p.1) F atTop :=
    ((Real.tendsto_log_atTop.comp hdy).const_mul_atTop TrajectoryData.logSlope_pos).comp hf
  have hratio : Asymptotics.IsEquivalent F x (fun p => B p.1) := by
    apply Asymptotics.isEquivalent_of_tendsto_one; rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun p => norm_nonneg _) ?_ ((he.comp hdy).comp hf)
    filter_upwards [hlevel, (hdy.comp hf).eventually_gt_atTop 1] with ⟨i,l⟩ hl hi
    have h := hdist (Q.cutoff l) (Q.coupling l) (Q.pair l) (m i) hl _ hi (hm i).1 (hm i).2
    simpa only [Real.norm_eq_abs] using! h
  have hx := hratio.symm.tendsto_atTop hBt; let w := TotalDensities.shortDistanceLimit X.1
  have hz : Tendsto (fun p => (x p : ℂ) ^ n * z p) F (𝓝 (w : ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hE := (tendsto_moment_error hLr C C₁ hx hs).const_mul (c^n)⁻¹; rw [mul_zero] at hE
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hE
    have hv := (hV.comp (show Tendsto Prod.snd F atTop from tendsto_snd.mono_left curry_le_prod))
      |>.eventually_ge_atTop (2 * max (4 * (R + 1)) ((T.side : ℝ) * T.n₀))
    filter_upwards [hlevel, hx.eventually_ge_atTop X₀, hv] with ⟨i,l⟩ hl hb hv
    have hφ := hT (r i) (hr i) ((div_le_one (by positivity)).2 (hm i).1)
    have hβ : 0 < Q.coupling l := (zero_lt_one.trans_le hDr.y₁_ge).trans_le ((Q.pair l).1 0 (Nat.zero_le _))
    exact law_bound_of_state h hL hPts hg hyg hn h8 hR hd hc
      (K := Q.cutoff l) (s := s (i,l)) (m := m i) (i := i) (Nat.sub_add_cancel hl).symm
      (Q.pair l) hφ (by positivity) hS (Q.cutoff l).pos (V l).pos
      (le_of_mul_le_mul_left hv two_pos) hβ hb hρ
  -- The same asymptotic equivalence transfers the limit, even when it vanishes.
  have hscale := (hratio.pow n).smul (Asymptotics.IsEquivalent.refl (u := z))
  simp only [Pi.pow_apply, Complex.real_smul, Complex.ofReal_pow] at hscale
  have hscaled := hscale.tendsto_nhds hz; apply tendsto_ofReal_iff.mp
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_curry_iff.mp
    (hscaled.eventually (Metric.closedBall_mem_nhds _ hε))] with i hi
  have hj : Tendsto (fun l => z (i,l)) atTop
      (𝓝 ((LimitTheorem.connectedFn (centredOf S) (Y i) : ℝ) : ℂ)) := by
    dsimp only [z]; rw [← hY i]; exact hlim n hn (Y i)
  rw [Complex.ofReal_mul, Complex.ofReal_pow]
  exact Metric.isClosed_closedBall.mem_of_tendsto (hj.const_mul ((B i : ℂ)^n)) hi
theorem ShortDistanceLawAtFewPoints.holds (hG : TotalDensitiesGiveASystem.ResponseParametersToAdmissibleParameters)
    (hD : CouplingFlow.FlowEstimateExists)
    (hRet : WeightedResponses.responseReturnsStatement) (hPts : MomentLaw.momentPointsExistStatement)
    (hIn : finiteMomentComparisonStatement) (lift : LiftData) : ShortDistanceLawAtFewPoints.Statement := by
  unfold finiteMomentComparisonStatement ForAllHullPoints ForAllHullParameters at hIn
  unfold momentPointsExistStatement at hPts
  have data := hG _ (HullTrees.hullFamily_has_response (HullTrees.EventuallyInParameters.inter hIn hPts) hRet)
  refine TotalDensities.HoldsAtAdmissibleParameters.mono
    (TotalDensities.HoldsAtAdmissibleParameters.and data (TotalDensities.trajectoryData_at_admissibleSchedules hD))
    fun T y _ ⟨⟨Kr, _, hComparison, hPoints⟩, D, hFit⟩ => ?_
  refine ⟨D.floorStar, fun g hg hgFloor => ?_⟩
  have hy' : y ≤ g ^ (-2 : ℤ) := hFit.errorMargin.floor_eq.ge.trans
    (((le_max_left D.X₀ (2 ^ 10 * T.B)).trans (le_max_left _ _)).trans hgFloor)
  have hgy : y ≤ (g ^ 2)⁻¹ := by simpa only [zpow_neg, zpow_ofNat] using hy'
  constructor
  · obtain ⟨a, ha, hφ⟩ := StoppedReference.normalized; have hd : (0 : ℝ) < 6 / 5 := by norm_num
    obtain ⟨C, _, X, _, _, hC⟩ := hComparison g hg hgy 2 le_rfl (by decide) 4 _ hd
    have hPoint := hPoints g hg hgy 2 le_rfl (by decide) 4 _ hd
    have hL : 3 ≤ T.side := (by norm_num : 3 ≤ 2 ^ 16).trans hFit.errorMargin.admissible.L_ge
    exact TotalDensities.finiteReferencePair_from_point D hFit hL ha (by norm_num : (0 : ℝ) ≤ 4) Kr hφ
      hPoint C X (fun S hS => hC S (show (2 : ℕ) ≤ 8 by decide) hS)
      lift.read
  · intro Q S hQ n _ hn h8 X Y hXY
    refine law_at_admissible_parameters lift (Kr := Kr) hPoints D hFit hg hgy Q S hQ n hn h8 X Y hXY (@fun R d hd => ?_)
    obtain ⟨C, _, X₀, _, _, hC⟩ := hComparison g hg hgy n hn h8 R d hd; exact ⟨C 0, C 1, X₀, fun S => hC S h8⟩
end YangMills.Construction.TotalDensitySystem
