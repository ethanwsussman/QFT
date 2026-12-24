import YangMills.Expansion.Observables.MeanGivenTheStateOfAStepProof
namespace YangMills.Construction.CellWindows
open MeasureTheory
section
open YangMills.Construction.TorusFields YangMills.Construction.TorusLumps YangMills.Construction.RenormalizationStepParameters YangMills.Construction.StepSettings YangMills.Construction.WeightedResponses YangMills.Construction.ResponseInTheExpansion YangMills.Construction.ClusterExpansionOfAStep YangMills.Construction.FreeEnergies
private theorem mul_exp_le_of_log_le {D Z C l E Cf N : ℝ} {M : ℕ} (hM : (M : ℝ) = N) (hN : 0 ≤ N) (hZ : 0 < Z)
    (hb : Real.log D - (C + 6 * l) * N ≤ Real.log Z) (hl : 0 ≤ l) (hE : 0 ≤ E)
    (hCf : Cf = |C| + Real.log 2 + 2 * E + 6) : D * 2 ^ M * Real.exp (2 * E * M) ≤ Z * Real.exp (Cf * (1 + l) * N) := by
  -- The exponential of the log majorizes D even for a nonpositive input.
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.le_exp_log D) (by positivity : (0 : ℝ) ≤ 2 ^ M))
    (Real.exp_nonneg (2 * E * M))).trans ?_
  have hpow : (2 : ℝ) ^ M = Real.exp (M * Real.log 2) := by rw [Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [hpow, hM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log hZ, ← Real.exp_add, Real.exp_le_exp]
  have hcoef : C + 6 * l + Real.log 2 + 2 * E ≤ Cf * (1 + l) := by
    rw [hCf]; have hlog := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    linarith only [le_abs_self C, mul_nonneg (by positivity : 0 ≤ |C| + Real.log 2 + 2 * E) hl]
  linarith only [hb, mul_le_mul_of_nonneg_right hcoef hN]

noncomputable def stageLabelScore {ℓ : StepParameters} {T : StageTower ℓ} {k n : ℕ} [NeZero n]
    (s : (T.stage k).labels.Ω → ℝ) (q : StageState T k n) : ℝ := ∑ i : q.2.1, s (q.2.2 i)
theorem measurable_stageLabelScore {ℓ : StepParameters} {T : StageTower ℓ} {k n : ℕ} [NeZero n]
    {s : (T.stage k).labels.Ω → ℝ} (hs : Measurable s) : Measurable (stageLabelScore (T := T) (k := k) (n := n) s) := by
  have h : Measurable fun p : (Σ Y : Finset (TorusSite n), (Y → (T.stage k).labels.Ω)) =>
      ∑ i : p.1, s (p.2 i) := MeasurableFibres.measurable_sigma_of_forall fun Y => by
    change Measurable (fun ω : Y → (T.stage k).labels.Ω => ∑ i : Y, s (ω i))
    exact Finset.measurable_fun_sum _ fun i _ => hs.comp (measurable_pi_apply i)
  exact h.comp measurable_snd
theorem stageLabelScore_expMoment_le {Tb : ParameterAssignment} {y β C : ℝ}
    {T : StageTower (Tb.stepParameters y)} {k n : ℕ} [NeZero n] {s : (T.stage k).labels.Ω → ℝ}
    (hDens : StageDensity.stageStateDensityAt Tb y)
    (hfit : (Tb.stepParameters y).Admissible) (hT : IsTowerAtParameters Tb y T β k)
    (hmarks : T.MarksMeasurable) (hn : IsBlockTorusSide (Tb.stepParameters y) n)
    (hfl : 4 * (Tb.stepParameters y).n₀ + 2 ^ 16 ≤ clusterRange (T.stage k).coupling)
    (hprice : PriceBoundsScore (Tb.stepParameters y) (T.stage k).coupling (T.stage k).labels
      (T.stage k).clusterFactor (T.stage k).siteDensity s)
    (hZ : 0 < torusPartition (Tb.stepParameters y) β k n)
    (hb : Real.log (flowFunctionalAtTrivial (Tb.stepParameters y) β k n) -
      (C + 6 * Real.log (flowCoupling (Tb.stepParameters y) β k)) * (n : ℝ) ^ 4 ≤
      Real.log (torusPartition (Tb.stepParameters y) β k n)) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (stageLabelScore s (stageState T k n u))) ∂(markedSampleLaw T β k n) ≤
      ENNReal.ofReal (Real.exp ((|C| + Real.log 2 + 2 * (Tb.stepParameters y).E + 6) *
        (1 + Real.log (flowCoupling (Tb.stepParameters y) β k)) * (n : ℝ) ^ 4)) := by
  have hstep := hT.onFamily k le_rfl
  obtain ⟨⟨hc, hh⟩, -, -⟩ := hstep.isStep
  have hx := hfit.y₁_ge.trans hstep.le_coupling
  have hflow : 1 ≤ flowCoupling (Tb.stepParameters y) β k := by
    change 1 ≤ (couplingFlow (Tb.stepParameters y) β k).1; rwa [← (hT.coupling_eq k (Nat.le_succ k))]
  have hup := TorusLumps.scoredHullMass_le _ _ _ _ _ _ _ _ _ s hfit hfit.E_ge (lt_of_lt_of_le zero_lt_one hx) hfl hc hh hprice n hn
  let G := fun q : StageState T k n => ENNReal.ofReal (Real.exp (stageLabelScore s q))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_stageLabelScore hprice.borel))
  have hW (W : TorusField n) : (open Classical in ∑ Y ∈ Finset.univ.filter
    (IsHullState (Tb.stepParameters y) (clusterRange (T.stage k).coupling) W), ∫⁻ ω, G (W, ⟨Y, ω⟩) *
    ENNReal.ofReal ((T.stage k).labelWeight n W Y ω) ∂(Measure.pi fun _ : Y => (T.stage k).labels.μ)) ≤
    ENNReal.ofReal ((T.stage k).functional n (trivialField n) * 2 ^ Fintype.card (TorusSite n) *
    Real.exp (2 * (Tb.stepParameters y).E * Fintype.card (TorusSite n))) := by
    refine le_trans (le_of_eq ?_) (hup W)
    refine Finset.sum_congr rfl fun Y _ => lintegral_congr fun ω => ?_
    dsimp only [G, stageLabelScore]; rw [ENNReal.ofReal_mul' (Real.exp_nonneg _), mul_comm]
  have hcard : ((Fintype.card (TorusSite n) : ℕ) : ℝ) = (n : ℝ) ^ 4 := by simp [TorusSite, ZMod.card]
  have hnum := mul_exp_le_of_log_le hcard (by positivity) hZ hb (Real.log_nonneg hflow)
    (by linarith [hfit.E_ge] : 0 ≤ (Tb.stepParameters y).E) rfl
  have htriv : (T.stage k).functional n (trivialField n) = flowFunctionalAtTrivial (Tb.stepParameters y) β k n :=
    (hT.stage_functional_eq k (by omega)).symm ▸ rfl
  rw [← htriv] at hnum
  have hZ0 : ENNReal.ofReal (torusPartition (Tb.stepParameters y) β k n) ≠ 0 := by simpa using hZ
  apply (ENNReal.mul_le_mul_iff_right hZ0 ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hZ.le]; refine (hDens T β k n hT hmarks hn G hG).le.trans ?_
  exact (lintegral_mono hW).trans (by simpa using ENNReal.ofReal_le_ofReal hnum)
theorem integrable_exp_and_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℝ} {A : ℝ}
    (hf : Measurable fun u => Real.exp (F u)) (hI : ∫⁻ u, ENNReal.ofReal (Real.exp (F u)) ∂μ ≤ ENNReal.ofReal
    (Real.exp A)) : Integrable (fun u => Real.exp (F u)) μ ∧ (∫ u, Real.exp (F u) ∂μ) ≤ Real.exp A := by
  have hnn : ∀ᵐ u ∂μ, 0 ≤ Real.exp (F u) := Filter.Eventually.of_forall fun u => (Real.exp_pos _).le
  constructor
  · refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]; exact hI.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hI

-- Points
variable {N : ℕ} [NeZero N]
theorem exists_supDist_near (s : ℕ) (K : Finset (TorusSite N)) {y z : TorusSite N} (hy : y ∈ K)
    (hj : ChainConnected s K y z) : ∀ t, t ≤ _root_.YangMills.Construction.TorusFields.supDist y z → ∃ w ∈ K, t ≤ _root_.YangMills.Construction.TorusFields.supDist y w ∧ _root_.YangMills.Construction.TorusFields.supDist y w ≤ t + s := by
  unfold ChainConnected at hj
  induction hj with
  | refl =>
    intro t ht; have h0 := TorusFields.supDist_self y
    exact ⟨y, hy, ht, by omega⟩
  | @tail b c _ step ih =>
    intro t ht
    if h : t ≤ TorusFields.supDist y b then exact ih t h else ?neg
    · obtain ⟨_, hc, hbc⟩ := step; have h3 := TorusFields.supDist_triangle y b c
      exact ⟨c, hc, ht, by omega⟩
end
open StepSettings RenormalizationStepParameters StepGas StepReturn StepFloors TorusLumps TorusFields WeightedResponses StageDensity
open scoped Classical
-- Live
variable {P : StepParameters} (T : StageTower P)
private noncomputable def deadIndicator (w n : ℕ) [NeZero n] (q : StageState T w n) : ENNReal :=
  if IsLiveState P (T.stage w).coupling (T.stage w).labelWeight q.1 q.2.1 q.2.2 then 0 else 1
private theorem measurable_deadIndicator (w n : ℕ) [NeZero n] (hb : IsBlockTorusSide P n)
    (hexp : HullExpansion P (T.stage w).depth (T.stage w).coupling (T.stage w).functional (T.stage w).density
      (T.stage w).labels (T.stage w).labelWeight (T.stage w).clusterFactor (T.stage w).siteDensity) :
    Measurable (deadIndicator T w n) := MeasurableFibres.measurable_prod_sigma fun Y => by
  exact Measurable.ite (measurableSet_isLiveState Y (hexp.borel n hb Y).1) measurable_const measurable_const
theorem ae_live_of_stage_density (β : ℝ) (k n : ℕ) [NeZero n] (hb : IsBlockTorusSide P n)
    (hrow : HullExpansion P (T.stage k).depth (T.stage k).coupling (T.stage k).functional
      (T.stage k).density (T.stage k).labels (T.stage k).labelWeight
      (T.stage k).clusterFactor (T.stage k).siteDensity)
    (hst : Measurable (stageState T k n))
    (hZ : (0 : ℝ) < ∫ W, wilsonWeight β (fineSide P.side k n) W ∂(fieldHaar (fineSide P.side k n)))
    (hd : ∀ G : StageState T k n → ENNReal, Measurable G → ENNReal.ofReal (∫ W, wilsonWeight β (fineSide P.side k n) W
          ∂(fieldHaar (fineSide P.side k n))) *
        ∫⁻ u, G (stageState T k n u) ∂(markedSampleLaw T β k n) =
      ∫⁻ W, (open Classical in
        ∑ Y ∈ Finset.univ.filter (IsHullState P (clusterRange (T.stage k).coupling) W),
          ∫⁻ ω, G (W, ⟨Y, ω⟩) * ENNReal.ofReal ((T.stage k).labelWeight n W Y ω)
            ∂(Measure.pi fun _ : Y => (T.stage k).labels.μ)) ∂(fieldHaar n)) :
    ∀ᵐ d ∂(markedSampleLaw T β k n), IsLiveState P (T.stage k).coupling (T.stage k).labelWeight
        (stageState T k n d).1
        (stageState T k n d).2.1 (stageState T k n d).2.2 := by
  have hm := measurable_deadIndicator T k n hb hrow
  have hz : (∫⁻ u, deadIndicator T k n (stageState T k n u) ∂(markedSampleLaw T β k n)) = 0 := by
    refine (mul_eq_zero.mp ((hd (deadIndicator T k n) hm).trans ?_)).resolve_left (by simpa using hZ)
    refine (lintegral_congr fun W => ?_).trans lintegral_zero; refine Finset.sum_eq_zero fun Y hY => ?_
    have hH : IsHullState P (clusterRange (T.stage k).coupling) W Y := (Finset.mem_filter.mp hY).2
    refine (lintegral_congr fun ω => ?_).trans lintegral_zero; unfold deadIndicator
    by_cases hp : 0 < (T.stage k).labelWeight n W Y ω
    · rw [if_pos ⟨hH, hp⟩, zero_mul]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hp), mul_zero]
  filter_upwards [(lintegral_eq_zero_iff (hm.comp hst)).mp hz] with d hd0
  by_contra hcon
  have h1 : deadIndicator T k n (stageState T k n d) = 1 := if_neg hcon; exact one_ne_zero (h1.symm.trans hd0)

end YangMills.Construction.CellWindows
