import YangMills.Expansion.FreeEnergy.MassOfTheFlow
import YangMills.Expansion.Observables.ResponseAlongTheFlowProof
import YangMills.Expansion.Contours.OneCouplingAtGivenParametersProof
import YangMills.Calibration.FamiliesOfIncreasingFunctions
import YangMills.Response.Contours.TheImageIsAnArrayProof
noncomputable section
namespace YangMills.ContinuumLimit
open YangMills.Construction YangMills.Construction.ResponseInTheExpansion
def Above (T : RenormalizationStepParameters.ParameterAssignment) (y β : ℝ) (K : ℕ) : Prop :=
  y ≤ β ∧ ∀ j < K, y ≤ flowCouplings (T.stepParameters y) β j

structure RunTable (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ)
    (c₅ : ℝ) : Prop where
  adm : T.Admissible
  floor : T.floorMin ≤ y
  returns : StepReturn.ExpansionReturnsAt (T.stepParameters y)
  bare : ∀ β : ℝ, y ≤ β → TorusLumps.HasExpansion (T.stepParameters y) 0 β (TorusLumps.wilsonWeight β)
  lower : ∀ {β : ℝ} {k : ℕ}, Above T y β k → ∀ {i : ℕ}, i ≤ k →
    flowCouplings (T.stepParameters y) β k - c₅ ≤ flowCouplings (T.stepParameters y) β i

def runDomain (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) (k : ℕ) : Set ℝ :=
  {β | y + 2 * T.B < β ∧ ∀ j < k, y + 2 * T.B < flowCouplings (T.stepParameters y) β j}

variable {T : RenormalizationStepParameters.ParameterAssignment} {y c₅ : ℝ}

theorem above_of_mem_domain (h : RunTable T y c₅) {β : ℝ} {k : ℕ} (hβ : β ∈ runDomain T y k) : Above T y β k := by
  have hl : y ≤ y + 2 * T.B := by linarith [h.adm.B_ge]
  exact ⟨hl.trans hβ.1.le, fun i hi => hl.trans (hβ.2 i hi).le⟩

end YangMills.ContinuumLimit
end

open Filter MeasureTheory Topology Set

namespace YangMills.ContinuumLimit
open YangMills.Construction
open TorusLumps TorusFields BlockAverages LumpContours WeightedResponses ResponseInTheExpansion

private theorem continuous_averagedKernel_coupling (p : StepParameters) {n : ℕ} [NeZero n]
    (W : (stepBlockFrame p.side n).GaugeField 0) (V : (stepBlockFrame p.side n).GaugeField 1) :
    Continuous fun x : ℝ => averagedKernel p x W V := by
  unfold averagedKernel
  refine continuous_const.mul (continuous_finsetSum _ fun b _ => continuous_finsetProd _ fun c _ => ?_)
  unfold bondKernel
  dsimp only
  have hn : Continuous TorusLumps.partitionFn := ClusterExpansionOfAStep.continuous_partitionFn
  exact ((continuous_const.mul continuous_id).mul continuous_const).rexp.div
    (hn.comp ((continuous_const.mul continuous_id).mul continuous_const)) (fun _ => (TorusLumps.KernelMass.zero_lt_partitionFn _).ne')

private theorem continuousWithinAt_chainFunctional {s : Set ℝ}
    (hL : ChainIsProbabilityLaw) {p : StepParameters} (hfit : p.Admissible)
    (a : ℝ) (ha : 0 < a) (x : ℝ → ℕ → ℝ) (t : ℕ) (hx : ∀ j < t, ContinuousWithinAt (fun b => x b j) s a) :
    ∀ (n : ℕ) [NeZero n], (∀ V, ContinuousWithinAt (fun b => chainFunctional p b (x b) t n V) s a) ∧
        ∃ C : ℝ, ∀ᶠ b in 𝓝[s] a, ∀ V, ‖chainFunctional p b (x b) t n V‖ ≤ C := by
  induction t with
  | zero =>
    intro n _; refine ⟨fun V => ?_, ⟨1, ?_⟩⟩
    · change ContinuousWithinAt (fun b => wilsonWeight b n V) s a; simp only [ChainLaw.wilsonWeight_eq_exp]
      exact (continuousWithinAt_id.neg.mul continuousWithinAt_const).rexp
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)] with b hb V
      change ‖wilsonWeight b n V‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (ChainLaw.wilsonWeight_pos _ _ _), ChainLaw.wilsonWeight_eq_exp]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hb))
        (Finset.sum_nonneg fun _ _ => TorusFields.plaquetteEnergy_nonneg V _ _ _))
  | succ t ih =>
    intro n _; obtain ⟨hg, C, hC⟩ := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj)) (n * p.side)
    let g (b : ℝ) := chainFunctional p b (x b) t (n * p.side)
    let k (b : ℝ) (W : TorusField (n * p.side)) (V : TorusField n) :=
      averagedKernel p (x b t) (readAtLevel (stepBlockFrame p.side n) 0 W) (readAtLevel (stepBlockFrame p.side n) 1 V)
    have hgm (b : ℝ) : Measurable (g b) := (hL p hfit hfit.depth_lt b (x b) t (n * p.side)).2.1
    have hkm (b : ℝ) (V : TorusField n) : Measurable fun W => k b W V := by
      have hme := (KernelMeasurability.bondKernelBorel_holds.average p (x b t) n).comp (measurable_prodMk_right (y := V))
      exact hme
    have hc := hx t (Nat.lt_succ_self t)
    have hk (W : TorusField (n * p.side)) (V : TorusField n) : ContinuousWithinAt (fun b => k b W V) s a :=
      (continuous_averagedKernel_coupling p _ _).continuousAt.comp_continuousWithinAt hc
    let B (u : ℝ) := ∑ _ : StepCosts.BaseChoice p.side n,
      ∏ _ : (stepBlockFrame p.side n).Cell × Fin 4, Real.exp (2 * |p.coupling * u|)
    have hBc : Continuous B := continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun _ _ => by fun_prop
    let M := |C| * (B (x a t) + 1)
    have bound : ∀ᶠ b in 𝓝[s] a, ∀ W V, ‖g b W * k b W V‖ ≤ M := by
      filter_upwards [hC, (hBc.continuousAt.comp_continuousWithinAt hc).tendsto.eventually_lt_const (lt_add_one _)]
        with b hb hc' W V
      rw [norm_mul]
      refine mul_le_mul ((hb W).trans (le_abs_self _)) (le_trans ?_ hc'.le) (norm_nonneg _) (abs_nonneg C)
      change ‖k b W V‖ ≤ B (x b t); unfold k B
      rw [averagedKernel_eq_sum_transition]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      obtain ⟨h₀, h₁⟩ := stepTransitionDensity_bounds p (x b t) W j V; rwa [Real.norm_eq_abs, abs_of_nonneg h₀]
    have hEq (b : ℝ) (V : TorusField n) : chainFunctional p b (x b) (t+1) n V = ∫ W, g b W * k b W V ∂fieldHaar (n*p.side) :=
      KernelImageDensity.kernelImage_eq_integral p (x b t) (chainFunctional p b (x b) t) V
    simp only [hEq]; refine ⟨fun V => ?_, ⟨M, ?_⟩⟩
    · exact continuousWithinAt_of_dominated (bound := fun _ => M)
        (Eventually.of_forall fun b => ((hgm b).mul (hkm b V)).aestronglyMeasurable) (bound.mono fun b hb =>
        Eventually.of_forall fun W => hb W V) (integrable_const M) (Eventually.of_forall fun W => (hg W).mul (hk W V))
    · filter_upwards [bound] with b hb V
      simpa using norm_integral_le_of_norm_le_const (μ := fieldHaar (n * p.side)) (Eventually.of_forall fun W => hb W V)

noncomputable def runFlow (T : RenormalizationStepParameters.ParameterAssignment) (y : ℝ) : ℕ → ℝ → ℝ :=
  fun j β => flowCouplings (T.stepParameters y) β j

theorem runFlow_zero {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ} :
    runFlow T y 0 = id := funext fun _ => rfl

variable {T : RenormalizationStepParameters.ParameterAssignment} {y c₅ : ℝ}

private theorem continuousOn_runFlow_succ (hL : ChainIsProbabilityLaw) (hA : PlaneFields.LeastActionAtPlaneField)
    (h : RunTable T y c₅) (t : ℕ) (hcont : ∀ j ≤ t, ContinuousOn (runFlow T y j) (runDomain T y j)) :
    ContinuousOn (runFlow T y (t + 1)) (runDomain T y (t + 1)) := by
  let p := T.stepParameters y
  have hp := h.adm.fits y h.floor
  obtain ⟨N₀, hN₀, hfield⟩ := CouplingUniqueness.exists_plane_field hA h.adm y
  choose U hUp hUc hUa using fun m : ℕ => hfield t (m + N₀ + 1) (by omega)
  have hn₀ (m : ℕ) : p.n₀ ≤ m + N₀ + 1 := le_trans (le_trans (le_max_right _ _) hN₀) (by omega)
  let A (m : ℕ) := actionAtLevel p.coupling p.side (t+1) Finset.univ (U m)
  have hApos (m : ℕ) : 0 < A m := (pow_pos Real.pi_pos 2).trans_le (hUa m)
  let G (m : ℕ) (b : ℝ) := chainFunctional p b (flowCouplings p b) (t+1) (m+N₀+1) (U m)
  let H (m : ℕ) (b : ℝ) := chainFunctional p b (flowCouplings p b) (t+1) (m+N₀+1) (trivialField _)
  let approx (m : ℕ) (b : ℝ) := -(Real.log (G m b) - Real.log (H m b)) / A m
  have happrox (m : ℕ) : ContinuousOn (approx m) (runDomain T y (t+1)) := fun b hb => by
    have hx (j : ℕ) (hj : j < t+1) : ContinuousWithinAt (fun β => flowCouplings p β j) (runDomain T y (t+1)) b :=
      (hcont j (Nat.lt_succ_iff.mp hj)).mono (show runDomain T y (t+1) ⊆ runDomain T y j from
        fun _ hu => ⟨hu.1, fun i hi => hu.2 i (hi.trans hj)⟩) b hb
    have hb₀ : 0 < b := zero_lt_one.trans_le (hp.y₁_ge.trans (above_of_mem_domain h hb).1)
    have hc := (continuousWithinAt_chainFunctional hL hp b hb₀ (flowCouplings p) (t+1) hx (m+N₀+1)).1
    have hpos := (hL p hp hp.depth_lt b (flowCouplings p b) (t+1) (m+N₀+1)).2.2.1
    exact (((hc (U m)).log (hpos (U m)).ne').sub
      ((hc (trivialField _)).log (hpos (trivialField _)).ne')).neg.div_const _
  have hlim : TendstoUniformlyOn approx (runFlow T y (t+1)) atTop (runDomain T y (t+1)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hC : 0 ≤ max p.E p.E₃ := hp.E₃_pos.le.trans (le_max_right _ _)
    obtain ⟨N, hN⟩ := CouplingUniqueness.centered_small_at_planeField_uniform hp hC (ε := ε / 8) (by linarith)
    refine eventually_atTop.mpr ⟨N, fun m hm b hb => ?_⟩
    have habove := above_of_mem_domain h hb
    obtain ⟨-, f, hf, -⟩ := SmallTorusCopies.hasExpansion_couplingFlow
      h.returns (h.bare b habove.1) (t+1) habove.2
    have hErr := hN f (CouplingUniqueness.isCurvatureFamily_of_coldExpansion hf)
      hf.no_curvature_term (m+N₀+1) (by omega) (U m) (hUp m)
    have hform := hf.form (m+N₀+1) (hn₀ m) (U m) (hUc m)
    have hfEq : WeightedResponses.chainFunctional p b (flowCouplings p b) (t+1) =
        (TorusLumps.couplingFlow p b (t+1)).2 := FreeEnergies.chainFunctional_flowCoupling p b (t+1)
    rw [← hfEq] at hform
    have hlog : Real.log (G m b) - Real.log (H m b) =
        -runFlow T y (t+1) b * A m + ∑ z, centered f (m+N₀+1) z (U m) := hform
    have hEq : approx m b - runFlow T y (t+1) b = -(∑ z, centered f (m+N₀+1) z (U m)) / A m := by
      unfold approx; rw [hlog]
      field_simp [(hApos m).ne']; ring
    rw [dist_comm, Real.dist_eq, hEq, neg_div, abs_neg, abs_div, abs_of_pos (hApos m)]
    linarith [CouplingUniqueness.abs_sum_centered_div_le hErr (hUa m)]
  exact hlim.continuousOn (Eventually.of_forall happrox).frequently

theorem continuousOn_runFlow (hL : ChainIsProbabilityLaw) (hA : PlaneFields.LeastActionAtPlaneField)
    (h : RunTable T y c₅) (k : ℕ) : ContinuousOn (runFlow T y k) (runDomain T y k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [runFlow_zero]; exact continuous_id.continuousOn
    | succ t => exact continuousOn_runFlow_succ hL hA h t (fun j hj => ih j (Nat.lt_succ_of_le hj))

end YangMills.ContinuumLimit
