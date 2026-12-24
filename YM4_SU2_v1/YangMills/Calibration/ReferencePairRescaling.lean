import YangMills.Moments.Correlations.MomentGeneratingFunctionRegularityProof
import YangMills.Moments.Model.FiniteReferenceCalibrationAtFlowProof
import YangMills.Moments.Correlations.OneStepOfTheMeansOfFormsProof
import YangMills.Moments.Observables.LevelsBelowATupleProof

open Filter Set MeasureTheory ProbabilityTheory
namespace YangMills.StoppedReference
open Construction PeriodicLattice TestFunctions TorusMetric WeightedResponses
open ResponseInTheExpansion FreeEnergies TorusLumps LevelTestFunctions

noncomputable def source (L M K : ℕ) (c : ℝ) (i : Fin 2) : FinePlaquetteFunction :=
  let P := centeredLevelData K K M (pair c)
  fun x => P.fn i (WithLp.toLp 2 fun a => (L : ℝ) ^ K / (L : ℝ) ^ K *
    circleRep (P.period L) (x a / (L : ℝ) ^ K - P.center a))

theorem fineSide_shift (L M k r : ℕ) : fineSide L k (2 * L^(M+r)) = fineSide L (k+r) (2 * L^M) := by
  simp only [fineSide_eq, mul_assoc, ← pow_add, add_comm r k, add_assoc]

variable {L M k r : ℕ} [NeZero L] {c : ℝ}

/-- Reuse the support, separation and weight estimates at the original physical cutoff. -/
theorem stoppedWeights (hL : Odd L) (hL' : 1 < L) (hM : 4 * (4 + 1) ≤ (L:ℝ)^M) (hφ : MomentLaw.IsSupTestFamily 4
    (6/5) (pair c)) : StoppedWeights L k (M+r) (6/5 * (L:ℝ)^r) (source L M (k+r) c) := by
  let P := centeredLevelData (k+r) (k+r) M (pair c)
  have ha : P.SupAdmissible L 4 (6/5) := supAdmissible_centeredLevelData hL' hφ le_rfl (by norm_num) hM
  have hn : fineSide L k (2 * L^(M+r)) = P.period L * L ^ (k+r) := (fineSide_shift ..).trans (fineSide_eq ..)
  have heq {u N : ℕ} (hu : u ≤ k) (h : fineSide L u N = fineSide L k (2 * L^(M+r))) : N = P.sideAt L u := by
    apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < L ^ u); rw [← fineSide_eq, h, hn]
    change P.period L * L ^ (k+r) = P.period L * L ^ (k+r-u) * L ^ u
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  refine ⟨fun i => MomentLaw.weightNorm_testWeight_le_one ha
    (show k ≤ P.scaleLevel from Nat.le_add_right ..) i hn, ?_, ?_⟩
  · intro u hu N _ h i; have hN := heq hu.le h
    subst N
    have hcard := MomentLaw.card_supportSites_le hL ha (show u ≤ P.scaleLevel from hu.le.trans (Nat.le_add_right ..)) i
    apply hcard.trans; change (2 * |(4:ℝ)| + 5)^4 * (L:ℝ)^(4 * (k+r-u)) ≤ _
    rw [pow_mul', ← mul_pow, show k+r-u = r + (k-u) by omega, pow_add]; apply pow_le_pow_left₀ (by positivity)
    rw [abs_of_pos (by norm_num : 0 < (4:ℝ))]; nlinarith only [show 0 ≤ (L:ℝ)^r * (L:ℝ)^(k-u) by positivity]
  · intro u hu N _ h; have hN := heq hu h
    subst N; intro i j hij w hw z hz
    have hs := supportSites_dist hL ha (show u+1 ≤ k+r by omega) i j hij w hw z hz
    change (6/5:ℝ)/2 * (L:ℝ)^(k+r-(u+1)) - 1 ≤ _ at hs
    rw [show k+r-(u+1) = r + (k-1-u) by omega, pow_add] at hs; linarith only [hs]

theorem reference_eq_covariance (hU : FourPointCondition.torusUrsellEqWeightedCurvatureStatement)
    (hL : 3 ≤ L) (hm : 1 ≤ M) (hM : 4 * (4 + 1) ≤ (L:ℝ)^M)
    (hφ : MomentLaw.IsSupTestFamily 4 (6/5) (pair c)) (hc : 0 < c) (β : ℝ) :
    let N := 2 * L^(M+r)
    let h (i : Fin 2) := fineWeight (source L M (k+r) c i) (fineSide L k N)
    c^2 * referenceResponse L M (k+r) β =
      cov[curvatureObservable (h 0), curvatureObservable (h 1); wilsonLaw β (fineSide L k N)] := by
  classical
  intro N h
  let m := fineSide L k N; let μ := WeightedResponses.wilsonLaw β m
  let O (i : Fin 2) := curvatureObservable (h i)
  let W (n : ℕ) [NeZero n] := connectedCurvature β n fun i => fineWeight (source L M (k+r) c i) n
  have he : W m = W (fineSide L (k+r) (2 * L^M)) := by
    have hm' : m = fineSide L (k+r) (2 * L^M) := fineSide_shift ..
    congr 1
  have hw : W m = (c^2:ℝ) * SchwingerFunctions.connectedSchwinger L M (k+r) β (fixedReferenceTests L M) := by
    rw [he, ← SchwingerFunctions.connectedSchwinger_two_scale _ _ _ _ _ _ hc]
    change _ = torusUrsellFunction L M (k+r) β _; rw [hU _ _ _ _ _ hL hm]; dsimp only [W]
    congr 1; funext i p
    exact TotalDensities.finiteReferencePair_weight (u:=0) (by omega : 1 < L) (Nat.zero_le (k+r)) hM hφ i p
  have hcov : c^2 * referenceResponse L M (k+r) β = (Cumulants.mixedCumulant μ O).re := by
    change _ = (W m).re
    rw [hw, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re]; rfl
  let : IsProbabilityMeasure μ := _root_.YangMills.Construction.QuaternionWilson.wilsonLaw_isProbabilityMeasure β
  have hO (i : Fin 2) : Probability.IsBoundedRealRV (O i) := YangMills.SharedProofs.isBoundedRealRV_curvatureObservable _
  change _ = cov[O 0,O 1; μ]
  rw [hcov, Cumulants.mixedCumulant_fin_two_eq_covariance hO, Complex.ofReal_re]
  exact (covariance_eq_sub (memLp_curvature (h 0)) (memLp_curvature (h 1))).symm

end YangMills.StoppedReference
