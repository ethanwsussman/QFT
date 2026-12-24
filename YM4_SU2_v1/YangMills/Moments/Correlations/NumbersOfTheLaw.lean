import YangMills.Lattice.Kernel.HeatKernelsAndTheGreensFunctions
import YangMills.Moments.Correlations.CompletedFormsOfTheChain
import YangMills.Moments.Correlations.FactsOfAReflectionProof
import YangMills.Moments.Correlations.MeanScoresHaveMoments
noncomputable section
namespace YangMills.Construction.MomentLaw
def secondDiffMatrix {R : Type} [CommRing R] (g : (Fin 4 → R) → ℝ) (z : Fin 4 → R) (ν ν' : Fin 4) : ℝ :=
  FourDimKernel.mixedSecondDiff ν ν' g z
def planePairEntry (D : Fin 4 → Fin 4 → ℝ) (p q : CyclicFormula.OrderedDirectionPair) : ℝ :=
  -(if p.1.2 = q.1.2 then D p.1.1 q.1.1 else 0) + (if p.1.2 = q.1.1 then D p.1.1 q.1.2 else 0) +
    (if p.1.1 = q.1.2 then D p.1.2 q.1.1 else 0) - (if p.1.1 = q.1.1 then D p.1.2 q.1.2 else 0)

open PeriodicLattice.VectorClasses FourDimKernel FreeKernel.HeatKernelGreen
def torusSecondDiffNearContinuumStatement : Prop := ∃ A C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ (i j : Fin 4) (z : Fin 4 → ℤ),
    (∀ μ, |(z μ : ℝ)| ≤ (n : ℝ) / 2) → 1 ≤ intVecNorm z → |secondDiffMatrix (fun w => (greenOnVectors n w).re) z i j -
      greenHessian (castVec z) (intVecNorm z) i j| ≤ A * ((n : ℝ) ^ 4)⁻¹ + C * (intVecNorm z ^ 5)⁻¹
open MeasureTheory FreeKernel.TorusGreenSecondDiffProof

/-- Compare the heat kernels before integrating. Below the diffusive scale the
error is the sum of the images and the Gaussian approximation error. Above it
we integrate the two tails separately. -/
theorem torusSecondDiffNearContinuum_holds : torusSecondDiffNearContinuumStatement := by
  obtain ⟨C, hC, compare⟩ := LargeTime.heatKernelComparison
  refine ⟨(10368 * 64 + 1) * C + 162, 26 * C, fun n hn i j z hz hZ => ?_⟩
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩; have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have hP := Periodize.periodicSummation_holds FourierFactsAndGreenIdentities.holds n hn
  have hTI := TorusTime.torusTimeIntegrals_holds n hn i j
  have hCI := FreeKernel.HeatKernelGreen.Continuum.continuumTimeIntegrals_holds i j
  obtain ⟨hM, -, -⟩ := FourierFactsAndGreenIdentities.holds n hn
  set R := intVecNorm z
  have hrv : castVec z ≠ 0 := fun h => by
    have : intVecNorm z = 0 := by
      change FourVector.euclidNorm (castVec z) = 0
      rw [h]; simp [FourVector.euclidNorm, FourVector.inner4]
    linarith
  let f := fun t => mixedSecondDiff i j (torusHeatKernel n t) z
  let l := fun t => mixedSecondDiff i j (latticeHeatKernel4 t) z
  let g := fun t => heatHessian i j t (castVec z)
  obtain ⟨hfI, hfE⟩ := hTI z; obtain ⟨hgI, hgE⟩ := hCI (castVec z) hrv
  have hsum (t) (ht : 0 < t) := hasSum_mixedSecondDiff_translates n (fun x => hP t ht x) i j z
  have hmain (t) (ht : t ∈ Set.Ioc (0 : ℝ) ((n:ℝ)^2)) : ‖f t - (g t : ℂ)‖ ≤ 2 *
    C * ((Real.sqrt t)⁻¹ * ((Real.sqrt t + R / 2) ^ 6)⁻¹) + 10368 * (64 * C) * ((n:ℝ)^6)⁻¹ := by
    have ht0 := ht.1; rw [add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (l t) _).trans (add_le_add ?_ ((compare i j z t ht0).2.2))
    · have ha := norm_sub_term_le_of_hasSum (hsum t ht0) 0 (fun S h0 =>
        images_sum_le (Real.sqrt_nonneg t) hC hn0 hz (fun w => (compare i j _ t ht0).1) S h0)
      simpa only [smul_zero, add_zero] using ha
  have hgt (t) (ht : (n:ℝ)^2 ≤ t) : |g t| ≤ C * t ^ (-3 : ℤ) := by
    have ht0 : 0 < t := one_pos.trans_le (hn2.trans ht)
    refine (compare i j z t ht0).2.1.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]; refine inv_anti₀ (by positivity) ?_
    rw [show t ^ 3 = Real.sqrt t ^ 6 by rw [show 6 = 2 * 3 from rfl, pow_mul, Real.sq_sqrt ht0.le]]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity : 0 ≤ R / 2)) _
  have main := norm_integral_sub_integral_le hfI hgI (zero_le_one.trans hn2)
    (a := R / 2) (K := 2 * C) (c := 10368 * (64 * C) * ((n:ℝ)^6)⁻¹)
    (by positivity) (by positivity) (by positivity) hmain
    (norm_integral_torus_tail hn0 hM i j z) (norm_integral_Ioi_of_cube_bound hn0 hgt)
  rw [← hfE, hgE] at main
  have hre : secondDiffMatrix (fun w => (greenOnVectors n w).re) z i j =
      (mixedSecondDiff i j (greenOnVectors n) z).re := by
    simp only [secondDiffMatrix, mixedSecondDiff_apply, Complex.add_re, Complex.sub_re]
  rw [hre]
  refine (show |(mixedSecondDiff i j (greenOnVectors n) z).re - greenHessian (castVec z) R i j| ≤
      ‖mixedSecondDiff i j (greenOnVectors n) z - (greenHessian (castVec z) R i j : ℂ)‖ from by
    simpa using Complex.abs_re_le_norm
      (mixedSecondDiff i j (greenOnVectors n) z - (greenHessian (castVec z) R i j : ℂ))).trans
    (main.trans ?_)
  have hpow : ((R / 2) ^ 5)⁻¹ = 32 * (R ^ 5)⁻¹ := by field_simp; norm_num
  have e : ((n:ℝ)^6)⁻¹ * (n:ℝ)^2 = ((n:ℝ)^4)⁻¹ := by field_simp
  rw [hpow]
  linarith only [congrArg (C * ·) e, show 0 ≤ C * (R ^ 5)⁻¹ by positivity,
    show 0 ≤ C * ((n:ℝ)^4)⁻¹ by positivity]
end YangMills.Construction.MomentLaw
namespace YangMills.Construction
namespace MomentLaw
section
open MeasureTheory
section Torus
variable {m : ℕ} [NeZero m]
def curlVec (A : TorusFields.TorusBond m → ℝ) : EuclideanSpace ℝ (WeightedResponses.OrientedPlaquette m) :=
  WithLp.toLp 2 fun p => WeightedResponses.curl A p.1
def curlLinearMap : (TorusFields.TorusBond m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (WeightedResponses.OrientedPlaquette m) where
  toFun := curlVec
  map_add' A B := by ext p; simp [curlVec, WeightedResponses.curl_add]
  map_smul' t A := by ext p; simp [curlVec, WeightedResponses.curl_smul]
def curvatureSubspace (m : ℕ) [NeZero m] : Submodule ℝ (EuclideanSpace ℝ (WeightedResponses.OrientedPlaquette m)) :=
  LinearMap.range (curlLinearMap (m := m))
theorem curlVec_mem (A : TorusFields.TorusBond m → ℝ) : curlVec A ∈ curvatureSubspace m :=
  LinearMap.mem_range_self curlLinearMap A
open Classical in
def torusCurvatureProjection (p p' : WeightedResponses.OrientedPlaquette m) : ℝ :=
  inner ℝ (EuclideanSpace.single p (1 : ℝ)) ((curvatureSubspace m).starProjection (EuclideanSpace.single p' (1 : ℝ)))
end Torus
-- Lattice
abbrev IntPlaquette : Type := (Fin 4 → ℤ) × CyclicFormula.OrderedDirectionPair
def intBarycenter (p : IntPlaquette) : TestFunctions.EuclideanFourSpace :=
  WithLp.toLp 2 fun a => (p.1 a : ℝ) + (if a = p.2.1.1 then 1 / 2 else 0) + (if a = p.2.1.2 then 1 / 2 else 0)
def scaledWeight (L s : ℕ) (φ : TestFunctions.EuclideanFourSpace → ℝ) (p : IntPlaquette) : ℝ :=
  φ (((L : ℝ) ^ s)⁻¹ • intBarycenter p)
def plaquetteBox (b : ℕ) : Finset IntPlaquette :=
  Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(b : ℤ)) (b : ℤ)) ×ˢ Finset.univ
def IsLift {m : ℕ} (P : IntPlaquette) (p : WeightedResponses.OrientedPlaquette m) : Prop :=
  (∀ a, ((P.1 a : ℤ) : ZMod m) = p.1.1 a) ∧ P.2.1 = p.1.2
variable {L : ℕ} [NeZero L]
def baseObservable {s n : ℕ} [NeZero n] (h : WeightedResponses.PlaquetteWeight (WeightedResponses.fineSide L s n))
    (X : LevelChain L s n) : ℝ := (1 / 2) * ∑ p ∈ TorusFields.plaquettesIn (Finset.univ : Finset
    (TorusFields.TorusSite (WeightedResponses.fineSide L s n))), h p * curlNorm (chainBottom s n X) p ^ 2
end

namespace MomentPoint
open MeasureTheory
variable {Λ : MomentParameters} (S : MomentPoint Λ)
def torusCumulant : ℂ := WeightedResponses.connectedCurvature S.β
    (WeightedResponses.fineSide Λ.stepParams.side S.data.windowLevel (S.data.period Λ.stepParams.side)) fun i => S.weight i _
def cyclicLimit : ℝ := CyclicFormula.cyclicMomentFormula Λ.k S.data.fn
def halfForm (d n : ℕ) [NeZero n] (i : Fin Λ.k) (X : LevelChain Λ.stepParams.side (S.lastSeparated + d) n) : ℝ :=
  (1 / 2) * colourEval (S.supportForm S.lastSeparated (WeightedResponses.fineSide Λ.stepParams.side d n) i)
    (chainTop S.lastSeparated _ (chainDescend S.lastSeparated d n X))
    (chainTop S.lastSeparated _ (chainDescend S.lastSeparated d n X))
def completedAt (d n : ℕ) [NeZero n] (i : Fin Λ.k) (X : LevelChain Λ.stepParams.side (S.lastSeparated + d) n) : ℝ :=
  let Z := chainDescend S.lastSeparated d n X
  baseObservable (S.weight i _) Z + CompletedForms.cumulativeScores Λ.stepParams.coupling
    S.lastSeparated 0 (S.weight i) S.lastSeparated (WeightedResponses.fineSide Λ.stepParams.side d n) Z
def observableAt (s n : ℕ) [NeZero n] (i : Fin Λ.k) (X : LevelChain Λ.stepParams.side s n) : ℝ :=
  baseObservable (S.weight i _) X
end MomentPoint

open PeriodicLattice.VectorClasses in
def torusCurvatureProjectionGreenStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (p p' : WeightedResponses.OrientedPlaquette n) (P P' : IntPlaquette),
    IsLift P p → IsLift P' p' → torusCurvatureProjection p p' =
      planePairEntry (secondDiffMatrix (fun w => (greenOnVectors n w).re) (P.1 - P'.1)) P.2 P'.2
section
open MeasureTheory ProbabilityTheory
def gaussianChainCoordinatesStatement : Prop := ForAllParameters fun Λ =>
    ChainMinimum.ScaleFlowBounds Λ.stepParams.coupling Λ.table.coercivity Λ.stepParams.side Λ.stepParams.n₀

def gaussianChainFluctuationsStatement : Prop :=
  ForAllPoints fun Λ _ c _ _ =>
    ∀ (u n : ℕ) [NeZero n], 64 ≤ n → ∀ b b' : ChartBondIndex Λ.stepParams.side u n,
      |(WeightedResponses.trivialHessian Λ.stepParams.coupling Λ.stepParams.side u n)⁻¹ b b'| ≤
        2 / Λ.table.lam * Real.exp (-(2 * c * (TorusFields.supDist
          (TorusLumps.toTorusSite (n * Λ.stepParams.side) b.1.1)
          (TorusLumps.toTorusSite (n * Λ.stepParams.side) b'.1.1) : ℝ)))

open TorusFields TorusLumps WeightedResponses CyclicFormula
def freeCumulantValueStatement : Prop :=
  ForAllPoints fun Λ C _ X₀ S =>
    X₀ ≤ S.scaleCoupling → 1 ≤ S.scaleCoupling → ∀ j, j = S.data.windowLevel →
    ∀ μ : Measure (LevelChain Λ.stepParams.side j (S.data.period Λ.stepParams.side)),
    IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling j (S.data.period Λ.stepParams.side)) μ →
    |jointCumulant μ (fun i => S.observableAt j (S.data.period Λ.stepParams.side) i) - S.cyclicLimit| ≤
      |C 0| * ((Λ.stepParams.side : ℝ) ^ (-(S.data.scaleLevel : ℝ)) + S.scaleCoupling ^ (-(1 / 100 : ℝ)))

def curvatureKernelBoundsStatement : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m],
    (∀ p p' : OrientedPlaquette m, |torusCurvatureProjection p p'| ≤ 1) ∧
    ∀ (p p' : OrientedPlaquette m) (P P' : IntPlaquette), IsLift P p → IsLift P' p' →
      (∀ a, |intBarycenter P a - intBarycenter P' a| ≤ (m : ℝ) / 4) → 2 ≤ ‖intBarycenter P - intBarycenter P'‖ →
      |torusCurvatureProjection p p' - (Real.pi ^ 2 * ‖intBarycenter P - intBarycenter P'‖ ^ 4)⁻¹ *
          exteriorSquareMap (inversionMatrix (intBarycenter P - intBarycenter P')) P.2 P'.2| ≤
        C * ((‖intBarycenter P - intBarycenter P'‖ ^ 5)⁻¹ + ((m : ℝ) ^ 4)⁻¹)
end
theorem SharedEstimates.abs_prod_sub_prod_le {ι : Type} (s : Finset ι) (a b : ι → ℝ) {M δ : ℝ} (hM : 1 ≤ M)
    (hδ : 0 ≤ δ) (ha : ∀ i ∈ s, |a i| ≤ M) (hb : ∀ i ∈ s, |b i| ≤ M) (hab : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * M ^ s.card * δ := by
  simpa [Real.norm_eq_abs, mul_right_comm] using YangMills.Construction.FiniteProductEstimates.norm_prod_sub_le_relative s a b (fun _ => M) δ ha hb
    (fun i hi => (hab i hi).trans (le_mul_of_one_le_right hδ hM))
theorem SharedEstimates.fin_ne_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (c : Fin k) : c ≠ c + 1 := fun h => by
  have h2 := congrArg Fin.val (add_eq_left.mp h.symm)
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < k from hk)] at h2; simp at h2
open MeasureTheory ProbabilityTheory
def levelCumulantApproxStatement : Prop :=
  ForAllPoints fun Λ C c X₀ S => X₀ ≤ S.scaleCoupling → ∀ d : ℕ, S.lastSeparated + d = S.data.windowLevel →
    ∀ μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + d) (S.data.period Λ.stepParams.side)),
      IsCanonicalGaussian
        (levelEnergy Λ.stepParams.coupling (S.lastSeparated + d) (S.data.period Λ.stepParams.side)) μ →
    CompletedForms.AdjacentLevelFactorization Λ.stepParams.coupling Λ.table.ρA (n := S.data.period Λ.stepParams.side) μ →
    |jointCumulant μ (fun i => S.halfForm d (S.data.period Λ.stepParams.side) i) -
        jointCumulant μ (fun i =>
          S.observableAt (S.lastSeparated + d) (S.data.period Λ.stepParams.side) i)| ≤
      C 0 * Real.exp (-(c * (S.range : ℝ)))
end MomentLaw

namespace CyclicFormula
open MeasureTheory TestFunctions

theorem cyclicKernel_continuousAt {k : ℕ} [NeZero k] (hk : 2 ≤ k) (σ : Equiv.Perm (Fin k)) (v : Fin k → EuclideanFourSpace)
    (hne : ∀ i j, i ≠ j → v i ≠ v j) : ContinuousAt (cycleKernel σ) v := by
  let d (i : Fin k) (x : Fin k → EuclideanFourSpace) := x (σ i) - x (σ (i + 1))
  have hne' (i : Fin k) : d i v ≠ 0 :=
    sub_ne_zero.mpr (hne _ _ fun h => (MomentLaw.SharedEstimates.fin_ne_add_one hk i) (σ.injective h))
  have hd (i : Fin k) : Continuous (d i) := (continuous_apply _).sub (continuous_apply _)
  have hinv (i : Fin k) : ContinuousAt (fun x => inversionMatrix (d i x)) v := by
    unfold inversionMatrix
    have hden : ‖d i v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (hne' i))
    have hscalar := (continuousAt_const (y := (2 : ℝ))).div ((hd i).continuousAt.norm.pow 2) hden
    have hmat : Continuous (fun x => Matrix.vecMulVec (fun j => d i x j) (fun j => d i x j)) := by
      unfold Matrix.vecMulVec; fun_prop
    exact continuousAt_const.sub (hscalar.smul hmat.continuousAt)
  have htrace : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => exteriorSquareTrace A) := by
    unfold exteriorSquareTrace exteriorSquareMap Matrix.trace Matrix.diag; fun_prop
  unfold cycleKernel
  change ContinuousAt (fun x => (∏ c : Fin k, (Real.pi ^ 2 * ‖d c x‖ ^ 4)⁻¹) *
    exteriorSquareTrace (List.ofFn fun c => inversionMatrix (d c x)).prod) v
  have hprod : ContinuousAt (fun x => (List.ofFn fun c => inversionMatrix (d c x)).prod) v := by
    simp only [List.ofFn_eq_map]
    exact tendsto_list_prod (f := fun c x => inversionMatrix (d c x))
      (a := fun c => inversionMatrix (d c v)) (List.finRange k) fun c _ => hinv c
  refine (tendsto_finsetProd _ fun c _ => ?_).mul (htrace.continuousAt.comp hprod)
  exact ((continuousAt_const (y := Real.pi ^ 2)).mul ((hd c).continuousAt.norm.pow 4)).inv₀
    (mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 4 (norm_ne_zero_iff.mpr (hne' c))))

theorem cycleIntegrand_integrable {k : ℕ} [NeZero k] (hk : 2 ≤ k) {R d : ℝ}
    {φ : Fin k → EuclideanFourSpace → ℝ} (hd : 0 < d) (hφ : IsSeparatedLipschitzFamily R d φ) (σ : Equiv.Perm (Fin k)) :
    Integrable (fun x : Fin k → EuclideanFourSpace => (∏ i, φ i (x i)) * cycleKernel σ x) := by
  let w (x : Fin k → EuclideanFourSpace) := ∏ i, φ i (x i)
  have hw : Continuous w := continuous_finsetProd _ fun i _ =>
    (hφ.lipschitzWith_one i).continuous.comp (continuous_apply i)
  have hs (x) (hx : x ∈ tsupport w) (i) : x i ∈ tsupport (φ i) := by
    suffices h : tsupport w ⊆ (fun y : Fin k → EuclideanFourSpace => y i) ⁻¹' tsupport (φ i) from h hx
    refine closure_minimal (fun y hy => subset_tsupport (φ i) ?_) ((isClosed_tsupport _).preimage (continuous_apply i))
    exact fun h => hy (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hcompact : HasCompactSupport w :=
    (isCompact_univ_pi fun _ : Fin k => isCompact_closedBall (0 : EuclideanFourSpace) R).of_isClosed_subset
      (isClosed_tsupport w) fun x hx i _ => hφ.tsupport_subset_closedBall i (hs x hx i)
  have hc : Continuous (fun x => w x * cycleKernel σ x) := by
    refine continuous_of_tsupport fun x hx => hw.continuousAt.mul (cyclicKernel_continuousAt hk σ x ?_)
    have hm := hs x (tsupport_mul_subset_left (f := w) (g := cycleKernel σ) hx)
    exact fun i j hij => dist_pos.mp (hd.trans_le (hφ.le_dist_of_ne i j hij _ (hm i) _ (hm j)))
  exact hc.integrable_of_hasCompactSupport (hcompact.mul_right (f' := cycleKernel σ))
end CyclicFormula

namespace MomentLaw
open MeasureTheory
/-- On a finite torus with bounded flow, the marked cumulant approximates the continuum cyclic sum. -/
def finiteMomentComparisonStatement : Prop := ForAllHullPoints fun Λ C _ X S => Λ.k ≤ 8 → X ≤ S.scaleCoupling →
    ‖(S.scaleCoupling : ℂ) ^ Λ.k * S.torusCumulant - (S.cyclicLimit : ℂ)‖ ≤
      C 0 * S.scaleCoupling ^ (-(1 / 100 : ℝ)) + C 1 * (Λ.stepParams.side : ℝ) ^ (-(S.data.scaleLevel : ℝ))
end MomentLaw
end YangMills.Construction
end
