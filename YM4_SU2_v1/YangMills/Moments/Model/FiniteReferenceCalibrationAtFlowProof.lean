import YangMills.Moments.Model.TheCyclicFormulaAtSeparatedTuplesProof
import YangMills.Moments.Correlations.ObservablesOfTheExpansionCoincide
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMills.Moments.FixedReferenceBump
import YangMills.Moments.Correlations.ReferenceBumpAtTheScaleProof
import YangMills.Moments.Model.TheCouplingsGiveTheWindow

namespace YangMills.Construction.LevelTestFunctions
open TestFunctions TorusMetric

/-- Read periodized tests supported strictly inside one centered period. -/
theorem periodize_proj_eq_circleRep {P : ℝ} (hP : 0 < P)
    (f : (Fin 4 → ℝ) → ℝ) (hf : ∀ y, f y ≠ 0 → ∀ i, |y i| < P / 2) (x : Fin 4 → ℝ) :
    periodize P f (torusProj P x) = f (fun i => circleRep P (x i)) := by
  let y : Fin 4 → ℝ := fun i => circleRep P (x i)
  have hxy : torusProj P x = torusProj P y := funext fun i => (coe_circleRep P (x i)).symm
  rw [hxy, periodize_torusProj, periodicSum, tsum_eq_single 0]
  · rw [show latticeTranslate P (0 : Fin 4 → ℤ) = 0 by ext i; simp [latticeTranslate], add_zero]
  · intro b hb; by_contra hnot
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    have hne : (y + latticeTranslate P b) i ≠ y i := by change b i ≠ 0 at hi; simp [latticeTranslate, hP.ne', hi]
    have hbig := period_le_abs_add (c := P) (u := (y + latticeTranslate P b) i) (v := y i)
      (congrFun (torusProj_add_latticeTranslate P y b) i) hne
    have hy : |y i| ≤ P / 2 := abs_circleRep_le_half hP _
    linarith [hf _ hnot i]

/-- Read a centered level test at the plaquette barycenter of its physical torus. -/
theorem levelData_testWeight_eq_periodized {k L : ℕ} (Q : LevelData k) (hL : 0 < L) (hQ : Q.center = 0) (i : Fin k)
    (hs : ∀ y : Fin 4 → ℝ,
      Q.fn i (WithLp.toLp 2 (fun j => (L : ℝ) ^ Q.windowLevel / (L : ℝ) ^ Q.scaleLevel * y j)) ≠ 0 →
      ∀ j, |y j| < (Q.period L : ℝ) / 2)
    (p : TorusFields.TorusPlaquette (WeightedResponses.fineSide L Q.windowLevel (2 * L ^ Q.sideExponent))) :
    Q.testWeight L i _ p = WeightedResponses.testWeight L Q.windowLevel Q.sideExponent
      (periodize (PeriodicLattice.torusSide L Q.sideExponent) (fun y : Fin 4 → ℝ =>
        Q.fn i (WithLp.toLp 2 (fun j => (L : ℝ) ^ Q.windowLevel / (L : ℝ) ^ Q.scaleLevel * y j)))) p := by
  have hside : ((Q.period L : ℕ) : ℝ) = PeriodicLattice.torusSide L Q.sideExponent := by
    simp [LevelData.period, PeriodicLattice.torusSide]
  have hp : 0 < (Q.period L : ℝ) := by rw [hside]; exact mul_pos (by norm_num) (pow_pos (by exact_mod_cast hL) _)
  unfold WeightedResponses.testWeight WeightedResponses.plaquetteBarycenterAt LevelData.testWeight
  rw [← hside, periodize_proj_eq_circleRep hp _ hs, hQ]; simp [barycenterCoord]

end YangMills.Construction.LevelTestFunctions

open MeasureTheory
namespace YangMills.Construction.SchwingerFunctions
open PeriodicLattice Cumulants

/-- Invertible coordinate rescalings act directly on the logarithmic generating
function. In particular this requires no separate boundedness or support estimates. -/
theorem mixedCumulant_diagonal {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ) (a : Fin n →
    ℝ) (ha : ∀ i, a i ≠ 0) : mixedCumulant ν (fun i ω => a i * X i ω) = (∏ i, (a i : ℂ)) * mixedCumulant ν X := by
  let F := fun t : Fin n → ℂ => Complex.log (momentGeneratingFunction ν X t)
  let e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.piCongrRight fun i =>
      Units.mk0 (a i : ℂ) (by exact_mod_cast ha i) • ContinuousLinearEquiv.refl ℂ ℂ
  have hm : (fun t : Fin n → ℂ => Complex.log (momentGeneratingFunction ν (fun i ω => a i * X i ω) t)) =
      F ∘ e := funext fun t => by
    apply congrArg Complex.log; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    apply congrArg Complex.exp; refine Finset.sum_congr rfl fun i _ => ?_
    change t i * _ = ((a i : ℂ) * t i) * _; rw [Complex.ofReal_mul]; ring
  have he (i : Fin n) : e (Pi.single i 1) = (a i : ℂ) • Pi.single i 1 := funext fun j => by
    change (a j : ℂ) * (Pi.single i (1 : ℂ) : Fin n → ℂ) j = _
    by_cases h : j = i <;> simp [h]
  have hComp := e.iteratedFDerivWithin_comp_right F
    (s := (Set.univ : Set (Fin n → ℂ))) uniqueDiffOn_univ (Set.mem_univ (e 0)) n
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ, map_zero] at hComp
  unfold mixedCumulant; rw [hm, hComp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℂ n F 0 (fun i => e (Pi.single i 1)) = _
  simp_rw [he]; exact (iteratedFDeriv ℂ n F 0).map_smul_univ (fun i => (a i : ℂ)) (fun i => Pi.single i 1)

theorem connectedSchwinger_two_scale (L m K : ℕ) (β a : ℝ) (f : Fin 2 → FourTorus L m → ℝ) (ha : 0 < a) :
    connectedSchwinger L m K β (fun i x => a * f i x) = ((a ^ 2 : ℝ) : ℂ) * connectedSchwinger L m K β f := by
  have hsmear (i : Fin 2) (U : Bond L m (K : ℤ) → Matrices.ComplexMatrix2) :
      smearedObservable (fun x => a * f i x) U = a * smearedObservable (f i) U := by
    simp only [smearedObservable, smul_eq_mul, mul_finsum]; exact finsum_congr fun _ => mul_left_comm _ _ _
  unfold connectedSchwinger gibbsCumulant; simp_rw [hsmear]
  simpa using mixedCumulant_diagonal (wilsonGibbsMeasure L m K β)
    (fun i => smearedObservable (f i)) (fun _ => a) (fun _ => ha.ne')
end YangMills.Construction.SchwingerFunctions

namespace YangMills.Construction.TrajectoryData
open Filter Set Topology

/-- At each small aligned distance the relative error gives both the requested
coupling floor and a positive cap uniform over the bounded runs. -/
theorem alignedDistance_uniform_coupling_range {T : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
    (D : TrajectoryParameters T y) (hFit : D.Admissible) (g X : ℝ) : ∃ d₀ ∈ Ioc (0 : ℝ) (1 / 40), ∀ u : ℕ,
      let d := (6 / 5 : ℝ) * PeriodicLattice.meshSize T.side (u : ℤ)
      d ∈ Ioc (0 : ℝ) d₀ → ∃ cap > (0 : ℝ), ∀ K β, 2 ≤ K → u ≤ K →
      β ∈ D.boundedRuns K g → X ≤ D.coupling β (K - u) ∧ D.coupling β (K - u) ≤ cap := by
  obtain ⟨e, he, hdist⟩ := couplingAtScale hFit g
  have hL : 6 / 5 ≤ (T.side : ℝ) := by
    have h : (2:ℝ)^16 ≤ T.side := by exact_mod_cast hFit.errorMargin.admissible.L_ge
    linarith
  have hlow := (tendsto_mul_log_inv (half_pos logSlope_pos)).eventually_ge_atTop X
  have herr := (he.comp tendsto_inv_nhdsGT_zero).eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨b, hb, hgood⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp (hlow.and herr)
  refine ⟨min b (1 / 40), ⟨lt_min hb (by norm_num), min_le_right _ _⟩, ?_⟩
  intro u d hd
  have hd1 : d < 1 := hd.2.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨hl, he'⟩ := hgood (show d ∈ Ioc 0 b from ⟨hd.1, hd.2.trans (min_le_left _ _)⟩)
  have hp' : 0 < logSlope * Real.log (1 / d) := mul_pos logSlope_pos (Real.log_pos (by rwa [one_div, one_lt_inv₀ hd.1]))
  refine ⟨3 / 2 * (logSlope * Real.log (1 / d)), mul_pos (by norm_num) hp', fun K β hK hu hp => ?_⟩
  have hmul : (T.side : ℝ)^u * d = 6 / 5 := by
    have hpos : 0 < (T.side : ℝ) := by linarith
    dsimp [d, PeriodicLattice.meshSize]; rw [zpow_neg, zpow_natCast]; field_simp
  have hx := hdist K β hp u hu (1/d) (by rw [one_div, one_lt_inv₀ hd.1]; exact hd1)
    ((div_le_iff₀ hd.1).mpr (by rw [hmul]; norm_num))
    (by rw [← mul_div_assoc, mul_one]; exact (le_div_iff₀ hd.1).mpr (hmul.le.trans hL))
  rw [show e (1 / d) = e d⁻¹ by rw [one_div]] at hx; obtain ⟨h1,h2⟩ := abs_le.mp (hx.trans he'.le)
  have hlo := (le_div_iff₀ hp').mp (show (1 / 2 : ℝ) ≤
    D.coupling β (K - u) / (logSlope * Real.log (1 / d)) by linarith only [h1])
  exact ⟨hl.trans (by convert hlo using 1; ring), (div_le_iff₀ hp').mp (by linarith only [h2])⟩

end YangMills.Construction.TrajectoryData

namespace YangMills.Construction.MomentLaw

theorem positivePair_lower_of_normalized_comparison {u : ℂ} {x cap main err lower : ℝ}
    (hx : 0 < x) (hcap : x ≤ cap) (hlower : 0 ≤ lower) (hmain : lower ≤ main)
    (herror : ‖(x ^ 2 : ℝ) * u - main‖ ≤ err) (herr : err ≤ lower / 2) : lower / (2 * cap ^ 2) ≤ u.re := by
  have hcap0 : 0 < cap := hx.trans_le hcap
  have hre := (Complex.abs_re_le_norm ((x ^ 2 : ℝ) * u - main)).trans herror
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hb : lower / 2 ≤ x ^ 2 * u.re := by linarith [(abs_le.mp hre).1]
  have hu : 0 ≤ u.re := nonneg_of_mul_nonneg_right ((div_nonneg hlower (by norm_num)).trans hb) (sq_pos_of_pos hx)
  apply (div_le_iff₀ (by positivity : 0 < 2 * cap ^ 2)).2
  nlinarith only [hb, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hcap 2) hu]

end YangMills.Construction.MomentLaw


namespace YangMills.Construction
open Filter MeasureTheory TestFunctions TopAux.NonemptyTestClasses
open scoped Topology

open CyclicFormula in
theorem cyclicReferencePair_pos {a : ℝ} (ha : 0 < a) : 0 < CyclicFormula.cyclicMomentFormula 2
      (fun i x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x)) := by
  let j : Fin 2 → Fin 4 := ![0, 2]
  let r : ℝ := 6 / 5
  have hr : 0 < r := by norm_num [r]
  let v (i : Fin 2) : EuclideanFourSpace := WithLp.toLp 2 (lineCentre r (j i))
  refine TotalDensities.positive_bump_cycle le_rfl v hr ha
    (fun _ _ hij => (bumpQuadruple_comp_mem hr j (by decide)).1.2 hij)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; decide⟩) ?_
  intro x _ hne σ
  refine TotalDensities.cycleKernel_pos_of_common_reflection le_rfl (by decide) σ x hne
    (x (σ 0) - x (σ 1)) (fun i => ?_)
  fin_cases i
  · rfl
  · simpa only [neg_smul, one_smul, neg_sub] using!
      inversionMatrix_properties.2.2.1 (-1) (x (σ 0) - x (σ 1)) (by norm_num)

/-- Both errors vanish as the coupling and the number of remaining steps
grow, with no restriction on their relative rates. -/
theorem tendsto_moment_error {ι : Type*} {l : Filter ι} {x : ι → ℝ} {s : ι → ℕ}
    {L : ℝ} (hL : 1 < L) (A B : ℝ) (hx : Tendsto x l atTop) (hs : Tendsto s l atTop) :
    Tendsto (fun j => A * x j ^ (-(1 / 100 : ℝ)) + B * L ^ (-(s j : ℝ))) l (𝓝 0) := by
  have ha := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 100)).comp hx
  have hb := ((tendsto_pow_atTop_atTop_of_one_lt hL).comp hs).inv_tendsto_atTop
  simpa only [Real.rpow_neg (zero_le_one.trans hL.le), Real.rpow_natCast, Function.comp_apply,
    Pi.inv_apply, mul_zero, add_zero] using (ha.const_mul A).add (hb.const_mul B)

theorem finiteReferencePair_error_cutoffs {L : ℕ} (hL : 1 < L) (A B X : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ (X₁ : ℝ) (s₀ : ℕ), X ≤ X₁ ∧ 1 ≤ X₁ ∧ ∀ x, X₁ ≤ x → ∀ s : ℕ, s₀ ≤ s →
        A * x ^ (-(1 / 100 : ℝ)) + B * (L : ℝ) ^ (-(s : ℝ)) ≤ q / 2 := by
  have h := tendsto_moment_error (by exact_mod_cast hL : (1 : ℝ) < L) A B tendsto_fst tendsto_snd
  rw [prod_atTop_atTop_eq] at h
  obtain ⟨⟨x₀,s₀⟩, h₀⟩ := eventually_atTop.mp (h.eventually_le_const (half_pos hq))
  refine ⟨max (max X 1) x₀, s₀, (le_max_left ..).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..), fun x hx s hs => ?_⟩
  exact h₀ (x,s) ⟨(le_max_right ..).trans hx, hs⟩

end YangMills.Construction


namespace YangMills.Construction.TotalDensities
section
open MeasureTheory TestFunctions PeriodicLattice MomentLaw WeightedResponses
open TopAux.NonemptyTestClasses RenormalizationStepParameters LevelTestFunctions
/-- The level datum has the same discrete weights as the fixed test
on the larger torus. Both choices of units center the barycenter by the same integer. -/
theorem finiteReferencePair_weight {L K u m : ℕ} (hL : 1 < L) (hu : u ≤ K) {a R d : ℝ} (hm : 4 * (R + 1) ≤ (L : ℝ) ^ m)
    (hφ : IsSupTestFamily R d (fun i : Fin 2 => fun x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x)))
    (i : Fin 2) (p : TorusFields.TorusPlaquette (fineSide L (K-u) (2 * L ^ (m+u)))) : (centeredLevelData K (K-u) m
      (fun j : Fin 2 => fun x => a * bumpQuadruple (6 / 5) (![0, 2] j) (WithLp.ofLp x))).testWeight L i _ p =
    WeightedResponses.testWeight L (K-u) (m+u) (fun x => a * fixedReferenceTests L (m+u) i x) p := by
  let φ : Fin 2 → EuclideanFourSpace → ℝ := fun j x => a * bumpQuadruple (6 / 5) (![0, 2] j) (WithLp.ofLp x)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  have hM : 4 * (R + 1) ≤ (L : ℝ) ^ (m+u) := hm.trans (pow_le_pow_right₀ hL₁ (Nat.le_add_right ..))
  have hP : 0 < torusSide L (m+u) := by unfold torusSide; positivity
  have hs (x : Fin 4 → ℝ) (hx : a * bumpQuadruple (6/5) (![0,2] i) x ≠ 0) (j : Fin 4) :
      |x j| < torusSide L (m+u) / 2 := by
    have hz := hφ.abs_coord_le i (WithLp.toLp 2 x) (subset_tsupport _ hx) j; change |x j| ≤ R at hz
    unfold torusSide; linarith [show 0 < (L:ℝ)^(m+u) by positivity]
  have he : (fun x => a * fixedReferenceTests L (m+u) i x) =
      periodize (torusSide L (m+u)) (fun x => a * bumpQuadruple (6/5) (![0,2] i) x) := by
    have h : bumpQuadruple (6/5) (![0,2] i) =
        ![fixedReferenceBump, fun x => fixedReferenceBump (x - Pi.single 0 3)] i := by
      fin_cases i <;> funext x <;> norm_num [bumpQuadruple, fixedReferenceBump, scaledBump, lineCentre]
    funext x; simp only [fixedReferenceTests, h, periodize, periodicSum, tsum_mul_left]
  rw [he]; unfold WeightedResponses.testWeight WeightedResponses.plaquetteBarycenterAt
  rw [periodize_proj_eq_circleRep hP _ hs]
  change φ i (WithLp.toLp 2 fun j => (L:ℝ)^K/(L:ℝ)^(K-u) *
      circleRep ((2 * L^m:ℕ):ℝ) (barycenterCoord p j / (L:ℝ)^K - 0)) =
    φ i (WithLp.toLp 2 fun j => circleRep (torusSide L (m+u)) (barycenterCoord p j / (L:ℝ)^(K-u)))
  congr 2; funext j; have hp : 0 < (L : ℝ) ^ u := by positivity
  have hK : (L : ℝ)^K = (L : ℝ)^(K-u) * (L : ℝ)^u := by rw [← pow_add, Nat.sub_add_cancel hu]
  simp only [sub_zero, torusSide, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc]
  rw [show barycenterCoord p j / (L:ℝ)^(K-u) = barycenterCoord p j / (L:ℝ)^K * (L:ℝ)^u by
    rw [hK]; field_simp, circleRep_mul _ _ (by positivity) hp, hK]
  field_simp

private theorem finiteReferencePair_read (hUrsell : FourPointCondition.torusUrsellEqWeightedCurvatureStatement)
    {T : ParameterAssignment} {y g a R d : ℝ} (hL : 3 ≤ T.side) (Kr : ResponseParameters) (ha : 0 < a)
    (hφ : IsSupTestFamily R d (fun i : Fin 2 => fun x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x)))
    (m : ℕ+) (K u : ℕ) (hu : u ≤ K) (β : ℝ) (hm : 4 * (R + 1) ≤ (T.side : ℝ) ^ (m : ℕ))
    (S : MomentPoint ⟨T, Kr, y, g, 2, R, d⟩)
    (hS : S.data = centeredLevelData K (K - u) (m : ℕ)
      (fun i x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x))) (hβ : S.β = β) :
    S.torusCumulant = (a ^ 2 : ℝ) * SchwingerFunctions.connectedSchwinger T.side ((m:ℕ)+u) (K-u) β
      (fixedReferenceTests T.side ((m:ℕ)+u)) := by
  let : NeZero T.side := ⟨by omega⟩
  rw [← SchwingerFunctions.connectedSchwinger_two_scale _ _ _ _ _ _ ha]
  change S.torusCumulant = PeriodicLattice.torusUrsellFunction T.side ((m:ℕ)+u) (K-u) β _
  rw [hUrsell T.side ((m:ℕ)+u) (K-u) 2 β hL (m.pos.trans_le (Nat.le_add_right ..))]
  let cumulant (Q : LevelData 2) (β : ℝ) (n : ℕ) [NeZero n] : ℂ :=
    connectedCurvature β n (fun i => Q.testWeight T.side i n)
  change cumulant S.data S.β (fineSide T.side S.data.windowLevel (S.data.period T.side)) = _; rw [hS,hβ]
  have hN : fineSide T.side K (2*T.side^(m:ℕ)) = fineSide T.side (K-u) (2*T.side^((m:ℕ)+u)) := by
    simp only [fineSide_eq, mul_assoc, ← pow_add]; congr 2; omega
  trans cumulant (centeredLevelData K (K-u) (m:ℕ)
    (fun i : Fin 2 => fun x => a * bumpQuadruple (6/5) (![0,2] i) x.ofLp)) β (fineSide T.side (K-u) (2*T.side^((m:ℕ)+u)))
  · congr 1
  dsimp only [cumulant]; congr 1
  funext i p; exact finiteReferencePair_weight (by omega) hu hm hφ i p
end

open Filter Set MeasureTheory TestFunctions PeriodicLattice MomentLaw WeightedResponses
open TopAux.NonemptyTestClasses RenormalizationStepParameters TrajectoryData LevelTestFunctions
/-- The common volume threshold ensures both geometric admissibility
of the centered tests and room for the required initial torus. -/
theorem centeredLevel_admissible {n L N K s m : ℕ} {R d : ℝ} {φ : Fin n → EuclideanFourSpace → ℝ} (hL : 1 < L)
    (hφ : IsSupTestFamily R d φ) (hs : s ≤ K) (hR : 0 ≤ R) (hv : max (4 * (R + 1)) ((L : ℝ) * N) ≤ (L : ℝ) ^ m) :
    (centeredLevelData K s m φ).SupAdmissible L R d ∧ L * N ≤ (centeredLevelData K s m φ).period L := by
  refine ⟨supAdmissible_centeredLevelData hL hφ hs hR (max_le_iff.mp hv).1, ?_⟩
  have h : L * N ≤ L ^ m := by exact_mod_cast (max_le_iff.mp hv).2
  change L * N ≤ 2 * L ^ m; omega

theorem finiteReferencePair_from_point {T : ParameterAssignment} {y g a R d : ℝ}
    (D : TrajectoryParameters T y) (hFit : D.Admissible) (hL : 3 ≤ T.side)
    (ha : 0 < a) (hR : 0 ≤ R) (Kr : ResponseParameters)
    (hφ : IsSupTestFamily R d (fun i : Fin 2 => fun x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x)))
    (hPoints : ∀ (P : LevelData 2) (β : ℝ), P.SupAdmissible (T.stepParameters y).side R d →
      (T.stepParameters y).side * (T.stepParameters y).n₀ ≤ P.period (T.stepParameters y).side →
      IsBoundedFlow (T.stepParameters y) (couplingWindowTop (T.stepParameters y) g) β P.windowLevel →
      ∃ S : MomentPoint ⟨T, Kr, y, g, 2, R, d⟩, S.data = P ∧ S.β = β)
    (C : ℕ → ℝ) (X : ℝ) (hComparison : ∀ S : MomentPoint ⟨T, Kr, y, g, 2, R, d⟩, X ≤ S.scaleCoupling →
      ‖(S.scaleCoupling : ℂ) ^ 2 * S.torusCumulant - (S.cyclicLimit : ℂ)‖ ≤
        C 0 * S.scaleCoupling ^ (-(1 / 100 : ℝ)) + C 1 * (T.side : ℝ) ^ (-(S.data.scaleLevel : ℝ)))
    (hUrsell : FourPointCondition.torusUrsellEqWeightedCurvatureStatement) :
    ∃ mFloor : ℕ, BranchHot.FiniteReferencePairLowerBoundAt (T.stepParameters y) (2 * T.B) g mFloor := by
  let φ : Fin 2 → EuclideanFourSpace → ℝ := fun i x => a * bumpQuadruple (6 / 5) (![0, 2] i) (WithLp.ofLp x)
  have hL1 : 1 < T.side := by omega
  let q := CyclicFormula.cyclicMomentFormula 2 φ
  have hq : 0 < q := cyclicReferencePair_pos ha
  obtain ⟨X₁, s₀, hX, hX₁, hErr⟩ := finiteReferencePair_error_cutoffs hL1 (C 0) (C 1) X hq
  have hLr : (1 : ℝ) < T.side := by exact_mod_cast hL1
  obtain ⟨mFloor, hmFloor⟩ := pow_unbounded_of_one_lt (max (4 * (R + 1)) ((T.side : ℝ) * T.n₀)) hLr
  obtain ⟨d₀, hd₀, hBand⟩ := alignedDistance_uniform_coupling_range D hFit g X₁
  refine ⟨mFloor, d₀, hd₀, fun m hm u hδ₀ => ?_⟩
  obtain ⟨cap, hcap, hbounds⟩ := hBand u hδ₀
  refine ⟨q / (2 * cap ^ 2 * a ^ 2), by positivity, max 2 (u + s₀), fun K β hK hRun => ?_⟩
  have h2 : 2 ≤ (K : ℕ) := (le_max_left _ _).trans hK
  have hu : u ≤ (K : ℕ) := (Nat.le_add_right _ _).trans ((le_max_right _ _).trans hK)
  have hs₀ : s₀ ≤ (K : ℕ) - u := by omega
  obtain ⟨hFloor, hCeiling⟩ := hbounds K β h2 hu hRun; have hSmall := hErr _ hFloor _ hs₀
  have hm' := hmFloor.le.trans (pow_le_pow_right₀ hLr.le hm)
  obtain ⟨hPage,hSide⟩ := centeredLevel_admissible hL1 hφ (Nat.sub_le (K : ℕ) u) hR hm'
  obtain ⟨S, hS, hβ⟩ := hPoints _ β hPage hSide hRun; have hE := hComparison S
  simp only [MomentPoint.scaleCoupling, MomentPoint.coupling, MomentPoint.cyclicLimit, hS, hβ] at hE
  have hLower := MomentLaw.positivePair_lower_of_normalized_comparison (u := S.torusCumulant)
    (zero_lt_one.trans_le (hX₁.trans hFloor)) hCeiling hq.le le_rfl
    (by rw [Complex.ofReal_pow]; exact (hE (hX.trans hFloor)).trans hSmall) le_rfl
  rw [finiteReferencePair_read hUrsell hL Kr ha hφ m K u hu β ((le_max_left _ _).trans hm') S hS hβ,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re] at hLower
  rw [← div_div]; apply (div_le_iff₀ (sq_pos_of_pos ha)).2; rwa [mul_comm _ (a ^ 2)]
end YangMills.Construction.TotalDensities
