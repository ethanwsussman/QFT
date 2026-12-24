import YangMills.Response.Contours.EnergyNearAClassProof
import YangMills.Polymers.Contours.FramesAlongUnitsProof
import YangMills.Response.Frames.WeylFormulaOfTheGroup
import YangMills.Polymers.Contours.DeepDensitiesAgainstTheCutProof
import YangMills.Polymers.Contours.ZonesOfAFamily
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace YangMills.Construction
namespace TorusCounting
variable {N : ℕ} [NeZero N]
noncomputable def expSumOnInt (c : ℝ) : ℝ := ∑' z : ℤ, Real.exp (-(c * z.natAbs))
theorem expSumOnInt_nonneg (c : ℝ) : 0 ≤ expSumOnInt c := tsum_nonneg fun _ => (Real.exp_pos _).le
theorem sum_exp_neg_supDist_le {δ : ℝ} (hδ : 0 < δ) (w : TorusFields.TorusSite N) :
    ∑ y : TorusFields.TorusSite N, Real.exp (-(δ * TorusFields.supDist y w)) ≤ expSumOnInt (δ / 4) ^ 4 := by
  simpa only [expSumOnInt, ExponentialSums.expLatticeSum, ExponentialSums.expLineSum,
    Nat.cast_natAbs, Int.cast_abs, neg_mul] using ExponentialSums.sum_torus_exp_le hδ w
end TorusCounting

open scoped Quaternion
open BlockAverages ColdStepAtMirrorFrames TorusFields TorusLumps StepSettings StepCosts
variable {R : StepSetup} {n : ℕ}
namespace ClusterExpansionOfAStep
open LumpContours RenormalizationStepParameters
theorem LogJacobianSlope.haarRealPartDensity_nonneg (v : ℝ) : 0 ≤ haarRealPartDensity v := by
  unfold haarRealPartDensity; positivity [Real.pi_pos]
namespace LogJacobianBound
theorem norm_frame_add_le {R : StepSetup} {n : ℕ} {s : ChartSetting R n} {η : FreeCoords s.free}
    (hρ : 0 ≤ R.anchorRadius) (hr : R.anchorRadius + R.ballRadius ≤ 3 / 2) (hη : s.InBalls η) (b : s.free) :
    ‖toCoords (s.frame b.1) + η b‖ ≤ 3 / 2 := by
  rw [← BlockTrees.norm_toImaginary, FreeBondMoves.toImaginary_add, BlockTrees.toImaginary_toCoords]
  exact (s.norm_frame_perturbed_le hρ hη b).trans hr
theorem haarLogDensity_bounds {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 3 / 2) :
    2 / Real.pi ^ 4 ≤ haarLogDensity v ∧ haarLogDensity v ≤ 1 := by
  have hπ := Real.pi_gt_three
  have hlt : ‖v‖ < Real.pi := by linarith
  unfold haarLogDensity; rw [if_pos hlt]
  have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs2 : 2 / Real.pi ≤ Real.sinc ‖v‖ := by
    by_cases h0 : ‖v‖ = 0
    · rw [h0, Real.sinc_zero, div_le_one hπ0]; linarith
    · have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm h0)
      rw [Real.sinc_of_ne_zero h0, le_div_iff₀ hp]; exact Real.mul_le_sin hp.le (by linarith)
  have hs0 : 0 ≤ 2 / Real.pi := by positivity
  constructor
  · have h3 : (2 / Real.pi) ^ 2 ≤ Real.sinc ‖v‖ ^ 2 := pow_le_pow_left₀ hs0 hs2 2
    calc 2 / Real.pi ^ 4 = (2 / Real.pi) ^ 2 / (2 * Real.pi ^ 2) := by
          field_simp
      _ ≤ _ := by gcongr
  · rw [div_le_one (by positivity)]
    exact (pow_le_one₀ (hs0.trans hs2) (Real.sinc_le_one _) (n := 2)).trans (by nlinarith)
theorem abs_log_haarLogDensity_le {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ 3 / 2) :
    |Real.log (haarLogDensity v)| ≤ Real.log (Real.pi ^ 4 / 2) := by
  obtain ⟨h1, h2⟩ := haarLogDensity_bounds hv
  have ha : (0 : ℝ) < 2 / Real.pi ^ 4 := by positivity
  rw [abs_of_nonpos (Real.log_nonpos (lt_of_lt_of_le ha h1 : 0 < haarLogDensity v).le h2)]
  simpa only [← Real.log_inv, inv_div] using neg_le_neg (Real.log_le_log ha h1)
end LogJacobianBound
open LogJacobianBound in
theorem logJacobianBound_of_gap_kernel (hGap : LogPartitionGapLogGrowth) : LogJacobianBound := by
  intro T hT; obtain ⟨C₀, hC₀, hGap⟩ := hGap
  set A := Real.log (Real.pi ^ 4 / 2) with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by
    linarith [(pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 4 : (3 : ℝ) ^ 4 ≤ Real.pi ^ 4)])
  have ha1 := hT.a_ge
  set B : ℝ := 4 * C₀ * (1 + Real.log (2 + T.coupling)) + (4 * (T.side : ℝ) ^ 4) * A with hB
  have hla : 0 ≤ Real.log (2 + T.coupling) := Real.log_nonneg (by linarith)
  refine ⟨B + 1, Real.exp 1, by positivity, fun y R hR hanchor hx n _ s Y η hη => ?_⟩
  have hx1 : 1 ≤ R.coupling := (Real.one_le_exp (by norm_num)).trans hx
  have hlog : 1 ≤ Real.log R.coupling := by rwa [Real.le_log_iff_exp_le (by linarith)]
  have haL : R.params.coupling = T.coupling := by rw [hR]; rfl
  have hLL : R.params.side = T.side := by rw [hR]; rfl
  obtain ⟨hρA0, hr⟩ := StepSetup.chartRadius_bounds hT hR hanchor
  have hgap1 (i : Fin 4) :
      |logPartitionGap (R.params.coupling * R.coupling * meanNorm R.params (s.field η) s.bases (Y, i))| ≤
      C₀ * (1 + Real.log (2 + T.coupling)) * Real.log R.coupling := by
    set m := meanNorm R.params (s.field η) s.bases (Y, i) with hm
    have hm0 : 0 ≤ m := norm_nonneg _
    have hm1 : m ≤ 1 := WeightedResponses.norm_contourMean_le _ _ _ _ _
    have hs0 : 0 ≤ R.params.coupling * R.coupling * m := haL.symm ▸ (by positivity)
    rw [abs_of_nonneg (TorusLumps.logPartitionGap_nonneg hs0)]
    refine (hGap _ hs0).trans ?_; rw [mul_assoc C₀]
    refine mul_le_mul_of_nonneg_left ?_ hC₀.le
    have h3 : R.params.coupling * R.coupling * m ≤ T.coupling * R.coupling :=
      haL.symm ▸ mul_le_of_le_one_right (by positivity) hm1
    have h4 := Real.log_le_log (by positivity : 0 < 2 + R.params.coupling * R.coupling * m)
      (by linarith : 2 + R.params.coupling * R.coupling * m ≤ (2 + T.coupling) * R.coupling)
    rw [Real.log_mul (by linarith) (by linarith)] at h4; linarith only [h4, le_mul_of_one_le_right hla hlog]
  have hhaar := norm_frame_add_le hρA0 hr hη; have hcount := LocalMeans.card_bondBlock_le s Y
  conv at hcount => rhs; rw [hLL]
  unfold ChartSetting.logJacobianAt ChartSetting.logJacobian
  refine (abs_add_le _ _).trans ?_; rw [← Finset.sum_filter]
  have hfour := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 4))
    (fun i => |logPartitionGap (R.params.coupling * R.coupling * meanNorm R.params (s.field η) s.bases (Y, i))|)
    _ fun i _ => hgap1 i
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hfour
  have hsum := Finset.sum_le_card_nsmul
    (Finset.univ.filter fun b : s.free => bondBlock (R := R) b.1 = Y)
    (fun b => |Real.log (haarLogDensity (toCoords (s.frame b.1) + η b))|) A
    fun b _ => abs_log_haarLogDensity_le (hhaar b)
  rw [nsmul_eq_mul] at hsum
  refine (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans hfour)
    ((Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans (mul_le_mul_of_nonneg_right hcount hA0)))).trans ?_
  rw [hB]; push_cast
  linarith only [hlog, le_mul_of_one_le_right (by positivity : 0 ≤ (4 * (T.side : ℝ) ^ 4) * A) hlog]
end ClusterExpansionOfAStep

namespace StepSettings
open MeasureTheory LumpContours
theorem ChartSetting.sum_logJacobian [NeZero n] (s : ChartSetting R n) (η : FreeCoords s.free) :
    ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y = ∑ Y : TorusSite n, ∑ i : Fin 4,
    logPartitionGap (R.params.coupling * R.coupling * meanNorm R.params (s.field η) s.bases (Y, i)) +
    ∑ b : s.free, Real.log (haarLogDensity (toCoords (s.frame b.1) + η b)) := by
  unfold ChartSetting.logJacobian; rw [Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_comm]; simp
theorem potentialFactorization_holds (hLV : minimalChainExistenceStatement) : PotentialFactorization := by
  rintro R hfit ⟨hcold, hhull⟩ hρA hπ n _ hn s hs η hη
  have hside : IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor hn
  have hD1 := hcold.positive _ hside.coarse_floor _ (TorusFields.isCold_trivialField_of_pos hfit.σ_pos _)
  have hform := hhull.form (n * R.params.side) hside (s.field η) s.support s.labelling (hs.isHull η hη)
  have hJ (b : s.free) : 0 < haarLogDensity (toCoords (s.frame b.1) + η b) := by
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 / Real.pi ^ 4)
      (ClusterExpansionOfAStep.LogJacobianBound.haarLogDensity_bounds
        (ClusterExpansionOfAStep.LogJacobianBound.norm_frame_add_le hρA hπ hη b)).1
  have hJpos : 0 < s.haarJacobian η := Finset.prod_pos fun b _ => hJ b
  have hsites : torusHotSites R.params (s.field η) = torusHotSites R.params s.fine := by
    simp only [torusHotSites, hs.hotLumps_eq η hη]
  have hcost := ChartSetting.costSum_eq (sharesSumToAction hLV) hfit
    (by have := hfit.n₀_ge; omega) s η hsites
  unfold ChartSetting.costSum ChartSetting.coolRegion at hcost; rw [← hsites, Fintype.sum_prod_type] at hcost
  set E₁ := -R.coupling * actionAtLevel R.params.coupling R.params.side R.depth
        (Finset.univ \ thickening lumpRange (torusHotSites R.params (s.field η))) (s.field η) +
        ∑ y, R.siteDensity (n * R.params.side) y (s.field η) s.support s.labelling with hE₁
  set E₂ := ∑ Y : TorusSite n, ∑ i : Fin 4,
      (-(R.params.coupling * R.coupling) * bondFit R.params (s.field η) s.coarse s.bases (Y, i) +
        logPartitionGap (R.params.coupling * R.coupling * meanNorm R.params (s.field η) s.bases (Y, i)))
  have hKexp : s.kernelProduct η = Real.exp E₂ := by
    unfold E₂; rw [← Fintype.sum_prod_type']
    exact ClusterExpansionOfAStep.prod_bondKernel_eq R.params R.coupling (s.field η) s.coarse s.bases
  set E₃ := ∑ b : s.free, Real.log (haarLogDensity (toCoords (s.frame b.1) + η b)) with hE₃
  have hsum : -s.potential η = E₁ + E₂ + E₃ := by
    unfold ChartSetting.potential E₁ E₂ E₃ ChartSetting.blockDensity
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcost,
      TorusLumps.sum_sitesInBlocks_univ, s.sum_logJacobian]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  refine ⟨hD1, hJpos, ?_⟩
  rw [hform, hKexp, ← Real.exp_log hJpos, ChartSetting.haarJacobian,
    Real.log_prod (fun b _ => (hJ b).ne'), hsum, Real.exp_add (E₁ + E₂) E₃, Real.exp_add E₁ E₂]
  dsimp only [E₁, E₂, E₃, StepSetup.range]; ring
end StepSettings

namespace BondMeans
open Filter LumpContours
section Bounds
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem exists_bound_fderiv_of_isCompact {f : V → W} {S : Set V} (hS : IsCompact S) (hf : ∀ z ∈ S, ContDiffAt ℝ 3 f z) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ K ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := 3) hS hf
  refine ⟨K, hK.le, fun z hz => ?_⟩; constructor
  · simpa only [norm_iteratedFDeriv_one] using h 1 (by norm_num) z hz
  · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h 2 (by norm_num) z hz
end Bounds
section Averages
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
theorem norm_iteratedFDeriv_average_le {ι : Type*} (S : Finset ι) (F : ι → E → ℍ[ℝ]) (hF : ∀ e ∈ S,
    ContDiff ℝ 3 (F e)) {k : ℕ} (hk : k ≤ 3) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ e ∈ S, ‖iteratedFDeriv ℝ k (F e) p‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun y => (1 / (S.card : ℝ)) • ∑ e ∈ S, F e y) p‖ ≤ M := by
  have hk' : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk
  have hs : ContDiffAt ℝ k (fun y => ∑ e ∈ S, F e y) p := (ContDiff.sum hF).contDiffAt.of_le hk'
  rw [iteratedFDeriv_const_smul_apply' hs, iteratedFDeriv_fun_sum_apply fun e he => (hF e he).contDiffAt.of_le hk']
  rw [norm_smul]; rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · simp [h0, hM0]
  · have hc : (0 : ℝ) < S.card := by exact_mod_cast h0
    rw [Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hc]
    simpa only [Finset.sum_const, nsmul_eq_mul] using norm_sum_le_of_le S (n := fun _ => M) hM
def sandwichCLM (a b : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ] a).comp ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip b)
theorem sandwichCLM_apply (a b z : ℍ[ℝ]) : sandwichCLM a b z = a * (z * b) := rfl
theorem norm_sandwichCLM_le {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖sandwichCLM a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [sandwichCLM_apply, norm_mul, norm_mul, ha, hb]; simp
end Averages

def ExpBound (K : ℝ) : Prop := ∀ j : ℕ, j ≤ 2 → ∀ z : ℍ[ℝ], ‖z‖ ≤ 2 → ‖iteratedFDeriv ℝ j NormedSpace.exp z‖ ≤ K
theorem exists_bound_quaternionExp : ∃ K : ℝ, 1 ≤ K ∧ ExpBound K := by
  obtain ⟨K, _, h⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := 3) (F := (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]))
    (isCompact_closedBall (0 : ℍ[ℝ]) 2) fun z _ => QuaternionLog.contDiff_quaternionExp.contDiffAt
  exact ⟨max 1 K, le_max_left _ _, fun j hj z hz =>
    (h j (by omega) z (by simpa using hz)).trans (le_max_right _ _)⟩
def ContourBound (K : ℝ) (L : ℕ) (B : ℝ) : Prop :=
  ∀ t, t ≤ 9 * L → ∀ j, j ≤ 2 → HolonomyCalculus.pathBound (fun _ => K) t j ≤ B
theorem exists_contourBound (L : ℕ) (K : ℝ) : ∃ B, 0 ≤ B ∧ ContourBound K L B := by
  let a := fun p : Fin (9 * L + 1) × Fin 3 => HolonomyCalculus.pathBound (fun _ => K) p.1 p.2
  obtain ⟨B, hB⟩ := (Set.finite_range a).bddAbove
  refine ⟨max 0 B, le_max_left _ _, fun t ht j hj => le_max_of_le_right (hB ?_)⟩
  exact ⟨(⟨t, by omega⟩, ⟨j, by omega⟩), rfl⟩
-- Setting
open TorusContours ContourOffsets
def imaginaryCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  imaginaryQuaternions.subtypeL.comp _root_.YangMills.Construction.ColdStepAtMirrorFrames.bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap
def coordCLM {N : ℕ} {free : Finset (TorusBond N)} (b : free) : FreeCoords free →L[ℝ] ℍ[ℝ] :=
  imaginaryCLM.comp (ContinuousLinearMap.proj b)
theorem coordCLM_apply {N : ℕ} {free : Finset (TorusBond N)} (b : free) (η : FreeCoords free) :
    coordCLM b η = ((toImaginary (η b) : imaginaryQuaternions) : ℍ[ℝ]) := rfl
theorem norm_coordCLM_le {N : ℕ} {free : Finset (TorusBond N)} (b : free) : ‖coordCLM b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun η => ?_
  rw [coordCLM_apply, BlockTrees.norm_toImaginary, one_mul]; exact norm_le_pi_norm η b
theorem field_bounds (s : ChartSetting R n) {K : ℝ} (hK : 1 ≤ K) (hexp : ExpBound K) (p : FreeCoords s.free)
    (hsize : ∀ b : s.free, ‖((s.frame b.1 + toImaginary (p b) : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ 2)
    (x : TorusSite (n * R.params.side)) (i : Fin 4) :
    let f := fun η : FreeCoords s.free => ((s.field η x i : UnitQuaternion) : ℍ[ℝ])
    ContDiff ℝ 3 f ∧ ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j f p‖ ≤ K := by
  dsimp only
  by_cases h : (x, i) ∈ s.free
  · let b : s.free := ⟨(x, i), h⟩; let w := ((s.frame (x, i) : imaginaryQuaternions) : ℍ[ℝ])
    let f := fun η => NormedSpace.exp (w + coordCLM b η)
    have hf : ContDiff ℝ 3 f := QuaternionLog.contDiff_quaternionExp.comp (contDiff_const.add (coordCLM b).contDiff)
    let g : UnitQuaternion :=
      if IsCrossingBond (F := stepBlockFrame R.params.side n)
        (torusSiteInFrame (stepBlockFrame R.params.side n) 0 x, i)
      then s.coarse (parentBlock R.params.side x) i else 1
    have hl := TorusFields.norm_unitQuaternion (gaugeAt s.fine x)⁻¹
    have hr := TorusFields.norm_unitQuaternion (g * gaugeAt s.fine (x + TorusFields.unitStep (n * R.params.side) i))
    let L := sandwichCLM (((gaugeAt s.fine x)⁻¹ : UnitQuaternion) : ℍ[ℝ])
      ((g * gaugeAt s.fine (x + TorusFields.unitStep (n * R.params.side) i) : UnitQuaternion) : ℍ[ℝ])
    have he : (fun η : FreeCoords s.free => ((s.field η x i : UnitQuaternion) : ℍ[ℝ])) = L ∘ f := funext fun η => by
      have e : s.field η x i = chartLink s x i (s.frame (x, i) + toImaginary (η b)) := dif_pos h
      rw [e, Function.comp_apply]; unfold chartLink L f g
      split <;> simp only [sandwichCLM_apply, one_mul, Submonoid.coe_mul, mul_assoc] <;> rfl
    rw [he]; refine ⟨L.contDiff.comp hf, fun j hj => ?_⟩
    have hL : ‖L‖ ≤ 1 := norm_sandwichCLM_le hl hr
    refine (L.norm_iteratedFDeriv_comp_left (n := j) (x := p) hf.contDiffAt (by exact_mod_cast (show j ≤ 3 by omega))).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
    have he' := HolonomyCalculus.Exponential.norm_exp_add_le w _ (norm_coordCLM_le b) p j
    rw [one_pow, mul_one] at he'; exact he'.trans (hexp j hj _ (hsize b))
  · have e : (fun η : FreeCoords s.free => ((s.field η x i : UnitQuaternion) : ℍ[ℝ])) =
        fun _ => ((s.fine x i : UnitQuaternion) : ℍ[ℝ]) := funext fun η => by
      simp only [ChartSetting.field, dif_neg h]
    rw [e]; refine ⟨contDiff_const, fun j _ => ?_⟩
    by_cases hj : j = 0
    · rwa [hj, norm_iteratedFDeriv_zero, TorusFields.norm_unitQuaternion]
    · rw [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]; exact zero_le_one.trans hK
theorem length_contourPath_le {L : ℕ} [NeZero L] [NeZero n] (hn : 2 ≤ n) {J₀ J₀' : ℕ}
    {h : Finset (Finset ((stepBlockFrame L n).Site 0))} {b : BaseChoice L n}
    (hb : IsBaseChoice (F := stepBlockFrame L n) J₀ h b) (c : (stepBlockFrame L n).Cell × Fin 4)
    (h' : Finset (Finset ((stepBlockFrame L n).Site 0))) (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) (he : e ∈ usedContours
    (F := stepBlockFrame L n) J₀' h' b c) : (contourPath (F := stepBlockFrame L n) b c e.1 e.2).length ≤ 9 * L := by
  have he' := TorusContours.usedContours_subset_allContours J₀' h' b c he
  have he₁ : e.1 ∈ centredCube L := (Finset.mem_product.mp he').1
  let F := stepBlockFrame L n
  have hbase := TorusContours.exists_centredCube_of_isBaseChoice (F := F) (show 1 ≤ L from Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) hb
  obtain ⟨z₀, hz₀, hb₀⟩ := hbase c.1
  obtain ⟨z₁, hz₁, hb₁⟩ := hbase (c.1 + BlockAverages.unitStep F.top c.2)
  rw [contourPath_eq_contourSteps (F := F) (b := b) (y := c.1) (i := c.2) (fun _ => hn) hz₀ hz₁ he₁ hb₀ hb₁ e.2]
  have leg (z) (hz : z ∈ centredCube L) : (axisPath (e.1 - z) e.2).length ≤ 4 * L := by
    refine LatticePaths.length_axisPath_le_of_bounds _ _ (M := L) fun i => ?_
    have := TorusContours.mem_centredCube_iff.mp he₁ i
    have hzi := TorusContours.mem_centredCube_iff.mp hz i
    rw [Pi.sub_apply]; omega
  simp only [contourSteps, reversePath, List.length_append, List.length_replicate, List.length_map,
    List.length_reverse, show F.blockSide = L from rfl]
  have := leg z₀ hz₀
  have := leg z₁ hz₁; omega
def bondMean (s : ChartSetting R n) (h : Finset (Finset ((stepBlockFrame R.params.side n).Site 0)))
    (c : TorusBond n) (η : FreeCoords s.free) : ℍ[ℝ] := contourMean R.params.baseDepth h s.bases (readAtLevel
    (stepBlockFrame R.params.side n) 0 (s.field η)) (torusSiteInFrame (stepBlockFrame R.params.side n) 1 c.1, c.2)
theorem bondMean_bounds [NeZero n] (s : ChartSetting R n) {K B : ℝ} (hK : 1 ≤ K)
    (hexp : ExpBound K) (hB : 0 ≤ B) (hbnd : ContourBound K R.params.side B) (p : FreeCoords s.free)
    (hsize : ∀ b : s.free, ‖((s.frame b.1 + toImaginary (p b) : imaginaryQuaternions) : ℍ[ℝ])‖ ≤ 2)
    (hn : 2 ≤ n) {J₀ : ℕ} {h₁ : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))}
    (hb : IsBaseChoice (F := stepBlockFrame R.params.side n) J₀ h₁ s.bases)
    (h : Finset (Finset ((stepBlockFrame R.params.side n).Site 0))) (c : TorusBond n) :
    ContDiff ℝ 3 (bondMean s h c) ∧ ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j (bondMean s h c) p‖ ≤ B := by
  let F := stepBlockFrame R.params.side n
  let X := fun η : FreeCoords s.free => readAtLevel F 0 (s.field η)
  let d : F.Cell × Fin 4 := (torusSiteInFrame F 1 c.1, c.2)
  let U := usedContours (F := F) R.params.baseDepth h s.bases d
  let g := fun (e : (Fin 4 → ℤ) × Equiv.Perm (Fin 4)) η =>
    ((pathHolonomy (X η) (s.bases d.1) (contourPath (F := F) s.bases d e.1 e.2) : UnitQuaternion) : ℍ[ℝ])
  have hs (x : F.Site 0) (i) : ContDiff ℝ 3 (fun η => ((X η x i : UnitQuaternion) : ℍ[ℝ])) :=
    (field_bounds s hK hexp p hsize (toTorusSite (n * R.params.side) x) i).1
  have hg (e) (_ : e ∈ U) : ContDiff ℝ 3 (g e) := HolonomyCalculus.contDiff_pathHolonomy X hs _ _
  refine ⟨ContDiff.const_smul _ (ContDiff.sum hg), fun j hj =>
    norm_iteratedFDeriv_average_le (p := p) (k := j) U g hg (by omega) hB fun e he => ?_⟩
  exact (HolonomyCalculus.norm_iteratedFDeriv_pathHolonomy_le X hs (B := fun _ => K) (z := p)
    (j := j) (by exact_mod_cast (show j ≤ 3 by omega))
    (fun x i r hr => (field_bounds s hK hexp p hsize (toTorusSite (n * R.params.side) x) i).2 r (hr.trans hj)) _ _).trans
      (hbnd _ (length_contourPath_le hn hb d h e he) j hj)
end BondMeans

open RenormalizationStepParameters
variable [NeZero n]
theorem FarBlocks.lt_supDist_of_mem_chainComponents_of_ne {M : ℕ} [NeZero M] {r : ℕ} {Y X X' : Finset (TorusSite M)}
    (hX : X ∈ chainComponents r Y) (hX' : X' ∈ chainComponents r Y) (hne : X ≠ X') {z z' : TorusSite M}
    (hz : z ∈ X) (hz' : z' ∈ X') : r < _root_.YangMills.Construction.TorusFields.supDist z z' := by
  by_contra h; push_neg at h
  exact hne (eq_of_chainConnected_of_mem_chainComponents hX hX' hz hz'
    (chainConnected_of_supDist_le (subset_of_mem_chainComponents hX hz) (subset_of_mem_chainComponents hX' hz') h))
namespace StepSettings
open ClusterExpansionOfAStep
/-- Subtract the interior from the full variation. Along the segment from zero
only the coordinates above N move, so bounded single-bond derivatives suffice. -/
private theorem exterior_variation (s : ChartSetting R n) (N : Finset (TorusSite n))
    (ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3)) (hζ : s.InBalls (s.extendByZero N ζ))
    (g : TorusSite n → FreeCoords s.free → ℝ) {K B A : ℝ} (hK : 0 ≤ K) (hρ : 0 ≤ R.ballRadius) (hA : 1 ≤ A)
    (hp : s.IsPotentialPiece (fun η => ∑ Y, g Y η) K) (hb : ∀ Y, |g Y (s.extendByZero N ζ) - g Y 0| ≤ B * A) :
    |∑ Y ∈ Finset.univ \ N, (g Y (s.extendByZero N ζ) - g Y 0)| ≤
      (4 * (R.params.side : ℝ) ^ 4 * K * R.ballRadius + B) * A * N.card := by
  let η := s.extendByZero N ζ
  let G := fun v => ∑ Y, g Y v
  have hs (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) : s.InBalls (0 + t • (η - 0)) := by
    simpa only [sub_zero, zero_add] using! smul_mem_closedBallsIn (R := R) (free := s.free) (η := η) hζ ht
  have h := IteratedDerivative.norm_sub_le_sum_of_single_fderiv G 0 η (fun _ => K)
    (fun t ht => (hp.smooth _ (hs t ht)).differentiableAt (by norm_num)) (fun t ht b e => by
      rw [Real.norm_eq_abs]
      exact UnitSphereBounds.abs_linear_single_le _ b (hp.first _ (hs t ht) b) e)
  simp only [Real.norm_eq_abs, Pi.zero_apply, sub_zero] at h
  rw [← Finset.sum_subset (f := fun b => K * ‖η b‖) (Finset.subset_univ (s.freeNear N)) (fun b _ hn => by
    simp [η, ChartSetting.extendByZero, hn])] at h
  have hc : ((s.freeNear N).card : ℝ) ≤ 4 * (N.card * (R.params.side : ℝ) ^ 4) := by
    have hc := s.card_freeNear_le_four_mul_card_sitesInBlocks N
    rw [BlockPlaces.card_sitesInBlocks_eq] at hc; exact_mod_cast hc
  have ht : |G η - G 0| ≤ 4 * (R.params.side : ℝ) ^ 4 * K * R.ballRadius * A * N.card := by
    refine h.trans ((Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (show ‖η b‖ ≤ R.ballRadius by rw [← coordNorm_eq_norm]; exact hζ b) hK).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; refine (mul_le_mul_of_nonneg_right hc (mul_nonneg hK hρ)).trans ?_
    exact (le_mul_of_one_le_right (by positivity) hA).trans_eq (by ring)
  have hpart : ∑ Y ∈ Finset.univ \ N, (g Y η - g Y 0) = G η - G 0 - ∑ Y ∈ N, (g Y η - g Y 0) := by
    rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ N), Finset.sum_sub_distrib]
  rw [hpart, add_mul, add_mul]
  refine (abs_sub _ _).trans (add_le_add ht ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  exact (Finset.sum_le_sum fun Y _ => hb Y).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])

theorem farBlockDensityVariationBound_holds (hosc : BlockDensityOscillationBound) (hj : LogJacobianBound)
    (hd : totalDensityPieceBound) (hl : LogJacobianIsPotentialPiece) : farBlockDensityVariationBound := by
  intro T hT; obtain ⟨Cj, yj, hCj, hj⟩ := hj T hT
  obtain ⟨D, yd, hD, hd⟩ := hd T hT; obtain ⟨J, yl, hJ, hl⟩ := hl T hT
  have hE : 1 ≤ T.E := by
    have := hT.B_ge
    unfold ParameterAssignment.E; linarith
  have hrad := hT.ballRadius_pos
  let r₀ := 4 * T.n₀ + 2 ^ 16 + T.side + 2; let B := (T.side : ℝ) ^ 4 * (4 * T.E + 2)
  refine ⟨(4 * (T.side : ℝ) ^ 4 * D * T.ballRadius + B) + (4 * (T.side : ℝ) ^ 4 * J * T.ballRadius + 2 * Cj),
    max yd (max yl (max yj (max T.floorMin (max (Real.exp 1) ((r₀ : ℝ) ^ 100))))),
    by unfold B; positivity, fun y hy R hR n _ hn s hs N ζ hζ => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨hyd, hyl, hyj, hyT, hylog, hyr⟩ := hy
  have hx := (Real.exp_pos 1).trans_le (hylog.trans hR.le_coupling)
  have hlog : 1 ≤ Real.log R.coupling := (Real.le_log_iff_exp_le hx).mpr (hylog.trans hR.le_coupling)
  have hr : r₀ ≤ R.range := le_clusterRange_of_nat_pow_le (hyr.trans hR.le_coupling)
  have hfit := hR.params_admissible hT hyT
  have hρ := (R.ballRadius_pos_of_threshold hfit.σ_pos).le; have hzero := s.inBalls_zero hρ
  have hscale : Real.log R.coupling ≤ (R.range : ℝ) ^ 4 * Real.log R.coupling :=
    le_mul_of_one_le_left (zero_le_one.trans hlog) (one_le_pow₀ (by exact_mod_cast (show 1 ≤ R.range by omega)))
  have hside : (R.params.side : ℝ) = T.side := by rw [hR.side_eq]
  have bd := exterior_variation s N ζ hζ s.blockDensityAt hD.le hρ (hlog.trans hscale)
    (hd y hyd R hR n hn s hs) (B := B) fun Y => by
      have h := hosc R n s hfit hfit.E_ge hx (by rw [hR.n₀_eq]; omega) (by rw [hR.side_eq]; omega)
        hR.isStep.1 (by rwa [hR.n₀_eq]) hs Y _ _ hζ hzero
      rw [hside, hR.E_eq] at h; exact h.trans (le_mul_of_one_le_right (by positivity) (hlog.trans hscale))
  have bj := exterior_variation s N ζ hζ s.logJacobianAt hJ.le hρ (hlog.trans hscale)
    (hl y hyl R hR n hn s hs) (B := 2 * Cj) fun Y => by
      have j := hj y R hR.params_eq hR.anchorRadius_eq (hyj.trans hR.le_coupling) n s Y
      refine (abs_sub _ _).trans ((add_le_add (j _ hζ) (j _ hzero)).trans ?_)
      rw [← two_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hscale (by positivity)
  rw [hside, hR.step_ballRadius_eq] at bd bj; exact (add_le_add bd bj).trans_eq (by ring)
end StepSettings
open MeasureTheory
namespace ClusterExpansionOfAStep
open Set BlockOffsets Interpolation Restriction
namespace SettingMass
variable {free : Finset (TorusBond (n * R.params.side))} {D : BlockDensitySplit R n free}
theorem integrable_and_integral_pos (hρ : 0 < R.ballRadius) (hp : IsCutoff R.ballRadius R.barrierFn)
    (hreg : D.IsRegular) : Integrable (fun η : FreeCoords free => cutoffProd (R := R) η * Real.exp (-D.potential η)) ∧
    0 < ∫ η : FreeCoords free, cutoffProd (R := R) η * Real.exp (-D.potential η) := by
  have h := perturbed_segment hρ hp hreg
  rw [perturbed_endpoint hreg, integral_const_mul]
  exact ⟨(h.mass 1).1.const_mul _, mul_pos (Real.exp_pos _) (h.pos 1)⟩
end SettingMass
open StepGas in
theorem settingMassEqIntegral_of (hS : DensitySplitRegular) : SettingMassEqIntegral := by
  obtain ⟨rt, hrt, hS⟩ := hS; refine ⟨rt, hrt, fun T hT hle => ?_⟩
  obtain ⟨y₁, hy₁⟩ := hS T hT hle; refine ⟨max y₁ T.floorMin, fun y hy R hR n _ hn s hs => ?_⟩
  have hreg : s.densitySplit.IsRegular := hy₁ y (le_trans (le_max_left _ _) hy) R hR n hn s hs
  have hfit : R.params.Admissible := hR.params_admissible hT (le_trans (le_max_right _ _) hy)
  have hρ : 0 < R.ballRadius := R.ballRadius_pos_of_threshold hfit.σ_pos
  obtain ⟨h1, h2⟩ := SettingMass.integrable_and_integral_pos hρ (hR.cutoff_at_ball hT) hreg
  have h1' : Integrable fun η => s.cutoffProduct η * Real.exp (-s.potential η) := h1
  refine ⟨h1', h2, ?_⟩; unfold StepGas.settingMass
  rw [ofReal_integral_eq_lintegral_ofReal h1' (Filter.Eventually.of_forall fun η =>
    mul_nonneg (cutoffProd_nonneg η) (Real.exp_pos _).le)]

namespace NearComponents
theorem awayFromCore_of_near_boundary (s : ChartSetting R n) (c : SettingCore R n)
    {𝒦 : Finset (Finset (TorusSite (n * R.params.side)))}
    (h𝒦 : 𝒦 ⊆ s.storedComponents c) (hL : 64 * R.params.side ≤ R.range) {Y Y' : TorusSite n}
    (hY : Y ∈ blocksNear R.params.side R.range (𝒦.biUnion id))
    (hY' : Y' ∉ blocksNear R.params.side R.range (𝒦.biUnion id))
    (hd : 4 * (R.params.side * _root_.YangMills.Construction.TorusFields.supDist Y Y') ≤ R.range + 12 * R.params.side) : s.AwayFromCore c Y := by
  intro Z hZ; obtain ⟨y, hby, k, hk, hyk⟩ := StepSettings.mem_blocksNear.mp hY
  obtain ⟨X, hX, hkX⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨w, hbw, u, hu, hwu⟩ := (ClassNeighbourhood.mem_storedBlockSet s c).mp hZ
  have hyw := CongruentBoxes.supDist_le_mul_parentBlock_add y w; rw [hby, hbw] at hyw
  by_contra! hclose
  -- A nearby stored point would belong to the selected component and bring Y' into the same neighbourhood.
  have hku : TorusFields.supDist k u ≤ 10 * R.range := by
    have := TorusFields.supDist_via_pair k y w u; omega
  have huX : u ∈ X := TorusLumps.mem_of_mem_chainComponents_of_supDist_le (h𝒦 hX) hkX hu hku
  obtain ⟨y', hy'⟩ := exists_parentBlock_eq R.params.side Y'
  have hyy := CongruentBoxes.supDist_le_mul_parentBlock_add y y'; rw [hby, hy'] at hyy
  refine hY' (StepSettings.mem_blocksNear.mpr ⟨y', hy', u, Finset.mem_biUnion.mpr ⟨X, hX, huX⟩, ?_⟩)
  have := TorusFields.supDist_via_pair y' y w u; omega
theorem card_compl_freeNear_eq_sum (s : ChartSetting R n) (N : Finset (TorusSite n)) :
    (((Finset.univ \ s.freeNear N).card : ℕ) : ℝ) = ∑ Y ∈ Finset.univ \ N, ((freeBondsAt s.free Y).card : ℝ) := by
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ s.freeNear N) (t := Finset.univ \ N)
    (f := fun b : s.free => bondBlock (R := R) b.1) (fun b hb => by
      simpa [ChartSetting.freeNear] using hb)
  rw [h]; push_cast; refine Finset.sum_congr rfl fun Y hY => ?_
  have hYN : Y ∉ N := by simpa using hY
  congr 2; ext b
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, freeBondsAt, ChartSetting.freeNear]
  exact ⟨And.right, fun h => ⟨h.symm ▸ hYN, h⟩⟩
end NearComponents
open NearComponents in
theorem densitySumNearComponentsBound_of_parts (hsum : SumActivitiesEqLogIntegral) (hreg : DensitySplitRegular)
    (hfar : farBlockDensityVariationBound) (hdeep : DeepActivityIgnoresCutoff) (hsize : ActivityNearLevelShare) :
    DensitySumNearComponentsBound := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and hreg (AtSmallStepRate.and hdeep hsize)) ?_
  rintro T hT ⟨⟨y₁, hreg⟩, ⟨y₃, hdeep⟩, ⟨Cs, y₄, hCs, hsize⟩⟩; obtain ⟨Cf, y₂, hCf, hfar⟩ := hfar T hT
  set r₀ : ℕ := 64 * T.side + 1 with hr₀
  refine ⟨2 * Cf + 2 * Cs + 1, max (max y₁ y₂) (max y₃ (max y₄ (max (Real.exp 1) ((r₀ : ℝ) ^ 100)))),
    by positivity, fun y hy R hR n _ hn s c hs hc 𝒦 h𝒦 => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hy1, hy2⟩, hy3, hy4, hy5, hy6⟩ := hy
  have hx0 := (Real.exp_pos 1).trans_le (hy5.trans hR.le_coupling)
  have hlog : 1 ≤ Real.log R.coupling := (Real.le_log_iff_exp_le hx0).mpr (hy5.trans hR.le_coupling)
  have hr : r₀ ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hy6.trans hR.le_coupling)
  have hρ : 0 < R.ballRadius := hR.step_ballRadius_eq.symm ▸ hT.ballRadius_pos
  have hp : IsCutoff R.ballRadius R.barrierFn := hR.cutoff_at_ball hT
  have hlam : 0 < T.lam := hT.chain.2.2.1
  have hoffN := hfar y hy2 R hR n hn s hs (blocksNear R.params.side R.range (𝒦.biUnion id))
  generalize hN : blocksNear R.params.side R.range (𝒦.biUnion id) = N at hoffN ⊢
  set X := s.freeNear N with hX; set D := s.restrictedSplit T.lam X with hD
  have hDreg : D.IsRegular := restrictedSplit_isRegular s T.lam X hρ (hreg y hy1 R hR n hn s hs)
  have hsplit := hsum R n _ D T.lam hx0 hlam hρ hp hDreg
  have hpos := (SettingMass.integrable_and_integral_pos hρ hp hDreg).2
  have hI := cutPotentialIntegralFactors R n s T.lam N
  set A : ℝ := ∫ ζ : s.freeNear N → EuclideanSpace ℝ (Fin 3),
    (∏ b, cutoffFactor R.ballRadius R.barrierFn (coordNorm (ζ b))) *
      Real.exp (-s.potential (s.extendByZero N ζ)) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun ζ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => cutoffFactor_nonneg _) (Real.exp_pos _).le
  set G := R.bondGaussian T.lam with hG; set m := (Finset.univ \ X).card
  obtain ⟨hAne, hGne⟩ := mul_ne_zero_iff.mp (hI ▸ hpos : 0 < A * G ^ m).ne'
  have hnear : s.localIntegral N = Real.exp (s.farEnergy N) * A := by
    rw [ChartSetting.localIntegral, hA, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [ChartSetting.localPotential]; rw [ neg_sub, sub_eq_add_neg, Real.exp_add, mul_left_comm]
  refine ⟨?_, ?_⟩
  · exact hnear.symm ▸ mul_pos (Real.exp_pos _) (lt_of_le_of_ne hA0 (Ne.symm hAne))
  have hlogI : Real.log (s.localIntegral N) = s.farEnergy N + Real.log A := by
    rw [hnear, Real.log_mul (Real.exp_pos _).ne' hAne, Real.log_exp]
  have hlogS : Real.log (∫ η, cutoffProd (R := R) η * Real.exp (-D.potential η)) =
      Real.log A + (m : ℝ) * R.gaussianLogMass T.lam := by
    rw [hI, Real.log_mul hAne hGne, Real.log_pow]; rfl
  have hparts : ∑ Y ∈ N, D.activity T.lam Y + ∑ Y ∈ Finset.univ \ N, D.activity T.lam Y =
      Real.log A + (m : ℝ) * R.gaussianLogMass T.lam := by
    rw [← hlogS, hsplit, add_comm]; exact Finset.sum_sdiff (Finset.subset_univ N)
  have hfN := cutActivitiesAwayFromNear s T.lam N hρ hp hDreg hoffN
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← card_compl_freeNear_eq_sum s N, mul_comm (R.gaussianLogMass T.lam)] at hfN
  change |∑ Y ∈ Finset.univ \ N, D.activity T.lam Y + s.farEnergy N - (m : ℝ) * R.gaussianLogMass T.lam| ≤ _ at hfN
  set rl := (R.range : ℝ) ^ 4 * Real.log R.coupling with hrl
  have hrR : (1 : ℝ) ≤ R.range := by exact_mod_cast (show 1 ≤ R.range by omega)
  have hrl' : Real.log R.coupling ≤ rl := le_mul_of_one_le_left (by linarith only [hlog]) (one_le_pow₀ hrR)
  have hrl1 := hlog.trans hrl'
  have hblock (Y) (hY : Y ∈ N) : |s.blockActivity T.lam Y - D.activity T.lam Y| ≤ (1 + 2 * Cs) * rl := by
    by_cases hd : ∀ Y' : TorusSite n, Y' ∉ N → (R.range : ℝ) / (4 * T.side) + 3 ≤ _root_.YangMills.Construction.TorusFields.supDist Y Y'
    · exact (hdeep y hy3 R hR n hn s hs N Y hY hd).trans
        (hrl1.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))))
    · push Not at hd; obtain ⟨Y', hY', hlt⟩ := hd
      have hLpos : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
      have hnat : 4 * (R.params.side * _root_.YangMills.Construction.TorusFields.supDist Y Y') ≤ R.range + 12 * R.params.side := by
        rw [hR.side_eq]
        have hlt' := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < 4 * T.side)
        rw [add_mul, div_mul_cancel₀ _ (by positivity)] at hlt'
        have h : (4 : ℝ) * (T.side * _root_.YangMills.Construction.TorusFields.supDist Y Y') ≤ R.range + 12 * T.side := by
          linarith only [hlt']
        exact_mod_cast h
      have hst := awayFromCore_of_near_boundary s c h𝒦 (Y := Y) (Y' := Y')
        (by rw [hR.side_eq]; omega) (by rwa [hN]) (by rwa [hN]) hnat
      have hb := hsize y hy4 R hR n hn s hs
      have hfree : s.freeBondsOf Y ⊆ X := fun {b} hb' => by
        have h3 : bondBlock (R := R) b.1 = Y := (Finset.mem_filter.mp hb').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3 ▸ hY⟩
      have hsub := (abs_sub _ _).trans (add_le_add ((hb.1 c Y hc hst).1) ((hb.1 c Y hc hst).2 X hfree))
      rw [add_sub_add_right_eq_sub] at hsub
      refine hsub.trans ?_; linarith only [hrl1, mul_le_mul_of_nonneg_left hrl' hCs.le]
  have hNsum : |∑ Y ∈ N, s.blockActivity T.lam Y - ∑ Y ∈ N, D.activity T.lam Y| ≤
      (N.card : ℝ) * ((1 + 2 * Cs) * rl) := by
    rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul N
      (fun Y => |s.blockActivity T.lam Y - D.activity T.lam Y|) _ hblock
  have hmain : ∑ Y ∈ N, s.blockActivity T.lam Y - Real.log (s.localIntegral N) =
      (∑ Y ∈ N, s.blockActivity T.lam Y - ∑ Y ∈ N, D.activity T.lam Y) -
        (∑ Y ∈ Finset.univ \ N, D.activity T.lam Y + s.farEnergy N - (m : ℝ) * R.gaussianLogMass T.lam) :=
    hlogI.symm ▸ (by linarith only [hparts])
  refine hmain.symm ▸ (abs_sub _ _).trans ((add_le_add hNsum hfN).trans (le_of_eq ?_))
  rw [hrl]; ring
end ClusterExpansionOfAStep

open StepGas BlockZones FamilyZones
namespace StepGas.FamilyCases
variable {G : GasGround R n} {Γ Γ' : Finset G.GasSpin}
theorem fst_mem_sites_of_mem_bad (i : G.GasSpin) {b : TorusBond (n * R.params.side)} (hb : b ∈ i.1.1) :
    b.1 ∈ i.1.sites := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
theorem not_mem_recordedBad_of_mem_bad (i : G.GasSpin) {b : TorusBond (n * R.params.side)} (hb : b ∈ i.1.1) :
    b ∉ G.recordedBad := fun h => by
  have := i.2.far_from_anchor _ (fst_mem_sites_of_mem_bad i hb) b.1
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)))
  rw [supDist_self] at this; omega
theorem exists_of_mem_familyBadBonds {b : TorusBond (n * R.params.side)} (hb : b ∈ G.familyBadBonds Γ)
    (hn : b ∉ G.recordedBad) : ∃ i ∈ Γ, b ∈ i.1.1 := by
  exact (Finset.mem_union.mp hb).elim (fun a => absurd a hn) Finset.mem_biUnion.mp
theorem exists_of_mem_familySites {z : TorusSite (n * R.params.side)} (hz : z ∈ G.familySites Γ)
    (hn : z ∉ G.recordedSites) : ∃ i ∈ Γ, z ∈ i.1.2 := by
  exact (Finset.mem_union.mp hz).elim (fun a => absurd a hn) Finset.mem_biUnion.mp
/-- The spin covering one site of a cluster covers both parts of that cluster.
Following a chain cannot switch spins, since distinct spins are farther apart than a chain step. -/
theorem matching_spin (hΓ' : G.IsPairwiseFarApart Γ')
    (h1 : G.familyBadBonds Γ = G.familyBadBonds Γ') (h2 : G.familySites Γ = G.familySites Γ')
    {i : G.GasSpin} (hi : i ∈ Γ) {z : TorusSite (n * R.params.side)} (hz : z ∈ i.1.sites) :
    ∃ j ∈ Γ', z ∈ j.1.sites ∧ (∀ k ∈ Γ', z ∈ k.1.sites → k = j) ∧ i.1.1 ⊆ j.1.1 ∧ i.1.2 ⊆ j.1.2 := by
  have bad (b) (hb : b ∈ i.1.1) : ∃ k ∈ Γ', b ∈ k.1.1 := exists_of_mem_familyBadBonds
    (h1 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩)) (not_mem_recordedBad_of_mem_bad i hb)
  have site (w) (hw : w ∈ i.1.2) : ∃ k ∈ Γ', w ∈ k.1.2 := exists_of_mem_familySites
    (h2 ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hw⟩)) (not_mem_recordedSites_of_mem_sites i hw)
  have cover (w) (hw : w ∈ i.1.sites) : ∃ k ∈ Γ', w ∈ k.1.sites := by
    rcases Finset.mem_union.mp hw with a | a
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp a
      obtain ⟨k, hk, hbk⟩ := bad b hb; exact ⟨k, hk, fst_mem_sites_of_mem_bad k hbk⟩
    · obtain ⟨k, hk, hwk⟩ := site w a; exact ⟨k, hk, Finset.mem_union_right _ hwk⟩
  obtain ⟨j, hj, hzj⟩ := cover z hz
  have close (k) (hk : k ∈ Γ') {c d} (hc : c ∈ j.1.sites) (hd : d ∈ k.1.sites)
      (h : _root_.YangMills.Construction.TorusFields.supDist c d ≤ 10 * R.range) : k = j :=
    Decidable.byContradiction fun e => (not_lt.mpr h) (hΓ' j hj k hk (Ne.symm e) c hc d hd)
  have own (v) (hv : ChainConnected (10 * R.range) i.1.sites z v) : ∀ k ∈ Γ', v ∈ k.1.sites → k = j := by
    induction hv with
    | refl => exact fun k hk hzk => close k hk hzj hzk (by rw [supDist_self]; exact Nat.zero_le _)
    | @tail c d _ hs ih =>
      intro k hk hdk; obtain ⟨u, hu, hcu⟩ := cover c hs.1
      exact close k hk (ih u hu hcu ▸ hcu) hdk hs.2.2
  refine ⟨j, hj, hzj, own z Relation.ReflTransGen.refl, @fun b hb => ?_, @fun w hw => ?_⟩
  · obtain ⟨k, hk, hbk⟩ := bad b hb
    exact own _ (i.2.isCluster.2 z hz _ (fst_mem_sites_of_mem_bad i hb)) k hk (fst_mem_sites_of_mem_bad k hbk) ▸ hbk
  · obtain ⟨k, hk, hwk⟩ := site w hw
    exact own w (i.2.isCluster.2 z hz w (Finset.mem_union_right _ hw)) k hk (Finset.mem_union_right _ hwk) ▸ hwk
theorem mem_of_family_eq (hΓ : G.IsPairwiseFarApart Γ) (hΓ' : G.IsPairwiseFarApart Γ') (h1 : G.familyBadBonds Γ =
    G.familyBadBonds Γ') (h2 : G.familySites Γ = G.familySites Γ') {i : G.GasSpin} (hi : i ∈ Γ) : i ∈ Γ' := by
  obtain ⟨z, hz⟩ := i.2.isCluster.1
  obtain ⟨j, hj, hzj, _, hij⟩ := matching_spin hΓ' h1 h2 hi hz
  obtain ⟨k, _, _, hu, hji⟩ := matching_spin hΓ h1.symm h2.symm hj hzj
  have heq := hu i hi hz; subst k
  have he : i = j := Subtype.ext (Prod.ext (Finset.Subset.antisymm hij.1 hji.1) (Finset.Subset.antisymm hij.2 hji.2))
  exact he ▸ hj
theorem caseAvoids_iff (A : Finset (TorusSite n)) :
    G.CaseAvoids A (G.familyBadBonds Γ) (G.familySites Γ) ↔ ∀ i ∈ Γ, ¬ i.1.Touches A := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨h1, h2⟩ i hi (⟨b, hb, hA⟩ | ⟨z, hz, hA⟩)
    · exact h1 b (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hb⟩))
        (not_mem_recordedBad_of_mem_bad i hb) hA
    · exact h2 z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hz⟩))
        (not_mem_recordedSites_of_mem_sites i hz) hA
  · refine ⟨fun c hc hn hA => ?_, fun z hz hn hA => ?_⟩
    · exact match exists_of_mem_familyBadBonds hc hn with | ⟨i, hi, hb⟩ => h i hi (Or.inl ⟨c, hb, hA⟩)
    · exact match exists_of_mem_familySites hz hn with | ⟨i, hi, hzi⟩ => h i hi (Or.inr ⟨z, hzi, hA⟩)
theorem exists_family_of_coarseState_eq (hCs : FreeComponentsAreClusterSupports) (hfar : 64 * R.params.side ≤ R.range)
    {bad : Finset (TorusBond (n * R.params.side))} {Yt : Finset (TorusSite (n * R.params.side))}
    {b : BaseChoice R.params.side n} {W : TorusField (n * R.params.side)} {ω : Yt → R.labels.Ω}
    (hbm : bad ⊆ markedBonds R G.cut) (hs : coarseStateOf R G.cut W Yt ω bad b = G.state) :
    ∃ Γ, G.IsPairwiseFarApart Γ ∧ bad = G.familyBadBonds Γ ∧ Yt = G.familySites Γ := by
  set U := bad.image Prod.fst ∪ Yt ∪ sitesInBlocks R.params.side G.cut with hU
  set Att := attachedSites R.params.side R.range bad Yt G.cut with hAtt
  set Z' := storedBlocks R.params.side R.range bad Yt G.cut with hZ'
  have hcomp (X) (hX : X ∈ chainComponents (10 * R.range) U) (hm : (X ∩ sitesInBlocks R.params.side G.cut).Nonempty)
    (u) (hu : u ∈ X) : u ∈ Att := Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, hm⟩, hu⟩
  have hnear (u) (hu : u ∈ U) (hb : parentBlock R.params.side u ∈ Z') : u ∈ Att :=
    ClusterExpansionOfAStep.mem_attachedSites_of_parentBlock_mem R.range bad Yt G.cut (by omega) hu hb
  have hAz : ∀ u ∈ Att, parentBlock R.params.side u ∈ Z' := fun _ hu =>
    ClusterExpansionOfAStep.parentBlock_mem_storedBlocks R.range bad Yt G.cut hu
  have hbadiff (c) : c ∈ G.recordedBad ↔ c ∈ bad ∧ c.1 ∈ Att := by
    change c ∈ G.state.storedBadBonds ↔ _; rw [← hs, ClusterExpansionOfAStep.mem_storedBadBonds_coarseStateOf]
    exact ⟨fun h => ⟨h.1, hnear _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h.1))) h.2⟩, fun h => ⟨h.1, hAz _ h.2⟩⟩
  have hsiteiff (z) : z ∈ G.recordedSites ↔ z ∈ Yt ∧ z ∈ Att := by
    rw [← labelSet_state_eq, ← hs, ClusterExpansionOfAStep.mem_labelSet_coarseStateOf]
    exact ⟨fun h => ⟨h.1, hnear _ (Finset.mem_union_left _
      (Finset.mem_union_right _ h.1)) h.2⟩, fun h => ⟨h.1, hAz _ h.2⟩⟩
  have hatt (z) (hz : z ∈ G.anchorSites) : z ∈ Att := by
    have hstored := ClusterExpansionOfAStep.storedSites_subset_attached G.cut W Yt ω bad b (by omega)
    rw [hs, labelSet_state_eq] at hstored; apply hstored; unfold GasGround.anchorSites at hz
    rwa [Finset.union_assoc (sitesInBlocks R.params.side G.cut), Finset.union_comm (sitesInBlocks R.params.side G.cut)] at hz
  set X₀ := (chainComponents (10 * R.range) U).filter
    fun X => ¬ (X ∩ sitesInBlocks R.params.side G.cut).Nonempty with hX₀
  have hoff : ∀ X ∈ X₀, ∀ u ∈ X, u ∉ Att := fun X hX u hu hA => by
    obtain ⟨hXc, hn⟩ := Finset.mem_filter.mp hX
    obtain ⟨X', hf, huX⟩ := Finset.mem_biUnion.mp hA; obtain ⟨hX', hm⟩ := Finset.mem_filter.mp hf
    exact hn (eq_of_chainConnected_of_mem_chainComponents hXc hX' hu huX Relation.ReflTransGen.refl ▸ hm)
  have hCl (X) (hX : X ∈ X₀) : clusterSupportSites R.params.side (supportOfComponent R.params.side bad Yt X) = X ∧
      IsClusterSupport R.params.side R.range (supportOfComponent R.params.side bad Yt X) := by
    obtain ⟨hXc, hn⟩ := Finset.mem_filter.mp hX
    exact hCs n R.params.side R.range bad Yt G.cut X hXc
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn))
  have hsup (X) (hX : X ∈ X₀) : G.IsGasSupport (supportOfComponent R.params.side bad Yt X) := by
    obtain ⟨hXc, hn⟩ := Finset.mem_filter.mp hX
    refine ⟨(hCl X hX).2, fun c hc => ?_, fun z hz z' hz' => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨hbm h1, fun hst => hoff X hX c.1 h2 ?_⟩
      refine hnear c.1 (subset_of_mem_chainComponents hXc h2) ?_
      rw [isRecorded_iff_storedFieldBonds, ← hs, ClusterExpansionOfAStep.mem_storedFieldBonds_coarseStateOf] at hst
      exact hst.1
    · have hzX : z ∈ X := ((hCl X hX).1) ▸ hz
      obtain ⟨X', hf, hvX⟩ := Finset.mem_biUnion.mp (hatt z' hz'); obtain ⟨hX', hm⟩ := Finset.mem_filter.mp hf
      exact FarBlocks.lt_supDist_of_mem_chainComponents_of_ne hXc hX' (fun e => hn (e ▸ hm)) hzX hvX
  set Γ : Finset G.GasSpin := X₀.attach.image
    fun X => (⟨supportOfComponent R.params.side bad Yt X.1, hsup X.1 X.2⟩ : G.GasSpin) with hΓ
  have hmemΓ : ∀ X (hX : X ∈ X₀), (⟨supportOfComponent R.params.side bad Yt X, hsup X hX⟩ : G.GasSpin) ∈ Γ :=
    fun X hX => Finset.mem_image.mpr ⟨⟨X, hX⟩, Finset.mem_attach _ _, rfl⟩
  have hcompOf (u) (hu : u ∈ U) (hn : u ∉ Att) : ∃ X ∈ X₀, u ∈ X := by
    obtain ⟨X, hX, huX⟩ := TorusLumps.exists_mem_chainComponents (r := 10 * R.range) hu
    exact ⟨X, Finset.mem_filter.mpr ⟨hX, fun hm => hn (hcomp X hX hm u huX)⟩, huX⟩
  refine ⟨Γ, ?_, ?_, ?_⟩
  · intro i hi j hj hij z hz z' hz'; obtain ⟨⟨X, hX⟩, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨X', hX'⟩, -, rfl⟩ := Finset.mem_image.mp hj
    have hne : X ≠ X' := fun e => hij (by subst e; rfl)
    have h1 : z ∈ X := ((hCl X hX).1) ▸ hz; have h2 : z' ∈ X' := ((hCl X' hX').1) ▸ hz'
    exact FarBlocks.lt_supDist_of_mem_chainComponents_of_ne (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX').1 hne h1 h2
  · ext c
    constructor <;> intro hc
    · if hA : c.1 ∈ Att then exact Finset.mem_union_left _ ((hbadiff c).mpr ⟨hc, hA⟩) else ?negBond
      · obtain ⟨X, hX, hcX⟩ := hcompOf c.1
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))) hA
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hmemΓ X hX, Finset.mem_filter.mpr ⟨hc, hcX⟩⟩)
    · rcases Finset.mem_union.mp hc with a | a
      · exact ((hbadiff c).mp a).1
      · obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.mp a; obtain ⟨⟨X, hX⟩, -, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hci).1
  · ext z
    constructor <;> intro hz
    · if hA : z ∈ Att then exact Finset.mem_union_left _ ((hsiteiff z).mpr ⟨hz, hA⟩) else ?negSite
      · obtain ⟨X, hX, hzX⟩ := hcompOf z (Finset.mem_union_left _ (Finset.mem_union_right _ hz)) hA
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, hmemΓ X hX, Finset.mem_inter.mpr ⟨hz, hzX⟩⟩)
    · rcases Finset.mem_union.mp hz with a | a
      · exact ((hsiteiff z).mp a).1
      · obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp a; obtain ⟨⟨X, hX⟩, -, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_inter.mp hzi).1
end StepGas.FamilyCases
namespace ClusterExpansionOfAStep
open StepGas.FamilyCases in
theorem groundCasesAreFamilies_of_supports (hCs : FreeComponentsAreClusterSupports)
    : GroundCasesAreFamilies := by
  refine @fun R hfar n _ G hG => ⟨fun Γ hΓ c hc => ?_, fun Γ Γ' hΓ hΓ' h1 h2 => ?_, fun Γ A _ => caseAvoids_iff A,
    fun bad Yt b W ν hbm _ hs => exists_family_of_coarseState_eq hCs hfar hbm hs⟩
  · rcases Finset.mem_union.mp hc with a | a
    · exact (BlockZones.canonical_ground_data hG).2.1 a
    · exact match Finset.mem_biUnion.mp a with | ⟨i, hi, hci⟩ => (Finset.mem_filter.mp (i.2.bad_subset_free hci)).1
  · ext i; exact ⟨fun h => mem_of_family_eq hΓ hΓ' h1 h2 h, fun h => mem_of_family_eq hΓ' hΓ h1.symm h2.symm h⟩
end ClusterExpansionOfAStep
end YangMills.Construction
end
