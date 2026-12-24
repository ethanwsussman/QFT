import YangMills.Continuum.RealPieceIdentityProof
import YangMills.Response.Symmetry.InvariantTwoPointFunctionHasTopFrequencyZeroProof
open scoped ContDiff Classical
noncomputable section
namespace YangMills.Construction
open Complex (I)
open RealPlane ForwardTube Filter
namespace EuclideanFunctionals.HarmonicRotationCovariance
section Generic
variable {n : ℕ}
abbrev IndexPairPair (n : ℕ) : Type := {p : Fin n × Fin n × Fin n × Fin n // p.1 ≠ p.2.1 ∧ p.2.2.1 ≠ p.2.2.2}
def nonOrthogonalSet (p : IndexPairPair n) : Set (Fin n → RealPlane) :=
  {y | inner ℝ (y p.1.1 - y p.1.2.1) (y p.1.2.2.1 - y p.1.2.2.2) ≠ 0}
def genericTuples (n : ℕ) : Set (Fin n → RealPlane) := ⋂ p : IndexPairPair n, nonOrthogonalSet p
theorem dense_genericTuples : Dense (genericTuples n) := by
  have ho (p : IndexPairPair n) : IsOpen (nonOrthogonalSet p) := isOpen_ne_fun (by fun_prop) continuous_const
  refine dense_iInter_of_isOpen ho fun p => ?_
  obtain ⟨⟨i, j, k, l⟩, hij, hkl⟩ := p; let f (y : Fin n → RealPlane) := inner ℝ (y i - y j) (y k - y l)
  have ha : AnalyticOnNhd ℝ f Set.univ := by
    have hc (a : Fin n) : ContDiff ℝ ω (fun x : Fin n → RealPlane => x a) := contDiff_apply ℝ _ a
    exact (((hc i).sub (hc j)).inner ℝ ((hc k).sub (hc l))).analyticOnNhd
  -- Collinear tuples give a nonzero value for every pair of secants.
  let x (a : Fin n) : RealPlane := !₂[((a : ℕ) : ℝ), 0]
  have hd {a b : Fin n} (h : a ≠ b) : ((a : ℕ) : ℝ) - ((b : ℕ) : ℝ) ≠ 0 :=
    sub_ne_zero.mpr fun he => h (Fin.ext (by exact_mod_cast he))
  have hx : f x ≠ 0 := by simpa [f, x, ForwardTube.inner_eq_coord_sum] using And.intro (hd hij) (hd hkl)
  intro y; by_contra hy
  refine hx (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ y) ?_ (Set.mem_univ x))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
  exact not_not.mp fun hn => hz (subset_closure hn)
theorem mapPoints_rotate_mem_genericTuples {y : Fin n → RealPlane}
    (hy : y ∈ genericTuples n) (t : ℝ) : mapPoints (rotate t) y ∈ genericTuples n := by
  rw [genericTuples, Set.mem_iInter] at hy ⊢; rintro ⟨⟨i, j, k, l⟩, hij, hkl⟩
  let R := rotateIsometry t; change inner ℝ (R (y i) - R (y j)) (R (y k) - R (y l)) ≠ 0
  rw [← map_sub, ← map_sub, R.inner_map_map]; exact hy ⟨(i,j,k,l), hij, hkl⟩
theorem genericTuples_subset_ordered {q : ℕ} : genericTuples (q + 1) ⊆ orderedRealTuples q := fun ⦃y⦄ hy => by
  apply RotationRules.mem_orderedRealTuples_of_injective
  by_contra hnot; simp only [not_or, Function.Injective, not_forall] at hnot
  obtain ⟨⟨i, j, h₀, hij⟩, ⟨k, l, h₁, hkl⟩⟩ := hnot
  rw [genericTuples, Set.mem_iInter] at hy; refine hy ⟨(i,j,k,l), hij, hkl⟩ ?_
  change inner ℝ (y i - y j) (y k - y l) = 0
  have h₁' : y k 1 = y l 1 := h₁; simp [ForwardTube.inner_eq_coord_sum, (h₀ : y i 0 = y j 0), h₁']
end Generic
theorem continuousOn_of_holomorphicOnTuples {p : ℕ} {O : Set (Fin p → ℂ × ℂ)}
    {f : (Fin p → ℂ × ℂ) → ℂ} (h : HolomorphicOnTuples O f) : ContinuousOn f O := by
  exact (holomorphicOnTuples_iff_differentiableOn.1 h).2.continuousOn
section Identity
variable {q : ℕ} {S : ConnFamily} {φ₀ : openingAngles} {φ : Fin (q + 1) → realLabels}
theorem complexBoostTuple_add_mul_I (y : Fin (q + 1) → RealPlane) (t s : ℝ) :
    complexBoostTuple ((t : ℂ) + I * (s : ℂ)) (embedPlaneTuple y) =
      imagBoostTuple s (embedPlaneTuple (mapPoints (rotate t) y)) := funext fun i => by
  show complexBoost ((t : ℂ) + I * (s : ℂ)) (embedPlane (y i)) =
    complexBoost (I * (s : ℂ)) (embedPlane (rotate t (y i)))
  rw [← RotationRules.complexBoost_ofReal_embedPlane, TubeSemigroup.complexBoost_complexBoost, add_comm]

/-- On a generic tuple every real rotation is ordered. Stability under imaginary
boosts then puts the whole complex orbit in the union. The transformation law
of one harmonic extends to this orbit by the identity theorem. -/
theorem rotationFactor_of_generic
    (hst : ∀ s : ℝ, Set.MapsTo (imagBoostTuple s) (orderedTubeUnion q) (orderedTubeUnion q))
    (hsym : TubeUnionHarmonics.Symmetry S φ₀ φ)
    (hhol : ∀ h : ℤ, HolomorphicOnTuples (orderedTubeUnion q) (tubeUnionHarmonic S φ₀ φ h))
    {y : Fin (q + 1) → RealPlane} (hy : y ∈ genericTuples (q + 1))
    (t : ℝ) : RotationFactor S φ₀ φ y t := fun h => by
  let x := embedPlaneTuple y; let K := tubeUnionHarmonic S φ₀ φ h
  have hm (ζ : ℂ) : complexBoostTuple ζ x ∈ orderedTubeUnion q := by
    simpa only [x, ← complexBoostTuple_add_mul_I, mul_comm I, Complex.re_add_im] using
      hst ζ.im (genericTuples_subset_ordered (mapPoints_rotate_mem_genericTuples hy ζ.re))
  let z (u : ℂ) := complexBoostTuple (I * u) x
  have hz : Differentiable ℂ z := by unfold z complexBoostTuple complexBoost ofLightConeCoords; fun_prop
  obtain ⟨ho, hd⟩ := holomorphicOnTuples_iff_differentiableOn.1 (hhol h)
  have hc : Differentiable ℂ (K ∘ z) := fun u =>
    ((hd (z u) (hm (I * u))).differentiableAt (ho.mem_nhds (hm (I * u)))).comp u (hz u)
  have he : (fun u => K (z u)) = fun u : ℂ => Complex.exp (-(4 * (h : ℂ) * u)) * K x :=
    TwoPoints.EntireAngleContinuationProof.eq_of_forall_ofReal_eq
      hc
      (by fun_prop) (fun s => (hsym h x (genericTuples_subset_ordered hy)).2.2 s)
  have hzt : z (-I * (t : ℂ)) = embedPlaneTuple (mapPoints (rotate t) y) := by
    unfold z; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    exact funext fun i => RotationRules.complexBoost_ofReal_embedPlane t (y i)
  have ht := congrFun he (-I * (t : ℂ))
  rwa [hzt, show -(4 * (h : ℂ) * (-I * (t : ℂ))) = 4 * I * (h : ℂ) * (t : ℂ) by ring] at ht
theorem covariantBetweenOrdered_of
    (hgen : ∀ y ∈ genericTuples (q + 1), ∀ t : ℝ, RotationFactor S φ₀ φ y t) (hopen : IsOpen (orderedRealTuples q))
    (hcont : ∀ h : ℤ, ContinuousOn (tubeUnionHarmonic S φ₀ φ h) (orderedTubeUnion q)) :
    CovariantBetweenOrdered S φ₀ φ := fun y hy t hty h => by
  have hrotc : Continuous (mapPoints (n := q + 1) (RealPlane.rotate t)) :=
    continuous_pi fun i => (rotateIsometry t).continuous.comp (continuous_apply i)
  have hofc := HarmonicDensity.continuous_embedPlaneTuple (q + 1)
  have hc (x) (hx : x ∈ orderedRealTuples q) :
      ContinuousAt (fun a => tubeUnionHarmonic S φ₀ φ h (embedPlaneTuple a)) x :=
    ((hcont h).comp hofc.continuousOn (Set.mapsTo_preimage _ _)).continuousAt (hopen.mem_nhds hx)
  by_contra hne
  have hdiff := ((hc _ hty).comp hrotc.continuousAt).sub ((hc _ hy).const_mul (Complex.exp (4 * I * (h : ℂ) * (t : ℂ))))
  exact (mem_closure_iff_frequently.mp (dense_genericTuples y))
    ((hdiff.tendsto.eventually_ne (sub_ne_zero.mpr hne)).mono fun z hz hgen' =>
      hz (sub_eq_zero.mpr (hgen z hgen' t h)))
end Identity

theorem holds
    (hone : UnionKernel.Holds) (hharm : TubeUnionHarmonics.Holds) : Holds := fun m S d q hq φ => by
  obtain ⟨-, -, hunion, hinv⟩ := hone m S d q hq φ rightAngleZero 1
  have h := hharm m S d q hq φ; have hk := h.1.2
  exact covariantBetweenOrdered_of (fun _ hy => rotationFactor_of_generic (fun s z hz => (hinv z hz).1 s) h.2.2 hk hy)
    (hunion.2.1.preimage (HarmonicDensity.continuous_embedPlaneTuple _)) (fun k => continuousOn_of_holomorphicOnTuples (hk k))
end EuclideanFunctionals.HarmonicRotationCovariance

namespace EuclideanFunctionals.HarmonicDensity
open MeasureTheory Set
theorem integrable_profileIntegrand {n : ℕ} {α : Fin n → RealPlane → ℂ}
    (hα : ∀ i, Continuous (α i)) (hc : ∀ i, HasCompactSupport (α i)) {f : (Fin n → RealPlane) → ℂ}
    (hf : ContinuousOn f (Set.univ.pi fun i => tsupport (α i))) : Integrable (profileIntegrand α f) := by
  have hP : IsCompact (Set.univ.pi fun i => tsupport (α i)) := isCompact_univ_pi fun i => hc i
  rw [profileIntegrand, integrable_indicator_iff hP.measurableSet]
  refine ContinuousOn.integrableOn_compact hP ?_
  exact ContinuousOn.mul ((continuous_finsetProd _ fun i _ => (hα i).comp (continuous_apply i)).continuousOn) hf
theorem profileIntegral_sub {n : ℕ} {α : Fin n → RealPlane → ℂ} (hc : ∀ i, Continuous (α i))
    (hs : ∀ i, HasCompactSupport (α i)) {F G : (Fin n → RealPlane) → ℂ} (hF : ContinuousOn F
    (Set.univ.pi fun i => tsupport (α i))) (hG : ContinuousOn G (Set.univ.pi fun i => tsupport (α i))) :
    profileIntegral α (fun y => F y - G y) = profileIntegral α F - profileIntegral α G := by
  unfold profileIntegral
  rw [← integral_sub (integrable_profileIntegrand hc hs hF) (integrable_profileIntegrand hc hs hG)]
  simp only [profileIntegrand_eq, mul_sub]
theorem tsupport_complexifyProfiles {n : ℕ} (b : Fin n → RealPlane → ℝ) (i : Fin n) :
    tsupport (complexifyProfiles b i) = tsupport (b i) := by
  unfold tsupport; congr 1; ext y
  simp [Function.mem_support, complexifyProfiles]
/-- Products of normalized bumps recover values by shrinking their support
inside the open set. This also works for closed constraints such as real values. -/
theorem mem_of_profile_integrals {n : ℕ} {U : Set (Fin n → RealPlane)} {K : Set ℂ}
    {F : (Fin n → RealPlane) → ℂ} (hU : IsOpen U) (hF : ContinuousOn F U) (hK : IsClosed K)
    (h : ∀ b : Fin n → RealPlane → ℝ,
      (∀ i, complexifyProfiles b i ∈ complexProfiles) → (∀ i, complexifyProfiles b i ≠ 0) →
      (∀ y : Fin n → RealPlane, (∀ i, y i ∈ tsupport (complexifyProfiles b i)) → y ∈ U) →
      profileIntegral (complexifyProfiles b) F ∈ K) : ∀ c ∈ U, F c ∈ K := fun c hc => by
  rw [← hK.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hnear := (hF.continuousAt (hU.mem_nhds hc)) (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hc) hnear)
  let B (i : Fin n) : ContDiffBump (c i) := ⟨r/4, r/2, by positivity, by linarith⟩
  let b (i : Fin n) := (B i).normed volume; let α := complexifyProfiles b
  have hs (i) : ContDiff ℝ ∞ (b i) := (B i).contDiff_normed (μ := volume)
  have hm (i) : ∫ x, b i x = 1 := (B i).integral_normed (μ := volume)
  have hα (i) : α i ∈ complexProfiles := ⟨Complex.ofRealCLM.contDiff.comp ((hs i).of_le (by exact_mod_cast le_top)),
      ((B i).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero⟩
  have hne (i) : α i ≠ 0 := fun hz => by
    have hb : b i = 0 := funext fun x => by simpa [α, complexifyProfiles] using congrFun hz x
    simpa [hb] using hm i
  have hclose (y : Fin n → RealPlane) (hy : ∀ i, y i ∈ tsupport (α i)) : y ∈ Metric.ball c r := by
    refine (dist_pi_lt_iff hr).mpr fun i => ?_; have hi := hy i
    rw [show tsupport (α i) = tsupport (b i) from tsupport_complexifyProfiles b i,
      show tsupport (b i) = Metric.closedBall (c i) (r/2) from (B i).tsupport_normed_eq (μ := volume)] at hi
    exact (Metric.mem_closedBall.mp hi).trans_lt (half_lt_self hr)
  refine ⟨profileIntegral α F, h b hα hne (fun y hy => (hrU (hclose y hy)).1), ?_⟩
  have hmass : ∫ y : Fin n → RealPlane, ∏ i, b i (y i) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod]; exact Finset.prod_eq_one fun i _ => hm i
  have hconst : profileIntegral α (fun _ => F c) = F c := by
    simp only [profileIntegral, profileIntegrand_eq, α, complexifyProfiles, ← Complex.ofReal_prod,
      integral_mul_const, integral_complex_ofReal, hmass, Complex.ofReal_one, one_mul]
  have hsub : (Set.univ.pi fun i => tsupport (α i)) ⊆ U := fun y hy => (hrU (hclose y (fun i => hy i (mem_univ i)))).1
  rw [dist_eq_norm, ← hconst, ← profileIntegral_sub (α := α) (F := fun _ => F c) (fun i => (hα i).1.continuous)
    (fun i => (hα i).2) continuousOn_const (hF.mono hsub), profileIntegral, profileIntegrand_eq]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_of_integral_eq_one hmass).mul_const (ε/2)) (Filter.Eventually.of_forall fun y => ?_)) ?_
  · have hpos : 0 ≤ ∏ i, b i (y i) := Finset.prod_nonneg fun i _ => (B i).nonneg_normed (μ := volume) _
    simp only [α, complexifyProfiles, ← Complex.ofReal_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
    by_cases hz : ∏ i, b i (y i) = 0
    · simp [hz]
    have hy (i) : y i ∈ tsupport (α i) := by
      rw [show tsupport (α i) = tsupport (b i) from tsupport_complexifyProfiles b i]
      exact subset_tsupport _ fun hi => hz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    refine mul_le_mul_of_nonneg_left ?_ hpos
    rw [norm_sub_rev, ← dist_eq_norm]; exact (Metric.mem_ball.mp (hrU (hclose y hy)).2).le
  · rw [integral_mul_const, hmass, one_mul]; exact half_lt_self hε

theorem sub_eq_zero_of_profile_integrals {n : ℕ} {U : Set (Fin n → RealPlane)}
    {F G : (Fin n → RealPlane) → ℂ} (hU : IsOpen U) (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (h : ∀ α : Fin n → RealPlane → ℂ, (∀ i, α i ∈ complexProfiles) → (∀ i, α i ≠ 0) → (∀ y : Fin n → RealPlane,
    (∀ i, y i ∈ tsupport (α i)) → y ∈ U) → profileIntegral α F = profileIntegral α G) : ∀ y ∈ U, F y - G y = 0 := by
  refine mem_of_profile_integrals hU (hF.sub hG) (K := {0}) isClosed_singleton (@fun b hb hne hs => ?_)
  have hsub : (Set.univ.pi fun i => tsupport (complexifyProfiles b i)) ⊆ U :=
    fun y hy => hs y fun i => hy i (Set.mem_univ i)
  rw [Set.mem_singleton_iff, profileIntegral_sub
    (fun i => (hb i).1.continuous) (fun i => (hb i).2) (hF.mono hsub) (hG.mono hsub)]
  exact sub_eq_zero.2 (h _ hb hne hs)
end EuclideanFunctionals.HarmonicDensity

namespace ForwardTube.ProductIntegralDetermination
open Set
def timeSeparatedTuples (n : ℕ) (η : ℝ) : Set (Fin n → RealPlane) :=
  successiveDifferences ⁻¹' realTuplesTimeAbove (n - 1) η
theorem continuous_successiveDifferences (n : ℕ) : Continuous (successiveDifferences (n := n)) :=
  continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _)
theorem isOpen_realTuplesTimeAbove (p : ℕ) (η : ℝ) : IsOpen (realTuplesTimeAbove p η) := by
  rw [realTuplesTimeAbove, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((EuclideanSpace.proj (0 : Fin 2) : RealPlane →L[ℝ] ℝ).continuous.comp (continuous_apply i))
theorem isOpen_timeSeparatedTuples (n : ℕ) (η : ℝ) : IsOpen (timeSeparatedTuples n η) :=
  (isOpen_realTuplesTimeAbove _ η).preimage (continuous_successiveDifferences n)
theorem exists_successiveDifferences_eq {n : ℕ} (v : Fin (n - 1) → RealPlane) :
    ∃ y : Fin n → RealPlane, successiveDifferences y = v := by
  let w : ℕ → RealPlane := fun k => if h : k < n - 1 then v ⟨k, h⟩ else 0
  refine ⟨fun i => ∑ k ∈ Finset.range i, w k, funext fun i => ?_⟩
  simp [successiveDifferences, Finset.sum_range_succ, w]
end ForwardTube.ProductIntegralDetermination

namespace EuclideanFunctionals.AngleFunctionOnPencil
open MeasureTheory
variable {m : SharpScale} {S : ConnFamily} {q : ℕ}
theorem norm_lightConePlus_embedPlane (d : RealPlane) : ‖lightConePlus (embedPlane d)‖ = ‖d‖ := by
  suffices h1 : ‖lightConePlus (embedPlane d)‖ ^ 2 = ‖d‖ ^ 2 from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  · rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [lightConePlus, embedPlane, Fin.sum_univ_two]; ring
theorem lightConeMinus_embedPlane (d : RealPlane) :
    lightConeMinus (embedPlane d) = (starRingEnd ℂ) (lightConePlus (embedPlane d)) := by
  simp [lightConePlus, lightConeMinus, embedPlane, sub_eq_add_neg]
theorem re_lightConePlus_boost (d : RealPlane) (ζ : ℂ) : (lightConePlus (complexBoost ζ (embedPlane d))).re =
      ‖d‖ * Real.exp (-ζ.im) * Real.cos (Complex.arg (lightConePlus (embedPlane d)) + ζ.re) := by
  let z := lightConePlus (embedPlane d)
  have h : (‖d‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I) = z := by
    rw [← norm_lightConePlus_embedPlane d]; exact Complex.norm_mul_exp_arg_mul_I z
  rw [lightConePlus_complexBoost]
  calc
    _ = ((‖d‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * I + I * ζ)).re := by
      rw [Complex.exp_add, ← mul_assoc, h, mul_comm]
    _ = _ := by
      rw [Complex.re_ofReal_mul, Complex.exp_re]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
        Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_add, mul_assoc, z]
theorem re_lightConeMinus_boost (d : RealPlane) (ζ : ℂ) : (lightConeMinus (complexBoost ζ (embedPlane d))).re =
      ‖d‖ * Real.exp ζ.im * Real.cos (Complex.arg (lightConePlus (embedPlane d)) + ζ.re) := by
  have h := re_lightConePlus_boost d ((starRingEnd ℂ) ζ); rw [Complex.conj_im, neg_neg, Complex.conj_re] at h
  rw [← h, lightConeMinus_complexBoost, lightConePlus_complexBoost, lightConeMinus_embedPlane]
  have e : Complex.exp (-(I * ζ)) = (starRingEnd ℂ) (Complex.exp (I * (starRingEnd ℂ) ζ)) := by
    rw [← Complex.exp_conj]; simp
  rw [e, ← map_mul, Complex.conj_re]
theorem exists_near_rightAngle (t : ℝ) : ∃ υ : rightAngleMultiples, |t - (υ : ℝ)| ≤ Real.pi / 4 := by
  refine ⟨⟨round (t / (Real.pi / 2)) * (Real.pi / 2), round (t / (Real.pi / 2)), rfl⟩, ?_⟩
  have hp : 0 < Real.pi / 2 := by positivity
  show |t - (round (t / (Real.pi / 2)) : ℝ) * (Real.pi / 2)| ≤ Real.pi / 4
  rw [← div_le_div_iff_of_pos_right hp, ← abs_of_pos hp, ← abs_div, sub_div]
  simp only [abs_of_pos hp, mul_div_cancel_right₀ _ hp.ne']
  exact (abs_sub_round _).trans_eq (by field_simp; norm_num)
theorem openingAngleCos_pos (φ : openingAngles) : 0 < openingAngleCos φ := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [φ.2.1], by linarith [φ.2.2]⟩

theorem re_boost_lower_bound {φ₀ : openingAngles} {d : RealPlane} (hd : d ∈ coneSector φ₀)
    {r : ℝ} (hr : r ≤ ‖d‖) (hr0 : 0 ≤ r) {ζ : ℂ} (hθ : |ζ.re| ≤ Real.pi / 4) :
    openingAngleCos φ₀ * r * Real.exp (-|ζ.im|) ≤ (lightConePlus (complexBoost ζ (embedPlane d))).re ∧
      openingAngleCos φ₀ * r * Real.exp (-|ζ.im|) ≤ (lightConeMinus (complexBoost ζ (embedPlane d))).re := by
  have hc0 := openingAngleCos_pos φ₀; have hβ := hd.2
  have habs : |Complex.arg (lightConePlus (embedPlane d)) + ζ.re| ≤ (φ₀ : ℝ) + Real.pi / 4 :=
    (abs_add_le _ _).trans (by linarith)
  have hcos : openingAngleCos φ₀ ≤ Real.cos (Complex.arg (lightConePlus (embedPlane d)) + ζ.re) := by
    rw [← Real.cos_abs (Complex.arg (lightConePlus (embedPlane d)) + ζ.re)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [φ₀.2.2, Real.pi_pos]) habs
  have hE (x : ℝ) (hx : -|ζ.im| ≤ x) : openingAngleCos φ₀ * r * Real.exp (-|ζ.im|) ≤
      ‖d‖ * Real.exp x * Real.cos (Complex.arg (lightConePlus (embedPlane d)) + ζ.re) := by
    rw [mul_comm (‖d‖ * Real.exp x), ← mul_assoc]
    exact mul_le_mul (mul_le_mul hcos hr hr0 (hc0.le.trans hcos)) (Real.exp_le_exp.2 hx)
      (Real.exp_pos _).le (mul_nonneg (hc0.le.trans hcos) (norm_nonneg _))
  rw [re_lightConePlus_boost, re_lightConeMinus_boost]
  exact ⟨hE _ (neg_le_neg (le_abs_self ζ.im)), hE _ (neg_abs_le ζ.im)⟩
theorem rpow_margin {ρ p σ z C a : ℝ} (hρ : 0 < ρ) (hp : 0 ≤ p) (hσ : 0 ≤ σ) (hz : min 1 (ρ * Real.exp (-σ)) ≤ z)
    (ha : 0 ≤ a) (hb : a ≤ C * z ^ (-p)) : a ≤ C * (min 1 ρ) ^ (-p) * Real.exp (p * σ) := by
  have h : min 1 ρ * Real.exp (-σ) ≤ z :=
    (le_min (mul_le_one₀ (min_le_left _ _) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le)).trans hz
  have hpos := mul_pos (lt_min one_pos hρ) (Real.exp_pos (-σ))
  have hc := nonneg_of_mul_nonneg_left (ha.trans hb) (Real.rpow_pos_of_pos (hpos.trans_le h) (-p))
  have hr := Real.rpow_le_rpow_of_nonpos hpos h (neg_nonpos.mpr hp)
  rw [Real.mul_rpow (lt_min one_pos hρ).le (Real.exp_pos _).le, ← Real.exp_mul, neg_mul_neg, mul_comm σ] at hr
  rw [mul_assoc]; exact hb.trans (mul_le_mul_of_nonneg_left hr hc)
theorem min_le_tubeMargin (hq : 1 ≤ q) {v : Fin q → ℂ × ℂ} {ρ : ℝ}
    (h : ∀ i, ρ ≤ (lightConePlus (v i)).re ∧ ρ ≤ (lightConeMinus (v i)).re) : min 1 ρ ≤ tubeMargin v := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact le_min (min_le_left _ _) (le_ciInf fun i => (min_le_right _ _).trans (le_min (h i).1 (h i).2))

/-- The angle function is the restriction of the holomorphic union kernel to
one complex orbit. On each strip evaluate it in the corresponding frame. -/
theorem holds (hkernels : PlaneKernelProps.Holds) (hone : UnionKernel.Holds) : Holds :=
    fun m S d q hq y hy φ => by
  have hkernel := hkernels m S d q hq φ
  have hU := (hone m S d q hq φ rightAngleZero 1).2.2.1
  have hgap : 0 < minGapLength (Nat.succ_le_succ hq) y := (Finset.lt_inf'_iff _).2 fun i _ => norm_pos_iff.2 (hy i).1
  let ρ := openingAngleCos d.angle * minGapLength (Nat.succ_le_succ hq) y
  have hρ : 0 < ρ := mul_pos (openingAngleCos_pos d.angle) hgap
  -- The same quantitative margin gives membership in the frame and the growth bound.
  have hgeo {ζ : ℂ} (hs : |ζ.re| ≤ Real.pi / 4) : complexBoostTuple ζ (planeTupleDiffs y) ∈ forwardTubePow q ∧
      min 1 (ρ * Real.exp (-|ζ.im|)) ≤ tubeMargin (complexBoostTuple ζ (planeTupleDiffs y)) := by
    have hb (i : Fin q) := re_boost_lower_bound (hy i)
      (Finset.inf'_le (fun j => ‖successiveDifferences (n := q + 1) y j‖) (Finset.mem_univ i)) hgap.le hs
    have hp := mul_pos hρ (Real.exp_pos (-|ζ.im|))
    exact ⟨fun i _ => ⟨hp.trans_le (hb i).1, hp.trans_le (hb i).2⟩, min_le_tubeMargin hq hb⟩
  let z (ζ : ℂ) := complexBoostTuple ζ (embedPlaneTuple y)
  have hframe (υ : rightAngleMultiples) (ζ : ℂ) :
      unrotate υ (complexDifferences (z ζ)) = complexBoostTuple (ζ - ((υ : ℝ) : ℂ)) (planeTupleDiffs y) := by
    unfold z planeTupleDiffs
    rw [RotationRules.differences_boost, complexDifferences_embedPlaneTuple]; funext i
    simp only [unrotate, complexBoostTuple, TubeSemigroup.complexBoost_complexBoost, Complex.ofReal_neg,
      sub_eq_add_neg, add_comm]
  have hmem (υ : rightAngleMultiples) {ζ : ℂ} (hs : |(ζ - ((υ : ℝ) : ℂ)).re| ≤ Real.pi / 4) :
      z ζ ∈ orderedTube υ 1 := fun i => by
    rw [RotationRules.rotatedForwardTube_eq_preimage]
    change unrotate υ (complexDifferences (z ζ)) i ∈ forwardTube
    rw [hframe]; exact (hgeo hs).1 i (Set.mem_univ i)
  have hP (υ : rightAngleMultiples) {ζ : ℂ} (hs : |(ζ - ((υ : ℝ) : ℂ)).re| ≤ Real.pi / 4) :
      angleFunction S d.angle y φ ζ = planeKernel S φ (complexBoostTuple (ζ - ((υ : ℝ) : ℂ)) (planeTupleDiffs y)) := by
    change unionKernel S φ (z ζ) = _; rw [hU.1 υ 1 _ (hmem υ hs)]
    change planeKernel S φ (unrotate υ (complexDifferences (z ζ))) = _; rw [hframe]
  have hrealAll (t : ℝ) : (angleFunction S d.angle y φ (t : ℂ)).im = 0 := by
    obtain ⟨υ, hυ⟩ := exists_near_rightAngle t
    have hs : |((t : ℂ) - ((υ : ℝ) : ℂ)).re| ≤ Real.pi / 4 := by simpa using hυ
    rw [hP υ hs]
    refine hkernel.real _ ⟨(hgeo hs).1, fun i => RealPlane.rotate (t - (υ : ℝ))
      (successiveDifferences (n := q + 1) y i), fun i => ?_⟩
    rw [← Complex.ofReal_sub]
    exact RotationRules.complexBoost_ofReal_embedPlane (t - (υ : ℝ)) (successiveDifferences (n := q + 1) y i)

  refine ⟨?_, ?_, @fun t s => ?_⟩
  · obtain ⟨hopen, hd⟩ := holomorphicOnTuples_iff_differentiableOn.1 hU.2.2
    have hz : Differentiable ℂ z := by unfold z complexBoostTuple complexBoost ofLightConeCoords; fun_prop
    intro ζ; obtain ⟨υ, hυ⟩ := exists_near_rightAngle ζ.re
    have hm : z ζ ∈ orderedTubeUnion q := Set.mem_iUnion.2 ⟨υ, Set.mem_iUnion.2 ⟨1, hmem υ (by simpa using hυ)⟩⟩
    exact ((hd _ hm).differentiableAt (hopen.mem_nhds hm)).comp ζ (hz ζ)
  · refine ⟨?_, hrealAll⟩
    · funext ζ; obtain ⟨υ, hυ⟩ := exists_near_rightAngle ζ.re; obtain ⟨k, hk⟩ := υ.2
      let υ' : rightAngleMultiples :=
        ⟨(υ : ℝ) + Real.pi / 2, k + 1, by rw [hk]; push_cast; ring⟩
      have hs' : |(ζ + ((Real.pi / 2 : ℝ) : ℂ) - ((υ' : ℝ) : ℂ)).re| ≤ Real.pi / 4 := by
        simpa only [υ', Complex.sub_re, Complex.add_re, Complex.ofReal_re, add_sub_add_right_eq_sub] using hυ
      rw [hP υ' hs', hP υ (by simpa using hυ)]; simp only [υ', Complex.ofReal_add, add_sub_add_right_eq_sub]
  · have hp : 0 ≤ d.base.expo * ((q + 1 : ℕ) : ℝ) := mul_nonneg d.base.expo_pos.le (Nat.cast_nonneg _)
    obtain ⟨υ, hυ⟩ := exists_near_rightAngle t
    have hs : |((t : ℂ) + I * (s : ℂ) - ((υ : ℝ) : ℂ)).re| ≤ Real.pi / 4 := by simpa using hυ
    rw [hP υ hs]; obtain ⟨hmem, hbound⟩ := hgeo hs
    exact rpow_margin hρ hp (abs_nonneg s) (by simpa using hbound) (norm_nonneg _) (hkernel.bound _ hmem)
end EuclideanFunctionals.AngleFunctionOnPencil

namespace EuclideanFunctionals.DistinctHarmonics
open Coordinates Topology
variable {q : ℕ}
theorem exists_angle_injective_fst {n : ℕ} {y : Fin n → RealPlane} (hy : Function.Injective y) :
    ∃ t : ℝ, Function.Injective fun i => mapPoints (rotate t) y i 0 := by
  obtain ⟨s, hs⟩ := (TwoPointTopFrequency.generic_directions hy).exists; exact ⟨Real.arctan s, hs⟩
theorem injectivePointTuples_props (n : ℕ) :
    IsOpen (injectivePointTuples n) ∧ IsConnected (injectivePointTuples n) := by
  let v (i : Fin n) : RealPlane := !₂[0, (i.val : ℝ)]
  have hv : Function.Injective v := fun {i j} h => by
    have he : (i.val : ℝ) = j.val := by simpa [v] using congrArg (fun z : RealPlane => z 1) h
    apply Fin.ext; exact_mod_cast he
  refine ⟨?_, ⟨v, hv⟩, isPreconnected_of_forall_pair fun x hx x' hx' => ?_⟩
  · let J := {p : Fin n × Fin n // p.1 ≠ p.2}
    have he : injectivePointTuples n = {y : Fin n → RealPlane | ∀ p : J, y p.1.1 ≠ y p.1.2} := by
      ext y; exact ⟨fun h p e => p.2 (h e), fun h i j e => by_contra fun hn => h ⟨(i,j),hn⟩ e⟩
    rw [he, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply p.1.1) (continuous_apply p.1.2)
  -- Choose one projection separating both tuples. Move each to the same tuple in its kernel.
  obtain ⟨s, hs, hs'⟩ := ((TwoPointTopFrequency.generic_directions (y := x) hx).and
    (TwoPointTopFrequency.generic_directions (y := x') hx')).exists
  let R := rotateIsometry (Real.arctan s); let y := R.symm ∘ v
  have hy : Function.Injective y := R.symm.injective.comp hv
  have hy0 (i) : R (y i) 0 = 0 := by simp [y, v]
  have path (z : Fin n → RealPlane) (hz : Function.Injective fun i => R (z i) 0) :
      segment ℝ z y ⊆ injectivePointTuples n := by
    rintro _ ⟨a, b, -, -, hab, rfl⟩; by_cases ha : a = 0
    · subst a; rw [zero_add] at hab; rwa [zero_smul, zero_add, hab, one_smul]
    intro i j e; have he := congrArg (fun u : RealPlane => R u 0) e
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply,
      hy0, smul_eq_mul, mul_zero, add_zero] at he
    exact hz (mul_left_cancel₀ ha he)
  exact ⟨_, Set.union_subset (path x hs) (path x' hs'), Or.inl (left_mem_segment ℝ x y),
    Or.inr (left_mem_segment ℝ x' y), IsPreconnected.union y (right_mem_segment ℝ x y) (right_mem_segment ℝ x' y)
      (convex_segment x y).isPreconnected (convex_segment x' y).isPreconnected⟩
def boostTupleLinear (ζ : ℂ) (p : ℕ) : (Fin p → ℂ × ℂ) →ₗ[ℂ] Fin p → ℂ × ℂ :=
  LinearMap.pi fun i => (RotationRules.isLinearMap_complexBoost ζ).mk' _ ∘ₗ LinearMap.proj i
structure Inputs (S : ConnFamily) (φ₀ : openingAngles) (q : ℕ) : Prop where
  union_isOpen : IsOpen (orderedTubeUnion q)
  covariant : ∀ φ : Fin (q + 1) → realLabels, HarmonicRotationCovariance.CovariantBetweenOrdered S φ₀ φ
  holomorphic : ∀ (φ : Fin (q + 1) → realLabels) (h : ℤ),
    HolomorphicOnTuples (orderedTubeUnion q) (tubeUnionHarmonic S φ₀ φ h)
  symmetry : ∀ φ : Fin (q + 1) → realLabels, TubeUnionHarmonics.Symmetry S φ₀ φ

variable {S : ConnFamily} {φ₀ : openingAngles}
namespace Inputs
theorem exists_rotate_ordered {y : Fin (q + 1) → RealPlane} (hy : y ∈ injectivePointTuples (q + 1)) :
    ∃ t : ℝ, mapPoints (rotate t) y ∈ orderedRealTuples q := by
  obtain ⟨t, ht⟩ := exists_angle_injective_fst (y := y) hy
  exact ⟨t, RotationRules.mem_orderedRealTuples_of_injective (.inl ht)⟩
variable (F : Inputs S φ₀ q) (φ : Fin (q + 1) → realLabels) (h : ℤ)
include F
theorem rotatedHarmonic_indep {y : Fin (q + 1) → RealPlane} {t t' : ℝ}
    (ht : mapPoints (rotate t) y ∈ orderedRealTuples q) (ht' : mapPoints (rotate t') y ∈ orderedRealTuples q) :
    rotatedHarmonic S φ₀ φ h t y = rotatedHarmonic S φ₀ φ h t' y := by
  have hrot : mapPoints (rotate (t' - t)) (mapPoints (rotate t) y) = mapPoints (rotate t') y := funext fun i => by
    simp [mapPoints, ProductMotions.rotate_rotate]
  have hc := F.covariant φ _ ht (t' - t) (by rw [hrot]; exact ht') h
  rw [hrot] at hc; simp only [rotatedHarmonic]
  rw [hc, ← mul_assoc, ← Complex.exp_add]; congr 2
  push_cast; ring
theorem distinctHarmonic_eq_rotated (y : Fin (q + 1) → RealPlane) (t : ℝ) (ht : mapPoints (rotate t) y ∈
    orderedRealTuples q) : distinctHarmonic S φ₀ φ h y = rotatedHarmonic S φ₀ φ h t y := F.rotatedHarmonic_indep φ h
    (Classical.epsilon_spec (p := fun t : ℝ => mapPoints (rotate t) y ∈ orderedRealTuples q) ⟨t, ht⟩) ht
theorem analytic_distinct : AnalyticOnNhd ℝ (distinctHarmonic S φ₀ φ h) (injectivePointTuples (q + 1)) := by
  intro y hy; obtain ⟨t, ht⟩ := exists_rotate_ordered hy
  let R := ContinuousLinearEquiv.piCongrRight fun _ : Fin (q + 1) => (rotateIsometry t).toContinuousLinearEquiv
  let A := (embedPlaneTupleCLM (q + 1)).comp R.toContinuousLinearMap; have hm : A y ∈ orderedTubeUnion q := ht
  have hG := analyticOnNhd_of_holomorphicOnTuples (F.holomorphic φ h) _ hm
  let C : ℂ := Complex.exp (-(4 * I * (h : ℂ) * (t : ℂ)))
  refine ((analyticAt_const (v := C)).mul (hG.restrictScalars.comp (A.analyticAt y))).congr ?_
  filter_upwards [A.continuous.continuousAt.eventually_mem (F.union_isOpen.mem_nhds hm)] with a ha
  exact (F.distinctHarmonic_eq_rotated φ h a t ha).symm
theorem distinctHarmonic_extends (y : Fin (q + 1) → RealPlane) (hy : y ∈ orderedRealTuples q) :
    distinctHarmonic S φ₀ φ h y = tubeUnionHarmonic S φ₀ φ h (embedPlaneTuple y) := by
  have h0 : mapPoints (rotate 0) y = y := funext fun i => ProductMotions.rotate_zero (y i)
  rw [F.distinctHarmonic_eq_rotated φ h y 0 (by rw [h0]; exact hy)]
  simp [rotatedHarmonic, h0]
theorem isLabelInvariant_distinct : IsLabelInvariant S φ₀ φ h := fun ς y hy => by
  obtain ⟨t, hi⟩ := exists_angle_injective_fst (y := y) hy
  have ht : mapPoints (rotate t) y ∈ orderedRealTuples q := RotationRules.mem_orderedRealTuples_of_injective (.inl hi)
  have ht' : mapPoints (rotate t) (permuteTuple ς y) ∈ orderedRealTuples q :=
    RotationRules.mem_orderedRealTuples_of_injective (.inl (hi.comp ς.injective))
  rw [F.distinctHarmonic_eq_rotated _ h _ t ht', F.distinctHarmonic_eq_rotated φ h _ t ht]
  simp only [rotatedHarmonic]
  exact congrArg (Complex.exp (-(4 * I * (h : ℂ) * (t : ℂ))) * ·) (((F.symmetry φ) h _ ht).1 ς)
theorem isTranslationInvariant_distinct : IsTranslationInvariant S φ₀ φ h := fun u y hy => by
  obtain ⟨t, hi⟩ := exists_angle_injective_fst (y := y) hy
  have ht : mapPoints (rotate t) y ∈ orderedRealTuples q := RotationRules.mem_orderedRealTuples_of_injective (.inl hi)
  have hcomm : mapPoints (rotate t) (translateTuple y u) = translateTuple (mapPoints (rotate t) y) (rotate t u) :=
    funext fun i => map_add (rotateIsometry t) (y i) u
  have ht' : mapPoints (rotate t) (translateTuple y u) ∈ orderedRealTuples q := by
    refine hcomm.symm ▸ RotationRules.mem_orderedRealTuples_of_injective (.inl ?_)
    exact @fun i j h => hi (by simpa [translateTuple] using h)
  rw [F.distinctHarmonic_eq_rotated φ h _ t ht', F.distinctHarmonic_eq_rotated φ h _ t ht]
  rw [rotatedHarmonic, rotatedHarmonic, hcomm]
  have he : embedPlaneTuple (translateTuple (mapPoints (rotate t) y) (rotate t u)) =
      addConstTuple (embedPlaneTuple (mapPoints (rotate t) y)) (embedPlane (rotate t u)) := by
    funext i; simp [embedPlaneTuple, translateTuple, addConstTuple, embedPlane]
  rw [he, (F.symmetry φ h _ ht).2.1]
theorem isRotationCovariant_distinct : IsRotationCovariant S φ₀ φ h := fun y hy t => by
  obtain ⟨t', ht'⟩ := exists_rotate_ordered (y := mapPoints (rotate t) y) ((rotateIsometry t).injective.comp hy)
  have hrot : mapPoints (rotate t') (mapPoints (rotate t) y) = mapPoints (rotate (t' + t)) y :=
    funext fun i => ProductMotions.rotate_rotate t' t (y i)
  have ht'' : mapPoints (rotate (t' + t)) y ∈ orderedRealTuples q := hrot ▸ ht'
  rw [F.distinctHarmonic_eq_rotated φ h _ t' ht', F.distinctHarmonic_eq_rotated φ h _ (t' + t) ht'']
  simp only [rotatedHarmonic]; rw [hrot, ← mul_assoc, ← Complex.exp_add]; congr 2
  push_cast; ring
end Inputs

theorem holds (hone : UnionKernel.Holds) (hharm : TubeUnionHarmonics.Holds) (hcov : HarmonicRotationCovariance.Holds)
    (htop : MaxFrequencyFacts.Holds) :
    Holds := fun m S d q hq h φ => by
  obtain ⟨-, -, hunion, -⟩ := hone m S d q hq φ rightAngleZero 1
  have F : Inputs S d.angle q :=
    { union_isOpen := hunion.2.1
      covariant := hcov m S d q hq
      holomorphic := fun ψ => (hharm m S d q hq ψ).1.2
      symmetry := fun ψ => (hharm m S d q hq ψ).2.2 }
  obtain ⟨hG, hGc⟩ := injectivePointTuples_props (q + 1)
  refine ⟨?_, ⟨F.analytic_distinct φ h, hGc, hG⟩, F.isLabelInvariant_distinct φ h,
    F.isTranslationInvariant_distinct φ h, F.isRotationCovariant_distinct φ h, ?_⟩
  · refine @fun y hy s => ((hharm m S d q hq φ).1.1 _ hy s).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [F.distinctHarmonic_extends φ k y hy]
  · intro h1; obtain ⟨y, hy, ψ, hne⟩ := (htop m S d).2.2 q hq h1
    have hi : Function.Injective (fun i => y i 0) := by
      apply StrictMono.injective; refine Fin.strictMono_iff_lt_succ.2 fun i => sub_pos.mp ?_
      exact RotationRules.coneSector_subset_openRightHalf d.angle (hy i)
    refine ⟨ψ, y, fun _ _ e => hi (congrArg (fun a : RealPlane => a 0) e), ?_⟩
    have hmem : -(maxFrequency S d.angle (q + 1) : ℤ) ∈ MaxFrequencyFacts.symmIcc (maxFrequency S d.angle (q + 1)) := by
      rw [MaxFrequencyFacts.symmIcc, Finset.mem_Icc]; omega
    rw [F.distinctHarmonic_extends ψ _ y
      (RotationRules.mem_orderedRealTuples_of_injective (.inl hi)), (hharm m S d q hq ψ).2.1 y hy _ hmem]
    exact hne
end EuclideanFunctionals.DistinctHarmonics

open Topology
namespace EuclideanFunctionals.TubeUnionHarmonicsProof
theorem sampleCombination_eq_of_expansion {F : Finset ℤ} {p : ℕ} {W : ℤ → Fin p → ℂ}
    (hW : IsSampleInversion F W) (S : ConnFamily) {q : ℕ} (φ : Fin (q + 1) → realLabels)
    (z : Fin (q + 1) → ℂ × ℂ) (b : ℤ → ℂ) (hb : ∀ s : ℝ, unionKernel S φ (imagBoostTuple s z) = ∑ k ∈ F,
    b k * Complex.exp (-(4 * (k : ℂ) * (s : ℂ)))) {h : ℤ} (hh : h ∈ F) : sampleCombination W S φ h z = b h := by
  rw [sampleCombination, ← hW b h hh]; exact Finset.sum_congr rfl fun j _ => by rw [hb]
section
variable (hOne : UnionKernel.Holds)
variable (hTop : MaxFrequencyFacts.Holds)
variable {m : SharpScale}
include hOne m
theorem differentiableOn_boostedFunction {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ} (hq : 1 ≤ q)
    (φ : Fin (q + 1) → realLabels) (s : ℝ) : DifferentiableOn ℂ (fun z => unionKernel S φ (imagBoostTuple s z))
      (orderedTubeUnion q) := by
  have hone := hOne m S d q hq φ rightAngleZero 1
  have hKd := (holomorphicOnTuples_iff_differentiableOn.1 hone.2.2.1.2.2).2
  have hd : Differentiable ℂ (imagBoostTuple (n := q + 1) s) :=
    (DistinctHarmonics.boostTupleLinear (I * (s : ℂ)) (q + 1)).toContinuousLinearMap.differentiable
  exact hKd.comp hd.differentiableOn fun z hz => (hone.2.2.2 z hz).1 s
theorem differentiableOn_sampleCombination {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ} (hq : 1 ≤ q)
    {p : ℕ} (W : ℤ → Fin p → ℂ) (φ : Fin (q + 1) → realLabels) (h : ℤ) :
    DifferentiableOn ℂ (sampleCombination W S φ h) (orderedTubeUnion q) := by
  exact DifferentiableOn.fun_sum fun j _ => (differentiableOn_boostedFunction hOne d hq φ _).const_mul _
include hTop in
theorem hasHarmonicExpansion_sampleCombination {S : ConnFamily} (d : PlaneDataWithAperture m S) {q : ℕ} (hq : 1 ≤ q)
    {p : ℕ} {W : ℤ → Fin p → ℂ}
    (hW : IsSampleInversion (Finset.Icc (-(maxFrequency S d.angle (q + 1) : ℤ)) (maxFrequency S d.angle (q + 1) : ℤ)) W)
    (ψ : Fin (q + 1) → realLabels) :
    HasHarmonicExpansion S d.angle ψ (sampleCombination W S ψ) := fun w hw s => by
  -- Straighten the complex tuple once. All imaginary boosts, including the
  -- interpolation samples, have the same values in the resulting frame.
  obtain ⟨υ, hw⟩ := Set.mem_iUnion.mp hw
  obtain ⟨ς, hw⟩ := Set.mem_iUnion.mp hw
  let φ := permuteTuple ς ψ
  let z := complexBoostTuple ((-(υ : ℝ) : ℝ) : ℂ) (permuteTuple ς w)
  have hv (i) : complexDifferences z i ∈ forwardTube := by
    unfold z; rw [RotationRules.differences_boost]
    have hi := hw i; rwa [RotationRules.rotatedForwardTube_eq_preimage] at hi
  have hfirst := (RotationRules.boosted_kernel hOne d hq ψ υ ς w (complexDifferences z)
    (RotationRules.differences_boost _ _) hv).2
  obtain ⟨hz, hbase⟩ := RotationRules.boosted_kernel hOne d hq φ rightAngleZero 1 z
    (complexDifferences z) (by
      change _ = complexBoostTuple ((-(0 : ℝ) : ℝ) : ℂ) (complexDifferences z)
      rw [neg_zero, Complex.ofReal_zero]
      exact funext fun i => (TubeSemigroup.complexBoost_zero _).symm) hv
  have he (t) : unionKernel S ψ (imagBoostTuple t w) = unionKernel S φ (imagBoostTuple t z) :=
    (hfirst t).trans (hbase t).symm
  simp only [sampleCombination, he]
  obtain ⟨hopen, hconv, -⟩ := (hOne m S d q hq φ rightAngleZero 1).1
  have hsub : orderedTube rightAngleZero (1 : Equiv.Perm (Fin (q + 1))) ⊆ orderedTubeUnion q :=
    fun x hx => Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_, hx⟩⟩
  have hg : DifferentiableOn ℂ (fun w => unionKernel S φ
      (imagBoostTuple s w) -
      ∑ h ∈ Finset.Icc (-(maxFrequency S d.angle (q + 1) : ℤ)) (maxFrequency S d.angle (q + 1) : ℤ),
        sampleCombination W S φ h w * Complex.exp (-(4 * (h : ℂ) * (s : ℂ))))
      (orderedTube rightAngleZero 1) := ((differentiableOn_boostedFunction hOne d hq φ s).mono hsub).sub (by
    refine DifferentiableOn.fun_sum fun h _ => ?_
    exact ((differentiableOn_sampleCombination hOne d hq W φ h).mono hsub).mul_const _)
  have hvan := eq_zero_of_eq_zero_on_real_slice
    (holomorphicOnTuples_iff_differentiableOn.2 ⟨hopen, hg⟩) hconv.isPreconnected
    (RotationRules.isOpen_pencilSet d.angle _) ⟨_, RotationRules.unitSteps_mem_pencilSet d.angle q⟩
    (fun y hy => (RotationRules.boosted_plane_kernel hOne d hq φ y fun i =>
      RotationRules.embedPlane_mem_of_openRightHalf _ (RotationRules.coneSector_subset_openRightHalf d.angle (hy i))).1)
    (fun y hy => by
      have hexp := (hTop m S d).2.1 q hq y hy φ
      rw [sub_eq_zero]; refine (hexp s).trans (Finset.sum_congr rfl fun h hh => ?_)
      rw [sampleCombination_eq_of_expansion hW S φ _ (angleHarmonic S d.angle y φ) hexp hh])
    z hz
  exact sub_eq_zero.mp hvan
end
theorem imagBoostTuple_add {n : ℕ} (s s' : ℝ) (z : Fin n → ℂ × ℂ) :
    imagBoostTuple s' (imagBoostTuple s z) = imagBoostTuple (s + s') z := funext fun i => by
  simp only [imagBoostTuple, imagBoost, TubeSemigroup.complexBoost_complexBoost, Complex.ofReal_add, mul_add, add_comm]
theorem imagBoostTuple_addConstTuple {n : ℕ} (s : ℝ) (z : Fin n → ℂ × ℂ) (u : ℂ × ℂ) :
    imagBoostTuple s (addConstTuple z u) = addConstTuple (imagBoostTuple s z) (imagBoost s u) :=
  funext fun i => (RotationRules.isLinearMap_complexBoost (I * (s : ℂ))).map_add (z i) u
theorem holds (hOne : UnionKernel.Holds) (hTop : MaxFrequencyFacts.Holds) :
    TubeUnionHarmonics.Holds := fun m S d q hq φ => by
  set N := maxFrequency S d.angle (q + 1) with hN
  set F := Finset.Icc (-(N : ℤ)) (N : ℤ) with hF
  let W := Classical.choose (exists_sampleInversion F)
  have hW : IsSampleInversion F W := (Classical.choose_spec (exists_sampleInversion F)).1
  have hExp := hasHarmonicExpansion_sampleCombination hOne hTop d hq hW φ
  have hinv (ς : Equiv.Perm (Fin (q + 1))) (ψ : Fin (q + 1) → realLabels) :
      UnionKernel.Invariance S ς ψ := (hOne m S d q hq ψ rightAngleZero ς).2.2.2
  have hDrot (s : ℝ) (z : Fin (q + 1) → ℂ × ℂ) (hz : z ∈ orderedTubeUnion q) :
      imagBoostTuple s z ∈ orderedTubeUnion q := (hinv 1 φ z hz).1 s
  refine ⟨⟨hExp, fun h => holomorphicOnTuples_iff_differentiableOn.2
    ⟨(hOne m S d q hq φ rightAngleZero 1).2.2.1.2.1, differentiableOn_sampleCombination hOne d hq W φ h⟩⟩, ?_, ?_⟩
  · exact @fun y hy h hh => sampleCombination_eq_of_expansion hW S φ _ (angleHarmonic S d.angle y φ)
      ((hTop m S d).2.1 q hq y hy φ) hh
  · refine fun h z hz => ⟨fun ς => ?_, fun u => ?_, fun s => ?_⟩
    · unfold tubeUnionHarmonic sampleCombination; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; exact (hinv ς φ _ (hDrot _ z hz)).2.1
    · unfold tubeUnionHarmonic sampleCombination; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [imagBoostTuple_addConstTuple]; exact (hinv 1 φ _ (hDrot _ z hz)).2.2 _
    · by_cases hh : h ∈ F
      · change sampleCombination W S φ h (imagBoostTuple s z) =
          Complex.exp (-(4 * (h : ℂ) * (s : ℂ))) * sampleCombination W S φ h z
        have hc := sampleCombination_eq_of_expansion hW S φ (imagBoostTuple s z)
          (fun k => sampleCombination W S φ k z * Complex.exp (-(4 * (k : ℂ) * (s : ℂ))))
          (fun s' => by
            rw [imagBoostTuple_add, hExp z hz (s + s')]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc (sampleCombination W S φ k z), ← Complex.exp_add]
            congr 2; push_cast
            ring) hh
        rw [hc, mul_comm]
      · have hw : ∀ j, W h j = 0 := (Classical.choose_spec (exists_sampleInversion F)).2 h hh
        change sampleCombination W S φ h (imagBoostTuple s z) = _ * sampleCombination W S φ h z
        simp [sampleCombination, hw]
end EuclideanFunctionals.TubeUnionHarmonicsProof

open MeasureTheory
namespace EuclideanFunctionals.UnionKernel
open ForwardTube.RotationRules
variable {q : ℕ}
def permutedDifferencesLinear (ς : Equiv.Perm (Fin (q + 1))) : (Fin (q + 1) → ℂ × ℂ) →ₗ[ℂ] (Fin q → ℂ × ℂ) :=
  let p := LinearMap.proj (R := ℂ) (φ := fun _ : Fin (q + 1) => ℂ × ℂ)
  LinearMap.pi fun i : Fin q => p (ς i.succ) - p (ς i.castSucc)
theorem orderedTube_eq_preimage (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) :
    orderedTube υ ς = permutedDifferencesLinear ς ⁻¹' rotatedTubePow υ q := by
  ext z; change z ∈ orderedTube υ ς ↔ complexDifferences (permuteTuple ς z) ∈ rotatedTubePow υ q
  simp [orderedTube, rotatedTubePow, complexDifferences, permuteTuple, Set.mem_pi]
theorem orderedFrameKernel_holomorphic {S : ConnFamily} {υ : rightAngleMultiples} {ς : Equiv.Perm (Fin (q + 1))}
    {φ : Fin (q + 1) → realLabels} (hframe : PlaneKernelProps.RotatedFrameRep S (permuteTuple ς φ) υ) :
    HolomorphicOnTuples (orderedTube υ ς) (fun z => orderedFrameKernel S υ ς z φ) := by
  rw [orderedTube_eq_preimage]; exact hframe.1.comp_linearMap (permutedDifferencesLinear ς)
theorem embedPlane_vecRe_sub (a b : ℂ × ℂ) :
    embedPlane (vecRe a) - embedPlane (vecRe b) = embedPlane (vecRe (a - b)) := by simp [embedPlane, vecRe]
theorem orderedTube_stableOpenSet (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) : StableOpenSet υ ς := by
  obtain ⟨ho, hconv, hrot, hre⟩ := rotatedForwardTube_properties υ
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [orderedTube_eq_preimage]
    have ht : IsOpen (rotatedTubePow υ q) := isOpen_set_pi Set.finite_univ fun _ _ => ho
    exact ht.preimage (permutedDifferencesLinear ς).continuous_of_finiteDimensional
  · rw [orderedTube_eq_preimage]
    have hc : Convex ℝ (rotatedTubePow υ q) := convex_pi fun _ _ => hconv
    exact hc.linear_preimage ((permutedDifferencesLinear ς).restrictScalars ℝ)
  · refine ⟨fun u i => ?_, fun s i => ?_, fun i => ?_⟩
    · simpa only [addConstTuple, add_sub_add_right_eq_sub] using hz i
    · unfold imagBoostTuple imagBoost
      rw [← (isLinearMap_complexBoost (I * (s : ℂ))).map_sub]; exact hrot s _ (hz i)
    · unfold embedPlaneTuple tupleRe; rw [embedPlane_vecRe_sub]; exact hre _ (hz i)
theorem integral_permuteTuple (ς : Equiv.Perm (Fin (q + 1))) (G : (Fin (q + 1) → RealPlane) → ℂ) :
    ∫ y, G (permuteTuple ς y) = ∫ y, G y := by
  have hmp := volume_measurePreserving_piCongrLeft (fun _ : Fin (q + 1) => RealPlane) ς.symm
  have hT (y : Fin (q + 1) → RealPlane) :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (q + 1) => RealPlane) ς.symm) y = permuteTuple ς y := by
    funext a; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, permuteTuple]
  rw [← hmp.integral_comp' G]; simp only [hT]
theorem integralRepresentation_holds {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
    (hkern : PlaneKernelProps.Holds) (hinv : MomentSymmetry.ReductionHolds) (hq : 1 ≤ q)
    (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) (φ : Fin (q + 1) → realLabels) :
    IntegralRepresentation S υ ς φ := fun α hα hsub hne => by
  have hdis : Pairwise fun i j => Disjoint (tsupport (α i)) (tsupport (α j)) := fun a b hab => by
    refine Set.disjoint_left.mpr fun x ha hb => ?_
    obtain ⟨y, hy, h1, h2⟩ :=
      exists_tuple_in_supports (α := α) (fun i => tsupport_nonempty_of_ne_zero (hne i)) hab ha hb
    have hs : StrictMono fun i => inner ℝ (rotatedDirection υ) (y (ς i)) :=
      Fin.strictMono_iff_lt_succ.2 ((embedPlaneTuple_mem_orderedTube_iff υ ς y).1 (hsub y hy))
    have hn := hs.injective.ne (show ς.symm a ≠ ς.symm b from fun h => hab (ς.symm.injective h))
    simp [h1, h2] at hn
  refine ⟨hdis, ?_⟩
  have hent : ComplexComponents (fun i => productFunction (α i) (φ i)) :=
    ⟨by omega, fun i => (ProductMotions.productFunctionsCompactC1 _ (hα i) _ (φ i).2).1,
      fun _ _ hij => HarmonicDensity.disjoint_supp_productFunction (hdis hij)⟩
  have hord : FunsDirectionSeparated υ fun i => α (ς i) := by
    refine ⟨fun i => hne _, fun y hy => ?_⟩; let w := fun j => y (ς.symm j)
    have hw (j) : w j ∈ tsupport (α j) := by simpa only [w, Equiv.apply_symm_apply] using hy (ς.symm j)
    simpa only [w, Equiv.symm_apply_apply] using (embedPlaneTuple_mem_orderedTube_iff υ ς w).1 (hsub w hw)
  have hsym := (hinv m S d.base.sigma).1 (q + 1) (by omega) ς (fun i => productFunction (α i) (φ i)) hent
  have hint := ((hkern m S d q hq (permuteTuple ς φ)).frame υ).2 (fun i => α (ς i)) (fun i => hα _) hord
  have e1 : centeredFnAtProducts S α φ = centeredFnAtProducts S (fun i => α (ς i)) (permuteTuple ς φ) := hsym.symm
  rw [e1, hint]; unfold differenceIntegral profileIntegral; rw [← integral_permuteTuple ς]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_); simp only [HarmonicDensity.profileIntegrand_eq]
  refine congrArg₂ (· * ·) (Equiv.prod_comp ς fun j => α j (y j)) ?_
  show _ = planeKernel S (permuteTuple ς φ) (unrotate υ (complexDifferences (embedPlaneTuple (permuteTuple ς y))))
  rw [complexDifferences_embedPlaneTuple]
theorem agreeOnOverlaps_holds {m : SharpScale} {S : ConnFamily} (d : PlaneDataWithAperture m S)
    (hkern : PlaneKernelProps.Holds) (hinv : MomentSymmetry.ReductionHolds) (hq : 1 ≤ q)
    (υ υ' : rightAngleMultiples) (ς ς' : Equiv.Perm (Fin (q + 1))) (φ : Fin (q + 1) → realLabels) :
    ∀ z ∈ orderedTube υ ς ∩ orderedTube υ' ς', orderedFrameKernel S υ ς z φ = orderedFrameKernel S υ' ς' z φ := by
  have hd (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))) := (holomorphicOnTuples_iff_differentiableOn.mp
    (orderedFrameKernel_holomorphic ((hkern m S d q hq (permuteTuple ς φ)).frame υ))).2
  have hst₁ := orderedTube_stableOpenSet υ ς
  have hst₂ := orderedTube_stableOpenSet υ' ς'
  have hDo := hst₁.1.inter hst₂.1
  have hd₁ := (hd υ ς).mono (Set.inter_subset_left (t := orderedTube υ' ς'))
  have hd₂ := (hd υ' ς').mono (Set.inter_subset_right (s := orderedTube υ ς))
  have hg := holomorphicOnTuples_iff_differentiableOn.mpr ⟨hDo, hd₁.sub hd₂⟩
  let O : Set (Fin (q + 1) → RealPlane) := embedPlaneTuple ⁻¹' (orderedTube υ ς ∩ orderedTube υ' ς')
  have he := HarmonicDensity.continuous_embedPlaneTuple (q + 1)
  have hOo : IsOpen O := hDo.preimage he
  have hc₁ := hd₁.continuousOn.comp he.continuousOn (Set.mapsTo_preimage _ _)
  have hc₂ := hd₂.continuousOn.comp he.continuousOn (Set.mapsTo_preimage _ _)
  have hzero := HarmonicDensity.sub_eq_zero_of_profile_integrals hOo hc₁ hc₂ (by
    intro α hb hne hs; have hI := integralRepresentation_holds d hkern hinv hq
    exact (hI υ ς φ α hb (fun y hy => (hs y hy).1) hne).2.symm.trans (hI υ' ς' φ α hb (fun y hy => (hs y hy).2) hne).2)
  intro z hz
  exact sub_eq_zero.1 (eq_zero_of_eq_zero_on_real_slice hg (hst₁.2.1.inter hst₂.2.1).isPreconnected
    hOo ⟨tupleRe z, ⟨(hst₁.2.2 z hz.1).2.2, (hst₂.2.2 z hz.2).2.2⟩⟩ (fun _ hy => hy) hzero z hz)
theorem mem_orderedTubeUnion_iff {z : Fin (q + 1) → ℂ × ℂ} : z ∈ orderedTubeUnion q ↔
      ∃ (υ : rightAngleMultiples) (ς : Equiv.Perm (Fin (q + 1))), z ∈ orderedTube υ ς := by simp [orderedTubeUnion]
theorem holds_of_rules (hkern : PlaneKernelProps.Holds) (hinv : MomentSymmetry.ReductionHolds) : Holds := by
  intro m S d q hq φ υ ς
  have hspec (ψ : Fin (q + 1) → realLabels) : ExtendsOrderedKernels S ψ (unionKernel S ψ) := by
    refine Classical.epsilon_spec (p := ExtendsOrderedKernels S ψ) ?_
    refine ⟨fun z => if h : ∃ p : rightAngleMultiples × Equiv.Perm (Fin (q + 1)),
        z ∈ orderedTube p.1 p.2 then
        orderedFrameKernel S h.choose.1 h.choose.2 z ψ else 0, ?_⟩
    intro a b z hz
    have h : ∃ p : rightAngleMultiples × Equiv.Perm (Fin (q + 1)), z ∈ orderedTube p.1 p.2 := ⟨(a, b), hz⟩
    simp only [dif_pos h]; exact agreeOnOverlaps_holds d hkern hinv hq _ _ _ _ ψ z ⟨h.choose_spec, hz⟩
  have hopen : IsOpen (orderedTubeUnion q) :=
    isOpen_iUnion fun υ => isOpen_iUnion fun ς => (orderedTube_stableOpenSet υ ς).1
  refine ⟨orderedTube_stableOpenSet υ ς, integralRepresentation_holds d hkern hinv hq υ ς φ, ⟨hspec φ, hopen, ?_⟩, ?_⟩
  · refine HolomorphicOnTuples.of_locally hopen fun a ha => ?_
    obtain ⟨υ, ς, ha'⟩ := mem_orderedTubeUnion_iff.1 ha
    exact ⟨_, _, ha', orderedFrameKernel_holomorphic ((hkern m S d q hq (permuteTuple ς φ)).frame υ), hspec φ υ ς⟩
  intro z hz; obtain ⟨υ, ς', hz'⟩ := mem_orderedTubeUnion_iff.1 hz
  obtain ⟨hshift, hboost, -⟩ := (orderedTube_stableOpenSet υ ς').2.2 z hz'
  have hperm : permuteTuple ς z ∈ orderedTube υ (ς⁻¹ * ς') :=
    show z ∈ orderedTube υ (ς * (ς⁻¹ * ς')) by rwa [mul_inv_cancel_left]
  refine ⟨fun s => mem_orderedTubeUnion_iff.2 ⟨υ, ς', hboost s⟩, ?_, fun u => ?_⟩
  · rw [hspec _ υ _ _ hperm, hspec φ υ ς' z hz']
    show orderedFrameKernel S υ (ς * (ς⁻¹ * ς')) z φ = _; rw [mul_inv_cancel_left]
  · rw [hspec φ υ ς' _ (hshift u), hspec φ υ ς' z hz']
    have he : complexDifferences (permuteTuple ς' (addConstTuple z u)) =
        complexDifferences (permuteTuple ς' z) := funext fun i => by
      simp [complexDifferences, permuteTuple, addConstTuple]
    unfold orderedFrameKernel; rw [he]
end EuclideanFunctionals.UnionKernel
end YangMills.Construction
end
