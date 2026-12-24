import YangMills.Response.Frames.SmallUnitsAndTheirLogarithms
import YangMills.Flow.ColdIntegralIsTheColdStepProof
import YangMills.Expansion.Observables.ColdLawOfAStepIsALaw
section
section
namespace YangMills.Construction.WeightedResponses
open BlockAverages ColdStepAtMirrorFrames
theorem combinedShareDecayCost_pos (T : ColdStepAtMirrorFrames.StepParameters) (hL : 0 < T.L) : 0 < combinedShareDecayCost T :=
  (mul_pos (by norm_num) (by exact_mod_cast hL)).trans_le (le_max_right _ _)

variable {F : BlockFrame}

open TorusComparison.BlockExpansionAdmissibility (bondDeriv_const_mul) in
theorem IsTorusRemainder.weighted {L : ℕ} {σ δ e e₃ B : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ e e₃ r) (w : F.Site F.depth → ℝ) (hB : 0 ≤ B) (hw : ∀ y, |w y| ≤ B) :
    IsTorusRemainder L σ δ (B * e) (B * e₃) (fun y W => w y * r y W) := by
  refine ⟨⟨fun y W hW k c X => contDiffAt_const.mul (hr.decaying.smooth y W hW k c X),
    fun y W γ hW => congrArg (fun x => w y * x) (hr.decaying.gauge_invariant y W γ hW), ?_⟩, ?_⟩
  · intro y W k c X hW h₁ h₃ hX; rw [bondDeriv_const_mul, abs_mul]
    refine (mul_le_mul (hw y) (hr.decaying.decay y W k c X hW h₁ h₃ hX) (abs_nonneg _) hB).trans_eq ?_
    rw [← mul_div_assoc]
    split_ifs <;> rfl
  · intro y W W' m k b X hW hW' hag hk hb hX
    have er : remainderHat (fun y W => w y * r y W) y =
        fun U => w y * remainderHat r y U := funext fun U => by simp only [remainderHat, mul_sub]
    rw [er, bondDeriv_const_mul, bondDeriv_const_mul, ← mul_sub, abs_mul]
    exact (mul_le_mul (hw y) (hr.agreement y W W' m k b X hW hW' hag hk hb hX) (abs_nonneg _) hB).trans_eq
      (by rw [mul_div_assoc])

attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
theorem minimalSiteShare_isTorusRemainder {a σ δ δ₁ δ₂ s₀ C e e₃ : ℝ} {L : ℕ} {N : ℕ → ℝ}
    (hσ : 0 ≤ σ) (hδ₁ : 0 ≤ δ₁) (hN : ∀ k, 0 ≤ N k)
    (hCold : ∀ W : F.GaugeField F.depth, IsSmallCurvature σ W → ColdEstimatesBelow a δ₁ N W)
    (hLocal : ∀ (W W' : F.GaugeField F.depth) (y : F.Site F.depth) (m : ℕ),
      IsSmallCurvature σ W → IsSmallCurvature σ W' → AgreeOnBox W W' y y m →
      ColdComparisonBelow a δ₁ δ₂ σ s₀ N W W' y y m)
    (hE : ∀ t : ℝ, 0 ≤ t → torusDecayFactor L δ t * Real.exp (-(δ₁ / 2 * t)) ≤ C)
    (hSize : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → C * N k ≤ if k = 3 then e₃ else e)
    (hSizeLocal : ∀ k : ℕ, k ≤ 2 → C * (derivativeScale σ k * N k) ≤ e) :
    IsTorusRemainder (F := F) L σ δ e e₃ (minimalSiteShare a) := by
  have hG (t : ℝ) : 0 < torusDecayFactor L δ t := torusDecayFactor_positive L δ t
  have hDecay (t : ℝ) (ht : 0 ≤ t) : Real.exp (-(δ₁ / 2 * t)) ≤ C / torusDecayFactor L δ t :=
    (le_div_iff₀ (hG t)).mpr (by rw [mul_comm]; exact hE t ht)
  have hs (y) (W) (hW : IsSmallCurvature σ W) : ContDiffThreeAlongBonds (minimalSiteShare a y) W :=
    fun k c X => ((hCold W hW).siteShare_analytic y k c X).contDiffAt
  refine ⟨⟨hs, fun y W γ hW => (hCold W hW).siteShare_gauge_invariant y γ, ?_⟩, ?_⟩
  · intro y W k c X hW h₁ h₃ hX
    have hSpan : bondSpan y c ≤ 2 * bondListDist y c :=
      bondSpan_le_twice_of_radius FlatResponseSums.siteSupDist_comm LumpContours.FrameDistance.supDist_triangle
        (fun l => Finset.le_sup (f := fun l => siteSupDist y (c l).1) (Finset.mem_univ l))
    have he : Real.exp (-δ₁ * (bondListDist y c : ℝ)) ≤ Real.exp (-(δ₁ / 2 * bondSpan y c)) := by
      refine Real.exp_le_exp.2 ?_
      have h : (bondSpan y c : ℝ) ≤ 2 * (bondListDist y c : ℝ) := by exact_mod_cast hSpan
      nlinarith [mul_le_mul_of_nonneg_left h hδ₁]
    refine ((hCold W hW).siteShare_deriv_decay y k c X h₁ hX).trans
      ((mul_le_mul_of_nonneg_left (he.trans (hDecay _ (by positivity))) (hN k)).trans ?_)
    rw [← mul_div_assoc, mul_comm (N k) C]; exact div_le_div_of_nonneg_right (hSize k h₁ h₃) (hG _).le
  · intro y W W' m k b X hW hW' hag hk hb hX
    have hRaw := (hLocal W W' y m hW hW' hag).siteShare_deriv_close k b X hb hX
    have hd : 0 ≤ derivativeScale σ k := by unfold derivativeScale; split_ifs <;> positivity
    have he : Real.exp (-δ₁ * (m : ℝ)) ≤ Real.exp (-(δ₁ / 2 * m)) := by
      exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hδ₁ (Nat.cast_nonneg (α := ℝ) m)])
    change |bondDeriv (fun U => minimalSiteShare a y U - minimalSiteShare a y (fun _ _ => 1)) W (bondsAt y b) X -
      bondDeriv (fun U => minimalSiteShare a y U - minimalSiteShare a y (fun _ _ => 1)) W' (bondsAt y b) X| ≤ _
    rw [RegularFamilyDerivs.bondDeriv_sub_const_sub]
    refine hRaw.trans ((mul_le_mul_of_nonneg_left (he.trans (hDecay _ (by positivity)))
      (mul_nonneg hd (hN k))).trans ?_)
    rw [← mul_div_assoc, mul_comm (derivativeScale σ k * N k) C]
    exact div_le_div_of_nonneg_right (hSizeLocal k hk) (hG _).le

end YangMills.Construction.WeightedResponses

namespace YangMills.Construction
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation Estimates DerivativeInterpolation CellCounting WeightedResponses
namespace ResponseInTheExpansion
private theorem torusDecayFactor_mul_exp_le {L : ℕ} (hL : 1 ≤ L) {δ r : ℝ} (hr : 0 < r) (hδ : 2 * δ ≤ r) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → torusDecayFactor L δ x * Real.exp (-(r * x)) ≤ A := by
  refine ⟨max 1 ((16000 : ℕ).factorial / (r / 2) ^ 16000), le_max_left _ _, fun x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (torusDecayFactor_le_exp_growth hL (half_pos hr) hx) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]; apply mul_le_of_le_one_right (zero_le_one.trans (le_max_left _ _))
  exact Real.exp_le_one_iff.mpr (by nlinarith [mul_le_mul_of_nonneg_right hδ hx])
theorem rawWeightedShareAt_holds (hch : ColdEstimatesAtEveryDepth) : EventuallyInParameters RawWeightedShareAt := by
  refine @fun a ha => ⟨2 ^ 40, fun L hLo hL40 c hc => ?_⟩
  obtain ⟨N, hN0, hCold, hCompare⟩ := hch a L c ha hLo hL40 hc
  have hδ₁ : 0 < c.δ₁ := hc.positivity.1
  refine ⟨0, fun Ct _ => ⟨c.δ₁ / 8, by positivity, fun κ hκ hκc => ⟨1, one_pos,
    fun η₃ hη₃ hη₃1 _ => ⟨0, fun nss _ => ⟨c.σA, hc.positivity.2.2.2.1, fun σ hσ hσA p hp => ?_⟩⟩⟩⟩⟩
  obtain ⟨A, hA1, hA⟩ := torusDecayFactor_mul_exp_le (δ := κ / 2 ^ 10) (r := c.δ₁ / 2)
    hLo.pos (by positivity) (by linarith)
  have hAp : 0 ≤ A := zero_le_one.trans hA1
  have hScale (k : ℕ) : 0 ≤ derivativeScale σ k := by unfold derivativeScale; split_ifs <;> positivity
  let S := A * (1 + ∑ k ∈ Finset.range 4, (N k + derivativeScale σ k * N k))
  have hPay (k) : 0 ≤ N k + derivativeScale σ k * N k := add_nonneg (hN0 k).le (mul_nonneg (hScale k) (hN0 k).le)
  have hS : 0 ≤ S := mul_nonneg hAp (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hPay k))
  have hSize (k : ℕ) (hk : k ≤ 3) : A * (N k + derivativeScale σ k * N k) ≤ S := mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (f := fun k => N k + derivativeScale σ k * N k)
        (fun k _ => hPay k) (Finset.mem_range.2 (by omega))).trans (le_add_of_nonneg_left zero_le_one)) hAp
  have hR₁ (k : ℕ) (hk : k ≤ 3) : A * N k ≤ S :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (hScale k) (hN0 k).le)) hAp).trans (hSize k hk)
  have hR₂ (k : ℕ) (hk : k ≤ 2) : A * (derivativeScale σ k * N k) ≤ S :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hN0 k).le) hAp).trans (hSize k (by omega))
  have hSη : S ≤ S / η₃ := (le_div_iff₀ hη₃).2 (mul_le_of_le_one_right hS hη₃1)
  let cost := max (2⁻¹ ^ 7 * ((L : ℝ) * η₃⁻¹)) (2⁻¹ ^ 5 * (L : ℝ))
  refine ⟨S * cost, fun Cs hCs E _ => ⟨64, fun n₀ h64 => ⟨0, fun CE _ => ⟨0, fun x₁ _ => ?_⟩⟩⟩⟩
  let T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters :=
    ⟨a, L, c, Ct, κ, η₃, nss, σ, p, Cs, E, n₀, CE, x₁⟩
  have hle : S ≤ combinedShareScale T := (le_div_iff₀ (combinedShareDecayCost_pos T hLo.pos)).mpr hCs
  refine @fun t F B w hF hB hw => IsTorusRemainder.of_le ?_ (mul_le_mul_of_nonneg_right hle hB) hη₃
  obtain ⟨hFL, -, n, hside, hn⟩ := hF; have hn' : n₀ ≤ n := hn
  have hchain : IsBlockTorus L F := ⟨hFL, n, by omega, hside⟩
  have hr := minimalSiteShare_isTorusRemainder (F := F) (a := a) (σ := σ) (L := L) (δ := κ / 2 ^ 10)
    (e := S) (e₃ := S / η₃) hσ.le hδ₁.le (fun k => (hN0 k).le) (fun W hW => hCold F σ W hchain hσ hσA hW)
    (fun W W' y m hW hW' hag => hCompare F F σ W W' y y m hchain hchain rfl hσ hσA hW hW' hag)
    hA (fun k _ hk' => by split_ifs <;> first | exact (hR₁ k hk').trans hSη | exact hR₁ k hk') hR₂
  have hMul : B * (S / η₃) = S * B / η₃ := by ring
  change IsTorusRemainder L σ (κ / 2 ^ 10) (S * B) (S * B / η₃) (fun y W => w y * minimalSiteShare a y W)
  simpa only [mul_comm B S, hMul] using hr.weighted w hB hw

end ResponseInTheExpansion
end YangMills.Construction
end

namespace YangMills.Construction.ResponseInTheExpansion
namespace BlockRemainderProof
open BlockAverages hiding bondSpread adjointAction
open scoped Classical
open ColdStepAtMirrorFrames ColdStepAtMirrorFrames.BlockOffsets WeightedResponses LinearResponse
  Estimates Interpolation FrameLocality
variable {F : BlockFrame}
open SingleFrameDerivativeExtension
private def UniformGainAt (T : StepParameters) : Prop := ∀ (t m : ℕ) (f : LocalFamily) (F : BlockFrame),
    IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f F →
    IsCubicTopTorus T.L t T.n₀ F → ∀ (Y : F.Cell) (c : Fin 2 → F.Site F.top × Fin 4)
      (X : Fin 2 → imaginaryQuaternions), AreUnitVectors X →
      |bondDeriv (cellCentredExpansion true T.a T.chainParams.ρA m f Y 0) (uniformField F F.top) c X| ≤
        2⁻¹ ^ 8 * ((T.L : ℝ) * T.E) / torusDecayFactor T.L T.decayRate (bondSpan Y c)
private theorem rpow_mul_le_side {Ca : ℝ} {L : ℕ} (hCa : 0 ≤ Ca) (hL : 1 ≤ L) (h : (2 ^ 8 * Ca) ^ 2 ≤ L) :
    Ca * (L : ℝ) ^ (50 / 640 : ℝ) ≤ 2⁻¹ ^ 8 * (L : ℝ) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 : 2 ^ 8 * Ca ≤ (L : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le h
  have h2 : (L : ℝ) ^ (50 / 640 : ℝ) * (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) := by
    rw [← Real.rpow_add hL0]
    calc (L : ℝ) ^ (50 / 640 + 1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLr (by norm_num)
      _ = L := Real.rpow_one _
  have hp : 0 ≤ (L : ℝ) ^ (50 / 640 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hp]
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
private theorem uniformGain_eventually (hA : SecondOrderAlongMotionFormula) (hN : FirstDerivVanishesAtUniform)
    (hSc : FlatCoordinatesScalar) (hFc : AxialResponseOfMinimizers)
    (hM : motionAboveFrameStatement) (h1 : TwoGaugedResponseSumBound) (hK : SecondDerivGradientInvariant) :
    EventuallyInParameters UniformGainAt := fun a ha => by
  obtain ⟨del, Ca, hdel, hCa, L₁, hsum⟩ := h1 a ha
  refine ⟨max (max L₁ 1) ⌈(2 ^ 8 * Ca) ^ 2⌉₊, fun L hodd hL c hc => ?_⟩
  obtain ⟨⟨hL₁, hL1⟩, hceil⟩ := (max_le_iff.mp hL).imp max_le_iff.mp id
  have hLC : (2 ^ 8 * Ca) ^ 2 ≤ L := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  refine ⟨0, fun Ct _ => ⟨16 * del, mul_pos (by norm_num) hdel, fun κ hκ hκ0 => ⟨1, one_pos, fun η₃ _ _ _ =>
    ⟨0, fun nss _ => ⟨1, one_pos, fun σ hσ _ p _ => ⟨0, fun Cs _ E hE => ⟨64 + 2 * L + 3, fun n₀ hn₀ =>
      ⟨0, fun CE _ => ⟨0, fun y₁ _ => ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩
  intro t m f F hrow hF Y cc X hX; have hδ : 0 < κ / 2 ^ 10 := by positivity
  have hδd : κ / 2 ^ 10 ≤ del / 64 := by norm_num; linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith

  obtain ⟨hFL, hFt, n, hside, hn⟩ := id hF; subst hFL; subst hFt
  change n₀ ≤ n at hn
  have hcub : IsLargeCubicTorus F := ⟨n, by omega, hside⟩
  have hchainT : IsBlockTorus F.blockSide F := ⟨rfl, hcub⟩; let δ := κ / 2 ^ 10
  have hlow : IsCubicTorusAbove F.blockSide F.depth n₀ F :=
    ⟨rfl, rfl, n, hside, hn.trans (Nat.le_mul_of_pos_right n hL1)⟩
  have hside2 : ∀ i, 2 ≤ F.extent i := fun i => by rw [hside i]; omega
  have hper0 (i) := (F.period_pos_of_pos hodd.pos (by have := hside2 i; omega) F.depth (i := i)).ne'
  have hT := FlatTopExpansionHessian.fineBonds_cover (F := F) hodd hside2
  have hsm (y) : ContDiffThreeAlongBonds (f F y) (uniformField F F.depth) :=
    hrow.smooth hlow y _ (uniformField_small hσ)
  rw [FlatTopExpansionHessian.blockHessian_eq_sum_pairings hA hN hSc hM hc hodd hchainT hper0 hT hσ
    m f Y cc X hX hsm (hrow.gauge_invariant hlow)]
  choose B hBf hBt using fun l => hFc a ha F.blockSide hodd c hc F (cc l) (X l) rfl hcub (hX l)
  let W (l) := minimizerResponse a c.ρA (cc l) (X l)
  have htot := mul_le_mul_of_nonneg_left (hsum F δ Y cc B W hodd hL₁ hcub hδ hδd hBf hBt) hE0
  have hbound : E * (Ca * (F.blockSide : ℝ) ^ (50 / 640 : ℝ) / torusDecayFactor F.blockSide δ (bondSpan Y cc)) ≤
      2⁻¹ ^ 8 * ((F.blockSide : ℝ) * E) / torusDecayFactor F.blockSide δ (bondSpan Y cc) := by
    rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ (torusDecayFactor_positive _ _ _).le
    exact (mul_le_mul_of_nonneg_left (rpow_mul_le_side hCa.le hL1 hLC) hE0).trans_eq (by ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (htot.trans hbound))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ => ?_
  have hflat : IsSmallCurvature σ (uniformField F F.depth) := uniformField_small hσ
  rw [FlatTopExpansionHessian.bondPairing_eq_localAxialGauge hK hT hper0 hσ
    (hsm y) (hrow.gauge_invariant hlow y) hX W y, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₁ _ => ?_)
  rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b₂ _ => ?_)
  have hdec := hrow.decay hlow y _ 2 ![b₁, b₂] ![X 0, X 1] hflat (by norm_num) (by norm_num)
    (fun l => by fin_cases l; exact hX 0; exact hX 1)
  rw [if_neg (by norm_num : (2 : ℕ) ≠ 3), div_eq_mul_inv] at hdec
  rw [abs_mul, abs_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdec (abs_nonneg _)) (abs_nonneg _)
open TorusComparison.BlockExpansionAdmissibility (bondDeriv_const_mul)
private noncomputable def scaledBy (b : ℝ) (r : F.Site F.depth → F.GaugeField F.depth → ℝ) :
    F.Site F.depth → F.GaugeField F.depth → ℝ := fun y W => b * r y W
private theorem regular_of_remainder {L t n₀ : ℕ} {σ δ E η₃ : ℝ} {r : F.Site F.depth → F.GaugeField F.depth → ℝ}
    (hr : IsTorusRemainder L σ δ E (E / η₃) r) : IsRegularOnTorus L t n₀ σ δ E (E / η₃) (supportedOn F r) F := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
  · simpa only [supportedOn_self] using hr.decaying.smooth
  · simpa only [supportedOn_self] using hr.decaying.gauge_invariant
  · simpa only [supportedOn_self] using hr.decaying.decay
  · unfold subtractTrivial; simpa only [supportedOn_self] using! hr.agreement
private noncomputable def uniformBlockSum (r : F.Site F.depth → F.GaugeField F.depth → ℝ) (Y : F.Cell) : ℝ :=
  ∑ y ∈ (sitesOfCells (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y), r y (uniformField F F.depth)
/-- Recentering and rescaling affect all positive derivatives only by
the scale, and the constant term cancels in comparisons of two frames. -/
private theorem bondDeriv_blockSum (Q : ColdHalfLaw) (r : F.Site F.depth → F.GaugeField F.depth → ℝ) {b : ℝ}
    (hb : b ≠ 0) (Y : F.Cell)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) {k : ℕ} (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) : bondDeriv (Q.blockSum r Y η) V c X =
      b⁻¹ * bondDeriv (cellCentredExpansion false Q.a Q.chartRadius Q.mirrorRadius (supportedOn F (scaledBy b r)) Y η) V c X +
        (if k = 0 then uniformBlockSum r Y else 0) := by
  let G := cellCentredExpansion false Q.a Q.chartRadius Q.mirrorRadius (supportedOn F (scaledBy b r)) Y η
  have e : Q.blockSum r Y η = fun W => b⁻¹ * G W + uniformBlockSum r Y := funext fun W => by
    unfold G ColdHalfLaw.blockSum cellCentredExpansion uniformBlockSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    simp only [ColdHalfLaw.liftedExpansion, centredExpansion, subtractTrivial, supportedOn_self,
      scaledBy, interpolatedField_one]
    field_simp; ring
  rw [e, ← bondDeriv_const_mul]; by_cases hk : k = 0
  · subst k; simp only [SharedProofs.bondDeriv_fin_zero, if_true, G]
  · rw [if_neg hk, add_zero]; unfold bondDeriv
    rw [iteratedFDeriv_add_const_apply (show 1 ≤ k by omega)]
private structure ParameterFacts (T : StepParameters) (C₀ : ℝ) (Ck : ℕ → ℝ) : Prop where
  conditions : TransportConditionsAt T (Ck 3)
  transport : TransportBoundsAt T C₀ Ck
  near : NearUniformTopResponse T
  locality : frameFamilyLocalAt T
  gain : UniformGainAt T
attribute [local irreducible] YangMills.Construction.BlockAverages.torusDecayFactor in
private theorem centredExpansion_gain {T : StepParameters} {C₀ : ℝ} {Ck : ℕ → ℝ} (hD : T.IsOrdered)
    (hf : ParameterFacts T C₀ Ck) {t : ℕ} {x : ℝ} {g : LocalFamily} {V V' : F.GaugeField F.top}
    (hx : T.coupling ≤ x) (hrow : IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio g F)
    (hder : HasBoundedDerivatives T.L t T.n₀ T.σ T.decayRate 3 (fun j => if j = 3 then T.energyRatio else T.E) g)
    (hF : IsCubicTopTorus T.L t T.n₀ F) (hV : IsSmallCurvature (5 / 4 * T.σ) V) : IsSmallCurvature (5 / 4 * T.σ) V' →
    BlockRemainderEstimates T T.E (cellCentredExpansion false T.a T.chainParams.ρA (frameRadius x) g) V V' := by
  intro hV'; obtain ⟨_, hL40, _, _⟩ := hf.conditions
  have hE0 := one_pos.trans_le hD.one_le_E; have hE3 : 0 < T.energyRatio := div_pos hE0 hD.η₃_pos
  have hLr : (2 : ℝ) ^ 40 ≤ T.L := by exact_mod_cast hL40
  have hLE : T.E ≤ (T.L : ℝ) * T.E := by nlinarith
  have G0 : ∀ y : ℝ, 0 < torusDecayFactor T.L T.decayRate y := torusDecayFactor_positive _ _
  have hnear := hf.near t x g F V hx hrow hF hV false
  have sc : ∀ {A B : ℝ}, A ≤ B → 0 ≤ B → A * T.E ≤ B * ((T.L : ℝ) * T.E) := fun hAB hB =>
    (mul_le_mul_of_nonneg_right hAB hE0.le).trans (mul_le_mul_of_nonneg_left hLE hB)
  have bounds := ExpansionTransport.endpoint_derivatives hf.conditions hf.transport hx hder hF hV false
    hLE hnear (hf.gain t (frameRadius x) g F hrow hF)
  refine ⟨⟨fun Y η k c X hη => (bounds Y η hη).1 k c X, ?_⟩, ?_⟩
  · intro Y η c X hη hX; rw [mul_div_assoc (T.L : ℝ) T.E, ← show T.energyRatio = T.E / T.η₃ from rfl]
    refine ((bounds Y η hη).2 c X hX).trans (div_le_div_of_nonneg_right ?_ (G0 (bondSpan Y c)).le)
    linarith only [hE3, mul_le_mul_of_nonneg_right hLr hE3.le]
  intro Y r k h X hA hk hb hX; have hGr := G0 r
  by_cases hr : T.blockIndex ≤ r
  · exact (hf.locality t x g F V hx hrow hF hV false V' Y r k h X hV' hA hr hk hb hX).trans
      (div_le_div_of_nonneg_right (sc (by norm_num) (by norm_num)) hGr.le)
  · have hnear' := hf.near t x g F V' hx hrow hF hV' false
    refine (ExpansionTransport.axial_short_range hf.conditions hF hF hnear hnear' hA (not_le.mp hr)
      h X hk hb hX ?_).trans (div_le_div_of_nonneg_right (sc le_rfl (by norm_num)) hGr.le)
    intro l Z _ _; rw [sub_self, abs_zero]; exact div_nonneg (by positivity) (G0 _).le
private theorem holds_of_pos {T : StepParameters} {C₀ : ℝ} {Ck : ℕ → ℝ} (hD : T.IsOrdered) (hf : ParameterFacts T C₀ Ck)
    {t : ℕ} {x e : ℝ} {f : LocalFamily} {F : BlockFrame} {V V' : F.GaugeField F.top}
    {r : F.Site F.depth → F.GaugeField F.depth → ℝ} (hx : T.coupling ≤ x) (hF : IsCubicTopTorus T.L t T.n₀ F)
    (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') (he : 0 < e)
    (hr : IsTorusRemainder T.L T.σ T.decayRate e (e / T.η₃) r) :
    BlockRemainderEstimates T e ((coldHalfLawAt T x f).blockSum r) V V' := by
  have hE0 := one_pos.trans_le hD.one_le_E
  have hE3 : 0 < T.energyRatio := div_pos hE0 hD.η₃_pos
  set b := T.E / e with hbdef
  have hb : 0 < b := div_pos hE0 he
  have hbi : 0 < b⁻¹ := inv_pos.2 hb
  have hbe : b⁻¹ = e / T.E := by rw [hbdef, inv_div]
  set g := supportedOn F (scaledBy b r) with hg
  have hs := hr.weighted (B := T.E / e) (fun _ => b) hb.le (fun _ => (abs_of_pos hb).le)
  rw [← mul_div_assoc, div_mul_cancel₀ _ he.ne'] at hs
  have hrow : IsRegularOnTorus T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio g F := regular_of_remainder hs
  have RG := centredExpansion_gain hD hf hx hrow (hasBoundedDerivatives (fun _ => hs.decaying) hE0.le hE3.le) hF hV hV'
  have rescale {a D z : ℝ} (hz : z ≤ a * ((T.L : ℝ) * T.E) / D) : b⁻¹ * z ≤ a * ((T.L : ℝ) * e) / D := by
    refine (mul_le_mul_of_nonneg_left hz hbi.le).trans_eq ?_; rw [hbe]; field_simp
  have link := bondDeriv_blockSum (coldHalfLawAt T x f) r hb.ne'
  refine ⟨⟨?_, @fun Y η c X hη hX => ?_⟩, ?_⟩
  · intro Y η k c X hη h1 h2 hX; rw [link Y η V c X, if_neg (by omega), add_zero, abs_mul, abs_of_pos hbi]
    exact rescale (RG.1.low_order Y η k c X hη h1 h2 hX)
  · rw [link Y η V c X, if_neg (by omega), add_zero, abs_mul, abs_of_pos hbi]
    refine (mul_le_mul_of_nonneg_left (RG.1.third_order Y η c X hη hX) hbi.le).trans_eq ?_
    rw [hbe]; field_simp
  · intro Y q k h X hA hk hbx hX
    rw [link Y 0 V _ X, link Y 0 V' _ X, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hbi]
    exact rescale (RG.2 Y q k h X hA hk hbx hX)
private theorem holds_at {T : StepParameters} {C₀ : ℝ} {Ck : ℕ → ℝ} (hD : T.IsOrdered) (hf : ParameterFacts T C₀ Ck)
    : blockRemainderStatementAt T := fun t x e f F V V' r hx hF hV hV' he0 hr => by
  have all (d) (hd : 0 < d) (hs : IsTorusRemainder T.L T.σ T.decayRate d (d / T.η₃) r) :=
    holds_of_pos (f := f) hD hf hx hF hV hV' hd hs
  refine ⟨⟨fun Y η k c X h1 h2 h3 hX => ?_, fun Y η c X h1 hX => ?_⟩, fun Y q k h X hA hk hb hX => ?_⟩
  · exact hr.bound_at_scale he0 hD.η₃_pos
      (B := fun d => 2⁻¹ ^ 7 * ((T.L : ℝ) * d) / torusDecayFactor T.L T.decayRate (bondSpan Y c))
      (by fun_prop) fun d hd hs => (all d hd hs).1.low_order Y η k c X h1 h2 h3 hX
  · exact hr.bound_at_scale he0 hD.η₃_pos
      (B := fun d => 2⁻¹ ^ 7 * ((T.L : ℝ) * d / T.η₃) / torusDecayFactor T.L T.decayRate (bondSpan Y c))
      (by fun_prop) fun d hd hs => (all d hd hs).1.third_order Y η c X h1 hX
  · exact hr.bound_at_scale he0 hD.η₃_pos
      (B := fun d => 2⁻¹ ^ 6 * ((T.L : ℝ) * d) / torusDecayFactor T.L T.decayRate q)
      (by fun_prop) fun d hd hs => (all d hd hs).2 Y q k h X hA hk hb hX
end BlockRemainderProof
open BlockAverages ColdStepAtMirrorFrames WeightedResponses LinearResponse Estimates Interpolation FrameLocality
  BlockRemainderProof
theorem blockRemainder_above_frame (hTr : transportBoundsStatement) (hNear : nearUniformTopResponseStatement)
    (hLoc : frameFamilyLocalStatement) (hLet : transportConditionsEventually)
    (hMain : TwoGaugedResponseSumBound) (hK : SecondDerivGradientInvariant)
    (hA : SecondOrderAlongMotionFormula) (hN : FirstDerivVanishesAtUniform) (hSc : FlatCoordinatesScalar)
    (hFc : AxialResponseOfMinimizers) (hM : motionAboveFrameStatement) : blockRemainderStatement := by
  obtain ⟨C, Ck, -, -, hTrT⟩ := hTr
  refine EventuallyInParameters.mono_ordered
    (hTrT.and (EventuallyInParameters.and (hLet (fun U => Ck U 3)) (EventuallyInParameters.and hNear
        (EventuallyInParameters.and hLoc (uniformGain_eventually hA hN hSc hFc hM hMain hK)))))
    (fun T hD h => holds_at hD (C₀ := C (rateParameters T)) (Ck := Ck (rateParameters T))
    ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
end YangMills.Construction.ResponseInTheExpansion
end
namespace YangMills.Construction.TorusFields
open Filter BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings TorusFields
namespace ImaginaryCoords
theorem continuousAt_of_contDiffThreeAt {m : ℕ} [NeZero m] {G : TorusField m → ℝ} {W : TorusField m}
    (h : ContDiffThreeAt G W) : ContinuousAt G W :=
  FiniteBondPerturbations.continuousAt_of_perturbations (ι := TorusSite m) fun k c X => (h k c X).continuousAt
end ImaginaryCoords
end YangMills.Construction.TorusFields
namespace YangMills.Construction.LevelShares
open TorusFields StepCosts RenormalizationStepParameters BlockAverages
def LevelShareBoundedContinuous : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∀ y : ℝ, T.floorMin ≤ y → ∀ (t n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ z : TorusSite n, ∃ C : ℝ, ∀ W : TorusField n, IsCold T.threshold W →
      |levelShare T.coupling T.side t Finset.univ z W| ≤ C ∧
        ContinuousAt (fun W' : TorusField n => levelShare T.coupling T.side t Finset.univ z W') W
end YangMills.Construction.LevelShares
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
open ColdImage.EvaluationMaps (stepTorusFrame sum_sites_in_cell torusSiteInFrame_sub_unitStep
  blockCost_eq_cellEnergyShare subtractTrivial_readAtLevel levelShare_top)
theorem readAtLevel_coldFieldAboveFrames {R : StepSettings.StepSetup} {n : ℕ} [NeZero n] (V : TorusFields.TorusField n)
    (k : ColdStepAtMirrorFrames.StepVariable (ColdStepAtMirrorFrames.finiteCells (stepTorusFrame R n))) :
    TorusFields.readAtLevel (stepTorusFrame R n) (stepTorusFrame R n).depth (coldFieldAboveFrames R V k) =
      Interpolation.interpolatedField 1 R.params.coupling R.anchorRadius R.frameReach (coldTopField R V) k :=
  RunningCouplingSlope.TorusComparison.readAtLevel_restrictToTorus
    (TopLevelSites.period_depth (F := stepTorusFrame R n)) _
namespace BlockImageOfOne
open TorusFields TorusLumps StepSettings StepCosts StepGas RenormalizationStepParameters ColdStepAtMirrorFrames
  Interpolation WeightedResponses
open BlockAverages hiding unitStep
section LawMeans
open MeasureTheory _root_.YangMills.Construction.Dilation
variable {R : StepSetup} {A : ResponseSetup R} {n : ℕ} [NeZero n]
abbrev topCells (R : StepSetup) (n : ℕ) := finiteCells (torusFrame R.params.side R.depth n)
abbrev topCellOfBlock (R : StepSetup) (Y : TorusSite n) : (torusFrame R.params.side R.depth n).Cell :=
  torusSiteInFrame (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).top Y
abbrev lawMean (R : StepSetup) (V : TorusField n) (H : StepVariable (topCells R n) → ℝ) : ℝ :=
  ballExpectation (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) H
abbrev LawIntegrable (R : StepSetup) (V : TorusField n) (H : StepVariable (topCells R n) → ℝ) : Prop :=
  IntegrableAgainst (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) H
structure BlockIdentityData (R : StepSetup) (A : ResponseSetup R) (n : ℕ) [NeZero n] (V : TorusField n) : Prop
    extends ScoresAboveFrames R V where
  share_integrable : ∀ y : TorusSite (n * R.params.side), LawIntegrable R V fun k =>
    levelShare R.params.coupling R.params.side R.depth Finset.univ y (coldFieldAboveFrames R V k)
  remainder_integrable : ∀ y : TorusSite (n * R.params.side), LawIntegrable R V fun k =>
    centered A.siteRemainder (n * R.params.side) y (coldFieldAboveFrames R V k)
  blockMean_one : ∀ Y : TorusSite n, blockMean R.params.side (R.depth + 1) n Y (constOneWeight _) = 1
  response_eq : ∀ (y : TorusSite (n * R.params.side)) (W : TorusField (n * R.params.side)),
    IsCold R.params.threshold W → centeredResponse A.cold (n * R.params.side) y W (constOneWeight _) =
      A.coeff * levelShare R.params.coupling R.params.side R.depth Finset.univ y W +
        centered A.siteRemainder (n * R.params.side) y W
  image_eq : ∀ Y : TorusSite n, A.coldStep n Y V (constOneWeight _) =
    coldTermAbove A V Y (constOneWeight _) + gasTermAtBlock A (coldCaseGround R V) Y (constOneWeight _) +
      ∑ y ∈ sitesInBlocks R.params.side {Y},
        A.cold (n * R.params.side) y (trivialField (n * R.params.side)) (constOneWeight _)
theorem lawMean_congr {V : TorusField n} (f : BlockIdentityData R A n V) {H H' : StepVariable (topCells R n) → ℝ}
    (h : ∀ k, (∀ b, ‖k b‖ < R.ballRadius) → H k = H' k) : lawMean R V H = lawMean R V H' :=
  ballExpectation_congr_on_balls f.isBallLaw h
end LawMeans
section Frames
variable {F : BlockFrame} (a ρA x : ℝ) (m : ℕ) (W : F.GaugeField F.top) (k : StepVariable (finiteCells F))
theorem interpolatedCoords_one_zero :
    interpolatedCoords 1 a ρA m W 0 = fun z i => stepFrame false a ρA m (z, i) W := funext fun z => funext fun i => by
  rw [Interpolation.interpolatedCoords_one]
  simp [coordsAboveFrame, ColdStepAtMirrorFrames.CentredExpansionNearUniformTopProof.stepCoordinates_zero]
end Frames
section BlockIdentity
open MeasureTheory _root_.YangMills.Construction.Dilation
variable {R : StepSetup} {A : ResponseSetup R} {n : ℕ} [NeZero n]
abbrev shareAbove (R : StepSetup) (V : TorusField n) (y : TorusSite (n * R.params.side))
    (k : StepVariable (topCells R n)) : ℝ :=
  levelShare R.params.coupling R.params.side R.depth Finset.univ y (coldFieldAboveFrames R V k)
abbrev fitAbove (R : StepSetup) (V : TorusField n) (c : TorusBond n) (k : StepVariable (topCells R n)) : ℝ :=
  bondFit R.params (coldFieldAboveFrames R V k) V (coldChartSetting R V).bases c
abbrev scoreTailAbove (R : StepSetup) (V : TorusField n) (c : TorusBond n) (k : StepVariable (topCells R n)) : ℝ :=
  (coldHalfLawOf R).scoreRemainderAt (torusBondInFrame R c) k (coldTopField R V)
theorem coldExpectationAbove_response {V : TorusField n} (f : BlockIdentityData R A n V)
    (y : TorusSite (n * R.params.side)) : coldExpectationAbove R V (fun W => centeredResponse A.cold
    (n * R.params.side) y W (constOneWeight _)) = A.coeff * lawMean R V (shareAbove R V y) +
    lawMean R V (fun k => centered A.siteRemainder (n * R.params.side) y (coldFieldAboveFrames R V k)) := by
  show lawMean R V (fun k => centeredResponse A.cold (n * R.params.side) y (coldFieldAboveFrames R V k)
    (constOneWeight _)) = _
  rw [lawMean_congr f (H' := fun k => A.coeff * shareAbove R V y k +
      centered A.siteRemainder (n * R.params.side) y (coldFieldAboveFrames R V k))
      (fun k hk => f.response_eq y _ (f.isCold_above k hk))]
  refine (BallExpectation.add (IntegrableAgainst.const_mul A.coeff (f.share_integrable y)) (f.remainder_integrable y)).trans ?_
  congr 1; exact BallExpectation.const_mul _
theorem coldExpectationAbove_score {V : TorusField n} (f : BlockIdentityData R A n V) (c : TorusBond n) :
    coldExpectationAbove R V (fun W => bondScore R.params R.coupling W V (coldChartSetting R V).bases c) =
      lawMean R V (fitAbove R V c) - 3 / (2 * R.params.coupling * R.coupling) -
        (R.coupling ^ 2)⁻¹ * lawMean R V (scoreTailAbove R V c) := by
  have hs := f.score_above c
  show lawMean R V (fun k => bondScore R.params R.coupling (coldFieldAboveFrames R V k) V
    (coldChartSetting R V).bases c) = _
  rw [lawMean_congr f (H' := fun k => fitAbove R V c k +
      (-(3 / (2 * R.params.coupling * R.coupling)) + -(R.coupling ^ 2)⁻¹ * scoreTailAbove R V c k))
    (fun k hk => by
      rw [hs.eq_at_point k hk]
      ring)]
  have i1 : LawIntegrable R V (fitAbove R V c) := hs.fit_integrable
  have i2 : LawIntegrable R V (scoreTailAbove R V c) := hs.remainder_integrable
  unfold lawMean
  rw [BallExpectation.add i1
      (IntegrableAgainst.add (IntegrableAgainst.const f.isBallLaw _) (IntegrableAgainst.const_mul _ i2)),
    BallExpectation.add (IntegrableAgainst.const f.isBallLaw _) (IntegrableAgainst.const_mul _ i2),
    ballExpectation_const f.isBallLaw, BallExpectation.const_mul]
  ring
theorem lawMean_blockCost {V : TorusField n} (f : BlockIdentityData R A n V) (Y : TorusSite n) :
    ∑ y ∈ sitesInBlocks R.params.side {Y}, lawMean R V (shareAbove R V y) + R.params.coupling / 2 * ∑ i : Fin 4,
        (lawMean R V (fitAbove R V (Y, i)) + lawMean R V (fitAbove R V (Y - unitStep n i, i))) =
      (coldHalfLawOf R).expectationOf ((coldHalfLawOf R).blockIncrement (topCellOfBlock R Y)) (coldTopField R V) +
        (coldHalfLawOf R).blockCost (topCellOfBlock R Y) 0 (coldTopField R V) := by
  have iF (c) : LawIntegrable R V (fitAbove R V c) := (f.score_above c).fit_integrable
  have iS : LawIntegrable R V fun k => ∑ y ∈ sitesInBlocks R.params.side {Y}, shareAbove R V y k :=
    IntegrableAgainst.sum _ fun y _ => f.share_integrable y
  have iB : LawIntegrable R V fun k =>
      ∑ i : Fin 4, (fitAbove R V (Y, i) k + fitAbove R V (Y - unitStep n i, i) k) :=
    IntegrableAgainst.sum _ fun i _ => IntegrableAgainst.add (iF _) (iF _)
  refine Eq.trans ?_ (ballExpectation_split f.isBallLaw
    (IntegrableAgainst.add iS (IntegrableAgainst.const_mul (R.params.coupling / 2) iB)) _
    (fun k hk => by
      have h := blockCost_eq_cellEnergyShare (R := R) f.odd_side f.two_le _ (f.isCold_above k hk)
        (f.share_above k hk) V (interpolatedCoords 1 R.params.coupling R.anchorRadius R.frameReach
          (coldTopField R V) k) (readAtLevel_coldFieldAboveFrames V k).symm Y
      unfold StepCosts.blockCost at h
      rw [MarkedIntegrals.ChartRepresentation.torusHotSites_eq_empty R.params _ (f.isCold_above k hk),
        ClusterExpansionOfAStep.ColdChart.thickening_empty, Finset.sdiff_empty] at h
      exact h.trans (sub_add_cancel _ _).symm))
  rw [BallExpectation.add iS (IntegrableAgainst.const_mul _ iB),
    BallExpectation.finsetSum _ fun y _ => f.share_integrable y, BallExpectation.const_mul,
    BallExpectation.finsetSum _ fun i _ => IntegrableAgainst.add (iF _) (iF _)]
  congr 2; exact Finset.sum_congr rfl fun i _ => (BallExpectation.add (iF _) (iF _)).symm
theorem densityOfTopFamily_eq {V : TorusField n} (f : ScoresAboveFrames R V) (h : LocalDensity) (Y : TorusSite n)
    (hint : ∀ y : TorusSite (n * R.params.side), LawIntegrable R V fun k =>
      centered h (n * R.params.side) y (coldFieldAboveFrames R V k)) :
    densityOfTopFamily R.params.side R.depth (blockConditionalMean R h) n Y V =
      ∑ y ∈ sitesInBlocks R.params.side {Y}, lawMean R V (fun k => centered h (n * R.params.side) y (coldFieldAboveFrames R V k)) := by
  rw [← BallExpectation.finsetSum _ fun y _ => hint y]
  have e : (coldHalfLawOf R).exponent (coldTopField R V) =
      stepExponent false R.params.coupling R.anchorRadius R.coupling R.frameReach
        (localFamilyOfDensity R.density) 1 (coldTopField R V) :=
    funext fun k => Interpolation.familyLawExponent_one _ _ _ _ _ _ _
  show cutoffMean R.ballRadius R.barrierFn (stepExponent false R.params.coupling R.anchorRadius R.coupling
      R.frameReach (localFamilyOfDensity R.density) 1 (coldTopField R V))
    (fun η => cellCentredExpansion false R.params.coupling R.anchorRadius R.frameReach
      (localFamilyOfDensity h) (topCellOfBlock R Y) η (coldTopField R V)) = _
  show _ = ballExpectation (coldHalfLawOf R).radialWeight ((coldHalfLawOf R).exponent (coldTopField R V)) _
  rw [e]; show ballExpectation (coldHalfLawOf R).radialWeight _ _ = _
  congr 1; funext k
  unfold cellCentredExpansion; rw [sum_sites_in_cell (R := R) f.odd_side]
  refine Finset.sum_congr rfl fun y _ => ?_; unfold centredExpansion
  rw [← interpolatedField_one, ← readAtLevel_coldFieldAboveFrames]
  exact subtractTrivial_readAtLevel (R := R) h y _
theorem scoreTailTerm_eq {V : TorusField n} (Y : TorusSite n) : scoreTailTerm A n Y V =
    -(R.params.coupling / 2 * A.coeff * (R.coupling ^ 2)⁻¹) * ∑ i : Fin 4,
    (lawMean R V (scoreTailAbove R V (Y, i)) + lawMean R V (scoreTailAbove R V (Y - unitStep n i, i))) := by
  refine congrArg (-(R.params.coupling / 2 * A.coeff * (R.coupling ^ 2)⁻¹) * ·) ?_
  show blockMeanScoreTails R (torusFrame R.params.side R.depth n) (topCellOfBlock R Y) (coldTopField R V) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  have back : cellBond (topCellOfBlock R Y) i true = torusBondInFrame R (Y - unitStep n i, i) := by
    simp only [cellBond, torusBondInFrame, topCellOfBlock, if_true]; rw [torusSiteInFrame_sub_unitStep (R := R)]
  rw [Fintype.sum_bool, back, add_comm]; rfl
theorem frameTerm_eq {V : TorusField n} (f : BlockIdentityData R A n V) (Y : TorusSite n) :
    frameTerm A n Y V = A.coeff * ((coldHalfLawOf R).blockCost (topCellOfBlock R Y) 0 (coldTopField R V) -
      levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ Y V) := by
  have hx : R.coupling ≠ 0 := f.coupling_pos.ne'
  have e : frameTerm A n Y V =
      -(A.coeff / R.coupling) * frameDensity false R.params.coupling R.anchorRadius R.coupling R.frameReach
        (topCellOfBlock R Y) (coldTopField R V) := rfl
  rw [e, levelShare_top (R := R) (V := V) Y]; unfold frameDensity ColdHalfLaw.blockCost
  rw [show interpolatedCoords 1 (coldHalfLawOf R).a (coldHalfLawOf R).chartRadius (coldHalfLawOf R).mirrorRadius
      (coldTopField R V) 0 =
    fun z i => stepFrame false R.params.coupling R.anchorRadius R.frameReach (z, i) (coldTopField R V) from
      interpolatedCoords_one_zero _ _ _ _]
  show _ = A.coeff * (cellEnergyShare R.params.coupling (topCellOfBlock R Y) _ (coldTopField R V) - _)
  field_simp
theorem coldStep_one_eq {V : TorusField n} (f : BlockIdentityData R A n V) (Y : TorusSite n) :
    A.coldStep n Y V (constOneWeight _) = A.coeff * levelShare R.params.coupling R.params.side
    (R.depth + 1) Finset.univ Y V + frameTerm A n Y V + incrementTerm A n Y V +
    densityOfTopFamily R.params.side R.depth (blockConditionalMean R A.siteRemainder) n Y V +
    scoreTailTerm A n Y V + gasTerm A n Y V + blockConstantTerm A n Y := by
  have hx : R.coupling ≠ 0 := f.coupling_pos.ne'
  have ha : R.params.coupling ≠ 0 := f.params_coupling_pos.ne'
  have hIncr : incrementTerm A n Y V = A.coeff * (coldHalfLawOf R).expectationOf
    ((coldHalfLawOf R).blockIncrement (topCellOfBlock R Y)) (coldTopField R V) := rfl
  rw [f.image_eq Y, scoreTailTerm_eq (A := A) (V := V) Y, frameTerm_eq f Y, gasTerm, blockConstantTerm,
    dif_neg (NeZero.ne n), densityOfTopFamily_eq f.toScoresAboveFrames A.siteRemainder Y f.remainder_integrable, hIncr]
  unfold coldTermAbove; rw [f.blockMean_one Y]
  erw [Finset.sum_congr (rfl : sitesInBlocks R.params.side {Y} = _) fun y _ => coldExpectationAbove_response f y]
  simp only [coldExpectationAbove_score f]
  have h6 : R.params.coupling / 2 * A.coeff * (8 * (3 / (2 * R.params.coupling * R.coupling))) =
      6 * A.coeff / R.coupling := by
    field_simp; ring
  have hCost := lawMean_blockCost f Y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dif_neg (NeZero.ne n)] at hCost ⊢
  push_cast; linear_combination A.coeff * hCost - h6
end BlockIdentity
open MeasureTheory _root_.YangMills.Construction.Dilation
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem integrable_centeredAbove {V : TorusField n} (f : ScoresAboveFrames R V)
    (hσ : 0 < R.params.threshold) (hm : R.params.n₀ ≤ n * R.params.side) (h2 : 2 < n * R.params.side)
    {h : LocalDensity} {E E₃ : ℝ} (hf : ColdDensityBounds R.params E E₃ h) (y : TorusSite (n * R.params.side)) :
    LawIntegrable R V fun k => centered h (n * R.params.side) y (coldFieldAboveFrames R V k) :=
  integrable_mul_density_of_bounded f.isBallLaw (R := E / R.params.weight 0)
    (fun k hk => ((ImaginaryCoords.continuousAt_of_contDiffThreeAt
      (G := centered h (n * R.params.side) y) (fun j c X =>
        (hf.smooth _ hm y _ (f.isCold_above k hk) j c X).sub contDiffAt_const)).comp
          f.continuous.continuousAt).continuousWithinAt)
    fun k hk => abs_centered_of_flat_comparison (hf.local_density _ _ hm hm y y
      (coldFieldAboveFrames R V k) (trivialField _) 0 (by omega) (by omega) (f.isCold_above k hk)
      (TorusFields.isCold_trivialField_of_pos hσ _))
end BlockImageOfOne
open TorusFields TorusLumps StepSettings StepCosts StepGas RenormalizationStepParameters BlockAverages ColdStepAtMirrorFrames
  Interpolation WeightedResponses LevelShares _root_.YangMills.Construction.Dilation BlockImageOfOne MeasureTheory in
theorem imageOfOneAtBlockStatement_holds (himage : coldStepAboveFramesStatement)
    (hscores : scoresAboveFramesStatement) (hsb : LevelShareBoundedContinuous) (hw : BlockMeanIsLinearAndLocal) :
    imageOfOneAtBlockStatement := by
  obtain ⟨rt₀, hr, g⟩ := himage; refine ⟨rt₀, hr, fun T hT hrt K => ?_⟩
  obtain ⟨y₀, g⟩ := g T hT hrt K
  by_cases hC : T.ColdStepHolds
  swap
  · exact ⟨0, fun y _ R A _ _ h => absurd h hC⟩
  obtain ⟨y₁, hs⟩ := hscores T hT hC
  refine ⟨max y₀ (max y₁ T.floorMin), fun y hy R A hK hA _ n _ hn Y V hV => ?_⟩
  obtain ⟨e₀, e₁, e₄⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  have hOn := hA.onFamily; have ha := hOn.params_admissible hT e₄
  have hV' : IsCold (9 / 8 * T.threshold) V :=
    TopFamilyEvaluations.isCold_mono (by rw [hOn.threshold_eq]; linarith [hT.σ_pos]) hV
  have facts := hs y e₁ R hOn n (hOn.n₀_eq ▸ hn) V hV'
  have hm := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos R.params.side))
  have hlarge := (hOn.n₀_ge hT).trans hm
  have key := hsb T hT y e₄ R.depth (n * R.params.side) (hOn.n₀_eq ▸ hm)
  rw [← hOn.coupling_eq, ← hOn.side_eq, ← hOn.threshold_eq] at key
  have hrs := hA.admissible
  suffices f : BlockIdentityData R A n V from coldStep_one_eq f Y
  · exact { toScoresAboveFrames := facts
            share_integrable := fun y' => by
              obtain ⟨C, hCb⟩ := key y'
              refine integrable_mul_density_of_bounded facts.isBallLaw (R := C) (fun k hk => ?_)
                fun k hk => (hCb _ (facts.isCold_above k hk)).1
              exact ((hCb _ (facts.isCold_above k hk)).2.comp facts.continuous.continuousAt).continuousWithinAt
            remainder_integrable := integrable_centeredAbove facts ha.σ_pos hm (by omega) hrs.bounds.site_family
            blockMean_one := fun Y => (hw R.params.side ha.L_odd (R.depth + 1) n Y).1
            response_eq := fun y' W hW => hrs.bounds.share_site (n * R.params.side) (by omega) y' W hW
            image_eq := fun Y => (g y e₀ R A hK hA hC n hn Y V hV (constOneWeight _)).2 }
end YangMills.Construction.ResponseInTheExpansion
end
