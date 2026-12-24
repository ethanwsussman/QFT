import YangMills.Moments.Correlations.StatesOfAPointAreLiveProof
import YangMills.Moments.Correlations.MeanAtTheCutOfAGoodStateProof
namespace YangMills.Construction.MomentLaw
open LevelTestFunctions (abs_circleRep_le_half)
private theorem far_of_add_circleRep_ne {T w w' : ℝ} (hT : 0 < T) (hw : |w| ≤ T / 8) (hw' : |w'| ≤ T / 2)
    (hne : w + LevelTestFunctions.circleRep T (w' - w) ≠ w') :
    3 * T / 8 ≤ |w'| ∧ 3 * T / 8 ≤ |w + LevelTestFunctions.circleRep T (w' - w)| := by
  have ho := abs_circleRep_le_half hT (w' - w)
  have htri := LevelTestFunctions.period_le_abs_add (c := T) (u := w + LevelTestFunctions.circleRep T (w' - w))
    (v := w') (by rw [AddCircle.coe_add, LevelTestFunctions.coe_circleRep, ← AddCircle.coe_add,
      show w + (w' - w) = w' by ring]) hne
  have hsum : |w + LevelTestFunctions.circleRep T (w' - w)| ≤
      |w| + |LevelTestFunctions.circleRep T (w' - w)| := abs_add_le _ _
  constructor <;> linarith
open LevelTestFunctions (doubledCoordinate doubledCoordinate_cast doubledCoordinate_real)
private theorem two_mul_abs_circleRep_mul_le_supDist {m : ℕ}
    [NeZero m] {T A : ℝ} (hT : 0 < T) (hA : 0 < A) (hm : (m : ℝ) = T * A)
    (p p' : TorusFields.TorusPlaquette m) (x : ℝ) (a : Fin 4) : 2 * |LevelTestFunctions.circleRep T
        (LevelTestFunctions.circleRep T (LevelTestFunctions.barycenterCoord p' a / A - x) -
          LevelTestFunctions.circleRep T (LevelTestFunctions.barycenterCoord p a / A - x))| * A ≤
      (TorusFields.supDist (WeightedResponses.doubledBarycentre p) (WeightedResponses.doubledBarycentre p') : ℝ) := by
  obtain ⟨e, he, hb⟩ := TorusFields.exists_offset_of_supDist
    (WeightedResponses.doubledBarycentre p') (WeightedResponses.doubledBarycentre p)
  have hcast : WeightedResponses.doubledBarycentre p a = ((doubledCoordinate p' a + e a : ℤ) : ZMod (2 * m)) := by
    rw [he, Pi.add_apply, Int.cast_add, doubledCoordinate_cast]; rfl
  have hdist := LevelTestFunctions.abs_sub_barycenter_le p a hcast
  rw [doubledCoordinate_real, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hdist
  have hscale := LevelTestFunctions.circleRep_mul T A hT hA
    ((LevelTestFunctions.barycenterCoord p' a - LevelTestFunctions.barycenterCoord p a) / A)
  rw [div_mul_cancel₀ _ hA.ne', ← hm] at hscale
  rw [hscale, abs_mul, abs_of_pos hA] at hdist
  have hle := (Nat.cast_le (α := ℝ)).mpr (hb a)
  rw [TorusFields.supDist_comm, Nat.cast_natAbs, Int.cast_abs] at hle
  rw [LevelTestFunctions.abs_circleRep, AddCircle.coe_sub, LevelTestFunctions.coe_circleRep,
    LevelTestFunctions.coe_circleRep, ← AddCircle.coe_sub, sub_sub_sub_cancel_right,
    ← sub_div, ← LevelTestFunctions.abs_circleRep]
  linarith
private noncomputable def scaledPoint (M : ℝ) (w : Fin 4 → ℝ) : TestFunctions.EuclideanFourSpace :=
  WithLp.toLp 2 fun a => M * w a
private noncomputable def circleCoords {k : ℕ} (P : LevelTestFunctions.LevelData k) (L : ℕ) {m : ℕ}
    (q : TorusFields.TorusPlaquette m) (a : Fin 4) : ℝ :=
  LevelTestFunctions.circleRep (P.period L) (LevelTestFunctions.barycenterCoord q a / (L : ℝ) ^ P.windowLevel - P.center a)
private theorem abs_coord_le_of_fn_ne_zero {k : ℕ} {P : LevelTestFunctions.LevelData k} {L : ℕ} {R d : ℝ}
    (h : P.SupAdmissible L R d) (i : Fin k) {M T : ℝ} (hM : 0 < M) (hR : R ≤ T * M / 8) (w : Fin 4 → ℝ)
    (hne : P.fn i (scaledPoint M w) ≠ 0) (a : Fin 4) : |w a| ≤ T / 8 := by
  have h1 : |M * w a| ≤ R := h.isSupTestFamily.abs_coord_le i (scaledPoint M w) (subset_tsupport _ hne) a
  rw [abs_mul, abs_of_pos hM] at h1
  exact le_of_mul_le_mul_left (show M * |w a| ≤ M * (T / 8) by linarith) hM
private theorem abs_testWeight_sub_le_of_ne_zero {k : ℕ} {P : LevelTestFunctions.LevelData k} {L : ℕ} [NeZero L]
    {R d : ℝ} (h : P.SupAdmissible L R d) {u : ℕ}
    (hu : u ≤ P.scaleLevel) (i : Fin k) {m : ℕ} [NeZero m] (hm : m = P.period L * L ^ P.windowLevel)
    (p p' : TorusFields.TorusPlaquette m) (hp : P.testWeight L i m p ≠ 0) :
    |P.testWeight L i m p - P.testWeight L i m p'| ≤ WeightedResponses.barycentreDist L u p p' := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hA : (0 : ℝ) < (L : ℝ) ^ P.windowLevel := by positivity
  have hB : (0 : ℝ) < (L : ℝ) ^ P.scaleLevel := by positivity
  have hT : (0 : ℝ) < (P.period L : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))) : 0 < P.period L)
  have hmc : (m : ℝ) = (P.period L : ℝ) * (L : ℝ) ^ P.windowLevel := by exact_mod_cast hm
  have hUB : (L : ℝ) ^ u ≤ (L : ℝ) ^ P.scaleLevel := pow_le_pow_right₀ hL1 hu
  let M := (L : ℝ) ^ P.windowLevel / (L : ℝ) ^ P.scaleLevel
  have hM : 0 < M := by unfold M; positivity
  have hR : R ≤ (P.period L : ℝ) * M / 8 := by
    unfold M; field_simp; linarith [h.support_small]
  have hfar (w : Fin 4 → ℝ) (a : Fin 4) (ha : 3 * (P.period L : ℝ) / 8 ≤ |w a|) : P.fn i (scaledPoint M w) = 0 := by
    by_contra hn; linarith [abs_coord_le_of_fn_ne_zero h i hM hR w hn a]
  let w := circleCoords P L p; let w' := circleCoords P L p'
  let o := fun a => LevelTestFunctions.circleRep (P.period L) (w' a - w a)
  have hnear := abs_coord_le_of_fn_ne_zero h i hM hR w hp
  have hhalf (a) : |w' a| ≤ (P.period L : ℝ) / 2 := abs_circleRep_le_half hT _
  have heq : P.fn i (scaledPoint M fun a => w a + o a) = P.fn i (scaledPoint M w') := by
    by_cases hall : ∀ a, w a + o a = w' a
    · rw [(funext hall : (fun a => w a + o a) = w')]
    · obtain ⟨a, ha⟩ := not_forall.mp hall; obtain ⟨f1, f2⟩ := far_of_add_circleRep_ne hT (hnear a) (hhalf a) ha
      exact (hfar (fun b => w b + o b) a f2).trans (hfar w' a f1).symm
  change |P.fn i (scaledPoint M w) - P.fn i (scaledPoint M w')| ≤ _
  refine heq ▸ (h.isSupTestFamily.lipschitz i _ _).trans ?_; refine ciSup_le fun a => ?_
  have hcoord : (scaledPoint M w) a - (scaledPoint M fun a => w a + o a) a = -(M * o a) := by
    show M * w a - M * (w a + o a) = _; ring
  rw [hcoord, abs_neg, abs_mul, abs_of_pos hM]
  have htw : 2 * |o a| * (L : ℝ) ^ P.windowLevel ≤ _ :=
    two_mul_abs_circleRep_mul_le_supDist hT hA hmc p p' (P.center a) a
  unfold WeightedResponses.barycentreDist; rw [le_div_iff₀ (by positivity)]
  refine le_trans (b := M * |o a| * (2 * (L : ℝ) ^ P.scaleLevel)) (by gcongr) ?_; unfold M
  field_simp; linarith

theorem weightNorm_testWeight_le_one {k : ℕ} {P : LevelTestFunctions.LevelData k} {L : ℕ} [NeZero L]
    {R d : ℝ} (h : P.SupAdmissible L R d) {u : ℕ} (hu : u ≤ P.scaleLevel) (i : Fin k) {m : ℕ} [NeZero m]
    (hm : m = P.period L * L ^ P.windowLevel) : WeightedResponses.weightNorm L u (P.testWeight L i m) ≤ 1 := by
  refine max_le (Real.iSup_le (fun q => h.isSupTestFamily.abs_le_one i _) zero_le_one)
    (Real.iSup_le (fun pp => ?_) zero_le_one)
  have h0 := WeightedResponses.barycentreDist_nonneg L u pp.1.1 pp.2.1
  refine div_le_of_le_mul₀ h0 zero_le_one ?_
  rw [one_mul]; by_cases hp : P.testWeight L i m pp.1.1 = 0
  · by_cases hp' : P.testWeight L i m pp.2.1 = 0
    · rwa [hp, hp', sub_self, abs_zero]
    rw [abs_sub_comm, WeightedResponses.barycentreDist, TorusFields.supDist_comm]
    exact abs_testWeight_sub_le_of_ne_zero h hu i hm pp.2.1 pp.1.1 hp'
  exact abs_testWeight_sub_le_of_ne_zero h hu i hm pp.1.1 pp.2.1 hp
theorem card_supportSites_le {k : ℕ} {P : LevelTestFunctions.LevelData k} {L : ℕ} [NeZero L] {R d : ℝ}
    (hL : Odd L) (h : P.SupAdmissible L R d) {u : ℕ} (hu : u ≤ P.scaleLevel) (i : Fin k) :
    ((P.supportSites L u i).card : ℝ) ≤ (2 * |R| + 5) ^ 4 * (L : ℝ) ^ (4 * (P.scaleLevel - u)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  let Z := (L : ℝ) ^ (P.scaleLevel - u)
  have hZ₀ : 0 ≤ Z := zero_le_one.trans (one_le_pow₀ hL1 : 1 ≤ Z)
  let r := ⌈1 + |R| * Z⌉₊
  have hball := ResponseInTheExpansion.card_sites_le_of_supDist_le _ r
    (LevelTestFunctions.supportSites_radius hL h hu i)
  have hcr : ((P.supportSites L u i).card : ℝ) ≤ (2 * (r : ℝ) + 1) ^ 4 := by exact_mod_cast hball
  have hr : (r : ℝ) < 1 + |R| * Z + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [pow_mul', ← mul_pow]
  exact hcr.trans (pow_le_pow_left₀ (by positivity)
    (show 2 * (r : ℝ) + 1 ≤ (2 * |R| + 5) * Z by linarith [(one_le_pow₀ hL1 : 1 ≤ Z)]) 4)
theorem weightsSitesBelowScaleStatement_holds : weightsSitesBelowScaleStatement := by
  unfold weightsSitesBelowScaleStatement ForAllPoints
  refine forAllParameters_iff.mpr (eventually_momentConditions.mono fun Λ cond => ?_)
  refine ⟨fun _ => (2 * |Λ.R| + 5) ^ 4, 1, Λ.floor, one_pos, le_rfl, fun S u hu i => ?_⟩
  refine ⟨weightNorm_testWeight_le_one S.supAdmissible hu i ?_,
    card_supportSites_le cond.table.L_odd S.supAdmissible hu i⟩
  rw [WeightedResponses.fineSide_eq]
  show S.data.period Λ.stepParams.side * Λ.stepParams.side ^ (S.data.windowLevel - u) * Λ.stepParams.side ^ u = _
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (hu.trans S.supAdmissible.scaleLevel_le)]
end YangMills.Construction.MomentLaw
open scoped Classical
namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
open MomentLaw TorusFields TorusLumps StepSettings WeightedResponses TorusContours
namespace FormProductStep
-- Means
private theorem abs_integral_sub_le_of_near {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (hE : MeasurableSet E) (G₁ G₂ D : Ω → ℝ) (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) (M T e : ℝ)
    (hM : ∀ η, |G₁ η| ≤ M) (hMg : ∀ᵐ η ∂μ, |G₂ η| ≤ M) (hM0 : 0 ≤ M) (hpoint : ∀ᵐ η ∂μ, η ∈ E → |G₁ η - G₂ η| ≤ D η)
    (hT : ∫⁻ η, ENNReal.ofReal (D η) ∂μ ≤ ENNReal.ofReal T) (hT0 : 0 ≤ T)
    (hEc : μ Eᶜ ≤ ENNReal.ofReal e) (he0 : 0 ≤ e) : |∫ η, G₁ η ∂μ - ∫ η, G₂ η ∂μ| ≤ T + 2 * M * e := by
  have i₁ : Integrable G₁ μ := Integrable.of_bound hG₁.aestronglyMeasurable M (ae_of_all _ fun η => by simpa using hM η)
  have i₂ : Integrable G₂ μ := Integrable.of_bound hG₂.aestronglyMeasurable M (by simpa using hMg)
  have hm2 : 0 ≤ 2 * M := by positivity
  rw [← integral_sub i₁ i₂, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg hT0 (mul_nonneg hm2 he0)),
    ← Real.enorm_eq_ofReal_abs, ENNReal.ofReal_add hT0 (mul_nonneg hm2 he0), ENNReal.ofReal_mul hm2]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ (add_le_add hT (mul_le_mul_right hEc _)))
  rw [← setLIntegral_const Eᶜ (ENNReal.ofReal (2 * M)), ← lintegral_indicator hE.compl,
    ← lintegral_add_right _ (measurable_const.indicator hE.compl)]
  refine lintegral_mono_ae ?_; filter_upwards [hpoint, hMg] with η hη hg
  rw [Real.enorm_eq_ofReal_abs]; by_cases hm : η ∈ E
  · exact (ENNReal.ofReal_le_ofReal (hη hm)).trans le_self_add
  · rw [Set.indicator_of_mem (Set.mem_compl hm)]; refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    rw [two_mul]; exact (abs_sub _ _).trans (add_le_add (hM η) hg)
section Coordinates
variable {n : ℕ} [NeZero n]
private theorem curlNorm_cutoffCoords_sub (ℓ : StepParameters) (W : TorusField n) (o : TorusSite n) (m : ℕ)
    (hm : 2 ≤ m) (Z : ColourForm n) (p : TorusPlaquette n) (hp : TorusFields.supDist p.1 o + 1 ≤ m) :
    curlNorm (fun e b => toColourForm (cutoffCoords ℓ W o m) e b - Z e b) p =
      curlNorm (fun e b => toColourForm (axialCoords ℓ W o) e b - Z e b) p := by
  have h (b : TorusBond n) (hb : TorusFields.supDist b.1 o ≤ m) (e) :
      toColourForm (cutoffCoords ℓ W o m) e b = toColourForm (axialCoords ℓ W o) e b := by
    simp only [toColourForm, cutoffCoords, MomentLaw.CutoffProfile.eq_one_of_le o b.1 hm (by exact_mod_cast hb), one_smul]
  have h1 := BoxGaussian.supDist_add_unitStep_le_succ p.1 o p.2.1
  have h2 := BoxGaussian.supDist_add_unitStep_le_succ p.1 o p.2.2
  unfold curlNorm curl; refine congrArg Real.sqrt (Finset.sum_congr rfl fun e _ => ?_)
  dsimp only
  rw [h (p.1, p.2.1) (by simp only; omega) e, h (p.1 + unitStep n p.2.1, p.2.2) (by simp only; omega) e,
    h (p.1 + unitStep n p.2.2, p.2.1) (by simp only; omega) e, h (p.1, p.2.2) (by simp only; omega) e]
end Coordinates
-- Bounds
private theorem difference_bound (Cd Cy Cm x h r y : ℝ) (b k : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ k)
    (hCm : 0 ≤ Cm) (hCd : 0 ≤ Cd) (hCy : 1 ≤ Cy) (hr : 1 ≤ r) (hy : 1 ≤ y) (hx : 0 < x) (hh : 0 ≤ h) :
    Cm * r ^ (4 * b) * h * (Cd * r ^ 4 * x⁻¹ * y ^ 2) * (Cy * y) ^ (2 * b - 1) ≤
      Cm * Cd * Cy ^ (2 * k) * (r ^ (4 * b + 4) * (h * x⁻¹) * y ^ (2 * b + 1)) := by
  have h1 : Cy ^ (2 * b - 1) ≤ Cy ^ (2 * k) := pow_le_pow_right₀ hCy (by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity))
  rw [mul_pow, show 2 * b + 1 = 2 + (2 * b - 1) by omega, pow_add y 2, pow_add r (4 * b) 4]
  exact le_of_eq (by ring)
end FormProductStep
open FormProductStep ResponseInTheExpansion.LocalChainFloorsAux in
theorem formProductMeanStepStatement_holds (hAt : cutoffMeanBoundsStatement) (hForget : goodStateMeanForgetsStatement)
    (hFine : coldFineFieldStatement) (hMean : fluctuationMeanOfGoodStateStatement)
    (hSites : farLevelSupportSitesStatement) : formProductMeanStepStatement := by
  unfold formProductMeanStepStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions,
    ForAllPoints.eventually hAt, ForAllPoints.eventually hForget, ForAllPoints.eventually hFine,
    ForAllPoints.eventually hMean, ForAllPoints.eventually hSites] with
    Λ cond ⟨Ca, _, Xa, _, hya, Ha⟩ ⟨_, _, Xg, _, _, Hg⟩ ⟨Cf, _, Xf, _, _, Hf⟩ ⟨Cv, _, Xv, _, _, Hv⟩
    ⟨Cs, _, _, _, _, Hs⟩
  have hrate : 0 < Λ.stepParams.weightRate := div_pos cond.table.rt_pos (by positivity)
  clear hAt hForget hFine hMean hSites
  have hcw : 0 < Λ.stepParams.weightRate / 8 := by positivity
  let K₁ : ℝ := 60 + 1; have hK₁0 : 0 ≤ K₁ := by norm_num [K₁]
  obtain ⟨Cq, hCq⟩ : ∃ c : ℝ, c = |Cf (8 * Λ.k)| := ⟨_, rfl⟩
  have hCq0 : 0 ≤ Cq := by rw [hCq]; positivity
  obtain ⟨Cw, hCw⟩ : ∃ c : ℝ, c = (2 + |Cs 0|) ^ 2 := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  obtain ⟨Xfar, hfar⟩ := Filter.eventually_atTop.mp (eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 100) hcw (by norm_num : (0 : ℝ) < 2) K₁ 1)
  let N := 2 * Λ.k + 1
  obtain ⟨Xtail, htail⟩ := Filter.eventually_atTop.mp (eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 200) one_pos one_pos 1 N)
  obtain ⟨Cd, hCd⟩ : ∃ c : ℝ, c = Cq * Cw + 1 := ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  obtain ⟨Cy, hCy⟩ : ∃ c : ℝ, c = 1 + (Cq + 32 * Cd) + Cq := ⟨_, rfl⟩
  have hCy1 : 1 ≤ Cy := by rw [hCy]; linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = |Ca 0| * 121 ^ (2 * Λ.k) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = |Ca 0| * Cd * Cy ^ (2 * Λ.k) := ⟨_, rfl⟩
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  refine ⟨fun _ => c₁ * (1 + 2 * |Cf N|) + c₂ + |Cv 0|, 1,
    max Xa (max (max Xg Xf) (max Xv (max (max Xfar Xtail) (max 1 ((2 * |Cs 0| + 2) ^ 100))))),
    one_pos, hya.trans (le_max_left _ _),
    fun S hx d n _ hd hn V Y ω hgood himg B => ?_⟩
  simp only [max_le_iff] at hx; obtain ⟨hxa, ⟨hxg, hxf⟩, hxv, ⟨hxfar, hxtail⟩, hx1, hxs⟩ := hx
  have hx0 : 0 < S.scaleCoupling := zero_lt_one.trans_le hx1
  have hrw : S.scaleCoupling ^ ((1 : ℝ) / 100) ≤ (S.range : ℝ) := Nat.le_ceil _
  have hCsr : 2 * |Cs 0| + 2 ≤ (S.range : ℝ) := (TorusLumps.le_rpow_hundredth_of_pow_le (by positivity) hxs).trans hrw
  have hr1 : (1 : ℝ) ≤ S.range := by linarith [abs_nonneg (Cs 0)]
  have hr2 : 2 ≤ S.range := by
    suffices (2 : ℝ) ≤ S.range by exact_mod_cast this
    · linarith [abs_nonneg (Cs 0)]
  have hmm : (S.rangeSq : ℝ) = (S.range : ℝ) ^ 2 := Nat.cast_pow _ _
  have hm2 : 2 ≤ S.rangeSq := hr2.trans (Nat.le_self_pow (by norm_num) _)
  obtain ⟨hnL, hv⟩ := Hv S hxv d n hd hn V Y hgood
  obtain ⟨hmeans, hcurls, hcutM, hB⟩ := Ha S hxa d (n * Λ.stepParams.side) (by omega) hnL
  obtain ⟨hsz, hpc, ⟨hbd, hms, hgg, hlc⟩⟩ := hB B; have t3 := hv B
  set s := coldSettingOver (S.tower.stage (S.lastSeparated + d)).toStepSetup
    (S.smoothedField (S.lastSeparated + d + 1) n V) with hs
  obtain ⟨E, hEm, hE, ⟨hprob, hmeanEq, hballs⟩, hc₂b, fi, fii, fiii⟩ := Hf S hxf d n hd hn V Y hgood
  set μ := coldFreeLaw (S.tower.stage (S.lastSeparated + d)).toStepSetup
    (S.smoothedField (S.lastSeparated + d + 1) n V) with hμ
  have : IsProbabilityMeasure μ := hprob
  set o := S.originSite (S.lastSeparated + d) (n * Λ.stepParams.side) with ho
  set c₁f : FreeCoords s.free → ColourForm (n * Λ.stepParams.side) := fun η =>
    toColourForm (cutoffCoords Λ.stepParams (s.field η) o S.rangeSq) with hc₁f
  set c₂f : FreeCoords s.free → ColourForm (n * Λ.stepParams.side) := fun η e b =>
    pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side (S.lastSeparated + d)
      (S.cutoffColourForm (S.lastSeparated + d + 1) n V) e b + freeCoordForm s η e b with hc₂f
  set c₃f : FreeCoords s.free → ColourForm (n * Λ.stepParams.side) := fun η =>
    toColourForm (axialCoords Λ.stepParams (s.field η) o) with hc₃f
  have hc₁m : Measurable c₁f := hcutM.comp (ClusterExpansionOfAStep.ChartSetting.measurable_field s)
  have hc₂m : Measurable c₂f := measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun b =>
    measurable_const.add ((measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_freeCoordForm s) e)) b)
  have hgoodE (η : FreeCoords s.free) (hb : ∀ b, coordNorm (η b) <
    (S.tower.stage (S.lastSeparated + d)).toStepSetup.ballRadius) (h : η ∈ E) : S.IsGoodConfig
    (S.lastSeparated + d) (n * Λ.stepParams.side) (s.field η) ∅ := ⟨Finset.disjoint_empty_left _, hE η hb h⟩
  have hv₁0 := S.localCurvature_nonneg (S.lastSeparated + d + 1) n V
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = S.scaleCoupling ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  have hh1 : 1 ≤ h := hh.symm ▸ Real.one_le_rpow hx1 (by norm_num)
  have hhh : h * h = S.scaleCoupling := by rw [hh, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx0.le]
  have hhi : S.scaleCoupling ^ (-(1 / 2) : ℝ) = h⁻¹ := by rw [Real.rpow_neg hx0.le, ← hh]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 + h * S.localCurvature (S.lastSeparated + d + 1) n V := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy.symm ▸ le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hh1) hv₁0)
  have hy0 : 0 ≤ y := zero_le_one.trans hy1
  have hV2 : (S.localCurvature (S.lastSeparated + d + 1) n V + S.scaleCoupling ^ (-(1 / 2) : ℝ)) ^ 2 =
      S.scaleCoupling⁻¹ * y ^ 2 := by
    rw [hhi, hy, ← hhh]; have hne0 : h ≠ 0 := (zero_lt_one.trans_le hh1).ne'
    field_simp; ring
  have hr0 : (0 : ℝ) ≤ S.range := zero_le_one.trans hr1
  have hxi0 : 0 ≤ S.scaleCoupling⁻¹ := by positivity
  obtain ⟨Dd, hDd⟩ : ∃ D : ℝ, D = Cd * (S.range : ℝ) ^ 4 * S.scaleCoupling⁻¹ * y ^ 2 := ⟨_, rfl⟩
  have hDd0 : 0 ≤ Dd := by rw [hDd]; positivity
  have hrd : (S.radius : ℝ) ≤ |Cs 0| * (S.range : ℝ) :=
    ((Hs S).2.1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0)
  -- Switch to the exponential tail a single range beyond the source.
  -- Inside this smaller ball, the square in the local estimate costs at most Cw * range².
  let near (p : OrientedPlaquette (n * Λ.stepParams.side)) :=
    1 + (TorusFields.supDist p.1.1 o : ℝ) ≤ (2 + |Cs 0|) * S.range
  have inside (p) (hp : near p) : TorusFields.supDist p.1.1 o + 1 ≤ S.rangeSq := by
    have h := hp.trans (mul_le_mul_of_nonneg_right
      (show 2 + |Cs 0| ≤ (S.range : ℝ) by linarith [abs_nonneg (Cs 0)]) hr0)
    rw [add_comm, ← sq, ← hmm] at h; exact_mod_cast h
  have hq8 : ((8 * Λ.k : ℕ) : ENNReal) = 8 * (Λ.k : ENNReal) := by push_cast; rfl
  have h1q : 1 ≤ 8 * Λ.k := Nat.mul_pos (by decide) (NeZero.pos Λ.k)
  have hω0 (p) : 0 ≤ S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side) p := (Real.exp_pos _).le
  have hDn : weightedCurvatureNorm μ (S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side))
      (8 * (Λ.k : ENNReal)) (fun η => E.indicator c₁f η - E.indicator c₂f η) ≤ ENNReal.ofReal Dd := by
    refine iSup_le fun p => ?_; by_cases hp : near p
    · have heq : (fun η => curlNorm (E.indicator c₁f η - E.indicator c₂f η) p.1) =
          E.indicator fun η => curlNorm (fun e b => c₃f η e b - c₂f η e b) p.1 := funext fun η => by
        by_cases hm : η ∈ E
        · simp only [Set.indicator_of_mem hm]
          exact curlNorm_cutoffCoords_sub Λ.stepParams (s.field η) o S.rangeSq hm2 (c₂f η) p.1 (inside p hp)
        · simp [Set.indicator_of_notMem hm, curlNorm, curl]
      rw [heq]
      have h1 := fii p (8 * Λ.k) h1q (inside p hp); rw [hq8] at h1
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul (hω0 p.1)]; refine ENNReal.ofReal_le_ofReal ?_
      have hw2 : S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side) p.1 *
          (1 + (TorusFields.supDist p.1.1 o : ℝ)) ^ 2 ≤ Cw * (S.range : ℝ) ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) (S.distanceWeight_le_one cond.table.rt_pos.le _ _ p.1)).trans
          (by rw [hCw, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hp 2)
      have hcq : Cf (8 * Λ.k) ≤ Cq := hCq.symm ▸ le_abs_self _
      have hwq := mul_le_mul_of_nonneg_right (mul_le_mul hcq hw2 (mul_nonneg (hω0 p.1) (sq_nonneg _)) hCq0)
        (mul_nonneg (sq_nonneg (S.range : ℝ)) (mul_nonneg hxi0 (sq_nonneg y)))
      have hextra : 0 ≤ (S.range : ℝ) ^ 4 * S.scaleCoupling⁻¹ * y ^ 2 := by positivity
      rw [hV2, hDd, hCd]; linarith only [hwq, hextra]
    · have hbound : ∀ᵐ η ∂μ, ‖curlNorm (E.indicator c₁f η - E.indicator c₂f η) p.1‖ ≤ K₁ := by
        filter_upwards [hballs] with η hb
        rw [Real.norm_of_nonneg (CurvatureMoments.curlNorm_nonneg _ _)]
        by_cases hm : η ∈ E
        · simp only [Set.indicator_of_mem hm]
          exact (CurvatureMoments.curlNorm_sub_le (c₁f η) (c₂f η) p.1).trans
            (add_le_add (hcurls _ _ (hgoodE η hb hm) p) (hc₂b η hb p))
        · simp [Set.indicator_of_notMem hm, curlNorm, curl, hK₁0]
      have hLp := eLpNorm_le_of_ae_bound (p := 8 * (Λ.k : ENNReal)) (((CurvatureMoments.curlNorm_measurable p.1).comp
          ((hc₁m.indicator hEm).sub (hc₂m.indicator hEm))).aestronglyMeasurable) hbound
      simp only [measure_univ, ENNReal.one_rpow, one_mul] at hLp; refine (mul_le_mul_right hLp _).trans ?_
      rw [← ENNReal.ofReal_mul (hω0 p.1)]; refine ENNReal.ofReal_le_ofReal ?_
      have hmax : (S.range : ℝ) / 2 ≤ max 0 ((TorusFields.supDist p.1.1 o : ℝ) - S.radius) :=
        le_trans (by unfold near at hp; linarith only [hr1, hrd, hp]) (le_max_right _ _)
      have htail := hfar _ hxfar (max 0 ((TorusFields.supDist p.1.1 o : ℝ) - S.radius)) (by linarith only [hrw, hmax])
      rw [Real.rpow_neg_one, mul_comm K₁] at htail; refine htail.trans ?_
      have hlarge : 1 ≤ Cd * (S.range : ℝ) ^ 4 * y ^ 2 := one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (hCd.symm ▸ le_add_of_nonneg_left (mul_nonneg hCq0 hCw0))
            (one_le_pow₀ hr1)) (one_le_pow₀ hy1)
      rw [hDd, mul_right_comm _ S.scaleCoupling⁻¹]; exact le_mul_of_one_le_left hxi0 hlarge
  have hxi : h * S.scaleCoupling⁻¹ = S.scaleCoupling ^ (-(1 / 2) : ℝ) := by
    rw [hhi, ← hhh, mul_inv, ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hh1).ne', one_mul]
  obtain ⟨Pb, hPb⟩ : ∃ P : ℝ, P = (S.range : ℝ) ^ (4 * B.card + 4) * S.scaleCoupling ^ (-(1 / 2) : ℝ) *
      y ^ (2 * B.card + 1) := ⟨_, rfl⟩
  have hPb0 : 0 ≤ Pb := by rw [hPb, ← hxi]; positivity
  have hB : B.card ≤ Λ.k := by simpa using Finset.card_le_univ B
  have hT : ∫⁻ η, ENNReal.ofReal |S.formProductMean d (n * Λ.stepParams.side) B (E.indicator c₁f η) -
      S.formProductMean d (n * Λ.stepParams.side) B (E.indicator c₂f η)| ∂μ ≤ ENNReal.ofReal (c₂ * Pb) := by
    by_cases hBe : B = ∅
    · simp [hBe, MomentPoint.formProductMean, MomentPoint.formProduct]
    · have hb1 : 1 ≤ B.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hBe)
      have n2 := fiii (8 * Λ.k) h1q; rw [hq8] at n2
      have hm3 := (hmeans d (n * Λ.stepParams.side) (by omega) hnL B _ μ (E.indicator c₁f) (E.indicator c₂f)
        (hc₁m.indicator hEm) (hc₂m.indicator hEm)).2.2
      have hCqy : Cf (8 * Λ.k) * (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) *
          S.localCurvature (S.lastSeparated + d + 1) n V) ≤ Cq * y := by
        rw [← hh, ← hy, hCq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hy0
      have hY : y ≤ 2 * S.scaleCoupling ^ ((1 : ℝ) / 4) := by
        have he : h * S.scaleCoupling ^ (-(1 / 4) : ℝ) = S.scaleCoupling ^ ((1 : ℝ) / 4) := by
          rw [hh, ← Real.rpow_add hx0]; norm_num
        rw [hy]
        linarith [mul_le_mul_of_nonneg_left hgood.curvature_le (zero_le_one.trans hh1),
          Real.one_le_rpow hx1 (by norm_num : 0 ≤ (1 : ℝ) / 4)]
      have hScaled : h * Dd ≤ 32 * Cd * y := by
        have hr := range_pow_times_power_le hx1 hr0 (TorusLumps.clusterRange_le_two_mul_rpow_hundredth hx1)
          4 (1/4) (1/2) (by norm_num)
        have hsmall : (S.range : ℝ) ^ 4 * y ≤ 32 * h := by
          rw [hh]; linarith only [hr, mul_le_mul_of_nonneg_left hY (pow_nonneg hr0 4)]
        calc h * Dd = Cd * y * (h * S.scaleCoupling⁻¹) * ((S.range : ℝ) ^ 4 * y) := by rw [hDd]; ring
          _ ≤ Cd * y * (h * S.scaleCoupling⁻¹) * (32 * h) := mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = _ := by
            rw [hxi, hhi]
            field_simp [(zero_lt_one.trans_le hh1).ne'] <;> ring
      let W := weightedCurvatureNorm μ (S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side))
        (8 * (Λ.k : ENNReal))
      have hTriangle := CurvatureMoments.curvNorm_add_le μ
        (S.distanceWeight (S.lastSeparated + d) (n * Λ.stepParams.side))
        (q := 8 * (Λ.k : ENNReal)) (by rw [← hq8]; exact_mod_cast h1q)
        ((hc₁m.indicator hEm).sub (hc₂m.indicator hEm)) (hc₂m.indicator hEm)
      rw [show (fun η e b => (E.indicator c₁f - E.indicator c₂f) η e b + E.indicator c₂f η e b) =
        E.indicator c₁f by funext η e b; exact sub_add_cancel _ _] at hTriangle
      have hYb : 1 + ENNReal.ofReal (S.scaleCoupling ^ ((1 : ℝ) / 2)) *
          (W (E.indicator c₁f) + W (E.indicator c₂f)) ≤ ENNReal.ofReal (Cy * y) := by
        have ha := n2.trans (ENNReal.ofReal_le_ofReal hCqy)
        have hd := ENNReal.ofReal_le_ofReal hScaled; rw [ENNReal.ofReal_mul' hDd0, hh] at hd
        have h1 := ENNReal.ofReal_le_ofReal hy1; rw [ENNReal.ofReal_one] at h1
        refine (add_le_add h1 (mul_le_mul' le_rfl
          (add_le_add (hTriangle.trans (add_le_add hDn le_rfl)) le_rfl))).trans ?_
        rw [mul_add, mul_add]; refine (add_le_add le_rfl (add_le_add (add_le_add hd ha) ha)).trans_eq ?_
        have htotal : Cy * y = y + ((32 * Cd * y + Cq * y) + Cq * y) := by rw [hCy]; ring
        rw [htotal, ENNReal.ofReal_add hy0 (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      have ha0 : Ca 0 * (S.range : ℝ) ^ (4 * B.card) * S.scaleCoupling ^ ((1 : ℝ) / 2) ≤
          |Ca 0| * (S.range : ℝ) ^ (4 * B.card) * h := by
        rw [← hh]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (zero_le_one.trans hh1)
      refine hm3.trans ((mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ha0) hDn)
        (pow_le_pow_left' hYb _)).trans ?_)
      have hh0 : 0 ≤ h := zero_le_one.trans hh1
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [hDd, hc₂, hPb, ← hxi]
      exact difference_bound Cd Cy |Ca 0| S.scaleCoupling h (S.range : ℝ) y B.card Λ.k hb1 hB (abs_nonneg _)
        hCd0 hCy1 hr1 hy1 hx0 hh0
  obtain ⟨r₄, hr₄⟩ : ∃ r : ℝ, r = (S.range : ℝ) ^ (4 * B.card) := ⟨_, rfl⟩
  have hr₄0 : 0 ≤ r₄ := by rw [hr₄]; positivity
  have hr₄P : r₄ * S.scaleCoupling⁻¹ ≤ Pb := by
    have hxx : S.scaleCoupling⁻¹ ≤ S.scaleCoupling ^ (-(1 / 2) : ℝ) := hxi ▸ le_mul_of_one_le_left hxi0 hh1
    rw [hr₄, hPb]
    refine (mul_le_mul (pow_le_pow_right₀ hr1 (show 4 * B.card ≤ 4 * B.card + 4 by omega)) hxx
      hxi0 (by positivity)).trans ?_
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy1)
  -- A common polynomial envelope lets both exceptional sets use the same tail order.
  let M := c₁ * r₄ * S.scaleCoupling ^ (2 * Λ.k)
  have hM : 0 ≤ M := by unfold M; positivity
  have hmain : |Ca 0| * (S.range : ℝ) ^ (4 * B.card) *
      (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * 120) ^ (2 * B.card) ≤ M := by
    have hs : S.scaleCoupling ^ ((1 : ℝ) / 2) ≤ S.scaleCoupling := Real.rpow_le_self_of_one_le hx1 (by norm_num)
    have hg : 1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * 120 ≤ 121 * S.scaleCoupling := by linarith
    refine (mul_le_mul le_rfl ((pow_le_pow_left₀ (by positivity) hg (2 * B.card)).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 121 * S.scaleCoupling) (Nat.mul_le_mul_left 2 hB)))
      (by positivity) (by positivity)).trans_eq ?_
    unfold M; rw [hc₁, hr₄, mul_pow]; ring
  have hbd' (W Yt) := (hbd W Yt).trans hmain
  have hgb (η : FreeCoords s.free)
      (hb : ∀ b, coordNorm (η b) < (S.tower.stage (S.lastSeparated + d)).toStepSetup.ballRadius) :
      |S.formProductMean d (n * Λ.stepParams.side) B (c₂f η)| ≤ M :=
    (hsz _ fun p => (hc₂b η hb p).trans (by norm_num)).trans hmain
  have t1 := Hg S hxg d n hd hn V Y ω hgood himg (fun W Yt => S.cutoffMean d (n * Λ.stepParams.side) B W Yt) M ⟨hbd', hms, hgg, hlc⟩
  have hrare : M * (S.scaleCoupling ^ N)⁻¹ ≤ c₁ * Pb := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hr₄P hc₁0); unfold M N; rw [pow_succ]
    exact le_of_eq (by field_simp <;> ring)
  have ht := htail _ hxtail (S.scaleCoupling ^ ((1 : ℝ) / 200)) (by linarith only)
  rw [one_mul, one_mul, Real.rpow_neg hx0.le, Real.rpow_natCast] at ht
  let eE := |Cf N| * (S.scaleCoupling ^ N)⁻¹
  have heE0 : 0 ≤ eE := by unfold eE; positivity
  have hEc : μ Eᶜ ≤ ENNReal.ofReal eE := by
    refine (fi N).trans (ENNReal.ofReal_le_ofReal ?_); rw [Real.rpow_neg hx0.le, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hcomp := abs_integral_sub_le_of_near μ E hEm (fun η => S.cutoffMean d (n * Λ.stepParams.side) B (s.field η) ∅)
    (fun η => S.formProductMean d (n * Λ.stepParams.side) B (c₂f η))
    (fun η => |S.formProductMean d (n * Λ.stepParams.side) B (E.indicator c₁f η) -
      S.formProductMean d (n * Λ.stepParams.side) B (E.indicator c₂f η)|)
    ((hms ∅).comp (ClusterExpansionOfAStep.ChartSetting.measurable_field s)) (hpc.measurable.comp hc₂m) M (c₂ * Pb) eE
    (fun η => hbd' _ _) (by filter_upwards [hballs] with η hb using hgb η hb) hM
    (by
      filter_upwards [hballs] with η hb hm
      simp only [MomentPoint.cutoffMean, if_pos (hgoodE η hb hm), Set.indicator_of_mem hm]
      exact le_rfl)
    hT (mul_nonneg hc₂0 hPb0) hEc heE0
  rw [hmeanEq] at t1 t3
  have hT4 : Cv 0 * (S.range : ℝ) ^ (4 * B.card + 1) * S.scaleCoupling ^ (-(1 / 2) : ℝ) *
      (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * S.localCurvature (S.lastSeparated + d + 1) n V) ^ (2 * B.card) ≤
      |Cv 0| * Pb := by
    rw [← hh, ← hy, hPb, ← hxi]; have hh0 : 0 ≤ h := zero_le_one.trans hh1
    rw [← mul_assoc |Cv 0|, ← mul_assoc |Cv 0|]
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hr1 (by omega)) (by positivity) (abs_nonneg _))
      (by positivity)) (pow_le_pow_right₀ hy1 (by omega)) (by positivity) (by positivity)
  have join {a b c u v : ℝ} (hab : |a - b| ≤ u) (hbc : |b - c| ≤ v) : |a - c| ≤ u + v :=
    (abs_sub_le a b c).trans (add_le_add hab hbc)
  refine (join (t1.trans (mul_le_mul_of_nonneg_left ht hM)) (join hcomp (t3.trans hT4))).trans ?_
  refine le_trans (b := (c₁ * (1 + 2 * |Cf N|) + c₂ + |Cv 0|) * Pb) ?_ ?_
  · unfold eE; linarith only [hrare, mul_le_mul_of_nonneg_right hrare (abs_nonneg (Cf N))]
  · rw [hPb, hy, hh]; exact le_of_eq (by ring)
end YangMills.Construction.MomentLaw

namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory TorusFields WeightedResponses LevelTestFunctions
theorem supportFormCurvatureKernel_proof
    (hK : classicalFormsAnnihilateClosedStatement) (hT : classicalFormsApproxStatement)
    (hS : farLevelSupportSitesStatement) : supportFormCurvatureKernelStatement := by
  have hKernels := classicalSiteKernels hK hT weightsSitesBelowScaleStatement_holds
  unfold ForAllPoints at hKernels
  unfold farLevelSupportSitesStatement ForAllPoints at hS
  unfold supportFormCurvatureKernelStatement ForAllPoints
  refine (ForAllParameters.inter hKernels hS).mono_on ?_
  rintro Λ cond ⟨⟨CF, _, _, _, _, fF⟩, ⟨CS, _, _, _, _, fS⟩⟩
  have hr : 0 < Λ.stepParams.weightRate := div_pos cond.table.rt_pos (by positivity)
  refine ⟨fun _ => |CS 0| * |CF 0|, 1, Λ.floor, one_pos, le_rfl, fun S i => ?_⟩
  have hω (p) : 0 < S.distanceWeight S.lastSeparated (S.levelSide S.lastSeparated) p := Real.exp_pos _
  have hc : 0 ≤ Λ.stepParams.weightRate / 8 := by positivity [hr.le]
  have hinv (y) (hy : y ∈ S.supportAt S.lastSeparated (S.levelSide S.lastSeparated) i) (p : TorusPlaquette
    (S.levelSide S.lastSeparated)) : (S.distanceWeight S.lastSeparated (S.levelSide S.lastSeparated) p)⁻¹ ≤
    Real.exp (Λ.stepParams.weightRate / 8 * (TorusFields.supDist p.1 y : ℝ)) := by
    rw [MomentPoint.distanceWeight, ← Real.exp_neg, neg_neg]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le (Nat.cast_nonneg _) ?_) hc)
    rw [sub_le_iff_le_add]
    exact_mod_cast (supDist_triangle p.1 y (S.originSite S.lastSeparated (S.levelSide S.lastSeparated))).trans
      (Nat.add_le_add_left (((fS S).2.2 i) y hy) _)
  -- Bound each site's form before summing. There is no need to construct
  -- a second kernel on the whole support.
  intro Ω _ μ X X' q hq1 hX hX'; let A := S.supportAt S.lastSeparated (S.levelSide S.lastSeparated) i
  let Q := classicalQuadratic S.tower S.resp S.lastSeparated (S.levelSide S.lastSeparated) (S.weight i _)
  let W := weightedCurvatureNorm μ (S.distanceWeight S.lastSeparated (S.levelSide S.lastSeparated)) (2 * q)
  have hsum : (fun w => colourEval (S.supportForm S.lastSeparated (S.levelSide S.lastSeparated) i)
      (X w) (X' w)) = ∑ y ∈ A, fun w => colourEval (Q y) (X w) (X' w) := funext fun w => by
    rw [Finset.sum_apply]; exact colourEval_sum A Q (X w) (X' w)
  rw [hsum]; refine (eLpNorm_sum_le hq1).trans ?_
  calc _ ≤ ∑ _y ∈ A, ENNReal.ofReal |CF 0| * W X * W X' := by
          refine Finset.sum_le_sum fun y hy => ?_
          obtain ⟨κ, hkid, hkb⟩ := fF S S.lastSeparated S.lastSeparated_le_scaleLevel _ rfl i y
          refine eLpNorm_colourEval_le_of_kernel (Q y) κ _ hω |CF 0| hkid ?_ μ X X' hq1 hX hX'
          refine le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ => ?_) hkb
          rw [mul_add, Real.exp_add, ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hinv y hy p) (abs_nonneg _)) (hinv y hy p')
            (inv_nonneg.2 (hω p').le) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
      have hb := ((fS S).1 i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      exact (mul_le_mul_of_nonneg_right hb (abs_nonneg (CF 0))).trans_eq (by ring)
end YangMills.Construction.MomentLaw
