import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import YangMills.Expansion.Bounds.LawOfACutIsAProbabilityProof
import YangMills.Expansion.Bounds.MeanAlongAFieldInALawProof
import YangMills.Polymers.Frames.CompatibleLocalFamiliesGlue
import YangMills.Polymers.Bounds.RimMomentsOfALaw
open MeasureTheory
open scoped ContDiff
namespace YangMills.Construction.Estimates
open YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.BondIntegration YangMills.Construction.ConvexObservables
variable {ρ : ℝ} {p : ℝ → ℝ}
theorem contDiffOn_iteratedDeriv_cutoff (hp : IsCutoff ρ p) (j : ℕ) :
    ContDiffOn ℝ ∞ (iteratedDeriv j p) (Set.Ioo 0 ρ) := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact (hp.smooth.mono Set.Ioo_subset_Ico_self).of_le (by exact_mod_cast le_rfl)
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using! ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 ih).2
private theorem iteratedDeriv_cutoff_eq_zero_of_lt (hp : IsCutoff ρ p) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 5 * ρ / 8) (j : ℕ) : iteratedDeriv j p u = 0 := by
  have hev : p =ᶠ[nhds u] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hu0 hu1] with v hv using hp.vanish_small v hv.1.le hv.2.le
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const, ite_self]
private theorem deriv_cutoff_nonneg (hp : IsCutoff ρ p) (hρ : 0 < ρ) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < ρ) : 0 ≤ deriv p u := by
  have hm : MonotoneOn p (Set.Ioo 0 ρ) := fun _ ha _ hb hab => cutoff_mono hρ hp ha.1.le hab hb.2
  simpa only [← derivWithin_of_mem_nhds (Ioo_mem_nhds hu0 hu1)] using! hm.derivWithin_nonneg
private theorem exists_bound_iteratedDeriv_cutoff_le (hρ : 0 < ρ) (hp : IsCutoff ρ p) {u₁ : ℝ} (h1 : u₁ < ρ)
    (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, 0 < u → u ≤ u₁ → |iteratedDeriv j p u| ≤ C := by
  have hsub : Set.Icc (5 * ρ / 8) u₁ ⊆ Set.Ioo 0 ρ := fun _ hv =>
    ⟨lt_of_lt_of_le (by positivity) hv.1, hv.2.trans_lt h1⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiffOn_iteratedDeriv_cutoff hp j).continuousOn.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun u h0 hu1 => ?_⟩
  rcases lt_or_ge u (5 * ρ / 8) with hu | hu
  · rw [iteratedDeriv_cutoff_eq_zero_of_lt hp h0 hu j, abs_zero]; exact le_max_right _ _
  · exact (hC u ⟨hu, hu1⟩).trans (le_max_left _ _)
theorem cutoffDerivBoundsStatement_holds : cutoffDerivBoundsStatement := fun ρ p hρ hp => by
  obtain ⟨r, A, -, -, hrρ, hp', hedge, -⟩ := QuaternionCutoff.cutoff_eq_near_edge ρ p hρ hp
  refine ⟨fun _ => deriv_cutoff_nonneg hp hρ, fun u h h' j _ => iteratedDeriv_cutoff_eq_zero_of_lt hp h h' j, ?_⟩
  have hnear (j : ℕ) (hj : 1 ≤ j) : ∃ (B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ u, r < u → u < ρ →
        |iteratedDeriv j p u| ≤ B * (1 + (ρ - u)⁻¹) ^ k := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero =>
      refine ⟨|A| + 1, 3, by positivity, fun u hu hlt => ?_⟩
      rw [zero_add, iteratedDeriv_one, hp' u hu hlt, ← inv_pow]
      have hi : 0 ≤ (ρ - u)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hlt.le)
      refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 3 : ℝ) * (ρ - u)⁻¹ ^ 3)]
      have h₁ : 1 ≤ (1 + (ρ - u)⁻¹) ^ 3 := one_le_pow₀ (by linarith)
      have h₂ : (ρ - u)⁻¹ ^ 3 ≤ (1 + (ρ - u)⁻¹) ^ 3 := pow_le_pow_left₀ hi (by linarith) _
      rw [add_mul, one_mul]; linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg A), h₂, pow_nonneg hi 3]
    | succ i =>
      let c : ℝ := ∏ j ∈ Finset.range i, (((-4 : ℤ) : ℝ) - j)
      refine ⟨|c|, i + 4, abs_nonneg _, fun u hu hlt => ?_⟩
      have he : deriv (deriv p) =ᶠ[nhds u] fun v => (ρ - v) ^ (-4 : ℤ) := by
        filter_upwards [Ioo_mem_nhds hu hlt] with v hv
        simpa only [zpow_neg, zpow_ofNat] using hedge v hv.1 hv.2
      have hi : 0 ≤ (ρ - u)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hlt.le)
      rw [iteratedDeriv_succ', iteratedDeriv_succ', he.iteratedDeriv_eq,
        iteratedDeriv_comp_const_sub i (fun z : ℝ => z ^ (-4 : ℤ)) ρ]
      dsimp only
      rw [smul_eq_mul, iteratedDeriv_eq_iterate, iter_deriv_zpow,
        show (-4 : ℤ) - i = -((i + 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_of_nonneg (pow_nonneg hi _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi (by linarith) _) (abs_nonneg c)
  intro j hj; obtain ⟨B, k, hB, h⟩ := hnear j hj
  obtain ⟨D, hD, hD'⟩ := exists_bound_iteratedDeriv_cutoff_le hρ hp hrρ j
  refine ⟨max B D, k, le_max_of_le_left hB, fun u hu hlt => ?_⟩
  have hy : 0 ≤ (ρ - u)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hlt.le)
  by_cases hb : u ≤ r
  · exact (hD' u hu hb).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right (le_max_of_le_left hB) (one_le_pow₀ (by linarith))))
  · exact (h u (lt_of_not_ge hb) hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
private noncomputable def inwardScale (ε x : ℝ) : ℝ := 1 - ε / x

private theorem inwardScale_mem {ε x : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hx : 1 ≤ x) :
    7 / 8 ≤ inwardScale ε x ∧ inwardScale ε x ≤ 1 := by
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h : ε / x ≤ 1 / 8 := (div_le_iff₀ hx₀).2 (by linarith); unfold inwardScale
  constructor <;> linarith [div_nonneg hε.le hx₀.le]

private theorem cutoff_transport_bound (hρ : 0 < ρ) (hp : IsCutoff ρ p) {j q : ℕ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hbound : ∀ u, 0 < u → u < ρ → |iteratedDeriv j p u| ≤ C * (1 + (ρ - u)⁻¹) ^ k) :
    ∃ ε B : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 0 ≤ B ∧ ∀ x u : ℝ, 1 ≤ x → 5 * ρ / 8 ≤ u → u < ρ →
        |iteratedDeriv j p u| ^ q * Real.exp (p (inwardScale ε x * u) - p u) ≤ B * x ^ (k * q) := by
  obtain ⟨r, A, a, -, hrρ, -, -, hr⟩ := QuaternionCutoff.cutoff_eq_near_edge ρ p hρ hp
  let D := max (1 + (ρ - r)⁻¹) (3 + |A| * ρ + |a|)
  let m := k * q; let B := C ^ q * 6 ^ m * Real.exp (D / 8)
  refine ⟨1 / 8, B * ((m.factorial : ℝ) / (1 / 8) ^ m), by norm_num, le_rfl, by unfold B; positivity, ?_⟩
  intro x u hx hu hlt; have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hu₀ : 0 < u := by linarith
  have hp₀ := hp.nonneg_of_lt hu₀.le hlt; have hD : 0 ≤ D := le_max_of_le_right (by positivity)
  -- The inverse distance to the rim is controlled by the barrier height.
  have hdist : 1 + (ρ - u)⁻¹ ≤ 6 * (D + p u) := by
    by_cases h : u ≤ r
    · have ht := (inv_le_inv₀ (sub_pos.mpr hlt) (sub_pos.mpr hrρ)).mpr (sub_le_sub_left h ρ)
      linarith only [ht, show 1 + (ρ - r)⁻¹ ≤ D from le_max_left _ _, hD, hp₀]
    rw [hr u (lt_of_not_ge h) hlt, ← inv_pow]
    have ha : -( |A| * ρ) ≤ A * u := by
      rw [← neg_mul]
      exact (mul_le_mul_of_nonpos_left hlt.le (neg_nonpos.mpr (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (neg_abs_le A) hu₀.le)
    nlinarith only [ha, neg_abs_le a, show 3 + |A| * ρ + |a| ≤ D from le_max_right _ _, sq_nonneg ((ρ - u)⁻¹ - 1 / 2)]
  -- Convexity buys a fixed exponential in the rescaled barrier height.
  let t := (D + p u) / x
  have ht : 0 ≤ t := by unfold t; positivity
  have hd : 1 + (ρ - u)⁻¹ ≤ 6 * t * x := by rwa [mul_assoc, show t * x = D + p u from div_mul_cancel₀ _ hx₀.ne']
  have he : Real.exp (p (inwardScale (1 / 8) x * u) - p u) ≤ Real.exp (D / 8) * Real.exp (-(1 / 8 * t)) := by
    let s := inwardScale (1 / 8) x
    obtain ⟨hs, hs'⟩ := inwardScale_mem (by norm_num : (0 : ℝ) < 1 / 8) le_rfl hx
    have hc := hp.convex.2 (show u ∈ Set.Ico (0 : ℝ) ρ from ⟨hu₀.le, hlt⟩) ⟨le_rfl, hρ⟩
      (by linarith : 0 ≤ s) (sub_nonneg.mpr hs') (by unfold s; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hp.vanish_small 0 le_rfl (by positivity)] at hc
    rw [← Real.exp_add, Real.exp_le_exp]
    refine (sub_le_sub_right hc _).trans ?_; unfold s inwardScale t
    field_simp; nlinarith only [mul_le_mul_of_nonneg_left hx hD]
  have htail := ExponentialPowerBounds.pow_mul_exp_neg_le m (by norm_num : (0 : ℝ) < 1 / 8) ht
  have hraw : |iteratedDeriv j p u| ^ q ≤ C ^ q * (6 * t * x) ^ m := by
    have h := (hbound u hu₀ hlt).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd k) hC)
    simpa only [m, mul_pow, pow_mul] using pow_le_pow_left₀ (abs_nonneg _) h q
  refine (mul_le_mul hraw he (by positivity) (by positivity)).trans ?_
  calc _ = B * (t ^ m * Real.exp (-(1 / 8 * t))) * x ^ m := by unfold B; rw [mul_pow, mul_pow]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail (by unfold B; positivity)) (by positivity)
private noncomputable def contractBond {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) (s : ℝ) :
    BondField ι →ₗ[ℝ] BondField ι :=
  LinearMap.pi fun c => ((if c = b then s else 1) • (LinearMap.id : BondVector →ₗ[ℝ] BondVector)).comp (LinearMap.proj c)

private theorem contractBond_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ι) (s : ℝ) (η : BondField ι) (c : ι) : contractBond b s η c = (if c = b then s else 1) • η c := rfl

private theorem contractBond_integral {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ι) {s : ℝ} (hs : 0 < s) {f : BondField ι → ℝ} (hf : Integrable f) :
    Integrable (fun η => f (contractBond b s η)) ∧ (∫ η, f (contractBond b s η)) = (s ^ 3)⁻¹ * ∫ η, f η := by
  have hdet : LinearMap.det (contractBond b s) = s ^ 3 := by
    rw [contractBond, LinearMap.det_pi, Fintype.prod_eq_single b]
    · simp [BondVector]
    · intro c hc; simp [hc]
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (BondField ι))
    (show LinearMap.det (contractBond b s) ≠ 0 by rw [hdet]; positivity)
  rw [hdet, abs_of_nonneg (by positivity : 0 ≤ (s ^ 3)⁻¹)] at hm
  have hmap : Integrable f (Measure.map (contractBond b s) volume) := hm.symm ▸ hf.smul_measure ENNReal.ofReal_ne_top
  have hmeas := (contractBond (ι := ι) b s).continuous_of_finiteDimensional.measurable
  refine ⟨hmap.comp_measurable hmeas, ?_⟩
  rw [← integral_map hmeas.aemeasurable hmap.aestronglyMeasurable, hm, integral_smul_measure]
  simp [smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ (s ^ 3)⁻¹)]

private theorem potential_contract_le {ι : Type} [Fintype ι] [DecidableEq ι] {Ψ : BondField ι → ℝ}
    {C x s : ℝ} (hΨ : ContDiff ℝ 3 Ψ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : ι) {η : BondField ι} (hη : ∀ c, ‖η c‖ < ρ)
    (hsl : ∀ ζ, (∀ c, ‖ζ c‖ < ρ) → ∀ e, |bondPartialDeriv Ψ b ζ e| ≤ C * x * ‖e‖) :
    Ψ (contractBond b s η) - Ψ η ≤ C * x * ((1 - s) * ‖η b‖) := by
  let e := (s - 1) • η b
  have he : contractBond b s η - η = bondVariation b e := funext fun c => by
    by_cases hc : c = b
    · subst c; simp [contractBond_apply, bondVariation, e, sub_smul]
    · simp [contractBond_apply, hc, bondVariation]
  refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
  refine IteratedDerivative.norm_sub_le_of_fderiv_apply_le Ψ η _
    (fun _ _ => hΨ.differentiable (by norm_num) _) fun t ht => ?_
  rw [he, Real.norm_eq_abs]
  have hm (c) : ‖(η + t • bondVariation b e) c‖ < ρ := by
    rw [add_smul_bondVariation_apply]; by_cases hc : c = b
    · subst c
      have ht' : 1 + t * (s - 1) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> nlinarith [ht.1, ht.2]
      have h := IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht' (η b)
      rw [add_smul, one_smul, mul_smul] at h; rw [if_pos rfl]; exact h.trans_lt (hη b)
    · simpa [hc] using hη c
  simpa only [bondPartialDeriv, e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs1), neg_sub]
    using (hsl _ hm e)

theorem one_add_pow_le_two_pow_mul {S : ℝ} (hS : 0 ≤ S) (m : ℕ) : (1 + S) ^ m ≤ 2 ^ m * (1 + S ^ m) := by
  simpa using FinitePowerEstimates.add_pow_le_two_pow_mul 1 S zero_le_one hS m
private theorem ae_bond_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι) : ∀ᵐ η : BondField ι, η b ≠ 0 :=
  Measure.ae_eval_ne (fun _ : ι => (volume : Measure BondVector)) b 0
theorem cutoffDerivMomentsStatement_holds (hC : cutoffDerivBoundsStatement)
    (hL : normalizedBallLawIsProbabilityStatement) (hR : CutoffFactorIsRadialCutoff)
    (hMom : GaussianMomentBound) : cutoffDerivMomentsStatement := by
  classical
  intro ρ p lam C W hρ hp hlam hC₀ hW₀ j q N hj hq
  obtain ⟨-, hflat, hder⟩ := hC ρ p hρ hp; obtain ⟨C₁, k, hC₁, hb⟩ := hder j hj
  obtain ⟨ε, B, hε, hε₁, hB, htransport⟩ := cutoff_transport_bound (q := q) hρ hp hC₁ hb
  let m := k * q; let n := m + N
  let Pn : ℝ := ∏ i ∈ Finset.range n, (4 * (i : ℝ) + 8 * W)
  let A := (2 / ρ) ^ (2 * n) * (Pn / (lam / 4) ^ n); let B₀ := B * Real.exp (C * ρ)
  refine ⟨8 * B₀ * A, by positivity, ?_⟩
  intro ι _ _ x κ d Ψ K hx hκ hdist hcv hWs hs0 hsl b; have hx₀ : 0 < x := by linarith
  let s := inwardScale ε x; let φ := contractBond (ι := ι) b s
  obtain ⟨hs₀, hs₁⟩ := inwardScale_mem hε hε₁ hx; have hs : 0 < s := by linarith
  obtain ⟨-, -, -, -, hmeas, hdnn, -, hZ, -⟩ := hL ι ρ p Ψ hρ hp hcv.smooth.continuous
  set D := ballDensity (cutoffFactor ρ p) Ψ with hD
  let β (η : BondField ι) := (2 / ρ) ^ (2 * n) * ‖η b‖ ^ (2 * n)
  let F (η : BondField ι) := β η * D η; have hF (η) : 0 ≤ F η := mul_nonneg (by positivity) (hdnn η)
  have hβ : Continuous β := continuous_const.mul ((continuous_apply b).norm.pow _)
  have hDcont : Continuous D := ConvexMeasures.LocalCovariance.continuous_ballDensity
    (hR ρ p hρ hp) hcv.smooth.continuous
  have hfi : Integrable F := (hβ.mul hDcont).integrable_of_hasCompactSupport
    (ConvexMeasures.LocalCovariance.hasCompactSupport_ballDensity hρ Ψ).mul_left
  obtain ⟨hfφ, hchange⟩ := contractBond_integral b hs hfi
  have hsI : (s ^ 3)⁻¹ ≤ 8 := by
    rw [← inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hs.le) ((inv_le_iff_one_le_mul₀ hs).2 (by linarith)) _
  let g (η : BondField ι) := |iteratedDeriv j p ‖η b‖| ^ q * D η
  have hg (η) : 0 ≤ g η := mul_nonneg (by positivity) (hdnn η)
  have hoff (η) (hη : ¬ ∀ c, ‖η c‖ < ρ) : D η = 0 := CutoffExpectation.density_eq_zero_off hη
  have hleft (η : BondField ι) : D η = cutoffFactor ρ p ‖η b‖ *
      (∏ c ∈ Finset.univ.erase b, cutoffFactor ρ p ‖η c‖) * Real.exp (-Ψ η) := by
    unfold D ballDensity radialWeightProd; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
  have hpt : ∀ᵐ η ∂volume, g η ≤ B₀ * x ^ m * F (φ η) := by
    filter_upwards [ae_bond_ne_zero b] with η hηb
    by_cases hη : ∀ c, ‖η c‖ < ρ
    · by_cases hu : ‖η b‖ < 5 * ρ / 8
      · dsimp only [g]; rw [hflat _ (norm_pos_iff.mpr hηb) hu j hj, abs_zero, zero_pow (by omega), zero_mul]
        exact mul_nonneg (by positivity) (hF _)
      · have hlu : 5 * ρ / 8 ≤ ‖η b‖ := le_of_not_gt hu
        have hφb : ‖φ η b‖ = s * ‖η b‖ := by
          change ‖contractBond b s η b‖ = _
          rw [contractBond_apply, if_pos rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        have hφbρ : ‖φ η b‖ < ρ := hφb.symm ▸ (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans_lt (hη b)
        have hβ : 1 ≤ β (φ η) := by
          have hprod := mul_le_mul hs₀ hlu (by linarith : 0 ≤ 5 * ρ / 8) (by linarith : 0 ≤ s)
          have hbase : 1 ≤ 2 / ρ * ‖φ η b‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
          simpa only [β, mul_pow] using (one_le_pow₀ hbase : 1 ≤ (2 / ρ * ‖φ η b‖) ^ (2 * n))
        have hΨ : Ψ (φ η) - Ψ η ≤ C * ρ := by
          have h := potential_contract_le hcv.smooth hs.le hs₁ b hη (fun ζ hζ e => hsl ζ hζ b e)
          have hxε : x * (1 - s) = ε := by dsimp [s, inwardScale]; field_simp [hx₀.ne']; ring
          have hbound : ε * ‖η b‖ ≤ ρ :=
            (mul_le_mul_of_nonneg_left (hη b).le hε.le).trans (mul_le_of_le_one_left hρ.le (by linarith))
          rw [mul_assoc, ← mul_assoc x, hxε] at h; exact h.trans (mul_le_mul_of_nonneg_left hbound hC₀)
        have hshift : |iteratedDeriv j p ‖η b‖| ^ q * Real.exp (p ‖φ η b‖ - p ‖η b‖) ≤ B * x ^ m := by
          simpa only [hφb] using! htransport x ‖η b‖ hx hlu (hη b)
        have hprod : (∏ c ∈ Finset.univ.erase b, cutoffFactor ρ p ‖φ η c‖) =
            ∏ c ∈ Finset.univ.erase b, cutoffFactor ρ p ‖η c‖ := Finset.prod_congr rfl fun c hc => by
          change cutoffFactor ρ p ‖contractBond b s η c‖ = _
          rw [contractBond_apply, if_neg (Finset.ne_of_mem_erase hc), one_smul]
        have shift (a b : ℝ) : Real.exp (a - b) * Real.exp (-a) = Real.exp (-b) := by
          rw [← Real.exp_add, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add]
        calc
          g η = (|iteratedDeriv j p ‖η b‖| ^ q * Real.exp (p ‖φ η b‖ - p ‖η b‖)) *
              Real.exp (Ψ (φ η) - Ψ η) * D (φ η) := by
            dsimp only [g]; rw [hleft η, hleft (φ η), hprod]
            simp only [cutoffFactor, if_pos (hη b), if_pos hφbρ]
            rw [← shift (p ‖φ η b‖) (p ‖η b‖), ← shift (Ψ (φ η)) (Ψ η)]; ring
          _ ≤ (B * x ^ m * Real.exp (C * ρ)) * D (φ η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hshift (Real.exp_le_exp.mpr hΨ) (by positivity) (by positivity)) (hdnn _)
          _ ≤ B₀ * x ^ m * F (φ η) := by
            rw [show B * x ^ m * Real.exp (C * ρ) = B₀ * x ^ m by dsimp [B₀]; ring]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hdnn _) hβ) (by positivity)
    · dsimp only [g]; rw [hoff η hη, mul_zero]; exact mul_nonneg (by positivity) (hF _)
  let g₀ (u : ℝ) := |iteratedDeriv j p u| ^ q
  have hco : ContinuousOn g₀ (Set.Ioo 0 ρ) := ((Estimates.contDiffOn_iteratedDeriv_cutoff hp j).continuousOn.abs).pow q
  have hmg : AEStronglyMeasurable g volume := by
    have hpiece := hco.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const measurableSet_Ioo
    refine (((hpiece.comp (continuous_apply b).norm.measurable).mul hmeas).aestronglyMeasurable (μ := volume)).congr ?_
    filter_upwards [ae_bond_ne_zero b] with η hηb
    by_cases hη : ∀ c, ‖η c‖ < ρ
    · simp [g, g₀, (⟨norm_pos_iff.mpr hηb, hη b⟩ : ‖η b‖ ∈ Set.Ioo 0 ρ)]
    · simp [g, hoff η hη]
  have hdom : Integrable (fun η => B₀ * x ^ m * F (φ η)) := hfφ.const_mul _
  have hgi : Integrable g := hdom.mono' hmg (hpt.mono fun η h => by simpa [Real.norm_eq_abs, abs_of_nonneg (hg η)] using h)
  have hle := integral_mono_ae hgi hdom hpt; rw [integral_const_mul, hchange] at hle
  have hU := hMom ι ρ (x * lam / 4) κ W d Ψ K _ hρ (by positivity) hκ (hR ρ p hρ hp) hdist hcv hWs hs0 n b
  have hdensr : ballDensity (fun u => cutoffFactor ρ p (max u 0)) Ψ = D := funext fun η => by
    simp [hD, ballDensity, radialWeightProd, norm_nonneg]
  unfold ballExpectation at hU; rw [hdensr, div_le_iff₀ hZ] at hU
  have hβbound : (∫ η, F η) ≤ A * (x ^ n)⁻¹ * ∫ η, D η := by
    calc
      _ = (2 / ρ) ^ (2 * n) * ∫ η : BondField ι, ‖η b‖ ^ (2 * n) * D η := by
        simp only [F, β, mul_assoc, integral_const_mul]
      _ ≤ (2 / ρ) ^ (2 * n) * (Pn / (x * lam / 4) ^ n * ∫ η, D η) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by rw [show x * lam / 4 = x * (lam / 4) by ring, mul_pow]; dsimp [A]; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  refine ⟨hgi, ?_⟩; unfold ballExpectation; rw [div_le_iff₀ hZ]
  have hFI : 0 ≤ ∫ η, F η := integral_nonneg hF
  calc
    _ ≤ B₀ * x ^ m * ((s ^ 3)⁻¹ * ∫ η, F η) := hle
    _ ≤ B₀ * x ^ m * (8 * ∫ η, F η) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsI hFI) (by positivity)
    _ ≤ B₀ * x ^ m * (8 * (A * (x ^ n)⁻¹ * ∫ η, D η)) := by gcongr
    _ = _ := by rw [show x ^ n = x ^ m * x ^ N from pow_add x m N, mul_inv_rev]; field_simp [hx₀.ne']
end YangMills.Construction.Estimates
