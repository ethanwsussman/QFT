import YangMills.Polymers.Contours.MeanOfTheGainProof
import YangMills.Polymers.Contours.GradientsOfTwoSettingsProof
open scoped Classical
set_option linter.unusedSectionVars false
namespace YangMills.Construction.ClusterExpansionOfAStep
open StepSettings RenormalizationStepParameters TorusLumps TorusFields
section Locality
open MeasureTheory Set BlockAverages ColdStepAtMirrorFrames StepCosts Interpolation StepFloors BlockOffsets
section Cutoff
open LumpContours Restriction
def DeepActivityIgnoresCutoff : Prop := AtSmallRateAndLargeCoupling fun T R => ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n →
    ∀ s : ChartSetting R n, s.IsAdmissible → ∀ (N : Finset (TorusSite n)) (Y : TorusSite n), Y ∈ N →
      (∀ Y' : TorusSite n, Y' ∉ N → (R.range : ℝ) / (4 * T.side) + 3 ≤ supDist Y Y') →
      |s.blockActivity T.lam Y - (s.restrictedSplit T.lam (s.freeNear N)).activity T.lam Y| ≤ 1
namespace DeepCutoff
section Extension
variable {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
noncomputable def extendByIndex (s : ChartSetting R n) (Y : TorusSite n) (k : ℕ)
    (z : NearBondIndex → EuclideanSpace ℝ (Fin 3)) : FreeCoords s.free :=
  fun b => if h : ∃ q, IsNearIndex R.params.side k q ∧ nearBond R.params.side Y q = b.1 then z h.choose else 0
theorem coordsAgreeNear_extendByIndex (hodd : Odd R.params.side) {s : ChartSetting R n} {s' : ChartSetting R n'}
    {Y : TorusSite n} {Y' : TorusSite n'} {m k : ℕ} (hn : 2 * m + 2 < n) (hfree : ∀ q, IsNearIndex R.params.side m q →
    (nearBond R.params.side Y q ∈ s.free ↔ nearBond R.params.side Y' q ∈ s'.free)) (hkm : k ≤ m)
    (η' : FreeCoords s'.free) : CoordsAgreeNear s s' Y Y' k (extendByIndex s Y k (s'.coordsByIndex Y' η')) η' := by
  refine CoordsAgreeNear.of_free (fun q hq => hfree q (isNearIndex_mono hq hkm)) fun q hq h h' => ?_
  have hex : ∃ q', IsNearIndex R.params.side k q' ∧ nearBond R.params.side Y q' = (⟨_, h⟩ : s.free).1 := ⟨q, hq, rfl⟩
  unfold extendByIndex
  rw [dif_pos hex, SettingShifts.eq_of_nearBond_eq (R := R) hodd (by omega : 2 * k + 2 < n)
    hex.choose_spec.1 hq hex.choose_spec.2, ChartSetting.coordsByIndex, dif_pos h']
theorem coordNorm_zero : coordNorm 0 = 0 := by rw [coordNorm_eq_norm, norm_zero]
theorem extendByIndex_inBalls (s : ChartSetting R n) (Y : TorusSite n) (k : ℕ) {z : NearBondIndex → EuclideanSpace ℝ
    (Fin 3)} (hρ : 0 ≤ R.ballRadius) (hz : CoordsInBalls R z) : s.InBalls (extendByIndex s Y k z) := by
  intro b; unfold extendByIndex
  split
  · exact hz _
  · rwa [coordNorm_zero]
theorem coordsByIndex_inBalls (s : ChartSetting R n) (Y : TorusSite n) {η : FreeCoords s.free}
    (hρ : 0 ≤ R.ballRadius) (hη : s.InBalls η) : CoordsInBalls R (s.coordsByIndex Y η) := by
  intro q; unfold ChartSetting.coordsByIndex
  split
  · exact hη _
  · rwa [coordNorm_zero]
theorem measurable_coordsByIndex (s : ChartSetting R n) (Y : TorusSite n) : Measurable (s.coordsByIndex Y) := by
  refine measurable_pi_iff.mpr fun q => ?_; unfold ChartSetting.coordsByIndex; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
theorem measurable_extendByIndex (s : ChartSetting R n) (Y : TorusSite n) (k : ℕ) :
    Measurable (extendByIndex s Y k) := measurable_pi_iff.mpr fun b => by
  unfold extendByIndex; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const
theorem extendByIndex_congr (s : ChartSetting R n) (Y : TorusSite n) {k m : ℕ} (hkm : k ≤ m)
    {z z' : NearBondIndex → EuclideanSpace ℝ (Fin 3)} (h : ∀ q, IsNearIndex R.params.side m q → z q = z' q) :
    extendByIndex s Y k z = extendByIndex s Y k z' := funext fun b => by
  unfold extendByIndex; split_ifs with he
  · exact h _ (isNearIndex_mono he.choose_spec.1 hkm)
  · rfl
/-- A measurable observable extended from a chart retains its oscillation and depends only on the chosen near indices. -/
theorem local_test (s : ChartSetting R n) (Y : TorusSite n) {k m : ℕ} (hk : k ≤ m)
    {B : ℝ} (hρ : 0 ≤ R.ballRadius) {G : FreeCoords s.free → ℝ} (hG : Measurable G)
    (hosc : ∀ a b, s.InBalls a → s.InBalls b → |G a - G b| ≤ B) : Measurable (fun z => G (extendByIndex s Y k z)) ∧
    DependsWithin R.params.side m (fun z => G (extendByIndex s Y k z)) ∧
    ∀ z z', CoordsInBalls R z → CoordsInBalls R z' → |G (extendByIndex s Y k z) - G (extendByIndex s Y k z')| ≤ B := by
  exact ⟨hG.comp (measurable_extendByIndex s Y k), fun z z' h => congrArg G (extendByIndex_congr s Y hk h),
    fun _ _ h h' => hosc _ _ (extendByIndex_inBalls s Y k hρ h) (extendByIndex_inBalls s Y k hρ h')⟩

/-- Comparison of two normalized local means through approximations on the two charts. -/
theorem compare_local_means {x x' y y' e B : ℝ}
    (hx : |x - y| ≤ e) (hx' : |x' - y'| ≤ e) (hy : |y - y'| ≤ B) : |x - x'| ≤ 2 * e + B := by
  rw [abs_sub_comm] at hx'; linarith only [hx, hx', hy, abs_sub_le x y x', abs_sub_le y y' x']

theorem measurable_block_remainder (s : ChartSetting R n) (hregs : s.densitySplit.IsRegular) (lam : ℝ) (Y : TorusSite n) :
    Measurable ((openBallsIn R s.free).indicator (fun η => s.blockInteraction Y η - s.blockGaussian lam Y η)) := by
  have hB := (isOpen_openBallsIn (R := R) (free := s.free)).measurableSet
  have hc : ContinuousOn (fun η => R.coupling * ∑ b ∈ freeBondsAt s.free Y,
    s.densitySplit.segmentIntegral b η) (openBallsIn R s.free) := (continuousOn_const.mul
    (continuousOn_finsetSum _ fun b _ => continuousOn_segmentIntegral hregs b)).mono openBallsIn_subset_closedBallsIn
  have hm := hc.measurable_piecewise (g := 0) (continuousOn_const (c := (0 : ℝ))) hB
  rw [Set.piecewise_eq_indicator] at hm
  have hj₀ : Measurable ((openBallsIn R s.free).indicator fun _ => s.logJacobianAt Y 0) := measurable_const.indicator hB
  have hg := (continuous_gaussianPart (R := R) (free := s.free) lam Y).measurable.indicator hB
  convert ((hm.sub (hregs.measurable_logJacobian Y)).add hj₀).sub hg using 1
  funext η; simp only [Pi.add_apply, Pi.sub_apply]
  by_cases h : η ∈ openBallsIn R s.free
  · simp only [Set.indicator_of_mem h]
    exact congrArg (fun x => x - s.blockGaussian lam Y η) (interaction_eq hregs (openBallsIn_subset_closedBallsIn h) Y)
  · simp only [Set.indicator_of_notMem h, sub_zero, add_zero]

/-- The block remainder admits a single local representative with its original uniform bound. -/
theorem block_remainder_test (s : ChartSetting R n) (hreg : s.densitySplit.IsRegular) (lam : ℝ) (Y : TorusSite n)
    {k m : ℕ} (hk : k ≤ m) {B : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ R.ballRadius)
    (hb : ∀ a, s.InBalls a → |s.blockInteraction Y a - s.blockGaussian lam Y a| ≤ B) :
    let g := (openBallsIn R s.free).indicator (fun a => s.blockInteraction Y a - s.blockGaussian lam Y a)
    let F := fun z => g (extendByIndex s Y k z)
    Measurable F ∧ DependsWithin R.params.side m F ∧ (∀ z, |F z| ≤ B) ∧
      ∀ z z', CoordsInBalls R z → CoordsInBalls R z' → |F z - F z'| ≤ 2 * B := by
  dsimp only
  let g := (openBallsIn R s.free).indicator (fun a => s.blockInteraction Y a - s.blockGaussian lam Y a)
  have hg (a) : |g a| ≤ B := by
    by_cases h : a ∈ openBallsIn R s.free
    · simpa only [g, Set.indicator_of_mem h] using hb a (fun b => (h b).le)
    · simpa only [g, Set.indicator_of_notMem h, abs_zero] using hB
  obtain ⟨hm, hr, ho⟩ := local_test s Y hk (B := 2 * B) hρ (measurable_block_remainder s hreg lam Y)
    (fun a b _ _ => (abs_sub (g a) (g b)).trans (by linarith only [hg a, hg b]))
  exact ⟨hm, hr, fun z => hg _, ho⟩

end Extension
section Laws
/-- Test functions for the two integral terms of a block activity, with their pointwise approximation errors on the chart. -/
structure ActivityTests {R : StepSetup} {n : ℕ} [NeZero n] {free : Finset (TorusBond (n * R.params.side))}
    (D : BlockDensitySplit R n free) (lam : ℝ) (Y : TorusSite n) (eψ eφ : ℝ)
    (interaction density : FreeCoords free → ℝ) : Prop where
  interaction_bounded : AEBounded (volume.restrict (openBallsIn R free)) interaction
  density_bounded : AEBounded (volume.restrict (openBallsIn R free)) density
  interaction_error : ∀ a ∈ openBallsIn R free, |D.interaction Y a - gaussianPart lam Y a - interaction a| ≤ eψ
  density_error : ∀ a ∈ openBallsIn R free, |D.density Y a - density a| ≤ eφ

/-- Local tests for two regular splits bound the difference of their activities along both interpolation paths. -/
theorem activity_locality_of_tests {R : StepSetup} {n n' : ℕ} [NeZero n] [NeZero n']
    {free : Finset (TorusBond (n * R.params.side))} {free' : Finset (TorusBond (n' * R.params.side))}
    {D : BlockDensitySplit R n free} {D' : BlockDensitySplit R n' free'} {lam e₀ eψ eφ Bψ Bφ : ℝ}
    {Y : TorusSite n} {Y' : TorusSite n'}
    (hρ : 0 < R.ballRadius) (hp : IsCutoff R.ballRadius R.barrierFn) (hD : D.IsRegular) (hD' : D'.IsRegular)
    {ψ φ : FreeCoords free → ℝ} {ψ' φ' : FreeCoords free' → ℝ}
    (f : ActivityTests D lam Y eψ eφ ψ φ) (f' : ActivityTests D' lam Y' eψ eφ ψ' φ')
    (h0 : |R.coupling * D.cost Y 0 - R.coupling * D'.cost Y' 0| ≤ e₀) (hj : D.logJacobian Y 0 = D'.logJacobian Y' 0)
    (hc : (freeBondsAt free Y).card = (freeBondsAt free' Y').card)
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, |weightedMean (D.interpolatedDensity lam t) ψ -
       weightedMean (D'.interpolatedDensity lam t) ψ'| ≤ Bψ)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, |weightedMean (D.perturbedDensity t) φ - weightedMean (D'.perturbedDensity t) φ'| ≤ Bφ) :
    |D.activity lam Y - D'.activity lam Y'| ≤ e₀ + (2 * eψ + Bψ) + (2 * eφ + Bφ) := by
  have hψ₁ := (aeBounded_interaction hD Y).sub (aeBounded_gaussianPart lam Y)
  have hψ₂ := (aeBounded_interaction hD' Y').sub (aeBounded_gaussianPart lam Y')
  have hφ₁ := aeBounded_density hD Y; have hφ₂ := aeBounded_density hD' Y'
  have h₁ := interpolated_segment hρ hp hD lam
  have h₂ := interpolated_segment hρ hp hD' lam
  have p₁ := perturbed_segment hρ hp hD
  have p₂ := perturbed_segment hρ hp hD'
  have hI₁ := abs_unit_integral_sub_le (h₁.continuous_mean hψ₁) (h₂.continuous_mean hψ₂) fun t ht =>
    compare_local_means (h₁.abs_mean_sub_le (t := t) hψ₁ f.interaction_bounded f.interaction_error)
    (h₂.abs_mean_sub_le (t := t) hψ₂ f'.interaction_bounded f'.interaction_error) (hψ t ht)
  have hI₂ := abs_unit_integral_sub_le (p₁.continuous_mean hφ₁) (p₂.continuous_mean hφ₂) fun t ht =>
    compare_local_means (p₁.abs_mean_sub_le (t := t) hφ₁ f.density_bounded f.density_error)
    (p₂.abs_mean_sub_le (t := t) hφ₂ f'.density_bounded f'.density_error) (hφ t ht)
  unfold BlockDensitySplit.activity; rw [hj, hc]; rw [abs_le] at h0 hI₁ hI₂ ⊢
  constructor <;> linarith [h0.1, h0.2, hI₁.1, hI₁.2, hI₂.1, hI₂.2]
end Laws
section Self
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem settingsAgreeNear_refl (s : ChartSetting R n) (hs : s.IsAdmissible) (Y : TorusSite n) {m : ℕ}
    (hside : 2 * m + 2 < n) : SettingsAgreeNear s s Y Y m := by apply _root_.YangMills.Construction.SettingShifts.settingsAgreeNear_refl <;> assumption
theorem weightedMean_restricted_interpolatedDensity_eq (s : ChartSetting R n) (lam τ : ℝ) (X : Finset s.free)
    (hreg : (s.restrictedSplit lam X).IsRegular) (G : FreeCoords s.free → ℝ) :
    weightedMean ((s.restrictedSplit lam X).interpolatedDensity lam τ) G = weightedMean
    (s.lawDensity (s.restrictedPotential lam τ ∅ (s.restrictedPotential lam 0 X (s.partPotential 0)))) G := by
  have he : s.restrictedPotential lam τ ∅ (s.restrictedPotential lam 0 X (s.partPotential 0)) =
      s.cutGaussianMixPotential lam τ X := funext fun η => by
    have hcut : s.restrictTo ∅ η = 0 := funext fun b => by simp [ChartSetting.restrictTo]
    simp [ChartSetting.restrictedPotential, ChartSetting.cutGaussianMixPotential, hcut, restrictTo_zero]
  exact he.symm ▸ GainMean.weightedMean_interpolated s lam τ X hreg G
theorem weightedMean_restricted_perturbedDensity_eq (s : ChartSetting R n) (lam ν : ℝ) (X : Finset s.free)
    (hreg : (s.restrictedSplit lam X).IsRegular) (G : FreeCoords s.free → ℝ) :
    weightedMean ((s.restrictedSplit lam X).perturbedDensity ν) G =
      weightedMean (s.lawDensity (s.restrictedPotential lam 0 X (s.partPotential ν))) G := by
  refine GainMean.weightedMean_lawDensity_eq_exp_shift s (-s.partPotential 0 0) (@fun η h => ?_)
  have hΨ := restrictedSplit_totalInteraction_eq s lam X hreg (openBallsIn_subset_closedBallsIn h)
  unfold ChartSetting.restrictedPotential
  rw [hΨ, partPotential_eq s ν (s.restrictTo X η), partPotential_eq s 0 (s.restrictTo X η)]
  simp only [ChartSetting.restrictedSplit]; ring

/-- The radius used for the local tests leaves two full blocks inside the comparison window. -/
theorem activity_window_bounds {S L r m k : ℕ} (hside : S = L) (hL : 0 < (L : ℝ))
    (hr : (2 : ℝ) ^ 21 * L ≤ r) (hm : (r : ℝ) / (4 * L) ≤ m) (hk : k = m / 8) : (2 : ℝ) ^ 19 ≤ m ∧ 5 ≤
    k ∧ k ≤ m ∧ k ≤ m / 4 ∧ (m : ℝ) / 16 ≤ (k : ℝ) - 2 ∧ (r : ℝ) / (2 ^ 8 * L) ≤ k ∧ (r : ℝ) ≤ 4 * L * m ∧
    ((S * k - 2 * S : ℕ) : ℝ) = (L : ℝ) * k - 2 * L ∧ (r : ℝ) / 64 ≤ ((S * k - 2 * S : ℕ) : ℝ) := by
  subst S
  have hM : (2 : ℝ) ^ 19 ≤ m := by
    refine le_trans ?_ hm; rw [le_div_iff₀ (by positivity)]; linarith only [hr]
  have hmN : 2 ^ 19 ≤ m := by exact_mod_cast hM
  have hk5 : 5 ≤ k := by omega
  have hk8 : m ≤ 8 * k + 7 := by omega
  have hk8R : (m : ℝ) ≤ 8 * k + 7 := by exact_mod_cast hk8
  have hkge : (m : ℝ) / 16 ≤ (k : ℝ) - 2 := by linarith only [hM, hk8R]
  have hrM : (r : ℝ) ≤ 4 * L * m := by rwa [div_le_iff₀ (by positivity), mul_comm] at hm
  have hwidth : ((L * k - 2 * L : ℕ) : ℝ) = (L : ℝ) * k - 2 * L := by
    have hle : 2 * L ≤ L * k := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.cast_sub hle] <;> push_cast <;> ring
  refine ⟨hM, hk5, by omega, by omega, hkge, ?_, hrM, hwidth, ?_⟩
  · have e : (r : ℝ) / (2 ^ 8 * L) = (r : ℝ) / (4 * L) / 2 ^ 6 := by field_simp; ring
    rw [e]; linarith only [hm, hkge, hM]
  · rw [hwidth]; linarith only [hrM, mul_le_mul_of_nonneg_left hkge hL.le]

end Self
end DeepCutoff

theorem density_locality_arith {rt δ L k m x K₀ Cψ E W W₂ f : ℝ} (hrt : 0 < rt)
    (hδ : f ≤ δ) (hf : f = rt / 2 ^ 12) (hk : 0 ≤ k) (hm : m ≤ 16 * k) (hw : 2 ^ 13 * k ≤ W₂) (hle : W₂ ≤ W)
    (hx1 : 1 ≤ x) (hK₀ : 0 ≤ K₀) (hCψ : 0 ≤ Cψ) (hE : 0 ≤ E)
    (hsmall : (K₀ + 4 * Cψ + 2 * L ^ 4 + L ^ 4 * (4 * E + 2)) * x * Real.exp (-(rt / 64 * m)) ≤ 1) :
    x * (K₀ * Real.exp (-δ * W)) + (2 * (Cψ * Real.exp (-(4 * rt * k))) + 2 * (Cψ * x) * Real.exp (-(rt * m / 2 ^ 3))) +
      (2 * (L ^ 4 * Real.exp (-f * W₂)) + L ^ 4 * (4 * E + 2) * Real.exp (-(rt * m / 2 ^ 3))) ≤
      Real.exp (-(7 * rt / 64 * m)) := by
  have hx : 0 < x := by linarith
  set E₁ := Real.exp (-(rt * m / 2 ^ 3)) with hE₁
  have hE₁pos := Real.exp_pos (-(rt * m / 2 ^ 3))
  have hm' := mul_le_mul_of_nonneg_left hm hrt.le
  have B3 : Real.exp (-f * W₂) ≤ E₁ := by
    apply Real.exp_le_exp.mpr
    rw [hf]; linarith only [hm', mul_le_mul_of_nonneg_left hw hrt.le]
  have B1 : Real.exp (-δ * W) ≤ E₁ := by
    refine (Real.exp_le_exp.mpr ?_).trans B3
    rw [neg_mul, neg_mul]; exact neg_le_neg (mul_le_mul hδ hle (by linarith) (by linarith))
  have B2 : Real.exp (-(4 * rt * k)) ≤ E₁ := by apply Real.exp_le_exp.mpr; linarith only [hm', mul_nonneg hrt.le hk]
  have grow {a u : ℝ} (ha : 0 ≤ a) (hu : u ≤ E₁) : a * u ≤ a * x * E₁ :=
    (mul_le_mul_of_nonneg_left hu ha).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hx1) hE₁pos.le)
  set Kf := K₀ + 4 * Cψ + 2 * L ^ 4 + L ^ 4 * (4 * E + 2) with hKf
  have hsum : x * (K₀ * Real.exp (-δ * W)) + (2 * (Cψ * Real.exp (-(4 * rt * k))) + 2 * (Cψ * x) * E₁) +
      (2 * (L ^ 4 * Real.exp (-f * W₂)) + L ^ 4 * (4 * E + 2) * E₁) ≤ Kf * x * E₁ := by
    have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B1 hK₀) hx.le
    have t2 := mul_le_mul_of_nonneg_left (grow hCψ B2) (by norm_num : (0 : ℝ) ≤ 2)
    have t3 := mul_le_mul_of_nonneg_left (grow (by positivity : 0 ≤ L ^ 4) B3) (by norm_num : (0 : ℝ) ≤ 2)
    have t4 := grow (by positivity : 0 ≤ L ^ 4 * (4 * E + 2)) (le_refl E₁)
    refine (add_le_add (add_le_add t1 (add_le_add t2 le_rfl)) (add_le_add t3 t4)).trans_eq ?_
    rw [hKf]; ring
  refine hsum.trans ?_
  rw [hKf, hE₁, show -(rt * m / 2 ^ 3) = -(rt / 64 * m) + -(7 * rt / 64 * m) by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hsmall
end Cutoff
open StepLocality FrameLocality
def FastDensityLocality : Prop :=
  AtSmallRateAndLargeCoupling fun T R => ∀ (n n' : ℕ) [NeZero n] [NeZero n'], T.n₀ ≤ n → T.n₀ ≤ n' →
    ∀ (s : ChartSetting R n) (s' : ChartSetting R n') (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ),
      s.IsAdmissible → s'.IsAdmissible → ((R.range : ℝ) / (4 * R.params.side) ≤ m → SettingsAgreeNear s s' Y Y' m →
        |s.blockActivity T.lam Y - s'.blockActivity T.lam Y'| ≤ Real.exp (-(7 * T.rt / 64 * m)) ∧
        ∀ N : Finset (TorusSite n'), Y' ∈ N → (∀ Z, Z ∉ N → m < supDist Y' Z) →
          |s.blockActivity T.lam Y - (s'.restrictedSplit T.lam (s'.freeNear N)).activity T.lam Y'| ≤
            Real.exp (-(7 * T.rt / 64 * m)))
open LumpContours Restriction DeepCutoff in
theorem fastDensityLocality_holds (hpsi : blockInteractionLocalityBound) (hstate : BlockDensitiesClose)
    (hosc : BlockDensityOscillationBound) (h3 : LocalMeansClose) (hcost : BlockCostsAgree)
    (hreg : DensitySplitRegular) (hnum : PolynomialBelowExponential) : FastDensityLocality := by
  refine AtSmallStepRate.mono (AtSmallStepRate.and h3 (AtSmallStepRate.and hreg hpsi)) ?_
  rintro T hD ⟨⟨y₁, L3⟩, ⟨y₂, Rg⟩, ⟨Cψ, y₃, hCψ, Ps⟩⟩; have hrtpos := hD.rt_pos
  have hL0 : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  have hσ := hD.σ_pos; have hN0 : 0 < T.N 0 := hD.chain.2.2.2.2.2.2.2.1 0
  set K₀ : ℝ := (T.side : ℝ) ^ 4 * T.threshold ^ 2 * T.N 0 with hK₀; have hK₀pos : 0 < K₀ := by positivity
  let K := K₀ + 4 * Cψ + 2 * (T.side : ℝ) ^ 4 + (T.side : ℝ) ^ 4 * (4 * T.E + 2)
  obtain ⟨yF, hyF1, hF⟩ := hnum K (T.rt / 64) (4 * T.side) 1 0 (by positivity) (by positivity)
  let r₀ := 2 ^ 21 * T.side + 4 * T.n₀ + 2 ^ 16
  refine ⟨max (max T.floorMin (max y₁ y₂)) (max (max y₃ yF) ((r₀ : ℝ) ^ 100)),
    fun y hy R hR n n' _ _ hn hn' s s' Y Y' m hs hs' => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hy0, hyL, hyR⟩, ⟨hyP, hyF⟩, hyr⟩ := hy
  have hxF := hyF.trans hR.le_coupling; have hx1 := hyF1.trans hxF
  have hx : 0 < R.coupling := zero_lt_one.trans_le hx1
  have hfit := hR.params_admissible hD hy0; have hLq := hR.side_eq
  have hρ := R.ballRadius_pos_of_threshold hfit.σ_pos; have hp := hR.cutoff_at_ball hD
  have hr : r₀ ≤ R.range := TorusLumps.le_clusterRange_of_nat_pow_le (hyr.trans hR.le_coupling)
  have hr2 : (2 : ℝ) ^ 21 * T.side ≤ R.range := by
    exact_mod_cast (show 2 ^ 21 * T.side ≤ R.range by unfold r₀ at hr; omega)
  have hrn : 4 * R.params.n₀ + 2 ^ 16 ≤ R.range := by rw [hR.n₀_eq]; unfold r₀ at hr; omega
  have hrL : R.params.side + 2 ≤ R.range := by rw [hLq]; unfold r₀ at hr; omega
  have hE1 := hfit.E_ge; have hregs : s.densitySplit.IsRegular := Rg y hyR R hR n hn s hs
  have hregs' : s'.densitySplit.IsRegular := Rg y hyR R hR n' hn' s' hs'
  intro hrm hag
  have key (X : Finset s'.free) (hkeep : ∀ q (h : nearBond R.params.side Y' q ∈ s'.free),
        IsNearIndex R.params.side m q → (⟨_, h⟩ : s'.free) ∈ X)
      (hin : ∀ b ∈ freeBondsAt s'.free Y', b ∈ X) :
      |s.blockActivity T.lam Y - (s'.restrictedSplit T.lam X).activity T.lam Y'| ≤ Real.exp (-(7 * T.rt / 64 * m)) := by
    have hLr : (R.params.side : ℝ) = T.side := by exact_mod_cast hLq
    rw [hLr] at hrm
    set k := m / 8 with hkdef
    obtain ⟨_, hk5, hkm, hkq, hkge, hrk, _, _, hW₂⟩ := DeepCutoff.activity_window_bounds hLq hL0 hr2 hrm hkdef
    have hbz := s.inBalls_zero hρ.le; have hbz' := s'.inBalls_zero hρ.le
    have h00 : CoordsAgreeNear s s' Y Y' k 0 0 := by intro q _; simp [ChartSetting.coordsByIndex]
    have hcz := hcost T hD y R hy0 hR.params_eq n n' hn hn' s s' Y Y' m k 0 0 hs hs' hag hk5 hkm h00 hbz hbz'
    set W : ℕ := T.side * k - T.side - 2 ^ 16 with hW
    -- Both charts use the same local tests. The restriction may discard only exterior bonds.
    have hmean := L3 y hyL R hR n n' hn hn' s s' Y Y' m hs hs' hag hrm
    have hz : |s.blockActivity T.lam Y - (s'.restrictedSplit T.lam X).activity T.lam Y'| ≤
          R.coupling * (K₀ * Real.exp (-T.δ₁ * (W : ℝ))) +
          (2 * (Cψ * Real.exp (-(4 * T.rt * k))) + 2 * (Cψ * R.coupling) * Real.exp (-(T.rt * m / 2 ^ 3))) +
          (2 * ((R.params.side : ℝ) ^ 4 * Real.exp (-R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ))) +
            (R.params.side : ℝ) ^ 4 * (4 * R.params.E + 2) * Real.exp (-(T.rt * m / 2 ^ 3))) := by
      have hself := settingsAgreeNear_refl s hs Y hag.lt_extent
      have hnR : R.params.n₀ ≤ n := by simpa only [hR.n₀_eq] using hn
      obtain ⟨M, hM⟩ := hregs.bounded
      let G := fun η => s.blockDensityAt Y (BlockActivityMeasurability.inside R η)
      have hGm : Measurable G := by
        convert (hregs.measurable_density Y).comp (BlockActivityMeasurability.measurable_inside (R := R)) using 1
        funext η
        exact (Set.indicator_of_mem (BlockActivityMeasurability.inside_mem hρ η) (s.blockDensityAt Y)).symm
      let g := fun η => s.blockInteraction Y η - s.blockGaussian T.lam Y η
      let Fψ := fun z => (openBallsIn R s.free).indicator g (extendByIndex s Y k z)
      let Fφ := fun z => G (extendByIndex s Y k z)
      let eφ := (R.params.side : ℝ) ^ 4 * Real.exp (-R.params.decayRate * ((R.params.side * k - 2 * R.params.side : ℕ) : ℝ))
      obtain ⟨hψm, hψr, hψb, hψo⟩ := block_remainder_test s hregs T.lam Y hkq (B := Cψ * R.coupling)
        (mul_nonneg hCψ.le hx.le) hρ.le (fun η h =>
          (Ps y hyP R hR n n hn hn s s Y Y m k η η hs hs hself hk5 hkm hrk (fun _ _ => rfl) h h).2)
      obtain ⟨hφm, hφr, hφo⟩ := local_test s Y hkq hρ.le hGm fun a b _ _ =>
        hosc R n s hfit hE1 hx hrn hrL hR.isStep.1 hnR hs Y _ _
          (fun i => (BlockActivityMeasurability.inside_mem hρ a i).le)
          (fun i => (BlockActivityMeasurability.inside_mem hρ b i).le)
      have tests {p : ℕ} [NeZero p] (u : ChartSetting R p) (U : TorusSite p) (V : Finset u.free)
        (hnp : T.n₀ ≤ p) (hu : u.IsAdmissible) (ha : SettingsAgreeNear s u Y U m)
        (keep : ∀ q (h : nearBond R.params.side U q ∈ u.free), IsNearIndex R.params.side m q → (⟨_, h⟩ : u.free) ∈ V)
        (inside : ∀ b ∈ freeBondsAt u.free U, b ∈ V) : ActivityTests (u.restrictedSplit T.lam V) T.lam U (Cψ *
        Real.exp (-(4 * T.rt * k))) eφ (fun η => Fψ (u.coordsByIndex U η)) (fun η => Fφ (u.coordsByIndex U η)) := by
        let lift := fun η => extendByIndex s Y k (u.coordsByIndex U η)
        have hLift (η) (h : η ∈ openBallsIn R u.free) : lift η ∈ openBallsIn R s.free := fun b => by
          unfold lift extendByIndex; split
          · unfold ChartSetting.coordsByIndex; split
            · exact h _
            · rwa [coordNorm_zero]
          · rwa [coordNorm_zero]
        have agree (η) : CoordsAgreeNear s u Y U k (lift η) (u.restrictTo V η) := by
          intro q hq
          refine (coordsAgreeNear_extendByIndex hfit.L_odd ha.lt_extent ha.free_iff hkm η q hq).trans ?_
          by_cases h : nearBond R.params.side U q ∈ u.free
          · simp only [ChartSetting.coordsByIndex, dif_pos h, ChartSetting.restrictTo, if_pos (keep q h (isNearIndex_mono hq hkm))]
          · simp only [ChartSetting.coordsByIndex, dif_neg h]
        refine ⟨⟨(hψm.comp (measurable_coordsByIndex u U)).aestronglyMeasurable, Cψ * R.coupling,
          Filter.Eventually.of_forall fun η => hψb _⟩, ⟨(hφm.comp (measurable_coordsByIndex u U)).aestronglyMeasurable,
          M, Filter.Eventually.of_forall fun η => (hM _ (BlockActivityMeasurability.inside_mem hρ (lift η)) Y).2⟩, ?_, ?_⟩
        · intro η h; have hl := hLift η h
          have hrb := restrictTo_mem_openBallsIn u V hρ h
          have hb := (Ps y hyP R hR n p hn hnp s u Y U m k _ _ hs hu ha hk5 hkm hrk
            (agree η) (fun b => (hl b).le) (fun b => (hrb b).le)).1
          have eqg : gaussianPart (R := R) T.lam U η = u.blockGaussian T.lam U (u.restrictTo V η) := by
            unfold gaussianPart ChartSetting.blockGaussian; apply congrArg (fun t => R.coupling * T.lam / 2 * t)
            exact Finset.sum_congr rfl fun b hb => by simp [ChartSetting.restrictTo, inside b hb]
          change |(u.restrictedSplit T.lam V).interaction U η - gaussianPart T.lam U η -
            (openBallsIn R s.free).indicator g (lift η)| ≤ _
          rwa [Set.indicator_of_mem hl, restrictedSplit_interaction_of_mem u T.lam V inside η, eqg, abs_sub_comm]
        · intro η h; have hl := hLift η h
          have hrb := restrictTo_mem_openBallsIn u V hρ h
          change |u.blockDensityAt U (u.restrictTo V η) - G (lift η)| ≤ eφ
          simp only [G, BlockActivityMeasurability.inside, Set.indicator_of_mem hl, id_eq]; rw [abs_sub_comm]
          exact hstate R n p s u Y U m k _ _ hfit hR.isStep.1 hnR (by simpa only [hR.n₀_eq] using hnp)
            hs hu ha (by omega) hkm hW₂
            (agree η) (fun b => (hl b).le) (fun b => (hrb b).le)
      have hleft := tests s Y Finset.univ hn hs hself (fun _ _ _ => Finset.mem_univ _) (fun b _ => Finset.mem_univ b)
      rw [restrictedSplit_univ] at hleft
      have hright := tests s' Y' X hn' hs' hag hkeep hin
      have hrX := restrictedSplit_isRegular s' T.lam X hρ hregs'
      have hsX : (s.restrictedSplit T.lam Finset.univ).IsRegular := by rwa [restrictedSplit_univ]
      have indices : SameNearIndices s s' Y Y' m Finset.univ X := fun q _ h' hq => by
        simpa only [Finset.mem_univ, true_iff] using hkeep q h' hq
      apply activity_locality_of_tests (D := s.densitySplit) (D' := s'.restrictedSplit T.lam X) (lam := T.lam)
        (Y := Y) (Y' := Y') (e₀ := R.coupling * (K₀ * Real.exp (-T.δ₁ * (W : ℝ)))) (eφ := eφ)
        hρ hp hregs hrX hleft hright
        (by
          rw [restrictedSplit_cost_zero, ← mul_sub, abs_mul, abs_of_pos hx]
          exact mul_le_mul_of_nonneg_left hcz.1 hx.le)
        (hcz.2.1.trans (restrictedSplit_logJacobian_zero s' T.lam X Y').symm) hcz.2.2
      · intro τ hτ
        -- Cut first, then interpolate the resulting energy with its Gaussian restriction.
        have hA := AlikePotentials.restrict (lam := T.lam) 0 Finset.univ X _ _ le_rfl zero_le_one indices
          (AlikePotentials.part_potential 0 le_rfl zero_le_one)
        have h := hmean _ _ (AlikePotentials.restrict τ ∅ ∅ _ _ hτ.1 hτ.2 (fun _ _ _ _ => by simp) hA) Fψ _
          hψm (by simpa only [← hLq] using hψr) hψo
        rw [← weightedMean_restricted_interpolatedDensity_eq s T.lam τ Finset.univ hsX,
          ← weightedMean_restricted_interpolatedDensity_eq s' T.lam τ X hrX, restrictedSplit_univ] at h
        exact h
      · intro ν hν
        have h := hmean _ _ (AlikePotentials.restrict 0 Finset.univ X _ _ le_rfl zero_le_one indices
          (AlikePotentials.part_potential ν hν.1 hν.2)) Fφ _ hφm (by simpa only [← hLq] using hφr) hφo
        rw [← weightedMean_restricted_perturbedDensity_eq s T.lam ν Finset.univ hsX,
          ← weightedMean_restricted_perturbedDensity_eq s' T.lam ν X hrX, restrictedSplit_univ] at h
        exact h
    refine le_trans hz ?_
    have hwidth := SettingGradients.pow_mul_le_mul_sub_of_large hD.L_ge (show 4 ≤ k by omega)
    have hL := hD.L_ge
    have hf : R.params.decayRate = T.rt / 2 ^ 12 := by rw [TorusLumps.StepParameters.decayRate, hR.rt_eq]
    have hδ : R.params.decayRate ≤ T.δ₁ := by rw [hf]; linarith only [SettingGradients.pow_mul_rt_le_δ₁ hD, hrtpos]
    have hE0 : 0 ≤ T.E := by rw [← hR.E_eq]; exact zero_le_one.trans hE1
    rw [hLr, hR.E_eq]
    refine density_locality_arith hrtpos hδ hf (Nat.cast_nonneg _) (by linarith only [hkge])
      ?_ ?_ hx1 hK₀pos.le hCψ.le hE0 ?_
    · rw [hLq]; exact_mod_cast (show 2 ^ 13 * k ≤ T.side * k - 2 * T.side by omega)
    · rw [hLq, hW]; exact Nat.cast_le.mpr (by omega)
    · simpa only [pow_one, pow_zero, mul_one, K] using hF R.coupling hxF m hrm
  refine ⟨?_, @fun N hY hdeep => ?_⟩
  · have hu := key Finset.univ (fun _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    rwa [DeepCutoff.restrictedSplit_univ] at hu
  · refine key (s'.freeNear N) (fun q h hq => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    · show parentBlock R.params.side (fineSite R.params.side Y' q.1 q.2.1) ∈ N
      rw [parentBlock_fineSite hfit.L_odd Y' q.1 q.2.1 hq.2]
      exact Classical.byContradiction fun hn => (hdeep _ hn).not_ge (supDist_add_le_of_offsetInBox Y' hq.1)
    · rwa [show bondBlock (R := R) b.1 = Y' from (Finset.mem_filter.mp hb).2]

-- Inside a single setting the same comparison controls removal of the exterior.
open DeepCutoff in
theorem deepActivity_of_locality (h : FastDensityLocality) : DeepActivityIgnoresCutoff := by
  refine AtSmallStepRate.mono h ?_; rintro T hD ⟨y₀, h⟩
  refine ⟨y₀, fun y hy R hR n _ hn s hs N Y hYN hdeep => ?_⟩; have hrtpos := hD.rt_pos
  have hL0 : (0 : ℝ) < T.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T.side)
  let m := ⌈(R.range : ℝ) / (4 * T.side)⌉₊
  have hrm : (R.range : ℝ) / (4 * R.params.side) ≤ m := by rw [hR.side_eq]; exact Nat.le_ceil _
  have hmlt : (m : ℝ) < (R.range : ℝ) / (4 * T.side) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hdeep' (Y' : TorusSite n) (hY' : Y' ∉ N) : m + 2 ≤ supDist Y Y' := by
    have h1 := hdeep Y' hY'
    suffices h2 : ((m + 2 : ℕ) : ℝ) ≤ supDist Y Y' by exact_mod_cast h2
    push_cast; linarith
  by_cases hside : 2 * m + 2 < n
  · have hlocal := h y hy R hR n n hn hn s s Y Y m hs hs hrm (settingsAgreeNear_refl s hs Y hside)
    exact (hlocal.2 N hYN (fun Z hZ => by have := hdeep' Z hZ; omega)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hall (Z : TorusSite n) : Z ∈ N := by
    by_contra hz
    have := hdeep' Z hz; have := supDist_le_half_card Y Z; omega
  have hX : s.freeNear N = Finset.univ := Finset.eq_univ_of_forall fun _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall _⟩
  rw [hX, restrictedSplit_univ]; show |s.densitySplit.activity T.lam Y - s.densitySplit.activity T.lam Y| ≤ 1
  rw [sub_self, abs_zero]; exact zero_le_one

theorem densityLocality_holds (h : FastDensityLocality) (hfr : FrameCoordLocal) : DensityLocality := by
  refine AtSmallStepRate.mono h ?_; rintro T hD ⟨y₁, h⟩
  obtain ⟨y₂, hy₂⟩ := StepFloors.eventuallyAbove T hD (2 ^ 11) 1 (by norm_num) one_pos
  refine ⟨max T.floorMin (max y₁ y₂), fun y hy R hR n n' _ _ hn hn' s s' Y Y' m hs hs' => ?_⟩
  obtain ⟨hy0, hy'⟩ := max_le_iff.mp hy; obtain ⟨hy1, hy2⟩ := max_le_iff.mp hy'
  have hrtpos := hD.rt_pos; have hfit := hR.params_admissible hD hy0
  have key (k : ℕ) (hr : (R.range : ℝ) / (4 * R.params.side) ≤ k) (ha : SettingsAgreeNear s s' Y Y' k) :
      |s.blockActivity T.lam Y - s'.blockActivity T.lam Y'| ≤ Real.exp (-(T.rt * k / 2 ^ 5)) :=
    (h y hy1 R hR n n' hn hn' s s' Y Y' k hs hs' hr ha).1.trans
      (Real.exp_le_exp.mpr (by linarith [show 0 ≤ T.rt * k by positivity]))
  refine ⟨key m, fun hm₀ hoff => ?_⟩
  have hm₀m : (16 : ℝ) * R.frameReach ≤ m := by exact_mod_cast hm₀
  obtain ⟨hag', hrm'⟩ := hoff.shrunkFrameWindow hfr hfit
    (by exact_mod_cast (hy₂ R.coupling (hy2.trans hR.le_coupling)).range_ge) hm₀
  have hfirst := key _ hrm' hag'; rw [Nat.cast_sub (by omega : R.frameReach ≤ m)] at hfirst
  refine ⟨hfirst, ?_⟩; apply Real.exp_le_exp.mpr
  have : 15 / 16 * (m : ℝ) ≤ (m : ℝ) - R.frameReach := by linarith
  linarith only [mul_le_mul_of_nonneg_left this hrtpos.le]
end Locality
open scoped Topology RealInnerProductSpace
open Filter LineCalculus StepFloors
open QuaternionLogarithm (ImaginaryCoord)
section Bilinear
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem abs_apply_self_le_of_row_sums (B : (ι → ImaginaryCoord) →L[ℝ] (ι → ImaginaryCoord) →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (M : ι → ι → ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hM : ∀ i j (X Y : ImaginaryCoord), ‖X‖ = 1 → ‖Y‖ = 1 → |B (Pi.single i X) (Pi.single j Y)| ≤ M i j) {K : ℝ}
    (hr : ∀ i, ∑ j, M i j ≤ K) (v : ι → ImaginaryCoord) : |B v v| ≤ K * ∑ i, ‖v i‖ ^ 2 := by
  -- Symmetrizing the entry bounds by minimum preserves the original row estimate.
  let N i j := min (M i j) (M j i)
  have hN (i j) (x y : ImaginaryCoord) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : |B (Pi.single i x) (Pi.single j y)| ≤ N i j := by
    refine le_min (hM i j x y hx hy) ?_; rw [hs]; exact hM j i y x hy hx
  have hrow (i) : ∑ j, N i j ≤ K := (Finset.sum_le_sum fun j _ => min_le_left _ _).trans (hr i)
  rw [UnitSphereBounds.bilinear_eq_sum_single]
  refine FinitePowerEstimates.abs_sum_sum_le_of_row_bound (K := N) (g := fun i => ‖v i‖)
    (fun i j => le_min (hM0 i j) (hM0 j i)) (fun _ _ => min_comm _ _) hrow (fun i j => ?_)
  exact UnitSphereBounds.abs_bilinear_single_le B i j (hN i j) _ _
end Bilinear
theorem abs_mul_add_neg_mul_add_neg_le {x ν A B D mA mB mD : ℝ} (hx : 0 ≤ x) (h0 : 0 ≤ ν) (hA : |A| ≤ mA)
    (hB : |B| ≤ mB) (hD : |D| ≤ mD) : |x * A + -ν * B + -1 * D| ≤ x * mA + ν * mB + mD := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by simpa using hD))
  · rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left hA hx
  · rw [abs_mul, abs_neg, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hB h0
section Setting
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n} {g g₁ g₂ : FreeCoords s.free → ℝ} {K K₁ K₂ lam C : ℝ}
theorem potentialPiece_majorant (h : s.IsPotentialPiece g K) (hρ : 0 ≤ R.ballRadius) (hrt : 0 ≤ R.params.rt) :
    ∃ M : s.free → s.free → ℝ, (∀ b b', 0 ≤ M b b') ∧
      (∀ η, s.InBalls η → ∀ b b' (X X' : ImaginaryCoord), ‖X‖ = 1 → ‖X'‖ = 1 →
        |fderiv ℝ (fderiv ℝ g) η (Pi.single b X) (Pi.single b' X')| ≤ M b b') ∧
      (∀ b b', M b b' ≤ K) ∧ (∀ b, ∑ b', M b b' ≤ K) ∧
      ∀ b, ∑ b', M b b' * (Real.exp (2 * R.params.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) - 1) ≤ K := by
  obtain ⟨M, hM, hr⟩ := h.standingConstraints
  have hX : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : ImaginaryCoord)‖ = 1 := by simp
  have hM0 (b b') : 0 ≤ M b b' := (abs_nonneg _).trans (hM 0 (s.inBalls_zero hρ) b b' _ _ hX hX)
  have hle : ∀ b b', M b b' ≤ M b b' * Real.exp (2 * R.params.rt * bondBlockDist (R := R) (n := n) b.1 b'.1) :=
    fun b b' => le_mul_of_one_le_right (hM0 b b')
      (Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hrt) (Nat.cast_nonneg _)))
  have row (b) := (Finset.sum_le_sum (s := Finset.univ) fun b' _ => hle b b').trans (hr b)
  refine ⟨M, hM0, hM, fun b b' => ?_, row, fun b => ?_⟩
  · exact (Finset.single_le_sum (f := M b) (fun j _ => hM0 b j) (Finset.mem_univ b')).trans (row b)
  · exact (Finset.sum_le_sum fun b' _ => mul_le_mul_of_nonneg_left (by linarith) (hM0 b b')).trans (hr b)
theorem potentialPiece_abs_fderiv_fderiv_le (h : s.IsPotentialPiece g K) (hρ : 0 ≤ R.ballRadius)
    (hrt : 0 ≤ R.params.rt) {η : FreeCoords s.free} (hη : s.InBalls η) (v : FreeCoords s.free) :
    |fderiv ℝ (fderiv ℝ g) η v v| ≤ K * ∑ b, ‖v b‖ ^ 2 := by
  obtain ⟨M, hM0, hM, -, hr, -⟩ := potentialPiece_majorant h hρ hrt
  refine abs_apply_self_le_of_row_sums _ (fun v w => ?_) M hM0 (hM η hη) hr v
  exact ((h.smooth η hη).isSymmSndFDerivAt (by simp; norm_num)).eq v w
theorem hasFullDecay_cost_sub_pieces (hS : s.HasCostDecay lam C) (h1 : s.IsPotentialPiece g₁ K₁)
    (h2 : s.IsPotentialPiece g₂ K₂) (hx : 0 ≤ R.coupling) (hlam : 0 ≤ lam) (hρ : 0 ≤ R.ballRadius)
    (hrt : 0 ≤ R.params.rt) (hK : K₁ + K₂ ≤ R.coupling * lam / 16) (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂) {ν : ℝ} (h0 : 0 ≤ ν)
    (hν : ν ≤ 1) : s.HasFullDecay (fun η => R.coupling * s.costSum η + -ν * g₁ η + -1 * g₂ η) lam (C + lam) := by
  let F := fun η => R.coupling * s.costSum η + -ν * g₁ η + -1 * g₂ η
  have hF (η) (a : DifferentiableAt ℝ s.costSum η) (b : DifferentiableAt ℝ g₁ η) (c : DifferentiableAt ℝ g₂ η) :
      fderiv ℝ F η = R.coupling • fderiv ℝ s.costSum η + (-ν) • fderiv ℝ g₁ η + (-1 : ℝ) • fderiv ℝ g₂ η :=
    (((a.hasFDerivAt.const_mul R.coupling).add (b.hasFDerivAt.const_mul (-ν))).add
      (c.hasFDerivAt.const_mul (-1))).fderiv
  have hH (η) (hη : s.InBalls η) : fderiv ℝ (fderiv ℝ F) η = R.coupling • fderiv ℝ (fderiv ℝ s.costSum) η +
    (-ν) • fderiv ℝ (fderiv ℝ g₁) η + (-1 : ℝ) • fderiv ℝ (fderiv ℝ g₂) η := by
    have two : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
    have a := (hS.smooth η hη).of_le two
    have b := (h1.smooth η hη).of_le two
    have c := (h2.smooth η hη).of_le two
    have e : fderiv ℝ F =ᶠ[𝓝 η] fun p =>
        R.coupling • fderiv ℝ s.costSum p + (-ν) • fderiv ℝ g₁ p + (-1 : ℝ) • fderiv ℝ g₂ p := by
      filter_upwards [LineCalculus.eventually_differentiable a,
        LineCalculus.eventually_differentiable b, LineCalculus.eventually_differentiable c]
        with p ha hb hc using hF p ha hb hc
    rw [e.fderiv_eq]
    exact ((((hasFDerivAt_fderiv_of_contDiffAt_two a).const_smul R.coupling).add
      ((hasFDerivAt_fderiv_of_contDiffAt_two b).const_smul (-ν))).add
      ((hasFDerivAt_fderiv_of_contDiffAt_two c).const_smul (-1 : ℝ))).fderiv
  obtain ⟨MS, hMS, hMSC, hMSr⟩ := hS.decay
  obtain ⟨M₁, -, hM₁, hM₁K, -, hM₁r⟩ := potentialPiece_majorant h1 hρ hrt
  obtain ⟨M₂, -, hM₂, hM₂K, -, hM₂r⟩ := potentialPiece_majorant h2 hρ hrt
  have hxl : 0 ≤ R.coupling * lam := mul_nonneg hx hlam
  have smooth (η) (hη : s.InBalls η) : ContDiffAt ℝ 3 F η := ((contDiffAt_const.mul (hS.smooth η hη)).add
    (contDiffAt_const.mul (h1.smooth η hη))).add (contDiffAt_const.mul (h2.smooth η hη))
  have entry (η) (hη : s.InBalls η) (b b' : s.free) (X X' : ImaginaryCoord) (hX : ‖X‖ = 1) (hX' : ‖X'‖ = 1) :
      |fderiv ℝ (fderiv ℝ F) η (Pi.single b X) (Pi.single b' X')| ≤ R.coupling * MS b b' + ν * M₁ b b' + M₂ b b' := by
    have hB := hMS η hη b b' X X' hX hX'
    simp only [hH η hη, add_apply, smul_apply, smul_eq_mul]
    exact abs_mul_add_neg_mul_add_neg_le hx h0 hB (hM₁ η hη b b' X X' hX hX') (hM₂ η hη b b' X X' hX hX')
  change s.HasFullDecay F lam (C + lam)
  refine ⟨smooth, fun η hη v => ?_, ⟨fun b b' => R.coupling * MS b b' + ν * M₁ b b' + M₂ b b',
      entry, fun b b' => ?_, fun b => ?_⟩, fun η hη b X hX => ?_⟩
  · simp only [hH η hη, add_apply, smul_apply, smul_eq_mul]
    have s1 := (abs_le.1 (potentialPiece_abs_fderiv_fderiv_le h1 hρ hrt hη v)).2
    have s2 := (abs_le.1 (potentialPiece_abs_fderiv_fderiv_le h2 hρ hrt hη v)).2
    have hQ : 0 ≤ ∑ b, ‖v b‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have q0 := mul_le_mul_of_nonneg_left (hS.hessian_ge η hη v) hx
    have q1 := calc ν * fderiv ℝ (fderiv ℝ g₁) η v v ≤ ν * (K₁ * ∑ b, ‖v b‖ ^ 2) := mul_le_mul_of_nonneg_left s1 h0
        _ ≤ 1 * (K₁ * ∑ b, ‖v b‖ ^ 2) := mul_le_mul_of_nonneg_right hν (mul_nonneg hK1 hQ)
        _ = K₁ * ∑ b, ‖v b‖ ^ 2 := one_mul _
    nlinarith [mul_le_mul_of_nonneg_right hK hQ, mul_nonneg hxl hQ]
  · have e0 := mul_le_mul_of_nonneg_left (hMSC b b') hx
    nlinarith [(mul_le_mul_of_nonneg_left (hM₁K b b') h0).trans (mul_le_of_le_one_left hK1 hν), hM₂K b b']
  · simp only [add_mul, mul_assoc R.coupling, mul_assoc ν, Finset.sum_add_distrib, ← Finset.mul_sum]
    have r0 := mul_le_mul_of_nonneg_left (hMSr b) hx
    nlinarith [(mul_le_mul_of_nonneg_left (hM₁r b) h0).trans (mul_le_of_le_one_left hK1 hν), hM₂r b]
  · rw [hF η ((hS.smooth η hη).differentiableAt (by norm_num))
      ((h1.smooth η hη).differentiableAt (by norm_num)) ((h2.smooth η hη).differentiableAt (by norm_num))]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have f3 := abs_mul_add_neg_mul_add_neg_le hx h0 (hS.first η hη b X hX)
      (h1.first η hη b X hX) (h2.first η hη b X hX)
    nlinarith [(show ν * K₁ ≤ K₁ by nlinarith)]
end Setting
theorem settingsUniformlyConvex_of_pieces (hCost : CostHessianFloor)
    (hDens : totalDensityPieceBound) (hLogs : LogJacobianIsPotentialPiece) : SettingsUniformlyConvex := by
  obtain ⟨rt₀, hrt₀, hc⟩ := hCost; refine ⟨rt₀, hrt₀, fun T hT hrt => ?_⟩
  obtain ⟨C₁, y₁, hC₁, h1⟩ := hc T hT hrt; obtain ⟨C₂, X₂, hC₂, h2⟩ := hDens T hT
  obtain ⟨C₃, y₃, hC₃, h3⟩ := hLogs T hT; have hlam := lam_pos hT
  let y₄ := (C₂ + C₃) * 16 / T.lam; refine ⟨C₁ + T.lam, max (max y₁ y₃) (max X₂ y₄), by positivity, ?_⟩
  intro y hy R hR n _ hn s hs
  obtain ⟨⟨hyy₁, hyy₃⟩, hyX, hyy₄⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hx₄ := hyy₄.trans hR.le_coupling
  have hx : 0 ≤ R.coupling := le_trans (by unfold y₄; positivity : 0 ≤ y₄) hx₄
  have hK : C₂ + C₃ ≤ R.coupling * T.lam / 16 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr ((div_le_iff₀ hlam).mp hx₄)
  have hρ : 0 ≤ R.ballRadius := hR.step_ballRadius_eq.symm ▸ hT.ballRadius_pos.le
  have hrt' : 0 ≤ R.params.rt := by simpa only [hR.rt_eq] using hT.rt_pos.le
  have S := h1 y hyy₁ R hR n hn s hs; have D := h2 y hyX R hR n hn s hs
  have J := h3 y hyy₃ R hR n hn s hs
  have partHessian (ν : ℝ) (h0 : 0 ≤ ν) (hν : ν ≤ 1) : s.HasFullDecay (s.partPotential ν) T.lam (C₁ + T.lam) := by
    have e : s.partPotential ν = fun η => R.coupling * s.costSum η + -ν * s.totalDensity η +
        -1 * ∑ Y : TorusSite n, s.logJacobian (s.field η) η Y := funext fun η => by
      simp only [ChartSetting.partPotential, ChartSetting.costSum, ChartSetting.totalDensity,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [e]; exact hasFullDecay_cost_sub_pieces S D J hx hlam.le hρ hrt' hK hC₂.le hC₃.le h0 hν
  suffices pot : s.HasFullDecay s.potential T.lam (C₁ + T.lam) from ⟨pot, partHessian⟩
  have e : s.potential = s.partPotential 1 := funext fun η => by
    simp [ChartSetting.potential, ChartSetting.partPotential]
  exact e.symm ▸ partHessian 1 zero_le_one le_rfl
end YangMills.Construction.ClusterExpansionOfAStep
