import YangMills.Expansion.Bounds.BondsBelowATorus
import YangMills.Flow.Observables.RestOfAStepAtTheFrameFieldProof
import YangMills.Moments.Correlations.GoodStatesInALimitFieldProof
set_option linter.unusedSectionVars false
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps TwoLevelMixtures BondSums
namespace TwoDecayingFormsBound
variable {n : ℕ} [NeZero n]
private theorem six_mul_bondSiteDist_le (ℓ : StepParameters) (hL : 6 ≤ ℓ.side) {Y : TorusSite n}
    {y : TorusSite (n * ℓ.side)} (hy : parentBlock ℓ.side y = Y)
    (b : TorusBond (n * ℓ.side)) {D : ℕ} (hD : TorusFields.supDist y b.1 ≤ D) : 6 * (bondSiteDist ℓ.side b Y : ℝ) ≤ D + 6 := by
  have h₁ : bondSiteDist ℓ.side b Y ≤ TorusFields.supDist b.1 y / ℓ.side + 1 := by
    unfold bondSiteDist; exact hy ▸ TorusBalls.supDist_parentBlock_le_div_add_one ℓ.side b.1 y
  rw [supDist_comm] at h₁
  have h₂ : TorusFields.supDist y b.1 / ℓ.side ≤ D / 6 :=
    (Nat.div_le_div_right hD).trans (Nat.div_le_div_left hL (by norm_num))
  exact_mod_cast (show 6 * bondSiteDist ℓ.side b Y ≤ D + 6 by omega)
private theorem tripleDiam_le_sum_bondSiteDist (L : ℕ) [NeZero L] (Y : TorusSite n) (c c' : TorusBond n)
    (b b' : TorusBond (n * L)) :
    tripleDiam Y c c' ≤ bondSiteDist L b Y + bondSiteDist L b' Y + bondSiteDist L b c.1 + bondSiteDist L b' c'.1 := by
  have leg (u : TorusBond (n * L)) (v : TorusSite n) : TorusFields.supDist Y v ≤
    bondSiteDist L u Y + bondSiteDist L u v := TorusFields.supDist_triangle_left Y (parentBlock L u.1) v
  have h := TorusFields.supDist_triangle_left c.1 Y c'.1
  simp only [tripleDiam, supportDiam, AbelianSecondOrder.finset_sup_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, supDist_self, supDist_comm c'.1 c.1]
  have h₁ := leg b c.1
  have h₂ := leg b' c'.1; omega
end TwoDecayingFormsBound
open TwoDecayingFormsBound in
theorem twoDecayingFormsSumStatement_holds : twoDecayingFormsSumStatement := fun ℓ hrt hn₁ hodd hL => by
  have hδ : 0 < ℓ.weightRate := div_pos (by positivity) (by norm_num)
  have hL6 : 6 ≤ ℓ.side := by omega
  set δ := ℓ.weightRate with hδd
  set Bs := bondDecaySum ℓ.side δ with hBs; have hBs0 : 0 ≤ Bs := bondDecaySum_nonneg _ _
  have hK0 : 0 ≤ (ℓ.side : ℝ) ^ 4 := by positivity
  have hG0 := ClusterExpansionOfAStep.weightGrowthSup_nonneg ℓ.rt ℓ.n₁
  refine ⟨(ℓ.side : ℝ) ^ 4 * (Real.exp (6 * δ) * Bs ^ 2) * weightGrowthSup ℓ.rt ℓ.n₁,
    mul_nonneg (mul_nonneg hK0 (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))) hG0, ?_⟩
  intro n _ Y c c' e a a' q R R' he ha ha' hq hR hR'
  set G := ℓ.weight (tripleDiam Y c c') with hG
  set E₀ : ℝ := Real.exp (-(2 * δ * (tripleDiam Y c c' : ℝ))) with hE₀
  have hterm (y) (hy : y ∈ sitesInBlocks ℓ.side {Y}) (b b' : TorusBond (n * ℓ.side)) : |R b * q y b b' * R' b'| ≤
      (e * a * a' * Real.exp (6 * δ) * E₀) *
        (Real.exp (-(δ * (bondSiteDist ℓ.side b Y : ℝ))) * Real.exp (-(δ * (bondSiteDist ℓ.side b' Y : ℝ)))) := by
    have hyb : parentBlock ℓ.side y = Y := by simpa [sitesInBlocks] using hy
    set D := tripleDiam y b b' with hD
    have hq₂ : |q y b b'| ≤ e * Real.exp (-(δ * (D : ℝ))) := (hq y hy b b').trans (by
      simpa only [neg_mul] using MirrorDensities.div_weight_le_mul_exp ℓ he D)
    have d₁ := six_mul_bondSiteDist_le ℓ hL6 hyb b (D := D) (MirrorDensities.supDist_le_supportDiam y ![b, b'] 0)
    have d₂ := six_mul_bondSiteDist_le ℓ hL6 hyb b' (D := D) (MirrorDensities.supDist_le_supportDiam y ![b, b'] 1)
    have hn : (tripleDiam Y c c' : ℝ) ≤ bondSiteDist ℓ.side b Y + bondSiteDist ℓ.side b' Y +
        bondSiteDist ℓ.side b c.1 + bondSiteDist ℓ.side b' c'.1 := by
      exact_mod_cast tripleDiam_le_sum_bondSiteDist ℓ.side Y c c' b b'
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul (hR b) hq₂ (abs_nonneg _) (by positivity))
      (hR' b') (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm a _ e _, mul_comm a e, mul_mul_mul_comm (e * a) _ a' _,
      mul_assoc (e * a * a') _ E₀, mul_assoc (e * a * a')]
    apply mul_le_mul_of_nonneg_left _ (by positivity); simp only [hE₀, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left d₁ hδ.le, mul_le_mul_of_nonneg_left d₂ hδ.le,
      mul_le_mul_of_nonneg_left hn hδ.le]
  set K₀ := e * a * a' * Real.exp (6 * δ) * E₀ with hK₀; have hK₀0 : 0 ≤ K₀ := by positivity
  have hsum := sum_exp_neg_bondSiteDist_le ℓ.side hδ n Y
  have hsum0 : 0 ≤ ∑ b : TorusBond (n * ℓ.side), Real.exp (-(δ * (bondSiteDist ℓ.side b Y : ℝ))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hform (y) (hy : y ∈ sitesInBlocks ℓ.side {Y}) : |bilinearEval (q y) R R'| ≤ K₀ * Bs ^ 2 := by
    -- The separated majorant factors as the square of a single bond sum.
    rw [bilinearEval, sq]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hsum hsum hsum0 hBs0) hK₀0)
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b _ => ?_); rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun b' _ => hterm y hy b b')
  have hE : E₀ ≤ weightGrowthSup ℓ.rt ℓ.n₁ / G := by
    exact (DensityExpansion.exp_le_weightGrowthSup_div ℓ hrt hn₁ (tripleDiam Y c c') (2 * (ℓ.rt / 2 ^ 10)) le_rfl :)
  calc _ ≤ ∑ _y ∈ sitesInBlocks ℓ.side {Y}, K₀ * Bs ^ 2 := Finset.sum_le_sum hform
    _ = (ℓ.side : ℝ) ^ 4 * (K₀ * Bs ^ 2) := by simp [BlockPlaces.card_sitesInBlocks_singleton_eq]
    _ = (ℓ.side : ℝ) ^ 4 * (Real.exp (6 * δ) * Bs ^ 2) * (e * a * a') * E₀ := hK₀.symm ▸ (by ring)
    _ ≤ (ℓ.side : ℝ) ^ 4 * (Real.exp (6 * δ) * Bs ^ 2) * (e * a * a') * (weightGrowthSup ℓ.rt ℓ.n₁ / G) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring
end YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
namespace RemainderHessianAux
open TorusFields
variable {n : ℕ} [NeZero n]
variable {N : ℕ} [NeZero N]
/-- Pull a weighted sum through the frame in a single application of the chain rule. -/
theorem pullback_weightedSum {ι : Type} (s : Finset ι) (F : TorusField n → TorusField N)
    (Z : TorusBond N → TorusBond n → ℝ)
    (hz : ∀ g : TorusField N → ℝ, ContDiffThreeAt g (trivialField N) → HasZeroColourDerivative g →
      ∀ c c' : TorusBond n, hessianAtIdentity (fun V => g (F V)) c c' =
        ∑ b, ∑ b', Z b c * hessianAtIdentity g b b' * Z b' c')
    (w : ι → ℝ) {f : ι → TorusField N → ℝ}
    (hs : ∀ z, ContDiffThreeAt (f z) (trivialField N)) (hf : ∀ z, HasZeroColourDerivative (f z))
    (c c' : TorusBond n) : hessianAtIdentity (fun V => ∑ z ∈ s, w z * f z (F V)) c c' =
      ∑ z ∈ s, bilinearEval (fun b b' => w z * hessianAtIdentity (f z) b b') (fun b => Z b c) (fun b => Z b c') := by
  let g := fun W => ∑ z ∈ s, w z * f z W
  have hd {k : ℕ} (d : Fin k → TorusBond N) (X : Fin k → BlockAverages.imaginaryQuaternions) (hk : k ≤ 3) :
      mixedDeriv g (trivialField N) d X = ∑ z ∈ s, w z * mixedDeriv (f z) (trivialField N) d X := by
    refine (ResponseInTheExpansion.iteratedFDeriv_finsetSum_apply s k
      (fun z σ => w z * f z (perturb d X σ (trivialField N))) 0
      (fun z _ => (contDiffAt_const.mul (hs z k d X)).of_le (by exact_mod_cast hk))
      (fun l => Pi.single l 1)).trans (Finset.sum_congr rfl fun z _ => ?_)
    exact ResponseInTheExpansion.TermCalculus.mixedDeriv_const_mul (w z) (f z) _ d X
  have smooth : ContDiffThreeAt g (trivialField N) :=
    fun k d X => ContDiffAt.sum fun z _ => contDiffAt_const.mul (hs z k d X)
  have zero : HasZeroColourDerivative g := fun b =>
    (hd ![b] ![WeightedResponses.unitGenerator] (by decide)).trans
      (Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (hf z b))
  have hess (b b') : hessianAtIdentity g b b' = ∑ z ∈ s, w z * hessianAtIdentity (f z) b b' :=
    hd ![b, b'] ![WeightedResponses.unitGenerator, WeightedResponses.unitGenerator] (by decide)
  refine (hz g smooth zero c c').trans ?_; simp only [hess, bilinearEval, Finset.sum_mul, Finset.mul_sum]
  symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
theorem remainder_error {a b c d p al u l G C₁ C₂ CN Cv E : ℝ}
    (h₁ : |a - b - al * c| ≤ C₂ * u * l / G) (h₂ : |c| ≤ C₁ * l / G)
    (h₃ : |al - 1| ≤ CN * u) (hd : d = b + c) (h₄ : |d - p| ≤ Cv * u * (E * l) / G) :
    |a - p| ≤ (C₂ + CN * C₁ + Cv * E) * u * l / G := by
  have herr := mul_le_mul h₃ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₃); rw [← abs_mul] at herr
  have he : a - d = (a - b - al * c) + (al - 1) * c := hd.symm ▸ (by ring)
  refine (abs_sub_le a d p).trans ?_
  refine he.symm ▸ (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ herr)) h₄).trans_eq ?_
  simp only [div_eq_mul_inv]; ring
end RemainderHessianAux
open TorusFields TorusLumps WeightedResponses StepCosts ShareFamilies BlockAverages ResponseInTheExpansion
  LevelTestFunctions RenormalizationStepParameters
theorem levelShareFamily_eq {a : ℝ} {L u n : ℕ} [NeZero n] (y : TorusSite n) :
    levelShareFamily a L u n y = levelShare a L u Finset.univ y := funext fun W => dif_neg (NeZero.ne n)
/-- A cold response differs from the weighted sum of its three smooth parts by a constant.
The same identity controls its Hessian and every third derivative. -/
theorem response_jet (hc : ColdNearStatement) {R : StepSettings.StepSetup} (A : ResponseSetup R)
    (hA : A.HasControl) {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n)
    (y : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side R.depth n))
    {W : TorusField n} (hW : IsCold R.params.threshold W)
    (hS : ContDiffThreeAt (levelShareFamily R.params.coupling R.params.side R.depth n y) W) :
    ContDiffThreeAt (fun V => A.cold n y V h) W ∧
      ∀ {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), 1 ≤ k → k ≤ 3 →
        mixedDeriv (fun V => A.cold n y V h) W c X = mixedDeriv (responseRemainder A.cold n y h) W c X +
            blockMean R.params.side R.depth n y h *
              (A.coeff * mixedDeriv (levelShareFamily R.params.coupling R.params.side
                R.depth n y) W c X + mixedDeriv (A.siteRemainder n y) W c X) := by
  let m := blockMean R.params.side R.depth n y h
  let sh := levelShareFamily R.params.coupling R.params.side R.depth n y
  let P := fun V => A.coeff * sh V + A.siteRemainder n y V
  let G := fun V => responseRemainder A.cold n y h V + m * P V
  let d := m * (A.siteRemainder n y (trivialField n) - A.cold n y (trivialField n) (constOneWeight _))
  have row := hA.bounds
  have key : ∀ V, IsCold R.params.threshold V → A.cold n y V h = G V - d := fun V hV => by
    have e := row.share_site n hn y V hV; unfold centeredResponse centered at e
    dsimp only [G, P, sh, d, m, responseRemainder]
    rw [levelShareFamily_eq]; linear_combination (blockMean R.params.side R.depth n y h) * e
  have hR := row.remainder.smooth n hn y W hW h
  have hsite := row.site_family.smooth n hn y W hW
  have hP : ContDiffThreeAt P W := fun k c X => (contDiffAt_const.mul (hS k c X)).add (hsite k c X)
  have hG : ContDiffThreeAt G W := fun k c X => (hR k c X).add (contDiffAt_const.mul (hP k c X))
  refine ⟨ResponseSubShare.contDiffThreeAt_congr_of_isCold hc hW key (fun k c X =>
    (hG k c X).sub contDiffAt_const), fun {k} c X h1 h3 => ?_⟩
  rw [ResponseSubShare.mixedDeriv_congr_of_isCold hc hW key c X, DensityExpansion.mixedDeriv_sub_const h1]
  unfold G
  rw [DensityExpansion.mixedDeriv_add (responseRemainder A.cold n y h) (fun V => m * P V) W c X h3
    (hR k c X) (contDiffAt_const.mul (hP k c X)), DensityExpansion.mixedDeriv_const_mul]
  unfold P
  rw [DensityExpansion.mixedDeriv_add (fun V => A.coeff * sh V) (A.siteRemainder n y) W c X h3
    (contDiffAt_const.mul (hS k c X)) (hsite k c X), DensityExpansion.mixedDeriv_const_mul]
theorem remainder_form {Λ : MomentParameters} (S : MomentPoint Λ) (hσ : 0 < Λ.stepParams.threshold)
    {t n : ℕ} [NeZero n] (ht : t ≤ S.data.windowLevel) (hn : Λ.stepParams.n₀ ≤ n)
    (y : TorusSite n) (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)) :
    HasQuadraticFormAtIdentity (responseRemainder (S.resp t).cold n y h) := by
  have row := (S.storedStageOnFlow ht).onFamily.admissible.bounds
  refine InvariantFunctionForm.of_cold_gauge hσ (fun W hW g => ?_)
    (row.remainder.smooth n hn y _ (TermCalculus.isCold_trivialField hσ n) h)
  unfold responseRemainder; erw [row.cold_gauge n hn y g W hW h, row.cold_gauge n hn y g W hW]
theorem abs_quadratic_part_le {u f r B Kc sz lp w : ℝ} (hw : 0 < w) (hK : 0 ≤ Kc) (hu : |u| ≤ sz)
    (hlp : lp ≤ sz) (hf : |f| ≤ B / w) (hr : |r| ≤ Kc * lp / w) : |u * f + r| ≤ (B + Kc) * sz / w := by
  have h1 : |u * f| ≤ sz * (B / w) := by
    rw [abs_mul]; exact mul_le_mul hu hf (abs_nonneg _) ((abs_nonneg _).trans hu)
  have h2 : |r| ≤ Kc * sz / w := hr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlp hK) hw.le)
  calc |u * f + r| ≤ |u * f| + |r| := abs_add_le _ _
    _ ≤ sz * (B / w) + Kc * sz / w := add_le_add h1 h2
    _ = (B + Kc) * sz / w := by ring

attribute [local irreducible] TorusLumps.StepParameters.weight in
/-- The same decomposition bounds the gradient at a cut and the third derivative
in the Taylor remainder. Only the latter incurs the factor 1 / η₃. -/
theorem response_derivative (hC : ColdNearStatement) (hWt : WeightsCloseToBlockMeans)
    {R : StepSettings.StepSetup} (A : ResponseSetup R) (hA : A.HasControl) (hodd : Odd R.params.side)
    (hx : 1 ≤ R.coupling) {Cs : ℝ}
    (hfam : IsCurvatureFamily R.params Cs (levelShareFamily R.params.coupling R.params.side R.depth))
    {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n) (y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side R.depth n)) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3)
    (W : TorusField n) (hW : IsCold R.params.threshold W) :
    ContDiffThreeAt (fun V => A.cold n y V h) W ∧ ∀ (c : Fin k → TorusBond n) X, AreUnitVectors X →
        |mixedDeriv (fun V => A.cold n y V h) W c X| ≤
          let δ := if k = 3 then A.responseParams.η₃ else 1
          (A.responseParams.Kc / δ + 2 * Cs + A.responseParams.Ka / δ) *
            weightNorm R.params.side R.depth h / R.params.weight (supportDiam y c) := by
  obtain ⟨hc, hd⟩ := response_jet hC A hA hn y h hW (hfam.smooth n hn y W hW); refine ⟨hc, fun c X hX => ?_⟩
  let δ := if k = 3 then A.responseParams.η₃ else 1
  have hδ : 0 < δ := by
    unfold δ; split
    · exact hA.params_admissible.η₃_pos
    · exact one_pos
  have hw := WilsonExpansion.weight_pos R.params (supportDiam y c)
  have hu := ((hWt R.params.side hodd R.depth n y).1 h).trans (le_max_left _ (weightLipschitz R.params.side R.depth h))
  have hKc := zero_le_one.trans hA.params_admissible.Kc_ge
  have hR := hA.bounds.remainder.decay n hn y W hW h k c X hk hk' hX
  have hS := hfam.decay n hn y W hW k c X hk hk' hX
  have hsite := hA.bounds.site_family.decay n hn y W hW k c X hk hk' hX
  have hm {a : ℝ} : (if k = 3 then a / A.responseParams.η₃ else a) = a / δ := by
    by_cases he : k = 3 <;> simp [δ, he]
  rw [hm] at hR hsite
  have ha := mul_le_of_le_one_right hA.params_admissible.Ka_nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : (-(1 / 2) : ℝ) ≤ 0))
  have he := hsite.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ha hδ.le) hw.le)
  rw [hd c X hk hk', add_comm (mixedDeriv (responseRemainder A.cold n y h) W c X)]
  change _ ≤ (A.responseParams.Kc / δ + 2 * Cs + A.responseParams.Ka / δ) *
    weightNorm R.params.side R.depth h / R.params.weight (supportDiam y c)
  rw [show A.responseParams.Kc / δ + 2 * Cs + A.responseParams.Ka / δ =
      (2 * Cs + A.responseParams.Ka / δ) + A.responseParams.Kc / δ by ring]
  refine abs_quadratic_part_le hw (div_nonneg hKc hδ.le) hu (le_max_right _ _) ?_ hR
  refine (abs_add_le ..).trans ?_; rw [abs_mul, add_div, mul_div_assoc]
  exact add_le_add (mul_le_mul hA.abs_coeff_le hS (abs_nonneg _) (by norm_num)) he
namespace ClassicalApprox
private theorem rpow_neg_half_le_of_abs_sub_le {x x' B : ℝ} (hx : 400 * B ≤ x) (hx0 : 0 < x) (hx'0 : 0 < x')
    (h : |x' - x| ≤ 2 * B) : x ^ (-(1 / 2) : ℝ) ≤ 1.01 * x' ^ (-(1 / 2) : ℝ) := by
  rw [FiniteInversePowerSums.rpow_neg_half_eq_inv_sqrt hx0,
    FiniteInversePowerSums.rpow_neg_half_eq_inv_sqrt hx'0, inv_eq_one_div, ← div_eq_mul_inv (1.01 : ℝ),
    div_le_div_iff₀ (Real.sqrt_pos.mpr hx0) (Real.sqrt_pos.mpr hx'0), one_mul, Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hx0.le, (abs_le.mp h).2]
variable {n : ℕ} [NeZero n]
private theorem areUnitVectors_unitGenerator : AreUnitVectors ![unitGenerator, unitGenerator] := fun l => by
  fin_cases l <;> exact SingleColourFields.norm_unitGenerator
theorem annihilatesGradients_sub {q q' : BondBilinear n} (h : AnnihilatesGradients q) (h' : AnnihilatesGradients q') :
    AnnihilatesGradients fun b b' => q b b' - q' b b' := fun φ A => by
  have e₁ (B B' : TorusBond n → ℝ) :
      bilinearEval (fun b b' => q b b' - q' b b') B B' = bilinearEval q B B' - bilinearEval q' B B' := by
    simp only [bilinearEval, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [e₁, e₁, (h φ A).1, (h' φ A).1, (h φ A).2, (h' φ A).2]; simp
private theorem pullbackForm_sub (a ρA : ℝ) (L u : ℕ) [NeZero L] (q q' : BondBilinear (n * L)) (c c' : TorusBond n) :
    pullbackForm a ρA L u (fun b b' => q b b' - q' b b') c c' =
      pullbackForm a ρA L u q c c' - pullbackForm a ρA L u q' c c' := by
  simp only [pullbackForm, mul_sub, sub_mul, Finset.sum_sub_distrib]
section Point
variable {Λ : MomentParameters} (S : MomentPoint Λ)
private theorem step_arith {Cb u v p l G : ℝ} (hu : u ≤ 1.01 * v) (hu0 : 0 ≤ u) (hl : 0 ≤ l) (hG : 0 < G)
    (hp : 3 ≤ p) : Cb * u * (p * p * l) / G + p * (2 * |Cb| * u * l) / G ≤ 2 * |Cb| * v * (p * p * l) / G := by
  rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hG.le
  have h1 : Cb * (u * (p * p * l)) ≤ |Cb| * (u * (p * p * l)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2 : u * (p + 2) ≤ 2 * v * p := by nlinarith
  suffices h3 : |Cb| * (p * l) * (u * (p + 2)) ≤ |Cb| * (p * l) * (2 * v * p) by nlinarith
  · exact mul_le_mul_of_nonneg_left h2 (by positivity)
attribute [local irreducible] TorusLumps.StepParameters.weight in
private theorem remainderHessian_near_classical {Cb : ℝ} (hb : RemainderStepBound S Cb) (hc : PullbackFormEstimate Λ.table Λ.floor)
    (hk : ∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (y : TorusSite n)
      (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)),
      AnnihilatesGradients (remainderHessian (S.resp t) n y h) ∧
        AnnihilatesGradients (classicalRemainder S.tower S.resp t n h y))
    (hx : ∀ t, t + 1 ≤ S.data.windowLevel → S.coupling t ^ (-(1 / 2) : ℝ) ≤ 1.01 * S.coupling (t + 1) ^ (-(1 / 2) : ℝ))
    (hx0 : ∀ t ≤ S.data.windowLevel, 0 < S.coupling t) (hL : 9 ≤ Λ.stepParams.side)
    (hρ : ∀ t ≤ S.data.windowLevel, (S.tower.stage t).anchorRadius = Λ.table.ρA) :
    ∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (y : TorusSite n)
      (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)) (b b' : TorusBond n),
      |remainderHessian (S.resp t) n y h b b' - classicalRemainder S.tower S.resp t n h y b b'| ≤
        2 * |Cb| * S.coupling t ^ (-(1 / 2) : ℝ) * weightLipschitz Λ.stepParams.side (S.tower.stage t).depth h /
          Λ.stepParams.weight (tripleDiam y b b') := fun t => by
  induction t with
  | zero =>
    intro h0 n _ hn y h b b'; rw [classicalRemainder, sub_self, abs_zero]
    positivity [((Real.rpow_pos_of_pos (hx0 0 h0) _).le : 0 ≤ S.coupling 0 ^ (-(1 / 2) : ℝ)),
      ResponseInTheExpansion.weightLipschitz_nonneg Λ.stepParams.side (S.tower.stage 0).depth h,
      TermCalculus.weight_pos Λ.stepParams (tripleDiam y b b')]
  | succ t ih =>
    intro ht n _ hn Y h c c'; have ht' : t ≤ S.data.windowLevel := by omega
    have hLpos : 0 < Λ.stepParams.side := by omega
    have hnL : Λ.stepParams.n₀ ≤ n * Λ.stepParams.side := hn.trans (Nat.le_mul_of_pos_right _ hLpos)
    have hu0 : 0 ≤ S.coupling t ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos (hx0 t ht') _).le
    have hl := ResponseInTheExpansion.weightLipschitz_nonneg Λ.stepParams.side (S.tower.stage t).depth h
    have hsz := mul_nonneg (mul_nonneg (show 0 ≤ 2 * |Cb| by positivity) hu0) hl
    have carried := hc (S.tower.stage t).depth n hn Y _ hsz
      (fun y b b' => remainderHessian (S.resp t) (n * Λ.stepParams.side) y h b b' -
        classicalRemainder S.tower S.resp t (n * Λ.stepParams.side) h y b b')
      (fun y _ => ⟨annihilatesGradients_sub (hk t ht' (n * Λ.stepParams.side) hnL y h).1
          (hk t ht' (n * Λ.stepParams.side) hnL y h).2,
        fun b b' => ih ht' (n * Λ.stepParams.side) hnL y h b b'⟩) c c'
    have step := hb t ht n hn Y h c c'
    have hp : (3 : ℝ) ≤ (Λ.stepParams.side : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by positivity)]
      norm_num; exact_mod_cast hL
    have hpp : (Λ.stepParams.side : ℝ) ^ ((1 : ℝ) / 2) * (Λ.stepParams.side : ℝ) ^ ((1 : ℝ) / 2) =
        Λ.stepParams.side := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by positivity)]
    have hlip : weightLipschitz Λ.stepParams.side (S.tower.stage (t + 1)).depth h =
        (Λ.stepParams.side : ℝ) ^ ((1 : ℝ) / 2) * (Λ.stepParams.side : ℝ) ^ ((1 : ℝ) / 2) *
        weightLipschitz Λ.stepParams.side (S.tower.stage t).depth
          (show PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth (n * Λ.stepParams.side)) from h) :=
      hpp.symm ▸ WeightedResponses.weightLipschitz_succ hLpos _
    have ar := step_arith (Cb := Cb) (hx t ht) hu0 hl (TermCalculus.weight_pos Λ.stepParams (tripleDiam Y c c')) hp
    rw [hlip] at step ⊢; refine (abs_sub_le _ _ _).trans ((add_le_add step ?_).trans ar)
    -- The two copies of the classical share cancel before taking absolute values.
    rw [classicalRemainder, ← Finset.sum_sub_distrib, hρ t ht']
    simp only [← pullbackForm_sub, add_sub_add_left_eq_sub]; exact carried
end Point
private theorem abs_remainder_add_le {H u l G aa r al Cn Csh Ka D C Ccl sz : ℝ}
    (hH : |H| ≤ sz) (hl : l ≤ sz) (hu : 0 ≤ u) (hG : 0 < G) (hCcl : 0 ≤ Ccl)
    (hal : |al - 1| ≤ Cn * u) (haa : |aa| ≤ Csh / G) (hr : |r| ≤ Ka * u / G) (hD : |D - C| ≤ Ccl * u * l / G) :
    |D + H * (al * aa + r) - (H * aa + C)| ≤ (Ccl + |Cn| * Csh + Ka) * u * sz / G := by
  rw [show D + H * (al * aa + r) - (H * aa + C) = H * ((al - 1) * aa + r) + (D - C) by ring,
    show (Ccl + |Cn| * Csh + Ka) * u = (|Cn| * Csh + Ka) * u + Ccl * u by ring]
  refine abs_quadratic_part_le hG (mul_nonneg hCcl hu) hH hl ?_ hD
  have h1 := hal.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hu)
  refine (abs_add_le _ _).trans ?_; rw [abs_mul]
  exact (add_le_add (mul_le_mul h1 haa (abs_nonneg _) (by positivity)) hr).trans_eq (by ring)
end ClassicalApprox
attribute [local irreducible] TorusLumps.StepParameters.weight in
open ClassicalApprox RemainderHessianAux in
theorem classicalFormsApproxStatement_holds (hP : WeightedResponses.stepRemainderAtFrameFieldStatement)
    (hV : framesPullbackFormsStatement) (hC : pullbackFormBoundStatement) (hK : classicalFormsAnnihilateClosedStatement)
    (hSh : levelSharesUniformStatement) (hW : WeightsCloseToBlockMeans)
    (hCold : ColdNearStatement) : classicalFormsApproxStatement := by
  classical
  unfold framesPullbackFormsStatement ForAllPoints at hV
  unfold classicalFormsAnnihilateClosedStatement ForAllPoints at hK
  unfold pullbackFormBoundStatement at hC
  unfold levelSharesUniformStatement at hSh
  have all := ForAllParameters.inter hV (ForAllParameters.inter hK
    (ForAllParameters.inter (forAllParameters_of_holdsOnParameters hC) (forAllParameters_of_holdsOnParameters hSh)))
  unfold classicalFormsApproxStatement ForAllPoints ForAllParameters
  intro a ha; obtain ⟨L₁, r₁, p₁, g₁⟩ := hP a ha; obtain ⟨L₂, r₂, C₂', p₂, g₂⟩ := all a ha
  refine ⟨max L₁ L₂, fun c => min (r₁ c) (r₂ c), C₂', fun c => lt_min (p₁ c) (p₂ c), ?_⟩
  intro L hodd hL T hTa hTL hD hCS hOn hrt hCd Kr hFit
  have hL₁ : L₁ ≤ T.side := hTL.symm ▸ (le_max_left _ _).trans hL
  obtain ⟨C₁, _, f₁⟩ := g₁ T hTa hL₁ hD hCS (WeightedResponses.basicColdRegime_of_selected hOn) (hrt.trans (min_le_left _ _))
  obtain ⟨C₂, y₁, f₂⟩ := f₁ Kr
  obtain ⟨y₂, f₃⟩ := g₂ L hodd ((le_max_right _ _).trans hL) T hTa hTL hD hCS hOn
    (hrt.trans (min_le_right _ _)) hCd Kr hFit
  refine ⟨max (max y₁ y₂) (max T.floorMin (400 * T.B)), fun y hy hRt hWy gg hg hgy k _ hk2 hk8 R d hd => ?_⟩
  obtain ⟨⟨hyy₁, hyy₂⟩, hy₂, hy₃⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hy₄ : 1 ≤ y := hD.yC_ge.trans ((le_max_left _ _).trans hy₂)
  obtain ⟨⟨Cv, _, _, _, _, bV⟩, ⟨_, _, _, _, _, bK⟩, bC, Csh, hCsh, bFam⟩ :=
    f₃ y hyy₂ hRt hWy gg hg hgy k hk2 hk8 R d hd
  have hodd' : Odd (T.stepParameters y).side := hD.L_odd
  have hσ : 0 < (T.stepParameters y).threshold := hD.σ_pos
  have hL9 : 9 ≤ (T.stepParameters y).side := (show 9 ≤ 2 ^ 40 by norm_num).trans hD.L_ge
  have hLpos : 0 < (T.stepParameters y).side := by omega
  have hKc : 0 ≤ Kr.Kc := zero_le_one.trans (hFit y).Kc_ge
  let Cs := C₂ + y * C₁ + Cv 0 * (Kr.Kc + 3 * Csh)
  let Ccl := 2 * |Cs|
  refine ⟨fun i => if i = 0 then Kr.Kc / Kr.η₃ + 2 * Csh + Kr.Ka / Kr.η₃
    else if i = 1 then Csh + (Kr.Kc + Ccl) else Ccl + |y| * Csh + Kr.Ka, 1, y, one_pos, le_rfl, ?_⟩
  intro S
  have decay (t) (ht : t ≤ S.data.windowLevel) {n : ℕ} [NeZero n] (hn : (T.stepParameters y).n₀ ≤ n)
      (z : TorusSite n) (h : PlaquetteWeight (fineSide (T.stepParameters y).side (S.tower.stage t).depth n))
      (b b' : TorusBond n) :
      |remainderHessian (S.resp t) n z h b b'| ≤ Kr.Kc * weightLipschitz (T.stepParameters y).side
          (S.tower.stage t).depth h / (T.stepParameters y).weight (tripleDiam z b b') ∧
      |shareHessian (T.stepParameters y).coupling (T.stepParameters y).side (S.tower.stage t).depth z b b'| ≤
          Csh / (T.stepParameters y).weight (tripleDiam z b b') := by
    have st := S.storedStageOnFlow ht
    have hK : (S.resp t).responseParams = Kr := st.params_eq
    have cold := TermCalculus.isCold_trivialField hσ n
    have hr := st.onFamily.admissible.bounds.remainder.decay n hn z _ cold h 2 ![b, b'] ![unitGenerator, unitGenerator]
      (by norm_num) (by norm_num) areUnitVectors_unitGenerator
    have ha := (bFam (S.tower.stage t).depth).1.decay n hn z _ cold 2 ![b, b'] ![unitGenerator, unitGenerator]
      (by norm_num) (by norm_num) areUnitVectors_unitGenerator
    simp only [show ¬ (2 = 3) by norm_num, if_false, hK] at hr
    rw [levelShareFamily_eq] at ha; exact ⟨hr, ha⟩
  -- Compare the transported Hessian once, with the same uniform share bound
  -- used in the classical estimate below.
  have bS : RemainderStepBound S Cs := by
    intro t ht n _ hn Y h c c'; have ht' : t ≤ S.data.windowLevel := by omega
    have st := S.storedStageOnFlow ht'; have row := st.onFamily.admissible.bounds
    have hK : (S.resp t).responseParams = Kr := st.params_eq
    have hxc : (S.tower.stage t).coupling = S.coupling t := st.coupling_eq
    have hnL : (T.stepParameters y).n₀ ≤ n * (T.stepParameters y).side := hn.trans (Nat.le_mul_of_pos_right _ hLpos)
    have cold : IsCold (T.stepParameters y).threshold (trivialField (n * (T.stepParameters y).side)) :=
      TermCalculus.isCold_trivialField hσ _
    set lip := weightLipschitz (T.stepParameters y).side ((S.tower.stage t).depth + 1) h
    set lt₀ := weightLipschitz (T.stepParameters y).side (S.tower.stage t).depth h
    have hw₀ : 0 ≤ lt₀ := ResponseInTheExpansion.weightLipschitz_nonneg _ _ _
    have hw₁ : lip = ((T.stepParameters y).side : ℝ) * lt₀ := WeightedResponses.weightLipschitz_succ hLpos _
    have hlip0 : 0 ≤ lip := by rw [hw₁]; positivity
    have hlt : lt₀ ≤ lip := by
      rw [hw₁]; exact le_mul_of_one_le_left hw₀ (by exact_mod_cast (Nat.succ_le_of_lt hLpos))
    set D : TorusSite (n * (T.stepParameters y).side) → ℝ := fun z =>
      blockMean (T.stepParameters y).side (S.tower.stage t).depth (n * (T.stepParameters y).side) z h -
        blockMean (T.stepParameters y).side ((S.tower.stage t).depth + 1) n Y h with hDdef
    let q (z : TorusSite (n * (T.stepParameters y).side)) : BondBilinear (n * (T.stepParameters y).side) :=
      fun b b' => D z * shareHessian (T.stepParameters y).coupling (T.stepParameters y).side (S.tower.stage t).depth z b b' +
        remainderHessian (S.resp t) (n * (T.stepParameters y).side) z h b b'
    have hFam := (bFam (S.tower.stage t).depth).1
    have sm₁ : ∀ z, ContDiffThreeAt (responseRemainder (S.resp t).cold (n * (T.stepParameters y).side) z h) (trivialField _) :=
      fun z => row.remainder.smooth _ hnL z _ cold h
    have sm₂ (z) : ContDiffThreeAt (levelShare (T.stepParameters y).coupling (T.stepParameters y).side (S.tower.stage t).depth
        Finset.univ z) (trivialField (n * (T.stepParameters y).side)) := by
      rw [← levelShareFamily_eq]; exact hFam.smooth _ hnL z _ cold
    have fr₁ (z) : HasZeroColourDerivative (WeightedResponses.responseRemainder (S.resp t).cold
      (n * (T.stepParameters y).side) z h) := fun b => (remainder_form S hσ ht' hnL z h).1 ![b] ![unitGenerator]
    have fr₂ (z) : HasZeroColourDerivative (StepCosts.levelShare (T.stepParameters y).coupling
        (T.stepParameters y).side (S.tower.stage t).depth Finset.univ z) :=
      fun b => by
        rw [← levelShareFamily_eq (n := n * (T.stepParameters y).side) z]
        exact ColdStepAtMirrorFrames.FlatBondVariation.mixedDeriv_one_zero_of_cold_gauge
          hσ (hFam.gauge _ hnL z) ![b] ![unitGenerator]
    have hyp (z) (hz : z ∈ sitesInBlocks (T.stepParameters y).side {Y}) :
        IsDecayingAbout (T.stepParameters y) ((Kr.Kc + 3 * Csh) * lip) z (q z) := by
      have hD₃ : |D z| ≤ 3 * lip := (hW (T.stepParameters y).side hodd' (S.tower.stage t).depth n Y).2.2 h z hz
      intro b b'; have hG := TermCalculus.weight_pos (T.stepParameters y) (tripleDiam z b b')
      obtain ⟨hr', ha'⟩ := decay t ht' hnL z h b b'
      refine (abs_add_le _ _).trans ((add_le_add
        (show |D z * shareHessian (T.stepParameters y).coupling (T.stepParameters y).side
            (S.tower.stage t).depth z b b'| ≤ 3 * lip * (Csh / (T.stepParameters y).weight (tripleDiam z b b')) from by
          rw [abs_mul]; exact mul_le_mul hD₃ ha' (abs_nonneg _) (by positivity))
        (hr'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlt hKc) hG.le))).trans_eq ?_)
      ring
    have hrest : remainderHessian (S.resp (t + 1)) n Y h c c' =
        hessianAtIdentity (WeightedResponses.responseRemainder (S.resp t).coldStep n Y h) c c' := by
      have hp : (S.resp (t + 1)).cold = (S.resp t).coldStep := S.controlled.cold_succ t ht
      rw [remainderHessian, hp] <;> rfl
    obtain ⟨Z, hz, compare⟩ := bV S t ht n hn
    let F := fun V : TorusField n => coldFieldAboveFrames (S.tower.stage t).toStepSetup V 0
    let s := sitesInBlocks (T.stepParameters y).side {Y}
    have hR := pullback_weightedSum s F Z hz (fun _ => 1) sm₁ fr₁ c c'; simp only [one_mul] at hR
    have hS := pullback_weightedSum s F Z hz D sm₂ fr₂ c c'
    obtain ⟨t₁, t₂⟩ := (f₂ y hyy₁ (S.tower.stage t).toStepSetup (S.resp t) hK st.onFamily st.isSymmetricWeight n hn Y h).2 c c'
    have hpow : (S.tower.stage t).toStepSetup.coupling ^ (-(1 / 2) : ℝ) =
        S.coupling t ^ (-(1 / 2) : ℝ) := congrArg (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) hxc
    rw [hpow] at t₂
    have key₂ := compare Y ((Kr.Kc + 3 * Csh) * lip) (by positivity) q hyp c c'
    refine hrest.symm ▸ remainder_error t₂ t₁ (S.coeff_bound t ht') ?_ key₂
    refine Eq.trans ?_ (congrArg₂ (· + ·) hR hS).symm
    simp only [q, shareHessian, remainderHessian, bilinearEval, add_mul, mul_add, Finset.sum_add_distrib]
    exact add_comm _ _
  intro t ht n _ hn z h
  have st := S.storedStageOnFlow ht; have hK : (S.resp t).responseParams = Kr := st.params_eq
  have hFam := (bFam (S.tower.stage t).depth).1
  refine ⟨fun W hColdW => ?_, fun b b' => ?_⟩
  · have hd := response_derivative hCold hW (S.resp t) st.onFamily.admissible hodd'
      (hy₄.trans st.onFamily.onFamily.le_coupling) hFam hn z h (k := 3) (by decide) le_rfl W hColdW
    rwa [hK] at hd
  have hxy : ∀ j ≤ S.data.windowLevel, y ≤ S.coupling j := S.floor_le_coupling
  have hx0 : ∀ j ≤ S.data.windowLevel, 0 < S.coupling j := fun j hj => by linarith [hxy j hj]
  have hxs (j) (hj : j + 1 ≤ S.data.windowLevel) :
      S.coupling j ^ (-(1 / 2) : ℝ) ≤ 1.01 * S.coupling (j + 1) ^ (-(1 / 2) : ℝ) := by
    exact rpow_neg_half_le_of_abs_sub_le (hy₃.trans (hxy j (by omega))) (hx0 j (by omega))
      (hx0 (j + 1) hj) (S.abs_coupling_succ_sub_le j (by omega))
  have hρ : ∀ j ≤ S.data.windowLevel, (S.tower.stage j).anchorRadius = T.ρA :=
    fun j hj => (S.storedStageOnFlow hj).onFamily.onFamily.anchorRadius_eq
  have hnear := remainderHessian_near_classical S (Cb := Cs) bS bC (fun j hj m _ hm w q =>
    ⟨(remainder_form S hσ hj hm w q).2.2.1, (bK S j hj m hm w q).1⟩) hxs hx0 hL9 hρ t ht n hn z h b b'
  have hG := TermCalculus.weight_pos (T.stepParameters y) (tripleDiam z b b')
  have hu0 : 0 ≤ S.coupling t ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos (hx0 t ht) _).le
  have hu1 : S.coupling t ^ (-(1 / 2) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hy₄.trans (hxy t ht)) (by norm_num)
  have hl0 := ResponseInTheExpansion.weightLipschitz_nonneg (T.stepParameters y).side (S.tower.stage t).depth h
  have row := st.onFamily.admissible.bounds
  have cold : IsCold (T.stepParameters y).threshold (trivialField n) := TermCalculus.isCold_trivialField hσ n
  have hxc : (S.tower.stage t).coupling = S.coupling t := st.coupling_eq
  have hsup := (hW (T.stepParameters y).side hodd' (S.tower.stage t).depth n z).1 h
  obtain ⟨hr, haa⟩ := decay t ht hn z h b b'
  constructor
  · have hCcl0 : 0 ≤ Ccl := by positivity
    have hcl : |classicalRemainder S.tower S.resp t n h z b b'| ≤
        (Kr.Kc + Ccl) * weightLipschitz (T.stepParameters y).side (S.tower.stage t).depth h /
          (T.stepParameters y).weight (tripleDiam z b b') := by
      rw [add_mul, add_div]; rw [abs_sub_comm] at hnear
      exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hnear)).trans (add_le_add hr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCcl0 hu1) hl0) hG.le))
    exact abs_quadratic_part_le hG (add_nonneg hKc hCcl0) (hsup.trans (le_max_left _ _)) (le_max_right _ _) haa hcl
  · have hsplit := (response_jet hCold (S.resp t) st.onFamily.admissible hn z h cold (hFam.smooth n hn z _ cold)).2
      ![b, b'] ![unitGenerator, unitGenerator] (by decide) (by decide)
    rw [levelShareFamily_eq] at hsplit
    have hra := row.site_family.decay n hn z (trivialField n) cold 2 ![b, b'] ![unitGenerator, unitGenerator]
      (by norm_num) (by norm_num) areUnitVectors_unitGenerator
    simp only [show ¬ (2 = 3) by norm_num, if_false, hK, hxc] at hra
    have key := abs_remainder_add_le (Ccl := Ccl) (Cn := y) (Ka := Kr.Ka)
      (sz := weightNorm (T.stepParameters y).side (S.tower.stage t).depth h)
      (hsup.trans (le_max_left _ _)) (le_max_right _ _) hu0 hG (by positivity)
      (S.coeff_bound t ht) haa hra hnear
    unfold responseHessian hessianAtIdentity; rwa [hsplit]
end YangMills.Construction.MomentLaw
