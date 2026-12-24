import YangMills.Expansion.FreeEnergy.ActionOfAColdFieldProof
import YangMills.Expansion.Observables.CalculusOfTheParts
namespace YangMills.Construction.ResponseInTheExpansion.ResponseReturns
open TorusFields TorusLumps StepSettings RenormalizationStepParameters WeightedResponses TopLevelSites StepCosts
theorem abs_centeredResponse_le_of_cold {ℓ : _root_.YangMills.Construction.TorusLumps.StepParameters} {K : ResponseParameters} {t : ℕ} {x al : ℝ}
    {P : ColdResponse ℓ.side (t + 1)} {Ra Rb : LocalDensity} (hW : WeightsCloseToBlockMeans) (hfit : ℓ.Admissible)
    (hK : K.Admissible ℓ) (hcl : ColdResponseBounds ℓ K (t + 1) x al P Ra Rb) (hal : |al| ≤ 3)
    (hσ1 : ℓ.threshold ≤ 1) (hsmall : K.Ka * x ^ (-(1 / 2) : ℝ) ≤ 1 / 4)
    (hshare : ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ (y : TorusSite n) (V : TorusField n), IsCold ℓ.threshold V →
      |levelShare ℓ.coupling ℓ.side (t + 1) Finset.univ y V| ≤ K.N₀) {n : ℕ} [NeZero n] (hn : ℓ.n₀ ≤ n)
    (Y : TorusSite n) (V : TorusField n) (hV : IsCold ℓ.threshold V) (h : PlaquetteWeight (fineSide ℓ.side (t + 1) n)) :
    |centeredResponse P n Y V h| ≤ (K.C₀ - 1) * weightNorm ℓ.side (t + 1) h := by
  have hn2 : 2 * 0 + 2 < n := by have := hfit.n₀_ge; omega
  have hfl := TorusFields.isCold_trivialField_of_pos hfit.σ_pos n
  have hag := fieldsAgreeNear_zero V (trivialField n) Y
  have e₀ : centeredResponse P n Y V h = centeredRemainder P n Y h V +
      blockMean ℓ.side (t + 1) n Y h * centeredResponse P n Y V (constOneWeight _) := by
    simp only [centeredResponse, centeredRemainder, responseRemainder]; ring
  have hr := hcl.remainder.compare n hn Y V (trivialField n) 0 hn2 hV hfl hag h 0 (fun l => l.elim0)
    (fun l => l.elim0) (by omega) (fun l => l.elim0) (fun l => l.elim0)
  rw [_root_.YangMills.SharedProofs.mixedDeriv_zero_order, _root_.YangMills.SharedProofs.mixedDeriv_zero_order, TorusLumps.StepParameters.weight_zero, div_one] at hr
  have hr0 : centeredRemainder P n Y h (trivialField n) = 0 := by simp [centeredRemainder]
  rw [hr0, sub_zero] at hr
  have ha := abs_centered_of_flat_comparison
    (hcl.site_family.local_density n n hn hn Y Y V (trivialField n) 0 hn2 hn2 hV hfl)
  rw [TorusLumps.StepParameters.weight_zero, div_one] at ha
  have hsz0 := weightNorm_nonneg ℓ.side (t + 1) h
  have hhat : |blockMean ℓ.side (t + 1) n Y h| ≤ weightNorm ℓ.side (t + 1) h :=
    (((hW ℓ.side hfit.L_odd (t + 1) n Y).1 h)).trans (le_max_left _ _)
  have hlip : weightLipschitz ℓ.side (t + 1) h ≤ weightNorm ℓ.side (t + 1) h := le_max_right _ _
  have hKc : 0 ≤ K.Kc := by linarith [hK.Kc_ge]
  have hN := hK.N₀_nonneg
  have hone' : |centeredResponse P n Y V (constOneWeight _)| ≤ 3 * K.N₀ + 1 / 4 := by
    refine (hcl.share_site n hn Y V hV).symm ▸ (abs_add_le _ _).trans ?_; rw [abs_mul]
    exact add_le_add (mul_le_mul hal (hshare n hn Y V hV) (abs_nonneg _) (by norm_num)) (ha.trans hsmall)
  refine e₀.symm ▸ (abs_add_le _ _).trans ?_; rw [abs_mul]
  refine (add_le_add (hr.trans (mul_le_mul_of_nonneg_left hlip hKc))
    (mul_le_mul hhat hone' (abs_nonneg _) hsz0)).trans ?_
  rw [mul_comm (weightNorm _ _ _), ← add_mul, hK.C₀_eq]
  exact mul_le_mul_of_nonneg_right (by linarith [hfit.a_ge, hK.Kc_ge]) hsz0
theorem mul_rpow_neg_three_halves_le_one {x Cs : ℝ} (hx : 1 ≤ x) (hC : Cs ≤ x) : Cs * x ^ (-(3 / 2) : ℝ) ≤ 1 := by
  have h0 : 0 < x := by linarith
  have h1 : x ^ (-(3 / 2) : ℝ) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc Cs * x ^ (-(3 / 2) : ℝ) ≤ x * x⁻¹ := mul_le_mul hC h1 (Real.rpow_nonneg h0.le _) h0.le
    _ = 1 := mul_inv_cancel₀ h0.ne'
theorem responseReturns (hCold : coldResponseCoefficient) (hHot : hotRegimeStepStatement)
    (hCar : StepResponseIsometryInvariant) (hW : WeightsCloseToBlockMeans)
    (hCI : ImageColdExpansion.ImageHasColdExpansion) (hSt : ClusterExpansionOfAStep.CoarseStatesFormHullExpansion)
    (hD : ImageDensities.ImageHasHullExpansion) (hReg : ClusterExpansionOfAStep.ImageHasHullExpansionRegularity)
    (hP : ClusterExpansionOfAStep.ImageHasHullExpansionPrice) :
    responseReturnsStatement := fun a ha => by
  obtain ⟨L₁, r₁, hr₁, g₁⟩ := hCold a ha
  obtain ⟨r₂, hr₂, g₂⟩ := atEveryControlledStep_and hHot hCar
  obtain ⟨⟨r₄, hr₄, g₄⟩, ⟨r₅, hr₅, g₅⟩⟩ := hCI, hD
  obtain ⟨r₆, hr₆, g₆⟩ := AtSmallStepRate.and hP hReg
  refine ⟨L₁, fun c => min (r₁ c) (min (r₂ c) (min (r₄ c) (min (r₅ c) (r₆ c)))), fun c =>
    lt_min (hr₁ c) (lt_min (hr₂ c) (lt_min (hr₄ c) (lt_min (hr₅ c) (hr₆ c)))), fun T hTa hLT hT hCS hOn hrt M => ?_⟩
  simp only [le_min_iff] at hrt; obtain ⟨t₁, t₂, t₄, t₅, t₆⟩ := hrt
  obtain ⟨C₁, C₂, C₃, g₁⟩ := g₁ T hTa hLT hT hCS hOn t₁
  obtain ⟨-, -, -, -, -, -, -, hNpos, -⟩ := id hT.chain
  set Kc : ℝ := max (max M C₁) 1 with hKc
  let K₀ : ResponseParameters :=
    { η₃ := T.η₃, N₀ := T.N 0, nr := 0, Kc := Kc, C₀ := 12 + 40 * T.coupling + 8 * T.N 0 + 2 * Kc,
      s₁ := 2 * (T.side : ℝ) ^ 4 * (12 + 40 * T.coupling + 8 * T.N 0 + 2 * Kc + 2) + 40 * T.coupling,
      Ka := max C₂ 1, Kb := max C₃ 1, Cstar := 0 }
  have hFit (y : ℝ) : K₀.Admissible (T.stepParameters y) := ⟨hT.η₃_pos, hT.η₃_le, rfl, (hNpos 0).le, le_max_right _ _,
    rfl, rfl, le_trans zero_le_one (le_max_right _ _), le_trans zero_le_one (le_max_right _ _), le_rfl⟩
  refine ⟨K₀, (le_trans (le_max_left _ _) (le_max_left _ _)), rfl, rfl, hFit, ?_⟩
  obtain ⟨Cs, y₁, hCs, g₁⟩ := g₁ K₀ (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _) (le_max_left _ _)
  obtain ⟨y₂, g₂⟩ := g₂ T hT t₂ K₀; obtain ⟨y₄, g₄⟩ := g₄ T hT hCS t₄
  obtain ⟨y₅, g₅⟩ := g₅ T hT hCS t₅; obtain ⟨⟨y₆, g₆⟩, y₇, g₇⟩ := g₆ T hT t₆
  have hCpos : (0 : ℝ) < 2 ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17 := by positivity
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove T hT _ 1 hCpos one_pos
  refine ⟨(⌈Cs⌉₊ : ℝ), max (max (max (max y₁ y₂) y₄) (max (max y₅ y₆) (max y₇ yF)))
    (max T.floorMin (max (Cs + 1) ((4 * K₀.Ka) ^ 2 + 200 * T.B + 1))), Nat.cast_nonneg _,
    fun y hy R A hL hK hA hArr hmv => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨⟨e₁, e₂⟩, e₄⟩, ⟨e₅, e₆⟩, e₇, e₈⟩, hy0, hyC, hyK⟩ := hy
  have hon := hA.onFamily; have hℓ : R.params = T.stepParameters y := hon.params_eq
  have hresp := hA.admissible; have hfit : R.params.Admissible := hℓ.symm ▸ hT.fits y hy0
  have hKf : A.responseParams.Admissible R.params := hresp.params_admissible
  have hmov := hA.abs_sub_le
  have hmovB : |R.nextCoupling - R.coupling| ≤ 2 * R.params.B := by rwa [hℓ]
  have hxy := hon.le_coupling
  have hsq₀ := sq_nonneg (4 * K₀.Ka); have hB := hT.B_ge
  have hx1 : 1 ≤ R.coupling := by linarith
  have hx0 : 0 < R.coupling := by linarith
  have hforms := ImageDensities.wellPosed_of_floor hT hy0 (by linarith) hon hmov hArr
    (hyF R.coupling (e₈.trans hon.le_coupling))
  have hframes := hon.coldChainFits hT; have hdi := g₅ y e₅ R hon hforms hmv hmovB hL
  have hpr := g₆ y e₆ R hon hforms hmv hmovB hL
  have hx' := hA.nextCoupling_le (by linarith only [hxy, hyK, hsq₀])
  have hhull := hullExpansion_of_parts (hSt R hforms hframes hL) hdi (g₇ y e₇ R hon hforms hx' hL) hpr
  have hcoldX : ColdExpansion R.params (R.depth + 1) R.nextCoupling (kernelImage R.params R.coupling R.functional)
      (R.renormalizedDensity T.lam) := hmv.symm ▸ (g₄ y e₄ R hon hArr).1
  obtain ⟨al', hal', Ra, Rb, hcl⟩ := g₁ y e₁ R A hK hA hArr; obtain ⟨hot, car⟩ := g₂ y e₂ R A hK hA
  obtain ⟨hprice, hshape, hforget, hsizeI⟩ := hot hforms hmv hL; obtain ⟨c₂, c₃⟩ := car hL hArr
  have hal3 : |al'| ≤ 3 := by
    have h₁ := hal'.trans (mul_rpow_neg_three_halves_le_one hx1 (by linarith))
    linarith [hresp.abs_coeff_le, abs_sub_abs_le_abs_sub al' A.coeff]
  have hmv2 := abs_le.mp hmov; have hx'0 : 0 < R.nextCoupling := by linarith [hmv2.1]
  have hsmall : A.responseParams.Ka * R.nextCoupling ^ (-(1 / 2) : ℝ) ≤ 1 / 4 := by
    refine hK.symm ▸ ColdResponseCoefficient.mul_rpow_neg_half_le_quarter hx'0 ?_; linarith [hmv2.1]
  have hcl' : ColdResponseBounds R.params A.responseParams (R.depth + 1) R.nextCoupling al' A.coldStep Ra Rb :=
    hK.symm ▸ hcl
  have hσ1 : R.params.threshold ≤ 1 := hℓ.symm ▸ hT.σ_one
  have hshare : ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n → ∀ (z : TorusSite n) (V : TorusField n),
      IsCold R.params.threshold V →
      |levelShare R.params.coupling R.params.side (R.depth + 1) Finset.univ z V| ≤ A.responseParams.N₀ := by
    intro n _ hn z V hV; rw [hA.N₀_eq]; rw [hℓ] at hn hV ⊢
    obtain ⟨h₁, h₂⟩ := ColdFieldAction.levelShare_bounds_of_cold hT R.depth hn hT.σ_pos le_rfl hV z
    erw [abs_of_nonneg h₁]
    exact h₂.trans (mul_le_of_le_one_right (hNpos 0).le (pow_le_one₀ hT.σ_pos.le hT.σ_one))
  have hsize : StepSizeBounds A hL := hsizeI fun n _ hn Y V hV h =>
    abs_centeredResponse_le_of_cold hW hfit hKf hcl' hal3 hσ1 hsmall hshare hn Y V hV h
  refine ⟨⟨hcoldX, hhull, hprice⟩, nextCoeff_of_cost ?_ hx0.le⟩
  exact ⟨al', hal'.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil Cs) (Real.rpow_nonneg hx0.le _)), Ra, Rb,
    { toResponseShape := hshape, toResponseDecayBounds := hforget, toResponseSizeBounds := hsize,
      mass_carried := c₂, cold_carried := c₃, toColdResponseBounds := hcl' }⟩
end YangMills.Construction.ResponseInTheExpansion.ResponseReturns
