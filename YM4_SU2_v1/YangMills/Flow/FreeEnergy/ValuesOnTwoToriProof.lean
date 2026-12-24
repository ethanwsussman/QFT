import YangMills.Response.Observables.SeparationAtAStoppingLevel
import YangMills.Flow.FreeEnergy.FlatSettingsAgreeProof
import YangMills.Expansion.Contours.SecondOrderOnMultiplesOfASideProof
import YangMills.Expansion.FreeEnergy.MassOfTheFlow
namespace YangMills.Construction.FreeEnergies
open TorusFields TorusLumps StepSettings StepCosts ShareFamilies WeightedResponses RenormalizationStepParameters ClusterExpansionOfAStep
open StepGas StepLocality FlatTops
private theorem blockActivity_sub_le {T : ParameterAssignment} (hT : T.Admissible) {y x : ℝ} {ρ : StepSetup}
    (hℓ : ρ.params = T.stepParameters y) (hx : 0 ≤ x) (hρx : ρ.coupling = x)
    {S S' m : ℕ} [NeZero S] [NeZero S'] {Y : TorusSite S} {Y' : TorusSite S'}
    (hz : |(coldChartSetting ρ (trivialField S)).blockActivity T.lam Y -
        (coldChartSetting ρ (trivialField S')).blockActivity T.lam Y'| ≤
      Real.exp (-(15 / 16 * T.rt * m / 2 ^ 5)))
    (hg : |ρ.blockDensity S Y (trivialField S) - ρ.blockDensity S' Y' (trivialField S')| ≤
      Real.exp (-(T.gasRate * ρ.coupling) - ρ.params.rt * m / 2 ^ 8))
    (hm : (S : ℝ) / 4 ≤ m) : |blockActivityAtTrivial T.lam ρ S Y - blockActivityAtTrivial T.lam ρ S' Y'| ≤
      2 * Real.exp (-(T.rt * S / 2 ^ 10)) := by
  have hh {K : ℕ} [NeZero K] (B : TorusSite K) :
      ρ.blockDensity K B (trivialField K) = ρ.blockDensityAt B (trivialField K) := by
    simp [StepSetup.blockDensity, NeZero.ne K]
  rw [hh, hh] at hg
  have hrtl : ρ.params.rt = T.rt := by rw [hℓ]; rfl
  rw [hρx, hrtl] at hg
  have hs : T.rt * ((S : ℝ) / 4) ≤ T.rt * m := mul_le_mul_of_nonneg_left hm hT.rt_pos.le
  have e1 : Real.exp (-(15 / 16 * T.rt * m / 2 ^ 5)) ≤ Real.exp (-(T.rt * S / 2 ^ 10)) := by
    exact Real.exp_le_exp.mpr (by linarith only [hs, mul_nonneg hT.rt_pos.le (Nat.cast_nonneg S : (0 : ℝ) ≤ S)])
  have e2 : Real.exp (-(T.gasRate * x) - T.rt * m / 2 ^ 8) ≤ Real.exp (-(T.rt * S / 2 ^ 10)) :=
    Real.exp_le_exp.mpr (by linarith only [hs, mul_nonneg hT.gasRate_pos.le hx])
  unfold blockActivityAtTrivial; rw [add_sub_add_comm, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hz.trans e1) (hg.trans e2))

open scoped BigOperators
/-- Telescope the per-site log discrepancy. Locality compares every pair of cells,
so averaging costs no additional translation-invariance argument. -/
theorem logFlowAtTrivialTwoTori_holds (hHot : HotFactorization) (hSum : LogIntegralEqSumActivity)
    (hF : TrivialFieldSettingsAgree) (hLoc : DensityLocality) (hGas : ColdGasBounds)
    (hCS : ColdChartSettingIsAdmissible) : logFlowAtTrivialTwoTori := by
  obtain ⟨r, hr, h⟩ := AtSmallStepRate.and (AtSmallStepRate.and hLoc hGas) (AtSmallStepRate.and hHot hSum)
  refine ⟨r, hr, fun T hT _ hrt => ?_⟩
  obtain ⟨⟨⟨y₁, k₁⟩, y₂, k₂⟩, ⟨y₄, k₄⟩, y₅, k₅⟩ := h T hT hrt
  obtain ⟨y₃, k₃⟩ := hCS T hT
  obtain ⟨y₆, k₆⟩ := Filter.eventually_atTop.mp (StepFloors.eventually_shift_bounds hT one_pos)
  refine ⟨max (max (max y₁ y₂) (max y₄ y₅)) (max (max y₃ T.floorMin) y₆), fun y hy hSt => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨⟨e₁, e₂⟩, e₄, e₅⟩, ⟨e₃, hfloor⟩, e₆⟩ := hy
  have hL : 2 ≤ T.side := le_trans (by norm_num) hT.L_ge; let b := T.rt * 3 / 2 ^ 10
  have hb₀ : 0 < b := by have := hT.rt_pos; unfold b; positivity
  refine ⟨2 * (((4 : ℕ).factorial : ℝ) * (2 / b) ^ 4) / (1 - Real.exp (-(b / 2))) *
    Real.exp (-(b / 2 * 1)), fun β t hr n n' _ _ hb hb' hnn hside => ?_⟩
  have shift (s : ℕ) (hs : s < t) := (k₆ _ (e₆.trans (hr s hs.le))).2 _ (hSt.at_level hr hs.le).2
  -- Each step increases the interaction range by at most one.
  let r (k : ℕ) := clusterRange (flowCoupling (T.stepParameters y) β (t - k))
  have hscale (k : ℕ) (hk : k < t) : r (k + 1) ≤ n * T.side ^ k := by
    have hs (d : ℕ) (hd : d < t) : r (d + 1) ≤ r d + 1 := by
      have hv := (shift (t - (d + 1)) (by omega)).2.2.1; rwa [show t - (d + 1) + 1 = t - d by omega] at hv
    induction k with
    | zero =>
      refine (hs 0 hk).trans ?_; simpa only [r, Nat.sub_zero, pow_zero, mul_one] using hside
    | succ k ih =>
      refine (hs _ hk).trans ?_; rw [pow_succ, ← mul_assoc]
      have hn : 0 < n * T.side ^ k := Nat.mul_pos (NeZero.pos _) (pow_pos (by omega) _)
      have := Nat.mul_le_mul_left (n * T.side ^ k) hL
      specialize ih (by omega); omega
  let A (m k : ℕ) := Real.log (flowFunctionalAtTrivial (T.stepParameters y) β (t - k) (m * T.side ^ k)) / (m : ℝ) ^ 4
  let D (k : ℕ) := A n k - A n' k
  have hbase (m : ℕ) [NeZero m] : A m t = 0 := by
    simp [A, flowFunctionalAtTrivial, flowFunctional, couplingFlow, wilsonWeight,
      NeZero.ne (m * T.side ^ t), wilsonAction_trivialField]
  have heq : Real.log (flowFunctionalAtTrivial (T.stepParameters y) β t n) / (n : ℝ) ^ 4 -
      Real.log (flowFunctionalAtTrivial (T.stepParameters y) β t n') / (n' : ℝ) ^ 4 = D 0 - D t := by
    simp only [D, hbase]; simp [A]
  rw [heq, ← Finset.sum_range_sub' D t, ← Finset.sum_range_reflect (fun j => D j - D (j + 1)) t]
  refine (Finset.sum_le_sum (fun i hi => ?_)).trans (ResponseInTheExpansion.sum_pow_mul_exp_le
    2 b T.side 1 4 t (by norm_num) hb₀ (by exact_mod_cast hL) le_rfl)
  set k := t - 1 - i
  have hkt : k < t := by have := Finset.mem_range.mp hi; dsimp [k]; omega
  let u := t - (k + 1)
  have hu : u < t := by dsimp [u]; omega
  obtain ⟨hSymm, f, hf, Λ, Dq, Φ, φ, hH⟩ := (hSt.at_level hr hu.le).1
  let R : StepSetup := ⟨T.stepParameters y, u, flowCoupling (T.stepParameters y) β u, flowCoupling
    (T.stepParameters y) β (u + 1), flowFunctional (T.stepParameters y) β u, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩
  have hOn : R.OnParameters T y := ⟨rfl, rfl, rfl, hr u hu.le, ⟨hf, hH⟩, (shift u hu).1, (shift u hu).2.2.1⟩
  have hArr : R.IsSymmetricWeight := hSymm
  have hcold (K : ℕ) : IsCold (9 / 8 * T.threshold) (trivialField K) :=
    TorusFields.isCold_trivialField_of_pos (mul_pos (by norm_num) hT.σ_pos) K
  have chart (m : ℕ) [NeZero m] (hm : T.n₀ ≤ m) := k₃ y e₃ R hOn m hm (trivialField m) (hcold m)
  have hn : T.n₀ ≤ n := (Nat.le_mul_of_pos_left _ (NeZero.pos T.side)).trans hb.2
  have hS₀ : T.n₀ ≤ n * T.side ^ k := hn.trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  have hSS : n * T.side ^ k ≤ n' * T.side ^ k := Nat.mul_le_mul_right (T.side ^ k) hnn
  have logStep (m : ℕ) [NeZero m] (hm : T.n₀ ≤ m) :
    Real.log (flowFunctionalAtTrivial (T.stepParameters y) β (u + 1) m) - Real.log
    (flowFunctionalAtTrivial (T.stepParameters y) β u (m * T.side)) = ∑ Y, blockActivityAtTrivial T.lam R m Y := by
    obtain ⟨hpos, -, hlog⟩ := (k₄ y e₄ R hOn hArr).2 m hm (trivialField m)
      (TorusFields.isCold_trivialField_of_pos hT.σ_pos m)
    have hsumz := k₅ y e₅ R hOn m hm (coldChartSetting R (trivialField m)) (chart m hm)
    unfold coldImageIntegral at hpos hlog
    rw [Real.log_mul (left_ne_zero_of_mul hpos.ne') (right_ne_zero_of_mul hpos.ne'), hsumz] at hlog
    simp only [StepSetup.blockDensity, dite_eq_right (NeZero.ne m)] at hlog
    unfold blockActivityAtTrivial; rw [Finset.sum_add_distrib]
    change Real.log (flowFunctionalAtTrivial (T.stepParameters y) β (u + 1) m) =
      Real.log (flowFunctionalAtTrivial (T.stepParameters y) β u (m * T.side)) + _ + _ at hlog
    linarith only [hlog]
  have step (m : ℕ) [NeZero m] (hm : T.n₀ ≤ m * T.side ^ k) :
      A m k - A m (k + 1) = (T.side : ℝ) ^ (4 * k) * (𝔼 Y, blockActivityAtTrivial T.lam R (m * T.side ^ k) Y) := by
    have hv := logStep _ hm
    have hc : (Fintype.card (TorusSite (m * T.side ^ k)) : ℝ) = ((m * T.side ^ k : ℕ) : ℝ) ^ 4 :=
      by simp [TorusSite, ZMod.card]
    unfold A
    rw [← sub_div, show t - k = u + 1 by dsimp [u]; omega, pow_succ T.side k, ← Nat.mul_assoc, hv,
      Fintype.expect_eq_sum_div_card, hc]
    rw [pow_mul' (T.side : ℝ) 4 k]; have hmpos : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
    push_cast; field_simp
  unfold D; rw [sub_sub_sub_comm, step n hS₀, step n' (hS₀.trans hSS), ← mul_sub]
  rw [one_mul, pow_mul' (T.side : ℝ) 4 k, mul_comm (2 : ℝ), mul_assoc _ 2,
    show b * (T.side : ℝ) ^ k = T.rt * (T.side : ℝ) ^ k * 3 / 2 ^ 10 by unfold b; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sub_le_iff_le_add.mpr (Finset.expect_le Finset.univ_nonempty fun Y _ => ?_)
  refine sub_le_iff_le_add'.mp (Finset.le_expect Finset.univ_nonempty fun Y' _ => ?_)
  apply sub_le_comm.mp
  let S := n * T.side ^ k; let S' := n' * T.side ^ k
  have h4096 : 4096 ≤ S := hT.n₀_ge.trans hS₀
  set m : ℕ := S / 2 - 2 with hm; have hm1 : 2 * m + 2 < S := by omega
  have hm2 : 2 * m + 2 < S' := by omega
  have hrS : R.range ≤ S := hscale k hkt
  have hm16 : 16 * R.frameReach ≤ m := show 16 * (R.range / 2 ^ 11) ≤ m by
    omega
  have agree := hF R S S' m hT.L_odd (by omega) (by omega) hm1 hm2 Y Y'
  have hz := (k₁ y e₁ R hOn S S' hS₀ (hS₀.trans hSS) (coldChartSetting R (trivialField S))
    (coldChartSetting R (trivialField S')) Y Y' m (chart _ hS₀) (chart _ (hS₀.trans hSS))).2 hm16 agree
  have hg' := (k₂ y e₂ R hOn hArr).2.1 S S' hS₀ (hS₀.trans hSS)
    (trivialField S) (trivialField S') Y Y' m hm16 hm1 hm2 (hcold S) (hcold S') (fun _ _ => rfl)
  have hmr : (S : ℝ) / 4 ≤ m := by
    have : S ≤ 4 * m := by omega
    linarith [(show (S : ℝ) ≤ 4 * m by exact_mod_cast this)]
  have hxu := zero_le_one.trans ((hT.fits y hfloor).y₁_ge.trans (hr u hu.le))
  have hfin := blockActivity_sub_le hT (ρ := R) (y := y) rfl (x := flowCoupling (T.stepParameters y) β u) hxu rfl
    (hz.1.trans hz.2) hg' hmr
  dsimp only [S] at hfin; rw [Nat.cast_mul, Nat.cast_pow, mul_comm (n : ℝ), ← mul_assoc] at hfin
  refine (abs_le.mp hfin).2.trans ?_; have := hT.rt_pos
  have hn₃ : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by have := hT.n₀_ge; omega)
  gcongr
end YangMills.Construction.FreeEnergies
