import YangMills.Expansion.Contours.TheHotHalfProof
import YangMills.Expansion.Observables.WilsonWeightHasTheExpansionOfTheResponseProof
noncomputable section
namespace YangMills.Construction.WeightedResponses.AtColdFields
open TorusFields TorusLumps StepSettings RenormalizationStepParameters StepGas StepFloors BlockAverages BlockOffsets
  ColdStepAtMirrorFrames
open ClusterExpansionOfAStep.BlockDensities (mixedDeriv_le_of_locality)
private abbrev InterpolationBound := ClusterExpansionOfAStep.BlockDensities.SmallOrderInterpolation
private def blockCount (R : StepSetup) : ℝ := (R.params.side : ℝ) ^ 4 + 8 * R.params.coupling
section Gas
variable {R : StepSetup} {ch C Cm : ℝ}
private theorem coldCaseGround_admissible {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n) (V : TorusField n) (hV : IsCold
    (9 / 8 * R.params.threshold) V) : (coldCaseGround R V).IsCanonicalGround := Or.inl ⟨hn, hV, rfl, rfl, rfl⟩
private def scoreSum {n : ℕ} [NeZero n] (G : GasGround R n) (Y : TorusSite n) : ℝ := ∑ i : Fin 4, (gasBondScoreShift G
    (bondFrom Y ((0 : Fin 4 → ℤ), i)) + gasBondScoreShift G (bondFrom Y (-(Pi.single i 1 : Fin 4 → ℤ), i)))
private theorem gasTermAtBlock_eq (hodd : Odd R.params.side) {n : ℕ} [NeZero n] (A : ResponseSetup R)
    (G : GasGround R n) (Y : TorusSite n) (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    gasTermAtBlock A G Y h = ∑ o ∈ centredCube R.params.side, gasResponseShift A G (fineSite R.params.side Y 0 o) h +
      R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h * scoreSum G Y := by
  unfold gasTermAtBlock scoreSum
  rw [BlockOffsets.sum_sitesInBlocks hodd Y]; simp only [bondFrom_origin, bondFrom_predecessor]
private structure Inputs (A : ResponseSetup R) (ch C Cm : ℝ) : Prop where
  consts : ClusterExpansionOfAStep.BlockDensities.CouplingBounds R ch C (Cm * blockCount R)
  coupling_pos : 0 < R.params.coupling
  interp : InterpolationBound Cm
  odd : Odd R.params.side
  abs_coeff : |A.coeff| ≤ 2
  close : WeightsCloseToBlockMeans
  gas : GasResponseAt A ch
  smooth : A.GasTermsSmooth C
variable {A : ResponseSetup R}
/-- The same count controls the value, a difference of values and the derivative,
since the block coefficient is fixed under all three operations. -/
private theorem Inputs.block_bound (Gv : Inputs A ch C Cm) {n : ℕ} [NeZero n] (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ℝ) (p : (Fin 4 → ℤ) → E) (s : Fin 4 → E)
    (hp : ∀ o ∈ centredCube R.params.side, ‖p o‖ ≤ e * weightNorm R.params.side R.depth h)
    (hs : ∀ i, ‖s i‖ ≤ 2 * e) : ‖(∑ o ∈ centredCube R.params.side, p o) +
      (R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h) •
        (∑ i, s i)‖ ≤ blockCount R * e * weightNorm R.params.side R.depth h := by
  simpa only [blockCount, Finset.sum_const_zero, add_zero, mul_one] using
    ResponseInTheExpansion.gasBlock_sum_le (A := A) Gv.close Gv.odd Gv.coupling_pos.le
      Gv.abs_coeff Y h (fun _ => 0) 1 1 e (x := p) (z := s)
      (by simpa only [add_zero, one_mul] using hp) (by simpa only [one_mul] using hs)
private theorem Inputs.blockTerm_le (Gv : Inputs A ch C Cm) {n : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n)
    (V : TorusField n) (hV : IsCold (9 / 8 * R.params.threshold) V) (Y : TorusSite n)
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : |gasTermAtBlock A (coldCaseGround R V) Y h| ≤
      blockCount R * Real.exp (-(6 * ch * R.coupling)) * weightNorm R.params.side R.depth h := by
  let e := Real.exp (-(6 * ch * R.coupling))
  obtain ⟨hp, hs⟩ := Gv.gas.1 n (coldCaseGround R V) (coldCaseGround_admissible hn V hV)
  rw [gasTermAtBlock_eq Gv.odd, ← Real.norm_eq_abs]; unfold scoreSum
  refine Gv.block_bound Y h e _ _ (@fun o ho => ?_) (fun i => ?_)
  · rw [Real.norm_eq_abs]
    simpa only [recordedSiteScore_cold, add_zero, one_mul] using! (hp (fineSite R.params.side Y 0 o) h).1
  · rw [Real.norm_eq_abs, two_mul]; exact (abs_add_le _ _).trans (add_le_add (hs _).1 (hs _).1)
private theorem Inputs.blockTerm_smooth (Gv : Inputs A ch C Cm) {n k : ℕ} [NeZero n] (hn : R.params.n₀ ≤ n)
    (Y : TorusSite n) (V : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ)
    (hc : IsCold (9 / 8 * R.params.threshold) (perturb c X τ V))
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    ContDiffAt ℝ 40 (fun τ' => gasTermAtBlock A (coldCaseGround R (perturb c X τ' V)) Y h) τ ∧
      (k ≤ 3 → AreUnitVectors X →
        ‖iteratedFDeriv ℝ 40 (fun τ' => gasTermAtBlock A (coldCaseGround R (perturb c X τ' V)) Y h) τ‖ ≤
          blockCount R * R.coupling ^ C * weightNorm R.params.side R.depth h) := by
  obtain ⟨hp, hs⟩ := Gv.smooth n hn V k c X τ hc
  simp only [gasTermAtBlock_eq Gv.odd,
    ← smul_eq_mul (R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y h)]
  have f1 : ContDiffAt ℝ 40 (fun τ' => ∑ o ∈ centredCube R.params.side, gasResponseShift A
    (coldCaseGround R (perturb c X τ' V)) (fineSite R.params.side Y 0 o) h) τ := ContDiffAt.sum fun o _ => (hp _ h).1
  have f2 : ContDiffAt ℝ 40 (fun τ' => scoreSum (coldCaseGround R (perturb c X τ' V)) Y) τ := by
    unfold scoreSum; exact ContDiffAt.sum fun i _ => (hs _).1.add (hs _).1
  refine ⟨f1.add (f2.const_smul _), fun hk hX => ?_⟩
  rw [fun_iteratedFDeriv_add_apply f1 (f2.const_smul _), iteratedFDeriv_const_smul_apply' f2]; unfold scoreSum
  rw [iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := 40) (fun o _ => (hp (fineSite R.params.side Y 0 o) h).1),
    iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := 40) (fun i _ =>
      (hs (bondFrom Y (0, i))).1.add (hs (bondFrom Y (-Pi.single i 1, i))).1)]
  refine Gv.block_bound Y h (R.coupling ^ C) _ _ (fun o _ => ?_) fun i => ?_
  · exact (hp _ h).2 hk hX
  · rw [fun_iteratedFDeriv_add_apply (hs _).1 (hs _).1, two_mul]
    exact (norm_add_le _ _).trans (add_le_add ((hs _).2 hk hX) ((hs _).2 hk hX))
private theorem Inputs.deriv_sub_le (Gv : Inputs A ch C Cm) {n n' k : ℕ} [NeZero n] [NeZero n']
    (hn : R.params.n₀ ≤ n) (hn' : R.params.n₀ ≤ n') (Y : TorusSite n) (Y' : TorusSite n')
    {V : TorusField n} {V' : TorusField n'} (hV : IsCold R.params.threshold V) (hV' : IsCold R.params.threshold V')
    (hk : k ≤ 3) (c : Fin k → TorusBond n) (c' : Fin k → TorusBond n')
    {X X' : Fin k → imaginaryQuaternions} (hX : AreUnitVectors X) (hX' : AreUnitVectors X')
    (h : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n))
    (h' : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n'))
    (hle : weightNorm R.params.side R.depth h' ≤ weightNorm R.params.side R.depth h)
    (m M : ℕ) (hM : M ≤ 2 * m + 4) (hw : WeightsAgreeAt R.params.side (R.depth + 1) Y Y' h h')
    (hag : 1 ≤ m → 2 * m + 2 < n ∧ 2 * m + 2 < n' ∧
      ∀ τ, FieldsAgreeNear (perturb c X τ V) (perturb c' X' τ V') Y Y' m) :
    |mixedDeriv (fun U => gasTermAtBlock A (coldCaseGround R U) Y h) V c X -
      mixedDeriv (fun U => gasTermAtBlock A (coldCaseGround R U) Y' h') V' c' X'| ≤
        Real.exp (-(ch * R.coupling / 2)) * weightNorm R.params.side R.depth h / R.params.weight M := by
  have hσ := Gv.consts.threshold_pos
  have hc := Gv.consts.isCold_perturb_ball V hV hk c X hX
  have hc' := Gv.consts.isCold_perturb_ball V' hV' hk c' X' hX'
  have G (τ) (ht) := Gv.blockTerm_smooth hn Y V c X τ (hc τ ht) h
  have G' (τ) (ht) := Gv.blockTerm_smooth hn' Y' V' c' X' τ (hc' τ ht) h'
  have hK : 0 < blockCount R := by unfold blockCount; positivity [Gv.coupling_pos]
  have hxC : 0 < R.coupling ^ C := Real.rpow_pos_of_pos (by linarith [Gv.consts.one_le_coupling]) _
  unfold mixedDeriv
  refine ClusterExpansionOfAStep.BlockDensities.mixed_sub_le_of_supNorm
    (fun u hu => by
      simpa only [show 1 / 2 * (ch * R.coupling) = ch * R.coupling / 2 by ring] using Gv.consts.scaled_interpolation_bound
        Gv.interp hK hk u hu m M hM _ (1 / 2) (weightNorm_nonneg _ _ h) (by norm_num))
    (by omega) (by positivity) (fun τ ht => (G τ ht).1) (fun τ ht => (G' τ ht).1)
    (fun τ ht => (G τ ht).2 hk hX) (fun τ ht => (G' τ ht).2 hk hX') ?_ ?_
  · have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ blockCount R * R.coupling ^ C by positivity)
    linarith only [hmul, show 0 ≤ blockCount R * R.coupling ^ C * weightNorm R.params.side R.depth h from
      mul_nonneg (by positivity) (weightNorm_nonneg _ _ h)]
  intro τ ht; let U := perturb c X τ V; let U' := perturb c' X' τ V'
  have hW := weightNorm_nonneg R.params.side R.depth h
  by_cases hm : 16 * R.frameReach < m
  case neg =>
    have he := Gv.consts.size_le m (not_lt.mp hm)
    have second := (Gv.blockTerm_le hn' U' (hc' τ ht) Y' h').trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have rate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK.le) hW
    exact (abs_sub _ _).trans (by linarith only [Gv.blockTerm_le hn U (hc τ ht) Y h, second, rate])
  obtain ⟨hs, hs', ha⟩ := hag (by omega)
  obtain ⟨hr, hcontact⟩ := Gv.gas.2 n n' (coldCaseGround R U) (coldCaseGround R U') Y Y' m
    (coldCaseGround_admissible hn U (hc τ ht)) (coldCaseGround_admissible hn' U' (hc' τ ht))
    (coldCaseGround_agree U U' Y Y' m hs hs' (ha τ)) hm.le
  have hmean := AgreeingWeightsProof.blockMean_eq_of_weightsAgreeAt Gv.odd (R.depth + 1) Y Y' h h' hw
  change |gasTermAtBlock A (coldCaseGround R U) Y h - gasTermAtBlock A (coldCaseGround R U') Y' h'| ≤ _
  rw [gasTermAtBlock_eq Gv.odd, gasTermAtBlock_eq Gv.odd, ← hmean, add_sub_add_comm,
    ← mul_sub, ← Finset.sum_sub_distrib, scoreSum, scoreSum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
  let e := Real.exp (-(2 * ch * R.coupling) - R.params.rt * m / 2 ^ 8)
  have he : e ≤ 2 * Real.exp (-(ch * R.coupling) - R.params.rt * m / 2 ^ 8) :=
    (Real.exp_le_exp.mpr (show -(2 * ch * R.coupling) - R.params.rt * m / 2 ^ 8 ≤
        -(ch * R.coupling) - R.params.rt * m / 2 ^ 8 by linarith [Gv.consts.one_le_gasRate_mul])).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))
  refine (Gv.block_bound Y h e _ _ ?_ ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK.le) hW)
  · intro o ho; rw [Real.norm_eq_abs]
    have hro := (hr o ho h h' (AgreeingWeightsProof.weightsAgreeAt_fineSite Gv.odd R.depth Y Y' h h' hw ho)).1
    rwa [recordedSiteScore_cold, add_zero, one_mul] at hro
  · intro i; rw [Real.norm_eq_abs, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hcontact (0, i) (Or.inl rfl)).1
      (hcontact (-Pi.single i 1, i) (Or.inr rfl)).1)
end Gas
open ClusterExpansionOfAStep.BlockDensities (isCold_nine_eighths)
theorem gasTermAtColdFields_holds (hG : GasResponseBounds) (hD : GasTermsOfResponseSmooth)
    (hW : WeightsCloseToBlockMeans) (hI : LandauKolmogorovMultivariateAtZero) : GasTermAtColdFields := by
  obtain ⟨Cm, hCm, hInt⟩ := ClusterExpansionOfAStep.BlockDensities.exists_smallOrderInterpolation hI
  refine AtSmallStepRate.mono (AtSmallStepRate.and hG hD) ?_
  rintro T hT ⟨h1, h3⟩ K; obtain ⟨ya, ha⟩ := h1 K; obtain ⟨C, yc, hC, hc⟩ := h3 K
  obtain ⟨yf, hf⟩ := StepFloors.eventuallyAbove T hT (C + 1) 1 (by linarith) one_pos
  let D := (T.side : ℝ) ^ 4 + 8 * T.coupling
  let K₁ := Cm * D * (2 / (T.threshold / 2 ^ 11) ^ 3 + 8) * (2 + 4 / T.n₁) ^ 16000 * Real.exp (T.rt / 2 ^ 8)
  refine ⟨max (max ya yc) (max yf (max K₁ 1)), fun y hy R A hAK hAt hArr => ?_⟩
  simp only [max_le_iff] at hy; obtain ⟨⟨hya, hyc⟩, hyf, hyK, hy1'⟩ := hy
  have hOn := hAt.onFamily; have hx := hOn.le_coupling
  have hd : blockCount R = D := by unfold blockCount; rw [hOn.params_eq]; rfl
  have hD : 0 < D := by unfold D; positivity [hT.a_ge]
  have N := ClusterExpansionOfAStep.BlockDensities.couplingBounds_of_admissible T hT R y hOn.params_eq
    C (Cm * D) hC (mul_pos hCm hD) (hy1'.trans hx) (hyK.trans hx) (hf R.coupling (hyf.trans hx))
  have hodd : Odd R.params.side := hOn.side_eq.symm ▸ hT.L_odd
  have Gv : Inputs A T.gasRate C Cm :=
    { consts := by rw [hd]; exact N
      coupling_pos := by rw [hOn.params_eq]; exact one_pos.trans_le hT.a_ge
      interp := hInt
      odd := hodd
      abs_coeff := hAt.admissible.abs_coeff_le
      close := hW
      gas := ha y hya R A hAK hAt
      smooth := hc y hyc R A hAK hAt hArr }
  refine ⟨fun n _ hn Y V hV h => ⟨?_, @fun k c X h1 hk hX => ?_⟩, ?_⟩
  · intro k c X
    have h0 : IsCold (9 / 8 * R.params.threshold) (perturb c X (0 : Fin k → ℝ) V) := by
      exact (@perturb_zero _ k c X V).symm ▸ isCold_nine_eighths Gv.consts.threshold_pos V hV
    exact (Gv.blockTerm_smooth hn Y V c X 0 h0 h).1.of_le (by norm_num)
  · refine mixedDeriv_le_of_locality (fun U => gasTermAtBlock A (coldCaseGround R U) Y h)
      V Y c X h1 hX fun m X' hm hX' hag => ?_
    exact Gv.deriv_sub_le hn hn Y Y hV hV hk c c hX hX' h h le_rfl m _ hm (fun _ _ _ _ _ => rfl)
      fun hm₀ => ⟨(hag hm₀).1, (hag hm₀).1, (hag hm₀).2⟩
  · intro n n' _ _ hn hn' Y Y' V V' m hs hs' hV hV' hag h h' hw hle k b X hk hb hX
    exact Gv.deriv_sub_le hn hn' Y Y' hV hV' (by omega) (fun l => bondFrom Y (b l))
      (fun l => bondFrom Y' (b l)) hX hX h h' hle m m (by omega) hw fun _ =>
        ⟨hs, hs', fun τ =>
          ClusterExpansionOfAStep.BlockDensities.fieldsAgreeNear_perturb b X τ V V' Y Y' m hs hs' hb hag⟩
end YangMills.Construction.WeightedResponses.AtColdFields
end
