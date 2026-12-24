import YangMills.Moments.Correlations.CoordinatesOfTheGaussianChainProof
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open BlockAverages ColdStepAtMirrorFrames TorusFields WeightedResponses TorusLumps StepCosts
open TopLevelSites TorusFrame ExponentialSums RenormalizationStepParameters
namespace ResponseContraction
open CurvatureMoments (curlVector curlVector_apply eLpNorm_curlNorm)
open scoped Classical
private theorem abs_curl_responseKernel_le {a ρA del C₃ C₄ : ℝ} {L L₃ L₄ : ℕ} [NeZero L]
    (hodd : Odd L) (h3 : L₃ ≤ L) (h4 : L₄ ≤ L) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hS : ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide →
      L₃ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B →
      ∀ (Y : F.Cell) (p : F.Site F.depth) (e : Fin 4 × Fin 4), e ∈ orientedPlanes →
        cellSupDist (enclosingCell p) Y ≤ 2 → |plaquetteCurl (B F.depth) p e.1 e.2| ≤
          C₃ * (F.blockSide : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (chainEnergyOnCells a B (cellBall Y 24)))
    (hE : ∀ (F : BlockFrame) (c : F.Site F.top × Fin 4) (B : FormChain F), Odd F.blockSide →
      L₄ ≤ F.blockSide → IsLargeCubicTorus F → IsFlatChain a c B → ∀ (z : F.Cell) (r : ℕ), r ≤ 24 →
        chainEnergyOnCells a B (cellBall z r) ≤ C₄ * Real.exp (-(2 * del * cellSupDist z c.1)))
    (hT : ∀ (F : BlockFrame) (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions), F.blockSide = L →
      IsLargeCubicTorus F → ‖X‖ = 1 →
        ∃ B : FormChain F, IsFlatChain a b B ∧ IsAxialResponse b B (minimizerResponse a ρA b X))
    (u n : ℕ) [NeZero n] (hn : 64 ≤ n) (c : TorusBond n) (p : OrientedPlaquette (n * L)) :
    |curl (fun b => responseKernel a ρA L u b c) p.1| ≤
      C₃ * Real.sqrt C₄ * (L : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(del * TorusFields.supDist (parentBlock L p.1.1) c.1)) := by
  have hcub : IsLargeCubicTorus (torusFrame L u n) := ⟨n, hn, fun _ => rfl⟩
  obtain ⟨B, hf, ht⟩ := hT (torusFrame L u n) (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1,
    c.2) unitGenerator rfl hcub TrivialHessian.norm_unitGenerator
  obtain ⟨⟨x, i, j⟩, hij⟩ := p
  have hij' : i < j := hij
  have hper : ∀ k, (torusFrame L u n).period (torusFrame L u n).depth k = n * L :=
    fun k => period_depth_of_extent (F := torusFrame L u n) (n := n) (fun _ => rfl) k
  set x' := torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth x with hx'
  have e1 : curl (fun b => responseKernel a ρA L u b c) (x, i, j) =
      plaquetteCurl (minimizerResponse (F := torusFrame L u n) a ρA
        (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1, c.2) unitGenerator) x' i j := by
    simp only [curl, plaquetteCurl, responseKernel]; rw [torusSiteInFrame_step hper, torusSiteInFrame_step hper]
  have hmem : (i, j) ∈ orientedPlanes := by simp [orientedPlanes, hij']
  have e2 := ht.curl_eq x' (i, j) hmem
  have hself : cellSupDist (enclosingCell x') (enclosingCell x') ≤ 2 := by simp [cellSupDist]
  have hs := hS (torusFrame L u n) _ B hodd h3 hcub hf (enclosingCell x') x' (i, j) hmem hself
  have he := hE (torusFrame L u n) _ B hodd h4 hcub hf (enclosingCell x') 24 le_rfl
  have ed : cellSupDist (enclosingCell x') (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top c.1) =
      TorusFields.supDist (parentBlock L x) c.1 := by
    have : NeZero (n * (torusFrame L u n).blockSide) := (inferInstance : NeZero (n * L))
    have e3 : enclosingCell x' = torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top (parentBlock L x) :=
      enclosingCell_torusSiteInFrame (F := torusFrame L u n) (n := n) (fun _ => rfl) x
    rw [e3, cellSupDist_torusFrame, siteOfCell_torusSiteInFrame, siteOfCell_torusSiteInFrame]
  simp only [ed] at he
  have hL : ((torusFrame L u n).blockSide : ℝ) = (L : ℝ) := rfl; rw [hL] at hs
  show |curl (fun b => responseKernel a ρA L u b c) (x, i, j)| ≤ _; rw [e1, e2]
  refine (hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt he) (by positivity))).trans_eq ?_
  have hexp (d : ℝ) : Real.sqrt (Real.exp (-(2 * del * d))) = Real.exp (-(del * d)) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  rw [Real.sqrt_mul hC₄.le, hexp]; ring
private theorem curl_responseMap_eq_sum (a ρA : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n]
    (A : TorusBond n → ℝ) (p : TorusPlaquette (n * L)) :
    curl (responseMap a ρA L u A) p = ∑ c : TorusBond n, A c * curl (fun b => responseKernel a ρA L u b c) p := by
  simp only [curl, responseMap, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_comm]
private theorem exists_curlKernel {a ρA del Aa K κ : ℝ} {L u n : ℕ} [NeZero L] [NeZero n]
    (hdel : 0 < del) (hdel1 : del ≤ 1) (hAa : 0 ≤ Aa) (hK : 0 < K) (hκ0 : 0 ≤ κ) (hκ : κ ≤ del / 4)
    (hcl : ∀ A A' : TorusBond n → ℝ, (∀ p, curl A p = curl A' p) → ∀ p,
      curl (responseMap a ρA L u A) p = curl (responseMap a ρA L u A') p)
    (hF : ∀ (c : TorusBond n) (p : OrientedPlaquette (n * L)),
      |curl (fun b => responseKernel a ρA L u b c) p.1| ≤
        Aa * Real.exp (-(del * TorusFields.supDist (parentBlock L p.1.1) c.1)))
    (hpath : ∀ Y : TorusSite n, ∃ co : TorusBond n → OrientedPlaquette n → ℝ,
      (∀ c : TorusBond n, ∑ p : OrientedPlaquette n, |co c p| ≤ K * (1 + (TorusFields.supDist c.1 Y : ℝ)) ^ 2) ∧
      (∀ (c : TorusBond n) (p : OrientedPlaquette n), co c p ≠ 0 → TorusFields.supDist p.1.1 Y ≤ TorusFields.supDist c.1 Y + 1) ∧
      ∀ (A : TorusBond n → ℝ) (p : TorusPlaquette n),
        curl (fun c => ∑ p' : OrientedPlaquette n, co c p' * curl A p'.1) p = curl A p)
    (p : OrientedPlaquette (n * L)) :
    ∃ k : OrientedPlaquette n → ℝ, (∀ A : TorusBond n → ℝ, curl (responseMap a ρA L u A) p.1 =
        ∑ p' : OrientedPlaquette n, k p' * curl A p'.1) ∧
      ∑ p' : OrientedPlaquette n, |k p'| * Real.exp (κ * (1 + (TorusFields.supDist (parentBlock L p.1.1) p'.1.1 : ℝ))) ≤
        Aa * K * (2 / (del / 4) ^ 2) * Real.exp 1 * (4 * expLatticeSum (del / 2)) := by
  set Y := parentBlock L p.1.1 with hY
  obtain ⟨co, hsum, hsupp, hcurl⟩ := hpath Y
  set F : TorusBond n → ℝ := fun c => curl (fun b => responseKernel a ρA L u b c) p.1 with hFdef
  refine ⟨fun p' => ∑ c, F c * co c p', fun A => ?_, ?_⟩
  · rw [hcl A (fun c => ∑ p' : OrientedPlaquette n, co c p' * curl A p'.1) (fun q => (hcurl A q).symm) p.1,
      curl_responseMap_eq_sum]
    simp only [hFdef, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc, mul_comm, mul_left_comm]
  · set g : OrientedPlaquette n → ℝ := fun p' => Real.exp (κ * (1 + (TorusFields.supDist Y p'.1.1 : ℝ))) with hg
    have hg0 (p') : 0 ≤ g p' := (Real.exp_pos _).le
    have hc (c : TorusBond n) : |F c| * ∑ p' : OrientedPlaquette n, |co c p'| * g p' ≤
        Aa * K * (2 / (del / 4) ^ 2) * Real.exp 1 * Real.exp (-(del / 2) * TorusFields.supDist c.1 Y) := by
      set d : ℝ := (TorusFields.supDist c.1 Y : ℝ) with hd
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have hweight : ∑ p' : OrientedPlaquette n, |co c p'| * g p' ≤ K * (1 + d) ^ 2 * Real.exp (κ * (2 + d)) := by
        have h := PathForms.weightedPathRow Y c (co c) 1 hκ0 (hsum c) (hsupp c)
        simp only [hg, supDist_comm Y, hd]
        rw [show (1 : ℝ) + ((TorusFields.supDist c.1 Y : ℝ) + 1) =
          2 + (TorusFields.supDist c.1 Y : ℝ) by ring] at h
        exact h
      have hFc : |F c| ≤ Aa * Real.exp (-(del * d)) := by rw [hd, supDist_comm]; exact hF c p
      refine (mul_le_mul hFc hweight (by unfold g; positivity) (by positivity)).trans ?_
      have hpow := ExponentialPowerBounds.pow_mul_exp_le 2 (show 0 < del / 4 by positivity)
        (show 0 ≤ 1 + d by positivity) (-(del * d) + κ * (2 + d))
      norm_num [Nat.factorial] at hpow
      rw [show (Aa * Real.exp (-(del * d))) * (K * (1 + d) ^ 2 * Real.exp (κ * (2 + d))) =
        Aa * K * ((1 + d) ^ 2 * Real.exp (-(del * d) + κ * (2 + d))) by rw [Real.exp_add]; ring,
        mul_assoc (_ * _ * _) (Real.exp 1), ← Real.exp_add, mul_assoc (Aa * K)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_right hκ hd0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bonds_exp_le (by positivity) Y Finset.univ) (by positivity))
    rw [Finset.mul_sum]; refine le_trans ?_ (Finset.sum_le_sum fun c _ => hc c)
    simp only [Finset.mul_sum]; rw [Finset.sum_comm (s := (Finset.univ : Finset (TorusBond n)))]
    refine Finset.sum_le_sum fun p' _ => ?_
    simpa only [Finset.sum_mul, abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs (fun c => F c * co c p') Finset.univ) (hg0 p')
private theorem weightedCurvatureNorm_pushColours_le {a ρA κ θ : ℝ} {L u n : ℕ} [NeZero L] [NeZero n]
    (hk : ∀ p : OrientedPlaquette (n * L), ∃ k : OrientedPlaquette n → ℝ,
      (∀ A : TorusBond n → ℝ, curl (responseMap a ρA L u A) p.1 = ∑ p' : OrientedPlaquette n, k p' * curl A p'.1) ∧
      ∑ p' : OrientedPlaquette n, |k p'| * Real.exp (κ * (1 + (TorusFields.supDist (parentBlock L p.1.1) p'.1.1 : ℝ))) ≤ θ)
    (ω : TorusPlaquette (n * L) → ℝ) (ω' : TorusPlaquette n → ℝ) (hs : IsSlowlyVaryingPair L κ ω ω')
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ColourForm n) (q : ENNReal) (hq : 1 ≤ q)
    (hX : Measurable X) : weightedCurvatureNorm μ ω q (fun e => pushColours a ρA L u (X e)) ≤
      ENNReal.ofReal θ * weightedCurvatureNorm μ ω' q X := by
  refine iSup_le fun p => ?_; obtain ⟨k, hk1, hk2⟩ := hk p
  let V (p' : OrientedPlaquette n) (w : Ω) := curlVector p'.1 (X w)
  have hv : (fun w => curlVector p.1 (pushColours a ρA L u (X w))) = ∑ p', k p' • V p' := by
    ext w e; simp [V, Finset.sum_apply, curlVector_apply, pushColours, hk1]
  have hE : eLpNorm (fun w => curlNorm (pushColours a ρA L u (X w)) p.1) q μ ≤
      ∑ p' : OrientedPlaquette n, ENNReal.ofReal |k p'| * eLpNorm (fun w => curlNorm (X w) p'.1) q μ := by
    have hpush : Measurable (fun w => pushColours a ρA L u (X w)) :=
      (pushColoursLinear (n := n) a ρA L u).continuous_of_finiteDimensional.measurable.comp hX
    rw [eLpNorm_curlNorm hpush, hv]; refine (eLpNorm_sum_le hq).trans_eq (Finset.sum_congr rfl fun p' _ => ?_)
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, eLpNorm_curlNorm hX]
  refine (mul_le_mul' le_rfl hE).trans (le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hk2) le_rfl))
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun p' _ => by positivity), Finset.sum_mul]
  refine Finset.sum_le_sum fun p' _ => (mul_le_mul' (ENNReal.ofReal_le_ofReal (hs p.1 p'.1)) le_rfl).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (abs_nonneg _)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul' le_rfl (CurvatureMoments.curl_weight_le μ ω' q X p'))
end ResponseContraction
open ResponseContraction in
theorem responseContraction_holds (h₃ : CurlSizeBound)
    (h₄ : flatChainEnergyNearCell) (h₅ : AxialResponseOfMinimizers) : ForAllParameters responseContractionAt := by
  intro a ha; obtain ⟨C₃, hC₃, L₃, hS⟩ := h₃ a ha
  obtain ⟨del, C₄, hdel, hdel1, hC₄, L₄, hE⟩ := h₄ a ha
  have hlat : 0 < expLatticeSum (del / 2) := expLatticeSum_pos (by positivity)
  set Cw : ℝ := C₃ * Real.sqrt C₄ * 36 * (2 / (del / 4) ^ 2) * Real.exp 1 * (4 * expLatticeSum (del / 2)) with hCw
  have hCw0 : 0 < Cw := by positivity
  refine ⟨max L₃ (max L₄ ⌈(2 ^ 10 * Cw) ^ 4⌉₊), fun _ => 2 ^ 11 * del, 0,
    fun _ => by positivity, fun L hodd hL Tb hTa hTL hD hCS _ hrt _ _ _ => ?_⟩
  rw [max_le_iff, max_le_iff] at hL; obtain ⟨hL3, hL4, hLc⟩ := hL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hodd.pos
  have hsmall : Cw * (L : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2⁻¹ ^ 10 * (L : ℝ) ^ (-(1 / 4) : ℝ) := by
    have hfl : (2 ^ 10 * Cw) ^ 4 ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hLc)
    have hroot : 2 ^ 10 * Cw ≤ (L : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (show 0 ≤ 2 ^ 10 * Cw by positivity) hLpos.le
        (show (0 : ℝ) < 4 by norm_num), Real.rpow_ofNat]
      exact hfl
    rw [inv_pow, le_inv_mul_iff₀ (by positivity), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hroot (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hLpos]; norm_num
  subst hTL; subst hTa
  refine ⟨0, fun z _ _ _ g _ _ k _ _ _ R d _ => ⟨Cw, hCw0, hsmall, ?_⟩⟩
  intro u n _ hn ω ω' hω hω' hslow Ω _ μ X q hq hX
  have hc3 (A A' : TorusBond n → ℝ) (he : ∀ p, curl A p = curl A' p) (p) :
      curl (responseMap Tb.coupling Tb.ρA Tb.side u A) p = curl (responseMap Tb.coupling Tb.ρA Tb.side u A') p := by
    have hz : ∀ q, curl (A - A') q = 0 := fun q => by rw [curl_sub, he q, sub_self]
    have hsub : responseMap Tb.coupling Tb.ρA Tb.side u (A - A') = responseMap Tb.coupling Tb.ρA Tb.side u A -
      responseMap Tb.coupling Tb.ρA Tb.side u A' := (responseMapLinear Tb.coupling Tb.ρA Tb.side u n).map_sub A A'
    rw [← sub_eq_zero, ← curl_sub, ← hsub]; exact (ClosedFormAnnihilation.response_of_closed hD u n hn _ hz).1 p
  obtain ⟨c, nss, ⟨-, -, hρ, -, -, -, -, hholds⟩, -⟩ := hCS
  have hT (F : BlockFrame) (b : F.Site F.top × Fin 4) (X : imaginaryQuaternions)
    (hF : F.blockSide = (Tb.stepParameters z).side) (hcub : IsLargeCubicTorus F) (hX : ‖X‖ = 1) : ∃ B : FormChain F,
    IsFlatChain Tb.coupling b B ∧ IsAxialResponse b B (minimizerResponse Tb.coupling Tb.ρA b X) := by
    have h0 := h₅ Tb.coupling ha Tb.side hodd c hholds F b X hF hcub hX; rwa [hρ] at h0
  have hF := fun (c' : TorusBond n) (p : OrientedPlaquette (n * (Tb.stepParameters z).side)) =>
    abs_curl_responseKernel_le (L := (Tb.stepParameters z).side) hodd hL3 hL4 hC₃ hC₄ hS hE hT u n hn c' p
  have hrate : (Tb.stepParameters z).weightRate / 8 = Tb.rt / 2 ^ 13 := by show Tb.rt / 2 ^ 10 / 8 = _; ring
  have hrt0 : 0 < Tb.rt := hD.rt_pos
  have hκ0 : 0 ≤ (Tb.stepParameters z).weightRate / 8 := hrate.symm ▸ (by positivity)
  have hκ : (Tb.stepParameters z).weightRate / 8 ≤ del / 4 := hrate.symm ▸ (by linarith)
  have hker := exists_curlKernel (a := Tb.coupling) (ρA := Tb.ρA) (del := del)
    (Aa := C₃ * Real.sqrt C₄ * ((Tb.stepParameters z).side : ℝ) ^ (-(1 / 2 : ℝ))) (K := 36)
    (κ := (Tb.stepParameters z).weightRate / 8) (L := (Tb.stepParameters z).side) (u := u) (n := n)
    hdel hdel1 (by positivity) (by norm_num) hκ0 hκ hc3 hF (PathForms.pathFormCoefficients n)
  refine weightedCurvatureNorm_pushColours_le (κ := (Tb.stepParameters z).weightRate / 8) (fun p => ?_)
    ω ω' hslow Ω μ X q hq hX
  obtain ⟨k, k1, k2⟩ := hker p; refine ⟨k, k1, k2.trans (le_of_eq ?_)⟩
  show _ = Cw * ((Tb.stepParameters z).side : ℝ) ^ (-(1 / 2) : ℝ); exact hCw.symm ▸ (by ring)
end YangMills.Construction.MomentLaw
