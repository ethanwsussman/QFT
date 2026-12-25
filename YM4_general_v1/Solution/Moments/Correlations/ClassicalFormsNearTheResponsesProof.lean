import Solution.Expansion.Bounds.BondsBelowATorus  import Solution.Moments.Correlations.SitesOfACopy  import Solution.Moments.Correlations.MaxwellFormOfTheBareLevelProof  import Solution.Flow.Observables.ScoresAboveTheFramesProof  import Solution.Moments.Correlations.StatesOfAPointAreLiveProof  set_option autoImplicit false
namespace YangMills.Construction.MomentLaw  open TorusFields TorusLumps WeightedResponses StepCosts ShareFamilies BlockAverages ResponseInTheExpansion RenormalizationStepParameters RecursionLemmas
theorem levelShareFamily_eq {a : ℝ} {L u n : ℕ} [NeZero n] (y : TorusSite n) : levelShareFamily a L u n y = levelShare a L u Finset.univ y := funext fun W => dif_neg (NeZero.ne n)
theorem abs_quadratic_part_le {u f r B Kc sz lp w : ℝ} (hw : 0 < w) (hK : 0 ≤ Kc) (hu : |u| ≤ sz) (hlp : lp ≤ sz) (hf : |f| ≤ B / w) (hr : |r| ≤ Kc * lp / w) : |u * f + r| ≤ (B + Kc) * sz / w := by
  have h1 : |u * f| ≤ sz * (B / w) := (by rw [abs_mul]; exact mul_le_mul hu hf (abs_nonneg _) ((abs_nonneg _).trans hu)); exact (abs_add_le _ _).trans ((add_le_add h1 (show |r| ≤ Kc * sz / w from hr.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlp hK) hw.le))).trans_eq (by ring))
namespace ClassicalApprox  variable {n : ℕ} [NeZero n]
theorem annihilatesGradients_sub {q q' : BondBilinear n} (h : AnnihilatesGradients q) (h' : AnnihilatesGradients q') : AnnihilatesGradients fun b b' => q b b' - q' b b' := fun φ A => by have e₁ (B B' : TorusBond n → ℝ) : bilinearEval (fun b b' => q b b' - q' b b') B B' = bilinearEval q B B' - bilinearEval q' B B' := (by simp only [bilinearEval, mul_sub, sub_mul, Finset.sum_sub_distrib]); rw [e₁, e₁, (h φ A).1, (h' φ A).1, (h φ A).2, (h' φ A).2]; simp
end ClassicalApprox
private theorem unitPair : AreUnitVectors ![unitGenerator, unitGenerator] := fun i => by
  fin_cases i <;> exact TrivialHessian.norm_unitGenerator
attribute [local irreducible] TorusLumps.StepParameters.weight in
set_option maxRecDepth 4096 in
/-- A single Hessian bound works at the bare scale and every coarser scale. -/ private theorem uniformShareDecay (hS : LevelSharesFormCurvatureFamily) {T : ParameterAssignment} (hT : T.Admissible) {z : ℝ} (hz : T.floorMin ≤ z) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (t n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ y : TorusSite n, IsDecayingAbout (T.stepParameters z) B y (shareHessian T.coupling T.side t y) := by
  obtain ⟨C, hC, h₀⟩ := wilsonSharesFormCurvatureFamily_holds plaquetteEnergySmoothBound_holds (T.stepParameters z) (hT.fits z hz); let B := max C (weightGrowthSup T.rt T.n₁ * maxOfFirstFour T.N); refine ⟨B, le_max_of_le_left hC, ?_⟩; intro t n _ hn y b b'
  obtain ⟨A, hA, f⟩ := (show ∃ A ≤ B, IsCurvatureFamily (T.stepParameters z) A (levelShareFamily T.coupling T.side t) by
    cases t with
    | zero => exact ⟨C, le_max_left .., h₀⟩
    | succ u => exact ⟨_, le_max_right .., (hS T hT z hz u).1⟩)
  have hd := f.decay n hn y (trivialField n) (isCold_trivialField_of_pos hT.σ_pos n) 2 ![b,b'] ![unitGenerator,unitGenerator] (by decide) (by decide) unitPair; rw [levelShareFamily_eq] at hd; have hw := TermCalculus.weight_pos (T.stepParameters z) (supportDiam y ![b,b']); have hh := div_le_div_of_nonneg_right hA hw.le; exact le_trans hd hh
/-- The seminorm grows by L while transport costs only √L. Half the budget therefore covers the new difference of block means. -/ private theorem absorbMeanDifference {L B R l : ℝ} (hL : 4 ≤ L) (hR : 0 ≤ R) (hB : 6 * Real.sqrt L * B ≤ R) (hl : 0 ≤ l) : L ^ ((1 : ℝ) / 2) * (3 * (L*l) * B + R*l) ≤ R * (L*l) := by rw [← Real.sqrt_eq_rpow]; have hL₀ : 0 ≤ L := (by linarith); have hs : 2 * Real.sqrt L ≤ L := (by nlinarith only [hL, Real.sq_sqrt hL₀, sq_nonneg (Real.sqrt L - 2)]); linarith only [mul_le_mul_of_nonneg_right hB (mul_nonneg hL₀ hl), mul_le_mul_of_nonneg_right hs (mul_nonneg hR hl)]
attribute [local irreducible] TorusLumps.StepParameters.weight in
/-- Decay of the classical form follows by induction on the remainder. The estimate is uniform in the depth and the size of the torus. -/ theorem classicalQuadratic_bound (hSp : ClusterExpansionOfAStep.LevelShareSplits) (hS : LevelSharesFormCurvatureFamily) (hW : WeightsCloseToBlockMeans) {T : ParameterAssignment} (hT : T.Admissible) {z : ℝ} (hz : T.floorMin ≤ z) (hpull : PullbackFormEstimate T z) :
    let p := T.stepParameters z; ∃ C : ℝ, ∀ (t n : ℕ) [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n) (h : PlaquetteWeight (fineSide p.side t n)) (b b' : TorusBond n), |classicalQuadratic p T.ρA t n h y b b'| ≤ C * weightNorm p.side t h / p.weight (tripleDiam y b b') := by
  let p := T.stepParameters z; have hfit : p.Admissible := hT.fits z hz; have h64 : 64 ≤ T.n₀ := (by decide : 64 ≤ 4096).trans hT.n₀_ge; have hM := fun (u n : ℕ) [NeZero n] (hn : T.n₀ ≤ n) => ClosedFormAnnihilation.response_of_closed hT u n (h64.trans hn); have hA : ∀ (u n : ℕ) [NeZero n], p.n₀ ≤ n → ∀ y : TorusSite n, AnnihilatesClosedForms (shareHessian p.coupling p.side u y) := shareHessian_annihilates hSp hS T hT hM; have hK := ClosedFormAnnihilation.remainder_properties p T.ρA (fun u n _ hn X hX => (hM u n hn X hX).1) hA; obtain ⟨⟨B, hB, hShare⟩, ⟨M, hM₀, hE⟩⟩ := uniformShareDecay hS hT hz, plaquetteEnergySmoothBound_holds; let R := max (6 * M * p.weight 2) (6 * Real.sqrt p.side * B); have hR : 0 ≤ R := le_max_of_le_right (by positivity); have hL : (4 : ℝ) ≤ p.side := by exact_mod_cast (show 4 ≤ p.side from (by decide : 4 ≤ 2 ^ 40).trans hT.L_ge)
  have decay : ∀ (t n : ℕ) [NeZero n], p.n₀ ≤ n → ∀ (y : TorusSite n)
      (h : PlaquetteWeight (fineSide p.side t n)), IsDecayingAbout p (R * weightLipschitz p.side t h) y (classicalRemainder p T.ρA t n h y) := @fun t => by
    induction t with
    | zero =>
      intro n _ _ y h b b'; rw [classicalRemainder]; change |hessianAtIdentity (responseRemainder (wilsonColdResponse p.side) n y h) b b'| ≤ _; erw [ResponseInTheExpansion.responseRemainder_eq p.side y h]; have hl := ResponseInTheExpansion.weightLipschitz_nonneg p.side 0 h
      have he := abs_mixedDeriv_corners_le hM₀ hE hfit y (remainderCoeff p.side y h)
        hl (fun _ hi => abs_remainderCoeff_le p.side y h hi) (trivialField n)
        ![b,b'] ![unitGenerator,unitGenerator] (by decide) unitPair le_rfl
      exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hl) (TermCalculus.weight_pos p _).le)
    | succ t ih =>
      intro n _ hn Y h c c'; have hn' := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos p.side)); let l := weightLipschitz p.side t h; let l' := weightLipschitz p.side (t+1) h; obtain ⟨hl, hl'⟩ := (ResponseInTheExpansion.weightLipschitz_nonneg _ _ _ : 0 ≤ l), (ResponseInTheExpansion.weightLipschitz_nonneg _ _ _ : 0 ≤ l'); let D := fun y => blockMean p.side t (n * p.side) y h - blockMean p.side (t+1) n Y h
      let q := fun (y : TorusSite (n * p.side)) (b b' : TorusBond (n * p.side)) => D y * shareHessian p.coupling p.side t y b b' + classicalRemainder p T.ρA t (n * p.side) h y b b'
      have hq : ∀ y ∈ sitesInBlocks p.side {Y}, AnnihilatesGradients (q y) ∧ IsDecayingAbout p (3 * l' * B + R * l) y (q y) := fun y hy => by
        constructor
        · intro φ X; have hg := ResponseInTheExpansion.curl_latticeGradient φ; obtain ⟨ha, hk⟩ := hA t _ hn' y (MomentLaw.latticeGradient φ) hg X, (hK t _ hn' h y).1 (MomentLaw.latticeGradient φ) hg X; dsimp only [q]; rw [bilinearEval_smul_add, bilinearEval_smul_add, ha.1, ha.2, hk.1, hk.2]; simp
        intro b b'; have hd : |D y| ≤ 3 * l' := (hW p.side hT.L_odd t n Y).2.2 h y hy; dsimp only [q]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, add_div, mul_div_assoc (3 * l')]; exact add_le_add (mul_le_mul hd (hShare t _ hn' y b b') (abs_nonneg _) (by positivity)) (ih _ hn' y h b b')
      have hp := hpull t n hn Y (3 * l' * B + R * l) (by positivity) q hq c c'; rw [classicalRemainder]; refine hp.trans (div_le_div_of_nonneg_right (show (p.side : ℝ) ^ ((1 : ℝ) / 2) * (3 * l' * B + R * l) ≤ R * l' from ?_) (TermCalculus.weight_pos p _).le); rw [(show l' = (p.side : ℝ) * l from weightLipschitz_succ (NeZero.pos p.side) h)]; exact absorbMeanDifference hL hR (le_max_right ..) hl
  refine ⟨B + R, ?_⟩; intro t n _ hn y h b b'; have hs := (hW p.side hT.L_odd t n y).1 h; exact abs_quadratic_part_le (TermCalculus.weight_pos p _) hR (hs.trans (le_max_left ..)) (le_max_right ..) (hShare t n hn y b b') (decay t n hn y h b b')
