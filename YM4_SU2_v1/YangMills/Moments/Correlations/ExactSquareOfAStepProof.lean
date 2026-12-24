import YangMills.Moments.Observables.OneStepOfTheMaxwellFormProof
import YangMills.Moments.Correlations.CompletedFormsOfTheChain
import YangMills.Polymers.Chains.FlatTopCostsNothingProof
import YangMills.Polymers.Contours.ActionAlongMovesProof
import YangMills.Polymers.Defects.ActionAtIsACutActionProof
namespace YangMills.Construction.MomentLaw
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps TopLevelSites
open WeightedResponses ResponseInTheExpansion ResponseInTheExpansion.SingleColourFields
open LevelAction ResponseInTheExpansion.MaxwellStepProof
/-- The smooth data for a single renormalization step, used both for
the quadratic minimum and for the exact Gaussian square completion. -/
abbrev admissibleMaxwellStep :=
  let hLeast := minimalChainExistence
  maxwellStepData (actionSmoothAlongMoves_of_minimalChain hLeast)
    actionAtLevelIsCutAction
    (flatTopVanishing hLeast) (chartEquivarianceStatement_holds gaugeCovarianceStatement_holds)
end YangMills.Construction.MomentLaw

set_option linter.unusedSectionVars false
open scoped Quaternion Topology
namespace YangMills.Construction
open BlockAverages hiding unitStep
open TorusContours hiding contourIndex contourWeight
open TorusFields TorusShares RenormalizationStepParameters StepCosts ShareFamilies WeightedResponses SecondOrder
open ResponseInTheExpansion ResponseInTheExpansion.SingleColourFields TopLevelSites TorusPaths ClusterExpansionOfAStep
namespace MomentLaw
namespace RecursionLemmas
open scoped Classical
section Angles
variable {m : ℕ}
theorem contDiffAt_alongAngles [NeZero m] {G : TorusField m → ℝ} (h : ContDiffThreeAt G (trivialField m)) :
    ContDiffAt ℝ 2 (alongAngles G) 0 := contDiffAt_singleColourField G (fun k c X => (h k c X).of_le (by norm_num))
theorem hessianAtIdentity_apply_eq [NeZero m] {G : TorusField m → ℝ} (hC : ContDiffAt ℝ 2 (alongAngles G) 0)
    (b b' : TorusBond m) :
    hessianAtIdentity G b b' = hessianAtZero (alongAngles G) (Pi.single b 1) (Pi.single b' 1) := by
  exact mixedDeriv_eq_singleColourHessian G hC b b'
theorem bilinearEval_hessian_eq [NeZero m] {G : TorusField m → ℝ} (hC : ContDiffAt ℝ 2 (alongAngles G) 0)
    (A A' : TorusBond m → ℝ) : bilinearEval (hessianAtIdentity G) A A' = hessianAtZero (alongAngles G) A A' := by
  simp only [bilinearEval, hessianAtIdentity_apply_eq hC, hessianAtZero]
  exact MomentMethod.sum_basis_bilinear _ _ _
theorem fderiv_alongAngles_eq_zero [NeZero m] {G : TorusField m → ℝ} (hC : DifferentiableAt ℝ (alongAngles G) 0)
    (hz : ∀ b, mixedDeriv G (trivialField m) ![b] ![unitGenerator] = 0) : fderiv ℝ (alongAngles G) 0 = 0 := by
  refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ (TorusBond m)).ext fun b => ?_)
  change fderiv ℝ (alongAngles G) 0 (Pi.basisFun ℝ (TorusBond m) b) = 0
  rw [Pi.basisFun_apply, ← mixedDeriv_single_eq_fderiv hC, hz]
end Angles
section Wilson
variable {m : ℕ} [NeZero m]
private theorem plaquetteEnergyOf_exp (θ : TorusBond m → ℝ) (p : TorusPlaquette m) :
    plaquetteEnergyOf (singleColourField θ) p = 1 - Real.cos (curl θ p) := by
  exact plaquetteEnergy_singleColourField θ p.1 p.2.1 p.2.2
private theorem alongAngles_siteResponse (y : TorusSite m) (h : PlaquetteWeight m) :
    alongAngles (fun W => siteResponse y W h) =
      weightedCosineAction (fun p => vertexMultiplicity y p / 4 * h p) := funext fun θ => by
  simp only [alongAngles, siteResponse, weightedCosineAction, plaquetteEnergyOf_exp, mul_assoc]
private theorem levelShare_zero (a : ℝ) (L : ℕ) (y : TorusSite m) :
    levelShare a L 0 Finset.univ y = fun W => siteResponse y W (constOneWeight m) := funext fun W => by
  simp only [levelShare, siteResponse, vertexMultiplicity, plaquetteEnergyOf, constOneWeight, one_mul]
theorem bilinearEval_smul_add (r : ℝ) (q q' : BondBilinear m) (A A' : TorusBond m → ℝ) :
    bilinearEval (fun b b' => r * q b b' + q' b b') A A' = r * bilinearEval q A A' + bilinearEval q' A A' := by
  simp only [bilinearEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
theorem bilinear_sub_bilinear (q : BondBilinear m) (A A' B B' : TorusBond m → ℝ) : bilinearEval q A A' -
    bilinearEval q B B' = bilinearEval q (fun b => A b - B b) A' + bilinearEval q B (fun b => A' b - B' b) := by
  simp only [bilinearEval, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
private theorem bilinearEval_level_zero (κ : ℝ) (y : TorusSite m) (h : PlaquetteWeight m) {R : TorusField m → ℝ}
    (hR : ∀ W, R W = siteResponse y W h - κ * siteResponse y W (constOneWeight m)) (A : TorusBond m → ℝ) :
    κ * bilinearEval (hessianAtIdentity fun W => siteResponse y W (constOneWeight m)) A A +
        bilinearEval (hessianAtIdentity R) A A =
      ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), vertexMultiplicity y p / 4 * h p * curl A p ^ 2 := by
  have e1 := alongAngles_siteResponse y (constOneWeight m)
  have e2 : alongAngles R = weightedCosineAction
      (fun p => vertexMultiplicity y p / 4 * h p - κ * (vertexMultiplicity y p / 4 * constOneWeight m p)) := funext fun θ => by
    simp only [alongAngles, hR, siteResponse, weightedCosineAction, plaquetteEnergyOf_exp,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have c1 : ContDiffAt ℝ 2 (alongAngles fun W => siteResponse y W (constOneWeight m)) 0 :=
    e1.symm ▸ (contDiff_weightedCosineAction _).contDiffAt
  have c2 : ContDiffAt ℝ 2 (alongAngles R) 0 := e2.symm ▸ (contDiff_weightedCosineAction _).contDiffAt
  rw [bilinearEval_hessian_eq c1, bilinearEval_hessian_eq c2, e1, e2, hessianAtZero_weightedCosineAction,
    hessianAtZero_weightedCosineAction, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring
end Wilson
open MaxwellStepProof (AnglePair pairFit secondJet_pairFit contDiffAt_pairFit pairFit_zero)
section Frame
variable {L n : ℕ} [NeZero L] [NeZero n]
private theorem angleFit_nonneg (p : AnglePair L n) (c : TorusBond n) : 0 ≤ pairFit L p c := by
  have e : pairFit L p c = blockFitAt L (singleColourField p.1) (singleColourField p.2) c :=
    (blockFitAt_singleColourField p.1 p.2 c).symm
  exact e.symm ▸ blockFit_nonneg _ _ _
private theorem fderiv_angleFit (hL : Odd L) (c : TorusBond n) :
    fderiv ℝ (fun p : AnglePair L n => pairFit L p c) 0 = 0 := by
  have hmin : IsLocalMin (fun p : AnglePair L n => pairFit L p c) 0 := Filter.Eventually.of_forall fun p => by
    exact le_of_eq_of_le (pairFit_zero hL _) (angleFit_nonneg p c)
  exact hmin.fderiv_eq_zero
end Frame
section
variable {m : ℕ} [NeZero m]
-- Shares
private theorem levelShare_angle_facts (hS : LevelSharesFormCurvatureFamily) (T : ParameterAssignment)
    (hD : T.Admissible) (u : ℕ) (hm : T.n₀ ≤ m) (y : TorusSite m) :
    ContDiffAt ℝ 2 (alongAngles (levelShare T.coupling T.side u Finset.univ y)) 0 ∧
      fderiv ℝ (alongAngles (levelShare T.coupling T.side u Finset.univ y)) 0 = 0 := by
  cases u with
  | zero =>
    rw [levelShare_zero, alongAngles_siteResponse]
    exact ⟨(contDiff_weightedCosineAction _).contDiffAt, fderiv_weightedCosineAction _⟩
  | succ k =>
    have hF := (hS T hD T.floorMin le_rfl k).1
    have e : levelShareFamily T.coupling T.side (k + 1) m y = levelShare T.coupling T.side (k + 1) Finset.univ y := funext fun V => by
      unfold levelShareFamily; rw [dif_neg (NeZero.ne m)]
    have hσ : 0 < (T.stepParameters T.floorMin).threshold := hD.σ_pos
    have h3 := e ▸ hF.smooth m hm y (trivialField m) (TorusFields.isCold_trivialField_of_pos hσ m)
    have hC2 := contDiffAt_alongAngles h3
    refine ⟨hC2, fderiv_alongAngles_eq_zero (hC2.differentiableAt (by norm_num)) fun b => ?_⟩; rw [← e]
    exact ColdStepAtMirrorFrames.FlatBondVariation.mixedDeriv_one_zero_of_cold_gauge
      hσ (hF.gauge m hm y) ![b] ![unitGenerator]
end
section Step
private noncomputable def fitSlope (a ρ : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n] (B : TorusBond n → ℝ) (c : TorusBond n) : ℝ :=
  _root_.YangMills.Construction.MomentLaw.contourAverage L (responseMap a ρ L u B) c - B c
private theorem angleFit_along_curve {L n : ℕ} [NeZero L] [NeZero n] (hL : Odd L)
    {γ : ℝ → TorusBond (n * L) → ℝ} (hγ : ContDiffAt ℝ 2 γ 0) (h0 : γ 0 = 0) (B : TorusBond n → ℝ)
    (c : TorusBond n) : ContDiffAt ℝ 2 (fun τ : ℝ => pairFit L ((γ τ, τ • B) : AnglePair L n) c) 0 ∧
      deriv (deriv fun τ : ℝ => pairFit L ((γ τ, τ • B) : AnglePair L n) c) 0 =
        (_root_.YangMills.Construction.MomentLaw.contourAverage L (deriv γ 0) c - B c) ^ 2 := by
  set cv : ℝ → AnglePair L n := fun τ => (γ τ, τ • B) with hcv
  have cC : ContDiffAt ℝ 2 cv 0 := hγ.prodMk (contDiffAt_id.smul contDiffAt_const)
  have c0 : cv 0 = 0 := Prod.ext h0 (zero_smul ℝ B)
  have cd : deriv cv 0 = (deriv γ 0, B) := by
    have h1 : HasDerivAt γ (deriv γ 0) 0 := (hγ.differentiableAt (by norm_num)).hasDerivAt
    suffices h2 : HasDerivAt (fun τ : ℝ => τ • B) B 0 from (h1.prodMk h2).deriv
    · have h3 : HasDerivAt (fun τ : ℝ => τ • B) ((1 : ℝ) • B) 0 := (hasDerivAt_id' (0 : ℝ)).smul_const _
      rwa [one_smul] at h3
  have hF := contDiffAt_pairFit (L := L) hL c; refine ⟨?_, ?_⟩
  · have h0' : ContDiffAt ℝ 2 (fun p : AnglePair L n => pairFit L p c) (cv 0) := c0.symm ▸ hF
    exact ContDiffAt.comp (g := fun p : AnglePair L n => pairFit L p c) (f := cv) (0 : ℝ) h0' cC
  · have e := cd ▸ deriv_deriv_along_curve hF (fderiv_angleFit hL c) cC c0; refine e.trans ?_
    rw [← deriv_deriv_along_line hF, (secondJet_pairFit hL (deriv γ 0) B c).secondDeriv]
variable (hSp : LevelShareSplits) (hS : LevelSharesFormCurvatureFamily) (T : ParameterAssignment) (hD : T.Admissible)
include hSp hS hD
private theorem levelShare_hessian_diag (u n : ℕ) [NeZero n] (hn : T.n₀ ≤ n) (Y : TorusSite n)
    (B : TorusBond n → ℝ) : hessianAtZero (alongAngles (levelShare T.coupling T.side (u + 1) Finset.univ Y)) B B =
      ∑ y ∈ TorusLumps.sitesInBlocks T.side {Y}, hessianAtZero (alongAngles (levelShare T.coupling T.side u Finset.univ y))
        (responseMap T.coupling T.ρA T.side u B) (responseMap T.coupling T.ρA T.side u B) +
      T.coupling * (1 / 2 * ∑ i : Fin 4, (fitSlope T.coupling T.ρA T.side u B (Y, i) ^ 2 +
        fitSlope T.coupling T.ρA T.side u B (Y - unitStep n i, i) ^ 2)) := by
  have hL : Odd T.side := hD.L_odd
  have ha : 0 < T.coupling := lt_of_lt_of_le one_pos hD.a_ge
  have hn64 := (by decide : 64 ≤ 4096).trans (hD.n₀_ge.trans hn)
  have hσ : 0 < T.σA := hD.chain.2.2.2.2.2.1
  have hnL : T.n₀ ≤ n * T.side := hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne T.side)))
  obtain ⟨P, -, -⟩ := admissibleMaxwellStep T hD u n hn64
  obtain ⟨γ, hγ, h0, hd, hev⟩ := P.exists_minimizer_curve B
  rw [← deriv_deriv_along_line ((levelShare_angle_facts hS T hD (u + 1) hn Y).1) B]
  set g1 : TorusSite (n * T.side) → ℝ → ℝ :=
    fun y τ => alongAngles (levelShare T.coupling T.side u Finset.univ y) (γ τ) with hg1
  set g2 : TorusBond n → ℝ → ℝ := fun c τ => pairFit T.side ((γ τ, τ • B) : AnglePair T.side n) c with hg2
  have s1 (y) : ContDiffAt ℝ 2 (g1 y) 0 :=
    (levelShare_angle_facts hS T hD u hnL y).1.comp_contDiffWithinAt_of_eq 0 hγ h0
  have d1 (y) : deriv (deriv (g1 y)) 0 = hessianAtZero (alongAngles (levelShare T.coupling T.side u Finset.univ y))
      (responseMap T.coupling T.ρA T.side u B) (responseMap T.coupling T.ρA T.side u B) := by
    have h1 := levelShare_angle_facts hS T hD u hnL y
    have e := deriv_deriv_along_curve h1.1 h1.2 hγ h0; rwa [hd] at e
  have s2 (c) : ContDiffAt ℝ 2 (g2 c) 0 := (angleFit_along_curve hL hγ h0 B c).1
  have d2 (c) : deriv (deriv (g2 c)) 0 = fitSlope T.coupling T.ρA T.side u B c ^ 2 := by
    have e := (angleFit_along_curve hL hγ h0 B c).2; rwa [hd] at e
  have heq : (fun τ : ℝ => alongAngles (levelShare T.coupling T.side (u + 1) Finset.univ Y) (τ • B)) =ᶠ[𝓝 0]
      fun τ => ∑ y ∈ TorusLumps.sitesInBlocks T.side {Y}, g1 y τ +
        T.coupling * (1 / 2 * ∑ i : Fin 4, (g2 (Y, i) τ + g2 (Y - unitStep n i, i) τ)) := by
    filter_upwards [hev, (Calculus.tendsto_smul_line_zero B).eventually
      (MaxwellStepProof.eventually_curvature_lt hσ)] with τ hτ h2
    have h1 : minimizingField T.coupling T.ρA T.side u Finset.univ (singleColourField (τ • B)) =
        singleColourField (γ τ) := by
      funext x i; unfold minimizingField
      rw [cellsOfSites_univ (F := torusFrame T.side u n) (n := n) (fun _ => rfl)]
      have heq := congrFun (congrFun hτ (torusSiteInFrame (torusFrame T.side u n) u x)) i
      exact heq.symm.trans (readAtLevel_torusSiteInFrame (F := torusFrame T.side u n)
        (j := u) (N := n * T.side) (period_depth_of_extent (n := n) (fun _ => rfl)) _ _ _)
    have hreg : IsLocallyOrthantClosed (Finset.univ : Finset (TorusSite n)) 1024 := fun z =>
      ⟨fun _ => 1, fun _ => Or.inl rfl, fun _ _ _ _ _ _ => Finset.mem_univ _⟩
    have hcold : IsColdOn (Finset.univ : Finset (TorusSite n)) T.σA (singleColourField (τ • B)) :=
      fun x μ ν _ _ => h2 (x, μ, ν)
    have hs := hSp T.coupling T.δ₁ T.side T.lam T.ρA T.σA T.cg T.N ha hL hD.chain u n Finset.univ
      (singleColourField (τ • B)) T.σA Y hn64 hσ le_rfl hreg hcold (Finset.mem_univ Y)
    rw [h1, MarkedIntegrals.MarkedIntegralIdentity.sitesInBlocks_univ] at hs
    unfold alongAngles; rw [hs]
    simp only [halfBlockFits, Finset.mem_univ, if_true, blockFitAt_singleColourField, hg1, hg2, pairFit, alongAngles]
  rw [heq.deriv.deriv_eq]
  have J1 := SecondJet.sum (TorusLumps.sitesInBlocks T.side {Y}) fun y _ => SecondJet.of_contDiffAt (s1 y)
  have J2 := SecondJet.sum (Finset.univ : Finset (Fin 4)) fun i _ =>
    (SecondJet.of_contDiffAt (s2 (Y, i))).add (SecondJet.of_contDiffAt (s2 (Y - unitStep n i, i)))
  rw [(J1.add ((J2.const_mul (1 / 2)).const_mul T.coupling)).secondDeriv]; simp only [d1, d2]
private theorem levelShare_hessian_polar (u n : ℕ) [NeZero n] (hn : T.n₀ ≤ n) (Y : TorusSite n)
    (B B' : TorusBond n → ℝ) : hessianAtZero (alongAngles (levelShare T.coupling T.side (u + 1) Finset.univ Y)) B B' =
      ∑ y ∈ TorusLumps.sitesInBlocks T.side {Y}, hessianAtZero (alongAngles (levelShare T.coupling T.side u Finset.univ y))
        (responseMap T.coupling T.ρA T.side u B) (responseMap T.coupling T.ρA T.side u B') +
      T.coupling * (1 / 2 * ∑ i : Fin 4,
        (fitSlope T.coupling T.ρA T.side u B (Y, i) * fitSlope T.coupling T.ρA T.side u B' (Y, i) +
          fitSlope T.coupling T.ρA T.side u B (Y - unitStep n i, i) *
            fitSlope T.coupling T.ρA T.side u B' (Y - unitStep n i, i))) := by
  have hnL : T.n₀ ≤ n * T.side := hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne T.side)))
  have e1 := levelShare_hessian_diag hSp hS T hD u n hn Y (B + B')
  have e2 := levelShare_hessian_diag hSp hS T hD u n hn Y B
  have e3 := levelShare_hessian_diag hSp hS T hD u n hn Y B'
  have hf := (levelShare_angle_facts hS T hD (u + 1) hn Y).1
  have hM : responseMap T.coupling T.ρA T.side u (B + B') = responseMap T.coupling T.ρA T.side u B +
    responseMap T.coupling T.ρA T.side u B' := (responseMapLinear T.coupling T.ρA T.side u n).map_add B B'
  have hswap (y) := hessianAtZero_comm (levelShare_angle_facts hS T hD u hnL y).1
    (responseMap T.coupling T.ρA T.side u B') (responseMap T.coupling T.ρA T.side u B)
  have hfit (c : TorusBond n) : fitSlope T.coupling T.ρA T.side u (B + B') c =
      fitSlope T.coupling T.ρA T.side u B c + fitSlope T.coupling T.ρA T.side u B' c := by
    simp only [fitSlope, hM, MomentLaw.contourAverage_add, Pi.add_apply, add_sub_add_comm]
  -- Polarize the Hessian and the squared fit slopes together.
  simp only [hM, map_add, _root_.add_apply, hessianAtZero_comm hf B' B, hswap,
    hfit, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at e1 e2 e3 ⊢
  linear_combination (1 / 2) * e1 - (1 / 2) * e2 - (1 / 2) * e3
private theorem shareHessian_energy (u n : ℕ) [NeZero n] (hn : T.n₀ ≤ n) (Y : TorusSite n) (B : TorusBond n → ℝ) :
    bilinearEval (shareHessian T.coupling T.side (u + 1) Y) B B =
      ∑ y ∈ TorusLumps.sitesInBlocks T.side {Y}, bilinearEval (shareHessian T.coupling T.side u y)
        (responseMap T.coupling T.ρA T.side u B) (responseMap T.coupling T.ρA T.side u B) +
      T.coupling * (1 / 2 * ∑ i : Fin 4, (fitSlope T.coupling T.ρA T.side u B (Y, i) ^ 2 +
        fitSlope T.coupling T.ρA T.side u B (Y - unitStep n i, i) ^ 2)) := by
  have hnL := hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne T.side)))
  unfold shareHessian
  rw [bilinearEval_hessian_eq (levelShare_angle_facts hS T hD (u + 1) hn Y).1,
    levelShare_hessian_diag hSp hS T hD u n hn Y]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => ?_) rfl
  exact (bilinearEval_hessian_eq (levelShare_angle_facts hS T hD u hnL y).1 _ _).symm
end Step
private theorem sum_blockMean_fit {n : ℕ} [NeZero n] (a : ℝ) (hv : TorusSite n → ℝ) (f : TorusBond n → ℝ) :
    ∑ Y : TorusSite n, a / 2 * hv Y * ∑ i : Fin 4, (f (Y, i) ^ 2 + f (Y - unitStep n i, i) ^ 2) =
      a * ∑ c : TorusBond n, (hv c.1 + hv (c.1 + unitStep n c.2)) / 2 * f c ^ 2 := by
  rw [StateLaws.sum_mul_sum_bond_ends (fun Y => a / 2 * hv Y) (fun c => f c ^ 2), Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring
private theorem sum_shift_aux {ι : Type*} (S : Finset ι) (H C R : ι → ℝ) (K X : ℝ) :
    K * (∑ y ∈ S, C y + X) + ∑ y ∈ S, ((H y - K) * C y + R y) = ∑ y ∈ S, (H y * C y + R y) + K * X := by
  simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
theorem plaquetteSum_annihilates {n : ℕ} [NeZero n] (w : TorusPlaquette n → ℝ) :
    AnnihilatesClosedForms (hessianAtIdentity fun W => ∑ p ∈ plaquettesIn Finset.univ, w p * plaquetteEnergyOf W p) := by
  have e : alongAngles (fun W => ∑ p ∈ plaquettesIn Finset.univ, w p * plaquetteEnergyOf W p) =
      weightedCosineAction w := funext fun A => by
    simp only [alongAngles, weightedCosineAction, plaquetteEnergyOf_exp]
  intro B hB A; have hC := (contDiff_weightedCosineAction w).contDiffAt (x := 0)
  rw [bilinearEval_hessian_eq (by rw [e]; exact hC), bilinearEval_hessian_eq (by rw [e]; exact hC),
    e, hessianAtZero_weightedCosineAction, hessianAtZero_weightedCosineAction]
  simp [hB]
theorem shareHessian_annihilates (hSp : LevelShareSplits)
    (hS : LevelSharesFormCurvatureFamily) (T : ParameterAssignment) (hD : T.Admissible)
    (hR : ∀ (u n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ B : TorusBond n → ℝ, (∀ p, curl B p = 0) →
      (∀ p, curl (responseMap T.coupling T.ρA T.side u B) p = 0) ∧
      ∀ c, MomentLaw.contourAverage T.side (responseMap T.coupling T.ρA T.side u B) c = B c) :
    ∀ (u n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ y : TorusSite n, AnnihilatesClosedForms (shareHessian T.coupling T.side u y)
  | 0, n, _, _, y => plaquetteSum_annihilates (n := n) (fun p => vertexMultiplicity y p / 4)
  | u + 1, n, _, hn, Y => by
    intro B hB A; obtain ⟨hM, hFit⟩ := hR u n hn B hB
    have hnL := hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne T.side)))
    have h0 := (levelShare_angle_facts hS T hD (u + 1) hn Y).1; unfold shareHessian
    rw [bilinearEval_hessian_eq h0, bilinearEval_hessian_eq h0, hessianAtZero_comm h0 A B, and_self,
      levelShare_hessian_polar hSp hS T hD u n hn]
    simp only [fitSlope, hFit, sub_self, zero_mul, add_zero, Finset.sum_const_zero, mul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [← bilinearEval_hessian_eq (levelShare_angle_facts hS T hD u hnL y).1]
    exact (shareHessian_annihilates hSp hS T hD hR u _ hnL y _ hM _).1
end RecursionLemmas
open RecursionLemmas in
theorem classicalQuadraticRecursion_holds (hSp : LevelShareSplits) (hS : LevelSharesFormCurvatureFamily) :
    ∀ {Λ : MomentParameters}, Λ.table.Admissible → ∀ S : MomentPoint Λ,
      (∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (y : TorusSite n)
      (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)),
      (∀ p, IsPlaquetteAt Λ.stepParams.side (S.tower.stage t).depth y p → h p = 0) →
        classicalQuadratic S.tower S.resp t n h y = 0) →
      ClassicalQuadraticStep S ∧ ClassicalQuadraticBase S := by
  intro Λ hD S Kl; let Tb := Λ.table; let y := Λ.floor
  have supportForm_eq (i : Fin Λ.k) {s n : ℕ} [NeZero n] (hs : s ≤ S.data.windowLevel) (hn : Λ.stepParams.n₀ ≤ n) :
      S.supportForm s n i = fun b b' =>
        ∑ y : TorusSite n, classicalQuadratic S.tower S.resp s n (S.weight i _) y b b' := by
    classical
    funext b b'
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hy' : ¬ ∃ p, IsPlaquetteAt Λ.stepParams.side s y p ∧ S.weight i (fineSide Λ.stepParams.side s n) p ≠
      0 := fun h => hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have hz : ∀ v, v = s → ∀ p : TorusPlaquette (fineSide Λ.stepParams.side v n),
        IsPlaquetteAt Λ.stepParams.side v y p → S.weight i (fineSide Λ.stepParams.side v n) p = 0 := by
      rintro v rfl p hp; by_contra hne; exact hy' ⟨p, hp, hne⟩
    rw [Kl s hs n hn y _ (hz _ (S.stage_depth s))]; rfl
  have hρ (t) : (S.tower.stage t).anchorRadius = Tb.ρA := S.stage_anchorRadius t
  have ht0 : (S.tower.stage 0).depth = 0 := S.startsAtWilson.depth_eq
  refine ⟨?_, @fun n _ hn i Y => ?_⟩
  · intro t ht n _ hn i B
    let W (u : ℕ) (Y : TorusSite n) := WeightedResponses.blockMean Tb.side (u + 1) n Y (S.weight i _)
    let U := responseMap Tb.coupling Tb.ρA Tb.side t B
    let f (c : TorusBond n) := MomentLaw.contourAverage Tb.side U c - B c
    have each (Y : TorusSite n) : bilinearEval (classicalQuadratic S.tower S.resp (t + 1) n (S.weight i _) Y) B B =
          ∑ y ∈ TorusLumps.sitesInBlocks Tb.side {Y},
            bilinearEval (classicalQuadratic S.tower S.resp t (n * Tb.side) (S.weight i _) y) U U +
          Tb.coupling / 2 * W t Y * ∑ j : Fin 4, (f (Y, j) ^ 2 + f (Y - unitStep n j, j) ^ 2) := by
      have H := shareHessian_energy hSp hS Tb hD (S.tower.stage t).depth n hn Y B; rw [← hρ t] at H
      let d := (S.tower.stage t).depth
      let R := responseMap Tb.coupling (S.tower.stage t).anchorRadius Tb.side d B
      have hM : R = U := by unfold R U d; rw [hρ, S.stage_depth]
      have hW : W (S.tower.stage t).depth Y = W t Y := by rw [S.stage_depth]
      unfold f; rw [← hM, ← hW]
      unfold classicalQuadratic; rw [bilinearEval_smul_add, classicalRemainder]
      conv_lhs => rhs; rw [bilinearEval_sum]
      simp only [bilinearEval_pullback, classicalQuadratic, bilinearEval_smul_add]
      change _ * bilinearEval (shareHessian Tb.coupling Tb.side (d + 1) Y) B B + _ = _; rw [H]
      refine (sum_shift_aux _ (fun y => WeightedResponses.blockMean Tb.side d (n * Tb.side) y (S.weight i _))
        (fun y => bilinearEval (shareHessian Tb.coupling Tb.side d y) R R)
        (fun y => bilinearEval (classicalRemainder S.tower S.resp t (n * Tb.side) (S.weight i _) y) R R)
        _ _).trans ?_
      refine congrArg₂ (· + ·) rfl ?_
      exact (show ∀ w a s : ℝ, w * (a * (1 / 2 * s)) = a / 2 * w * s from fun w a s => by ring) _ _ _
    have hnL := hn.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne Λ.stepParams.side)))
    rw [supportForm_eq i (Nat.succ_le_of_lt ht) hn, supportForm_eq i ht.le hnL]
    rw [bilinearEval_sum, Finset.sum_congr rfl fun Y _ => each Y, Finset.sum_add_distrib,
      TorusLumps.sum_sitesInBlocks_univ, bilinearEval_sum, sum_blockMean_fit _ (W t) f] <;> rfl
  · let h := S.weight i n; let h' := S.weight i (fineSide Λ.stepParams.side (S.tower.stage 0).depth n)
    have side : n = fineSide Λ.stepParams.side (S.tower.stage 0).depth n := ht0.symm ▸ (by rfl)
    have hh : HEq h h' := congr_arg_heq (S.weight i) side
    have hone := congr_arg_heq constOneWeight side
    have energy (A : TorusBond n → ℝ) : bilinearEval (S.supportForm 0 n i) A A =
          ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), h p * curl A p ^ 2 := by
      rw [supportForm_eq i (Nat.zero_le _) hn, bilinearEval_sum]
      have each (z : TorusSite n) : bilinearEval (classicalQuadratic S.tower S.resp 0 n h' z) A A =
          ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), vertexMultiplicity z p / 4 * h p * curl A p ^ 2 := by
        have hs : shareHessian Λ.stepParams.coupling Λ.stepParams.side (S.tower.stage 0).depth z =
            hessianAtIdentity fun W => siteResponse z W (constOneWeight n) := by
          rw [shareHessian, ht0, levelShare_zero]
        unfold classicalQuadratic; rw [bilinearEval_smul_add, hs, classicalRemainder, remainderHessian]
        refine bilinearEval_level_zero _ z h (fun W => ?_) A; unfold responseRemainder
        rw [S.cold_zero n z W h h' hh, S.cold_zero n z W (constOneWeight n) _ hone]
      erw [Finset.sum_congr rfl fun z _ => each z]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, sum_vertexMultiplicity_sites]; norm_num
    simp only [colourEval, energy]; rw [Finset.sum_comm]
    refine congrArg (fun a : ℝ => (1 / 2) * a) (Finset.sum_congr rfl fun p _ => ?_)
    rw [curlNorm_sq, Finset.mul_sum]
end MomentLaw
end YangMills.Construction
