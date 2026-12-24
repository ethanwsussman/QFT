import YangMills.Lattice.Analysis.HolomorphicAndRealAnalyticFacts
import YangMills.Lattice.Kernel.MultipliersSymbolCharactersAndGreensFunctionsOnClasses
import YangMills.Lattice.Kernel.OneDimensionalLatticeKernels
import YangMills.Foundations.Analysis.ExponentialPowerBounds
noncomputable section
namespace YangMills.Construction.FourDimKernel
open PeriodicLattice.ShortDistanceTwoPoint PeriodicLattice.VectorClasses
def latticeHeatKernel4 (t : ℝ) (z : Fin 4 → ℤ) : ℂ := ∏ μ, LatticeKernel.discreteHeatKernel t (z μ)
def gaussianHeatKernel4 (t : ℝ) (u : Fin 4 → ℝ) : ℝ := ∏ μ, LatticeKernel.gaussianHeatKernel t (u μ)
def torusHeatKernel (n : ℕ) (t : ℝ) (z : Fin 4 → ℤ) : ℂ := (1 / (n : ℂ) ^ 4) *
    ∑ᶠ k ∈ PeriodicLattice.ShortDistanceTwoPoint.momentumSet n, PeriodicLattice.ShortDistanceTwoPoint.expWave k z *
        ((Real.exp (-t * PeriodicLattice.ShortDistanceTwoPoint.laplacianSymbol k) : ℝ) : ℂ)
variable {A R : Type*} [Ring A] [AddCommGroup R] in
def mixedSecondDiff (ν ν' : Fin 4) (f : (Fin 4 → A) → R) : (Fin 4 → A) → R :=
  PeriodicLattice.ShortDistanceTwoPoint.forwardDiff ν (PeriodicLattice.ShortDistanceTwoPoint.backwardDiff ν' f)
def intVecNorm (z : Fin 4 → ℤ) : ℝ := FourVector.euclidNorm fun μ => (z μ : ℝ)
abbrev realVecNorm (u : Fin 4 → ℝ) : ℝ := FourVector.euclidNorm u
end YangMills.Construction.FourDimKernel
end
namespace YangMills.Construction.FreeKernel
open Complex LatticeKernel
namespace HeatKernelGreen.Continuum
open FourDimKernel
noncomputable def sqSum (u : Fin 4 → ℝ) : ℝ := ∑ μ, u μ ^ 2
theorem realVecNorm_sq (u : Fin 4 → ℝ) : realVecNorm u ^ 2 = sqSum u := by
  have h : 0 ≤ FourVector.inner4 u u := Finset.sum_nonneg fun μ _ => mul_self_nonneg (u μ)
  simp only [realVecNorm, FourVector.euclidNorm]
  rw [Real.sq_sqrt h]; simp [FourVector.inner4, sqSum, pow_two]
end HeatKernelGreen.Continuum
open MeasureTheory
theorem gaussianHeatKernel4_eq (t : ℝ) (x : Fin 4 → ℝ) (ht : 0 < t) : FourDimKernel.gaussianHeatKernel4 t x =
    (4 * Real.pi * t) ^ (-2 : ℤ) * Real.exp (-FourDimKernel.realVecNorm x ^ 2 / (4 * t)) := by
  have hs : Real.sqrt (4 * Real.pi * t) ^ 4 = (4 * Real.pi * t) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  unfold FourDimKernel.gaussianHeatKernel4 LatticeKernel.gaussianHeatKernel
  rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs,
    HeatKernelGreen.Continuum.realVecNorm_sq, HeatKernelGreen.Continuum.sqSum,
    show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  rw [div_eq_mul_inv, mul_comm]
lemma laplacianSymbol_eq_four_sin_sq (θ : ℝ) : laplacianSymbol θ = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [laplacianSymbol, Real.sin_sq_eq_half_sub, two_mul (θ / 2), add_halves]; ring
theorem laplacianSymbol_eq_sum (k : Fin 4 → ℝ) :
    PeriodicLattice.ShortDistanceTwoPoint.laplacianSymbol k = ∑ μ, laplacianSymbol (k μ) := by
  unfold PeriodicLattice.ShortDistanceTwoPoint.laplacianSymbol
  exact Finset.sum_congr rfl fun μ _ => (laplacianSymbol_eq_four_sin_sq (k μ)).symm
noncomputable def gaussFourierIntegrand (n : ℕ) (t ξ θ : ℝ) : ℂ :=
  Complex.exp (I * (ξ : ℂ) * (θ : ℂ)) * (I * (θ : ℂ)) ^ n * (Real.exp (-t * θ ^ 2) : ℂ)
theorem continuous_gaussFourierIntegrand (n : ℕ) (t ξ : ℝ) : Continuous (gaussFourierIntegrand n t ξ) := by
  unfold gaussFourierIntegrand; fun_prop
theorem norm_gaussFourierIntegrand (n : ℕ) (t ξ θ : ℝ) :
    ‖gaussFourierIntegrand n t ξ θ‖ = |θ| ^ n * Real.exp (-t * θ ^ 2) := by
  have hrw : I * (ξ : ℂ) * (θ : ℂ) = ((ξ * θ : ℝ) : ℂ) * I := by push_cast; ring
  unfold gaussFourierIntegrand
  rw [norm_mul, norm_mul, hrw, Complex.norm_exp_ofReal_mul_I, one_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
theorem integrable_abs_pow_mul_exp_neg_mul_sq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Integrable fun θ : ℝ => |θ| ^ n * Real.exp (-t * θ ^ 2) := by
  have hi := (integrable_rpow_mul_exp_neg_mul_sq ht
    (s := (n : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).norm
  refine hi.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp only [Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs]; rw [abs_of_pos (Real.exp_pos _)]
theorem integrable_gaussFourierIntegrand {t : ℝ} (ht : 0 < t) (n : ℕ) (ξ : ℝ) :
    Integrable (gaussFourierIntegrand n t ξ) := by
  refine (integrable_abs_pow_mul_exp_neg_mul_sq ht n).mono'
    (continuous_gaussFourierIntegrand n t ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => (norm_gaussFourierIntegrand n t ξ θ).le)
theorem hasDerivAt_gaussFourierIntegrand (n : ℕ) (t y θ : ℝ) : HasDerivAt (fun z : ℝ => gaussFourierIntegrand n t z θ)
      (gaussFourierIntegrand (n + 1) t y θ) y := by
  have ha : HasDerivAt (fun z : ℝ => I * (z : ℂ) * (θ : ℂ)) (I * (θ : ℂ)) y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.const_mul I).mul_const (θ : ℂ)
  have hb := (ha.cexp.mul_const ((I * (θ : ℂ)) ^ n)).mul_const ((Real.exp (-t * θ ^ 2) : ℂ))
  exact hb.congr_deriv (by unfold gaussFourierIntegrand; ring)
theorem hasDerivAt_integral_gaussFourierIntegrand {t : ℝ} (ht : 0 < t) (n : ℕ) (ξ : ℝ) :
    HasDerivAt (fun y : ℝ => ∫ θ : ℝ, gaussFourierIntegrand n t y θ)
      (∫ θ : ℝ, gaussFourierIntegrand (n + 1) t ξ θ) ξ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := ξ) (s := Set.univ)
    (F := fun y θ => gaussFourierIntegrand n t y θ)
    (F' := fun y θ => gaussFourierIntegrand (n + 1) t y θ)
    (bound := fun θ => |θ| ^ (n + 1) * Real.exp (-t * θ ^ 2))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun y =>
      (continuous_gaussFourierIntegrand n t y).aestronglyMeasurable)
    (integrable_gaussFourierIntegrand ht n ξ) (continuous_gaussFourierIntegrand (n + 1) t ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ y _ => (norm_gaussFourierIntegrand (n + 1) t y θ).le)
    (integrable_abs_pow_mul_exp_neg_mul_sq ht (n + 1))
    (Filter.Eventually.of_forall fun θ y _ => hasDerivAt_gaussFourierIntegrand n t y θ)).2
theorem one_div_sqrt_four_pi_mul_eq {t : ℝ} (ht : 0 < t) :
    1 / Real.sqrt (4 * Real.pi * t) = 1 / (2 * Real.pi) * Real.sqrt (Real.pi / t) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp <;> ring
theorem gaussianHeatKernel_eq_fourierIntegral {t : ℝ} (ht : 0 < t) (ξ : ℝ) : ((gaussianHeatKernel t ξ : ℝ) : ℂ) =
    (1 / (2 * (Real.pi : ℂ))) * ∫ θ : ℝ, Complex.exp (I * (ξ : ℂ) * (θ : ℂ)) * (Real.exp (-t * θ ^ 2) : ℂ) := by
  rw [gaussianHeatKernel, div_eq_mul_one_div, one_div_sqrt_four_pi_mul_eq ht, Real.sqrt_eq_rpow]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_cpow (show 0 ≤ Real.pi / t by positivity)]
  rw [fourierIntegral_gaussian (show 0 < (t : ℂ).re from ht) (ξ : ℂ)]; ring
theorem iteratedDeriv_gaussianHeatKernel_eq_fourierIntegral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∀ ξ : ℝ, ((iteratedDeriv n (gaussianHeatKernel t) ξ : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ θ : ℝ, gaussFourierIntegrand n t ξ θ := by
  induction n with
  | zero =>
    intro ξ
    rw [iteratedDeriv_zero, gaussianHeatKernel_eq_fourierIntegral ht]; simp [gaussFourierIntegrand]
  | succ n ih =>
    intro ξ; set D : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ θ : ℝ, gaussFourierIntegrand (n + 1) t ξ θ with hD
    have hc : HasDerivAt (fun y : ℝ => ((iteratedDeriv n (gaussianHeatKernel t) y : ℝ) : ℂ)) D ξ := by
      have hd := (hasDerivAt_integral_gaussFourierIntegrand ht n ξ).const_mul (1 / (2 * (Real.pi : ℂ)))
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall ih)
    have hre : HasDerivAt (iteratedDeriv n (gaussianHeatKernel t)) D.re ξ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ξ hc
    simpa only [iteratedDeriv_succ, hre.deriv] using! hre.ofReal_comp.unique hc
theorem laplacianSymbol_eq_characters (θ : ℝ) :
    (laplacianSymbol θ : ℂ) = 2 - Complex.exp (I * θ) - Complex.exp (-(I * θ)) := by
  have he := Complex.two_cos (θ : ℂ); rw [mul_comm _ I, neg_mul, mul_comm _ I] at he
  unfold laplacianSymbol; push_cast; linear_combination -he

lemma norm_inv_two_pi_le_one : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    div_le_one (by positivity)]
  linarith [Real.pi_gt_three]
theorem continuous_heatSymbolFactor (t : ℝ) :
    Continuous fun θ : ℝ => ((Real.exp (-t * laplacianSymbol θ) : ℝ) : ℂ) := by
  unfold laplacianSymbol; exact Complex.continuous_ofReal.comp (by fun_prop)
theorem diffOp_discreteHeatKernel (t : ℝ) (j : ℤ) (α : DiffKind) :
    diffOp α (discreteHeatKernel t) j = (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (I * (j : ℂ) * (θ : ℂ)) * diffMultiplier α θ * (Real.exp (-t * laplacianSymbol θ) : ℂ) := by
  let F (m : ℤ) (θ : ℝ) := Complex.exp (I * (m : ℂ) * (θ : ℂ)) * (Real.exp (-t * laplacianSymbol θ) : ℂ)
  have hi (m) : IntervalIntegrable (F m) volume (-Real.pi) Real.pi :=
    ((by fun_prop : Continuous fun θ : ℝ => Complex.exp (I * (m : ℂ) * (θ : ℂ))).mul
      (continuous_heatSymbolFactor t)).intervalIntegrable _ _
  have hd (m n : ℤ) : discreteHeatKernel t m - discreteHeatKernel t n =
      (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi, F m θ - F n θ := by
    rw [intervalIntegral.integral_sub (hi m) (hi n), mul_sub]; rfl
  have hdiff : diffOp α (discreteHeatKernel t) j = (1 / (2 * (Real.pi : ℂ))) *
      ∫ θ in (-Real.pi)..Real.pi, diffOp α (fun m => F m θ) j := by
    cases α with
    | identity => rfl
    | forward => exact hd _ _
    | backward => exact hd _ _
    | laplacian =>
      simp only [diffOp, LatticeKernel.fwdDiff, bwdDiff, hd]
      rw [← mul_sub, intervalIntegral.integral_sub ((hi _).sub (hi _)) ((hi _).sub (hi _))]
  rw [hdiff]; congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hadd (d : ℤ) : F (j + d) θ = F j θ * Complex.exp (I * (d : ℂ) * θ) := by
    simp only [F, Int.cast_add, mul_add, add_mul, Complex.exp_add]; ring
  have hp : F (j+1) θ = F j θ * Complex.exp (I * θ) := by simpa using hadd 1
  have hm : F (j-1) θ = F j θ * Complex.exp (-(I * θ)) := by simpa [sub_eq_add_neg] using hadd (-1)
  cases α <;> simp only [diffOp, LatticeKernel.fwdDiff, bwdDiff, add_sub_cancel_right,
    hp, hm, diffMultiplier, laplacianSymbol_eq_characters] <;> unfold F <;> ring
end YangMills.Construction.FreeKernel

noncomputable section
namespace YangMills.Construction.FreeKernel.IntegerDecay
open YangMills.Construction.LatticeKernel MeasureTheory
def fourierIntegrand (T : ℝ) (a a' : ℕ) (n : ℤ) (z : ℂ) : ℂ := Complex.exp (Complex.I * (n : ℂ) * z) *
    (Complex.exp (Complex.I * z) - 1) ^ a * (1 - Complex.exp (-(Complex.I * z))) ^ a' *
    Complex.exp (-(T : ℂ) * (2 - Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))))
def periodIntegral (T : ℝ) (a a' : ℕ) (n : ℤ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (-Real.pi)..Real.pi, fourierIntegrand T a a' n (θ : ℂ)
open Complex in
lemma integral_fourierIntegrand_shift_im (T : ℝ) (a a' : ℕ) (n : ℤ) (σ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, fourierIntegrand T a a' n (θ : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, fourierIntegrand T a a' n ((θ : ℂ) + σ * Complex.I) := by
  have hd : Differentiable ℂ (fourierIntegrand T a a' n) := by unfold fourierIntegrand; fun_prop
  refine ComplexAnalysis.integral_shift_of_periodic hd _ _ _ fun z => ?_
  rw [sub_neg_eq_add, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have h : I * (z + 2 * Real.pi) = I * z + 2 * Real.pi * I := by ring
  have hn : I * (n : ℂ) * (z + 2 * Real.pi) = I * (n : ℂ) * z + (n : ℂ) * (2 * Real.pi * I) := by ring
  simp only [fourierIntegrand, h, hn, Complex.exp_neg, Complex.exp_add, Complex.exp_two_pi_mul_I,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- The same difference multipliers used in the Gaussian comparison extend to
the shifted contour. Their total degree is the order of the difference. -/
lemma diffOp_eq_periodIntegral (T : ℝ) (α : DiffKind) (n : ℤ) : ∃ a b : ℕ, a + b = diffOrder α ∧
      diffOp α (discreteHeatKernel T) n = periodIntegral T a b n := by
  let a := if α = .forward ∨ α = .laplacian then 1 else 0
  let b := if α = .backward ∨ α = .laplacian then 1 else 0
  refine ⟨a,b,by cases α <;> rfl,?_⟩
  rw [diffOp_discreteHeatKernel,periodIntegral]; apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hinv : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hmul : (Complex.exp (Complex.I * θ) - 1) * (1 - Complex.exp (-(Complex.I * θ))) = -(laplacianSymbol θ : ℂ) := by
    rw [laplacianSymbol_eq_characters]; linear_combination -hinv
  have h : (Real.exp (-T * laplacianSymbol θ) : ℂ) =
      Complex.exp (-(T : ℂ) * (2 - Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ)))) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, laplacianSymbol_eq_characters]
  rw [h]
  cases α <;> simp [a,b,fourierIntegrand,diffMultiplier,← hmul]
  ring
lemma norm_exp_add_mul_I_sub_one_le {τ θ : ℝ} (hτ : |τ| ≤ 1) :
    ‖Complex.exp ((τ : ℂ) + (θ : ℂ) * Complex.I) - 1‖ ≤ 2 * (|θ| + |τ|) := by
  have h1 : Complex.exp ((τ : ℂ) + (θ : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * ((Real.exp τ - 1 : ℝ) : ℂ) + (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [Complex.exp_add, mul_comm Complex.I (θ : ℂ)]; push_cast; ring
  have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h3 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have h4 := Real.abs_exp_sub_one_le hτ
  have h5 : ‖((Real.exp τ - 1 : ℝ) : ℂ)‖ = |Real.exp τ - 1| := Complex.norm_real _
  refine h1.symm ▸ (norm_add_le _ _).trans ?_; rw [norm_mul, h2, h5]; linarith [abs_nonneg θ]
lemma heat_exponent_shift_le {T θ s σ : ℝ} (hT : 0 ≤ T) (hσ : |σ| = s) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hTs : T * s ^ 2 ≤ 1) (hTs' : 1 ≤ (T + 1) * s ^ 2) (hθ : |θ| ≤ Real.pi) :
    -T * (2 - Real.exp (-σ) * Real.cos θ - Real.exp σ * Real.cos θ) ≤ 6 - 4 / Real.pi ^ 2 * (θ / s) ^ 2 := by
  have hσ2 : σ ^ 2 = s ^ 2 := by rw [← hσ, sq_abs]
  have hC : Real.cosh σ - 1 ≤ s ^ 2 := by
    have h := hσ2 ▸ Real.cosh_le_exp_half_sq σ
    have hx : |s ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have he := Real.abs_exp_sub_one_le hx; rw [abs_of_nonneg (a := s ^ 2 / 2) (by positivity)] at he
    linarith [le_abs_self (Real.exp (s ^ 2 / 2) - 1)]
  -- The imaginary shift costs at most twice its square in the real symbol.
  have hshift : 2 * (1 - Real.cos θ) - 2 * s ^ 2 ≤ 2 - Real.exp (-σ) * Real.cos θ - Real.exp σ * Real.cos θ := by
    have h := mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh σ)) (sub_nonneg.mpr (Real.cos_le_one θ))
    rw [Real.cosh_eq] at h hC; linarith only [h, hC]
  have hscale : (s ^ 2)⁻¹ ≤ T + 1 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
  have hprofile : 4 / Real.pi ^ 2 * (θ / s) ^ 2 ≤ 2 * (1 - Real.cos θ) * (T + 1) := by
    rw [div_pow, div_eq_mul_inv (θ ^ 2), ← mul_assoc]
    refine mul_le_mul ?_ hscale (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one θ)))
    linear_combination 2 * Real.cos_le_one_sub_mul_cos_sq hθ
  linarith only [mul_le_mul_of_nonneg_left hshift hT, hprofile, hTs, Real.neg_one_le_cos θ]
def gaussianProfile (u : ℝ) : ℝ := (1 + |u|) ^ 3 * Real.exp (-(4 / Real.pi ^ 2) * u ^ 2)
lemma gaussianProfile_nonneg (u : ℝ) : 0 ≤ gaussianProfile u := by unfold gaussianProfile; positivity
lemma integrable_gaussianProfile : Integrable gaussianProfile := by
  unfold gaussianProfile
  simpa only [Real.norm_eq_abs, sq_abs, zero_mul, add_zero, neg_mul] using
    (ExponentialPowerBounds.integrable_one_add_norm_pow_mul_gaussian (volume : Measure ℝ) 3 0
      (show 0 < 4 / Real.pi ^ 2 by positivity))
lemma norm_fourierIntegrand_shift_le {T s σ θ : ℝ} {a a' : ℕ} {n : ℤ} (hT : 0 ≤ T)
    (hσ : |σ| = s) (hs0 : 0 < s) (hs1 : s ≤ 1) (hTs : T * s ^ 2 ≤ 1)
    (hTs' : 1 ≤ (T + 1) * s ^ 2) (hθ : |θ| ≤ Real.pi) (ha : a + a' ≤ 3)
    (hn : (n : ℝ) * σ = |(n : ℝ)| * s) : ‖fourierIntegrand T a a' n ((θ : ℂ) + σ * Complex.I)‖ ≤
      8 * Real.exp 6 * s ^ (a + a') * Real.exp (-(|(n : ℝ)| * s)) * gaussianProfile (θ / s) := by
  set z : ℂ := (θ : ℂ) + σ * Complex.I with hz
  have e1 : Complex.I * z = ((-σ : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
    rw [hz]; push_cast; linear_combination (σ : ℂ) * Complex.I_sq
  have e2 : -(Complex.I * z) = (σ : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
    rw [e1]; push_cast; ring
  have b1 : ‖Complex.exp (Complex.I * z) - 1‖ ≤ 2 * (|θ| + s) := by
    rw [e1]
    have := norm_exp_add_mul_I_sub_one_le (τ := -σ) (θ := θ) (by rw [abs_neg, hσ]; exact hs1)
    rwa [abs_neg, hσ] at this
  have b2 : ‖Complex.exp (-(Complex.I * z)) - 1‖ ≤ 2 * (|θ| + s) := by
    rw [e2]
    have := norm_exp_add_mul_I_sub_one_le (τ := σ) (θ := -θ) (by rw [hσ]; exact hs1)
    rwa [abs_neg, hσ] at this
  have b0 : ‖Complex.exp (Complex.I * (n : ℂ) * z)‖ = Real.exp (-(|(n : ℝ)| * s)) := by
    rw [Complex.norm_exp, ← hn]; congr 1
    rw [(show Complex.I * (n : ℂ) * z = (n : ℂ) * (Complex.I * z) from by ring), e1]; simp
  have b3 : ‖Complex.exp (-(T : ℂ) * (2 - Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))))‖ ≤
      Real.exp (6 - 4 / Real.pi ^ 2 * (θ / s) ^ 2) := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re,
      e2, e1, Complex.exp_re, Complex.exp_re]
    simpa using heat_exponent_shift_le hT hσ hs0 hs1 hTs hTs' hθ
  set u := θ / s with hu
  have hP : 2 * (|θ| + s) = 2 * s * (1 + |u|) := by
    rw [hu, abs_div, abs_of_pos hs0]; field_simp; ring
  have hu1 : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
  have c1 : ‖Complex.exp (Complex.I * z) - 1‖ ^ a * ‖Complex.exp (-(Complex.I * z)) - 1‖ ^ a' ≤
      (2 * (|θ| + s)) ^ (a + a') := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) b1 a)
      (pow_le_pow_left₀ (norm_nonneg _) b2 a') (by positivity) (by positivity)
  have c2 : (2 * (|θ| + s)) ^ (a + a') ≤ 8 * s ^ (a + a') * (1 + |u|) ^ 3 := by
    have hbase : 1 ≤ 2 * (1 + |u|) := by linarith
    rw [hP, mul_right_comm (2 : ℝ) s, mul_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase ha) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hE := Real.exp_pos (-(|(n : ℝ)| * s))
  unfold fourierIntegrand; rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, b0, norm_sub_rev (1 : ℂ)]
  rw [mul_assoc (Real.exp (-(|(n : ℝ)| * s)))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (c1.trans c2) hE.le) b3 (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold gaussianProfile; rw [sub_eq_add_neg, Real.exp_add, neg_mul_eq_neg_mul]; ring_nf
theorem integerHeatKernelDecayBound_holds : ∃ c : ℝ, 0 ≤ c ∧ ∀ T : ℝ, 0 ≤ T → ∀ a : DiffKind, ∀ n : ℤ,
      let s := (Real.sqrt (max T 1))⁻¹
      ‖diffOp a (discreteHeatKernel T) n‖ ≤ c * s ^ (diffOrder a + 1) * Real.exp (-(|(n : ℝ)| * s)) := by
  have hK0 : 0 ≤ ∫ u, gaussianProfile u := integral_nonneg gaussianProfile_nonneg
  set K := ∫ u, gaussianProfile u with hK; refine ⟨8 * Real.exp 6 * K, by positivity, fun T hT α n => ?_⟩
  obtain ⟨a,a',hd,he⟩ := diffOp_eq_periodIntegral T α n
  have ha : a + a' ≤ 3 := hd.trans_le (by cases α <;> decide)
  dsimp only; rw [he,← hd]
  have hpi := Real.pi_pos; have hϑ1 : 1 ≤ max T 1 := le_max_right _ _
  have hϑT : T ≤ max T 1 := le_max_left _ _
  have hϑT' : max T 1 ≤ T + 1 := max_le (by linarith) (by linarith)
  set ϑ := max T 1 with hϑ; have hϑ0 : 0 < ϑ := by linarith
  set s := (Real.sqrt ϑ)⁻¹ with hs; have hsq : 1 ≤ Real.sqrt ϑ := Real.one_le_sqrt.mpr hϑ1
  have hs0 : 0 < s := inv_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hsq
  have hss : s ^ 2 = ϑ⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hϑ0.le]
  have hTs : T * s ^ 2 ≤ 1 := by rwa [hss, ← div_eq_mul_inv, div_le_one hϑ0]
  have hTs' : 1 ≤ (T + 1) * s ^ 2 := by rwa [hss, ← div_eq_mul_inv, one_le_div hϑ0]
  obtain ⟨σ, hσ, hn⟩ : ∃ σ : ℝ, |σ| = s ∧ (n : ℝ) * σ = |(n : ℝ)| * s := by
    exact (le_total 0 (n : ℝ)).elim (fun h => ⟨s, abs_of_pos hs0, by rw [abs_of_nonneg h]⟩)
      (fun h => ⟨-s, by rw [abs_neg, abs_of_pos hs0], by rw [abs_of_nonpos h]; ring⟩)
  set L := 8 * Real.exp 6 * s ^ (a + a') * Real.exp (-(|(n : ℝ)| * s)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hcont : Continuous fun θ : ℝ => L * gaussianProfile (θ / s) := by unfold gaussianProfile; fun_prop
  have hint : ‖∫ θ in (-Real.pi)..Real.pi, fourierIntegrand T a a' n ((θ : ℂ) + σ * Complex.I)‖ ≤
      ∫ θ in (-Real.pi)..Real.pi, L * gaussianProfile (θ / s) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · refine Filter.Eventually.of_forall fun θ hθ => ?_
      exact norm_fourierIntegrand_shift_le hT hσ hs0 hs1 hTs hTs' (abs_le.mpr ⟨hθ.1.le, hθ.2⟩) ha hn
    · exact hcont.intervalIntegrable _ _
  have hup : ∫ θ in (-Real.pi)..Real.pi, L * gaussianProfile (θ / s) ≤ L * (s * K) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    calc ∫ θ in Set.Ioc (-Real.pi) Real.pi, gaussianProfile (θ / s)
        ≤ ∫ θ, gaussianProfile (θ / s) :=
          setIntegral_le_integral (integrable_gaussianProfile.comp_div hs0.ne')
            (Filter.Eventually.of_forall fun _ => gaussianProfile_nonneg _)
      _ = s * K := by rw [Measure.integral_comp_div gaussianProfile s, abs_of_pos hs0, smul_eq_mul]
  rw [periodIntegral, integral_fourierIntegrand_shift_im T a a' n σ, norm_mul]
  refine ((mul_le_of_le_one_left (norm_nonneg _) norm_inv_two_pi_le_one).trans (hint.trans hup)).trans_eq ?_
  rw [hL, pow_succ]; ring
end YangMills.Construction.FreeKernel.IntegerDecay

namespace YangMills.Construction.FreeKernel.HeatKernelSeries
open Complex LatticeKernel
open scoped Real
local instance instTwoPiPos : Fact (0 < 2 * π) := Fact.mk Real.two_pi_pos
private theorem summable_kernel {t : ℝ} (ht : 0 < t) : Summable (discreteHeatKernel t) := by
  obtain ⟨c, _, hi⟩ := IntegerDecay.integerHeatKernelDecayBound_holds
  let r := (Real.sqrt (max t 1))⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hs : Summable (fun j : ℤ => Real.exp (-r * |(j : ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  refine .of_norm_bounded (g := fun j : ℤ => c * r * Real.exp (-r * |(j : ℝ)|)) (hs.mul_left _) fun j => ?_
  simpa [r,diffOp,diffOrder,neg_mul,mul_comm] using hi t ht.le .identity j
private theorem wave (j : ℤ) (x : ℝ) : AddCircle.fourier j (x : AddCircle (2 * π)) = Complex.exp (I * (j : ℂ) * x) := by
  rw [fourier_coe_apply]; have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; apply congrArg Complex.exp; field_simp
theorem discreteHeatKernelSeries_holds (t : ℝ) (ht : 0 < t) (x : ℝ) : HasSum (fun j : ℤ => discreteHeatKernel t j *
    Complex.exp (-(I * (j : ℂ) * (x : ℂ)))) ((Real.exp (-t * laplacianSymbol x) : ℝ) : ℂ) := by
  let F : C(AddCircle (2 * π), ℂ) := ⟨fun z => (Real.exp (-t * (2 - 2 * (AddCircle.fourier 1 z).re)) : ℂ), by fun_prop⟩
  have hF (y : ℝ) : F (y : AddCircle (2 * π)) = (Real.exp (-t * laplacianSymbol y) : ℂ) := by
    simp only [F, ContinuousMap.coe_mk, wave, Int.cast_one, mul_one, laplacianSymbol]; simp [Complex.exp_re]
  have h (j : ℤ) : AddCircle.fourierCoeff F (-j) = discreteHeatKernel t j := by
    rw [fourierCoeff_eq_intervalIntegral F _ (-π), neg_neg, show -π + 2 * π = π by ring]
    simp only [wave, hF, smul_eq_mul, real_smul, ofReal_div, ofReal_one, ofReal_mul,
      Complex.ofReal_ofNat, discreteHeatKernel]
  have hs : Summable (AddCircle.fourierCoeff F) := by
    apply (Equiv.neg ℤ).summable_iff.mp
    simpa only [Function.comp_def, Equiv.neg_apply, h] using summable_kernel ht
  have H := (Equiv.neg ℤ).hasSum_iff.mpr
    (AddCircle.hasSum_fourier_series_apply_of_summable (f := F) hs (x : AddCircle (2 * π)))
  simpa only [Function.comp_def, Equiv.neg_apply, h, hF, wave, Int.cast_neg, smul_eq_mul, mul_neg, neg_mul] using H
end YangMills.Construction.FreeKernel.HeatKernelSeries
end
