import Mathlib
noncomputable section
open MeasureTheory

namespace YangMills.Construction.ColdStepAtMirrorFrames
abbrev BondVector : Type := EuclideanSpace ℝ (Fin 3)
abbrev BondField (ι : Type) : Type := ι → BondVector
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
theorem isCompact_bondField_le (ρ : ℝ) : IsCompact {η : BondField ι | ∀ b, ‖η b‖ ≤ ρ} := by
  have h : {η : BondField ι | ∀ b, ‖η b‖ ≤ ρ} = Set.pi Set.univ fun _ => Metric.closedBall (0 : BondVector) ρ := by
    ext η; simp
  exact h.symm ▸ isCompact_univ_pi fun _ => isCompact_closedBall _ _
def bondVariation (b : ι) (e : BondVector) : BondField ι := Pi.single b e
def bondBasisVector (k : ι × Fin 3) : BondField ι := bondVariation k.1 (EuclideanSpace.single k.2 1)
theorem bondBasisVector_apply (k : ι × Fin 3) (b : ι) (α : Fin 3) :
    bondBasisVector k b α = if k = (b, α) then 1 else 0 := by
  rcases k with ⟨i, l⟩
  by_cases h : b = i
  · simp [bondBasisVector, bondVariation, h, PiLp.single_apply, eq_comm]
  · simp [bondBasisVector, bondVariation, Ne.symm h]
theorem eq_sum_bondBasisVector (u : BondField ι) : u = ∑ k : ι × Fin 3, u k.1 k.2 • bondBasisVector k := funext fun b => by
  ext α; simp [Finset.sum_apply, bondBasisVector_apply, mul_ite]

-- The coordinate formula is shared by the matrix and Hessian arguments.
private theorem bilinear_basis_sum (H : BondField ι →L[ℝ] BondField ι →L[ℝ] ℝ) (u v : BondField ι) :
    H v u = ∑ i : ι × Fin 3, ∑ j : ι × Fin 3, H (bondBasisVector j) (bondBasisVector i) * (u i.1 i.2 * v j.1 j.2) := by
  conv_lhs => rw [eq_sum_bondBasisVector u, eq_sum_bondBasisVector v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem posDef_of_bondVariation {H : BondField ι →L[ℝ] BondField ι →L[ℝ] ℝ}
    (hsymm : ∀ u v, H u v = H v u) (hpd : ∀ v, v ≠ 0 → 0 < H v v) {A : Matrix (ι × Fin 3) (ι × Fin 3) ℝ}
    (hA : ∀ i j, A i j = H (bondVariation j.1 (EuclideanSpace.single j.2 1))
    (bondVariation i.1 (EuclideanSpace.single i.2 1))) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (@fun c hc => ?_)
  · ext i j; simp only [Matrix.conjTranspose_apply, hA, star_trivial]; exact hsymm _ _
  · let v : BondField ι := fun b => WithLp.toLp 2 fun i => c (b, i)
    have hv : v ≠ 0 := fun h => hc (funext fun i => by
      change v i.1 i.2 = 0; rw [h]
      rfl)
    refine lt_of_lt_of_eq (hpd v hv) ?_; rw [bilinear_basis_sum]
    simp only [dotProduct, Matrix.mulVec, hA, star_trivial, Pi.star_apply, Finset.mul_sum, bondBasisVector]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_left_comm]
def bondPartialDeriv (f : BondField ι → ℝ) (b : ι) (η : BondField ι) (e : BondVector) : ℝ :=
  fderiv ℝ f η (bondVariation b e)
def bondGradNorm (f : BondField ι → ℝ) (b : ι) (η : BondField ι) : ℝ :=
  ‖(fderiv ℝ f η).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) b)‖
theorem bondGradNorm_continuousOn_of_isOpen {O : Set (BondField ι)} (hO : IsOpen O)
    {f : BondField ι → ℝ} (hf : ContDiffOn ℝ 1 f O) (b : ι) : ContinuousOn (bondGradNorm f b) O :=
  ((hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const).norm

namespace BondSumCalculus
variable {S : Finset ι} {G : ι → BondVector → ℝ} {η : BondField ι}

omit [DecidableEq ι] in
theorem hasFDerivAt_sum {D : ι → BondVector →L[ℝ] ℝ} (h : ∀ b ∈ S, HasFDerivAt (G b) (D b) (η b)) :
    HasFDerivAt (fun ζ : BondField ι => ∑ b ∈ S, G b (ζ b)) (∑ b ∈ S, (D b).comp (ContinuousLinearMap.proj b)) η :=
  HasFDerivAt.fun_sum fun b hb => (h b hb).comp η (hasFDerivAt_apply (𝕜 := ℝ) b η)

theorem fderiv_sum_bondVariation {D : ι → BondVector →L[ℝ] ℝ}
    (h : ∀ b ∈ S, HasFDerivAt (G b) (D b) (η b)) (b : ι) (u : BondVector) :
    fderiv ℝ (fun ζ : BondField ι => ∑ i ∈ S, G i (ζ i)) η (bondVariation b u) =
      if b ∈ S then D b u else 0 := by
  rw [(hasFDerivAt_sum h).fderiv]
  simp only [bondVariation, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hb : b ∈ S <;> simp [Pi.single_apply, apply_ite, hb]

theorem hasFDerivAt_mul_norm_sq (c : ℝ) (x : BondVector) :
    HasFDerivAt (fun z : BondVector => c * ‖z‖ ^ 2) ((2 * c) • innerSL ℝ x) x := by
  refine (((hasFDerivAt_id x).norm_sq).const_mul c).congr_fderiv ?_; ext y
  simp; ring

theorem fderiv_weightedNormSq_bondVariation (S : Finset ι) (w : ι → ℝ) (η : BondField ι) (b : ι) (e : BondVector) :
    fderiv ℝ (fun ζ : BondField ι => ∑ i ∈ S, w i * ‖ζ i‖ ^ 2) η (bondVariation b e) =
      if b ∈ S then 2 * w b * inner ℝ (η b) e else 0 := by
  simpa only [smul_apply, smul_eq_mul, innerSL_apply_apply] using
    fderiv_sum_bondVariation (S := S) (η := η) (fun i _ => hasFDerivAt_mul_norm_sq (w i) (η i)) b e
end BondSumCalculus

def secondDerivAlong (Ψ : BondField ι → ℝ) (η u v : BondField ι) : ℝ := fderiv ℝ (fun ζ => fderiv ℝ Ψ ζ u) η v

omit [DecidableEq ι] in
theorem secondDerivAlong_of_differentiableAt (E : BondField ι → ℝ) (z u w : BondField ι)
    (hz : DifferentiableAt ℝ (fderiv ℝ E) z) : secondDerivAlong E z u w = fderiv ℝ (fderiv ℝ E) z w u := by
  have h := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hz.hasFDerivAt
  exact congrArg (fun L : BondField ι →L[ℝ] ℝ => L w) h.fderiv

theorem secondDerivAlong_eq_basis_sum (E : BondField ι → ℝ) (z u v : BondField ι)
    (hd : DifferentiableAt ℝ (fderiv ℝ E) z) : secondDerivAlong E z u v =
      ∑ i, ∑ j, secondDerivAlong E z (bondBasisVector i) (bondBasisVector j) * (u i.1 i.2 * v j.1 j.2) := by
  simp only [secondDerivAlong_of_differentiableAt E z _ _ hd]; exact bilinear_basis_sum _ u v

def radialWeightProd (r : ℝ → ℝ) (η : BondField ι) : ℝ := ∏ b, r ‖η b‖
def ballDensity (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (η : BondField ι) : ℝ := radialWeightProd r η * Real.exp (- Ψ η)
def ballExpectation (r : ℝ → ℝ) (Ψ f : BondField ι → ℝ) : ℝ := (∫ η, f η * ballDensity r Ψ η) / ∫ η, ballDensity r Ψ η
namespace BallExpectation
omit [DecidableEq ι]
variable {r : ℝ → ℝ} {Ψ f g : BondField ι → ℝ}

theorem const (hm : 0 < ∫ η, ballDensity r Ψ η) (c : ℝ) : ballExpectation r Ψ (fun _ => c) = c := by
  unfold ballExpectation; rw [integral_const_mul, mul_div_cancel_right₀ _ hm.ne']

theorem add (hf : Integrable fun η => f η * ballDensity r Ψ η) (hg : Integrable fun η => g η * ballDensity r Ψ η) :
    ballExpectation r Ψ (fun η => f η + g η) = ballExpectation r Ψ f + ballExpectation r Ψ g := by
  unfold ballExpectation; simp_rw [add_mul]; rw [integral_add hf hg, add_div]

theorem const_mul (c : ℝ) : ballExpectation r Ψ (fun η => c * f η) = c * ballExpectation r Ψ f := by
  unfold ballExpectation; simp_rw [mul_assoc, integral_const_mul, mul_div_assoc']

theorem finsetSum {J : Type} (s : Finset J) {f : J → BondField ι → ℝ} (hf : ∀ j ∈ s, Integrable fun η => f j η *
    ballDensity r Ψ η) : ballExpectation r Ψ (fun η => ∑ j ∈ s, f j η) = ∑ j ∈ s, ballExpectation r Ψ (f j) := by
  unfold ballExpectation
  simp_rw [Finset.sum_mul]; rw [integral_finsetSum s hf, Finset.sum_div]

theorem congr_of_density_ne_zero (h : ∀ η, ballDensity r Ψ η ≠ 0 → f η = g η) :
    ballExpectation r Ψ f = ballExpectation r Ψ g := by
  unfold ballExpectation; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  by_cases hη : ballDensity r Ψ η = 0
  · simp only [hη, mul_zero]
  · exact congrArg (fun x => x * ballDensity r Ψ η) (h η hη)

theorem mono_of_density_ne_zero (hn : ∀ η, 0 ≤ ballDensity r Ψ η)
    (hf : Integrable fun η => f η * ballDensity r Ψ η) (hg : Integrable fun η => g η * ballDensity r Ψ η)
    (h : ∀ η, ballDensity r Ψ η ≠ 0 → f η ≤ g η) : ballExpectation r Ψ f ≤ ballExpectation r Ψ g := by
  refine div_le_div_of_nonneg_right (integral_mono hf hg fun η => ?_) (integral_nonneg hn)
  by_cases hη : ballDensity r Ψ η = 0
  · simp only [hη, mul_zero, le_refl]
  · exact mul_le_mul_of_nonneg_right (h η hη) (hn η)

end BallExpectation

theorem abs_integral_mul_density_le_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w f : Ω → ℝ} {B : ℝ} (hw : Integrable w μ) (hn : ∀ x, 0 ≤ w x)
    (hf : ∀ x, w x ≠ 0 → |f x| ≤ B) : |∫ x, f x * w x ∂μ| ≤ B * ∫ x, w x ∂μ := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]; apply norm_integral_le_of_norm_le (hw.const_mul B)
  refine Filter.Eventually.of_forall fun x => ?_; by_cases hx : w x = 0
  · simp [hx]
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn x)]; exact mul_le_mul_of_nonneg_right (hf x hx) (hn x)

theorem abs_ballExpectation_le_of_support {r : ℝ → ℝ} {Ψ f : BondField ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hn : ∀ x, 0 ≤ ballDensity r Ψ x)
    (hf : ∀ x, ballDensity r Ψ x ≠ 0 → |f x| ≤ B) : |ballExpectation r Ψ f| ≤ B := by
  unfold ballExpectation; by_cases hi : Integrable (ballDensity r Ψ)
  · have hmass : 0 ≤ ∫ η, ballDensity r Ψ η := integral_nonneg hn; rw [abs_div, abs_of_nonneg hmass]
    exact div_le_of_le_mul₀ hmass hB (abs_integral_mul_density_le_mass hi hn hf)
  · rwa [integral_undef hi, div_zero, abs_zero]


def ballCovariance (r : ℝ → ℝ) (Ψ f g : BondField ι → ℝ) : ℝ :=
  ballExpectation r Ψ (fun η => f η * g η) - ballExpectation r Ψ f * ballExpectation r Ψ g
def ballL2Norm (r : ℝ → ℝ) (Ψ h : BondField ι → ℝ) : ℝ := Real.sqrt (ballExpectation r Ψ fun η => h η ^ 2)
structure IsRadialCutoff (ρ : ℝ) (r : ℝ → ℝ) : Prop where
  pos : ∀ u, 0 ≤ u → u < ρ → 0 < r u
  zero : ∀ u, ρ ≤ u → r u = 0
  one : ∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → r u = 1
  smooth : ContDiff ℝ 1 r
  anti : ∀ u, 0 ≤ u → deriv r u ≤ 0
theorem contDiff_norm_of_const_near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) {c a : ℝ} (hc : 0 < c)
    (h : ∀ u, 0 ≤ u → u < c → f u = a) : ContDiff ℝ k (fun x : E => f ‖x‖) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x = 0
  · subst x
    have he : (fun x : E => f ‖x‖) =ᶠ[nhds (0 : E)] fun _ => a := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with v hv
      exact h _ (norm_nonneg _) (by simpa using hv)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact hf.contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem IsRadialCutoff.contDiff_norm {ρ : ℝ} {r : ℝ → ℝ} (hr : IsRadialCutoff ρ r) (hρ : 0 < ρ) :
    ContDiff ℝ 1 (fun x : BondVector => r ‖x‖) :=
  contDiff_norm_of_const_near_zero hr.smooth (by positivity : 0 < 5 * ρ / 8)
    (fun u hu hlt => hr.one u hu hlt.le)

theorem IsRadialCutoff.contDiff_prod {ρ : ℝ} {r : ℝ → ℝ} (hr : IsRadialCutoff ρ r) (hρ : 0 < ρ) :
    ContDiff ℝ 1 (radialWeightProd (ι := ι) r) := by
  unfold radialWeightProd; apply _root_.contDiff_prod
  exact fun b _ => (hr.contDiff_norm hρ).comp (contDiff_apply ℝ (fun _ => BondVector) b)

theorem norm_lt_of_radial_prod_ne_zero {ρ : ℝ} {r : ℝ → ℝ} (hr : ∀ u, ρ ≤ u → r u = 0)
    {x : BondField ι} (hx : radialWeightProd r x ≠ 0) (b : ι) : ‖x b‖ < ρ := by
  classical
  by_contra hb; exact hx (Finset.prod_eq_zero (Finset.mem_univ b) (hr _ (not_lt.mp hb)))

theorem radial_prod_hasCompactSupport {ρ : ℝ} {r : ℝ → ℝ} (hρ : 0 ≤ ρ) (hr : ∀ u, ρ ≤ u → r u = 0) :
    HasCompactSupport (radialWeightProd (ι := ι) r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : BondField ι) ρ) fun x hx => ?_
  by_contra hn; apply hx; rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg hρ).mpr fun b => (norm_lt_of_radial_prod_ne_zero hr hn b).le

theorem contDiff_ballDensity_of_contDiff_norm {r : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    (hr : ContDiff ℝ 1 (fun x : BondVector => r ‖x‖)) (hΨ : ContDiff ℝ 1 Ψ) : ContDiff ℝ 1 (ballDensity r Ψ) := by
  exact (_root_.contDiff_prod fun b _ => hr.comp (contDiff_apply ℝ (fun _ => BondVector) b)).mul hΨ.neg.exp

theorem fderiv_ballDensity_of_differentiableAt {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} {x : BondField ι}
    (hr : DifferentiableAt ℝ (radialWeightProd r) x) (hΨ : DifferentiableAt ℝ Ψ x) (v : BondField ι) :
    fderiv ℝ (ballDensity r Ψ) x v = Real.exp (-Ψ x) * fderiv ℝ (radialWeightProd r) x v -
      ballDensity r Ψ x * fderiv ℝ Ψ x v := by
  have hd : fderiv ℝ (fun y => radialWeightProd r y * Real.exp (-Ψ y)) x = _ :=
    (hr.hasFDerivAt.mul hΨ.hasFDerivAt.neg.exp).fderiv
  unfold ballDensity; rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul, _root_.neg_apply, Pi.neg_apply]; ring

theorem IsRadialCutoff.nonneg {ρ : ℝ} {r : ℝ → ℝ} (hr : IsRadialCutoff ρ r) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ r t := by
  rcases lt_or_ge t ρ with h | h
  · exact (hr.pos t ht h).le
  · rw [hr.zero t h]

theorem IsRadialCutoff.ballDensity_nonneg {ρ : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ}
    (hr : IsRadialCutoff ρ r) (x : BondField ι) : 0 ≤ ballDensity r Ψ x :=
  mul_nonneg (Finset.prod_nonneg fun b _ => hr.nonneg (norm_nonneg (x b))) (Real.exp_pos _).le

theorem hasCompactSupport_ballDensity_of_zero {ρ : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ} (hρ : 0 ≤ ρ) (hr : ∀ t,
    ρ ≤ t → r t = 0) : HasCompactSupport (ballDensity r Ψ) := (radial_prod_hasCompactSupport hρ hr).mul_right

structure IsUniformlyConvexDecaying (ρ m κ : ℝ) (d : ι → ι → ℝ) (Ψ : BondField ι → ℝ) (K : ι → ι → ℝ) :
    Prop where
  smooth : ContDiff ℝ 3 Ψ
  floor : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ u : BondField ι, 2 * m * ∑ b, ‖u b‖ ^ 2 ≤ secondDerivAlong Ψ η u u
  kernel : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → ∀ (b b' : ι) (e e' : BondVector),
    |secondDerivAlong Ψ η (bondVariation b e) (bondVariation b' e')| ≤ K b b' * ‖e‖ * ‖e'‖
  symm : ∀ b b', K b b' = K b' b
  standingConstraints : ∀ b, ∑ b', K b b' * (Real.exp (2 * κ * d b b') - 1) ≤ m
structure IsPseudoMetricOnBonds (d : ι → ι → ℝ) : Prop where
  self : ∀ b, d b b = 0
  symm : ∀ b b', d b b' = d b' b
  triangle : ∀ b b' b'', d b b'' ≤ d b b' + d b' b''
theorem IsPseudoMetricOnBonds.comp {α : Type} {d : ι → ι → ℝ}
    (hd : IsPseudoMetricOnBonds d) (i : α → ι) : IsPseudoMetricOnBonds (fun a b => d (i a) (i b)) :=
  ⟨fun a => hd.self (i a), fun a b => hd.symm (i a) (i b), fun a b c => hd.triangle (i a) (i b) (i c)⟩
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def IsConvexClassMember (ρ m κ : ℝ) (d : ι → ι → ℝ) (P : BondField ι → ℝ) : Prop :=
  ∃ (Φ : BondField ι → ℝ) (K : ι → ι → ℝ), (∀ η, (∀ b, ‖η b‖ < ρ) → Φ η = P η) ∧ IsUniformlyConvexDecaying ρ m κ d Φ K ∧
    ∀ (b : ι) (e : BondVector), |bondPartialDeriv Φ b 0 e| ≤ Real.sqrt m * ‖e‖
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
def openPolyball (ι : Type) (ρ : ℝ) : Set (BondField ι) := {η | ∀ b, ‖η b‖ < ρ}
theorem isOpen_openPolyball {ι : Type} [Fintype ι] (ρ : ℝ) : IsOpen (openPolyball ι ρ) := by
  simp only [openPolyball, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun b => isOpen_lt (continuous_norm.comp (continuous_apply b)) continuous_const
variable {ι : Type}
def segmentInterpolant (A B : BondField ι → ℝ) (v : ℝ) : BondField ι → ℝ := fun η => v * B η + (1 - v) * A η
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
variable {ι κ P : Type} [Fintype ι] [DecidableEq ι]
def IsAdmissiblePotential (ρ m r : ℝ) (d : ι → ι → ℝ) (Ψ : BondField ι → ℝ) : Prop :=
  ∃ K, IsUniformlyConvexDecaying ρ m r d Ψ K ∧
    ∀ (b : ι) (e : BondVector), |bondPartialDeriv Ψ b 0 e| ≤ Real.sqrt m * ‖e‖
theorem IsAdmissiblePotential.exists_kernel {ρ m r : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ}
    (h : IsAdmissiblePotential ρ m r d Ψ) : ∃ K, IsUniformlyConvexDecaying ρ m r d Ψ K := h.imp fun _ hK => hK.1
theorem IsAdmissiblePotential.continuous {ρ m r : ℝ} {d : ι → ι → ℝ} {Ψ : BondField ι → ℝ}
    (h : IsAdmissiblePotential ρ m r d Ψ) : Continuous Ψ := h.exists_kernel.elim fun _ hK => hK.smooth.continuous
def halfSqNormOn (μ : ℝ) (Λ : Finset ι) (η : BondField ι) : ℝ := ∑ b ∈ Λ, μ / 2 * ‖η b‖ ^ 2
def restrictToBonds (Λ : Finset ι) (η : BondField ι) : BondField ι := fun b => if b ∈ Λ then η b else 0
def frozenPotential (Λ : Finset ι) (μ : ℝ) (Ψ : BondField ι → ℝ) (η : BondField ι) : ℝ :=
  Ψ (restrictToBonds Λ η) + halfSqNormOn μ Λᶜ η
def pushforwardField [Fintype κ] (j : κ → ι) (ξ : BondField κ) : BondField ι :=
  fun b => ∑ k, if j k = b then ξ k else 0
def weightedSqNormNear (r : ℝ) (pos : ι → P) (D : P → P → ℝ) (z : P) (η : BondField ι) : ℝ :=
  ∑ b, Real.exp (-(2 ^ 5 * r * D (pos b) z)) * ‖η b‖ ^ 2
structure IsLocalTermAt (ρ r c x : ℝ) (pos : ι → P) (D : P → P → ℝ) (z : P)
    (θ : BondField ι → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 θ (openPolyball ι ρ)
  slope : ∀ η ∈ openPolyball ι ρ, ∀ b, bondGradNorm θ b η ≤
    c * (x * Real.sqrt (weightedSqNormNear r pos D z η) + 1) * Real.exp (-(2 ^ 5 * r * D (pos b) z))
  second : ∀ η ∈ openPolyball ι ρ, ∀ (b b' : ι) (e e' : BondVector),
    |secondDerivAlong θ η (bondVariation b e) (bondVariation b' e')| ≤
      c * x * Real.exp (-(2 ^ 5 * r * max (D (pos b) z) (D (pos b') z))) * ‖e‖ * ‖e'‖
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames
namespace LocalCalculus
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
noncomputable def pushforwardFieldCLM (j : κ → ι) : BondField κ →L[ℝ] BondField ι := LinearMap.toContinuousLinearMap
    { toFun := pushforwardField j
      map_add' := fun ξ ζ => funext fun b => by
        simp only [pushforwardField, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_ite, add_zero]
      map_smul' := fun v ξ => funext fun b => by
        simp only [pushforwardField, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_ite, smul_zero] }
theorem pushforwardFieldCLM_apply (j : κ → ι) (ξ : BondField κ) : pushforwardFieldCLM j ξ = pushforwardField j ξ := rfl
theorem pushforwardField_apply_image (j : κ → ι) (hj : Function.Injective j) (ξ : BondField κ) (k : κ) :
    pushforwardField j ξ (j k) = ξ k := by simp [pushforwardField, hj.eq_iff]
theorem pushforwardField_apply_of_not_mem_range (j : κ → ι) (ξ : BondField κ) (b : ι) (h : ∀ k, j k ≠ b) :
    pushforwardField j ξ b = 0 := by unfold pushforwardField; simp [h]
theorem pushforwardField_bondVariation (j : κ → ι) (hj : Function.Injective j) (k : κ) (v : BondVector) :
    pushforwardField j (bondVariation k v) = bondVariation (j k) v := funext fun b => by
  by_cases h : b = j k
  · rw [h, pushforwardField_apply_image j hj]; simp [bondVariation]
  · rw [pushforwardField, Fintype.sum_eq_single k]
    · simp [bondVariation, h, Ne.symm h]
    · intro u hu; simp [bondVariation, hu]
theorem norm_pushforwardField_apply_le (j : κ → ι) (hj : Function.Injective j) (ξ : BondField κ)
    {R : ℝ} (hR : 0 ≤ R) (hξ : ∀ k, ‖ξ k‖ ≤ R) (b : ι) : ‖pushforwardField j ξ b‖ ≤ R := by
  by_cases h : ∃ k, j k = b
  · obtain ⟨k, rfl⟩ := h
    rw [pushforwardField_apply_image j hj]; exact hξ k
  · rw [pushforwardField_apply_of_not_mem_range j ξ b (not_exists.1 h)]; simpa using hR
end LocalCalculus
end YangMills.Construction.ColdStepAtMirrorFrames

namespace YangMills.Construction.ColdStepAtMirrorFrames.FrozenPotentialFactorization
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem integral_eq_mul_of_factor_subtype (Λ : Finset ι) (N : BondField {b // b ∈ Λ} → ℝ)
    (C : BondField {b // b ∉ Λ} → ℝ) (φ : BondField ι → ℝ) (hφ : ∀ η, φ η = N (fun x => η x) * C (fun x => η x)) :
    ∫ η, φ η = (∫ ξ, N ξ) * ∫ ζ, C ζ := by
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : ι => BondVector) (fun b => b ∈ Λ)
  rw [show (Subtype.fintype fun b => b ∈ Λ) = Finset.Subtype.fintype Λ from Subsingleton.elim _ _] at hp
  have hcomp := hp.integral_comp' (g := fun z : BondField {b // b ∈ Λ} × BondField {b // b ∉ Λ} =>
    N z.1 * C z.2)
  have hrw (η : BondField ι) : φ η = (fun z : BondField {b // b ∈ Λ} × BondField {b // b ∉ Λ} =>
      N z.1 * C z.2) (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => BondVector) (fun b => b ∈ Λ) η) :=
    hφ η
  simp only [hrw]
  rw [hcomp, Measure.volume_eq_prod]; exact integral_prod_mul (μ := volume) (ν := volume) N C
theorem integral_comp_equiv (S : Type) [Fintype S] [DecidableEq S] (e : κ ≃ S) (N : BondField S → ℝ) :
    ∫ ξ : BondField κ, N (fun s => ξ (e.symm s)) = ∫ ξ, N ξ := by
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : S => BondVector) e :).integral_comp' (g := N)]
  congr 1; funext ξ
  congr 1; funext s; obtain ⟨k, rfl⟩ := e.surjective s
  simp [MeasurableEquiv.piCongrLeft]
theorem restrictToBonds_eq_pushforward (Λ : Finset ι) (e : κ ≃ {b // b ∈ Λ}) (η : BondField ι) :
    restrictToBonds Λ η = pushforwardField (fun k => (e k).1) (fun k => η (e k)) := by
  let j := fun k => (e k).1
  have hj : Function.Injective j := fun a b h => e.injective (Subtype.ext h)
  funext b; by_cases hb : b ∈ Λ
  · obtain ⟨k, hk⟩ := e.surjective ⟨b, hb⟩
    simpa [j, hk, restrictToBonds, hb] using (LocalCalculus.pushforwardField_apply_image j hj (fun k => η (e k)) k).symm
  · rw [LocalCalculus.pushforwardField_apply_of_not_mem_range (fun k => (e k).1) _ b (fun k h => hb (h ▸ (e k).2))]
    simp [restrictToBonds, hb]
variable (Λ : Finset ι) (e : κ ≃ {b // b ∈ Λ}) (μ : ℝ)
theorem integral_mul_frozenPotential (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (H : BondField κ → ℝ) :
    ∫ η, H (fun k => η (e k)) * ballDensity r (frozenPotential Λ μ Ψ) η =
      (∫ ξ, H ξ * ballDensity r (fun ξ => Ψ (pushforwardField (fun k => (e k).1) ξ)) ξ) *
        ∫ ζ : BondField {b // b ∉ Λ}, ballDensity r (fun ζ => ∑ c, μ / 2 * ‖ζ c‖ ^ 2) ζ := by
  let N := fun ξ : BondField κ => H ξ * ballDensity r (fun ξ => Ψ (pushforwardField (fun k => (e k).1) ξ)) ξ
  let C := ballDensity r (fun ζ : BondField {b // b ∉ Λ} => ∑ c, μ / 2 * ‖ζ c‖ ^ 2)
  refine (integral_eq_mul_of_factor_subtype Λ (fun y => N (fun k => y (e k))) C _ ?_).trans ?_
  · intro η
    have hprod : radialWeightProd r η =
        radialWeightProd r (fun k => η (e k)) * radialWeightProd r (fun x : {b // b ∉ Λ} => η x) := by
      unfold radialWeightProd; rw [← Fintype.prod_subtype_mul_prod_subtype (fun b => b ∈ Λ)]
      congr 1; rw [show (Subtype.fintype fun b => b ∈ Λ) = Finset.Subtype.fintype Λ from Subsingleton.elim _ _]
      exact (Equiv.prod_comp e (fun x : {b // b ∈ Λ} => r ‖η x‖)).symm
    have hsq : halfSqNormOn μ Λᶜ η = ∑ c : {b // b ∉ Λ}, μ / 2 * ‖η c‖ ^ 2 := Finset.sum_subtype _ (fun b => by simp) _
    simp only [N, C, ballDensity, frozenPotential, restrictToBonds_eq_pushforward Λ e, hprod, hsq,
      neg_add, Real.exp_add]
    ring
  · congr 1
    rw [← integral_comp_equiv _ e (fun y => N (fun k => y (e k)))]; simp [N]
theorem expectation_frozenPotential (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) (H : BondField κ → ℝ)
    (hC : (∫ ζ : BondField {b // b ∉ Λ}, ballDensity r (fun ζ => ∑ c, μ / 2 * ‖ζ c‖ ^ 2) ζ) ≠ 0) :
    ballExpectation r (frozenPotential Λ μ Ψ) (fun η => H fun k => η (e k)) =
      ballExpectation r (fun ξ => Ψ (pushforwardField (fun k => (e k).1) ξ)) H := by
  have h := integral_mul_frozenPotential Λ e μ r Ψ (fun _ => 1)
  simp only [one_mul] at h; unfold ballExpectation
  rw [integral_mul_frozenPotential Λ e μ r Ψ H, h]; exact mul_div_mul_right _ _ hC
end YangMills.Construction.ColdStepAtMirrorFrames.FrozenPotentialFactorization
