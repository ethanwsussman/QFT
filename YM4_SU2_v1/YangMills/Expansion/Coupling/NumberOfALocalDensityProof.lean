import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
import YangMills.Expansion.Coupling.CompositionKeepsTheCoefficientProof
import YangMills.Expansion.Coupling.SumOfADecayOnATorusProof
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
open scoped Topology Quaternion
open Filter
namespace YangMills.Construction.RunningCouplingSlope.CoefficientFromDensity
open BlockAverages TorusFields TorusLumps SlopeCoefficient
section Sums
def latticeUnit (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
def bondDifference (ψ : (Fin 4 → ℤ) → ℝ) (c : LatticeBond) : ℝ := ψ (c.1 + latticeUnit c.2) - ψ c.1

/-- Coordinates, their squares and both primitives fit the same quadratic bound. -/
def Controlled (f : LatticeBond → ℝ) : Prop := ∀ c, |f c| ≤ (1 + (offsetNorm c.1 : ℝ)) ^ 2

structure IsDecayingGaugeKernel (q : LatticeBond → LatticeBond → ℝ) (M θ : ℝ) : Prop where
  rate_pos : 0 < θ
  const_nonneg : 0 ≤ M
  abs_le : ∀ c c', |q c c'| ≤ M * Real.exp (-(θ * (max (offsetNorm c.1) (offsetNorm c'.1) : ℕ)))
  symm : ∀ c c', q c c' = q c' c
  divergence_free : ∀ (u : Fin 4 → ℤ) (c' : LatticeBond), ∑ i, (q (u - latticeUnit i, i) c' - q (u, i) c') = 0
variable {q : LatticeBond → LatticeBond → ℝ} {M θ : ℝ}
theorem summable_kernel_mul_mul (hq : IsDecayingGaugeKernel q M θ) {f g : LatticeBond → ℝ} (hf : Controlled f)
    (hg : Controlled g) : Summable fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * f cc.1 * g cc.2 := by
  have hw : Summable fun c : LatticeBond =>
      Real.exp (-(θ / 2 * offsetNorm c.1)) * (1 + (offsetNorm c.1 : ℝ)) ^ 2 :=
    LatticeProductSums.summable_on_finite_fibre
      (LatticeProductSums.summable_exp_sup_pow (half_pos hq.rate_pos) 2) (fun _ => by positivity)
  have hs := (hw.mul_of_nonneg hw (fun _ => by positivity) (fun _ => by positivity)).mul_left M
  refine Summable.of_norm_bounded hs fun ⟨c,c'⟩ => ?_; rw [Real.norm_eq_abs,abs_mul,abs_mul]
  have hθ := hq.rate_pos; have hM := hq.const_nonneg
  have hd : Real.exp (-(θ * (max (offsetNorm c.1) (offsetNorm c'.1) : ℕ))) ≤
      Real.exp (-(θ / 2 * offsetNorm c.1)) * Real.exp (-(θ / 2 * offsetNorm c'.1)) := by
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_max]
    nlinarith [le_max_left (offsetNorm c.1 : ℝ) (offsetNorm c'.1 : ℝ),
      le_max_right (offsetNorm c.1 : ℝ) (offsetNorm c'.1 : ℝ)]
  have hb := (hq.abs_le c c').trans (mul_le_mul_of_nonneg_left hd hM)
  exact (mul_le_mul (mul_le_mul hb (hf c) (abs_nonneg _) (by positivity))
    (hg c') (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Discrete integration by parts for a summable divergence-free row. -/
theorem hasSum_bondDifference_zero (Q : LatticeBond → ℝ) (ψ : (Fin 4 → ℤ) → ℝ)
    (hd : ∀ u, ∑ i, (Q (u - latticeUnit i, i) - Q (u, i)) = 0) (hs : Summable fun c => Q c * ψ c.1)
    (hg : Summable fun c => Q c * bondDifference ψ c) : HasSum (fun c => Q c * bondDifference ψ c) 0 := by
  let e : LatticeBond ≃ LatticeBond := ⟨fun c => (c.1 - latticeUnit c.2, c.2), fun c => (c.1 + latticeUnit c.2, c.2),
      fun c => by simp, fun c => by simp⟩
  let F (c : LatticeBond) := Q c * ψ (c.1 + latticeUnit c.2)
  have hf : Summable F := (hg.add hs).congr fun c => by simp [F, bondDifference, mul_sub]
  have hf' : Summable fun c => F (e c) := e.summable_iff.mpr hf
  have hz : ∑' c, (F (e c) - Q c * ψ c.1) = 0 := by
    refine (hf'.sub hs).tsum_prod.trans ((tsum_congr (fun u => ?_)).trans tsum_zero)
    simp only [tsum_fintype, F, e, Equiv.coe_fn_mk, sub_add_cancel, ← sub_mul, ← Finset.sum_mul, hd, zero_mul]
  rw [hf'.tsum_sub hs, e.tsum_eq F] at hz
  rw [← hz]; exact (hf.hasSum.sub hs.hasSum).congr_fun (fun c => by simp [F, bondDifference, mul_sub])
theorem gradient_right (hq : IsDecayingGaugeKernel q M θ) {ψ : (Fin 4 → ℤ) → ℝ}
    (hψ : Controlled fun c => ψ c.1) (hd : Controlled (bondDifference ψ)) {f : LatticeBond → ℝ} (hf : Controlled f) :
    HasSum (fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * f cc.1 * bondDifference ψ cc.2) 0 := by
  have hs := summable_kernel_mul_mul hq hf hd
  have h : ∑' cc : LatticeBond × LatticeBond, q cc.1 cc.2 * f cc.1 * bondDifference ψ cc.2 = 0 := by
    refine hs.tsum_prod.trans ((tsum_congr fun c => ?_).trans tsum_zero)
    refine (hasSum_bondDifference_zero (fun b => q c b * f c) ψ (fun u => ?_)
      ((summable_kernel_mul_mul hq hf hψ).prod_factor c) (hs.prod_factor c)).tsum_eq
    simp only [hq.symm c,← sub_mul,← Finset.sum_mul,hq.divergence_free,zero_mul]
  exact h ▸ hs.hasSum

theorem gradient_left (hq : IsDecayingGaugeKernel q M θ) {ψ : (Fin 4 → ℤ) → ℝ} (hψ : Controlled fun c => ψ c.1)
    (hd : Controlled (bondDifference ψ)) {f : LatticeBond → ℝ} (hf : Controlled f) :
    HasSum (fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * bondDifference ψ cc.1 * f cc.2) 0 := by
  refine ((Equiv.prodComm LatticeBond LatticeBond).hasSum_iff.mpr (gradient_right hq hψ hd hf)).congr_fun ?_
  rintro ⟨c,c'⟩; change q c c' * bondDifference ψ c * f c' = q c' c * f c' * bondDifference ψ c
  rw [hq.symm c c',mul_right_comm]

-- The number from the density kernel
def secondAxisIndicator (c : LatticeBond) : ℝ := if c.2 = secondAxis then 1 else 0
def secondAxisFirstCoord (c : LatticeBond) : ℝ :=
  if c.2 = secondAxis then ((c.1 0 : ℤ) : ℝ) else 0
def secondAxisFirstCoordSq (c : LatticeBond) : ℝ :=
  if c.2 = secondAxis then ((c.1 0 : ℤ) : ℝ) ^ 2 else 0
def secondCoordinate (z : Fin 4 → ℤ) : ℝ := ((z 1 : ℤ) : ℝ)
def halfCoordProduct (z : Fin 4 → ℤ) : ℝ := ((z 0 : ℤ) : ℝ) * ((z 1 : ℤ) : ℝ) / 2
def linearPotentialCoeff (c : LatticeBond) : ℝ := secondAxisFirstCoord c - bondDifference halfCoordProduct c
theorem bondDifference_secondCoordinate : bondDifference secondCoordinate = secondAxisIndicator := by
  funext ⟨z, i⟩
  fin_cases i <;> simp [bondDifference, secondCoordinate, secondAxisIndicator,
    latticeUnit, secondAxis, Pi.single_apply]
private theorem coordinate_bounds (z : Fin 4 → ℤ) (i : Fin 4) : |(z i : ℝ)| ≤ (1 + (offsetNorm z : ℝ)) ^ 2 ∧
    |(z i : ℝ) ^ 2| ≤ (1 + (offsetNorm z : ℝ)) ^ 2 := by
  have h := LocalDensityCoefficient.abs_coord_le_offsetNorm z i; rw [abs_pow]
  exact ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) (offsetNorm z)], pow_le_pow_left₀ (abs_nonneg _) (by linarith) _⟩

private theorem gradient_bounds (c : LatticeBond) :
    |bondDifference halfCoordProduct c| ≤ (1 + (offsetNorm c.1 : ℝ)) ^ 2 ∧
    |linearPotentialCoeff c| ≤ (1 + (offsetNorm c.1 : ℝ)) ^ 2 := by
  obtain ⟨z,i⟩ := c
  have h (d : Fin 4) : |(z d : ℝ) / 2| ≤ (1 + (offsetNorm z : ℝ)) ^ 2 := by
    rw [abs_div,abs_two]; linarith [(coordinate_bounds z d).1,abs_nonneg (z d : ℝ)]
  have e : bondDifference halfCoordProduct (z,i) =
      if i = 0 then (z 1 : ℝ)/2 else if i = 1 then (z 0 : ℝ)/2 else 0 := by
    fin_cases i <;> simp [bondDifference,halfCoordProduct,latticeUnit,Pi.single_apply] <;> ring
  rw [linearPotentialCoeff,e]; simp only [secondAxisFirstCoord,secondAxis]
  have half (x : ℝ) : x - x/2 = x/2 := by ring
  fin_cases i <;> simp [half,h,sq_nonneg]

theorem hasSum_kernel_potential (hq : IsDecayingGaugeKernel q M θ) : ∃ b : ℝ,
    HasSum (fun z : Fin 4 → ℤ => -(1 / 2) * (∑' u : Fin 4 → ℤ, q (u, secondAxis) (u + z, secondAxis)) *
    ((z 0 : ℤ) : ℝ) ^ 2) b ∧ HasSum (fun cc : LatticeBond × LatticeBond =>
    q cc.1 cc.2 * linearPotentialCoeff cc.1 * linearPotentialCoeff cc.2) b := by
  classical
  have restrict {f : LatticeBond → ℝ} (h : Controlled f) :
      Controlled (fun c => if c.2 = secondAxis then f c else 0) := by
    intro c; beta_reduce; split_ifs
    · exact h c
    · rw [abs_zero]; positivity
  have hf : Controlled secondAxisFirstCoord := restrict (f := fun c => (c.1 0 : ℝ))
    (fun c => (coordinate_bounds c.1 0).1)
  have hg : Controlled secondAxisFirstCoordSq := restrict (f := fun c => (c.1 0 : ℝ) ^ 2)
    (fun c => (coordinate_bounds c.1 0).2)
  have hp : Controlled (fun c => halfCoordProduct c.1) := by
    intro c; simp only [halfCoordProduct,abs_div,abs_two,abs_mul]
    have h (i) := LocalDensityCoefficient.abs_coord_le_offsetNorm c.1 i
    nlinarith [mul_le_mul (h 0) (h 1) (abs_nonneg _) (by positivity), Nat.cast_nonneg (α:=ℝ) (offsetNorm c.1)]
  have hd : Controlled (bondDifference halfCoordProduct) := fun c => (gradient_bounds c).1
  have hv : Controlled (fun c => secondCoordinate c.1) := fun c => (coordinate_bounds c.1 1).1
  have he : Controlled (bondDifference secondCoordinate) := by
    rw [bondDifference_secondCoordinate]; refine restrict (f := fun _ => 1) fun c => ?_
    rw [abs_one]; exact one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let S := ∑' cc : LatticeBond × LatticeBond, q cc.1 cc.2 * secondAxisFirstCoord cc.1 * secondAxisFirstCoord cc.2
  have h1 := (summable_kernel_mul_mul hq hf hf).hasSum
  have h2 := gradient_left hq (ψ:=halfCoordProduct) hp hd hf
  have h3 := gradient_right hq (ψ:=halfCoordProduct) hp hd (f := linearPotentialCoeff) (fun c => (gradient_bounds c).2)
  have hT : HasSum (fun cc : LatticeBond × LatticeBond =>
      q cc.1 cc.2 * linearPotentialCoeff cc.1 * linearPotentialCoeff cc.2) S := by
    have h := (h1.sub h2).sub h3; simp only [sub_zero] at h
    refine h.congr_fun fun cc => ?_; unfold linearPotentialCoeff; ring
  have k1 := gradient_right hq (ψ:=secondCoordinate) hv he hg
  have k2 := gradient_left hq (ψ:=secondCoordinate) hv he hg; rw [bondDifference_secondCoordinate] at k1 k2
  let Y : LatticeBond × LatticeBond → ℝ := fun cc => q cc.1 cc.2 *
    (if cc.1.2 = secondAxis ∧ cc.2.2 = secondAxis then
      (((cc.2.1 0 : ℤ) : ℝ) - ((cc.1.1 0 : ℤ) : ℝ)) ^ 2 else 0)
  have hY : HasSum Y (0 + 0 - 2 * S) := by
    refine ((k1.add k2).sub (h1.mul_left 2)).congr_fun ?_; rintro ⟨⟨u, i⟩, ⟨v, j⟩⟩
    by_cases hi : i = secondAxis <;> by_cases hj : j = secondAxis <;>
      simp [Y, secondAxisIndicator, secondAxisFirstCoord, secondAxisFirstCoordSq, hi, hj] <;> ring
  let ι : (Fin 4 → ℤ) × (Fin 4 → ℤ) → LatticeBond × LatticeBond := fun p => ((p.2, secondAxis), (p.2 + p.1, secondAxis))
  have hinj : Function.Injective ι := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h; simp only [ι, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, h2⟩ := h; exact Prod.ext (add_left_cancel h2) rfl
  have hoff : ∀ cc, cc ∉ Set.range ι → Y cc = 0 := by
    rintro ⟨⟨u, i⟩, ⟨v, j⟩⟩ hc
    suffices ¬ (i = secondAxis ∧ j = secondAxis) by simp [Y, this]
    rintro ⟨rfl, rfl⟩; exact hc ⟨(v - u, u), by simp [ι]⟩
  have h4 : HasSum (Y ∘ ι) (0 + 0 - 2 * S) := (hinj.hasSum_iff hoff).mpr hY
  have h5 := h4.prod_fiberwise (g := fun z => ∑' u, (Y ∘ ι) (z, u)) (fun z => (h4.summable.prod_factor z).hasSum)
  have h6 := h5.mul_left (-(1 / 2 : ℝ)); rw [show -(1 / 2 : ℝ) * (0 + 0 - 2 * S) = S by ring] at h6
  refine ⟨S, h6.congr_fun fun z => ?_, hT⟩; simp [Y, ι, tsum_mul_right, mul_assoc]
end Sums
open LocalDensityCoefficient (densityAtOrigin)
-- Torus
def originKernel (h : LocalDensity) (n : ℕ) (c c' : TorusBond n) : ℝ :=
  hessianAtTrivial (densityAtOrigin h) n c c' quaternionI quaternionI
theorem siteOfInt_sub_latticeUnit {n : ℕ} (u : Fin 4 → ℤ) (i : Fin 4) :
    (siteOfInt (u - latticeUnit i) : TorusSite n) = siteOfInt u - TorusFields.unitStep n i := funext fun k => by
  by_cases h : k = i <;> simp [siteOfInt, latticeUnit, TorusFields.unitStep, h]
alias bondFrom_zero := _root_.YangMills.Construction.SlopeCoefficient.Pullback.bondFrom_zero
theorem linearPotential_unitPlaneCurvature (c : LatticeBond) :
    linearPotential unitPlaneCurvature c = linearPotentialCoeff c • quaternionI := by
  obtain ⟨z, i⟩ := c
  fin_cases i <;>
    simp [linearPotential, unitPlaneCurvature, planeCurvature, Fin.sum_univ_four, linearPotentialCoeff,
      secondAxisFirstCoord, bondDifference, halfCoordProduct, latticeUnit, secondAxis,
      Pi.single_apply] <;>
    module
theorem hasSum_densitySlopeKernel_and_limitFormTerm {h : LocalDensity} (hl : IsLocalGaugeDensity h) :
    ∃ b : ℝ, HasSum (secondMomentTerm (LocalDensityCoefficient.densitySlopeKernel h)) b ∧
      HasSum (limitFormTerm h unitPlaneCurvature unitPlaneCurvature) b := by
  obtain ⟨M₀, θ, hθ, hdec⟩ := hl.kernel_decay
  set M : ℝ := |M₀| with hMdef
  have hM : 0 ≤ M := abs_nonneg _
  set q : LatticeBond → LatticeBond → ℝ := fun c c' => secondDerivLimit h c c' quaternionI quaternionI with hqdef
  have tend (c c' : LatticeBond) : Tendsto (fun m => originKernel h m (bondFrom 0 c) (bondFrom 0 c')) atTop
    (𝓝 (q c c')) := HasLimitSecondDeriv.tendsto_secondDerivLimit hl.tendsto c c' quaternionI quaternionI
  have hker : IsDecayingGaugeKernel q M θ := by
    refine ⟨hθ, hM, fun c c' => ?_, fun c c' => ?_, fun u c' => ?_⟩
    · refine le_of_tendsto (tend c c').abs ?_
      filter_upwards [eventually_gt_atTop 0, hdec, eventually_gt_atTop (2 * offsetNorm c.1 + 1),
        eventually_gt_atTop (2 * offsetNorm c'.1 + 1)] with m h0 a3 b1 b2
      haveI : NeZero m := ⟨h0.ne'⟩
      refine (a3 _ _ quaternionI quaternionI FamilyNorms.norm_quaternionI FamilyNorms.norm_quaternionI).trans
        (mul_le_mul (le_abs_self _) ?_ (Real.exp_pos _).le hM)
      have hsp := (LocalDensityCoefficient.supportDiam_pair_bounds
        (bondFrom (0 : TorusSite m) c) (bondFrom (0 : TorusSite m) c')).1
      rw [LocalDensityCoefficient.supDist_zero_left, LocalDensityCoefficient.supDist_zero_left, bondFrom_zero, bondFrom_zero] at hsp
      simp only [LocalDensityCoefficient.siteCoords_siteOfInt b1, LocalDensityCoefficient.siteCoords_siteOfInt b2] at hsp
      rw [bondFrom_zero, bondFrom_zero]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsp) hθ.le))
    · refine tendsto_nhds_unique (tend c c') ((tend c' c).congr' ?_)
      filter_upwards [eventually_gt_atTop 0, hl.contDiffAt] with m h0 hs
      have a1 := hs 0
      haveI : NeZero m := ⟨h0.ne'⟩; unfold originKernel
      rw [Pullback.hessianAtTrivial_eq_abelianHessian (H := densityAtOrigin h) quaternionI a1,
          Pullback.hessianAtTrivial_eq_abelianHessian (H := densityAtOrigin h) quaternionI a1]
      exact Pullback.abelianHessian_symm quaternionI a1 _ _
    · refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ =>
        (tend (u - latticeUnit i, i) c').sub (tend (u, i) c')) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop 0, hl.contDiffAt, hl.gauge_invariant] with m h0 hs hgauge
      haveI : NeZero m := ⟨h0.ne'⟩
      have hg : IsGaugeFunctionNear (densityAtOrigin h) m := ⟨hs 0, hgauge 0 1⟩
      have hz := (SlopeCoefficient.Pullback.hessianAtTrivial_divergence_of_gaugeFunctionNear
        hg quaternionI (bondFrom (0 : TorusSite m) c') (siteOfInt u))
      simpa only [originKernel, bondFrom_zero, siteOfInt_sub_latticeUnit] using hz.symm
  obtain ⟨b, hweighted, hfin⟩ := hasSum_kernel_potential hker; refine ⟨b, hweighted.congr_fun fun z => ?_, ?_⟩
  · simp only [secondMomentTerm, LocalDensityCoefficient.densitySlopeKernel, sub_zero, hqdef]
    exact congrArg (fun r : ℝ => -(1 / 2) * r * (z 0 : ℝ) ^ 2) (tsum_congr fun u => by rw [add_comm z u])
  convert hfin using 2 with cc
  obtain ⟨c, c'⟩ := cc; simp only [limitFormTerm, linearPotential_unitPlaneCurvature]
  unfold secondDerivLimit; apply Filter.Tendsto.limUnder_eq
  refine (((tend c c').mul_const (linearPotentialCoeff c)).mul_const (linearPotentialCoeff c')).congr'
    (Filter.Eventually.of_forall fun m => ?_)
  simp only [originKernel, hessianAtTrivial, TorusFields.mixedDeriv_scale_pair, smul_eq_mul]
  rw [mul_assoc, mul_comm]; rfl
theorem hasSlopeCoefficient_of_density {h : LocalDensity} {H : GaugeTotal} (hl : IsLocalGaugeDensity h)
    (he : ∀ᶠ n in atTop, ∀ᶠ V in 𝓝 (trivialField n), centeredDensityTotal h n V = H n V) :
    HasSlopeCoefficient atTop H (curvatureCoefficient h) := by
  obtain ⟨b, hb, hp⟩ := hasSum_densitySlopeKernel_and_limitFormTerm hl
  have ht := StepGaugeTotals.eventually_isGaugeTotalAt_of_density hl he
  exact ⟨_, LocalDensityCoefficient.densitySlopeKernel_spec expDecayTorusSumBounded_proof h H hl ht he,
    by rwa [curvatureCoefficient, hp.tsum_eq]⟩
end YangMills.Construction.RunningCouplingSlope.CoefficientFromDensity
end
