import Solution.Response.Frames.AdmissibilityFromChordBounds  import Solution.Expansion.Coupling.CompositionKeepsTheCoefficientProof  set_option autoImplicit false
set_option linter.unusedSectionVars false  set_option linter.unusedSimpArgs false  set_option linter.deprecated false  set_option linter.style.haveILetI false  set_option linter.unusedVariables false  noncomputable section  open scoped Topology Quaternion  open Filter  namespace YangMills.Construction.RunningCouplingSlope.CoefficientFromDensity  open BlockAverages TorusFields TorusLumps SlopeCoefficient
def latticeUnit (i : Fin 4) : Fin 4 → ℤ := Pi.single i 1
def bondDifference (ψ : (Fin 4 → ℤ) → ℝ) (c : LatticeBond) : ℝ := ψ (c.1 + latticeUnit c.2) - ψ c.1
/-- Coordinates, their squares and both primitives fit the same quadratic bound. -/ def Controlled (f : LatticeBond → ℝ) : Prop := ∀ c, |f c| ≤ (1 + (offsetNorm c.1 : ℝ)) ^ 2
structure IsDecayingGaugeKernel (q : LatticeBond → LatticeBond → ℝ) (M θ : ℝ) : Prop where
  rate_pos : 0 < θ
  const_nonneg : 0 ≤ M
  abs_le : ∀ c c', |q c c'| ≤ M * Real.exp (-(θ * (max (offsetNorm c.1) (offsetNorm c'.1) : ℕ)))
  symm : ∀ c c', q c c' = q c' c
  divergence_free : ∀ (u : Fin 4 → ℤ) (c' : LatticeBond), ∑ i, (q (u - latticeUnit i, i) c' - q (u, i) c') = 0
variable {q : LatticeBond → LatticeBond → ℝ} {M θ : ℝ}
theorem summable_kernel_mul_mul (hq : IsDecayingGaugeKernel q M θ) {f g : LatticeBond → ℝ} (hf : Controlled f) (hg : Controlled g) : Summable fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * f cc.1 * g cc.2 := by
  have hw : Summable fun c : LatticeBond => Real.exp (-(θ / 2 * offsetNorm c.1)) * (1 + (offsetNorm c.1 : ℝ)) ^ 2 := LatticeProductSums.summable_on_finite_fibre
      (LatticeProductSums.summable_exp_sup_pow (half_pos hq.rate_pos) 2) (fun _ => by positivity)
  have hs := (hw.mul_of_nonneg hw (fun _ => by positivity) (fun _ => by positivity)).mul_left M; refine Summable.of_norm_bounded hs fun ⟨c,c'⟩ => ?_; rw [Real.norm_eq_abs,abs_mul,abs_mul]; have hθ := hq.rate_pos; have hM := hq.const_nonneg; have hd : Real.exp (-(θ * (max (offsetNorm c.1) (offsetNorm c'.1) : ℕ))) ≤ Real.exp (-(θ / 2 * offsetNorm c.1)) * Real.exp (-(θ / 2 * offsetNorm c'.1)) := (by rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_max]; nlinarith [le_max_left (offsetNorm c.1 : ℝ) (offsetNorm c'.1 : ℝ), le_max_right (offsetNorm c.1 : ℝ) (offsetNorm c'.1 : ℝ)]); have hb := (hq.abs_le c c').trans (mul_le_mul_of_nonneg_left hd hM); exact (mul_le_mul (mul_le_mul hb (hf c) (abs_nonneg _) (by positivity)) (hg c') (abs_nonneg _) (by positivity)).trans_eq (by ring)
/-- Discrete integration by parts for a summable divergence-free row. -/ theorem hasSum_bondDifference_zero (Q : LatticeBond → ℝ) (ψ : (Fin 4 → ℤ) → ℝ) (hd : ∀ u, ∑ i, (Q (u - latticeUnit i, i) - Q (u, i)) = 0) (hs : Summable fun c => Q c * ψ c.1) (hg : Summable fun c => Q c * bondDifference ψ c) : HasSum (fun c => Q c * bondDifference ψ c) 0 := by
  let e : LatticeBond ≃ LatticeBond := ⟨fun c => (c.1 - latticeUnit c.2, c.2), fun c => (c.1 + latticeUnit c.2, c.2), fun c => by simp, fun c => by simp⟩; let F (c : LatticeBond) := Q c * ψ (c.1 + latticeUnit c.2); have hf : Summable F := (hg.add hs).congr fun c => by simp [F, bondDifference, mul_sub]
  have hf' : Summable fun c => F (e c) := e.summable_iff.mpr hf; have hz : ∑' c, (F (e c) - Q c * ψ c.1) = 0 := (by refine (hf'.sub hs).tsum_prod.trans ((tsum_congr (fun u => ?_)).trans tsum_zero); simp only [tsum_fintype, F, e, Equiv.coe_fn_mk, sub_add_cancel, ← sub_mul, ← Finset.sum_mul, hd, zero_mul]); rw [hf'.tsum_sub hs, e.tsum_eq F] at hz; rw [← hz]; exact (hf.hasSum.sub hs.hasSum).congr_fun (fun c => by simp [F, bondDifference, mul_sub])
theorem gradient_right (hq : IsDecayingGaugeKernel q M θ) {ψ : (Fin 4 → ℤ) → ℝ} (hψ : Controlled fun c => ψ c.1) (hd : Controlled (bondDifference ψ)) {f : LatticeBond → ℝ} (hf : Controlled f) : HasSum (fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * f cc.1 * bondDifference ψ cc.2) 0 := by
  have hs := summable_kernel_mul_mul hq hf hd
  suffices h : ∑' cc : LatticeBond × LatticeBond, q cc.1 cc.2 * f cc.1 * bondDifference ψ cc.2 = 0 from h ▸ hs.hasSum
  refine hs.tsum_prod.trans ((tsum_congr fun c => ?_).trans tsum_zero); exact (hasSum_bondDifference_zero (fun b => q c b * f c) ψ (fun u => (by simp only [hq.symm c,← sub_mul,← Finset.sum_mul,hq.divergence_free,zero_mul])) ((summable_kernel_mul_mul hq hf hψ).prod_factor c) (hs.prod_factor c)).tsum_eq
theorem gradient_left (hq : IsDecayingGaugeKernel q M θ) {ψ : (Fin 4 → ℤ) → ℝ} (hψ : Controlled fun c => ψ c.1) (hd : Controlled (bondDifference ψ)) {f : LatticeBond → ℝ} (hf : Controlled f) : HasSum (fun cc : LatticeBond × LatticeBond => q cc.1 cc.2 * bondDifference ψ cc.1 * f cc.2) 0 := by refine ((Equiv.prodComm LatticeBond LatticeBond).hasSum_iff.mpr (gradient_right hq hψ hd hf)).congr_fun ?_; rintro ⟨c,c'⟩; change q c c' * bondDifference ψ c * f c' = q c' c * f c' * bondDifference ψ c; rw [hq.symm c c',mul_right_comm]
-- The number from the density kernel
-- Torus
theorem siteOfInt_sub_latticeUnit {n : ℕ} (u : Fin 4 → ℤ) (i : Fin 4) : (siteOfInt (u - latticeUnit i) : TorusSite n) = siteOfInt u - TorusFields.unitStep n i := funext fun k => by by_cases h : k = i <;> simp [siteOfInt, latticeUnit, TorusFields.unitStep, h]
alias bondFrom_zero := _root_.YangMills.Construction.SlopeCoefficient.Pullback.bondFrom_zero
