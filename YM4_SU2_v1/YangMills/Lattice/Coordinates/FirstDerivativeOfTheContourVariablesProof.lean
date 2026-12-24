import YangMills.Lattice.Coordinates.OneStepCovarianceAndDomains
import YangMills.Lattice.GaugeGroup.LocalExpLogBounds
import YangMills.Lattice.Kernel.AveragingMapRealAnalyticAtSmallRadiiProof
import YangMills.Lattice.Coordinates.SchemesOfTheOneStepToolbox
open scoped Matrix.Norms.L2Operator
namespace YangMills.Construction.PeriodicLattice
open Matrices
def ContourHolonomyDerivative.Statement : Prop := ∀ {L m : ℕ} {j j' : ℤ} {A : Bond L m j' → ComplexMatrix2}
    {C : ℂ → Bond L m j' → ComplexMatrix2}, (∀ t b, C t b = ComplexMatrix2.matExp (t • (Complex.I • A b))) →
    (∀ b, ComplexMatrix2.fullTrace (A b) = 0) → ∀ (y : Site L m j) (x : Site L m j'),
    HasDerivAt (fun t => anchorMeanContourHolonomy (C t) y x) (Complex.I • contourFormAverage A y x) 0
namespace ContourHolonomyDerivative

theorem inv_comp_hasDerivAt {f : ℂ → ComplexMatrix2} {D : ComplexMatrix2}
    (h0 : f 0 = 1) (hf : HasDerivAt f D 0) : HasDerivAt (fun t => (f t)⁻¹) (-D) 0 := by
  simpa only [h0, inv_one, one_mul, mul_one] using ComplexMatrix2.hasDerivAt_matrix_inv hf (by simp [h0])

section Paths
variable {L m : ℕ} {j : ℤ}
theorem pathHolonomy_at_zero {A : Bond L m j → ComplexMatrix2} {C : ℂ → Bond L m j → ComplexMatrix2} (hC : ∀ t b,
    C t b = ComplexMatrix2.matExp (t • (Complex.I • A b))) (Γ : List (Bond L m j)) : pathHolonomy (C 0) Γ = 1 := by
  induction Γ <;> simp_all [pathHolonomy, NormedSpace.exp_zero, ComplexMatrix2.matExp]
theorem hasDerivAt_pathHolonomy {A : Bond L m j → ComplexMatrix2} {C : ℂ → Bond L m j → ComplexMatrix2}
    (hC : ∀ t b, C t b = ComplexMatrix2.matExp (t • (Complex.I • A b))) (Γ : List (Bond L m j)) :
    HasDerivAt (fun t => pathHolonomy (C t) Γ) (Complex.I • bondFormSumAlong A Γ) 0 := by
  induction Γ with
  | nil => simpa [pathHolonomy, bondFormSumAlong] using hasDerivAt_const (0 : ℂ) (1 : ComplexMatrix2)
  | cons b Γ ih =>
    have hb : HasDerivAt (fun t => C t b) (Complex.I • A b) 0 := by
      simpa [hC, ComplexMatrix2.matExp, NormedSpace.exp_zero] using
        hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • A b) (0 : ℂ)
    have h1 : C 0 b = 1 := by simp [hC, ComplexMatrix2.matExp, NormedSpace.exp_zero]
    have h := hb.mul ih; rw [pathHolonomy_at_zero hC, h1, one_mul, mul_one] at h
    simpa [pathHolonomy, bondFormSumAlong, smul_add] using! h
end Paths

open Asymptotics Filter Topology
theorem hasDerivAt_anchorMean {ι : Type} [Fintype ι] [One ι] (V : ι → ℂ → ComplexMatrix2) (D : ι → ComplexMatrix2)
    (hdet : ∀ i t, (V i t).det = 1) (h0 : ∀ i, V i 0 = 1) (hV : ∀ i, HasDerivAt (V i) (D i) 0) :
    HasDerivAt (fun t => anchorMean fun i => V i t) ((Fintype.card ι : ℂ)⁻¹ • ∑ i, D i) 0 := by
  let a : ι := 1
  let w := (Fintype.card ι : ℂ)
  have hw : w ≠ 0 := by unfold w; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι).ne'
  let G := fun t => anchorGenerator (fun i => V i t) a
  have hG0 : G 0 = 0 := by simp [G, anchorGenerator, h0]
  have hpair (i j) : HasDerivAt (fun t => V i t * (V j t).adjugate) (D i - D j) 0 := by
    have he (t) : (V j t).adjugate = (V j t)⁻¹ := by rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
    simp only [he]
    simpa only [h0, inv_one, mul_one, one_mul, sub_eq_add_neg] using! (hV i).mul (inv_comp_hasDerivAt (h0 j) (hV j))
  have hG : HasDerivAt G ((w⁻¹ • ∑ i, D i) - D a) 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hpair i a).sub (hpair a i)
    refine (hsum.const_smul (2 * w)⁻¹).congr_deriv ?_
    have hd (i) : D i - D a - (D a - D i) = (2 : ℂ) • (D i - D a) := by rw [two_smul]; abel
    simp only [hd, ← Finset.smul_sum]
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_sub, inv_smul_smul₀ hw]
  have hex : HasFDerivAt NormedSpace.exp (1 : ComplexMatrix2 →L[ℂ] ComplexMatrix2) (G 0) := by
    rw [hG0]; exact hasFDerivAt_exp_zero
  have he : HasDerivAt (fun t => ComplexMatrix2.matExp (G t)) ((w⁻¹ • ∑ i, D i) - D a) 0 := hex.comp_hasDerivAt 0 hG
  unfold anchorMean
  simpa only [h0, hG0, ComplexMatrix2.matExp, NormedSpace.exp_zero, one_mul, mul_one, sub_add_cancel] using!
    he.mul (hV a)
theorem statement_holds : ContourHolonomyDerivative.Statement := by
  intro L m j j' A C hC htr y x
  have hdet (t : ℂ) (b : Bond L m j') : (C t b).det = 1 := by
    rw [hC]; apply SpinHarmonics.det_matExp_of_trace_eq_zero
    simp only [ComplexMatrix2.fullTrace] at htr ⊢
    rw [Matrix.trace_smul, Matrix.trace_smul, htr]; simp
  have h := hasDerivAt_anchorMean (ι := Equiv.Perm (Fin 4)) (fun σ t => pathHolonomy (C t) (orderedContour y x σ))
    (fun σ => Complex.I • bondFormSumAlong A (orderedContour y x σ)) (fun σ t => pathHolonomy_det_eq_one_of_factors
    (fun b _ => hdet t b)) (fun σ => pathHolonomy_at_zero hC _) (fun σ => hasDerivAt_pathHolonomy hC _)
  refine h.congr_deriv ?_
  simp only [contourFormAverage, ← Finset.smul_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact smul_comm _ _ _
end ContourHolonomyDerivative
end YangMills.Construction.PeriodicLattice
