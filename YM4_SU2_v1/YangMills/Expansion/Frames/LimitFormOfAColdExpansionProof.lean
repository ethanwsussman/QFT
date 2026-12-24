import YangMills.Expansion.Contours.OneCouplingAtGivenParametersProof
open scoped Quaternion
open Filter
namespace YangMills.Construction
open TorusFields TorusLumps
open BlockAverages hiding unitStep gaugeTransform
namespace ColdStepAtMirrorFrames

open AbelianSecondOrder

/-- An affine potential minus the symmetric one has symmetric linear part.
Its primitive is a quadratic, with a diagonal correction for forward differences. -/
private theorem linearPotential_decomp {Fm : Fin 4 → Fin 4 → imaginaryQuaternions}
    {B : OffsetBond → imaginaryQuaternions} (hFm : IsAntisymmetricCurvature Fm) (hB : IsLinearPotential Fm B) :
    ∃ φ : Offset → imaginaryQuaternions, HasPolynomialGrowth (fun b => φ b.1) ∧
    ∀ c, discreteGradient φ c = B c - linearPotential Fm c := by
  obtain ⟨A, e, hform, hcurl⟩ := hB
  let S (i j) := A i j - (1 / 2 : ℝ) • Fm j i
  have hS (i j) : S i j = S j i := by simp only [S, hFm j i, sub_eq_iff_eq_add.mp (hcurl i j)]; module
  let E (i) := (2 : ℝ) • e i - S i i
  let L (c : OffsetBond) := (∑ j, (c.1 j : ℝ) • S c.2 j) + E c.2
  let φ (z : Offset) := (1 / 2 : ℝ) • ∑ i, (z i : ℝ) • L (z, i); refine ⟨φ, ?_, fun ⟨z, μ⟩ => ?_⟩
  · obtain ⟨K, p, hK⟩ := HasPolynomialGrowth.of_affine (B := L) S E (fun _ _ => rfl)
    refine ⟨(1 / 2 : ℝ) * (4 * K), p + 1, fun ⟨z, μ⟩ => ?_⟩; dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h (i : Fin 4) : ‖(z i : ℝ) • L (z, i)‖ ≤
        (1 + (offsetSupNorm z : ℝ)) * (K * (1 + (offsetSupNorm z : ℝ)) ^ p) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((RunningCouplingSlope.LocalDensityCoefficient.abs_coord_le_offsetNorm z i).trans
        (le_add_of_nonneg_left zero_le_one)) (hK (z, i)) (norm_nonneg _) (by positivity)
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => h i)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
    push_cast; ring
  · have delta (v : Fin 4 → imaginaryQuaternions) : (∑ i : Fin 4, (((Pi.single μ 1 : Offset) i) : ℝ) • v i) = v μ := by
      rw [Fintype.sum_eq_single μ]
      · simp
      · intro i hi; simp [hi]
    have step (i) : L (z + Pi.single μ 1, i) = L (z, i) + S μ i := by
      simp only [L, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
      rw [delta (S i), hS μ i, add_right_comm]
    have split : (∑ i, (z i : ℝ) • S μ i) = (∑ i, (z i : ℝ) • A μ i) - linearPotential Fm (z, μ) := by
      simp only [S, linearPotential, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    simp only [discreteGradient, φ, step, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib,
      delta (fun i => L (z, i) + S μ i), hform]
    simp only [smul_add, Finset.sum_add_distrib, L, E, split]; module

private theorem affine_growth {Fm : Fin 4 → Fin 4 → imaginaryQuaternions} {B : OffsetBond → imaginaryQuaternions}
    (hB : IsLinearPotential Fm B) : HasPolynomialGrowth B :=
  match hB with | ⟨A, e, h, _⟩ => HasPolynomialGrowth.of_affine A e h

theorem limitFormVanishesOnLinearPotentials_proof : LimitFormVanishesOnLinearPotentials := by
  intro ℓ ε ε₃ f hF hR hzero
  have hf : IsCurvatureFamily ℓ (max ε ε₃) f :=
    IsCurvatureFamily.of_bounds (d := fun k => if k = 3 then ε₃ else ε) (c := ε)
      hR.admissible hR.decay hR.comparison
      (fun _ => by split <;> first | exact le_max_right _ _ | exact le_max_left _ _) (le_max_left _ _)
  have hM := hf.onSideOne; have h0 : (0 : ℕ) < 1 := by decide
  let q := secondDerivLimitOnMultiples 1 f; refine ⟨q, fun b b' X X' => ?_, ?_⟩
  · simpa only [one_mul] using! tendsto_flatSecondDeriv hF h0 hM b b' X X'
  intro Fm Fm' B B' hFm hFm' hB hB'
  -- Fix the second bond. Pairing the primitive with its direction reduces
  -- cancellation of the whole gradient to scalar discrete integration by parts.
  have replace_left {P : Fin 4 → Fin 4 → imaginaryQuaternions} {A C : OffsetBond → imaginaryQuaternions}
    (hP : IsAntisymmetricCurvature P) (hA : IsLinearPotential P A) (hC : HasPolynomialGrowth C) : HasSum
    (fun p : OffsetBond × OffsetBond => q p.1 p.2 (A p.1) (C p.2) - q p.1 p.2 (linearPotential P p.1) (C p.2)) 0 := by
    obtain ⟨φ, hφ, hdec⟩ := linearPotential_decomp hP hA
    let g (p : OffsetBond × OffsetBond) := q p.1 p.2 (A p.1) (C p.2) - q p.1 p.2 (linearPotential P p.1) (C p.2)
    have hs : Summable g := (summable_secondDerivLimit hF h0 hM (affine_growth hA) hC).sub
      (summable_secondDerivLimit hF h0 hM (growth_linearPotential P) hC)
    have hv (c : OffsetBond) : HasSum (fun b => g (b,c)) 0 := by
      let Q (b : OffsetBond) := q b c quatI quatI
      let ψ (z : Offset) := inner ℝ (φ z : ℍ[ℝ]) (C c : ℍ[ℝ])
      have he (b : OffsetBond) : Q b * RunningCouplingSlope.CoefficientFromDensity.bondDifference ψ b = g (b,c) := by
        have e : RunningCouplingSlope.CoefficientFromDensity.bondDifference ψ b =
            inner ℝ (discreteGradient φ b : ℍ[ℝ]) (C c : ℍ[ℝ]) := by
          rw [discreteGradient, Submodule.coe_sub, inner_sub_left] <;> rfl
        rw [e, hdec, Submodule.coe_sub, inner_sub_left]; dsimp only [g, Q, q]
        rw [secondDerivLimit_eq_inner_mul hF h0 hM b c (A b),
          secondDerivLimit_eq_inner_mul hF h0 hM b c (linearPotential P b)]
        ring
      refine (RunningCouplingSlope.CoefficientFromDensity.hasSum_bondDifference_zero Q ψ
        (limit_divergence hF h0 hM quatI c) ?_ ((hs.prod_symm.prod_factor c).congr fun b => (he b).symm)).congr_fun
          fun b => (he b).symm
      refine ((summable_secondDerivLimit hF h0 hM hφ hC).prod_symm.prod_factor c).congr fun b => ?_
      exact (secondDerivLimit_eq_inner_mul hF h0 hM b c (φ b.1) (C c)).trans (mul_comm _ _)
    have hsum := ((Equiv.prodComm OffsetBond OffsetBond).hasSum_iff.mpr hs.hasSum).prod_fiberwise
      (g := fun _ => (0 : ℝ)) hv
    exact (hsum.unique hasSum_zero) ▸ hs.hasSum
  have main : HasSum (fun p : OffsetBond × OffsetBond => q p.1 p.2
      (linearPotential Fm p.1) (linearPotential Fm' p.2)) 0 := by
    have hs := (summable_secondDerivLimit hF h0 hM (growth_linearPotential Fm) (growth_linearPotential Fm')).hasSum
    simpa only [q, secondDerivLimitOnMultiples_one, hzero Fm Fm' hFm hFm'] using hs
  have right := (Equiv.prodComm OffsetBond OffsetBond).hasSum_iff.mpr
    (replace_left hFm' hB' (growth_linearPotential Fm))
  have h := ((replace_left hFm hB (affine_growth hB')).add right).add main; simp only [add_zero] at h
  refine h.congr_fun ?_; rintro ⟨b,c⟩
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap, q]
  rw [secondDerivLimit_symm hF h0 hM c b, secondDerivLimit_symm hF h0 hM c b]; ring
end ColdStepAtMirrorFrames
end YangMills.Construction
