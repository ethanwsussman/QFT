import YangMills.Response.Model.LimitsFromTheTop
import YangMills.Polymers.Fields.DilationToSpacingOneProof
import YangMills.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof
import YangMills.Response.Bounds.CumulantConditionsFromTheInequalityProof
open Matrix
open scoped ENNReal
namespace YangMills.Construction.Tower.OrthogonalMotions
open InfiniteLattice (AmbientSpace)
open TorusMetric (euclidNormVec torusProj torusEuclidNorm Torus4)
theorem euclidNormVec_sq (v : AmbientSpace) : euclidNormVec v ^ 2 = v ⬝ᵥ v := by apply NormalFamilies.normSq_eq_dotProduct
theorem euclidNormVec_nonneg (v : AmbientSpace) : 0 ≤ euclidNormVec v := Real.sqrt_nonneg _
alias euclidNormVec_eq_norm := _root_.YangMills.Construction.AmbientPoints.euclidNormVec_eq_norm
theorem euclidNormVec_zero : euclidNormVec (0 : AmbientSpace) = 0 := by apply LimitSpaces.AmbientMetric.euclidNormVec_zero
theorem euclidNormVec_basis (μ : Fin 4) : euclidNormVec (Pi.single μ 1 : AmbientSpace) = 1 := by
  have hsq : euclidNormVec (Pi.single μ 1 : AmbientSpace) ^ 2 = 1 := Eq.trans (euclidNormVec_sq _) (by simp)
  nlinarith [euclidNormVec_nonneg (Pi.single μ 1 : AmbientSpace)]
theorem mem_openBall_iff {ϱ : ℝ≥0∞} {x : AmbientSpace} : x ∈ openBall ϱ ↔ ENNReal.ofReal (euclidNormVec x) < ϱ :=
  Iff.rfl
theorem sub_dotProduct_sub_self (a b : AmbientSpace) : (a - b) ⬝ᵥ (a - b) = a ⬝ᵥ a - 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm b a]; ring
theorem ballIsometry_linear : BallIsometryFixingOriginIsLinear := fun ϱ hϱ g g0 hg => by
  obtain ⟨t, ht0, htϱ⟩ : ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < ϱ :=
    Exists.elim (ENNReal.lt_iff_exists_nnreal_btwn.1 hϱ) fun r ⟨hr0, hrϱ⟩ => ⟨r, by exact_mod_cast hr0, by simpa using hrϱ⟩
  have h0 : (0 : AmbientSpace) ∈ openBall ϱ := by rw [mem_openBall_iff, euclidNormVec_zero]; simpa using hϱ
  have hnorm (x) (hx : x ∈ openBall ϱ) : euclidNormVec (g x) = euclidNormVec x := by simpa [g0] using (hg x hx 0 h0)
  have hdot (x) (hx : x ∈ openBall ϱ) (x') (hx' : x' ∈ openBall ϱ) : g x ⬝ᵥ g x' = x ⬝ᵥ x' := by
    have e1 := congrArg (· ^ 2) (hg x hx x' hx')
    have e2 := congrArg (· ^ 2) (hnorm x hx); have e3 := congrArg (· ^ 2) (hnorm x' hx')
    simp only [euclidNormVec_sq, sub_dotProduct_sub_self] at e1 e2 e3; linarith
  let e : Fin 4 → AmbientSpace := fun μ => t • Pi.single μ 1
  have he (μ) : e μ ∈ openBall ϱ := by
    rw [mem_openBall_iff]
    simp only [e]; rwa [UnitSpacing.euclidNormVec_smul, euclidNormVec_basis, abs_of_pos ht0, mul_one]
  have hee (μ) (x : AmbientSpace) : e μ ⬝ᵥ x = t * x μ := by simp [e, smul_dotProduct]
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i μ => t⁻¹ * g (e μ) i
  have hQg (x) (hx : x ∈ openBall ϱ) : Qᵀ *ᵥ g x = x := funext fun μ => by
    have e1 : (Qᵀ *ᵥ g x) μ = t⁻¹ * (g (e μ) ⬝ᵥ g x) := by simp [Q, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [e1, hdot _ (he μ) _ hx, hee]; field_simp
  have hQQ : Qᵀ * Q = 1 := by
    ext μ ν
    have e1 : (Qᵀ * Q) μ ν = (Qᵀ *ᵥ (fun i => Q i ν)) μ := by simp [Matrix.mul_apply, mulVec, dotProduct]
    have e2 : (fun i => Q i ν) = t⁻¹ • g (e ν) := funext fun i => by simp [Q]
    rw [e1, e2, mulVec_smul, Pi.smul_apply, hQg _ (he ν)]
    simp only [e, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply]
    if hμν : μ = ν then ?pos else simp [hμν]
    · subst hμν; simp; field_simp
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).2 (by simpa [star_eq_conjTranspose] using hQQ)
  refine ⟨Q, hQ, fun x hx => ?_⟩
  have hm : Q * Qᵀ = 1 := by simpa [star_eq_conjTranspose] using ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hQ :)
  have hx' : Q *ᵥ (Qᵀ *ᵥ g x) = g x := by rw [mulVec_mulVec, hm, one_mulVec]
  rw [hQg x hx] at hx'; exact hx'.symm
theorem isometryOfSpace_affine : IsometryOfSpaceIsAffine := fun f hf => by
  obtain ⟨Q, hQ, hg⟩ := ballIsometry_linear ⊤ (by simp) (fun x => f x - f 0) (by simp)
    (fun x _ x' _ => by simpa using hf x x')
  refine ⟨Q, hQ, f 0, fun x => ?_⟩
  rw [← hg x (by rw [mem_openBall_iff]; exact ENNReal.ofReal_lt_top)]
  simp
end YangMills.Construction.Tower.OrthogonalMotions
