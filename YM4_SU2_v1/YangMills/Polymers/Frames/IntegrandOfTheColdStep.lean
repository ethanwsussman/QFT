import YangMills.Polymers.Frames.ExpansionOfAFamilyOnTori
import YangMills.Polymers.Frames.MirrorTorusAndFrames
noncomputable section
open scoped Quaternion
open YangMills.Construction.BlockAverages MeasureTheory
namespace YangMills.Construction
namespace ColdStepAtMirrorFrames
variable {F : BlockFrame}
def haarRealPartDensity (v : ℝ) : ℝ := (2 / Real.pi) * Real.sqrt (2 * v - v ^ 2)
def haarLaplace (s : ℝ) : ℝ := ∫ v in (0 : ℝ)..2, Real.exp (-(s * v)) * haarRealPartDensity v
namespace HaarRadial
theorem continuous_haarRealPartDensity : Continuous haarRealPartDensity := by unfold haarRealPartDensity; fun_prop
theorem haarLaplace_pos (s : ℝ) : 0 < haarLaplace s := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (((Real.continuous_exp.comp (by fun_prop)).mul continuous_haarRealPartDensity)).intervalIntegrable _ _
  · intro v hv; have h1 : 0 < 2 * v - v ^ 2 := by nlinarith [hv.1, hv.2]
    suffices h2 : 0 < haarRealPartDensity v by positivity [Real.exp_pos (-(s * v))]
    · unfold haarRealPartDensity; positivity [Real.pi_pos, Real.sqrt_pos.mpr h1]
  · norm_num
end HaarRadial
def haarCharacterMean (s : ℝ) : ℝ := Real.exp s * haarLaplace s
def haarGap (s : ℝ) : ℝ := s - Real.log (haarCharacterMean s)
structure IsCutoff (ρ : ℝ) (p : ℝ → ℝ) : Prop where
  vanish_small : ∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → p u = 0
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p (Set.Ico 0 ρ)
  convex : ConvexOn ℝ (Set.Ico 0 ρ) p
  rim_second_deriv : ∃ u₀, u₀ < ρ ∧ ∀ u, u₀ < u → u < ρ → deriv (deriv p) u = ((ρ - u) ^ 4)⁻¹
def cutoffFactor (ρ : ℝ) (p : ℝ → ℝ) (u : ℝ) : ℝ := if u < ρ then Real.exp (- p u) else 0
theorem IsCutoff.nonneg_of_lt {ρ : ℝ} {p : ℝ → ℝ} (h : IsCutoff ρ p) {u : ℝ} (hu : 0 ≤ u) (hρ : u < ρ) : 0 ≤ p u := by
  obtain hsmall | hlarge := le_or_gt u (5 * ρ / 8)
  · rw [h.vanish_small u hu hsmall]
  have hr : 0 < ρ := lt_of_le_of_lt hu hρ; have hm : 0 < 5 * ρ / 8 := by positivity
  have hc := h.convex.secant_mono_aux1 ⟨le_rfl, hr⟩ ⟨hu, hρ⟩ hm hlarge
  rw [h.vanish_small _ hm.le le_rfl, h.vanish_small 0 le_rfl hm.le] at hc
  exact nonneg_of_mul_nonneg_right (by simpa using hc) hm
theorem IsCutoff.cutoffFactor_nonneg_le_one {ρ : ℝ} {p : ℝ → ℝ} (h : IsCutoff ρ p) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ cutoffFactor ρ p u ∧ cutoffFactor ρ p u ≤ 1 := by
  unfold cutoffFactor; split_ifs with hρ
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg_of_lt hu hρ))⟩
  · exact ⟨le_rfl, zero_le_one⟩
def toImaginary (v : EuclideanSpace ℝ (Fin 3)) : imaginaryQuaternions := ⟨(⟨0, v 0, v 1, v 2⟩ : ℍ[ℝ]), rfl⟩
/-- The three Euclidean bond coordinates identify isometrically with the purely imaginary quaternions. -/
def bondImaginaryIsometry : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] imaginaryQuaternions where
  toFun := toImaginary
  invFun q := WithLp.toLp 2 ![(q : ℍ[ℝ]).imI, (q : ℍ[ℝ]).imJ, (q : ℍ[ℝ]).imK]
  left_inv := by
    intro v; ext i
    fin_cases i <;> rfl
  right_inv := by
    intro q; apply Subtype.ext; exact Quaternion.ext _ _ q.2.symm rfl rfl rfl
  map_add' := fun x y => Subtype.ext (by ext <;> first | rfl | (show (0 : ℝ) = 0 + 0; simp))
  map_smul' := fun r x => Subtype.ext (by ext <;> first | rfl | (show (0 : ℝ) = r * 0; simp))
  norm_map' v := by
    suffices h : ‖toImaginary v‖ ^ 2 = ‖v‖ ^ 2 from (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Submodule.coe_norm, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp only [toImaginary]; simp [sq_abs]
def haarLogDensity (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ‖v‖ < Real.pi then (Real.sinc ‖v‖) ^ 2 / (2 * Real.pi ^ 2) else 0
abbrev StepVariable (S : Finset F.Cell) : Type := ↥(chordBonds S) → EuclideanSpace ℝ (Fin 3)
open Classical in
def stepCoordinates {S : Finset F.Cell} (w : StepVariable S) : F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  fun x i => if h : (x, i) ∈ chordBonds S then toImaginary (w ⟨(x, i), h⟩) else 0
/-- Evaluation of a step variable at one oriented bond, including bonds outside its support. -/
def stepCoordinateMap (S : Finset F.Cell) (x : F.Site F.depth) (i : Fin 4) :
    StepVariable S →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap
  { toFun := fun η => stepCoordinates η x i
    map_add' := fun η ζ => by
      classical
      unfold stepCoordinates; split_ifs
      · exact bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap.map_add _ _
      · simp
    map_smul' := fun u η => by
      classical
      simp only [stepCoordinates, RingHom.id_apply]; split_ifs
      · exact bondImaginaryIsometry.toLinearIsometry.toContinuousLinearMap.map_smul _ _
      · simp }
theorem stepCoordinates_affine {S : Finset F.Cell} (η ζ : StepVariable S) (u : ℝ) (x : F.Site F.depth) (i : Fin 4) :
    stepCoordinates (η + u • ζ) x i = stepCoordinates η x i + u • stepCoordinates ζ x i := by
  change stepCoordinateMap S x i (η + u • ζ) = stepCoordinateMap S x i η + u • stepCoordinateMap S x i ζ
  rw [map_add, map_smul]
end ColdStepAtMirrorFrames
namespace QuaternionLogarithm
open ColdStepAtMirrorFrames
abbrev ImaginaryCoord : Type := EuclideanSpace ℝ (Fin 3)
theorem _root_.YangMills.Construction.StepCostLocality.continuous_toImaginary : Continuous toImaginary :=
  bondImaginaryIsometry.continuous
end QuaternionLogarithm

end YangMills.Construction
end
