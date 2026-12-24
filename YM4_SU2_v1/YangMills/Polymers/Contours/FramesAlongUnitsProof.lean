import YangMills.Polymers.Contours.MovesOfAField
import YangMills.Polymers.Contours.ParametersOfARenormalizationStep
import YangMills.Polymers.Contours.MarksAndHulls
namespace YangMills.Construction.TorusFields
open scoped Topology
open BlockAverages
def ColdNearStatement : Prop := ∀ (n : ℕ) [NeZero n] (V : TorusField n) (k : ℕ)
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ₀ : Fin k → ℝ) (s : ℝ),
    IsCold s (perturb c X τ₀ V) → ∀ᶠ τ in 𝓝 τ₀, IsCold s (perturb c X τ V)
end YangMills.Construction.TorusFields
namespace YangMills.Construction.TorusLumps
open scoped Quaternion
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours
noncomputable def markAlongLog {k : ℕ} (ψ : ℍ[ℝ] → ℝ) (Ξ : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions) (g : UnitQuaternion)
    (f : (Fin k → ℝ) → ℍ[ℝ]) (τ : Fin k → ℝ) : ℝ :=
  ψ (((minimalLog (g * (expUnit (Ξ τ))⁻¹) : imaginaryQuaternions) : ℍ[ℝ]) - f τ)
abbrev MarkDerivativeBounds (ψ : ℍ[ℝ] → ℝ) (q : ℝ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℍ[ℝ]), IsOpen U → ContDiffOn ℝ 40 f U → (∀ τ ∈ U, ‖f τ‖ ≤ 1) →
  ∀ (Ξ : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions) (g : UnitQuaternion), ContDiffOn ℝ 40 (markAlongLog ψ Ξ g f) U ∧
    ∀ τ ∈ U, ∀ F S : ℝ, ‖Ξ‖ ≤ S → (∀ i, 1 ≤ i → i ≤ 40 → ‖iteratedFDeriv ℝ i f τ‖ ≤ F) →
      ∀ j, 1 ≤ j → j ≤ 40 → ‖iteratedFDeriv ℝ j (markAlongLog ψ Ξ g f) τ‖ ≤ q F S
def LogMarkSmoothness : Prop := ∀ (ψ : ℍ[ℝ] → ℝ) (ρ : ℝ), ρ ≤ 1 / 64 → ContDiff ℝ 40 ψ → (∀ j,
    ∃ B : ℝ, ∀ v, ‖iteratedFDeriv ℝ j ψ v‖ ≤ B) → (∀ v, ρ ≤ ‖v‖ → ψ v = 0) → ∃ q : ℝ → ℝ → ℝ, MarkDerivativeBounds ψ q
end YangMills.Construction.TorusLumps
open scoped Quaternion Topology
namespace YangMills.Construction.MovedTopMarks
open BlockAverages TorusFields TorusLumps StepCosts RenormalizationStepParameters MovedTopMarks
noncomputable def frameAlongMove {n : ℕ} (ℓ : StepParameters) (ρA : ℝ) (t m : ℕ) (V : TorusField n) {k : ℕ}
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (b : TorusBond (n * ℓ.side)) (u : Fin k → ℝ) : ℍ[ℝ] :=
  ((frameCoord ℓ ρA t m (perturb c X u V) b : imaginaryQuaternions) : ℍ[ℝ])

abbrev FrameDerivativeBounds (ℓ : StepParameters) (ρA : ℝ) (t m : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) [NeZero n], ℓ.n₀ ≤ n → ∀ V : TorusField n, IsCold (5 / 4 * ℓ.threshold) V →
    ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions), AreUnitVectors X →
      ∀ b ∈ chartBonds ℓ.side n, ContDiffAt ℝ 40 (frameAlongMove ℓ ρA t m V c X b) 0 ∧
      (∀ u, ‖frameAlongMove ℓ ρA t m V c X b u‖ ≤ ρA) ∧ (∀ i, 1 ≤ i → i ≤ 40 →
        ‖iteratedFDeriv ℝ i (frameAlongMove ℓ ρA t m V c X b) 0‖ ≤ (k : ℝ) ^ i * K i) ∧
      (4 * m + 5 < n → (∀ l h, BondOffsetInBox m h → c l ≠ bondFrom (parentBlock ℓ.side b.1) h) →
        ∀ᶠ u in 𝓝 0, frameAlongMove ℓ ρA t m V c X b u = frameAlongMove ℓ ρA t m V c X b 0)
def FrameAlongMoveBounds : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ (K : ℕ → ℝ) (y₀ : ℝ),
    (∀ j, 0 ≤ K j) ∧ ∀ (x y : ℝ), y₀ ≤ x → ∀ t : ℕ, FrameDerivativeBounds (T.stepParameters y) T.ρA t (boxRadius x) K
end YangMills.Construction.MovedTopMarks

open Filter
namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames BondMoves TorusFields RenormalizationStepParameters TorusLumps MovedTopMarks StepCosts
namespace MovedTopMarks.UnitFamilies
variable {n : ℕ}
open FieldMoves (pullParamsCLM pullParamsCLM_single perturb_comp)
theorem mixedDeriv_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i k : ℕ} (G : TorusField n → E)
    (A : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (p : Fin i → Fin k)
    (hG : ContDiffAt ℝ i (fun u : Fin k → ℝ => G (perturb c X u A)) 0) : mixedDeriv G A (c ∘ p) (X ∘ p) =
      iteratedFDeriv ℝ i (fun u : Fin k → ℝ => G (perturb c X u A)) 0 fun s => Pi.single (p s) 1 := by
  have e : (fun σ : Fin i → ℝ => G (perturb (c ∘ p) (X ∘ p) σ A)) =
      (fun u : Fin k → ℝ => G (perturb c X u A)) ∘ pullParamsCLM p := funext fun σ => by
    simp only [Function.comp, perturb_comp]
  unfold mixedDeriv
  rw [e, IteratedDerivative.iteratedFDeriv_comp_linearAt (pullParamsCLM p) (by simpa using hG), map_zero]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, pullParamsCLM_single]
theorem opNorm_le_of_basis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k i : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin i => Fin k → ℝ) E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p : Fin i → Fin k, ‖T fun s => Pi.single (p s) 1‖ ≤ B) : ‖T‖ ≤ (k : ℝ) ^ i * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = fun s => ∑ l, v s l • (Pi.single l 1 : Fin k → ℝ) := funext fun s => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  have e : T v = ∑ r : Fin i → Fin k, (∏ s, v s (r s)) • T fun s => Pi.single (r s) 1 := by
    conv_lhs => rw [hv]
    have := T.toMultilinearMap.map_sum (fun (s : Fin i) (l : Fin k) => v s l • (Pi.single l 1 : Fin k → ℝ))
    exact this.trans (Finset.sum_congr rfl fun r _ => T.toMultilinearMap.map_smul_univ _ _)
  refine e.symm ▸ (norm_sum_le _ _).trans ?_
  have hone (r : Fin i → Fin k) : ‖(∏ s, v s (r s)) • T fun s => Pi.single (r s) 1‖ ≤ B * ∏ s, ‖v s‖ := by
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
    refine mul_le_mul (h r) ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) hB
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun s _ => norm_le_pi_norm (v s) (r s)
  refine (Finset.sum_le_sum fun r _ => hone r).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact le_of_eq (by ring)
theorem norm_frameAlongMove_le (ℓ : StepParameters) {ρA : ℝ} (hρ : 0 ≤ ρA) (t m : ℕ) (A : TorusField n) {k : ℕ}
    (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (b : TorusBond (n * ℓ.side)) (u : Fin k → ℝ) :
    ‖frameAlongMove ℓ ρA t m A c X b u‖ ≤ ρA := StepCosts.frameCoord_norm_le ℓ hρ t m (TorusFields.perturb c X u A) b
end MovedTopMarks.UnitFamilies
end YangMills.Construction
