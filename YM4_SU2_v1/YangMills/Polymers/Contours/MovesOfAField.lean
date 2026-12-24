import YangMills.Polymers.Contours.AMoveReadAtZero
import YangMills.Gibbs.DerivativesAlongAListProof
import YangMills.Polymers.Contours.DerivativesFromDifferences
import YangMills.Polymers.Contours.PlaquettesUnderGaugesAndMoves
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.FieldMoves
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields
section Calculus
variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_comp_affine_zero (L : E' →L[ℝ] E) {f : E → F} {p : E} {k : ℕ} (hf : ContDiffAt ℝ k f p)
    (v : Fin k → E') : iteratedFDeriv ℝ k (fun τ => f (p + L τ)) 0 v = iteratedFDeriv ℝ k f p fun i => L (v i) := by
  have hg : ContDiffAt ℝ k (fun z => f (p + z)) (L 0) := by
    have h1 : ContDiffAt ℝ k (fun z : E => p + z) (L 0) := contDiffAt_const.add contDiffAt_id
    exact (show ContDiffAt ℝ k f (p + L 0) by simpa using hf).comp (L 0) h1
  have h := IteratedDerivative.iteratedFDeriv_comp_linearAt L hg
  change iteratedFDeriv ℝ k ((fun z => f (p + z)) ∘ L) 0 v = _
  rw [h, iteratedFDeriv_comp_add_left' k p]; simp
end Calculus
variable {n : ℕ}
open BondMoves
def CommutingPair (c : Fin 2 → TorusBond n) (X : Fin 2 → imaginaryQuaternions) : Prop := c 0 ≠ c 1 ∨ X 0 = X 1
theorem perturb_perturb {c : Fin 2 → TorusBond n} {X : Fin 2 → imaginaryQuaternions}
    (h : CommutingPair c X) (σ σ' : Fin 2 → ℝ) (W : TorusField n) :
    perturb c X σ' (perturb c X σ W) = perturb c X (σ + σ') W := funext fun x => funext fun i => by
  simp only [perturb_eq_expUnit_mul]
  rw [← mul_assoc, add_comm σ σ', map_add, BlockAverages.expUnit_of_commuting_add]
  have commute (Z : imaginaryQuaternions) (a b : ℝ) : Commute ((a • Z : imaginaryQuaternions) : ℍ[ℝ])
    ((b • Z : imaginaryQuaternions) : ℍ[ℝ]) := ((Commute.refl (Z : ℍ[ℝ])).smul_left a).smul_right b
  simp only [bondMoveLinear_apply, Fin.sum_univ_two]; split_ifs with h₀ h₁
  · have he : X 0 = X 1 := Or.resolve_left h (fun e => e (h₀.trans h₁.symm))
    rw [he, ← add_smul, ← add_smul]; exact commute _ _ _
  · rw [add_zero, add_zero]; exact commute _ _ _
  · rw [zero_add, zero_add]; exact commute _ _ _
  · exact Commute.refl _
section Reindex

/-- Reindexing repeated bonds adds all the parameters assigned to each index. -/
def pullParamsCLM {i : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (p : Fin i → κ) : (Fin i → ℝ) →L[ℝ] (κ → ℝ) :=
  directions p (fun _ => (1 : ℝ))
theorem pullParamsCLM_single {i : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (p : Fin i → κ) (s : Fin i) :
    pullParamsCLM p (Pi.single s 1) = Pi.single (p s) 1 := directions_single p (fun _ => (1 : ℝ)) s
theorem bondMoveLinear_single {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (β : TorusBond n) (l : Fin k) : bondMoveLinear c X β (Pi.single l 1) = if c l = β then X l else 0 := by
  rw [bondMoveLinear_apply, Finset.sum_eq_single l]
  · simp
  · intro j _ hj; simp [hj]
  · simp
theorem bondMoveLinear_comp {i k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions)
    (p : Fin i → Fin k) (σ : Fin i → ℝ) (β : TorusBond n) :
    bondMoveLinear (c ∘ p) (X ∘ p) β σ = bondMoveLinear c X β (pullParamsCLM p σ) := by
  simp only [pullParamsCLM, directions, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, map_sum, map_smul, bondMoveLinear_single, smul_ite, smul_zero]
  simp only [bondMoveLinear_apply, Function.comp_apply]
theorem perturb_comp {i k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (p : Fin i → Fin k)
    (σ : Fin i → ℝ) (A : TorusField n) :
    perturb (c ∘ p) (X ∘ p) σ A = perturb c X (pullParamsCLM p σ) A := funext fun x => funext fun j => by
  rw [perturb_eq_expUnit_mul, perturb_eq_expUnit_mul, bondMoveLinear_comp]
end Reindex
def alongPair (F : TorusField n → ℝ) (c : Fin 2 → TorusBond n) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField n) (σ : Fin 2 → ℝ) : ℝ := F (perturb c X σ W)
theorem mixedDeriv_perturb_eq_iteratedFDeriv {F : TorusField n → ℝ} {c : Fin 2 → TorusBond n}
    {X : Fin 2 → imaginaryQuaternions} {W : TorusField n} (h : CommutingPair c X) {k : ℕ}
    (ι : Fin k → Fin 2) (σ₀ : Fin 2 → ℝ) (hC : ContDiffAt ℝ k (alongPair F c X W) σ₀) : mixedDeriv F
    (perturb c X σ₀ W) (c ∘ ι) (X ∘ ι) = iteratedFDeriv ℝ k (alongPair F c X W) σ₀ fun l => Pi.single (ι l) 1 := by
  unfold mixedDeriv
  have e : (fun τ : Fin k → ℝ => F (perturb (c ∘ ι) (X ∘ ι) τ (perturb c X σ₀ W))) =
      fun τ => alongPair F c X W (σ₀ + pullParamsCLM ι τ) := funext fun τ => by
    rw [perturb_comp, perturb_perturb h]; rfl
  rw [e, iteratedFDeriv_comp_affine_zero (pullParamsCLM ι) hC]; simp only [pullParamsCLM_single]
theorem contDiffAt_alongPair {F : TorusField n → ℝ} {c : Fin 2 → TorusBond n} {X : Fin 2 → imaginaryQuaternions}
    {W : TorusField n} (h : CommutingPair c X) (σ₀ : Fin 2 → ℝ) (hC : ContDiffAt ℝ 3
    (fun τ : Fin 2 → ℝ => F (perturb c X τ (perturb c X σ₀ W))) 0) : ContDiffAt ℝ 3 (alongPair F c X W) σ₀ := by
  apply Calculus.contDiffAt_of_comp_add_left; unfold alongPair
  simp_rw [perturb_perturb h] at hC; exact hC
theorem abs_iteratedFDeriv_two_le_of_mixed_difference {U : (Fin 2 → ℝ) → ℝ} {h M e : ℝ} (hh : 0 < h)
    (hC : ∀ σ : Fin 2 → ℝ, (∀ i, 0 ≤ σ i ∧ σ i ≤ h) → ContDiffAt ℝ 3 U σ)
    (h3 : ∀ σ : Fin 2 → ℝ, (∀ i, 0 ≤ σ i ∧ σ i ≤ h) → ∀ ι : Fin 3 → Fin 2,
      |iteratedFDeriv ℝ 3 U σ fun l => Pi.single (ι l) 1| ≤ M)
    (hd : |U ![h, h] - U ![h, 0] - U ![0, h] + U 0| ≤ e) :
    |iteratedFDeriv ℝ 2 U 0 fun l => Pi.single l 1| ≤ e / h ^ 2 + 2 * M * h := by
  set u : Fin 2 → ℝ := Pi.single 1 1 with hu
  set v : Fin 2 → ℝ := Pi.single 0 1 with hv
  have pt (s t : ℝ) : s • u + t • v = ![t, s] := funext fun i => by
    fin_cases i <;> simp [hu, hv]
  have sq (s t : ℝ) (a : 0 ≤ s) (b : s ≤ h) (c : 0 ≤ t) (d : t ≤ h) (i) : 0 ≤ (s • u + t • v) i ∧ (s • u + t • v) i ≤ h := by
    rw [pt]
    fin_cases i <;> simp [a, b, c, d]
  have third (s t : ℝ) (a : 0 ≤ s) (b : s ≤ h) (c : 0 ≤ t) (d : t ≤ h) (ι : Fin 3 → Fin 2) :
      |fderiv ℝ (fderiv ℝ (fderiv ℝ U)) (s • u + t • v) (Pi.single (ι 0) 1) (Pi.single (ι 1) 1)
        (Pi.single (ι 2) 1)| ≤ M := by
    have h := h3 _ (sq s t a b c d) ι
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply] at h; exact h
  have key := YangMills.Construction.Calculus.abs_mixed_fderiv_le_of_mixed_difference (G := U) (u := u)
    (v := v) (h := h) (M := M) (e := e) hh (fun s t a b c d => hC _ (sq s t a b c d))
    (fun s t a b c d => third s t a b c d ![1, 0, 1])
    (fun s t a b c d => third s t a b c d ![0, 0, 1]) (by
      have e1 := pt h h; have e2 := pt h 0
      have e3 := pt 0 h; simp only [zero_smul, add_zero, zero_add] at e2 e3; rw [e1, e2, e3]
      simpa [abs_sub_comm, sub_right_comm] using hd)
  rwa [iteratedFDeriv_two_apply]
theorem abs_iteratedFDeriv_one_le_of_difference {U : (Fin 2 → ℝ) → ℝ} {h M e : ℝ} (hh : 0 < h)
    (hC : ∀ s : ℝ, 0 ≤ s → s ≤ h → ContDiffAt ℝ 2 U ![s, 0])
    (h2 : ∀ s : ℝ, 0 ≤ s → s ≤ h → |iteratedFDeriv ℝ 2 U ![s, 0] fun _ => Pi.single 0 1| ≤ M)
    (hd : |U ![h, 0] - U 0| ≤ e) : |iteratedFDeriv ℝ 1 U 0 fun _ => Pi.single 0 1| ≤ e / h + M * h := by
  set u : Fin 2 → ℝ := Pi.single 0 1 with hu
  have pt (s : ℝ) : s • u = ![s, 0] := funext fun i => by
    fin_cases i <;> simp [hu]
  rw [iteratedFDeriv_one_apply]
  have hsub := Calculus.abs_fderiv_sub_slope_le (G := U) (x := 0) (u := u) (M := M) hh
    (fun s hs => by rw [zero_add, pt]; exact hC s hs.1 hs.2) (fun s hs => by
      rw [zero_add, pt]
      simpa only [iteratedFDeriv_two_apply, hu] using h2 s hs.1 hs.2)
  rw [zero_add, pt] at hsub
  refine (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hsub)).trans (add_le_add ?_ le_rfl)
  rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hd hh.le
theorem curvature_le_add_of_close {W W' : TorusField n} {ε : ℝ} (h : ∀ x i, ‖((W' x i : UnitQuaternion) : ℍ[ℝ]) -
    W x i‖ ≤ ε) (x : TorusSite n) (μ ν : Fin 4) : curvature W' x μ ν ≤ curvature W x μ ν + 4 * ε :=
  TorusFields.curvature_le_add_of_close_on_vertices (P := fun _ => True) (fun y i _ _ => h y i) (fun _ _ => trivial)
end YangMills.Construction.FieldMoves
end
