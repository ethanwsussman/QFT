import YangMills.Polymers.Contours.FramesAlongUnitsProof
import YangMills.Polymers.Contours.LeastLogOfTheGroup
namespace YangMills.Construction.TorusFields
open scoped Quaternion
open Filter
theorem coldNear : ColdNearStatement := by
  intro n _ V k c X τ₀ s hs; simp only [IsCold, eventually_all]
  exact fun x μ ν hμ => (((continuous_curvature x μ ν).comp (continuous_perturb c X V)).tendsto τ₀).eventually
    (gt_mem_nhds (hs x μ ν hμ))
end YangMills.Construction.TorusFields

namespace YangMills.Construction.BondMoves
open scoped Quaternion Topology
open Filter BlockAverages GaugeFixing LumpContours TorusFields QuaternionExponential QuaternionLog
namespace LocalReparametrization
theorem norm_iteratedFDeriv_pi_le_of_forall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m j : ℕ}
    {F : E → Fin m → ℝ} {x : E} (hF : ContDiffAt ℝ j F x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p, ‖iteratedFDeriv ℝ j (fun y => F y p) x‖ ≤ B) : ‖iteratedFDeriv ℝ j F x‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) p).iteratedFDeriv_comp_left hF le_rfl
  have e2 : (iteratedFDeriv ℝ j F x v) p = iteratedFDeriv ℝ j (fun y => F y p) x v := by
    have : (fun y => F y p) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) p) ∘ F := rfl
    rw [this, e]; rfl
  rw [e2]; exact ContinuousMultilinearMap.le_of_opNorm_le (h p) v
end LocalReparametrization
/-- A common bound for both left and right multiplication of a moved exponential.
The final linear map is a contraction in either application. -/
theorem exists_log_movement_bound (he : IteratedDerivBounded) : ∃ B : ℝ → ℝ, (∀ S, 0 ≤ B S) ∧ ∀ {k : ℕ}
    (Ξ : (Fin k → ℝ) →L[ℝ] imaginaryQuaternions) (L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (q : (Fin k → ℝ) → ℍ[ℝ]) (τ : Fin k → ℝ)
    (S : ℝ), ‖Ξ‖ ≤ S → ‖L‖ ≤ 1 → q = L ∘ (fun v => NormedSpace.exp ((Ξ v : imaginaryQuaternions) : ℍ[ℝ])) →
    ‖q τ - 1‖ ≤ 99 / 100 → ∀ j, j ≤ 40 → ‖iteratedFDeriv ℝ j (polarLog ∘ q) τ‖ ≤ B S := by
  obtain ⟨C, hC1, hC⟩ := he 40
  let t : Set ℍ[ℝ] := Metric.ball 1 1
  have hKt : Metric.closedBall (1 : ℍ[ℝ]) (99 / 100) ⊆ t := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨A, ha, hA⟩ := ScaleDerivatives.exists_uniform_derivative_bound (n := 40) (F := polarLog)
    (isCompact_closedBall (1 : ℍ[ℝ]) (99 / 100)) fun x hx => (polarLog_smooth x (hKt hx))
  let D (S : ℝ) := 1 + C * |S|
  have hC0 := zero_le_one.trans hC1
  have hd (S) : 1 ≤ D S := le_add_of_nonneg_right (by positivity)
  refine ⟨fun S => (Nat.factorial 40 : ℝ) * A * D S ^ 40, fun S => by positivity [hd S], ?_⟩
  intro k Ξ L q τ S hS hL hq hnear j hj
  have hqK : q τ ∈ Metric.closedBall (1 : ℍ[ℝ]) (99 / 100) := by rwa [Metric.mem_closedBall, dist_eq_norm]
  have hs : ContDiff ℝ ⊤ q := hq.symm ▸ L.contDiff.comp (contDiff_exp_imaginary.comp Ξ.contDiff)
  refine norm_iteratedFDeriv_comp_at (g := polarLog) (f := q) (x := τ) hj (polarLog_smooth _ (hKt hqK))
    (hs.contDiffAt.of_le le_top) ha.le (hd S) (fun i hi => hA i (hi.trans hj) _ hqK) (@fun i _ hi => ?_)
  rw [hq]; refine (norm_iteratedFDeriv_moved_le L hL Ξ τ (hC i (hi.trans hj) _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left (hS.trans (le_abs_self S)) hC0).trans (le_add_of_nonneg_left zero_le_one)) i
open LocalReparametrization in
theorem perturbLocallyReparametrized_of (he : IteratedDerivBounded) : PerturbLocallyReparametrized := by
  classical
  obtain ⟨B, hB0, hB⟩ := exists_log_movement_bound he
  set S3 : ℝ := ∑ i : Fin 3, ‖imaginaryCoord i‖ with hS3
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _
  have h1t : (1 : ℍ[ℝ]) ∈ Metric.ball 1 1 := Metric.mem_ball_self one_pos
  have hexp0 : expUnit (0 : imaginaryQuaternions) = 1 := YangMills.Construction.BlockAverages.expUnit_at_zero
  have hLg1 : polarLog 1 = 0 := by
    have h := minimalLog_near_one 1 (by simp)
    suffices h2 : (minimalLog (1 : UnitQuaternion) : imaginaryQuaternions) = 0 by simpa [h2] using h.symm
    · simpa only [hexp0] using minimalLog_expUnit (0 : imaginaryQuaternions) (by simpa using Real.pi_pos)
  refine ⟨fun _ => S3 * B 3, fun n V k c X τ₀ => ?_⟩
  let G : TorusBond n → (Fin k → ℝ) → UnitQuaternion := fun β τ =>
    expUnit (bondMoveLinear c X β τ) * (expUnit (bondMoveLinear c X β τ₀))⁻¹
  let cc : TorusBond n → ℍ[ℝ] := fun β => (((expUnit (bondMoveLinear c X β τ₀))⁻¹ : UnitQuaternion) : ℍ[ℝ])
  have hGs (β) : ContDiff ℝ ⊤ (fun τ => ((G β τ : UnitQuaternion) : ℍ[ℝ])) := by
    have : (fun τ => ((G β τ : UnitQuaternion) : ℍ[ℝ])) =
        fun τ => NormedSpace.exp ((bondMoveLinear c X β τ : imaginaryQuaternions) : ℍ[ℝ]) * cc β := rfl
    rw [this]; exact (contDiff_exp_imaginary.comp (bondMoveLinear c X β).contDiff).mul contDiff_const
  have hG1 (β) : ((G β τ₀ : UnitQuaternion) : ℍ[ℝ]) = 1 := by simp [G]
  -- Take three coordinates per distinct moved bond, even when the list repeats a bond.
  let U := Finset.univ.image c; let q := Fintype.card (↥U × Fin 3)
  let e : Fin q ≃ ↥U × Fin 3 := (Fintype.equivFin _).symm; let C : Fin q → TorusBond n := fun p => (e p).1.1
  let Y : Fin q → imaginaryQuaternions := fun p => imaginaryBasis (e p).2
  let A : (Fin k → ℝ) → Fin q → ℝ := fun τ p => imaginaryCoord (e p).2 (polarLog ((G (C p) τ : UnitQuaternion) : ℍ[ℝ]))
  have hq : q ≤ k * 3 := by
    have hu : U.card ≤ k := by simpa [U] using (Finset.card_image_le (f := c) (s := Finset.univ))
    simpa [q] using Nat.mul_le_mul_right 3 hu
  have hLgG (β) : ContDiffAt ℝ 40 (fun τ => polarLog ((G β τ : UnitQuaternion) : ℍ[ℝ])) τ₀ := by
    have h1 : ContDiffAt ℝ 40 polarLog ((G β τ₀ : UnitQuaternion) : ℍ[ℝ]) := by
      rw [hG1]; exact (polarLog_smooth 1 h1t)
    exact h1.comp (f := fun τ => ((G β τ : UnitQuaternion) : ℍ[ℝ])) τ₀ ((hGs β).of_le le_top).contDiffAt
  have hAp (p) : ContDiffAt ℝ 40 (fun τ => A τ p) τ₀ :=
    (imaginaryCoord (e p).2).contDiff.contDiffAt.comp τ₀ (hLgG (C p))
  have hA : ContDiffAt ℝ 40 A τ₀ := contDiffAt_pi.mpr hAp
  refine ⟨q, C, Y, A, hq, fun p => norm_imaginaryBasis (e p).2, hA, ?_, ?_, ?_⟩
  · funext p; simp only [A, hG1, hLg1, map_zero, Pi.zero_apply]
  · have hnear : ∀ᶠ τ in 𝓝 τ₀, ∀ b : U, ‖((G b.1 τ : UnitQuaternion) : ℍ[ℝ]) - 1‖ < 1 :=
      eventually_all.mpr fun b => by
        have hc : ContinuousAt (fun τ => ‖((G b.1 τ : UnitQuaternion) : ℍ[ℝ]) - 1‖) τ₀ :=
          (((hGs b.1).continuous.continuousAt).sub continuousAt_const).norm
        exact hc.eventually_lt continuousAt_const (by simp [hG1])
    refine hnear.mono fun τ hτ => ?_; funext x i
    rw [perturb_eq_expUnit_mul, perturb_eq_expUnit_mul, perturb_eq_expUnit_mul]
    set β : TorusBond n := (x, i) with hβ
    by_cases hb : β ∈ U
    · let w : U → imaginaryQuaternions := fun b => minimalLog (G b.1 τ)
      have ha : A τ = coordinatesForEquiv e (fun b => (w b : ℍ[ℝ])) := funext fun p => by
        exact congrArg (imaginaryCoord (e p).2) (minimalLog_near_one _ (hτ (e p).1)).symm
      have hsum : bondMoveLinear C Y β (A τ) = minimalLog (G β τ) := by
        rw [ha, bondMoveLinear_apply]; refine Eq.trans ?_ (sum_coordinatesForEquiv_smul e w ⟨β, hb⟩)
        refine Finset.sum_congr rfl fun p _ => ?_
        have hi : C p = β ↔ (e p).1 = ⟨β, hb⟩ := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        simp only [hi, Y]
      rw [hsum, expUnit_minimalLog]; simp only [G, mul_assoc, inv_mul_cancel_left]
    · have h0 (σ : Fin k → ℝ) : bondMoveLinear c X β σ = 0 := by
        rw [bondMoveLinear_apply]
        exact Finset.sum_eq_zero fun l _ => if_neg fun (he : c l = β) => hb (he ▸ Finset.mem_image_of_mem c (Finset.mem_univ l))
      suffices h1 : bondMoveLinear C Y β (A τ) = 0 by rw [h0, h0, h1, hexp0, one_mul, one_mul]
      rw [bondMoveLinear_apply]
      exact Finset.sum_eq_zero fun p _ => if_neg fun (he : C p = β) => hb (he ▸ (e p).1.2)
  · intro hk hu j hj1 hj40; have hj40' : ((j : ℕ) : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hj40
    refine norm_iteratedFDeriv_pi_le_of_forall (hA.of_le hj40') (mul_nonneg hS30 (hB0 3)) fun p => ?_
    let β := C p; let i := (e p).2
    let Lc := imaginaryCoord i
    have e1 : (fun σ => A σ p) = Lc ∘ fun τ => polarLog ((G β τ : UnitQuaternion) : ℍ[ℝ]) := rfl
    have hLc : ‖Lc‖ ≤ S3 := by
      exact Finset.single_le_sum (f := fun i : Fin 3 => ‖imaginaryCoord i‖)
        (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ i)
    let Rc : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (cc β)
    have hRc : ‖Rc‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp only [Rc, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      rw [norm_mul, BlockAverages.norm_coe_unitQuaternion]; simp
    have hΞ : ‖bondMoveLinear c X β‖ ≤ 3 := (norm_bondMoveLinear_le c X β).trans (by
      simp only [hu _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hk)
    have hJ := hB (bondMoveLinear c X β) Rc (fun τ => ((G β τ : UnitQuaternion) : ℍ[ℝ]))
      τ₀ 3 hΞ hRc rfl (by norm_num [hG1]) j hj40
    refine e1.symm ▸ (Lc.norm_iteratedFDeriv_comp_left ((hLgG β).of_le hj40') le_rfl).trans ?_
    exact mul_le_mul hLc hJ (norm_nonneg _) hS30
end YangMills.Construction.BondMoves
