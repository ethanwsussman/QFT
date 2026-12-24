import YangMills.Polymers.Frames.DerivativeAlongChosenBondsProof
import YangMills.Polymers.Frames.LogarithmOfAMovedExponentialProof
import YangMills.Polymers.Chains.LeastQuarticGaugeProof
open scoped Quaternion
namespace YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.BlockAverages FourPlaquette BlockOffsets
/-- The same first-order estimate controls the holonomy and the linear curl. -/
theorem scaledPlaquetteBounds (a : Fin 4 → imaginaryQuaternions) (c : Fin 4 → ℝ)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hs : ∑ i, ‖a i‖ ≤ 1) :
    let b := fun i => c i • a i
    max (distFromOne (fourPlaquette b)) ‖(b 0 : ℍ[ℝ]) + (b 1 : ℍ[ℝ]) - (b 2 : ℍ[ℝ]) - (b 3 : ℍ[ℝ])‖ ≤
      c 0 * distFromOne (fourPlaquette a) + ∑ i, |c i - c 0| * ‖a i‖ + 4 * (∑ i, ‖a i‖) ^ 2 := by
  dsimp only
  have hci (i) : ‖c i • a i‖ ≤ ‖a i‖ := IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval (hc i) (a i)
  let lin (v : Fin 4 → imaginaryQuaternions) := (v 0 : ℍ[ℝ]) + (v 1 : ℍ[ℝ]) - (v 2 : ℍ[ℝ]) - (v 3 : ℍ[ℝ])
  let Lc := lin fun i => c i • a i; let L1 := lin a
  have gap (v : Fin 4 → imaginaryQuaternions) (hv : ∀ i, ‖v i‖ ≤ ‖a i‖) :
      |BlockOffsets.distFromOne (fourPlaquette v) - ‖lin v‖| ≤ (∑ i, ‖a i‖) ^ 2 := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i
    simp only [Fin.sum_univ_four, BlockOffsets.distFromOne, lin] at h hs ⊢
    exact (abs_norm_sub_norm_le _ _).trans ((signed_four_exp_remainder_sum (v 0) (v 1) (v 2) (v 3) (h.trans hs)).trans
        (pow_le_pow_left₀ (by positivity) h 2))
  have hrel : Lc = c 0 • L1 + ((c 1 - c 0) • (a 1 : ℍ[ℝ]) - (c 2 - c 0) • (a 2 : ℍ[ℝ]) -
      (c 3 - c 0) • (a 3 : ℍ[ℝ])) := by
    simp only [Lc, L1, lin, Submodule.coe_smul]; module
  have nL : ‖Lc‖ ≤ c 0 * ‖L1‖ + (|c 1 - c 0| * ‖a 1‖ + |c 2 - c 0| * ‖a 2‖ + |c 3 - c 0| * ‖a 3‖) := by
    refine hrel.symm ▸ (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc 0).1]
    · refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
        rw [norm_smul, Real.norm_eq_abs] <;> rfl
  have g1 := (abs_le.mp (gap (fun i => c i • a i) hci)).2
  have g2 := mul_le_mul_of_nonneg_left (abs_le.mp (gap a (fun _ => le_rfl))).1 (hc 0).1
  have g3 := mul_le_of_le_one_left (sq_nonneg (∑ i, ‖a i‖)) (hc 0).2
  rw [Fin.sum_univ_four (f := fun i => |c i - c 0| * ‖a i‖)]
  simp only [sub_self, abs_zero, zero_mul, zero_add]; unfold Lc L1 at nL
  refine max_le ?_ ?_
  · linarith only [g1, g2, g3, nL, sq_nonneg (∑ i, ‖a i‖)]
  · change ‖lin (fun i => c i • a i)‖ ≤ _; linarith only [g2, g3, nL, sq_nonneg (∑ i, ‖a i‖)]

theorem scaledPlaquetteBound_holds : ScaledPlaquetteBound := fun a c hc hs =>
  (le_max_left _ _).trans (scaledPlaquetteBounds a c hc hs)
end YangMills.Construction.ColdStepAtMirrorFrames
namespace YangMills.Construction.ColdStepAtMirrorFrames.SmallUnits
open YangMills.Construction.BlockAverages
theorem norm_log_mul_sub_le {l x y : imaginaryQuaternions} (h : expUnit l = expUnit x * expUnit y)
    (hl : ‖l‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖l - x - y‖ ≤ ‖l‖ ^ 2 + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x‖ * ‖y‖ := by
  change ‖(l : ℍ[ℝ]) - x - y‖ ≤ _; rw [sub_sub, add_assoc (‖l‖ ^ 2) (‖x‖ ^ 2), add_assoc (‖l‖ ^ 2)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((expUnit l : ℍ[ℝ]) - 1) _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev]; exact expUnit_linear_remainder_le_sq l hl
  · rw [h, Submonoid.coe_mul]
    exact (norm_mul_linear_remainder_le _ _ _ _).trans (add_le_add
      (add_le_add (expUnit_linear_remainder_le_sq x hx) (expUnit_linear_remainder_le_sq y hy))
      (mul_le_mul (GaugeFixing.expUnit_dist_one_le x) (GaugeFixing.expUnit_dist_one_le y)
        (norm_nonneg _) (norm_nonneg _)))
end YangMills.Construction.ColdStepAtMirrorFrames.SmallUnits
