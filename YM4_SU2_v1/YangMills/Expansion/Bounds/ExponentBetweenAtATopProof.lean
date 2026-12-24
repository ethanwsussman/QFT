import YangMills.Expansion.Bounds.DerivativeAlongAMovingFieldProof
import YangMills.Expansion.Bounds.ObservablesInTheLawsBetweenProof
noncomputable section
open scoped Topology
namespace YangMills.Construction.Interpolation
set_option linter.unusedSectionVars false
open Set BlockAverages ColdStepAtMirrorFrames IteratedDerivative Interpolation
namespace AtTop
theorem coe_le_coe_of_le {n m : ℕ} (h : n ≤ m) : ((n : ℕ) : WithTop ℕ∞) ≤ ((m : ℕ) : WithTop ℕ∞) := by
  exact_mod_cast h
section Sums
private theorem le_add_one_mul_sqrt {x W B : ℝ} (hw : 0 ≤ W) (h : x ^ 2 ≤ W * B) : x ≤ (W + 1) * Real.sqrt B := by
  refine (Real.le_sqrt_of_sq_le h).trans ?_; rw [Real.sqrt_mul hw]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
  nlinarith [sq_nonneg W]
end Sums
open _root_.YangMills.Construction.Interpolation.ObservableSizes (JointSpace parameterList parameterList_length
  iteratedFDeriv_parameters_eq iteratedFDeriv_parameters_fderiv_eq)
section Forms
variable {F : BlockFrame} {k : ℕ}
abbrev bondSlot (k : ℕ) (b : FrameChordBond F) (e : EuclideanSpace ℝ (Fin 3)) : JointSpace F k :=
  variableDirection (Fin k → ℝ) (Pi.single b e)
variable (G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ) (V : F.GaugeField F.top)
  (η : StepVariable (finiteCells F)) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
theorem jointMixedDeriv_bonds_le {l : ℕ} {B : ℝ}
    (hs : ContDiffAt ℝ ((l + k : ℕ) : WithTop ℕ∞) (rotatedEval G V c X) (η, 0)) (b : Fin l → FrameChordBond F)
    (hB : ∀ u : Fin l → BondVector, (∀ i, ‖u i‖ = 1) → |jointMixedDeriv G η V b u c X| ≤ B) (v : Fin l → BondVector) :
    |jointMixedDeriv G η V b v c X| ≤ (∏ i, ‖v i‖) * B := by
  let M := iteratedFDeriv ℝ l (ParameterListDerivatives.sndJet (rotatedEval G V c X) 0
    (fun j : Fin k => Pi.single j 1)) η
  rw [ChartDisplacement.jointMixedDeriv_eq_sndJet G η V b v c X hs]
  apply UnitSphereBounds.norm_le_prod_of_unit_slots (g := fun u => M fun i => bondVariation (b i) (u i))
    (UnitSphereBounds.exists_unit_smul_of_unit (EuclideanSpace.single 0 1) (by simp))
  · intro r u
    have he : (fun i => (bondVariation (b i) (r i • u i) : StepVariable (finiteCells F))) =
        fun i => r i • bondVariation (b i) (u i) := by simp [bondVariation, Pi.single_smul]
    rw [he, M.map_smul_univ]
  · intro u hu; simpa only [ChartDisplacement.jointMixedDeriv_eq_sndJet G η V b u c X hs] using! hB u hu
end Forms
section Spans
theorem exp_le_exp_mul_exp {δ κ d S n : ℝ} (hκ : 0 < κ) (hr : 2 ^ 7 * κ ≤ δ) (hd : d ≤ S) (hn : n ≤ S)
    (hd0 : 0 ≤ d) (hn0 : 0 ≤ n) : Real.exp (-(δ * S)) ≤ Real.exp (-(δ / 2 * d)) * Real.exp (-(2 ^ 6 * κ * n)) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
  have hδ : 0 ≤ δ := by nlinarith
  have h1 : δ / 2 * d ≤ δ / 2 * S := mul_le_mul_of_nonneg_left hd (by positivity)
  have h2 : 2 ^ 6 * κ * n ≤ δ / 2 * S := mul_le_mul (by linarith) hn hn0 (by positivity); linarith only [h1, h2]
theorem exp_le_exp_of_rate {δ κ S n : ℝ} (hκ : 0 < κ) (hr : 2 ^ 7 * κ ≤ δ) (hn : n ≤ S) (hn0 : 0 ≤ n) :
    Real.exp (-(δ * S)) ≤ Real.exp (-(2 ^ 6 * κ * n)) := by
  simpa using exp_le_exp_mul_exp hκ hr (hn0.trans hn) hn le_rfl hn0
end Spans
-- Core
variable {F : BlockFrame}
structure TopData (s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm : ℝ) (m N : ℕ) (Kf : ℕ → ℝ) (Dk : ℕ → ℕ → ℝ)
    (V : F.GaugeField F.top) : Prop where
  nonempty : Nonempty (FrameChordBond F)
  ρ_pos : 0 < ρ
  κ_pos : 0 < κ
  rate_le : 2 ^ 10 * κ ≤ δ₂
  one_le_x : 1 ≤ x
  Ctω_nonneg : 0 ≤ Ct * ω
  x_Ctω_le_one : x * (Ct * ω) ≤ 1
  Cg_nonneg : 0 ≤ Cg
  Ch_nonneg : 0 ≤ Ch
  Dm_nonneg : 0 ≤ Dm
  Dk_le : ∀ l j, l ≤ 3 → j ≤ 3 → Dk l j ≤ Dm
  card_le : ∀ z : F.Cell, (cellChordBonds z).card ≤ N
  weight_sum_le : ∀ z : F.Cell, ∑ b : FrameChordBond F,
    Real.exp (-(δ₂ / 2 * (cellSupDist (enclosingCell b.1.1) z : ℝ))) ≤ Wt
  kernels : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → HasInterpolationKernels s a ρA κ κ₂ δ₂ x m Kf Dk V η
  slopeSmall : InterpolatedSlopeSmall s a ρA δ₂ Ct ω x m V
  gap_le : ∀ (η : StepVariable (finiteCells F)) (c₀ : F.Site F.top × Fin 4), (∀ b, ‖η b‖ < ρ) →
    c₀ ∈ innerBonds (finiteCells F) F.top → |haarGapExcess a x (interpolatedField s a ρA m V η) c₀| ≤ Cg
  haar_le : ∀ (η : StepVariable (finiteCells F)) (b : FrameChordBond F), (∀ b, ‖η b‖ < ρ) →
    |haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2)| ≤ Ch
variable {s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm : ℝ} {m N : ℕ} {Kf : ℕ → ℝ} {Dk : ℕ → ℕ → ℝ}
  {V : F.GaugeField F.top} {k : ℕ}
theorem energy_contDiffAt (hne : Nonempty (FrameChordBond F)) {ζ : StepVariable (finiteCells F)}
    (H : HasInterpolationKernels s a ρA κ κ₂ δ₂ x m Kf Dk V ζ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (rotatedEval (interpolatedEnergy s a ρA m) V c X) (ζ, 0) :=
  MixedDerivAlong.contDiffAt_rotatedEval n V _ ζ c X hne (fun l b u hl hu => (H.energy l k b u c X hl hu hX).1)
theorem gap_contDiffAt (hne : Nonempty (FrameChordBond F)) {ζ : StepVariable (finiteCells F)}
    (H : HasInterpolationKernels s a ρA κ κ₂ δ₂ x m Kf Dk V ζ)
    (c₀ : F.Site F.top × Fin 4) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (rotatedEval (contourHaarGap s a ρA x m c₀) V c X) (ζ, 0) :=
  MixedDerivAlong.contDiffAt_rotatedEval n V _ ζ c X hne
    (fun l b u hl hu => (H.gap c₀ l k b u c X (by omega) hu hX).1)
theorem haar_contDiffAt (hne : Nonempty (FrameChordBond F)) {ζ : StepVariable (finiteCells F)}
    (H : HasInterpolationKernels s a ρA κ κ₂ δ₂ x m Kf Dk V ζ)
    (b₀ : FrameChordBond F) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (rotatedEval (interpolatedHaarLogRatio s a ρA m b₀) V c X) (ζ, 0) :=
  MixedDerivAlong.contDiffAt_rotatedEval n V _ ζ c X hne
    (fun l b u hl hu => (H.haar b₀ l k b u c X (by omega) hu hX).1)
theorem smul_mem_ball {η : StepVariable (finiteCells F)} (hη : ∀ b, ‖η b‖ ≤ ρ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) : ∀ b, ‖(v • η) b‖ ≤ ρ := fun b => by
  exact (RayGradient.norm_smul_le_of_mem_unitInterval hv (η b)).trans (hη b)
theorem derivAlong_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : DerivAlongRules E ℝ)
    (f g : E → ℝ) (p : E) (l : List E) (hf : ContDiffAt ℝ (l.length : WithTop ℕ∞) f p) (hg : ContDiffAt ℝ
    (l.length : WithTop ℕ∞) g p) : derivAlong (fun q => f q - g q) l p = derivAlong f l p - derivAlong g l p := by
  have h := R.add f (fun q => (-1 : ℝ) • g q) p l hf (hg.const_smul (-1 : ℝ))
  rw [R.smul (-1) g p l hg] at h; simpa [sub_eq_add_neg] using h
theorem derivAlong_sub_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (a : ℝ) (l : List E) (hl : l ≠ []) : derivAlong (fun q => f q - a) l = derivAlong f l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons u l ih =>
    by_cases h : l = []
    · simp only [h, derivAlong, fderiv_sub_const]
    · simp only [derivAlong, ih h]
def gapTerm (s a ρA x : ℝ) (m : ℕ) (V : F.GaugeField F.top) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (c₀ : F.Site F.top × Fin 4) (p : JointSpace F k) : ℝ :=
  rotatedEval (contourHaarGap s a ρA x m c₀) V c X p - haarGap (a * x)
theorem exponent_expansion (hRay : RayGradientSumSmoothAndBounded)
    (hRead : cellExponentRotatedEvalStatement) (hne : Nonempty (FrameChordBond F))
    (hker : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ ρ) → HasInterpolationKernels s a ρA κ κ₂ δ₂ x m Kf Dk V η)
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (k : ℕ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (hη : ∀ b, ‖η b‖ ≤ ρ) (hX : AreUnitVectors X) (r : ℕ) :
    ContDiffAt ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X) (η, 0) ∧
    ∀ l : List (JointSpace F k), l.length ≤ r + 2 →
      derivAlong (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X) l (η, 0) =
        x * derivAlong (rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y)) l (η, 0) -
        (∑ c₀ ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
          derivAlong (gapTerm s a ρA x m V c X c₀) l (η, 0)) -
        ∑ b ∈ cellChordBonds Y, derivAlong (rotatedEval (interpolatedHaarLogRatio s a ρA m b) V c X) l (η, 0) := by
  have R := derivAlongRulesHold_proof.1 (JointSpace F k) ℝ
  have hs : ∀ v ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ContDiffAt ℝ (n : WithTop ℕ∞)
      (rotatedEval (interpolatedEnergy s a ρA m) V c X) (v • η, 0) := fun v hv n =>
    energy_contDiffAt hne (hker _ (smul_mem_ball hη hv)) c X hX n
  have hray : ContDiffAt ℝ ((r + 2 : ℕ) : WithTop ℕ∞)
      (rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y)) (η, 0) := by
    have := (hRay _ _ (Fin k → ℝ) (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y) η
      (List.replicate r (0 : Fin k → ℝ)) (fun v hv => hs v hv _)).1
    simpa [List.length_replicate] using this
  have e := (hRead.1 F s a ρA x m Y V η k c X fun v hv => hs v hv 1)
  have hg : ∀ n : ℕ, ContDiffAt ℝ (n : WithTop ℕ∞) (fun p => ∑ c₀ ∈ (innerBonds (finiteCells F) F.top).filter
      (fun c => c.1 = Y), gapTerm s a ρA x m V c X c₀ p) (η, 0) := fun n =>
    ContDiffAt.sum fun c₀ _ => (gap_contDiffAt hne (hker _ hη) c₀ c X hX n).sub (contDiffAt_const (c := haarGap (a * x)))
  have hh (n : ℕ) : ContDiffAt ℝ (n : WithTop ℕ∞) (fun p => ∑ b ∈ cellChordBonds Y,
      rotatedEval (interpolatedHaarLogRatio s a ρA m b) V c X p) (η, 0) :=
    ContDiffAt.sum fun b _ => haar_contDiffAt hne (hker _ hη) b c X hX n
  have hx : ContDiffAt ℝ ((r + 2 : ℕ) : WithTop ℕ∞) (fun p => x * rayGradientSum
    (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y) p) (η, 0) := contDiffAt_const.mul hray
  refine ⟨((hx.sub (hg _)).sub (hh _)).congr_of_eventuallyEq e, fun l hl => ?_⟩
  have hlen : ((l.length : ℕ) : WithTop ℕ∞) ≤ ((r + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hl
  rw [(R.congr _ _ _ l e).self_of_nhds]
  have e2 := derivAlong_sub R _ _ (η, 0) l ((hx.of_le hlen).sub (hg _)) (hh _)
  have e3 := derivAlong_sub R _ _ (η, 0) l (hx.of_le hlen) (hg _)
  have e4 := R.smul x (rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y))
    (η, 0) l (hray.of_le hlen)
  simp only [smul_eq_mul] at e4
  have e5 := MovingField.derivAlong_finset_sum R ((innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y))
    (gapTerm s a ρA x m V c X) (η, 0) l (fun c₀ _ => (gap_contDiffAt hne (hker _ hη) c₀ c X hX _).sub (contDiffAt_const (c := haarGap (a * x))))
  have e6 := MovingField.derivAlong_finset_sum R (cellChordBonds Y) (fun b => rotatedEval
    (interpolatedHaarLogRatio s a ρA m b) V c X) (η, 0) l (fun b _ => haar_contDiffAt hne (hker _ hη) b c X hX _)
  change derivAlong (fun p => x *
    rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y) p -
    (∑ c₀ ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y), gapTerm s a ρA x m V c X c₀ p) -
    ∑ b ∈ cellChordBonds Y, rotatedEval (interpolatedHaarLogRatio s a ρA m b) V c X p) l (η, 0) = _
  rw [e2, e3, e4, e5, e6]
theorem energy_first_deriv_le (hL : DerivAlongRulesHold)
    (hRead : cellExponentRotatedEvalStatement) (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V)
    (hk : k ≤ 3) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
    (b : FrameChordBond F) (e : EuclideanSpace ℝ (Fin 3)) :
    |derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X) (parameterList F k ++ [bondSlot k b e]) (0, 0)| ≤
      ‖e‖ * (Ct * ω * Real.exp (-(δ₂ / 8 * (bondListDistance (enclosingCell b.1.1) c : ℝ)))) := by
  have R := hL.1 (JointSpace F k) ℝ
  have h0 (b : FrameChordBond F) : ‖(0 : StepVariable (finiteCells F)) b‖ ≤ ρ := by simpa using D.ρ_pos.le
  have hsm := fun n : ℕ => energy_contDiffAt D.nonempty (D.kernels 0 h0) c X hX n
  rw [← Real.norm_eq_abs, mul_comm ‖e‖]
  refine UnitSphereBounds.norm_le (g := fun e => derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X)
    (parameterList F k ++ [bondSlot k b e]) (0, 0)) ?_ ?_ e
  · intro r e
    have := R.smul_slot (rotatedEval (interpolatedEnergy s a ρA m) V c X) (0, 0) (parameterList F k) [] r
      (bondSlot k b e) (hsm _)
    simpa [bondSlot, variableDirection, Pi.single_smul] using this
  · intro u hu; rw [Real.norm_eq_abs]
    have hd := D.slopeSmall.deriv_decay b.1 b.2 (toImaginary u) (by rw [ExponentBoundSteps.norm_toImaginary, hu]) k c X hk hX
    have hev : ∀ᶠ τ in 𝓝 (0 : Fin k → ℝ), interpolatedSlope s a ρA m b.1 (toImaginary u)
        (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V) =
        derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X) [bondSlot k b u] (0, τ) := by
      have hc : Filter.Tendsto (fun τ : Fin k → ℝ => ((0 : StepVariable (finiteCells F)), τ)) (𝓝 0)
          (𝓝 (0, 0)) :=
        (by fun_prop : Continuous fun τ : Fin k → ℝ => ((0 : StepVariable (finiteCells F)), τ)).tendsto 0
      filter_upwards [hc.eventually ((hsm 1).eventually (by simp))] with τ hτ
      exact hRead.2 F s a ρA m k V c X τ b u (hτ.differentiableAt (by simp))
    have e1 := Filter.EventuallyEq.iteratedFDeriv ℝ (show _ =ᶠ[𝓝 (0 : Fin k → ℝ)] _ from hev) k
    have e2 := iteratedFDeriv_parameters_eq hL (derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X)
      [bondSlot k b u]) 0 ((hL.1 _ ℝ).contDiffAt _ _ k _ (hsm _))
    rwa [(hL.1 _ ℝ).append, ← e2, ← e1.self_of_nhds]
private theorem energy_bonds_le (hL : DerivAlongRulesHold)
    (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V) (hk : k ≤ 3)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
    (ζ : StepVariable (finiteCells F)) (hζ : ∀ b, ‖ζ b‖ ≤ ρ)
    {l : ℕ} (hl : 2 ≤ l) (hl' : l ≤ 3) (b : Fin l → FrameChordBond F) (e : Fin l → BondVector) :
    |derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X)
        (pointDirections b e ++ parameterList F k) (ζ, 0)| ≤
      (∏ i, ‖e i‖) * (Dm * Real.exp (-(δ₂ * (cellSetDiameter (∅ ∪ chordBondCells b ∪ topBondCells c) : ℝ)))) := by
  have hs := energy_contDiffAt D.nonempty (D.kernels ζ hζ) c X hX (l + k)
  rw [← MixedDerivAlong.jointMixedDeriv_eq_derivAlong hL V _ ζ k c X l b e hs]
  refine jointMixedDeriv_bonds_le _ V ζ c X hs b (fun u hu => ?_) e
  exact ((D.kernels ζ hζ).energy l k b u c X hl hu hX).2.trans
    (mul_le_mul_of_nonneg_right (D.Dk_le l k hl' hk) (Real.exp_pos _).le)
theorem energy_second_deriv_le (hL : DerivAlongRulesHold)
    (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V) (hk : k ≤ 3)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
    (ζ : StepVariable (finiteCells F)) (hζ : ∀ b, ‖ζ b‖ ≤ ρ) (b b' : FrameChordBond F)
    (e e' : EuclideanSpace ℝ (Fin 3)) : |derivAlong (rotatedEval (interpolatedEnergy s a ρA m) V c X)
        (bondSlot k b' e' :: (parameterList F k ++ [bondSlot k b e])) (ζ, 0)| ≤
      ‖e‖ * ‖e'‖ * (Dm * Real.exp (-(δ₂ * (cellSetDiameter (∅ ∪ chordBondCells ![b', b] ∪ topBondCells c) : ℝ)))) := by
  have R := hL.1 (JointSpace F k) ℝ
  have hsm := fun n : ℕ => energy_contDiffAt D.nonempty (D.kernels ζ hζ) c X hX n
  have hp : (bondSlot k b' e' :: (parameterList F k ++ [bondSlot k b e])).Perm
    (bondSlot k b' e' :: bondSlot k b e :: parameterList F k) := List.Perm.cons _ (List.perm_append_singleton _ _)
  rw [R.perm _ _ _ _ hp (hsm _)]
  simpa [pointDirections, bondSlot, List.ofFn_succ, Fin.prod_univ_succ, mul_assoc, mul_left_comm, mul_comm]
    using energy_bonds_le hL D hk c X hX ζ hζ le_rfl (by decide) ![b', b] ![e', e]
theorem enclosingCell_of_mem {Y : F.Cell} {b : FrameChordBond F} (hb : b ∈ cellChordBonds Y) :
    enclosingCell b.1.1 = Y := by simpa [cellChordBonds] using hb
theorem mem_topBondCells {P : Finset F.Cell} {k : ℕ} {c : Fin k → F.Site F.top × Fin 4} (l : Fin k) :
    (c l).1 ∈ P ∪ topBondCells c := by
  simp only [topBondCells, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inr ⟨l, rfl⟩
theorem mem_chordBondCells {P R : Finset F.Cell} {l : ℕ} {b : Fin l → (FrameChordBond F)}
    (i : Fin l) : enclosingCell (b i).1.1 ∈ P ∪ chordBondCells b ∪ R := by
  simp only [chordBondCells, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨i, rfl⟩)
private theorem mem_chordPair_cells (c : Fin k → F.Site F.top × Fin 4) (b b' : FrameChordBond F) :
    enclosingCell b'.1.1 ∈ (∅ ∪ chordBondCells ![b', b] ∪ topBondCells c : Finset F.Cell) ∧
    enclosingCell b.1.1 ∈ (∅ ∪ chordBondCells ![b', b] ∪ topBondCells c : Finset F.Cell) :=
  ⟨by simpa using mem_chordBondCells (P := ∅) (R := topBondCells c) (b := ![b', b]) 0,
   by simpa using mem_chordBondCells (P := ∅) (R := topBondCells c) (b := ![b', b]) 1⟩
private theorem gap_and_haar_bounds (hL : DerivAlongRulesHold)
    (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V)
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < ρ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X)
    {l : ℕ} (b : Fin l → FrameChordBond F) (u : Fin l → BondVector) (hu : ∀ i, ‖u i‖ = 1)
    (hl : l ≤ 3) (hk : k ≤ 3) {d : ℝ} (hd : 0 ≤ d) (hz : l + k = 0 → d = 0)
    (hspan : ∀ {P : Finset F.Cell}, Y ∈ P → (∀ i, enclosingCell (b i).1.1 ∈ P) →
      (∀ i, (c i).1 ∈ P) → d ≤ cellSetDiameter P) :
    |∑ c₀ ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      derivAlong (gapTerm s a ρA x m V c X c₀) (parameterList F k ++ pointDirections b u) (η, 0)| ≤
        4 * ((if l = 0 then Cg + Dm else Dm) * Real.exp (-(2 ^ 6 * κ * d))) ∧
    |∑ b₀ ∈ cellChordBonds Y, derivAlong (rotatedEval (interpolatedHaarLogRatio s a ρA m b₀) V c X)
      (parameterList F k ++ pointDirections b u) (η, 0)| ≤
        N * ((if l = 0 then Ch + Dm else Dm) * Real.exp (-(2 ^ 6 * κ * d))) := by
  have R := hL.1 (JointSpace F k) ℝ; have hηc (b) := (hη b).le
  let vs := parameterList F k ++ pointDirections b u
  have hlen : vs.length = l + k := by simp [vs, parameterList_length, pointDirections, Nat.add_comm]
  have bound {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
      (g : JointSpace F k → ℝ) {Z : F.Cell} (hZ : Z = Y) {B : ℝ} (hB : 0 ≤ B) (hvalue : |g (η, 0)| ≤ B)
      (hderiv : vs ≠ [] → derivAlong g vs (η, 0) = derivAlong (rotatedEval G V c X) vs (η, 0))
      (hs : ContDiffAt ℝ ((l + k : ℕ) : WithTop ℕ∞) (rotatedEval G V c X) (η, 0))
      (hkernel : 1 ≤ l + k → HasDecayingKernelAt G (Dk l k) (2 ^ 8 * κ) {Z} η V b u c X) :
      |derivAlong g vs (η, 0)| ≤ (if l = 0 then B + Dm else Dm) * Real.exp (-(2 ^ 6 * κ * d)) := by
    rcases Nat.eq_zero_or_pos (l + k) with h | h
    · rw [List.length_eq_zero_iff.mp (hlen.trans h), if_pos (show l = 0 by omega), hz h]
      simpa [derivAlong] using hvalue.trans (le_add_of_nonneg_right D.Dm_nonneg)
    have hdist : d ≤ cellSetDiameter ({Z} ∪ chordBondCells b ∪ topBondCells c) :=
      hspan (by simp [hZ]) (mem_chordBondCells (P := {Z}) (R := topBondCells c))
        (fun i => mem_topBondCells i)
    have he := R.perm (rotatedEval G V c X) (η, 0) vs (pointDirections b u ++ parameterList F k)
      List.perm_append_comm (by rw [hlen]; exact hs)
    rw [hderiv (List.length_pos_iff.1 (by rw [hlen]; exact h)), he,
      ← MixedDerivAlong.jointMixedDeriv_eq_derivAlong hL V G η k c X l b u hs]
    have hD : Dm ≤ (if l = 0 then B + Dm else Dm) := by split <;> linarith
    exact (hkernel h).2.trans (mul_le_mul ((D.Dk_le l k hl hk).trans hD)
      (exp_le_exp_of_rate (δ := 2 ^ 8 * κ) D.κ_pos (by linarith [D.κ_pos]) hdist hd)
      (Real.exp_pos _).le (D.Dm_nonneg.trans hD))
  have hnn {B : ℝ} (hB : 0 ≤ B) : 0 ≤ (if l = 0 then B + Dm else Dm) * Real.exp (-(2 ^ 6 * κ * d)) :=
    mul_nonneg (by split <;> linarith [D.Dm_nonneg]) (Real.exp_pos _).le
  constructor
  · refine CellCounting.abs_sum_le_mul_of_card_le (by exact_mod_cast card_innerBonds_at_cell_le Y)
      (hnn D.Cg_nonneg) fun c₀ hc₀ => ?_
    exact bound (gapTerm s a ρA x m V c X c₀) (Finset.mem_filter.1 hc₀).2 D.Cg_nonneg (by
      simpa only [gapTerm, rotatedEval, contourHaarGap, haarGapExcess, TopVariation.leftTranslate_bondSpread_zero] using
        D.gap_le η c₀ hη (Finset.mem_filter.1 hc₀).1)
      (fun hl => congrFun (derivAlong_sub_const (rotatedEval (contourHaarGap s a ρA x m c₀) V c X)
        (haarGap (a * x)) vs hl) (η, 0))
      (gap_contDiffAt D.nonempty (D.kernels η hηc) c₀ c X hX _) (fun h => (D.kernels η hηc).gap c₀ l k b u c X h hu hX)
  · refine CellCounting.abs_sum_le_mul_of_card_le (by exact_mod_cast D.card_le Y) (hnn D.Ch_nonneg) fun b₀ hb₀ => ?_
    exact bound (rotatedEval (interpolatedHaarLogRatio s a ρA m b₀) V c X) (enclosingCell_of_mem hb₀) D.Ch_nonneg (by
      simpa only [rotatedEval, interpolatedHaarLogRatio, TopVariation.leftTranslate_bondSpread_zero] using D.haar_le η b₀ hη)
      (fun _ => rfl) (haar_contDiffAt D.nonempty (D.kernels η hηc) b₀ c X hX _)
      (fun h => (D.kernels η hηc).haar b₀ l k b u c X h hu hX)
private def rayFirstDecay (Ct ω δ₂ : ℝ) (c : Fin k → F.Site F.top × Fin 4) (b : FrameChordBond F) : ℝ :=
  Ct * ω * Real.exp (-(δ₂ / 8 * (bondListDistance (enclosingCell b.1.1) c : ℝ)))
private def raySecondDecay (Dm δ₂ : ℝ) (c : Fin k → F.Site F.top × Fin 4) (b b' : FrameChordBond F) : ℝ :=
  Dm * Real.exp (-(δ₂ * (cellSetDiameter (∅ ∪ chordBondCells ![b', b] ∪ topBondCells c) : ℝ)))
private theorem abs_sub_sub_le (u v w : ℝ) : |u - v - w| ≤ |u| + |v| + |w| :=
  (abs_sub (u - v) w).trans (add_le_add (abs_sub u v) le_rfl)

/-- The constant and linear contributions to the ray and both density
corrections are absorbed by the same affine majorant. -/
private theorem ray_with_corrections {u x a b c A B C E v w z : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : A + B ≤ C) (ha : |v| ≤ a) (hb : |w| ≤ b) (hz : |z| ≤ c) (h : x * a + b + c ≤ (A * u + B) * E) :
    |x * v - w - z| ≤ C * (u + 1) * E := by
  refine (abs_sub_sub_le _ _ _).trans ?_; rw [abs_mul, abs_of_nonneg hx]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hx) hb) hz).trans
    (h.trans (mul_le_mul_of_nonneg_right ?_ hE))
  rw [mul_add, mul_one]
  exact add_le_add (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hB).trans hc) hu)
    ((le_add_of_nonneg_left hA).trans hc)

variable (hL : DerivAlongRulesHold)
variable (hRay : RayGradientSumSmoothAndBounded) (hRead : cellExponentRotatedEvalStatement)
variable (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V)
private def rayMass (δ : ℝ) (Y : F.Cell) (η : StepVariable (finiteCells F)) : ℝ :=
  ∑ b : FrameChordBond F, ‖η b‖ * Real.exp (-(δ / 2 * (cellSupDist (enclosingCell b.1.1) Y : ℝ)))

include D in
private theorem ray_mass_bounds (Y : F.Cell) (η : StepVariable (finiteCells F)) : (∑ b ∈ cellChordBonds Y,
    ‖η b‖) ^ 2 ≤ (N : ℝ) * localSqNorm κ Y η ∧ rayMass δ₂ Y η ^ 2 ≤ Wt * localSqNorm κ Y η := by
  let d (b : FrameChordBond F) := (cellSupDist (enclosingCell b.1.1) Y : ℝ)
  have bound (S : Finset (FrameChordBond F)) (w : FrameChordBond F → ℝ) (W : ℝ)
      (hw : ∀ b ∈ S, 0 ≤ w b) (hm : ∀ b ∈ S, w b ≤ Real.exp (-(2 ^ 6 * κ * d b))) (hs : ∑ b ∈ S, w b ≤ W) :
      (∑ b ∈ S, w b * ‖η b‖) ^ 2 ≤ W * localSqNorm κ Y η := by
    refine (FinitePowerEstimates.weighted_sum_sq_le S w (fun b => ‖η b‖) hw hs).trans
      (mul_le_mul_of_nonneg_left ?_ ((Finset.sum_nonneg hw).trans hs))
    refine (Finset.sum_le_sum (fun b hb => mul_le_mul_of_nonneg_right (hm b hb) (sq_nonneg _))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  constructor
  · simpa only [one_mul] using bound (cellChordBonds Y) (fun _ => 1) N (fun _ _ => zero_le_one)
      (fun b hb => by simp [d, enclosingCell_of_mem hb, BlockLines.cellSupDist_self])
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast D.card_le Y)
  · have hg : 2 ^ 6 * κ ≤ δ₂ / 2 := by linarith [D.κ_pos, D.rate_le]
    simpa only [rayMass, d, mul_comm] using
      bound Finset.univ (fun b => Real.exp (-(δ₂ / 2 * d b))) Wt (fun _ _ => (Real.exp_pos _).le)
        (fun b _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))))
        (D.weight_sum_le Y)

include D in
private theorem ray_decay (Y : F.Cell) (c : Fin k → F.Site F.top × Fin 4)
    (η : StepVariable (finiteCells F)) {B : ℕ} (hB : B ≤ bondSpanWithCell Y Y c) (b : FrameChordBond F)
    (hb : b ∈ cellChordBonds Y) : rayFirstDecay Ct ω δ₂ c b + ∑ b', ‖η b'‖ * raySecondDecay Dm δ₂ c b b' ≤
    Ct * ω * Real.exp (-(2 ^ 6 * κ * (B : ℝ))) + Dm * Real.exp (-(2 ^ 6 * κ * (B : ℝ))) * rayMass δ₂ Y η := by
  have hκ := D.κ_pos; refine add_le_add ?_ ?_
  · simp only [rayFirstDecay, enclosingCell_of_mem hb]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) D.Ctω_nonneg
    have hR : (B : ℝ) ≤ 2 * (bondListDistance Y c : ℝ) := by
      suffices h : B ≤ 2 * bondListDistance Y c by exact_mod_cast h
      refine hB.trans (bondSpan_le_twice_of_radius PatchLocality.cellSupDist_comm
        PatchLocality.cellSupDist_triangle fun i => ?_)
      refine Fin.cases (by simp [siteSupDist]) (fun j => ?_) i
      exact Finset.le_sup (f := fun l => cellSupDist Y (c l).1) (Finset.mem_univ j)
    nlinarith [D.rate_le, mul_le_mul_of_nonneg_left hR hκ.le,
      mul_le_mul_of_nonneg_right D.rate_le (Nat.cast_nonneg (α := ℝ) (bondListDistance Y c))]
  · rw [rayMass, Finset.mul_sum]; refine Finset.sum_le_sum fun b' _ => ?_
    rw [mul_left_comm (Dm * _)]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    obtain ⟨m1, m2⟩ := mem_chordPair_cells c b b'; rw [enclosingCell_of_mem hb] at m2
    rw [raySecondDecay, mul_assoc, mul_comm (Real.exp _) (Real.exp _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp_mul_exp hκ (by linarith [D.rate_le]) ?_ ?_
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) D.Dm_nonneg
    · exact_mod_cast Interpolation.cellSupDist_le_cellSetDiameter m1 m2
    · exact_mod_cast hB.trans (ColdStepAtMirrorFrames.bondSpanWithCell_le_diameter m2 m2 fun l => mem_topBondCells l)
include hL hRay hRead D in
private theorem energyRayGradientBounds (hk : k ≤ 3) (Y : F.Cell) (η : StepVariable (finiteCells F))
    (hη : ∀ b, ‖η b‖ ≤ ρ) (c : Fin k → F.Site F.top × Fin 4)
    (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) :
    RayGradientBounds (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y)
      η (parameterBasis k) (rayFirstDecay Ct ω δ₂ c) (raySecondDecay Dm δ₂ c) :=
  (hRay _ _ (Fin k → ℝ) (rotatedEval (interpolatedEnergy s a ρA m) V c X) (cellChordBonds Y) η
    (parameterBasis k) (fun v hv => energy_contDiffAt D.nonempty (D.kernels _ (smul_mem_ball hη hv)) c X hX _)).2.1
    _ _ (fun _ _ => mul_nonneg D.Dm_nonneg (Real.exp_pos _).le)
    (fun b e => energy_first_deriv_le hL hRead D hk c X hX b e)
    (fun v hv b b' e e' => energy_second_deriv_le hL D hk c X hX (v • η) (smul_mem_ball hη hv) b b' e e')
include hL hRay hRead D in
theorem deriv_top_le {C : ℝ} (hC : (N : ℝ) * ρ + (Wt + N) / 2 * Dm + 4 * (Cg + Dm) + N * (Ch + Dm) ≤ C) (hk : k ≤ 3)
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < ρ)
    (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) :
    |bondDeriv (fun V' => interpolatedBlockExponent s a ρA x m Y V' η) V c X| ≤
      C * (x * localSqNorm κ Y η + 1) * Real.exp (-(2 ^ 6 * κ * (bondSpan Y c : ℝ))) := by
  have hηc (b) : ‖η b‖ ≤ ρ := (hη b).le
  obtain ⟨hΨ, hexp⟩ := exponent_expansion hRay hRead D.nonempty D.kernels Y η k c X hηc hX k
  have e0 : bondDeriv (fun V' => interpolatedBlockExponent s a ρA x m Y V' η) V c X =
      derivAlong (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X)
        (parameterList F k) (η, 0) :=
    iteratedFDeriv_parameters_eq hL _ η (hΨ.of_le (coe_le_coe_of_le (by omega)))
  rw [e0, hexp (parameterList F k) (by simp [parameterList_length])]
  set E := Real.exp (-(2 ^ 6 * κ * (bondSpan Y c : ℝ))) with hE; have hE0 : 0 < E := Real.exp_pos _
  set Q := cellChordBonds Y with hQ
  have hval := (energyRayGradientBounds hL hRay hRead D hk Y η hηc c X hX).value_le
  have hx0 := zero_le_one.trans D.one_le_x; have hρ := D.ρ_pos
  have hW0 := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (D.weight_sum_le Y)
  have hsq0 := ObservableSizes.localSqNorm_nonneg κ Y η
  let A := ∑ b ∈ Q, ‖η b‖; let B := rayMass δ₂ Y η
  have hmass : A ≤ N * ρ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (D.card_le Y)) hρ.le)
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul Q _ _ (fun b _ => hηc b)
  have hAB : A * B ≤ (Wt + N) / 2 * localSqNorm κ Y η := by
    obtain ⟨h₁, h₂⟩ := ray_mass_bounds D Y η; change A ^ 2 ≤ (N : ℝ) * localSqNorm κ Y η at h₁
    change B ^ 2 ≤ Wt * localSqNorm κ Y η at h₂; nlinarith only [h₁, h₂, sq_nonneg (A - B)]
  have h3 : |derivAlong (rayGradientSum (rotatedEval (interpolatedEnergy s a ρA m) V c X) Q)
      (parameterList F k) (η, 0)| ≤ N * (ρ * (Ct * ω * E)) + Dm * E * ((Wt + N) / 2 * localSqNorm κ Y η) := by
    refine hval.trans (le_trans (b := A * (Ct * ω * E + Dm * E * B)) ?_ ?_)
    · unfold A; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (ray_decay D Y c η (bondSpanWithCell_bounds Y Y c).1 b hb) (norm_nonneg _)
    · rw [mul_add, mul_left_comm A (Dm * E), ← mul_assoc (N : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_right hmass (mul_nonneg D.Ctω_nonneg hE0.le))
        (mul_le_mul_of_nonneg_left hAB (mul_nonneg D.Dm_nonneg hE0.le))
  obtain ⟨hG, hH⟩ := gap_and_haar_bounds hL D Y η hη c X hX Fin.elim0 Fin.elim0
    (fun i : Fin 0 => i.elim0) (by omega) hk (Nat.cast_nonneg (bondSpan Y c))
    (fun h => by
      have hk0 : k = 0 := by omega
      subst k
      simp [bondSpan])
    (fun hY _ hc => by exact_mod_cast Interpolation.bondSpan_le_cellSetDiameter hY hc)
  simp [pointDirections] at hG hH
  have h6 : x * (N * (ρ * (Ct * ω * E))) ≤ N * ρ * E := by
    nlinarith [mul_le_mul_of_nonneg_right D.x_Ctω_le_one (show 0 ≤ N * ρ * E by positivity)]
  have hP0 : 0 ≤ (Wt + N) / 2 * Dm := mul_nonneg (by positivity) D.Dm_nonneg
  have hR0 : 0 ≤ (N : ℝ) * ρ + 4 * (Cg + Dm) + N * (Ch + Dm) := by
    have := D.Cg_nonneg; have := D.Ch_nonneg; have := D.Dm_nonneg; positivity
  refine ray_with_corrections hx0 (mul_nonneg hx0 hsq0) hE0.le hP0 hR0 (by linarith only [hC]) h3 hG hH ?_
  rw [mul_add x]; refine (add_le_add (add_le_add (add_le_add h6 le_rfl) le_rfl) le_rfl).trans_eq ?_
  rw [hE]; ring!
include hL hRay hRead D in
theorem deriv_top_partial_le {C : ℝ} (hC : Dm * (N + 1) + 1 + Dm * (Wt + 1) + 4 * Dm + N * Dm ≤ C) (hk : k ≤ 3)
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (b₀ : FrameChordBond F) (e : BondVector)
    (hη : ∀ b, ‖η b‖ < ρ) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
    (hX : AreUnitVectors X) (he : ‖e‖ = 1) :
    |bondDeriv (fun V' => bondPartialDeriv (interpolatedBlockExponent s a ρA x m Y V') b₀ η e) V c X| ≤
      C * (x * Real.sqrt (localSqNorm κ Y η) + 1) *
        Real.exp (-(2 ^ 6 * κ * (bondSpanWithCell Y (enclosingCell b₀.1.1) c : ℝ))) := by
  have hηc (b) : ‖η b‖ ≤ ρ := (hη b).le
  obtain ⟨hΨ, hexp⟩ := exponent_expansion hRay hRead D.nonempty D.kernels Y η k c X hηc hX k
  have e0 : bondDeriv (fun V' => bondPartialDeriv (interpolatedBlockExponent s a ρA x m Y V') b₀ η e) V c X =
      derivAlong (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X)
        (parameterList F k ++ [bondSlot k b₀ e]) (η, 0) := by
    simpa only [bondDeriv, bondPartialDeriv, rotatedEval, bondSlot, bondVariation, variableDirection]
      using iteratedFDeriv_parameters_fderiv_eq hL
        (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X)
        η (bondVariation b₀ e) (hΨ.of_le (coe_le_coe_of_le (by omega)))
  rw [e0, hexp _ (by simp [parameterList_length])]
  set E := Real.exp (-(2 ^ 6 * κ * (bondSpanWithCell Y (enclosingCell b₀.1.1) c : ℝ))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set Q := cellChordBonds Y with hQ; set Ad := rayFirstDecay Ct ω δ₂ c with hAd
  set Dd := raySecondDecay Dm δ₂ c with hDd
  have hval := (energyRayGradientBounds hL hRay hRead D hk Y η hηc c X hX).deriv_le b₀ e
  rw [he, one_mul] at hval
  have hκ := D.κ_pos
  have hr7 : 2 ^ 7 * κ ≤ δ₂ :=
    (mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 7 ≤ 2 ^ 10 by norm_num) hκ.le).trans D.rate_le
  have hx0 : 0 ≤ x := zero_le_one.trans D.one_le_x; obtain ⟨hA₀, hB₀⟩ := ray_mass_bounds D Y η
  set r := Real.sqrt (localSqNorm κ Y η) with hr; have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hW0 : 0 ≤ Wt := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (D.weight_sum_le Y)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : ∑ b ∈ Q, ‖η b‖ * Dd b b₀ ≤ Dm * E * (((N : ℝ) + 1) * r) := by
    have hs1 := le_add_one_mul_sqrt hN0 hA₀
    have hb1 (b) (hb : b ∈ Q) : ‖η b‖ * Dd b b₀ ≤ Dm * E * ‖η b‖ := by
      obtain ⟨m1, m2⟩ := mem_chordPair_cells c b b₀; rw [enclosingCell_of_mem hb] at m2
      have h3 := exp_le_exp_of_rate hκ hr7 (show (bondSpanWithCell Y (enclosingCell b₀.1.1) c : ℝ) ≤
        (cellSetDiameter (∅ ∪ chordBondCells ![b₀, b] ∪ topBondCells c) : ℝ) by
          exact_mod_cast ColdStepAtMirrorFrames.bondSpanWithCell_le_diameter m2 m1 fun l => mem_topBondCells l) (Nat.cast_nonneg _)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 D.Dm_nonneg) (norm_nonneg _)
    refine (Finset.sum_le_sum hb1).trans ?_
    simpa only [← Finset.mul_sum] using! mul_le_mul_of_nonneg_left hs1 (mul_nonneg D.Dm_nonneg hE0.le)
  have h2 : (if b₀ ∈ Q then Ad b₀ + ∑ b', ‖η b'‖ * Dd b₀ b' else 0) ≤ Ct * ω * E + Dm * E * ((Wt + 1) * r) := by
    have hnn : 0 ≤ Ct * ω * E + Dm * E * ((Wt + 1) * r) := by
      have := D.Ctω_nonneg; have := D.Dm_nonneg; positivity
    split_ifs with hb0
    · have hY := enclosingCell_of_mem hb0
      exact (ray_decay D Y c η (B := bondSpanWithCell Y (enclosingCell b₀.1.1) c)
        (by simp [hY]) b₀ hb0).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (le_add_one_mul_sqrt hW0 hB₀) (mul_nonneg D.Dm_nonneg hE0.le)))
    · exact hnn
  have h3 := hval.trans (add_le_add h1 h2)
  obtain ⟨hG, hH⟩ := gap_and_haar_bounds hL D Y η hη c X hX ![b₀] ![e]
    (fun i => by fin_cases i; exact he) (by omega) hk
    (Nat.cast_nonneg (bondSpanWithCell Y (enclosingCell b₀.1.1) c)) (by omega)
    (fun hY hb hc => by exact_mod_cast ColdStepAtMirrorFrames.bondSpanWithCell_le_diameter hY (hb 0) hc)
  simp [pointDirections, List.ofFn_succ] at hG hH
  have hDm := D.Dm_nonneg; have hA₁ : 0 ≤ Dm * (N + 1) + Dm * (Wt + 1) := by positivity
  have hB₁ : 0 ≤ 1 + 4 * Dm + N * Dm := by positivity
  refine ray_with_corrections hx0 (mul_nonneg hx0 hr0) hE0.le hA₁ hB₁ (by linarith only [hC]) h3 hG hH ?_
  nlinarith only [mul_le_mul_of_nonneg_right D.x_Ctω_le_one hE0.le]

theorem max_cellSupDist_le_diameter {P : Finset F.Cell} {Y u v : F.Cell} (hY : Y ∈ P) (hu : u ∈ P) (hv : v ∈ P) :
    max (cellSupDist Y u : ℝ) (max (cellSupDist Y v : ℝ) (cellSupDist u v : ℝ)) ≤ (cellSetDiameter P : ℝ) := by
  exact_mod_cast max_le (Interpolation.cellSupDist_le_cellSetDiameter hY hu)
    (max_le (Interpolation.cellSupDist_le_cellSetDiameter hY hv) (Interpolation.cellSupDist_le_cellSetDiameter hu hv))
include hL hRay hRead D in
theorem second_deriv_le {C : ℝ} (hC : (N : ℝ) * ρ * Dm + 2 * Dm + 4 * Dm + N * Dm ≤ C)
    (Y : F.Cell) (η : StepVariable (finiteCells F)) (b b' : FrameChordBond F)
    (e e' : BondVector) (hη : ∀ b, ‖η b‖ < ρ) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    |secondDerivAlong (interpolatedBlockExponent s a ρA x m Y V) η (bondVariation b e) (bondVariation b' e')| ≤
      C * x * Real.exp (-(2 ^ 6 * κ * max (cellSupDist Y (enclosingCell b.1.1) : ℝ)
        (max (cellSupDist Y (enclosingCell b'.1.1) : ℝ)
          (cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1) : ℝ)))) := by
  have hηc (b) : ‖η b‖ ≤ ρ := (hη b).le
  set c : Fin 0 → F.Site F.top × Fin 4 := Fin.elim0 with hc
  set X : Fin 0 → imaginaryQuaternions := Fin.elim0 with hXd
  have hX : AreUnitVectors X := fun i => i.elim0
  have hl : parameterList F 0 = [] := by simp [parameterDirections, parameterBasis]
  obtain ⟨hΨ, hexp⟩ := exponent_expansion hRay hRead D.nonempty D.kernels Y η 0 c X hηc hX 0
  have e0 : secondDerivAlong (interpolatedBlockExponent s a ρA x m Y V) η (bondVariation b e)
      (bondVariation b' e') = derivAlong (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X)
        [bondSlot 0 b' e', bondSlot 0 b e] (η, 0) := by
    have h1 := derivAlong_fst_slice hL (rotatedEval (fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) V c X) η
      0 [bondVariation b' e', bondVariation b e] (by simpa using hΨ)
    simpa only [rotatedEval, TopVariation.leftTranslate_bondSpread_zero] using! h1
  rw [e0, hexp _ (by simp)]
  set M : ℝ := max (cellSupDist Y (enclosingCell b.1.1) : ℝ) (max (cellSupDist Y (enclosingCell b'.1.1) : ℝ)
      (cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1) : ℝ)) with hM
  have hM0 : 0 ≤ M := le_max_of_le_left (Nat.cast_nonneg _)
  set E := Real.exp (-(2 ^ 6 * κ * M)) with hE; have hE0 : 0 < E := Real.exp_pos _
  set Q := cellChordBonds Y with hQ; set Dd := raySecondDecay Dm δ₂ c with hDd
  set Hh : (FrameChordBond F) → (FrameChordBond F) → (FrameChordBond F) → ℝ :=
    fun b b' b'' => Dm * Real.exp (-(δ₂ * (cellSetDiameter (∅ ∪ chordBondCells ![b'', b', b] ∪
      topBondCells c) : ℝ))) with hHh
  have hDd0 (b b') : 0 ≤ Dd b b' := mul_nonneg D.Dm_nonneg (Real.exp_pos _).le
  have hHh0 (b b' b'') : 0 ≤ Hh b b' b'' := mul_nonneg D.Dm_nonneg (Real.exp_pos _).le
  have hval := (hRay _ _ (Fin 0 → ℝ) (rotatedEval (interpolatedEnergy s a ρA m) V c X) Q η (parameterBasis 0)
    (fun v hv => energy_contDiffAt D.nonempty (D.kernels _ (smul_mem_ball hηc hv)) c X hX _)).2.2
    (by simp [parameterBasis]) Dd Hh hDd0 hHh0
    (fun v hv b b' e e' => by
      simpa only [hl] using! energy_second_deriv_le hL D (Nat.zero_le 3) c X hX (v • η)
        (smul_mem_ball hηc hv) b b' e e')
    (fun v hv b b' b'' e e' e'' => by
      simpa [Hh, hl, pointDirections, bondSlot, List.ofFn_succ, Fin.prod_univ_succ, mul_assoc,
        mul_left_comm, mul_comm] using energy_bonds_le hL D (Nat.zero_le 3) c X hX (v • η)
          (smul_mem_ball hηc hv) (by decide) le_rfl ![b'', b', b] ![e'', e', e])
    b b' e e'
  rw [he, he', one_mul, one_mul] at hval
  have hκ := D.κ_pos; have hr7 : 2 ^ 7 * κ ≤ δ₂ := by nlinarith [D.rate_le]
  have hx1 := D.one_le_x; have hx0 : 0 ≤ x := by linarith
  have hDm := D.Dm_nonneg; have hρ := D.ρ_pos
  have hcard : (Q.card : ℝ) ≤ N := by exact_mod_cast D.card_le Y
  have hDE : 0 ≤ Dm * E := mul_nonneg hDm hE0.le
  have h1 : ∑ b'' ∈ Q, ‖η b''‖ * Hh b'' b b' ≤ N * (ρ * (Dm * E)) := by
    have hb1 (b'') (hb'' : b'' ∈ Q) : ‖η b''‖ * Hh b'' b b' ≤ ρ * (Dm * E) := by
      have mem := mem_chordBondCells (P := ∅) (R := topBondCells c) (b := ![b', b, b''])
      have m2 : Y ∈ (∅ ∪ chordBondCells ![b', b, b''] ∪ topBondCells c : Finset F.Cell) := by
        simpa only [← enclosingCell_of_mem hb''] using! mem 2
      have h3 := exp_le_exp_of_rate hκ hr7 (max_cellSupDist_le_diameter m2 (mem 1) (mem 0)) hM0
      exact mul_le_mul (hηc b'') (mul_le_mul_of_nonneg_left h3 hDm) (hHh0 _ _ _) hρ.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (by positivity))
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ hb1
  have diagonal (i j : FrameChordBond F)
      (hd : ∀ {P : Finset F.Cell}, Y ∈ P → enclosingCell i.1.1 ∈ P → enclosingCell j.1.1 ∈ P →
        M ≤ cellSetDiameter P) : (if i ∈ Q then Dd i j else 0) ≤ Dm * E := by
    split_ifs with hi
    · obtain ⟨mj, mi⟩ := mem_chordPair_cells c i j
      have hY := mi; rw [enclosingCell_of_mem hi] at hY
      exact mul_le_mul_of_nonneg_left (exp_le_exp_of_rate hκ hr7 (hd hY mi mj) hM0) hDm
    · exact hDE
  have h2 := diagonal b b' fun hY hi hj => max_cellSupDist_le_diameter hY hi hj
  have h3 := diagonal b' b fun hY hi hj => max_cellSupDist_le_diameter hY hj hi
  have hray := hval.trans (add_le_add (add_le_add h1 h2) h3)
  obtain ⟨hG, hH⟩ := gap_and_haar_bounds hL D Y η hη c X hX ![b', b] ![e', e]
    (fun i => by fin_cases i <;> simp [he, he']) (by omega) (by omega) hM0 (by omega)
    (fun hY hb _ => max_cellSupDist_le_diameter hY (hb 1) (hb 0))
  simp [pointDirections, List.ofFn_succ, hl] at hG hH
  have hzero : (![] : Fin 0 → ℝ) = 0 := funext fun i => i.elim0; rw [hzero, ← hE] at hG hH
  refine (abs_sub_sub_le _ _ _).trans ?_; rw [abs_mul, abs_of_nonneg hx0]
  have hT : 0 ≤ 4 * (Dm * E) + N * (Dm * E) := by positivity
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hray hx0) hG) hH).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hx0) hE0.le,
    mul_le_mul_of_nonneg_right hx1 hT]
end AtTop
open AtTop in
theorem interpolatedExponentBoundsAtTop (hL : DerivAlongRulesHold) (hRay : RayGradientSumSmoothAndBounded)
    (hRead : cellExponentRotatedEvalStatement)
    (F : BlockFrame) (s a ρA ρ x κ κ₂ δ₂ Ct ω C Cg Ch Wt Dm : ℝ) (m N : ℕ) (Kf : ℕ → ℝ) (Dk : ℕ → ℕ → ℝ)
    (V : F.GaugeField F.top) (hfin : Finite F.Cell) (D : TopData s a ρA ρ x κ κ₂ δ₂ Ct ω Cg Ch Wt Dm m N Kf Dk V)
    (hC1 : (N : ℝ) * ρ + (Wt + N) / 2 * Dm + 4 * (Cg + Dm) + N * (Ch + Dm) ≤ C)
    (hC2 : Dm * (N + 1) + 1 + Dm * (Wt + 1) + 4 * Dm + N * Dm ≤ C)
    (hC3 : (N : ℝ) * ρ * Dm + 2 * Dm + 4 * Dm + N * Dm ≤ C) :
    InterpolatedExponentBounds s a ρA ρ x κ C m V ∧ InterpolatedPartsSmooth s a ρA ρ x m V := by
  have regular : InterpolatedPartsSmooth s a ρA ρ x m V := by
    refine ⟨fun η hη => ?_, fun order Y η k c X hη => ?_⟩
    · let _ : Fintype F.Cell := Fintype.ofFinite _
      rw [show finiteCells F = Finset.univ by rw [finiteCells, dif_pos hfin]]
      exact interpolatedExponent_eq_sum_of_kernels hRead D.nonempty D.kernels η hη
    · refine Estimates.joint_contDiffAt_of_long_rotations (order := order)
        (G := fun ζ V' => interpolatedBlockExponent s a ρA x m Y V' ζ) (V := V) (η := η) ?_ c X
      exact @fun j c' X' hj hX => (exponent_expansion hRay hRead D.nonempty D.kernels Y η j c' X' hη hX j).1.of_le
        (by exact_mod_cast (show order ≤ j + 2 by omega))
  refine ⟨?_, regular⟩
  exact ⟨fun Y η k c X hη hk hX => deriv_top_le hL hRay hRead D hC1 hk Y η hη c X hX,
    fun Y η b e k c X hη hk hX he => deriv_top_partial_le hL hRay hRead D hC2 hk Y η b e hη c X hX he,
    fun Y η b b' e e' hη he he' => by
      push_cast
      exact second_deriv_le hL hRay hRead D hC3 Y η b b' e e' hη he he'⟩
open scoped Quaternion in
open ExponentBoundSteps in
theorem interpolatedExponentBounds_holds (hKern : interpolationKernelBoundsStatement)
    (hSlope : interpolatedSlopeSmallOnTorus) (hNear : interpolatedFramesControlled)
    (hFloors : Estimates.frameRadiusGrowthStatement) (hSum : CellCounting.ExpDecaySumBounded)
    (hL : DerivAlongRulesHold) (hRay : RayGradientSumSmoothAndBounded) (hRead : cellExponentRotatedEvalStatement)
    (hGap : ScaledVariables.HaarGapExcessBounded)
    (hMove : ChartShiftLipschitz) : interpolatedExponentBoundsStatement := by
  obtain ⟨K, Dk, -, hDpos, hKT⟩ := hKern
  obtain ⟨Cg, hCg0, hCg⟩ := hGap
  have hP := ((EventuallyInParameters.and hKT hSlope).and hNear).and
    (eventually_exponentBoundConstants hFloors hSum Dk Cg)
  refine EventuallyInParameters.mono_ordered hP ?_
  rintro T hT ⟨⟨⟨hk, hs⟩, hn⟩, hnum⟩ t x hx F V s ht hcold hs0 hs1
  have hs2 := ht.extent_ge ((by decide : 2 ≤ 64).trans hnum.n₀_large)
  have hLodd : Odd F.blockSide := ht.1 ▸ hT.odd_L
  have hr : 0 < T.ballRadius := div_pos hT.σ_pos (by norm_num)
  obtain ⟨hx2, hωx⟩ := hnum.gap_le x hx
  have hne := nonempty_chordBonds ColdStepAtMirrorFrames.blocksCoverLowerLevel hLodd hs2
  obtain ⟨Wt, hW, hC1, hC2, hC3⟩ := hnum.weight_sums
  obtain ⟨-, hsmall⟩ := (hn t x hx).single F V s ht hcold hs0 hs1
  have hρA : T.chainParams.ρA ≤ 1 := hT.chain_admissible.classical.1.2.1; have hCt := hnum.one_le_Ct
  have hω0 : 0 ≤ T.Ct * frameGapBound T (frameRadius x) := by
    unfold frameGapBound; have := Real.exp_pos (-(T.chainParams.δ₂ / 4 * (frameRadius x : ℝ)))
    positivity [(show 0 ≤ T.Ct by linarith)]
  refine interpolatedExponentBoundsAtTop hL hRay hRead F s T.a T.chainParams.ρA T.ballRadius x T.κ T.chainParams.κ₂ T.chainParams.δ₂ T.Ct
    (frameGapBound T (frameRadius x)) T.Cs Cg 1 Wt
    (derivBoundSum (Dk (rateParameters T))) (frameRadius x) ((centredCube T.L).card * 4) (K (rateParameters T))
    (Dk (rateParameters T)) V (ht.finite_cells ((by decide : 0 < 64).trans_le hnum.n₀_large))
    ⟨hne, hr, hT.κ_pos, hnum.rate_le, by linarith, hω0, hωx, hCg0, zero_le_one,
      derivBoundSum_nonneg (hDpos _), le_derivBoundSum (hDpos _), fun z => ?_, hW F ht.1 hs2,
      fun η hη => hk x t F V s η hx ht hcold hs0 hs1 hη, hs t x hx F V s ht hcold hs0 hs1,
      fun η c₀ hη _ => ?_, fun η b hη => ?_⟩ hC1 hC2 hC3
  · have := CellCounting.bondsAtCell (F := F) hLodd (fun b : FrameChordBond F => b.1) Subtype.val_injective z
    rwa [← LatticePaths.card_centredCube hLodd, ht.1] at this
  · refine hCg F T.a x _ V c₀ hLodd hT.one_le_a hx2 fun h π hh => ?_
    have hm := (hMove F V (fun z i => interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) (z, i) V) η
      T.ballRadius hLodd (fun b => (hη b).le) hr.le).2.2 c₀ h π hh
    have hc := hsmall.contour_near_one c₀ h π hh; have hcd := hnum.small_field
    rw [ht.1] at hm
    have e : interpolatedField s T.a T.chainParams.ρA (frameRadius x) V η = chartedField (fun z i =>
        interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) (z, i) V + stepCoordinates η z i) V := rfl
    rw [e]; linarith
  · refine Estimates.haarLogRatio_bound _ ?_
    have e : interpolatedCoords s T.a T.chainParams.ρA (frameRadius x) V η b.1.1 b.1.2 =
        interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) b.1 V + toImaginary (η b) := by
      simp only [interpolatedCoords, stepCoordinates_of_chordBond]
    rw [e]
    have hη' : ‖toImaginary (η b)‖ ≤ T.σ / 64 := by simpa only [norm_toImaginary] using! (hη b).le
    exact (norm_add_le _ _).trans
      ((add_le_add le_rfl hη').trans ((hsmall.norm_add_le b.1 b.2).trans hρA))

/-- At either endpoint the cell exponent and all its needed derivatives
are obtained by evaluating the interpolating law there. -/
theorem cellExponentsBounded_of_interpolated (h : interpolatedExponentBoundsStatement) : CellExponentsBounded := by
  refine EventuallyInParameters.mono (interpolatedPartsSmooth h) ?_
  intro T hT t x F V star hx ht hcold
  have hseg : 0 ≤ segmentEnd star ∧ segmentEnd star ≤ 1 := by cases star <;> simp [segmentEnd]
  have hs := hT t x F V (segmentEnd star) hx ht hcold hseg.1 hseg.2
  have sm := hs.smooth; simp only [interpolatedBlockExponent_segmentEnd] at sm
  refine ⟨⟨?_, by simpa using sm 3⟩, fun Y k c X η hη => ?_⟩
  · intro η hη
    simpa only [interpolatedExponent_segmentEnd star T.a T.chainParams.ρA x (frameRadius x)
      (fun _ _ _ => 0), interpolatedBlockExponent_segmentEnd] using hs.sum_eq η hη
  · simpa using sm 4 Y η k c X hη
end YangMills.Construction.Interpolation

open Set
set_option linter.unusedSectionVars false
namespace YangMills.Construction.IteratedDerivative
open Interpolation.AtTop (coe_le_coe_of_le)
namespace RayGradient
section General
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem derivAlong_fderiv_apply (R : DerivAlongRules E (E →L[ℝ] ℝ)) (R' : DerivAlongRules E ℝ)
    (f : E → ℝ) (y : E) (l : List E) (x : E) (hf : ContDiffAt ℝ (l.length + 1 : ℕ) f x) :
    derivAlong (fderiv ℝ f) l x y = derivAlong f (l ++ [y]) x := by
  let L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ y
  have hg : ContDiffAt ℝ l.length (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have e := R.iteratedFDeriv_eq _ _ _ l.get hg
  have e' := R'.iteratedFDeriv_eq (L ∘ fderiv ℝ f) x _ l.get (L.contDiff.contDiffAt.comp x hg)
  rw [List.ofFn_get] at e e'; rw [L.iteratedFDeriv_comp_left hg le_rfl] at e'
  rw [← e, R'.append]; exact e'
def gradPairing (f : E → ℝ) (S ℓ : E →L[ℝ] E) (l : List E) (q : E) : ℝ := derivAlong (fderiv ℝ f) l (S q) (ℓ q)
theorem gradPairing_eq_derivAlong_append (R : DerivAlongRules E (E →L[ℝ] ℝ)) (R' : DerivAlongRules E ℝ)
    (f : E → ℝ) (S ℓ : E →L[ℝ] E) (l : List E) (q : E) (hf : ContDiffAt ℝ ((l.length + 1 : ℕ) : WithTop ℕ∞) f (S q)) :
    gradPairing f S ℓ l q = derivAlong f (l ++ [ℓ q]) (S q) := derivAlong_fderiv_apply R R' f (ℓ q) l (S q) hf
theorem contDiffAt_gradPairing (R : DerivAlongRules E (E →L[ℝ] ℝ)) (f : E → ℝ) (S ℓ : E →L[ℝ] E)
    (l : List E) (q : E) (n : ℕ) (hf : ContDiffAt ℝ ((n + l.length + 1 : ℕ) : WithTop ℕ∞) f (S q)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (gradPairing f S ℓ l) q := by
  have hg : ContDiffAt ℝ ((n + l.length : ℕ) : WithTop ℕ∞) (fderiv ℝ f) (S q) := hf.fderiv_right (by norm_cast)
  have h1 := R.contDiffAt _ _ n l hg
  exact (show ContDiffAt ℝ (n : WithTop ℕ∞) (fun q => derivAlong (fderiv ℝ f) l (S q)) q from
    ContDiffAt.comp q h1 S.contDiff.contDiffAt).clm_apply ℓ.contDiff.contDiffAt
theorem fderiv_gradPairing (R : DerivAlongRules E (E →L[ℝ] ℝ)) (f : E → ℝ) (S ℓ : E →L[ℝ] E)
    (l : List E) (q u : E) (hf : ContDiffAt ℝ ((l.length + 2 : ℕ) : WithTop ℕ∞) f (S q)) :
    fderiv ℝ (gradPairing f S ℓ l) q u = gradPairing f S ℓ (S u :: l) q + derivAlong (fderiv ℝ f) l (S q) (ℓ u) := by
  have hg : ContDiffAt ℝ ((1 + l.length : ℕ) : WithTop ℕ∞) (fderiv ℝ f) (S q) := hf.fderiv_right (by norm_cast; omega)
  have hd : DifferentiableAt ℝ (derivAlong (fderiv ℝ f) l) (S q) := (R.contDiffAt _ _ 1 l hg).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => derivAlong (fderiv ℝ f) l (S q))
    ((fderiv ℝ (derivAlong (fderiv ℝ f) l) (S q)).comp S) q := hd.hasFDerivAt.comp q S.hasFDerivAt
  have h2 := h1.clm_apply ℓ.hasFDerivAt
  change fderiv ℝ (fun y => derivAlong (fderiv ℝ f) l (S y) (ℓ y)) q u = _; rw [h2.fderiv]
  simp [gradPairing, derivAlong]; ring
theorem derivAlong_gradPairing_eventuallyEq (R : DerivAlongRules E (E →L[ℝ] ℝ))
    (f : E → ℝ) (S ℓ : E →L[ℝ] E) (m : List E) (p : E) (hm : ∀ u ∈ m, S u = u ∧ ℓ u = 0) (hf : ContDiffAt ℝ
    ((m.length + 2 : ℕ) : WithTop ℕ∞) f (S p)) : derivAlong (gradPairing f S ℓ []) m =ᶠ[𝓝 p] gradPairing f S ℓ m := by
  induction m with
  | nil => exact Filter.EventuallyEq.rfl
  | cons u m ih =>
    obtain ⟨hu, hzero⟩ := hm u List.mem_cons_self
    have ht := ih (fun w hw => hm w (List.mem_cons_of_mem u hw)) (hf.of_le (coe_le_coe_of_le (by simp)))
    have hcS : ContinuousAt S p := S.continuous.continuousAt
    have hfin : (((u :: m).length + 2 : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) :=
      fun h => ENat.natCast_ne_top _ (WithTop.coe_inj.mp h)
    filter_upwards [ht.eventually_nhds, hcS.eventually (hf.eventually hfin)] with q he hq
    change derivAlong (gradPairing f S ℓ []) m =ᶠ[𝓝 q] gradPairing f S ℓ m at he; simp only [derivAlong]
    rw [he.fderiv_eq, fderiv_gradPairing R f S ℓ m q u
      (hq.of_le (coe_le_coe_of_le (by simp))), hu, hzero, map_zero, add_zero]
end General
-- Ray
variable {ι B T : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
def scaleVariables (ι B T : Type) [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (v : ℝ) : ((ι → B) × T) →L[ℝ] ((ι → B) × T) :=
  (v • ContinuousLinearMap.fst ℝ (ι → B) T).prod (ContinuousLinearMap.snd ℝ (ι → B) T)
def projectVariable (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] (b : ι) : ((ι → B) × T) →L[ℝ] ((ι → B) × T) :=
  (ContinuousLinearMap.inl ℝ (ι → B) T).comp ((ContinuousLinearMap.single ℝ (fun _ : ι => B) b).comp
    ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.fst ℝ (ι → B) T)))
theorem scaleVariables_apply (v : ℝ) (p : (ι → B) × T) : scaleVariables ι B T v p = (v • p.1, p.2) := rfl
def rayIntegrand (f : (ι → B) × T → ℝ) (b : ι) (z : ℝ × ((ι → B) × T)) : ℝ :=
  gradPairing f (scaleVariables ι B T z.1) (projectVariable T b) [] z.2
theorem contDiffAt_rayIntegrand (f : (ι → B) × T → ℝ) (b : ι) (v : ℝ) (p : (ι → B) × T) (n : ℕ) (hf : ContDiffAt ℝ
    ((n + 1 : ℕ) : WithTop ℕ∞) f (v • p.1, p.2)) : ContDiffAt ℝ (n : WithTop ℕ∞) (rayIntegrand f b) (v, p) := by
  have hg : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ f) (v • p.1, p.2) := hf.fderiv_right (by norm_cast)
  have hσ : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z : ℝ × ((ι → B) × T) => (z.1 • z.2.1, z.2.2)) (v, p) :=
    ContDiff.contDiffAt (by fun_prop)
  have h2 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z : ℝ × ((ι → B) × T) => fderiv ℝ f (z.1 • z.2.1, z.2.2)) (v, p) :=
    ContDiffAt.comp (v, p) hg hσ
  have h3 : ContDiffAt ℝ (n : WithTop ℕ∞) (fun z : ℝ × ((ι → B) × T) => projectVariable T b z.2) (v, p) :=
    ContDiff.contDiffAt (((projectVariable (ι := ι) (B := B) T b).contDiff (n := n)).comp contDiff_snd)
  exact h2.clm_apply h3
theorem rayGradientSum_eq_sum_integral (f : (ι → B) × T → ℝ) (Q : Finset ι) :
    rayGradientSum f Q = fun p => ∑ b ∈ Q, ∫ v in (0 : ℝ)..1, rayIntegrand f b (v, p) := rfl
theorem abs_derivAlong_segment_le (R' : DerivAlongRules ((ι → B) × T) ℝ) (f : (ι → B) × T → ℝ)
    (η : ι → B) (l : List ((ι → B) × T)) (C₀ : ℝ) (G : ι → ℝ) (hG : ∀ b', 0 ≤ G b')
    (hs : ∀ v ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ((l.length + 1 : ℕ) : WithTop ℕ∞) f (v • η, 0))
    (h0 : |derivAlong f l (0, 0)| ≤ C₀) (h1 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ b',
      |derivAlong f (variableDirection T (Pi.single b' (η b')) :: l) (v • η, 0)| ≤ G b')
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : |derivAlong f l (v • η, 0)| ≤ C₀ + ∑ b', G b' := by
  let a : (ι → B) × T := (η, 0)
  have hd (u) (hu : u ∈ Icc (0 : ℝ) v) : HasDerivWithinAt (fun t : ℝ => derivAlong f l (t • a))
        (fderiv ℝ (derivAlong f l) (u • a) a) (Icc 0 v) u := by
    refine (hasDerivAt_ray ((R'.contDiffAt _ _ 1 l ?_).differentiableAt (by simp))).hasDerivWithinAt
    rw [add_comm]; simpa only [a, Prod.smul_mk, smul_zero] using hs u ⟨hu.1, hu.2.trans hv.2⟩
  have hb (u) (hu : u ∈ Ico (0 : ℝ) v) : ‖fderiv ℝ (derivAlong f l) (u • a) a‖ ≤ ∑ b, G b := by
    simp only [a, Prod.smul_mk, smul_zero, Real.norm_eq_abs]; rw [← sum_single_inl T η, map_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
      h1 u ⟨hu.1, hu.2.le.trans hv.2⟩ b)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hb v (right_mem_Icc.2 hv.1)
  simp only [sub_zero, zero_smul, a, Prod.smul_mk, smul_zero, Real.norm_eq_abs] at hmv
  have hsum : (∑ b, G b) * v ≤ ∑ b, G b := mul_le_of_le_one_right (Finset.sum_nonneg fun b _ => hG b) hv.2
  have hdiff := hmv.trans hsum
  simpa only [sub_add_cancel, add_comm (∑ b, G b)] using
    (abs_add_le (derivAlong f l (v • η, 0) - derivAlong f l 0) (derivAlong f l 0)).trans (add_le_add hdiff h0)
theorem rayGradientSum_jets [FiniteDimensional ℝ B] [FiniteDimensional ℝ T] (R' : DerivAlongRules ((ι → B) × T) ℝ)
    (f : (ι → B) × T → ℝ) (Q : Finset ι) (η : ι → B) (n : ℕ) (hs : ∀ v ∈ Icc (0 : ℝ) 1,
    ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (v • η, 0)) : ContDiffAt ℝ n (rayGradientSum f Q) (η, 0) ∧
    ∀ l : List ((ι → B) × T), l.length ≤ n → derivAlong (rayGradientSum f Q) l (η, 0) = ∑ b ∈
    Q, ∫ v in (0 : ℝ)..1, derivAlong (gradPairing f (scaleVariables ι B T v) (projectVariable T b) []) l (η, 0) := by
  have hb (b : ι) := ParametricIntegral.interval_jets n (M := fun _ => 1) continuous_const
    (rayIntegrand f b) (η, 0) (fun v hv => contDiffAt_rayIntegrand f b v (η, 0) n (hs v hv))
  simp only [one_smul] at hb; rw [rayGradientSum_eq_sum_integral]
  refine ⟨ContDiffAt.sum fun b _ => (hb b).1, fun l hl => ?_⟩
  rw [MovingField.derivAlong_finset_sum R' Q _ _ _ fun b _ => (hb b).1.of_le (coe_le_coe_of_le hl)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := (hb b).2 l.length hl l.get
  rw [R'.iteratedFDeriv_eq _ _ _ _ ((hb b).1.of_le (coe_le_coe_of_le hl)), List.ofFn_get] at he
  refine he.trans (intervalIntegral.integral_congr fun v hv => ?_); rw [uIcc_of_le zero_le_one] at hv
  have ha : ContDiffAt ℝ l.length (fun y => rayIntegrand f b (v, y)) (η, 0) :=
    ((contDiffAt_rayIntegrand f b v (η, 0) n (hs v hv)).of_le (coe_le_coe_of_le hl)).comp _
      (contDiff_prodMk_right v).contDiffAt
  rw [R'.iteratedFDeriv_eq _ _ _ _ ha, List.ofFn_get] <;> rfl
theorem parameterDirections_fixed (tl : List T) (v : ℝ) (b : ι) :
    ∀ u ∈ parameterDirections ι B tl, scaleVariables ι B T v u = u ∧ projectVariable T b u = 0 := fun u hu => by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu; refine ⟨?_, ?_⟩
  · exact Eq.trans (scaleVariables_apply _ _) (by simp)
  · change (Pi.single (M := fun _ => B) b ((0 : ι → B) b), (0 : T)) = 0; simp
theorem length_parameterDirections (tl : List T) : (parameterDirections ι B tl).length = tl.length := by
  simp [parameterDirections]
variable (Rg : DerivAlongRules ((ι → B) × T) (((ι → B) × T) →L[ℝ] ℝ)) (R' : DerivAlongRules ((ι → B) × T) ℝ)
include Rg R' in
theorem derivAlong_rayIntegrand_parameters (f : (ι → B) × T → ℝ) (η : ι → B) (tl : List T) (v : ℝ)
    (b : ι) (hf : ContDiffAt ℝ ((tl.length + 3 : ℕ) : WithTop ℕ∞) f (v • η, 0)) : derivAlong
    (gradPairing f (scaleVariables ι B T v) (projectVariable T b) []) (parameterDirections ι B tl) (η, 0) =
    derivAlong f (parameterDirections ι B tl ++ [variableDirection T (Pi.single b (η b))]) (v • η, 0) := by
  have e := (derivAlong_gradPairing_eventuallyEq Rg f (scaleVariables ι B T v) (projectVariable T b)
    (parameterDirections ι B tl) (η, 0) (parameterDirections_fixed tl v b)
    (hf.of_le (coe_le_coe_of_le (by simp [length_parameterDirections])))).self_of_nhds
  exact e.trans (gradPairing_eq_derivAlong_append Rg R' f
    (scaleVariables ι B T v) (projectVariable T b) (parameterDirections ι B tl) (η, 0)
    (hf.of_le (coe_le_coe_of_le (by simp [length_parameterDirections]))))
include Rg R' in
theorem derivAlong_rayIntegrand_parameters_append (f : (ι → B) × T → ℝ) (η : ι → B) (tl : List T) (v : ℝ) (b : ι)
    (u : (ι → B) × T) (hf : ContDiffAt ℝ ((tl.length + 3 : ℕ) : WithTop ℕ∞) f (v • η, 0)) : derivAlong (gradPairing f
    (scaleVariables ι B T v) (projectVariable T b) []) (parameterDirections ι B tl ++ [u]) (η, 0) = derivAlong f
    (scaleVariables ι B T v u :: (parameterDirections ι B tl ++ [variableDirection T (Pi.single b (η b))]))
    (v • η, 0) + derivAlong f (parameterDirections ι B tl ++ [projectVariable T b u]) (v • η, 0) := by
  set S := scaleVariables ι B T v with hS
  set ℓ : ((ι → B) × T) →L[ℝ] ((ι → B) × T) := projectVariable T b with hℓ
  set Lt := parameterDirections ι B tl with hL
  have hlen : Lt.length = tl.length := length_parameterDirections tl
  have hf' : ContDiffAt ℝ ((tl.length + 3 : ℕ) : WithTop ℕ∞) f (S (η, 0)) := hf
  -- Differentiate the parameter list first. Its directions leave the projection fixed.
  have hp : (Lt ++ [u]).Perm (u :: Lt) := by simp
  have he := derivAlong_gradPairing_eventuallyEq Rg f S ℓ Lt (η, 0)
    (parameterDirections_fixed tl v b) (hf'.of_le (coe_le_coe_of_le (by simp [hlen])))
  rw [R'.perm _ _ _ _ hp (contDiffAt_gradPairing Rg f S ℓ [] (η, 0) _
    (hf'.of_le (coe_le_coe_of_le (by simp [hlen]))))]
  change fderiv ℝ (derivAlong (gradPairing f S ℓ []) Lt) (η, 0) u = _
  rw [he.fderiv_eq, fderiv_gradPairing Rg f S ℓ Lt (η, 0) u
    (hf'.of_le (coe_le_coe_of_le (by simp [hlen]))),
    gradPairing_eq_derivAlong_append Rg R' f S ℓ _ _ (hf'.of_le (coe_le_coe_of_le (by simp [hlen])))]
  refine congrArg₂ (· + ·) rfl ?_
  exact derivAlong_fderiv_apply Rg R' f (ℓ u) Lt (S (η, 0)) (hf'.of_le (coe_le_coe_of_le (by simp [hlen])))
include Rg R' in
theorem derivAlong_rayIntegrand_pair (f : (ι → B) × T → ℝ) (η : ι → B) (v : ℝ) (b : ι)
    (u u' : (ι → B) × T) (hf : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) f (v • η, 0)) :
    derivAlong (gradPairing f (scaleVariables ι B T v) (projectVariable T b) []) [u', u] (η, 0) =
      derivAlong f [scaleVariables ι B T v u', scaleVariables ι B T v u,
        variableDirection T (Pi.single b (η b))] (v • η, 0) +
      derivAlong f [scaleVariables ι B T v u, projectVariable T b u'] (v • η, 0) +
      derivAlong f [scaleVariables ι B T v u', projectVariable T b u] (v • η, 0) := by
  set S := scaleVariables ι B T v with hS
  set ℓ : ((ι → B) × T) →L[ℝ] ((ι → B) × T) := projectVariable T b with hℓ
  have hf' : ContDiffAt ℝ ((3 : ℕ) : WithTop ℕ∞) f (S (η, 0)) := hf
  have d1 : DifferentiableAt ℝ (gradPairing f S ℓ [S u]) (η, 0) :=
    (contDiffAt_gradPairing Rg f S ℓ [S u] (η, 0) 1 (by simpa using hf')).differentiableAt (by simp)
  have dF : DifferentiableAt ℝ (fun x => fderiv ℝ f x (ℓ u)) (S (η, 0)) :=
    ((hf'.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have d2 : HasFDerivAt (fun q => fderiv ℝ f (S q) (ℓ u))
    ((fderiv ℝ (fun x => fderiv ℝ f x (ℓ u)) (S (η, 0))).comp S) (η, 0) := dF.hasFDerivAt.comp (η, 0) S.hasFDerivAt
  change fderiv ℝ (derivAlong (gradPairing f S ℓ []) [u]) (η, 0) u' = _
  have he : derivAlong (gradPairing f S ℓ []) [u] =ᶠ[𝓝 (η, 0)]
      fun q => gradPairing f S ℓ [S u] q + fderiv ℝ f (S q) (ℓ u) := by
    filter_upwards [S.continuous.continuousAt.eventually (hf'.eventually (by simp))] with q hq
    simpa only [derivAlong] using! fderiv_gradPairing Rg f S ℓ [] q u (hq.of_le (coe_le_coe_of_le (by simp)))
  rw [he.fderiv_eq, fderiv_fun_add d1 d2.differentiableAt,
    add_apply, fderiv_gradPairing Rg f S ℓ [S u] (η, 0) u' (by simpa using hf'),
    gradPairing_eq_derivAlong_append Rg R' f S ℓ [S u', S u] (η, 0) (by simpa using hf')]
  have e2 := derivAlong_fderiv_apply Rg R' f (ℓ u') [S u] (S (η, 0)) (hf'.of_le (coe_le_coe_of_le (by simp)))
  rw [e2, d2.fderiv]; rfl
theorem sum_norm_single_mul (Q : Finset ι) (b₀ : ι) (e : B) (X : ι → ℝ) :
    ∑ b ∈ Q, ‖(Pi.single b₀ e : ι → B) b‖ * X b = if b₀ ∈ Q then ‖e‖ * X b₀ else 0 := by
  simp [Pi.single_apply, apply_ite norm, ite_mul]
theorem scaleVariables_variableDirection_single (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    (v : ℝ) (b : ι) (e : B) :
    scaleVariables ι B T v (variableDirection T (Pi.single b e)) = variableDirection T (Pi.single b (v • e)) :=
  Eq.trans (scaleVariables_apply _ _) (by simp [variableDirection, Pi.single_smul])
theorem projectVariable_variableDirection_single (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    (b b₀ : ι) (e : B) : projectVariable T b (variableDirection T (Pi.single b₀ e) : (ι → B) × T) =
      variableDirection T (Pi.single b ((Pi.single b₀ e : ι → B) b)) := rfl
end RayGradient
open RayGradient in
theorem rayGradientSumSmoothAndBounded_holds (h : DerivAlongRulesHold)
    : RayGradientSumSmoothAndBounded := by
  intro ι B T _ _ _ _ _ _ _ _ f Q η tl hs
  have Rg := h.1 ((ι → B) × T) (((ι → B) × T) →L[ℝ] ℝ); have R' := h.1 ((ι → B) × T) ℝ
  obtain ⟨hsum, hjet⟩ := rayGradientSum_jets R' f Q η (tl.length + 2) hs
  have hbound (l : List ((ι → B) × T)) (hl : l.length ≤ tl.length + 2) (g : ι → ℝ) (hg : ∀ b ∈ Q, ∀ v ∈ Icc (0 : ℝ) 1,
        |derivAlong (gradPairing f (scaleVariables ι B T v) (projectVariable T b) []) l (η, 0)| ≤ g b) :
      |derivAlong (rayGradientSum f Q) l (η, 0)| ≤ ∑ b ∈ Q, g b := by
    rw [hjet l hl]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b hb => ClusterExpansionOfAStep.abs_unit_integral_le (hg b hb))
  refine ⟨hsum, @fun A D hD h0 h1 => ?_, ?_⟩
  · have hsg (b : ι) (e : B) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
        |derivAlong f (parameterDirections ι B tl ++ [variableDirection T (Pi.single b e)]) (v • η, 0)| ≤
          ‖e‖ * (A b + ∑ b', ‖η b'‖ * D b b') := by
      have := abs_derivAlong_segment_le R' f η
        (parameterDirections ι B tl ++ [variableDirection T (Pi.single b e)]) (‖e‖ * A b)
        (fun b' => ‖e‖ * ‖η b'‖ * D b b') (fun b' => by positivity [hD b b'])
        (fun v hv => (hs v hv).of_le (coe_le_coe_of_le (by simp [length_parameterDirections])))
        (h0 b e) (fun v hv b' => h1 v hv b b' e (η b')) v hv
      refine this.trans (le_of_eq ?_); rw [mul_add, Finset.mul_sum]; simp only [mul_assoc]
    refine ⟨?_, @fun b₀ e => ?_⟩
    · refine hbound _ (by simp [length_parameterDirections]) _ fun b _ v hv => ?_
      simpa only [derivAlong_rayIntegrand_parameters Rg R' f η tl v b (hs v hv)] using! hsg b (η b) v hv
    · refine (hbound _ ?_ (fun b =>
        ‖e‖ * (‖η b‖ * D b b₀) + ‖(Pi.single b₀ e : ι → B) b‖ * (A b + ∑ b', ‖η b'‖ * D b b')) ?_).trans_eq ?_
      · simp [length_parameterDirections]
      · intro b _ v hv
        rw [derivAlong_rayIntegrand_parameters_append Rg R' f η tl v b _ (hs v hv),
          scaleVariables_variableDirection_single, projectVariable_variableDirection_single]
        refine (abs_add_le _ _).trans (add_le_add ?_ (hsg b _ v hv))
        refine (h1 v hv b b₀ (η b) (v • e)).trans ?_; rw [mul_left_comm ‖e‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (norm_smul_le_of_mem_unitInterval hv e) (norm_nonneg _)) (hD b b₀)
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_single_mul, mul_add]
        split_ifs <;> ring
  · intro htl D H hD hH h2 h3 b₁ b₂ e₁ e₂; subst htl
    refine (hbound _ ?_ (fun b =>
      ‖e₁‖ * ‖e₂‖ * (‖η b‖ * H b b₁ b₂) + ‖(Pi.single b₂ e₂ : ι → B) b‖ * (‖e₁‖ * D b b₁) +
        ‖(Pi.single b₁ e₁ : ι → B) b‖ * (‖e₂‖ * D b b₂)) ?_).trans_eq ?_
    · simp
    · intro b _ v hv
      rw [derivAlong_rayIntegrand_pair Rg R' f η v b _ _ (hs v hv), scaleVariables_variableDirection_single,
        scaleVariables_variableDirection_single, projectVariable_variableDirection_single,
        projectVariable_variableDirection_single]
      have t1 := h3 v hv b b₁ b₂ (η b) (v • e₁) (v • e₂)
      have t2 := h2 v hv b b₁ ((Pi.single b₂ e₂ : ι → B) b) (v • e₁)
      have t3 := h2 v hv b b₂ ((Pi.single b₁ e₁ : ι → B) b) (v • e₂)
      have n1 := norm_smul_le_of_mem_unitInterval hv e₁
      have n2 := norm_smul_le_of_mem_unitInterval hv e₂
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        (t1.trans ?_) (t2.trans ?_))) (t3.trans ?_))
      · have hj := mul_le_mul n1 n2 (norm_nonneg _) (norm_nonneg _)
        nlinarith only [mul_le_mul_of_nonneg_right hj (mul_nonneg (norm_nonneg (η b)) (hH b b₁ b₂))]
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n1 (norm_nonneg _)) (hD b b₁)
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n2 (norm_nonneg _)) (hD b b₂)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_single_mul, sum_norm_single_mul]
    split_ifs <;> ring
end YangMills.Construction.IteratedDerivative
end
