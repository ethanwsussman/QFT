import YangMills.Expansion.Observables.CalculusOfTheRest
import YangMills.Expansion.Bounds.LeastChartEnergyIsSmoothProof
import YangMills.Response.Contours.SecondMomentOfAConvexLawProof
import YangMills.Expansion.Observables.SplitOfAConvexLaw
import YangMills.Expansion.Bounds.RimMomentsOfALawProof
noncomputable section
open Set Filter Topology MeasureTheory
namespace YangMills.Construction.Dilation
section Ray
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Euler's identity cancels the quadratic Taylor polynomial. The remaining
gradient only sees the variation of the Hessian along the radial segment. -/
def eulerError (A : E → ℝ) (L : E →L[ℝ] ℝ) (η : E) : ℝ := fderiv ℝ A η η - 2 * (A η - A 0) + fderiv ℝ A 0 η - L η

theorem euler_diff {A : E → ℝ} (L : E →L[ℝ] ℝ) {η : E} (h : ContDiffAt ℝ (3 : ℕ) A η) :
    DifferentiableAt ℝ (eulerError A L) η ∧ ∀ e,
    fderiv ℝ (eulerError A L) η e = iteratedFDeriv ℝ 2 A η ![η,e] - (fderiv ℝ A η e - fderiv ℝ A 0 e) - L e := by
  have hg := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := hg.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) η); simp only [id_eq] at hd
  have d := (h.differentiableAt (by norm_num)).hasFDerivAt
  have hr : HasFDerivAt (eulerError A L) _ η :=
    ((hd.sub ((d.sub_const (A 0)).const_mul 2)).add (fderiv ℝ A 0).hasFDerivAt).sub L.hasFDerivAt
  refine ⟨hr.differentiableAt, fun e => ?_⟩; rw [hr.fderiv, iteratedFDeriv_two_apply]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [h.isSymmSndFDerivAt (by norm_num) e η]; ring

end Ray
end YangMills.Construction.Dilation
end
noncomputable section
namespace YangMills.Construction.Dilation
open Set Filter Topology MeasureTheory
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.Interpolation
abbrev basisVectors (k : ℕ) : Fin k → Fin k → ℝ := fun l => Pi.single l 1
theorem norm_toImaginary (v : EuclideanSpace ℝ (Fin 3)) : ‖toImaginary v‖ = ‖v‖ := Interpolation.ExponentBoundSteps.norm_toImaginary v
-- Bonds
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem euler_bounds {A : BondField ι → ℝ} {ρ x D E : ℝ} {w : ι → ℝ} (L : BondField ι →L[ℝ] ℝ)
    (hx : 0 < x) (hD : 0 ≤ D) (hE : 0 ≤ E) (hw : ∀ b, 0 ≤ w b)
    (hA : ∀ ζ : BondField ι, (∀ b, ‖ζ b‖ ≤ ρ) → ContDiffAt ℝ (3 : ℕ) A ζ)
    (hK : ∀ ζ : BondField ι, (∀ b, ‖ζ b‖ ≤ ρ) → ∀ i j b : ι, ∀ v z u : BondVector, ‖u‖ = 1 →
      |iteratedFDeriv ℝ 3 A ζ ![bondVariation i v, bondVariation j z, bondVariation b u]| ≤
        D * E * w b * (w i * w j) * (‖v‖ * ‖z‖))
    (hL : ∀ b (u : BondVector), ‖u‖ = 1 → |L (bondVariation b u)| ≤ x⁻¹ * E * w b)
    {η : BondField ι} (hη : ∀ b, ‖η b‖ ≤ ρ) {G : ℝ} (hG : 1 ≤ G) (hηG : Real.sqrt x * (∑ b, w b * ‖η b‖) ≤ G) :
    let g := fun ζ => x * eulerError A L ζ
    |g η| ≤ (1 + D) * E * x ^ (-(1 / 2) : ℝ) * G ^ 3 ∧ ∀ b, bondGradNorm g b η ≤ (1 + D) * E * w b * G ^ 3 := by
  let g := fun ζ => x * eulerError A L ζ
  let N := ∑ b, w b * ‖η b‖
  have hG0 := zero_le_one.trans hG
  have hn : 0 ≤ N := Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (norm_nonneg _)
  have hsq : x * N ^ 2 ≤ G ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hx.le] using! pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hn) hηG 2
  have hd (ζ : BondField ι) (hz : ∀ b, ‖ζ b‖ ≤ ρ) : DifferentiableAt ℝ g ζ := (euler_diff L (hA ζ hz)).1.const_mul _
  have bound (ζ : BondField ι) (hz : ∀ b, ‖ζ b‖ ≤ ‖η b‖) (b) (u : BondVector) (hu : ‖u‖ = 1) :
      |fderiv ℝ g ζ (bondVariation b u)| ≤ (1 + D) * E * G ^ 2 * w b := by
    have hb := hw b
    have hray (v) (hv : v ∈ Icc (0 : ℝ) 1) (b) : ‖(v • ζ) b‖ ≤ ρ :=
      (IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval hv (ζ b)).trans ((hz b).trans (hη b))
    have he := WeightedResponses.SlopeExpansion.abs_force_error (E := A) (x := ζ)
      (bondVariation b u) (D * E * w b) (fun i => w i * ‖η i‖) (right_mem_Icc.mpr zero_le_one)
      (fun t ht => hA _ (hray t ht)) (fun t ht i j => by
        have hk := hK _ (hray t ht) i j b (ζ i) (ζ j) u hu
        rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply] at hk; refine hk.trans ?_
        exact (mul_le_mul_of_nonneg_left (mul_le_mul (hz i) (hz j) (norm_nonneg _) (norm_nonneg _))
          (by positivity [hw i, hw j] : 0 ≤ D * E * w b * (w i * w j))).trans_eq (by ring))
    rw [one_smul, abs_sub_comm] at he
    have hdiff := euler_diff L (hA ζ fun i => (hz i).trans (hη i)); unfold g
    rw [fderiv_const_mul hdiff.1, _root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hx,
      hdiff.2, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add he (hL b u hu))) hx.le).trans ?_
    change x * (D * E * w b * N ^ 2 + _) ≤ _
    have hc := add_le_add (one_le_pow₀ hG (n := 2)) (mul_le_mul_of_nonneg_left hsq hD)
    calc _ = (1 + D * (x * N ^ 2)) * (E * w b) := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc (mul_nonneg hE hb)).trans_eq (by ring)
  refine ⟨?_, fun b => ?_⟩
  · have hr (t) (ht : t ∈ Icc (0 : ℝ) 1) (b) : ‖(0 + t • (η - 0)) b‖ ≤ ‖η b‖ := by
      simpa using IteratedDerivative.RayGradient.norm_smul_le_of_mem_unitInterval ht (η b)
    have hv := IteratedDerivative.norm_sub_le_sum_of_unit_single_fderiv g 0 η (fun b => (1 + D) * E * G ^ 2 * w b)
      (fun t ht => hd _ fun b => (hr t ht b).trans (hη b)) (fun t ht => bound _ (hr t ht))
    have h0 : g 0 = 0 := by simp [g,eulerError]
    simp only [h0, sub_zero, Pi.zero_apply, Real.norm_eq_abs, mul_assoc, ← Finset.mul_sum] at hv
    have hn' : N ≤ x ^ (-(1 / 2) : ℝ) * G := by
      apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hx)
      rwa [← mul_assoc, WeightedResponses.KernelSlots.sqrt_mul_neg_half hx, one_mul]
    refine hv.trans ?_; change (1 + D) * (E * (G ^ 2 * N)) ≤ _; rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ (1 + D) * E * G ^ 2)).trans_eq (by ring)
  · have hb := hw b
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he => ?_
    exact (bound η (fun _ => le_rfl) b e he).trans
      ((by ring : (1 + D) * E * G ^ 2 * w b = (1 + D) * E * w b * G ^ 2).le.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by decide : 2 ≤ 3)) (by positivity)))
-- Moments
variable {ρ : ℝ} {r : ℝ → ℝ} {Ψ : BondField ι → ℝ}
structure IsBallLaw (ρ : ℝ) (r : ℝ → ℝ) (Ψ : BondField ι → ℝ) : Prop where
  integrable : Integrable (ballDensity r Ψ)
  integral_pos : 0 < ∫ η, ballDensity r Ψ η
  eq_zero_outside : ∀ η, ¬ (∀ b, ‖η b‖ < ρ) → ballDensity r Ψ η = 0
theorem integrable_mul_density_of_bounded (hL : IsBallLaw ρ r Ψ) {G : BondField ι → ℝ} {R : ℝ}
    (hc : ContinuousOn G {η | ∀ b, ‖η b‖ < ρ}) (hb : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |G η| ≤ R) :
    Integrable fun η => G η * ballDensity r Ψ η := by
  have hm := (YangMills.isOpen_coordinateNorm_lt (ι := ι) (E := BondVector) ρ).measurableSet
  exact integrable_bounded_mul_supported hm hL.integrable hL.eq_zero_outside (hc.aestronglyMeasurable hm) hb
theorem ballExpectation_const (hL : IsBallLaw ρ r Ψ) (c : ℝ) : ballExpectation r Ψ (fun _ => c) = c :=
  BallExpectation.const hL.integral_pos c
def IntegrableAgainst (r : ℝ → ℝ) (Ψ g : BondField ι → ℝ) : Prop := Integrable fun η => g η * ballDensity r Ψ η
theorem ballExpectation_congr_on_balls (hL : IsBallLaw ρ r Ψ) {f g : BondField ι → ℝ}
    (h : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → f η = g η) : ballExpectation r Ψ f = ballExpectation r Ψ g :=
  BallExpectation.congr_of_density_ne_zero fun η hη =>
    h η (Classical.byContradiction fun hn => hη (hL.eq_zero_outside η hn))
theorem IntegrableAgainst.add {f g : BondField ι → ℝ} (hf : IntegrableAgainst r Ψ f)
    (hg : IntegrableAgainst r Ψ g) : IntegrableAgainst r Ψ fun η => f η + g η :=
  Integrable.congr (Integrable.add hf hg) (Eventually.of_forall fun η => by simp only [Pi.add_apply, add_mul])
theorem IntegrableAgainst.const_mul {f : BondField ι → ℝ} (a : ℝ) (hf : IntegrableAgainst r Ψ f) :
    IntegrableAgainst r Ψ fun η => a * f η :=
  Integrable.congr (Integrable.const_mul hf a) (Eventually.of_forall fun η => by simp only [mul_assoc])
theorem IntegrableAgainst.const (hL : IsBallLaw ρ r Ψ) (a : ℝ) : IntegrableAgainst r Ψ fun _ => a :=
  hL.integrable.const_mul a
theorem IntegrableAgainst.sub {f g : BondField ι → ℝ} (hf : IntegrableAgainst r Ψ f)
    (hg : IntegrableAgainst r Ψ g) : IntegrableAgainst r Ψ fun η => f η - g η :=
  Integrable.congr (Integrable.sub hf hg) (Eventually.of_forall fun η => by simp only [Pi.sub_apply, sub_mul])
theorem IntegrableAgainst.sum {J : Type} (S : Finset J) {f : J → BondField ι → ℝ}
    (h : ∀ j ∈ S, IntegrableAgainst r Ψ (f j)) : IntegrableAgainst r Ψ fun η => ∑ j ∈ S, f j η :=
  (integrable_finsetSum S h).congr (Eventually.of_forall fun η => by simp only [Finset.sum_mul])
theorem integrableAgainst_of_bounded (hL : IsBallLaw ρ r Ψ) {H g : BondField ι → ℝ} (hg : Measurable g) {C : ℝ}
    (hb : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → |H η| ≤ C)
    (he : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → H η = g η) : IntegrableAgainst r Ψ H := by
  have hm := (YangMills.isOpen_coordinateNorm_lt (ι := ι) (E := BondVector) ρ).measurableSet
  apply integrable_bounded_mul_supported hm hL.integrable hL.eq_zero_outside _ hb
  exact hg.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hm fun η hη => (he η hη).symm)
theorem ballExpectation_split (hL : IsBallLaw ρ r Ψ) {f g : BondField ι → ℝ} (hf : IntegrableAgainst r Ψ f)
    (c : ℝ) (heq : ∀ η, (∀ b, ‖η b‖ < ρ) → f η = g η + c) : ballExpectation r Ψ f = ballExpectation r Ψ g + c := by
  have hc := IntegrableAgainst.const hL c
  have he := BallExpectation.add (hf.sub hc) hc
  rw [show (fun η => f η - c + c) = f from funext fun η => sub_add_cancel (f η) c,
    ballExpectation_const hL, ballExpectation_congr_on_balls hL
      (f := fun η => f η - c) (g := g) (fun η hη => sub_eq_iff_eq_add.mpr (heq η hη))] at he
  exact he
end YangMills.Construction.Dilation

namespace YangMills.Construction
open scoped Topology
open Set Filter MeasureTheory ColdStepAtMirrorFrames Interpolation TorusComparison
open BlockAverages hiding bondSpread
namespace WeightedResponses
open scoped Classical
namespace SlopeTermSlot
open _root_.YangMills.Construction.Dilation ResponseInTheExpansion KernelSlots IteratedDerivative Estimates
section Family
variable {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G R : U × E → ℝ} {η : E}

theorem euler_smooth (x : ℝ) (P : E →L[ℝ] E) (h : ContDiffAt ℝ 3 G (0, η)) (h₀ : ContDiffAt ℝ 3 G (0, 0))
    (ht : ContDiffAt ℝ 3 R (0, 0)) : ContDiffAt ℝ 2 (fun q : U × E => x * eulerError (fun ζ => G (q.1, ζ))
    ((fderiv ℝ (fun ζ => R (q.1, ζ)) 0).comp P) q.2) (0, η) := by
  have hd := RemainderCalculus.contDiffAt_partialEval (η := η) (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E) h
  have hc := (h₀.of_le (m := 2) (by norm_num)).comp (0, η) (contDiffAt_fst.prodMk contDiffAt_const)
  exact contDiffAt_const.mul (((hd.sub (contDiffAt_const.mul ((h.of_le (by norm_num)).sub hc))).add
    (RemainderCalculus.contDiffAt_partialEval (η := η) 0 (ContinuousLinearMap.id ℝ E) h₀)).sub
      (RemainderCalculus.contDiffAt_partialEval (η := η) 0 P ht))

theorem euler_commute (hTwo : Calculus.IteratedFDerivParamDiff) {k : ℕ} (hk : k ≤ 2) (v : Fin k → U) (x : ℝ)
    (P : E →L[ℝ] E) (h : ContDiffAt ℝ 3 G (0, η)) (h₀ : ContDiffAt ℝ 3 G (0, 0)) (ht : ContDiffAt ℝ 3 R (0, 0)) :
    iteratedFDeriv ℝ k (fun τ => x * eulerError (fun ζ => G (τ, ζ)) ((fderiv ℝ (fun ζ => R (τ, ζ)) 0).comp P) η) 0 v =
    x * eulerError (fun ζ => iteratedFDeriv ℝ k (fun τ => G (τ, ζ)) 0 v)
    ((fderiv ℝ (fun ζ => iteratedFDeriv ℝ k (fun τ => R (τ, ζ)) 0 v) 0).comp P) η := by
  have dk {A : U × E → ℝ} {ζ : E} (ha : ContDiffAt ℝ 3 A (0, ζ)) (e : E) :
      ContDiffAt ℝ k (fun τ : U => fderiv ℝ (fun ζ' => A (τ, ζ')) ζ e) 0 := by
    have hd := contDiffAt_iteratedFDeriv_snd_slice derivAlongRulesHold_proof A 0 ζ ![e] (m := 2) ha
    simpa [iteratedFDeriv_one_apply] using hd.of_le (m := k) (by exact_mod_cast hk)
  have diff {ζ : E} (hG : ContDiffAt ℝ 3 G (0, ζ)) : ContDiffAt ℝ k (fun τ : U => G (τ, ζ)) 0 :=
    (hG.of_le (m := k) (by exact_mod_cast (by omega : k ≤ 3))).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hz : (k + 1 : ℕ) ≤ (3 : WithTop ℕ∞) := by exact_mod_cast (by omega : k + 1 ≤ 3)
  have ds := (dk h η).sub ((contDiffAt_const (c := (2 : ℝ))).mul ((diff h).sub (diff h₀)))
  simp only [eulerError, ContinuousLinearMap.comp_apply]
  rw [iteratedFDeriv_const_mul_eval, fun_iteratedFDeriv_sub_apply (ds.add (dk h₀ η)) (dk ht (P η)),
    fun_iteratedFDeriv_add_apply ds (dk h₀ η), fun_iteratedFDeriv_sub_apply (dk h η)
      ((contDiffAt_const (c := (2 : ℝ))).mul ((diff h).sub (diff h₀))), _root_.sub_apply, _root_.add_apply, _root_.sub_apply,
    iteratedFDeriv_const_mul_eval,
    fun_iteratedFDeriv_sub_apply (diff h) (diff h₀),
    (hTwo U E k G η v (h.of_le hz)).2 η, (hTwo U E k G 0 v (h₀.of_le hz)).2 η, (hTwo U E k R 0 v (ht.of_le hz)).2 (P η)]
  rfl
end Family

variable {F : BlockFrame} {Q : ColdHalfLaw} {Y : F.Cell} {V : F.GaugeField F.top}
  {δ C ω B : ℝ} {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)

/-- Only the total force is small. Restrict this force to the bonds above Y. -/
theorem stationary (hTwo : Calculus.IteratedFDerivParamDiff)
    (ht : ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      Q.totalCost q.2 (leftTranslate (bondSpread c X q.1) V)) (0, 0))
    (hs : InterpolatedSlopeSmall 1 Q.a Q.chartRadius δ C ω Q.coupling Q.mirrorRadius V)
    (hx : 0 < Q.coupling) (hκ : 0 < Q.rate) (hr : 2 ^ 10 * Q.rate ≤ δ)
    (hsm : Q.coupling * (C * ω) ≤ 1) (hk : k ≤ 2) (hX : AreUnitVectors X)
    (b : FrameChordBond F) (u : BondVector) (hu : ‖u‖ = 1) :
    |fderiv ℝ (fieldDeriv Q.totalCost V c X) 0 (ColdHalfLaw.blockMask Y (bondVariation b u))| ≤
      Q.coupling⁻¹ * spanWeight Q.rate Y c * bondWeight Q.rate Y b := by
  have he : ColdHalfLaw.blockMask Y (bondVariation b u) =
      if enclosingCell b.1.1 = Y then bondVariation b u else 0 := funext fun j => by
    by_cases hj : j = b
    · subst j
      split <;> simp_all [ColdHalfLaw.blockMask]
    · split <;> simp [ColdHalfLaw.blockMask, bondVariation, hj] <;> split <;> simp [hj]
  rw [he]; split
  swap
  · rw [map_zero, abs_zero]; unfold spanWeight bondWeight; positivity
  next hb =>
    let Φ := rotatedEval Q.totalCost V c X
    have hΦ : ContDiffAt ℝ 3 Φ (0, 0) := ChartDisplacement.rotatedEval_contDiffAt ht
    have hev : (fun τ : Fin k → ℝ => fderiv ℝ (fun ζ => Φ (ζ, τ)) 0 (bondVariation b u)) =ᶠ[𝓝 0]
        fun τ => interpolatedSlope 1 Q.a Q.chartRadius Q.mirrorRadius b.1 (toImaginary u)
          (leftTranslate (bondSpread c X τ) V) := by
      filter_upwards [((Continuous.prodMk_right (0 : StepVariable (finiteCells F))).tendsto 0).eventually
        (hΦ.eventually (by simp))] with τ hτ
      have hd := hτ.differentiableAt (by norm_num)
      have hh := hd.hasFDerivAt.comp 0 (hasFDerivAt_prodMk_left 0 τ)
      exact (DFunLike.congr_fun hh.fderiv (bondVariation b u)).trans
        (Interpolation.cellExponentRotatedEval_holds.2 F 1 Q.a Q.chartRadius Q.mirrorRadius k V c X τ b u hd).symm
    have hf : fderiv ℝ (fieldDeriv Q.totalCost V c X) 0 (bondVariation b u) =
        bondDeriv (interpolatedSlope 1 Q.a Q.chartRadius Q.mirrorRadius b.1 (toImaginary u)) V c X := by
      refine ((hTwo (Fin k → ℝ) (StepVariable (finiteCells F)) k (fun q => Φ (q.2, q.1)) 0
        (basisVectors k) (ht.of_le (by exact_mod_cast (show k + 1 ≤ 3 by omega)))).2 _).trans ?_
      exact DFunLike.congr_fun (hev.iteratedFDeriv ℝ k).eq_of_nhds (basisVectors k)
    rw [hf, bondWeight, bondDistToCell, hb, BlockLines.cellSupDist_self, Nat.cast_zero, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    refine (hs.deriv_decay b.1 b.2 (toImaginary u) (by rw [norm_toImaginary]; exact hu) k c X (by omega) hX).trans ?_
    rw [hb]; refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
    · rwa [← one_div, le_div_iff₀ hx, mul_comm]
    · have h4 : (bondSpan Y c : ℝ) ≤ 2 * bondListDistance Y c := by
        norm_cast
        exact bondSpan_le_twice_of_radius BlockLines.cellSupDist_comm BlockLines.cellSupDist_le_add
          fun l => Finset.le_sup (f := fun l => cellSupDist Y (c l).1) (Finset.mem_univ l)
      have h7 : 2 ^ 6 * Q.rate ≤ δ / 8 := by linarith
      linarith only [mul_le_mul_of_nonneg_left h4 hκ.le,
        mul_le_mul_of_nonneg_right h7 (Nat.cast_nonneg (bondListDistance Y c))]

theorem third_le (jet : CostJet Q B Y V) (hκ : 0 < Q.rate) (hB : 0 ≤ B)
    (hk : k ≤ 2) (hX : AreUnitVectors X) (η : StepVariable (finiteCells F))
    (hη : ∀ b, ‖η b‖ ≤ Q.ballRadius) (i j b : FrameChordBond F) (v z u : BondVector) (hu : ‖u‖ = 1) :
    |iteratedFDeriv ℝ 3 (fieldDeriv (Q.blockCost Y) V c X) η
      ![bondVariation i v, bondVariation j z, bondVariation b u]| ≤
      B * spanWeight Q.rate Y c * bondWeight Q.rate Y b * (bondWeight Q.rate Y i * bondWeight Q.rate Y j) *
        (‖v‖ * ‖z‖) := by
  have hr := ChartDisplacement.rotatedEval_contDiffAt (jet.smooth k c X η hη)
  have hh : ContDiffAt ℝ (3 + k : ℕ) (rotatedEval (Q.blockCost Y) V c X) (η, 0) :=
    hr.of_le (by exact_mod_cast (show 3 + k ≤ 5 by omega))
  have hb := Interpolation.AtTop.jointMixedDeriv_bonds_le (Q.blockCost Y) V η c X hh ![i,j,b]
    (fun e he => jet.third k _ e c X η hk hη he hX) ![v,z,u]
  rw [ChartDisplacement.jointMixedDeriv_eq_sndJet _ η V _ _ c X hh] at hb
  have hv : (fun l => bondVariation ((![i,j,b] : Fin 3 → FrameChordBond F) l)
      ((![v,z,u] : Fin 3 → BondVector) l)) = ![bondVariation i v,bondVariation j z,bondVariation b u] :=
    funext fun l => by fin_cases l <;> rfl
  rw [hv] at hb; refine hb.trans ?_
  have hp : (∏ l, ‖(![v,z,u] : Fin 3 → BondVector) l‖) = ‖v‖ * ‖z‖ := by simp [Fin.prod_univ_three, hu]
  rw [hp, mul_comm (‖v‖ * ‖z‖)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg v) (norm_nonneg z))
  obtain ⟨htop, dist⟩ := kernel_distances Y c ![i,j,b]
  simp only [spanWeight, bondWeight, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hB
  exact split_weight hκ.le (Nat.cast_le.mpr htop) (Nat.cast_le.mpr (dist 2))
    (Nat.cast_le.mpr (dist 0)) (Nat.cast_le.mpr (dist 1)) (Nat.cast_nonneg _)

theorem boundAt (hTwo : Calculus.IteratedFDerivParamDiff) (jet : CostJet Q B Y V)
    (ht : ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
      Q.totalCost q.2 (leftTranslate (bondSpread c X q.1) V)) (0, 0))
    (hs : InterpolatedSlopeSmall 1 Q.a Q.chartRadius δ C ω Q.coupling Q.mirrorRadius V)
    (hρ : 0 < Q.ballRadius) (hB : 0 ≤ B) (hx : 0 < Q.coupling) (hκ : 0 < Q.rate)
    (hr : 2 ^ 10 * Q.rate ≤ δ) (hsm : Q.coupling * (C * ω) ≤ 1)
    (hk : k ≤ 2) (hX : AreUnitVectors X) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < Q.ballRadius) :
    |bondDeriv (Q.slopeTerm Y η) V c X| ≤ (1 + B) * spanWeight Q.rate Y c *
      Q.coupling ^ (-(1 / 2) : ℝ) * weightedBallGrowth Q.rate Q.coupling Y η ^ 3 ∧
    ∀ b, bondGradNorm (fun ζ => bondDeriv (Q.slopeTerm Y ζ) V c X) b η ≤
      (1 + B) * spanWeight Q.rate Y c * bondWeight Q.rate Y b * weightedBallGrowth Q.rate Q.coupling Y η ^ 3 := by
  have hz : ∀ b, ‖(0 : StepVariable (finiteCells F)) b‖ ≤ Q.ballRadius := fun _ => by simp [hρ.le]
  have sm (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ Q.ballRadius) :
      ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        Q.blockCost Y q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η) :=
    (jet.smooth k c X η hη).of_le (by norm_num)
  let A := fieldDeriv (Q.blockCost Y) V c X
  let L := (fderiv ℝ (fieldDeriv Q.totalCost V c X) 0).comp (ColdHalfLaw.blockMask Y)
  have ev : (fun ζ => bondDeriv (Q.slopeTerm Y ζ) V c X) =ᶠ[𝓝 η] fun ζ => Q.coupling * eulerError A L ζ := by
    filter_upwards [(YangMills.isOpen_coordinateNorm_lt (ι := FrameChordBond F) (E := BondVector) Q.ballRadius).mem_nhds hη] with ζ hζ
    exact euler_commute (G := fun q => Q.blockCost Y q.2 (leftTranslate (bondSpread c X q.1) V))
      (R := fun q => Q.totalCost q.2 (leftTranslate (bondSpread c X q.1) V))
      (η := ζ) hTwo hk (basisVectors k) Q.coupling (ColdHalfLaw.blockMask Y) (sm ζ fun b => (hζ b).le) (sm 0 hz) ht
  have ha (ζ : StepVariable (finiteCells F)) (hζ : ∀ b, ‖ζ b‖ ≤ Q.ballRadius) : ContDiffAt ℝ (3 : ℕ) A ζ :=
    ParameterListDerivatives.contDiffAt_sndJet (ChartDisplacement.rotatedEval_contDiffAt
      (jet.smooth k c X ζ hζ)) (show 3 + k ≤ 5 by omega) (basisVectors k)
  have he := euler_bounds (A := A) (η := η) (w := bondWeight Q.rate Y) (E := spanWeight Q.rate Y c) L hx hB
    (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) ha (third_le c X jet hκ hB hk hX)
    (stationary (Q := Q) (Y := Y) c X hTwo ht hs hx hκ hr hsm hk hX) (fun b => (hη b).le)
    (one_le_weightedBallGrowth Q.rate Q.coupling Y η) ((le_add_of_nonneg_left zero_le_one).trans (growth_sum hκ.le Y η))
  refine ⟨(congrArg abs ev.eq_of_nhds).le.trans he.1, fun b => ?_⟩
  · unfold bondGradNorm; simpa only [ev.fderiv_eq] using! he.2 b

theorem bounds (hTwo : Calculus.IteratedFDerivParamDiff)
    {T : ColdStepAtMirrorFrames.StepParameters} {x : ℝ} {f : LocalFamily} (B : ℝ) (V : F.GaugeField F.top) (Y : F.Cell)
    (hB : 0 ≤ B) (hx : 0 < x) (hκ : 0 < T.κ) (hρ : 0 < T.ballRadius) (hr : 2 ^ 10 * T.κ ≤ δ)
    (hsm : x * (C * ω) ≤ 1) (hs : InterpolatedSlopeSmall 1 T.a T.chainParams.ρA δ C ω x (frameRadius x) V)
    (jets : ∀ Y, CostJet (coldHalfLawAt T x f) B Y V)
    (hsum : ∀ η (W : F.GaugeField F.top), ∑ Y ∈ finiteCells F, (coldHalfLawAt T x f).blockCost Y η W =
      (coldHalfLawAt T x f).totalCost η W) :
    HasRemainderBounds T x (1 + B) Y ((coldHalfLawAt T x f).slopeTerm Y) V := by
  let Q := coldHalfLawAt T x f
  have hz : ∀ b, ‖(0 : StepVariable (finiteCells F)) b‖ ≤ T.ballRadius := fun _ => by simp [hρ.le]
  have sm (k) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions)
      (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
      ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        Q.blockCost Y q.2 (leftTranslate (bondSpread c X q.1) V)) (0, η) :=
    ((jets Y).smooth k c X η hη).of_le (by norm_num)
  have tot (k) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :
      ContDiffAt ℝ 3 (fun q : (Fin k → ℝ) × StepVariable (finiteCells F) =>
        Q.totalCost q.2 (leftTranslate (bondSpread c X q.1) V)) (0, 0) := by
    unfold Q; simp_rw [← hsum]
    exact ContDiffAt.sum fun Y _ => ((jets Y).smooth k c X 0 hz).of_le (by norm_num)
  have hbound (k) (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) :=
    boundAt c X hTwo (jets Y) (tot k c X) hs hρ hB hx hκ hr hsm
  exact ⟨fun η k c X hη => euler_smooth
      (G := fun q => Q.blockCost Y q.2 (leftTranslate (bondSpread c X q.1) V))
      (R := fun q => Q.totalCost q.2 (leftTranslate (bondSpread c X q.1) V)) (η := η)
      x (ColdHalfLaw.blockMask Y) (sm k c X η hη)
      (sm k c X 0 hz) (tot k c X),
    fun k c X hk hX η hη => (hbound k c X hk hX η hη).1,
    fun k c X hk hX η b hη => (hbound k c X (by omega) hX η hη).2 b⟩
end SlopeTermSlot
open SlopeTermSlot in
theorem slopeTermBoundsStatement_holds (hFB : interpolatedFramesStatement)
    (hK : ResponseInTheExpansion.costKernelBoundsStatement)
    (hSum : sumCellSharesEqAction) (hTwo : Calculus.IteratedFDerivParamDiff)
    (hCF : Estimates.frameRadiusGrowthStatement) : slopeTermBoundsStatement := by
  obtain ⟨Cm, Cz, Cr, hP⟩ := hFB
  obtain ⟨B, hB, hKer⟩ := hK
  have hfloors : EventuallyInParameters fun T => 64 ≤ T.n₀ ∧ 1 ≤ T.coupling ∧ 1 ≤ T.Ct ∧
      T.κ ≤ T.chainParams.δ₂ / 2 ^ 14 ∧
      ∀ x, T.coupling ≤ x → T.Ct * x ^ 2 * (T.Ct * Real.exp (-(T.chainParams.δ₂ / 4 * frameRadius x))) ≤ 1 := by
    refine @fun a _ => ⟨0, fun L _ _ c hc => ⟨1, fun Ct hCt => ?_⟩⟩
    obtain ⟨⟨-, -, -, hδ, -⟩, -⟩ := hc.classical
    refine ⟨c.δ₂ / 2 ^ 14, by positivity, fun κ hκ0 hκ => ⟨1, one_pos, fun η₃ _ _ _ => ⟨0, fun nss _ =>
      ⟨1, one_pos, fun σ hσ0 _ p _ => ⟨0, fun Cs _ E _ => ⟨64, fun n₀ hn => ⟨0, fun CE _ => ?_⟩⟩⟩⟩⟩⟩⟩
    obtain ⟨y₀, hy₀, hy⟩ := SummableBounds.frameRadius_bounds hCF Ct Ct hσ0 hδ
    exact ⟨y₀, fun y₁ hy₁ => ⟨hn, hy₀.trans hy₁, hCt, hκ, fun x hx => (hy x (hy₁.trans hx)).2.2.2.1⟩⟩
  refine ⟨fun U => 1 + B U, EventuallyInParameters.mono_ordered (hP.and (hKer.and hfloors)) ?_⟩
  rintro T hDr ⟨hPT, hKT, h64, hy1, hCt1, hκδ, hsmall⟩
  intro t x f F V Y hst; have hfl : T.coupling ≤ x := hst.coupling_le
  have hx1 : 1 ≤ x := hy1.trans hfl; have hx0 : 0 < x := by linarith
  have hPT' := hPT t x hfl; have hρ : 0 < T.ballRadius := div_pos hDr.σ_pos (by norm_num)
  have hκ : 0 < T.κ := hDr.κ_pos
  have hgap : frameGapBound T (frameRadius x) = T.Ct * Real.exp (-(T.chainParams.δ₂ / 4 * frameRadius x)) := rfl
  have hsm := hsmall x hfl; have hCt0 : 0 < T.Ct := by linarith
  obtain ⟨hF, _, n, hside, hn⟩ := id hst.torus; have hodd : Odd F.blockSide := hF.symm ▸ hDr.odd_L
  refine bounds hTwo (B (parametersBeforeSide T)) V Y (hB _).le hx0 hκ hρ ?_ ?_
    (hPT'.one_torus F V 1 hst.torus hst.small_curvature zero_le_one le_rfl).slope
    (fun Y => (hKT t x f F V Y hst).2.2.2.2) ?_
  · rw [le_div_iff₀ (by positivity)] at hκδ; linarith
  · rw [hgap]
    have hE : 0 < T.Ct * Real.exp (-(T.chainParams.δ₂ / 4 * frameRadius x)) := by positivity
    have h4 : x * T.Ct ≤ T.Ct * x ^ 2 := by rw [mul_comm x]; exact mul_le_mul_of_nonneg_left (by nlinarith) hCt0.le
    rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right h4 hE.le).trans hsm
  · exact fun η W => (hSum F T.a _ W (zero_le_one.trans hDr.one_le_a) hodd (fun i => by rw [hside]; omega)).2
end WeightedResponses
end YangMills.Construction
end

namespace YangMills.Construction.ResponseInTheExpansion
open RenormalizationStepParameters StepSettings TorusLumps TorusFields StepCosts BlockAverages ColdStepAtMirrorFrames
structure FrameLawFacts (R : StepSetup) {n : ℕ} [NeZero n] (V : TorusField n) : Prop where
  radius_pos : 0 < R.ballRadius
  continuous : Continuous (coldFieldAboveFrames R V)
  chart : ∀ k : StepVariable (finiteCells (torusFrame R.params.side R.depth n)), (∀ b, ‖k b‖ < R.ballRadius) →
    ∃ η : FreeCoords (coldChartSetting R V).free, (∀ b, coordNorm (η b) < R.ballRadius) ∧
      (coldChartSetting R V).field η = coldFieldAboveFrames R V k
  isCold_above : ∀ k : StepVariable (finiteCells (torusFrame R.params.side R.depth n)), (∀ b, ‖k b‖ < R.ballRadius) →
    IsCold R.params.threshold (coldFieldAboveFrames R V k)
  share_above : ∀ k : StepVariable (finiteCells (torusFrame R.params.side R.depth n)), (∀ b, ‖k b‖ < R.ballRadius) → ∀ y,
    levelShare R.params.coupling R.params.side R.depth Finset.univ y (coldFieldAboveFrames R V k) =
      minimalSiteShare (F := torusFrame R.params.side R.depth n) R.params.coupling
        (torusSiteInFrame (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).depth y)
        (readAtLevel (torusFrame R.params.side R.depth n) (torusFrame R.params.side R.depth n).depth (coldFieldAboveFrames R V k))
  odd_side : Odd R.params.side
  two_le : 2 ≤ n
def coldHalfLawIsLawStatement : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V →
      Dilation.IsBallLaw R.ballRadius (coldHalfLawOf R).radialWeight
        ((coldHalfLawOf R).exponent (coldTopField R V)) ∧ FrameLawFacts R V

structure ScoresAboveFrames (R : StepSetup) {n : ℕ} [NeZero n] (V : TorusField n) : Prop extends FrameLawFacts R V where
  isBallLaw : Dilation.IsBallLaw R.ballRadius (coldHalfLawOf R).radialWeight
    ((coldHalfLawOf R).exponent (coldTopField R V))
  coupling_pos : 0 < R.coupling
  params_coupling_pos : 0 < R.params.coupling
  score_above : ∀ c : TorusBond n, BondScoreAboveCold R V c
def scoresAboveFramesStatement : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V → ScoresAboveFrames R V
end YangMills.Construction.ResponseInTheExpansion
