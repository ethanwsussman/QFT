import YangMills.Response.Frames.TreeResponseOfTheLeastCoordinatesProof
import YangMills.Polymers.Frames.FirstVariationAtAFlatField
import YangMills.Polymers.Frames.ThroughTheMovedChart
import YangMills.Polymers.Bounds.ExpansionOfAMeanInTheTop
open scoped Classical
namespace YangMills.Construction.ColdStepAtMirrorFrames
open scoped Quaternion Topology
section
open BlockAverages
variable {F : BlockFrame}
namespace FlatResponse
theorem isSmallCurvature_leftTranslate_uniform {j : ℕ} (v : F.Site j → Fin 4 → imaginaryQuaternions) {s ε : ℝ}
    (hε : ∀ x i, ‖v x i‖ ≤ ε) (hs : 4 * ε < s) : IsSmallCurvature s (leftTranslate v (uniformField F j)) := fun p _ => (FlatBondVariation.plaquetteDefect_leftTranslate_le v p ε hε).trans_lt hs
theorem eq_smul_of_conj_fixed (X D : imaginaryQuaternions) (hu : (X : ℍ[ℝ]) ∈ unitary ℍ[ℝ])
    (hfix : (X : ℍ[ℝ]) * (D : ℍ[ℝ]) * star (X : ℍ[ℝ]) = (D : ℍ[ℝ])) : D = (-((D : ℍ[ℝ]) * (X : ℍ[ℝ])).re) • X := by
  have hstar : star ((D : ℍ[ℝ]) * (X : ℍ[ℝ])) = (D : ℍ[ℝ]) * (X : ℍ[ℝ]) := by
    rw [star_mul, star_eq_neg_of_re_eq_zero X.2, star_eq_neg_of_re_eq_zero D.2, neg_mul_neg]
    simpa only [mul_assoc _ (star (X : ℍ[ℝ])), hu.1, mul_one] using congrArg (fun q => q * (X : ℍ[ℝ])) hfix
  have h := congrArg (fun q => q * star (X : ℍ[ℝ])) (Quaternion.star_eq_self.mp hstar)
  apply Subtype.ext
  rw [mul_assoc, hu.2, mul_one, Quaternion.coe_mul_eq_smul, star_eq_neg_of_re_eq_zero X.2, smul_neg] at h
  simpa only [Submodule.coe_smul, neg_smul, Submodule.coe_neg] using h
theorem adjointMap_minimizingCoordinates_of_gauge_fixed {a : ℝ} {L : ℕ} {c : ColdChainParameters}
    (hT : MinimizingChartGaugeCovariant) (hL : Odd L) (hc : c.Admissible a L) (hF : IsBlockTorus L F)
    (V : F.GaugeField F.top) (hV : IsSmallCurvature c.σA V) (γ : F.Cell → UnitQuaternion)
    (hg : gaugeTransform γ V = V) (x : F.Site F.depth) (i : Fin 4) : adjointMap (γ (enclosingCell x))
    (minimizingCoordinates a (finiteCells F) V c.ρA x i) = minimizingCoordinates a (finiteCells F) V c.ρA x i := by
  have hπ : c.ρA < Real.pi := by linarith [Real.pi_gt_three, hc.classical.1.2.1]
  have hOdd : Odd F.blockSide := by rw [hF.1]; exact hL
  have hs := hF.2.extent_ge (by decide : 2 ≤ 64)
  obtain ⟨hw, hu⟩ := TopLevelSites.minimizingCoordinates_unique hOdd hs hπ
    (hc.estimates F c.σA V hF hc.positivity.2.2.2.1 le_rfl hV).minimizer
  have ht := hT F a c.ρA V _ γ hOdd hs hw; erw [hg] at ht
  exact congrFun (congrFun (hu _ ht) x) i
end FlatResponse
open FlatResponse in
theorem flatCoordinatesScalar_of_gaugeCovariance (hT : MinimizingChartGaugeCovariant) : FlatCoordinatesScalar := by
  intro a L c hL hc F b e X hF hX; have hσ : 0 < c.σA := hc.positivity.2.2.2.1
  constructor
  · exact torusCoordinate_uniformField_zero hc hF.1 hF.2 b
  · have hOdd : Odd F.blockSide := hF.1.symm ▸ hL
    have : ∀ i, NeZero (F.period F.top i) := fun i =>
      ⟨(F.period_pos_of_pos hOdd.pos (i := i) (hF.2.extent_ge (by decide : 1 ≤ 64) i) F.top).ne'⟩
    have hx : ‖(X : ℍ[ℝ])‖ = 1 := hX
    have hu : (X : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
      simpa only [hx, inv_one, one_smul] using smul_inv_norm_mem_unitary (X : ℍ[ℝ])
        (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero))
    let g : UnitQuaternion := ⟨_, hu⟩
    have hfix : (g : ℍ[ℝ]) * (X : ℍ[ℝ]) * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]) = (X : ℍ[ℝ]) := by
      change (X : ℍ[ℝ]) * (X : ℍ[ℝ]) * star (X : ℍ[ℝ]) = _; rw [mul_assoc, hu.2, mul_one]
    set H : (Fin 1 → ℝ) → imaginaryQuaternions := fun τ =>
      torusCoordinate a c.ρA b (leftTranslate (bondSpread ![e] ![X] τ) (uniformField F F.top)) with hH
    let Lad : imaginaryQuaternions →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap (adjointMap g)
    have hsp (τ : Fin 1 → ℝ) (x) (i) : bondSpread ![e] ![X] τ x i = if e = (x, i) then τ 0 • X else 0 := by
      simp [bondSpread]
    have hev : H =ᶠ[𝓝 0] fun τ => Lad (H τ) := by
      filter_upwards [eventually_isSmallCurvature_of_bondSpread
        (uniformField_small (F := F) (j := F.top) hσ) ![e] ![X]] with τ hcold
      have hgf : gaugeTransform (fun _ => g) (leftTranslate (bondSpread ![e] ![X] τ) (uniformField F F.top)) =
          leftTranslate (bondSpread ![e] ![X] τ) (uniformField F F.top) := funext fun x => funext fun i => by
        simp only [gaugeTransform, leftTranslate, uniformField, mul_one, hsp]
        exact FlatBondVariation.conjugate_marked hfix (e = (x, i)) (τ 0)
      exact (adjointMap_minimizingCoordinates_of_gauge_fixed hT hL hc hF _ hcold (fun _ => g) hgf b.1 b.2).symm
    have hD : bondDeriv (torusCoordinate a c.ρA b) (uniformField F F.top) ![e] ![X] = fderiv ℝ H 0 (Pi.single 0 1) := by
      rw [bondDeriv, iteratedFDeriv_one_apply]
    rw [hD]; by_cases hdiff : DifferentiableAt ℝ H 0
    · have he := (hev.fderiv_eq (𝕜 := ℝ)).trans (Lad.hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
      refine eq_smul_of_conj_fixed X _ hu ?_
      exact congrArg (fun v : imaginaryQuaternions => (v : ℍ[ℝ])) (DFunLike.congr_fun he.symm (Pi.single 0 1))
    · rw [fderiv_zero_of_not_differentiableAt hdiff]; simp

theorem firstDerivVanishesAtUniform : FirstDerivVanishesAtUniform := fun F j G s c X hs hinv _ => FlatBondVariation.bondDeriv_eq_zero G hs hinv c X
end

open YangMills.Construction.BlockAverages YangMills.Construction.Estimates YangMills.Construction.GaugeAlongMotion
variable {F : BlockFrame}
namespace GradientInvariance
theorem adjointAction_one (v : imaginaryQuaternions) : adjointAction (1 : UnitQuaternion) v = v := by
  apply Subtype.ext; simp [adjointAction]
end GradientInvariance
open GradientInvariance in
theorem secondDerivGradientInvariant_holds (hS : SecondOrderAlongMotionFormula) (hG : gaugeAlongMotionStatement) :
    SecondDerivGradientInvariant := fun F j T G s X₀ X₁ φ₀ φ₁ a₀ a₁ hT hper hs hsm hinv hX₀ hX₁ => by
  have : ∀ i, NeZero (F.period j i) := fun i => ⟨hper i⟩
  letI : Fintype (F.Site j) := Fintype.ofFinite _
  let A (x : F.Site j) (i : Fin 4) : (Fin 2 → ℝ) →L[ℝ] imaginaryQuaternions :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (a₀ x i • X₀) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (a₁ x i • X₁)
  let α := fun τ x i => A x i τ
  let ψ : Fin 2 → F.Site j → imaginaryQuaternions := ![fun x => φ₀ x • X₀, fun x => φ₁ x • X₁]
  have hαC (x) (i) : ContDiffAt ℝ 3 (fun τ => α τ x i) 0 := (A x i).contDiff.contDiffAt
  have hα0 (x) (i) : α 0 x i = 0 := map_zero (A x i)
  have hsng (l : Fin 2) : (![l] : Fin 1 → Fin 2) = fun _ => l :=
    funext fun m => congrArg (![l] : Fin 1 → Fin 2) (Subsingleton.elim m 0)
  have hdir (l : Fin 2) (x) (i) : motionComponent α (fun _ : Fin 1 => l) x i = A x i (Pi.single l 1) := by
    rw [motionComponent, iteratedFDeriv_one_apply]
    change fderiv ℝ (A x i) 0 (Pi.single l 1) = _; rw [(A x i).fderiv]
  let components := fun q (e : Fin q → Fin 2) => motionComponent α e
  have hAb (q) (e : Fin q → Fin 2) (x) (i) : ‖motionComponent α e x i‖ ≤ ‖components q‖ := (norm_le_pi_norm
    (components q e x) i).trans ((norm_le_pi_norm (components q e) x).trans (norm_le_pi_norm (components q) e))
  have hBb (x l) : ‖ψ l x‖ ≤ ‖ψ‖ := (norm_le_pi_norm (ψ l) x).trans (norm_le_pi_norm ψ l)
  obtain ⟨_, _, hall⟩ := hG 3 (fun q => ‖components q‖) ‖ψ‖ (fun _ => norm_nonneg _) (norm_nonneg _)
  obtain ⟨α', h0', hC', hev, hp', -⟩ := hall F j 2 (uniformField F j) α ψ (fun _ _ _ => 1) hper hα0 hαC
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl) (fun q e x i l _ => by rw [mul_one]; exact hAb q e x i)
    (fun x i l => ⟨by rw [mul_one]; exact hBb x l, by rw [mul_one]; exact hBb _ l⟩)
  have h1 (c : Fin 1 → F.Site j × Fin 4) (X : Fin 1 → imaginaryQuaternions) (hX : AreUnitVectors X) :
      bondDeriv G (uniformField F j) c X = 0 := firstDerivVanishesAtUniform F j G s c X hs hinv hX
  have hq0 (x) (i) : motionComponent α' ![0] x i = (a₀ x i + (φ₀ x - φ₀ (x + unitStep j i))) • X₀ := by
    rw [hsng, hp' (by norm_num) 0 x i, hdir]
    simp [A, ψ, uniformField, GradientInvariance.adjointAction_one, add_smul, sub_smul]; abel
  have hq1 (x) (i) : motionComponent α' ![1] x i = (a₁ x i + (φ₁ x - φ₁ (x + unitStep j i))) • X₁ := by
    rw [hsng, hp' (by norm_num) 1 x i, hdir]
    simp [A, ψ, uniformField, GradientInvariance.adjointAction_one, add_smul, sub_smul]; abel
  have I1 := hS F j T G (uniformField F j) α' _ _ X₀ X₁ hT hsm h1 h0' hC' hq0 hq1
  have I2 := hS F j T G (uniformField F j) α a₀ a₁ X₀ X₁ hT hsm h1 hα0 hαC (fun x i => by rw [hsng, hdir]; simp [A])
    (fun x i => by rw [hsng, hdir]; simp [A])
  have hcold : ∀ᶠ τ in 𝓝 0, IsSmallCurvature s (leftTranslate (α τ) (uniformField F j)) := by
    refine eventually_isSmallCurvature_of_continuous_links (fun τ => leftTranslate (α τ) (uniformField F j))
      (fun x i => (TorusFields.continuous_expUnit.comp ?_).mul continuous_const) ?_
    · exact (A x i).continuous
    · have hzero : leftTranslate (α 0) (uniformField F j) = uniformField F j := by
        funext x i; simp [leftTranslate, hα0, expUnit_at_zero]
      exact hzero.symm ▸ uniformField_small hs
  have hevG : (fun τ => G (leftTranslate (α' τ) (uniformField F j))) =ᶠ[𝓝 0]
      fun τ => G (leftTranslate (α τ) (uniformField F j)) := by
    filter_upwards [hev, hcold] with τ hτ hsmall
    show G _ = G _; rw [← hτ, hinv _ _ hsmall]
  suffices e3 : iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α' τ) (uniformField F j))) 0 =
      iteratedFDeriv ℝ 2 (fun τ => G (leftTranslate (α τ) (uniformField F j))) 0 by rw [← I2, ← e3, I1]
  · exact (Filter.EventuallyEq.iteratedFDeriv ℝ hevG 2).eq_of_nhds
end YangMills.Construction.ColdStepAtMirrorFrames
