import YangMills.Moments.Correlations.MomentsOfTheResponsesInALimitFieldProof
import YangMills.Minimizers.Chains.ChainsAtTheSameOffsets
open scoped Quaternion
namespace YangMills.Construction.MomentLaw
namespace GoodConfigCutoff
section Sites
variable {n : ℕ} [NeZero n]
private theorem mem_supBall_iff {o z : TorusFields.TorusSite n} {r : ℝ} :
    z ∈ ResponseInTheExpansion.supBall o r ↔ (TorusFields.supDist z o : ℝ) ≤ r := by
  simp [ResponseInTheExpansion.supBall]
private theorem plaquetteInBox_of_corners {o x : TorusFields.TorusSite n} {μ ν : Fin 4} {R : ℕ} {Rr : ℝ}
    (hR : (R : ℝ) ≤ Rr) (h : μ < ν) (h0 : TorusFields.supDist x o ≤ R) (h1 : TorusFields.supDist
    (x + TorusFields.unitStep n μ) o ≤ R) (h2 : TorusFields.supDist (x + TorusFields.unitStep n ν) o ≤ R)
    (h3 : TorusFields.supDist (x + TorusFields.unitStep n μ + TorusFields.unitStep n ν) o ≤ R) :
    MomentLaw.PlaquetteInBox o Rr (x, μ, ν) := by
  have key : ∀ z : TorusFields.TorusSite n, TorusFields.supDist z o ≤ R → z ∈ ResponseInTheExpansion.supBall o Rr :=
    fun z hz => mem_supBall_iff.2 (le_trans (by exact_mod_cast hz) hR)
  refine ⟨h, fun z hz => ?_⟩
  simp only [TorusFields.plaquetteVertices, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact key _ h0
  · exact key _ h1
  · exact key _ h2
  · exact key _ h3
private theorem curvature_le_boxCurvature (o : TorusFields.TorusSite n) (R : ℝ) (W : TorusFields.TorusField n)
    {x : TorusFields.TorusSite n} {μ ν : Fin 4} (h : MomentLaw.PlaquetteInBox o R (x, μ, ν)) :
    TorusFields.curvature W x μ ν ≤ MomentLaw.boxCurvature o R W := le_ciSup
    (f := fun p : {p : TorusFields.TorusPlaquette n // MomentLaw.PlaquetteInBox o R p} =>
    TorusFields.curvature W p.1.1 p.1.2.1 p.1.2.2) (Set.finite_range _).bddAbove ⟨(x, μ, ν), h⟩
private theorem boxCurvature_nonneg (o : TorusFields.TorusSite n) (R : ℝ) (W : TorusFields.TorusField n) :
    0 ≤ MomentLaw.boxCurvature o R W := Real.iSup_nonneg fun _ => norm_nonneg _
end Sites
-- Chord
private theorem norm_minimalLog_le_of_near_one (g : BlockAverages.UnitQuaternion) (h : ‖(g : ℍ[ℝ]) - 1‖ ≤ 1) :
    ‖(LumpContours.minimalLog g : ℍ[ℝ])‖ ≤ 4 / 3 * ‖(g : ℍ[ℝ]) - 1‖ := by
  rw [GaugeFixing.norm_coe_sub_one_eq_two_mul_sin_half_minimalLog]
  set θ := ‖(LumpContours.minimalLog g : ℍ[ℝ])‖; have h0 : 0 ≤ θ := norm_nonneg _
  have h2 : θ ≤ 2 := (GaugeFixing.norm_minimalLog_le g).trans (by linarith)
  rcases h0.eq_or_lt with hzero | hpos
  · rw [← hzero]; norm_num
  · have ht : 0 < θ / 2 := by linarith
    have hsq : (θ / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq ht.le, Real.sin_gt_sub_cube ht]
section
variable {n : ℕ} [NeZero n]
-- Cut
private noncomputable def plaquetteBonds (ℓ : TorusLumps.StepParameters) (W : TorusFields.TorusField n)
    (o x : TorusFields.TorusSite n) (μ ν : Fin 4) : Fin 4 → BlockAverages.imaginaryQuaternions :=
  ![MomentLaw.axialCoords ℓ W o (x, μ), MomentLaw.axialCoords ℓ W o (x + TorusFields.unitStep n μ, ν),
    MomentLaw.axialCoords ℓ W o (x + TorusFields.unitStep n ν, μ), MomentLaw.axialCoords ℓ W o (x, ν)]
private noncomputable def plaquetteCuts (o : TorusFields.TorusSite n) (m : ℕ) (x : TorusFields.TorusSite n) (μ ν : Fin 4) :
    Fin 4 → ℝ := fun i =>
  MomentLaw.cutoffProfile o m (![x, x + TorusFields.unitStep n μ, x + TorusFields.unitStep n ν, x] i)
private theorem distFromOne_fourPlaquette_plaquetteBonds (ℓ : TorusLumps.StepParameters)
    (W : TorusFields.TorusField n) (o x : TorusFields.TorusSite n) (μ ν : Fin 4) :
    ColdStepAtMirrorFrames.BlockOffsets.distFromOne (ColdStepAtMirrorFrames.fourPlaquette (plaquetteBonds ℓ W o x μ ν)) =
      TorusFields.curvature W x μ ν := by
  let V : TorusFields.TorusField n := fun y j => BlockAverages.expUnit (MomentLaw.axialCoords ℓ W o (y, j))
  have he : V = TorusFields.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W :=
    funext fun y => funext fun j => GaugeFixing.expUnit_minimalLog _
  change TorusFields.curvature V x μ ν = _; rw [he, TorusFields.curvature_gaugeTransform]
private theorem holonomy_expField (ℓ : TorusLumps.StepParameters) (W : TorusFields.TorusField n)
    (o : TorusFields.TorusSite n) (m : ℕ) (w : ℝ) (x : TorusFields.TorusSite n) (μ ν : Fin 4) :
    TorusFields.holonomy (MomentLaw.expField w (MomentLaw.cutoffCoords ℓ W o m)) x μ ν =
      ColdStepAtMirrorFrames.fourPlaquette fun i => (w * plaquetteCuts o m x μ ν i) • plaquetteBonds ℓ W o x μ ν i := by
  change TorusFields.holonomy _ x μ ν = TorusFields.holonomy
    (fun y j => BlockAverages.expUnit ((w * MomentLaw.cutoffProfile o m y) • MomentLaw.axialCoords ℓ W o (y, j))) x μ ν
  unfold MomentLaw.expField MomentLaw.cutoffCoords
  simp only [smul_smul]
-- Core
private theorem norm_axialCoords_le
    (ℓ : TorusLumps.StepParameters) (W : TorusFields.TorusField n) (o : TorusFields.TorusSite n) (m : ℕ)
    (hn : 4 * m + 2 < n) (hs : 3 * (2 * (m : ℝ) + 1) * MomentLaw.boxCurvature o (2 * (m : ℝ)) W ≤ 1)
    (b : TorusFields.TorusBond n) (h1 : TorusFields.supDist b.1 o ≤ 2 * m)
    (h2 : TorusFields.supDist (b.1 + TorusFields.unitStep n b.2) o ≤ 2 * m) : ‖(MomentLaw.axialCoords ℓ W o b : ℍ[ℝ])‖ ≤
      4 * ((TorusFields.supDist b.1 o : ℝ) + 1) * MomentLaw.boxCurvature o (2 * (m : ℝ)) W := by
  have hv0 := boxCurvature_nonneg o (2 * (m : ℝ)) W
  set v := MomentLaw.boxCurvature o (2 * (m : ℝ)) W with hv
  obtain ⟨r, hrm, hrd, h1', h2'⟩ : ∃ r : ℕ, r ≤ 2 * m ∧ r ≤ TorusFields.supDist b.1 o + 1 ∧
      TorusFields.supDist b.1 o ≤ r ∧ TorusFields.supDist (b.1 + TorusFields.unitStep n b.2) o ≤ r :=
    ⟨min (TorusFields.supDist b.1 o + 1) (2 * m), min_le_right _ _, min_le_left _ _, le_min (Nat.le_succ _) h1,
      le_min (BoxGaussian.supDist_add_unitStep_le_succ _ _ _) h2⟩
  have hRr : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hrm
  have hg := axialGaugePathBounds_holds.2.1 ℓ n o W r v (by omega) hv0
    (fun x μ ν hμ a0 a1 a2 a3 =>
      curvature_le_boxCurvature o _ W (plaquetteInBox_of_corners hRr hμ a0 a1 a2 a3)) b h1' h2'
  have hrd' : (r : ℝ) ≤ (TorusFields.supDist b.1 o : ℝ) + 1 := by exact_mod_cast hrd
  have hd : (TorusFields.supDist b.1 o : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h1
  have hg' : ‖((ResponseInTheExpansion.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W b :
      BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 3 * ((TorusFields.supDist b.1 o : ℝ) + 1) * v :=
    hg.trans (mul_le_mul_of_nonneg_right (by linarith) hv0)
  have hsm : ‖((ResponseInTheExpansion.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W b :
      BlockAverages.UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 1 :=
    hg'.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith) hv0) hs)
  have hl := norm_minimalLog_le_of_near_one _ hsm
  show ‖(LumpContours.minimalLog (ResponseInTheExpansion.gaugeTransform (ResponseInTheExpansion.axialGaugeAt ℓ W o) W b) :
    ℍ[ℝ])‖ ≤ _
  linarith
private theorem plaquette_size_bounds {S Y v : ℝ} (hY : 1 ≤ Y) (hS0 : 0 ≤ S) (hS : S ≤ 16 * Y * v)
    (hs : 1024 * Y ^ 2 * v ≤ 1) (hv0 : 0 ≤ v) : S ≤ 1 ∧ 4 * S ^ 2 ≤ v := by
  refine ⟨hS.trans ((mul_le_mul_of_nonneg_right (show 16 * Y ≤ 1024 * Y ^ 2 by nlinarith) hv0).trans hs), ?_⟩
  nlinarith [(pow_le_pow_left₀ hS0 hS 2 : S ^ 2 ≤ (16 * Y * v) ^ 2), mul_le_mul_of_nonneg_right hs hv0]
private theorem corners_near_or_plaquetteCuts_eq_zero (o : TorusFields.TorusSite n)
    {m : ℕ} (hm : 2 ≤ m) (x : TorusFields.TorusSite n) (μ ν : Fin 4) :
    (TorusFields.supDist x o ≤ 2 * m ∧ TorusFields.supDist (x + TorusFields.unitStep n μ) o ≤ 2 * m ∧
    TorusFields.supDist (x + TorusFields.unitStep n ν) o ≤ 2 * m ∧ TorusFields.supDist
    (x + TorusFields.unitStep n μ + TorusFields.unitStep n ν) o ≤ 2 * m) ∨ ∀ i, plaquetteCuts o m x μ ν i = 0 := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  have a1 := BoxGaussian.supDist_add_unitStep_le_succ x o μ
  have a2 := BoxGaussian.supDist_le_add_unitStep_succ x o μ
  have a3 := BoxGaussian.supDist_add_unitStep_le_succ x o ν
  have a4 := BoxGaussian.supDist_le_add_unitStep_succ x o ν
  have a5 := BoxGaussian.supDist_add_unitStep_le_succ (x + TorusFields.unitStep n μ) o ν
  have a7 := BoxGaussian.supDist_add_unitStep_le_succ (x + TorusFields.unitStep n ν) o μ
  rw [add_right_comm] at a7
  have z0 := CutoffProfile.eq_zero_of_far o x hm (by omega)
  intro i
  fin_cases i
  · exact z0
  · exact CutoffProfile.eq_zero_of_far o (x + TorusFields.unitStep n μ) hm (by omega)
  · exact CutoffProfile.eq_zero_of_far o (x + TorusFields.unitStep n ν) hm (by omega)
  · exact z0
private theorem cutoffPlaquette_le (ℓ : TorusLumps.StepParameters)
    (W : TorusFields.TorusField n) (o : TorusFields.TorusSite n) {m : ℕ} (hm : 2 ≤ m) (hn : 4 * m + 2 < n)
    (hs : 1024 * (2 * (m : ℝ) + 1) ^ 2 * MomentLaw.boxCurvature o (2 * (m : ℝ)) W ≤ 1) {w : ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (x : TorusFields.TorusSite n) {μ ν : Fin 4} (hμ : μ < ν) :
    let b := fun i => (w * plaquetteCuts o m x μ ν i) • plaquetteBonds ℓ W o x μ ν i
    max (ColdStepAtMirrorFrames.BlockOffsets.distFromOne (ColdStepAtMirrorFrames.fourPlaquette b))
      ‖(b 0 : ℍ[ℝ]) + (b 1 : ℍ[ℝ]) - (b 2 : ℍ[ℝ]) - (b 3 : ℍ[ℝ])‖ ≤ 60 * MomentLaw.boxCurvature o (2 * (m : ℝ)) W := by
  dsimp only
  have hv0 := boxCurvature_nonneg o (2 * (m : ℝ)) W
  rcases corners_near_or_plaquetteCuts_eq_zero o hm x μ ν with ⟨h0, h1, h2, h3⟩ | hz
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hgap : ColdStepAtMirrorFrames.BlockOffsets.distFromOne (ColdStepAtMirrorFrames.fourPlaquette
      (plaquetteBonds ℓ W o x μ ν)) ≤ MomentLaw.boxCurvature o (2 * (m : ℝ)) W := by
      rw [distFromOne_fourPlaquette_plaquetteBonds]
      exact curvature_le_boxCurvature o _ W
        (plaquetteInBox_of_corners (R := 2 * m) (by push_cast; exact le_rfl) hμ h0 h1 h2 h3)
    set v := MomentLaw.boxCurvature o (2 * (m : ℝ)) W with hv
    have hs3 : 3 * (2 * (m : ℝ) + 1) * v ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show 3 * (2 * (m : ℝ) + 1) ≤ 1024 * (2 * (m : ℝ) + 1) ^ 2 by nlinarith) hv0).trans hs
    have q : ∀ b : TorusFields.TorusBond n, TorusFields.supDist b.1 o ≤ 2 * m →
        TorusFields.supDist (b.1 + TorusFields.unitStep n b.2) o ≤ 2 * m →
        ‖MomentLaw.axialCoords ℓ W o b‖ ≤ 4 * (2 * (m : ℝ) + 1) * v := fun b a c => by
      have hd : (TorusFields.supDist b.1 o : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast a
      exact (norm_axialCoords_le ℓ W o m hn hs3 b a c).trans (mul_le_mul_of_nonneg_right (by linarith) hv0)
    have b0 := q (x, μ) h0 h1; have b1 := q (x + TorusFields.unitStep n μ, ν) h1 h3
    have b2 := q (x + TorusFields.unitStep n ν, μ) h2 (by
      show TorusFields.supDist (x + TorusFields.unitStep n ν + TorusFields.unitStep n μ) o ≤ _
      rw [add_right_comm]
      exact h3)
    have b3 := q (x, ν) h0 h2
    have hm20 : 1 / ((m : ℝ) - 1) * (4 * (2 * (m : ℝ) + 1) * v) ≤ 20 * v := by
      rw [← mul_assoc, div_mul_eq_mul_div, one_mul]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith)) hv0
    set a := plaquetteBonds ℓ W o x μ ν with ha; set c := plaquetteCuts o m x μ ν with hc
    have hsize : ∑ i, ‖a i‖ ≤ 16 * (2 * (m : ℝ) + 1) * v := by
      rw [Fin.sum_univ_four]
      show ‖MomentLaw.axialCoords ℓ W o (x, μ)‖ + ‖MomentLaw.axialCoords ℓ W o (x + TorusFields.unitStep n μ, ν)‖ +
        ‖MomentLaw.axialCoords ℓ W o (x + TorusFields.unitStep n ν, μ)‖ + ‖MomentLaw.axialCoords ℓ W o (x, ν)‖ ≤ _
      linarith only [b0, b1, b2, b3]
    obtain ⟨hS1, hsq⟩ := plaquette_size_bounds (by linarith only [hm'])
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsize hs hv0
    have hw (i) : 0 ≤ w * c i ∧ w * c i ≤ 1 := by
      dsimp only [c, plaquetteCuts]
      exact ⟨mul_nonneg hw0 (CutoffProfile.nonneg o _ m),
        mul_le_one₀ hw1 (CutoffProfile.nonneg o _ m) (CutoffProfile.le_one o _ m)⟩
    refine (ColdStepAtMirrorFrames.scaledPlaquetteBounds a (fun i => w * c i) hw hS1).trans ?_
    rw [Fin.sum_univ_four (f := fun i => |w * c i - w * c 0| * ‖a i‖)]
    have e3 : c 3 = c 0 := rfl
    have t0 := (mul_le_of_le_one_left (ColdStepAtMirrorFrames.BlockOffsets.distFromOne_nonneg _) (hw 0).2).trans hgap
    have edge (i : Fin 4) : |w * MomentLaw.cutoffProfile o m (x + TorusFields.unitStep n i) -
          w * MomentLaw.cutoffProfile o m x| ≤ 1 / ((m : ℝ) - 1) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hw0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans (CutoffProfile.abs_sub_le_of_adjacent o _ _ hm
          (BoxGaussian.supDist_add_unitStep_le_succ x o i) (BoxGaussian.supDist_le_add_unitStep_succ x o i))
    have hB0 : 0 ≤ 1 / ((m : ℝ) - 1) := by positivity
    have t1 : |w * c 1 - w * c 0| * ‖a 1‖ ≤ 20 * v := (mul_le_mul (edge μ) b1 (norm_nonneg _) hB0).trans hm20
    have t2 : |w * c 2 - w * c 0| * ‖a 2‖ ≤ 20 * v := (mul_le_mul (edge ν) b2 (norm_nonneg _) hB0).trans hm20
    simp only [sub_self, abs_zero, zero_mul, zero_add, e3, add_zero]; linarith only [t0, t1, t2, hsq, hv0]
  · have hv : 0 ≤ 60 * MomentLaw.boxCurvature o (2 * (m : ℝ)) W := mul_nonneg (by norm_num) hv0
    simp [hz, ColdStepAtMirrorFrames.fourPlaquette, TorusFields.expUnit_zero,
      ColdStepAtMirrorFrames.BlockOffsets.distFromOne_one, hv]
end
-- Numbers
theorem clusterRange_sq_estimates {x v : ℝ} (hx : (2 : ℝ) ^ 100 ≤ x) (hv : v ≤ x ^ (-(1 / 4) : ℝ)) (hv0 : 0 ≤ v) :
    2 ≤ TorusLumps.clusterRange x ^ 2 ∧ 1024 * (2 * ((TorusLumps.clusterRange x ^ 2 : ℕ) : ℝ) + 1) ^ 2 * v ≤ 1 ∧
      4 * ((TorusLumps.clusterRange x ^ 2 : ℕ) : ℝ) + 2 < x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  set y := x ^ ((1 : ℝ) / 100) with hy
  have hy2 : 2 ≤ y := TorusLumps.le_rpow_hundredth_of_pow_le (by norm_num) hx
  set r := TorusLumps.clusterRange x
  have hr : 2 ≤ r := by exact_mod_cast (hy2.trans (Nat.le_ceil _))
  have hr' : (r : ℝ) < y + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsq : (r : ℝ) ^ 2 ≤ 4 * y ^ 2 := by nlinarith only [hy2, hr', Nat.cast_nonneg (α := ℝ) r]
  have hy25 : y ^ 25 = x ^ ((1 : ℝ) / 4) := by rw [hy, ← Real.rpow_mul_natCast hx0.le]; norm_num
  have hy100 : y ^ 100 = x := by rw [hy, ← Real.rpow_mul_natCast hx0.le]; norm_num
  rw [Real.rpow_neg hx0.le, ← hy25] at hv
  refine ⟨by nlinarith only [hr], ?_, ?_⟩ <;> push_cast
  · refine le_trans (mul_le_mul_of_nonneg_left hv (by positivity)) ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    have h : 2 * (r : ℝ) ^ 2 + 1 ≤ 9 * y ^ 2 := by nlinarith only [hsq, hy2]
    nlinarith only [pow_le_pow_left₀ (by positivity) h 2,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy2 21) (pow_nonneg (by positivity : 0 ≤ y) 4)]
  · nlinarith only [hsq, hy2, hy100, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy2 98) (sq_nonneg y)]
end GoodConfigCutoff
open GoodConfigCutoff
theorem goodConfigCutoffStatement_proof (hW : MomentLaw.scaleWindowStatement) :
    MomentLaw.goodConfigCutoffStatement := by
  unfold MomentLaw.goodConfigCutoffStatement MomentLaw.ForAllPoints
  unfold scaleWindowStatement ForAllPoints at hW
  refine ForAllParameters.mono_on hW ?_; rintro Λ _ ⟨C, c, X₀, hc, hyX, hQ⟩
  refine ⟨C, c, max X₀ ((2 : ℝ) ^ 100), hc, hyX.trans (le_max_left _ _), fun S hx u hu1 hu2 n _ hn W Y hgood => ?_⟩
  obtain ⟨-, -, -, -, hwu⟩ := hQ S ((le_max_left _ _).trans hx); have hx := (max_le_iff.mp hx).2
  let ℓ := Λ.stepParams; let m := S.rangeSq
  let o := S.originSite u n
  obtain ⟨hm, hs, hwidth⟩ := clusterRange_sq_estimates hx hgood.curvature_le (boxCurvature_nonneg _ _ _)
  have hx1 : 1 ≤ S.scaleCoupling := le_trans (by norm_num) hx
  have hxL := (le_self_pow₀ hx1 (by norm_num : (4 : ℕ) ≠ 0)).trans (hwu u hu1 hu2).2
  have hn : 4 * m + 2 < n := by
    suffices h : 4 * (S.rangeSq : ℝ) + 2 < (n : ℝ) by exact_mod_cast h
    rw [hn]; exact hwidth.trans_le hxL
  have hv0 := boxCurvature_nonneg o (2 * (m : ℝ)) W
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs3 : 3 * (2 * (m : ℝ) + 1) * MomentLaw.boxCurvature o (2 * (m : ℝ)) W ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 3 * (2 * (m : ℝ) + 1) ≤ 1024 * (2 * (m : ℝ) + 1) ^ 2 by nlinarith only [hm']) hv0).trans hs
  have hnat : ∀ z : TorusFields.TorusSite n, z ∈ ResponseInTheExpansion.supBall o (2 * (m : ℝ)) →
      TorusFields.supDist z o ≤ 2 * m := fun z hz => by exact_mod_cast mem_supBall_iff.1 hz
  refine ⟨fun c h1 h2 => norm_axialCoords_le ℓ W o m hn hs3 c (hnat _ h1) (hnat _ h2),
    ?_, ?_, ResponseInTheExpansion.axialGaugeAt ℓ W o, ?_, fun c h1 _ => ?_⟩
  · rintro ⟨⟨x, μ, ν⟩, hμ⟩
    have h := (max_le_iff.mp (cutoffPlaquette_le ℓ W o hm hn hs zero_le_one le_rfl x (μ := μ) (ν := ν) hμ)).2
    simp only [one_mul] at h; exact (curlNorm_toColourForm (MomentLaw.cutoffCoords ℓ W o m) (x, μ, ν)).le.trans h
  · intro v h0 h1 x μ ν hμ
    show ColdStepAtMirrorFrames.BlockOffsets.distFromOne
      (TorusFields.holonomy (MomentLaw.expField v (MomentLaw.cutoffCoords ℓ W o m)) x μ ν) ≤ _
    rw [holonomy_expField]
    exact (max_le_iff.mp (cutoffPlaquette_le ℓ W o hm hn hs h0 h1 x hμ)).1.trans
      (mul_le_mul_of_nonneg_right (by norm_num) hv0)
  · change ResponseInTheExpansion.axialGaugeAt ℓ W o o = 1
    have hbase {F : BlockAverages.BlockFrame} (V : F.GaugeField F.top) (Y : F.Cell) :
        ColdStepAtMirrorFrames.axialGaugeHolonomy V Y Y = 1 := by
      have hzero : ColdStepAtMirrorFrames.minimalOffset (F := F) Y Y = 0 := funext fun i => by
        simp [ColdStepAtMirrorFrames.minimalOffset]
      rw [ColdStepAtMirrorFrames.axialGaugeHolonomy, hzero, GaugeFixing.axisPath_zero]; rfl
    exact hbase (F := TorusLumps.stepBlockFrame ℓ.side n) _ _
  show BlockAverages.expUnit ((1 : ℝ) • (MomentLaw.cutoffProfile o m c.1 • MomentLaw.axialCoords ℓ W o (c.1, c.2))) = _
  erw [CutoffProfile.eq_one_of_le o _ hm (mem_supBall_iff.1 h1), one_smul, one_smul]
  exact GaugeFixing.expUnit_minimalLog _
end YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
namespace CutoffMean
private theorem axialGaugeAt_gaugeTransform (ℓ : TorusLumps.StepParameters) {n : ℕ} [NeZero n]
    (g : TorusFields.TorusSite n → BlockAverages.UnitQuaternion) (W : TorusFields.TorusField n)
    (o z : TorusFields.TorusSite n) : ResponseInTheExpansion.axialGaugeAt ℓ (TorusFields.gaugeTransform g W) o z =
      g o * ResponseInTheExpansion.axialGaugeAt ℓ W o z * (g z)⁻¹ := by
  have h1 := SettingFits.readAtLevel_gaugeTransform (F := TorusLumps.stepBlockFrame ℓ.side n)
    (j := 1) (m := n) BlockOffsets.period_one g W
  have hsite := TopLevelSites.toTorusSite_torusSiteInFrame
    (F := TorusLumps.stepBlockFrame ℓ.side n) (j := 1) (N := n) BlockOffsets.period_one
  unfold ResponseInTheExpansion.axialGaugeAt ColdStepAtMirrorFrames.axialGaugeHolonomy
  erw [h1, GaugeFixing.pathHolonomy_gaugeTransform, GaugeFixing.pathDisplacement_axisPath]
  erw [BlockAverages.PatchLocality.add_siteOfCoords_cellDisplacement
    (F := TorusLumps.stepBlockFrame ℓ.side n), hsite, hsite]
private theorem toColourForm_cutoffCoords_congr (ℓ : TorusLumps.StepParameters) {n : ℕ} [NeZero n]
    (W W' : TorusFields.TorusField n) (o : TorusFields.TorusSite n) (m : ℕ) (hm : 2 ≤ m) (R : ℕ) (hR : 2 * m ≤ R)
    (hW : ∀ c : TorusFields.TorusBond n, TorusFields.supDist c.1 o ≤ R →
      TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) o ≤ R → W c.1 c.2 = W' c.1 c.2) :
    MomentLaw.toColourForm (MomentLaw.cutoffCoords ℓ W o m) =
      MomentLaw.toColourForm (MomentLaw.cutoffCoords ℓ W' o m) := funext fun e => funext fun b => by
  have hagree (z : TorusFields.TorusSite n) (hz : TorusFields.supDist z o < R) :
      ResponseInTheExpansion.axialGaugeAt ℓ W o z = ResponseInTheExpansion.axialGaugeAt ℓ W' o z := by
    refine Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp
      ((axialGaugePathBounds_holds.1 ℓ n o z W W' 0 le_rfl (fun c hc => ?_)).trans_eq (mul_zero _))))
    have hstart := hc.trans_lt hz
    have hend := (BoxGaussian.supDist_add_unitStep_le_succ c.1 o c.2).trans (Nat.succ_le_of_lt hstart)
    simp [hW c hstart.le hend]
  simp only [MomentLaw.toColourForm, MomentLaw.cutoffCoords]
  if h0 : MomentLaw.cutoffProfile o m b.1 = 0 then simp [h0] else ?neg
  · have h1 := CutoffProfile.dist_le_of_ne_zero o b.1 hm h0
    have h2 := BoxGaussian.supDist_add_unitStep_le_succ b.1 o b.2
    unfold MomentLaw.axialCoords ResponseInTheExpansion.gaugeTransform
    rw [hagree b.1 (by omega), hagree (b.1 + TorusFields.unitStep n b.2) (by omega), hW b (by omega) (by omega)]
variable {n : ℕ} [NeZero n]
private theorem boxCurvature_congr (o : TorusFields.TorusSite n) (r : ℝ) (W W' : TorusFields.TorusField n)
    (h : ∀ c : TorusFields.TorusBond n, c.1 ∈ ResponseInTheExpansion.supBall o r →
      c.1 + TorusFields.unitStep n c.2 ∈ ResponseInTheExpansion.supBall o r → W c.1 c.2 = W' c.1 c.2) :
    MomentLaw.boxCurvature o r W = MomentLaw.boxCurvature o r W' := by
  refine iSup_congr fun p => ?_; obtain ⟨⟨x, μ, ν⟩, hlt, hc⟩ := p
  exact TorusFields.curvature_eq_on_vertices (W := W) (W' := W')
    (P := fun x => x ∈ ResponseInTheExpansion.supBall o r) (fun z i => h (z, i)) hc
end CutoffMean
open TorusFields TorusLumps WeightedResponses ResponseInTheExpansion BlockAverages in
def cutoffMeanBoundsStatement : Prop :=
  ForAllPoints fun Λ C _ X₀ S => X₀ ≤ S.scaleCoupling → ∀ (d n : ℕ) [NeZero n], d ≤ S.logIndex →
    n = S.levelSide (S.lastSeparated + d) → S.FormMeanBoundsAt (C 0) ∧
    (∀ W Y, S.IsGoodConfig (S.lastSeparated + d) n W Y → ∀ p : OrientedPlaquette n,
      curlNorm (S.cutoffColourForm (S.lastSeparated + d) n W) p.1 ≤ 60) ∧
    Measurable (S.cutoffColourForm (S.lastSeparated + d) n) ∧ ∀ B : Finset (Fin Λ.k),
    (∀ X : ColourForm n, (∀ p : OrientedPlaquette n, curlNorm X p.1 ≤ 60) → |S.formProductMean d n B X| ≤
        |C 0| * (S.range : ℝ) ^ (4 * B.card) * (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * 120) ^ (2 * B.card)) ∧
    Continuous (S.formProductMean d n B) ∧
    ReadsBasedGaugeInvariantly (supBall (S.originSite (S.lastSeparated + d) n) (8 * S.rangeSq))
      (|C 0| * (S.range : ℝ) ^ (4 * B.card) * (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * 120) ^ (2 * B.card))
      (S.cutoffMean d n B)
open CutoffMean in
theorem cutoffMeanBoundsStatement_holds (hCut : MomentLaw.goodConfigCutoffStatement)
    (hMeans : MomentLaw.formMeansAtWeightStatement)
    (hBorel : ResponseInTheExpansion.chainMeasurabilityStatement) : MomentLaw.cutoffMeanBoundsStatement := by
  unfold MomentLaw.goodConfigCutoffStatement MomentLaw.ForAllPoints at hCut
  unfold MomentLaw.formMeansAtWeightStatement MomentLaw.ForAllPoints at hMeans
  unfold MomentLaw.cutoffMeanBoundsStatement MomentLaw.ForAllPoints
  obtain ⟨-, hLog, -⟩ := hBorel; refine (ForAllParameters.inter hCut hMeans).mono_on ?_
  rintro Λ cond ⟨⟨C₁, c₁, X₁, hc₁, hy₁, H₁⟩, ⟨C₂, c₂, X₂, hc₂, hy₂, H₂⟩⟩
  refine ⟨C₂, 1, max (max X₁ X₂) (max Λ.floor ((2 : ℝ) ^ 100)), one_pos,
    le_trans (le_max_left _ _) (le_max_right _ _), fun S hx d n _ hd hn => ?_⟩
  obtain ⟨⟨hx₁, hx₂⟩, hThresholdRight⟩ := (max_le_iff.mp hx).imp max_le_iff.mp id
  have hx₃ := (max_le_iff.mp hThresholdRight).2
  have hx0 : 0 < S.scaleCoupling := lt_of_lt_of_le (by positivity) hx₃
  obtain ⟨hm2, -, -⟩ := GoodConfigCutoff.clusterRange_sq_estimates hx₃ le_rfl (by positivity)
  change 2 ≤ S.rangeSq at hm2
  have hx1 : 1 ≤ S.scaleCoupling := le_trans (by norm_num) hx₃
  set u := S.lastSeparated + d with hu; have hcut := H₁ S hx₁ u (Nat.le_add_right _ _) (by omega) n hn
  have hcurls (W Y) (hg : S.IsGoodConfig u n W Y) (p : WeightedResponses.OrientedPlaquette n) :
      curlNorm (S.cutoffColourForm u n W) p.1 ≤ 60 :=
    ((hcut W Y hg).2.1 p).trans (mul_le_of_le_one_right (by norm_num)
      (hg.curvature_le.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num))))
  refine ⟨(H₂ S hx₂).1, hcurls, S.measurable_cutoffColourFormOnStage hLog u n, fun B => ?_⟩
  have hsize (X : ColourForm n) (hK : ∀ p : WeightedResponses.OrientedPlaquette n, curlNorm X p.1 ≤ 60) :
      |S.formProductMean d n B X| ≤ |C₂ 0| * (S.range : ℝ) ^ (4 * B.card) *
        (1 + S.scaleCoupling ^ ((1 : ℝ) / 2) * 120) ^ (2 * B.card) := by
    have hfit : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
    have h1 := S.formProductMean_of_curl (H₂ S hx₂).1 hfit.rt_pos.le hx0.le
      (d := d) (by omega) hn B X zero_le_one (by simpa only [mul_one] using hK)
    simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (S.range : ℝ) ^ (4 * B.card) by positivity),
      mul_one, mul_comm (120 : ℝ)] using h1.1
  have hcont := (FormPolynomials.formProductMean_contDiff S d n B).continuous
  have hmem (z : TorusFields.TorusSite n) (R : ℕ) (h : TorusFields.supDist z (S.originSite u n) ≤ R) :
      z ∈ ResponseInTheExpansion.supBall (S.originSite u n) (R : ℝ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_le.mpr h⟩
  refine ⟨hsize, hcont, ⟨@fun W Y => ?_, fun Y => ?_, @fun g hg W Y => ?_, ?_⟩⟩
  · unfold MomentLaw.MomentPoint.cutoffMean; split_ifs with hg
    · exact hsize _ (hcurls W Y hg)
    · rw [abs_zero]; positivity
  · suffices hset : MeasurableSet {W : TorusFields.TorusField n | S.IsGoodConfig u n W Y} from Measurable.ite hset
      (hcont.measurable.comp (S.measurable_cutoffColourFormOnStage hLog u n))
      measurable_const
    · exact S.measurableSet_goodConfig_of_disjoint u n id (fun _ => Y) measurable_id (MeasurableSet.const _)
  · have hiff : S.IsGoodConfig u n (TorusFields.gaugeTransform g W) Y ↔ S.IsGoodConfig u n W Y := by
      have e : S.localCurvature u n (TorusFields.gaugeTransform g W) = S.localCurvature u n W := by
        simp only [MomentPoint.localCurvature, boxCurvature, TorusFields.curvature_gaugeTransform]
      exact ⟨fun h => ⟨h.disjoint_lumps, e ▸ h.curvature_le⟩, fun h => ⟨h.disjoint_lumps, e.symm ▸ h.curvature_le⟩⟩
    have he : S.cutoffColourForm u n (TorusFields.gaugeTransform g W) = S.cutoffColourForm u n W := by
      have hbase : g (S.originSite u n) = 1 := hg
      funext e b; unfold MomentPoint.cutoffColourForm MomentPoint.cutoffLie toColourForm cutoffCoords axialCoords
      unfold ResponseInTheExpansion.gaugeTransform
      rw [axialGaugeAt_gaugeTransform, axialGaugeAt_gaugeTransform, hbase]
      simp only [TorusFields.gaugeTransform, one_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    unfold MomentPoint.cutoffMean
    classical
    exact if_congr hiff (congrArg (S.formProductMean d n B) he) rfl
  · intro W W' Y Y' hW hY
    have hbox (c : TorusFields.TorusBond n) (h1 : TorusFields.supDist c.1 (S.originSite u n) ≤ 8 * S.rangeSq)
        (h2 : TorusFields.supDist (c.1 + TorusFields.unitStep n c.2) (S.originSite u n) ≤ 8 * S.rangeSq) :
        W c.1 c.2 = W' c.1 c.2 := by
      have e1 := hmem _ _ h1; have e2 := hmem _ _ h2
      push_cast at e1 e2; exact hW c e1 e2
    have enlarge : ResponseInTheExpansion.supBall (S.originSite u n) (2 * S.rangeSq) ⊆
        ResponseInTheExpansion.supBall (S.originSite u n) (8 * S.rangeSq) := fun {z} hz => by
      simp only [ResponseInTheExpansion.supBall, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    have hv : S.localCurvature u n W = S.localCurvature u n W' :=
      boxCurvature_congr _ _ _ _ fun c h1 h2 => hW c (enlarge h1) (enlarge h2)
    have hc : S.cutoffColourForm u n W = S.cutoffColourForm u n W' :=
      toColourForm_cutoffCoords_congr Λ.stepParams W W' _ S.rangeSq hm2 (8 * S.rangeSq) (by omega) hbox
    have hiff : S.IsGoodConfig u n W Y ↔ S.IsGoodConfig u n W' Y' := by
      have e : Disjoint Y (ResponseInTheExpansion.supBall (S.originSite u n) (8 * S.rangeSq)) ↔
          Disjoint Y' (ResponseInTheExpansion.supBall (S.originSite u n) (8 * S.rangeSq)) := by
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty, hY]
      exact ⟨fun h => ⟨e.1 h.disjoint_lumps, hv ▸ h.curvature_le⟩,
        fun h => ⟨e.2 h.disjoint_lumps, hv.symm ▸ h.curvature_le⟩⟩
    unfold MomentLaw.MomentPoint.cutoffMean
    classical
    exact if_congr hiff (congrArg (S.formProductMean d n B) hc) rfl
end YangMills.Construction.MomentLaw
