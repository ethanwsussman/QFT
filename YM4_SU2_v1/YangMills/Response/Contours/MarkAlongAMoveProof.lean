import YangMills.Polymers.Chains.FitsInCoordinates
import YangMills.Polymers.Contours.FitsOfASetting
import YangMills.Response.Frames.GaugeOfTheLeastChartProof
import YangMills.Response.Frames.MovingTheChartCoordinatesProof
import YangMills.Polymers.Contours.ColdAlongAMoveProof
open scoped Quaternion
namespace YangMills.Construction.StepFrames
open BlockAverages LumpContours ColdStepAtMirrorFrames TopLevelSites TorusFields TorusLumps StepCosts StepMarks
open ChartSymmetries (latticeTranslation translateBy latticeTranslation_top isMinimizingChart_translateBy
  cellOffset_add_latticeTranslation enclosingCell_add_latticeTranslation)
theorem frameCovariance_holds (hc : ComplementOfThickenedLumpsRegular) : FrameCovariance := by
  rintro ℓ δ lam ρA σA cg N hfit ⟨δpos, _, _, _, ρle, _, _, Npos, hbody⟩ hσ t r r' n _ V S C s hr hsit b hb hy
  have hπ : ρA < Real.pi := lt_of_le_of_lt ρle (by linarith [Real.pi_gt_three])
  obtain ⟨spos, sle, n4096, -⟩ := stepSituation_regular_and_cold hc hfit hsit
  -- The same minimizer argument works on the original torus and its reflection.
  have least {G : BlockFrame} (hG : G.blockSide = ℓ.side) (he : ∀ i, 64 ≤ G.extent i)
      {U : G.GaugeField G.top} (hU : BlockAverages.IsCold (finiteCells G) G.top s U) :=
    minimizingCoordinates_unique (F := G) (by rw [hG]; exact hfit.L_odd)
      (fun i => by have := he i; omega) hπ
      (hbody G 2047 _ hG (Or.inr he) (by norm_num)
        (isOrthantRegular_finiteCells (F := G) (fun i => by have := he i; omega) 2047) s U spos (sle.trans hσ) hU).1
  have covariant {G : BlockFrame} (hG : G.blockSide = ℓ.side) (he : ∀ i, 64 ≤ G.extent i) {U : G.GaugeField G.top}
    (hU : BlockAverages.IsCold (finiteCells G) G.top s U) (γ : G.Cell → UnitQuaternion) (e : G.Site G.depth × Fin 4) :
    minimizingBondCoordinate ℓ.coupling ρA (finiteCells G) e (BlockAverages.gaugeTransform γ U) =
    adjointMap (γ (enclosingCell e.1)) (minimizingBondCoordinate ℓ.coupling ρA (finiteCells G) e U) := by
    have hU' : BlockAverages.IsCold (finiteCells G) G.top s (BlockAverages.gaugeTransform γ U) :=
      fun p hp => lt_of_eq_of_lt (GaugeFixing.plaquetteDefect_gaugeTransform _ _ _) (hU p hp)
    have ht := minimizingChartGaugeCovariant_holds G ℓ.coupling ρA U _ γ (by rw [hG]; exact hfit.L_odd)
      (fun i => by have := he i; omega) (least hG he hU).1
    exact congrFun (congrFun ((least hG he hU').2 _ ht).symm e.1) e.2
  let F := torusFrame ℓ.side t n; have hn : ∀ i, F.extent i = n := fun _ => rfl
  have hs2 : ∀ i, 2 ≤ F.extent i := fun _ => (by omega : 2 ≤ n)
  have hs64 : ∀ i, 64 ≤ F.extent i := fun _ => (by omega : 64 ≤ n)
  haveI : NeZero (n * F.blockSide) := inferInstanceAs (NeZero (n * ℓ.side))
  set m := r / 2 ^ 11 with hm; have hm16 : 16 ≤ m := hr.frame_radius
  have hm0 : 0 < m := by omega
  have hcell (x : TorusSite (n * ℓ.side)) : enclosingCell (torusSiteInFrame F F.depth x) =
    torusSiteInFrame F F.top (parentBlock ℓ.side x) := enclosingCell_torusSiteInFrame hn x
  have hsmall (hbig : ¬ 4 * m + 5 < n) : TorusFields.IsCold s V := fun x μ ν hlt =>
    stepSituation_cold_at hfit hsit (x := x) (by rw [stepSituation_eq_univ_of_small hfit hr hsit hy hbig]; exact Finset.mem_univ x) hlt
  refine ⟨fun g => ?_, fun u => ?_⟩
  · have hg := SettingFits.readAtLevel_gaugeTransform (period_top_of_extent hn) g V
    by_cases hbig : 4 * m + 5 < n
    · obtain ⟨_, hboxcold⟩ := stepSituation_box_of_not_mem hfit hr hsit hy
      have hM := isCold_reflectedField (F := F) hn hm0 spos V (parentBlock ℓ.side b.1) hboxcold
      have hsM (i) : 64 ≤ (reflectedFrame F m).extent i := show 64 ≤ 4 * m by omega
      rw [frameCoord_on_reflected_box ℓ ρA t hbig, frameCoord_on_reflected_box ℓ ρA t hbig, hg,
        SmallFrames.reflectedField_gaugeTransform (m := m) _ _ _ hm0, covariant (G := reflectedFrame F m) rfl hsM hM,
        SmallFrames.enclosingCell_reflectedBond (F := F) hfit.L_odd hs2 hm16, SmallFrames.reflectedGauge_zero]
      erw [toTorusSite_torusSiteInFrame (period_top_of_extent hn)] <;> rfl
    · have hw := isCold_readAtLevel (F := F) (S := finiteCells F) hn (hsmall hbig)
      rw [frameCoord_of_small _ _ hbig, frameCoord_of_small _ _ hbig, hg, covariant (G := F) rfl hs64 hw]
      erw [hcell, toTorusSite_torusSiteInFrame (period_top_of_extent hn)] <;> rfl
  · have hpF : ∀ i, F.period F.depth i = n * ℓ.side := period_depth_of_extent hn
    have hxx : torusSiteInFrame F F.depth (b.1 - siteOfInt (fun i => (ℓ.side : ℤ) * u i)) +
      latticeTranslation u F.depth = torusSiteInFrame F F.depth b.1 := by
      simp only [latticeTranslation, TopLevelSites.top_sub_depth, pow_one]
      rw [← TopLevelSites.torusSiteInFrame_siteOfInt hpF, ← TopLevelSites.torusSiteInFrame_add hpF]
      exact congrArg (torusSiteInFrame F F.depth) (sub_add_cancel b.1 (siteOfInt fun i => (ℓ.side : ℤ) * u i))
    have hshift : readAtLevel F F.top (TorusFields.translate (siteOfInt u) V) =
        translateBy u (readAtLevel F F.top V) := funext fun c => funext fun i => by
      unfold translateBy; rw [latticeTranslation_top]
      exact congrArg (fun z => V z i) (toTorusSite_add_siteOfCoords (period_top_of_extent hn) c u).symm
    let x := torusSiteInFrame F F.depth (b.1 - siteOfInt (fun i => (ℓ.side : ℤ) * u i))
    by_cases hbig : 4 * m + 5 < n
    · have hcl := enclosingCell_add_latticeTranslation (F := F) u hfit.L_odd hs2 x
      have hof := cellOffset_add_latticeTranslation (F := F) u hfit.L_odd hs2 x; rw [hxx] at hcl hof
      rw [hcell, hcell] at hcl
      have htr : translateBy u (readAtLevel F F.top V) =
          translateField (-siteOfCoords F.top u) (readAtLevel F F.top V) := by
        funext y i; simp only [translateBy, latticeTranslation_top, translateField, sub_neg_eq_add]
      have hcentre := eq_sub_iff_add_eq.mpr hcl.symm
      conv_rhs at hcentre => rw [sub_eq_add_neg]
      rw [frameCoord_on_reflected_box ℓ ρA t hbig, frameCoord_on_reflected_box ℓ ρA t hbig,
        hshift, htr, hcentre, SmallFrames.reflectedField_translateField]
      simp only [reflectedBond]; erw [hof]
    · have hV := hsmall hbig
      have hVs : TorusFields.IsCold s (TorusFields.translate (siteOfInt u) V) := fun z μ ν hlt =>
        lt_of_eq_of_lt (curvature_translate _ _ _ _ _) (hV _ μ ν hlt)
      have one₁ := least (G := F) rfl hs64 (isCold_readAtLevel hn hV)
      have one₂ := least (G := F) rfl hs64 (isCold_readAtLevel hn hVs); rw [hshift] at one₂
      have ht := isMinimizingChart_translateBy (F := F) u hfit.L_odd hs2 one₁.1
      rw [frameCoord_of_small _ _ hbig, frameCoord_of_small _ _ hbig, hshift]; unfold minimizingBondCoordinate
      simp only; rw [congrFun (congrFun (one₂.2 _ ht).symm x) b.2, hxx]
end YangMills.Construction.StepFrames
open scoped Topology
open Filter
namespace YangMills.Construction.TorusLumps
open BlockAverages GaugeFixing LumpContours BondMoves QuaternionExponential QuaternionLog
theorem norm_expUnit_sub_one_le (w : imaginaryQuaternions) (hw : ‖(w : ℍ[ℝ])‖ ≤ 65 / 64) :
    ‖((expUnit w : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ 985 / 1000 := by
  have hsq := TermwiseBounds.norm_sub_one_sq_of_norm_eq_one (BlockAverages.norm_coe_unitQuaternion (expUnit w))
  rw [GaugeFixing.re_coe_expUnit] at hsq
  set θ := ‖(w : ℍ[ℝ])‖ with hθ; have hθ0 : 0 ≤ θ := norm_nonneg _
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ / 2)
  have hc : (871 : ℝ) / 1000 ≤ Real.cos (θ / 2) := by nlinarith
  have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have h3 : (2 : ℝ) - 2 * Real.cos θ ≤ (985 / 1000) ^ 2 := h2.symm ▸ (by nlinarith)
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (hsq ▸ h3)
theorem logMarkSmoothness_of_bounds : LogMarkSmoothness := by
  classical
  obtain ⟨B, hB0, hBq⟩ := exists_log_movement_bound QuaternionExponential.iteratedDerivBounded_holds
  intro ψ ρ hρ hψ hB hz; choose Bψ hBψ using hB
  set Bs : ℝ := ∑ i ∈ Finset.range 41, |Bψ i| with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Dh (F S : ℝ) := 1 + B S + |F|
  have hDh1 (F S) : 1 ≤ Dh F S := (le_add_of_nonneg_right (hB0 S)).trans (le_add_of_nonneg_right (abs_nonneg _))
  refine ⟨fun F S => (Nat.factorial 40 : ℝ) * Bs * Dh F S ^ 40, fun k U f hU hf hf1 => ?_⟩
  intro Ξ g; let qv : (Fin k → ℝ) → ℍ[ℝ] := fun τ => ((g * (expUnit (Ξ τ))⁻¹ : UnitQuaternion) : ℍ[ℝ])
  let Lm : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ])
  have hqv : qv = Lm ∘ fun τ => NormedSpace.exp (((-Ξ) τ : imaginaryQuaternions) : ℍ[ℝ]) := funext fun τ => by
    simp only [qv, LeastQuarticGauge.expUnit_inv, Function.comp]; rfl
  have hqs : ContDiff ℝ ⊤ qv := hqv.symm ▸ Lm.contDiff.comp (contDiff_exp_imaginary.comp (-Ξ).contDiff)
  have hLn : ‖Lm‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
    simp only [Lm, ContinuousLinearMap.mul_apply']; rw [norm_mul, BlockAverages.norm_coe_unitQuaternion]
  have hcont : Continuous fun τ => ‖qv τ - 1‖ := (hqs.continuous.sub continuous_const).norm
  have key (τ₁) (hτ₁ : τ₁ ∈ U) : ContDiffAt ℝ 40 (markAlongLog ψ Ξ g f) τ₁ ∧ ∀ F S : ℝ, ‖Ξ‖ ≤ S →
      (∀ i, 1 ≤ i → i ≤ 40 → ‖iteratedFDeriv ℝ i f τ₁‖ ≤ F) → ∀ j, 1 ≤ j → j ≤ 40 →
      ‖iteratedFDeriv ℝ j (markAlongLog ψ Ξ g f) τ₁‖ ≤ (Nat.factorial 40 : ℝ) * Bs * Dh F S ^ 40 := by
    by_cases hnear : ‖qv τ₁ - 1‖ < 99 / 100
    · have hsmall : ‖qv τ₁ - 1‖ < 1 := lt_trans hnear (by norm_num)
      have hq : qv τ₁ ∈ Metric.ball (1 : ℍ[ℝ]) 1 := by rwa [Metric.mem_ball, dist_eq_norm]
      have hLat : ContDiffAt ℝ 40 (polarLog ∘ qv) τ₁ := (polarLog_smooth _ hq).comp τ₁ (hqs.contDiffAt.of_le le_top)
      have hfat := hf.contDiffAt (hU.mem_nhds hτ₁)
      let h₁ := fun τ => (polarLog ∘ qv) τ - f τ; have hh₁ : ContDiffAt ℝ 40 h₁ τ₁ := hLat.sub hfat
      have heq : markAlongLog ψ Ξ g f =ᶠ[𝓝 τ₁] ψ ∘ h₁ := by
        refine ((hcont.tendsto τ₁).eventually (gt_mem_nhds hsmall)).mono fun τ hτ => ?_
        simp only [markAlongLog, Function.comp, h₁, minimalLog_near_one (g * (expUnit (Ξ τ))⁻¹) hτ, qv]
      refine ⟨(hψ.contDiffAt.comp τ₁ hh₁).congr_of_eventuallyEq heq, fun F S hS hF j hj1 hj40 => ?_⟩
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) heq j).eq_of_nhds]
      refine norm_iteratedFDeriv_comp_at (g := ψ) (f := h₁) (x := τ₁) hj40 hψ.contDiffAt hh₁ hBs0 (hDh1 F S) ?_ ?_
      · refine @fun i hi => (hBψ i _).trans ((le_abs_self _).trans ?_)
        exact Finset.single_le_sum (f := fun i => |Bψ i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
      · intro i hi1 hi2; have hi : ((i : ℕ) : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hi2.trans hj40
        have hmL := hBq (-Ξ) Lm qv τ₁ S ((norm_neg Ξ).trans_le hS) hLn hqv hnear.le i (hi2.trans hj40)
        refine le_trans ?_ (le_self_pow₀ (hDh1 F S) (by omega))
        unfold h₁; rw [fun_iteratedFDeriv_sub_apply (hLat.of_le hi) (hfat.of_le hi)]
        exact (norm_sub_le _ _).trans (add_le_add (hmL.trans (le_add_of_nonneg_left zero_le_one))
          ((hF i hi1 (hi2.trans hj40)).trans (le_abs_self _)))
    · let s : Set (Fin k → ℝ) := {τ | 985 / 1000 < ‖qv τ - 1‖}
      have hso : IsOpen s := isOpen_lt continuous_const hcont
      have hτs : τ₁ ∈ s := show 985 / 1000 < ‖qv τ₁ - 1‖ by
        linarith [not_lt.mp hnear]
      have hzero : markAlongLog ψ Ξ g f =ᶠ[𝓝 τ₁] fun _ => 0 := by
        refine Filter.eventually_of_mem ((hU.inter hso).mem_nhds ⟨hτ₁, hτs⟩) fun τ hτ => ?_
        have hlong : 65 / 64 < ‖((minimalLog (g * (expUnit (Ξ τ))⁻¹) : imaginaryQuaternions) : ℍ[ℝ])‖ := by
          by_contra hcon
          have h1 := norm_expUnit_sub_one_le _ (not_lt.mp hcon); rw [expUnit_minimalLog] at h1
          exact absurd h1 (not_le.mpr (hτ.2 : 985 / 1000 < ‖qv τ - 1‖))
        have h3 := hf1 τ hτ.1; apply hz
        linarith [norm_sub_norm_le ((minimalLog (g * (expUnit (Ξ τ))⁻¹) : imaginaryQuaternions) : ℍ[ℝ]) (f τ)]
      refine ⟨contDiffAt_const.congr_of_eventuallyEq hzero, fun F S _ _ j hj1 _ => ?_⟩
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hzero j).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
      have := hDh1 F S
      simp only [Pi.zero_apply, norm_zero]; positivity
  exact ⟨fun τ hτ => (key τ hτ).1.contDiffWithinAt,
    fun τ hτ F S hS hF j hj1 hj40 => (key τ hτ).2 F S hS hF j hj1 hj40⟩
end YangMills.Construction.TorusLumps
