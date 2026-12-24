import YangMills.Response.Frames.WeylFormulaOfTheGroup
import YangMills.Polymers.Contours.WeightOfTheGasIsBorelProof
import YangMills.Minimizers.Defects.ASegmentInTheGroup
namespace YangMills.Construction.ColdStepAtMirrorFrames
noncomputable section
open scoped Quaternion ENNReal
open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields MeasureTheory Set Real Metric
open ClusterExpansionOfAStep.BlockActivityMeasurability (measurable_haarLogDensity)
namespace HaarLogCoords
abbrev EucIm : Type := EuclideanSpace ℝ (Fin 3)
noncomputable def expLog (v : EucIm) : UnitQuaternion := expUnit (toImaginary v)
theorem continuous_expLog : Continuous expLog :=
  TorusFields.continuous_expUnit.comp StepCostLocality.continuous_toImaginary
theorem measurable_expLog : Measurable expLog := continuous_expLog.measurable
theorem haarLogDensity_nonneg (v : EucIm) : 0 ≤ haarLogDensity v := by
  unfold haarLogDensity; split_ifs
  · positivity
  · exact le_rfl
abbrev EucQuat : Type := EuclideanSpace ℝ (Fin 4)
def mkQuat (a : ℝ) (w : EucIm) : ℍ[ℝ] := ⟨a, w 0, w 1, w 2⟩
theorem polarUnit_smul_coe {r : ℝ} (hr : 0 < r) (g : UnitQuaternion) : polarUnit (r • (g : ℍ[ℝ])) = g := by
  apply Subtype.ext
  rw [coe_polarUnit (smul_ne_zero hr.ne' (coe_unitQuaternion_ne_zero g)), norm_smul,
    norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
theorem polarUnit_mul_left (g : UnitQuaternion) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    polarUnit ((g : ℍ[ℝ]) * q) = g * polarUnit q := by
  apply Subtype.ext; change _ = (g : ℍ[ℝ]) * (polarUnit q : ℍ[ℝ])
  rw [coe_polarUnit (mul_ne_zero (coe_unitQuaternion_ne_zero g) hq), coe_polarUnit hq,
    norm_mul, norm_coe_unitQuaternion, one_mul, mul_smul_comm]
def toQuat (e : EucQuat) : ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm e
theorem norm_toQuat (e : EucQuat) : ‖toQuat e‖ = ‖e‖ := Quaternion.linearIsometryEquivTuple.symm.norm_map e
theorem measurable_polarUnit_toQuat : Measurable fun e : EucQuat => polarUnit (toQuat e) := by
  apply measurable_of_continuousOn_compl_singleton (0 : EucQuat)
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  have hq : Continuous toQuat := Quaternion.linearIsometryEquivTuple.symm.continuous
  have hn : ∀ e ∈ ({0}ᶜ : Set EucQuat), ‖toQuat e‖ ≠ 0 := fun e he => by rw [norm_toQuat]; exact norm_ne_zero_iff.mpr he
  refine ((hq.norm.continuousOn.inv₀ hn).smul hq.continuousOn).congr ?_
  exact @fun e he => coe_polarUnit (norm_ne_zero_iff.mp (hn e he))
def mulLeftEuc (g : UnitQuaternion) : EucQuat ≃ₗᵢ[ℝ] EucQuat :=
  (Quaternion.linearIsometryEquivTuple.symm.trans (Unitary.mulLeft ℝ ℍ[ℝ] g)).trans Quaternion.linearIsometryEquivTuple
theorem toQuat_mulLeftEuc (g : UnitQuaternion) (e : EucQuat) :
    toQuat (mulLeftEuc g e) = ((g : UnitQuaternion) : ℍ[ℝ]) * toQuat e := by
  simp only [toQuat, mulLeftEuc, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, Unitary.mulLeft_apply]
def puncturedBall : Set EucQuat := {e | 0 < ‖e‖ ∧ ‖e‖ < 1}
theorem measurableSet_puncturedBall : MeasurableSet puncturedBall := measurable_norm measurableSet_Ioo
def radialProjection : Measure UnitQuaternion :=
  (volume.restrict puncturedBall).map fun e : EucQuat => polarUnit (toQuat e)
instance : IsFiniteMeasure radialProjection := by
  have h : volume puncturedBall < ∞ := by
    refine lt_of_le_of_lt (measure_mono (t := ball (0 : EucQuat) 1) (fun e he => ?_)) measure_ball_lt_top
    simpa [ball] using he.2
  haveI : IsFiniteMeasure (volume.restrict puncturedBall : Measure EucQuat) := ⟨by simpa using h⟩
  unfold radialProjection; infer_instance
instance : radialProjection.IsMulLeftInvariant := ⟨fun g => by
  have hmul : Measurable fun h : UnitQuaternion => g * h := (continuous_const.mul continuous_id).measurable
  have hL : MeasurePreserving (mulLeftEuc g) volume volume := LinearIsometryEquiv.measurePreserving _
  have hpre : mulLeftEuc g ⁻¹' puncturedBall = puncturedBall := by ext e; simp [puncturedBall]
  have hR := hpre ▸ hL.restrict_preimage measurableSet_puncturedBall
  unfold radialProjection; rw [Measure.map_map hmul measurable_polarUnit_toQuat]
  have hcongr : ((fun h : UnitQuaternion => g * h) ∘ fun e : EucQuat => polarUnit (toQuat e))
      =ᵐ[volume.restrict puncturedBall] (fun e : EucQuat => polarUnit (toQuat e)) ∘ mulLeftEuc g := by
    filter_upwards [ae_restrict_mem measurableSet_puncturedBall] with e he
    suffices h0 : toQuat e ≠ 0 by simp only [Function.comp, toQuat_mulLeftEuc, polarUnit_mul_left g h0]
    · exact norm_ne_zero_iff.mp (by rw [norm_toQuat]; exact he.1.ne')
  rw [Measure.map_congr hcongr, ← Measure.map_map measurable_polarUnit_toQuat hL.measurable, hR.map_eq]⟩
def reImSplit : EucQuat ≃ᵐ ℝ × EucIm :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))
theorem measurePreserving_reImSplit : MeasurePreserving reImSplit volume volume := by
  unfold reImSplit
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).trans ?_
  exact (MeasurePreserving.id _).prod (PiLp.volume_preserving_toLp (Fin 3))
theorem toQuat_reImSplit_symm (p : ℝ × EucIm) : toQuat (reImSplit.symm p) = mkQuat p.1 p.2 := by
  exact congrArg (fun t : ℝ × EucIm => mkQuat t.1 t.2) (reImSplit.apply_symm_apply p)
theorem lintegral_sphere_polar (G : EucIm → ℝ≥0∞) (hG : Measurable G) : ∫⁻ w, G w = ∫⁻ u : sphere (0 : EucIm) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * G (r • (u : EucIm))) ∂(volume : Measure EucIm).toSphere := by
  have hdim : Module.finrank ℝ EucIm - 1 = 2 := by simp
  calc ∫⁻ w, G w = ∫⁻ w : ({(0 : EucIm)}ᶜ : Set EucIm), G w.1 ∂((volume : Measure EucIm).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x => G x, restrict_compl_singleton]
    _ = ∫⁻ x, G (x.2.1 • (x.1 : EucIm)) ∂((volume : Measure EucIm).toSphere.prod
          (.volumeIoiPow (Module.finrank ℝ EucIm - 1))) := by
        simpa only [Homeomorph.symm_apply_apply] using!
          (volume : Measure EucIm).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
            (Homeomorph.measurableEmbedding _) (fun x => G ((homeomorphUnitSphereProd EucIm).symm x).val)
    _ = ∫⁻ u : sphere (0 : EucIm) 1, (∫⁻ r : Ioi (0 : ℝ), G (r.1 • (u : EucIm))
          ∂(.volumeIoiPow (Module.finrank ℝ EucIm - 1))) ∂(volume : Measure EucIm).toSphere := by
        rw [lintegral_prod]; exact (hG.comp (by fun_prop)).aemeasurable
    _ = _ := by
        refine lintegral_congr fun u => ?_
        rw [hdim, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
        · rw [← lintegral_subtype_comap measurableSet_Ioi fun r : ℝ => ENNReal.ofReal (r ^ 2) * G (r • (u : EucIm))]
          rfl
        · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
        · exact hG.comp (by fun_prop)
theorem coe_expUnit_toImaginary (θ : ℝ) (u : sphere (0 : EucIm) 1) :
    ((expUnit (toImaginary (θ • (u : EucIm))) : UnitQuaternion) : ℍ[ℝ]) = mkQuat (cos θ) (sin θ • (u : EucIm)) := by
  have hu' : ‖toImaginary u‖ = 1 := (bondImaginaryIsometry.norm_map (u : EucIm)).trans (by simpa using u.2)
  rw [show toImaginary (θ • (u : EucIm)) = θ • toImaginary u from map_smul bondImaginaryIsometry θ _,
    coe_expUnit_smul hu']
  ext <;> simp [mkQuat, toImaginary]
def angularIntegral (ψ : UnitQuaternion → ℝ≥0∞) (u : sphere (0 : EucIm) 1) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo 0 π, ENNReal.ofReal (sin θ ^ 2) * ψ (expUnit (toImaginary (θ • (u : EucIm))))
def ballIntegrand (ψ : UnitQuaternion → ℝ≥0∞) (p : ℝ × EucIm) : ℝ≥0∞ :=
  puncturedBall.indicator (fun e => ψ (polarUnit (toQuat e))) (reImSplit.symm p)
theorem measurable_ballIntegrand {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (ballIntegrand ψ) :=
  ((hψ.comp measurable_polarUnit_toQuat).indicator measurableSet_puncturedBall).comp reImSplit.symm.measurable
theorem lintegral_radialProjection {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, ψ g ∂radialProjection = ∫⁻ p, ballIntegrand ψ p := by
  have hm := (hψ.comp measurable_polarUnit_toQuat).indicator measurableSet_puncturedBall
  unfold radialProjection
  rw [lintegral_map hψ measurable_polarUnit_toQuat, ← lintegral_indicator measurableSet_puncturedBall]
  exact (measurePreserving_reImSplit.symm.lintegral_comp hm).symm
def planeIntegrand (ψ : UnitQuaternion → ℝ≥0∞) (u : sphere (0 : EucIm) 1) (p : ℝ × ℝ) : ℝ≥0∞ :=
  open Classical in
  if 0 < p.2 then ENNReal.ofReal (p.2 ^ 2) * ballIntegrand ψ (p.1, p.2 • (u : EucIm)) else 0
theorem measurable_planeIntegrand {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) (u : sphere (0 : EucIm) 1) :
    Measurable (planeIntegrand ψ u) := by
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  exact Measurable.mul (by fun_prop) ((measurable_ballIntegrand hψ).comp (by fun_prop))
theorem lintegral_planeIntegrand {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) (u : sphere (0 : EucIm) 1) :
    ∫⁻ p, planeIntegrand ψ u p =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ a, ballIntegrand ψ (a, r • (u : EucIm)) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ (measurable_planeIntegrand hψ u).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_; by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun a => by simp [planeIntegrand, hy]
  · rw [indicator_of_notMem (by simpa using hy)]; simp [planeIntegrand, hy]
def radialWeight (r : ℝ) : ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun r => ENNReal.ofReal (r ^ 3)) r
def angularWeight (ψ : UnitQuaternion → ℝ≥0∞) (u : sphere (0 : EucIm) 1) (θ : ℝ) : ℝ≥0∞ :=
  (Ioo 0 π).indicator (fun θ => ENNReal.ofReal (sin θ ^ 2) * ψ (expUnit (toImaginary (θ • (u : EucIm))))) θ
theorem planeIntegrand_polar (ψ : UnitQuaternion → ℝ≥0∞) (u : sphere (0 : EucIm) 1) (p : ℝ × ℝ)
    (hp : p ∈ polarCoord.target) :
    ENNReal.ofReal p.1 • planeIntegrand ψ u (polarCoord.symm p) = radialWeight p.1 * angularWeight ψ u p.2 := by
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  have hθ : θ ∈ Ioo (-π) π := hp.2
  simp only [polarCoord_symm_apply, planeIntegrand, smul_eq_mul]
  by_cases hs : θ ∈ Ioo 0 π
  · rw [if_pos (mul_pos hr (sin_pos_of_mem_Ioo hs) : 0 < r * sin θ)]
    let q : ℝ × EucIm := (r * cos θ, (r * sin θ) • (u : EucIm))
    have hq : toQuat (reImSplit.symm q) = r • ((expUnit (toImaginary (θ • (u : EucIm))) : UnitQuaternion) : ℍ[ℝ]) := by
      rw [toQuat_reImSplit_symm, coe_expUnit_toImaginary _ u]
      ext <;> simp [q, mkQuat] <;> (change _ = r * _) <;> ring
    have hn : ‖reImSplit.symm q‖ = r := by
      rw [← norm_toQuat, hq, norm_smul, norm_coe_unitQuaternion, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hmem : reImSplit.symm q ∈ puncturedBall ↔ r < 1 := by
      simp only [puncturedBall, mem_setOf_eq, hn, hr, true_and]
    dsimp only [q] at hq hmem; by_cases h1 : r < 1
    · simp only [ballIntegrand, indicator_of_mem (hmem.mpr h1), hq, polarUnit_smul_coe hr]
      rw [radialWeight, angularWeight, indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, h1⟩),
        indicator_of_mem hs, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · rw [ballIntegrand, indicator_of_notMem (mt hmem.mp h1), radialWeight,
        indicator_of_notMem (show r ∉ Ioo 0 1 from fun h => h1 h.2)]
      simp
  · have hle : θ ≤ 0 := Decidable.byContradiction fun h => hs ⟨not_le.mp h, hθ.2⟩
    have hsin : sin θ ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le hle hθ.1.le
    rw [if_neg (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le hsin)), angularWeight, indicator_of_notMem hs]
    simp
theorem lintegral_radialWeight : ∫⁻ r in Ioi (0 : ℝ), radialWeight r = ENNReal.ofReal (1 / 4) := by
  unfold radialWeight; rw [setLIntegral_indicator measurableSet_Ioo]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  rw [inter_eq_self_of_subset_left hsub, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simp; norm_num
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    positivity [hr.1]
theorem lintegral_angularWeight {ψ : UnitQuaternion → ℝ≥0∞} (u : sphere (0 : EucIm) 1) :
    ∫⁻ θ in Ioo (-π) π, angularWeight ψ u θ = angularIntegral ψ u := by
  unfold angularWeight angularIntegral; rw [setLIntegral_indicator measurableSet_Ioo]
  rw [inter_eq_self_of_subset_left (Ioo_subset_Ioo_left (neg_nonpos.mpr pi_pos.le))]
theorem lintegral_radial_ballIntegrand {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) (u : sphere (0 : EucIm) 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ∫⁻ a, ballIntegrand ψ (a, r • (u : EucIm)) =
      ENNReal.ofReal (1 / 4) * angularIntegral ψ u := by
  have hexp : Measurable fun θ : ℝ => ψ (expUnit (toImaginary (θ • (u : EucIm)))) :=
    hψ.comp (continuous_expLog.comp (by fun_prop)).measurable
  have hang : Measurable (angularWeight ψ u) := (Measurable.mul (by fun_prop) hexp).indicator measurableSet_Ioo
  have hrad : Measurable radialWeight := (by fun_prop : Measurable fun r : ℝ =>
    ENNReal.ofReal (r ^ 3)).indicator measurableSet_Ioo
  rw [← lintegral_planeIntegrand hψ, ← lintegral_comp_polarCoord_symm,
    setLIntegral_congr_fun polarCoord.open_target.measurableSet (planeIntegrand_polar ψ u)]
  simp only [polarCoord_target]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_mul hrad.aemeasurable hang.aemeasurable,
    lintegral_radialWeight, lintegral_angularWeight]
theorem lintegral_radial_density {ψ : UnitQuaternion → ℝ≥0∞} (u : sphere (0 : EucIm) 1) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (haarLogDensity (r • (u : EucIm))) *
    ψ (expUnit (toImaginary (r • (u : EucIm))))) = ENNReal.ofReal (1 / (2 * π ^ 2)) * angularIntegral ψ u := by
  have hu : ‖(u : EucIm)‖ = 1 := by simpa using u.2
  unfold angularIntegral; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : Ioo 0 π ∩ Ioi 0 = Ioo 0 π := inter_eq_self_of_subset_left Ioo_subset_Ioi_self
  rw [← hsub, ← setLIntegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_; have hr0 : 0 < r := hr
  have hn : ‖r • (u : EucIm)‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  by_cases h : r < π
  · rw [indicator_of_mem (show r ∈ Ioo 0 π from ⟨hr0, h⟩)]
    simp only [haarLogDensity, hn, if_pos h, ← mul_assoc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 2
    rw [sinc_of_ne_zero hr0.ne']; field_simp
  · rw [indicator_of_notMem (show r ∉ Ioo 0 π from fun hm => h hm.2)]; simp [haarLogDensity, hn, h]
theorem lintegral_haarUnit {ψ : UnitQuaternion → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ g, ψ g ∂haarUnit = ∫⁻ v : EucIm, ENNReal.ofReal (haarLogDensity v) * ψ (expUnit (toImaginary v)) := by
  have hc := Measure.isMulLeftInvariant_eq_smul radialProjection haarUnit
  set c := Measure.haarScalarFactor radialProjection haarUnit with hcdef
  have h1 : ∫⁻ g, ψ g ∂radialProjection = (c : ℝ≥0∞) * ∫⁻ g, ψ g ∂haarUnit := by
    rw [hc, lintegral_smul_measure]; rfl
  -- Normalise by the volume of the four-dimensional ball used in the projection.
  have hval : (c : ℝ≥0∞) = ENNReal.ofReal (π ^ 2 / 2) := by
    have hmass : radialProjection univ = (c : ℝ≥0∞) := by rw [hc]; simp
    have hset : puncturedBall = ball (0 : EucQuat) 1 \ {0} := by
      ext x; simp [puncturedBall, mem_ball_zero_iff, norm_pos_iff, and_comm]
    rw [← hmass, radialProjection, Measure.map_apply measurable_polarUnit_toQuat MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, hset, measure_sdiff_null (measure_singleton _)]
    norm_num [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) (0 : EucQuat), Nat.factorial]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by rw [hval]; positivity
  apply (ENNReal.mul_right_inj hc0 ENNReal.coe_ne_top).mp
  have hb := measurable_ballIntegrand hψ
  have hm : Measurable fun v : EucIm => ENNReal.ofReal (haarLogDensity v) * ψ (expUnit (toImaginary v)) :=
    measurable_haarLogDensity.ennreal_ofReal.mul (hψ.comp measurable_expLog)
  rw [← h1, lintegral_radialProjection hψ, Measure.volume_eq_prod, lintegral_prod_symm _ hb.aemeasurable,
    lintegral_sphere_polar _ hb.lintegral_prod_left', lintegral_sphere_polar _ hm,
    hval, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [lintegral_radial_ballIntegrand hψ, lintegral_radial_density, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), show π ^ 2 / 2 * (1 / (2 * π ^ 2)) = (1 : ℝ) / 4 by field_simp <;> ring]
theorem haarUnit_eq_map : haarUnit = ((volume : Measure EucIm).withDensity fun v =>
    ENNReal.ofReal (haarLogDensity v)).map expLog := by
  ext A hA
  rw [Measure.map_apply measurable_expLog hA, ← lintegral_indicator_one hA,
    lintegral_haarUnit (measurable_one.indicator hA), ← lintegral_indicator_one (measurable_expLog hA),
    lintegral_withDensity_eq_lintegral_mul _ measurable_haarLogDensity.ennreal_ofReal
    (measurable_one.indicator (measurable_expLog hA))]
  rfl
theorem integral_expLog (ψ : UnitQuaternion → ℝ) (hψ : Continuous ψ) :
    ∫ g, ψ g ∂haarUnit = ∫ v : EucIm, haarLogDensity v * ψ (expUnit (toImaginary v)) := by
  rw [haarUnit_eq_map, integral_map measurable_expLog.aemeasurable hψ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_haarLogDensity.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, fun v => ENNReal.toReal_ofReal (haarLogDensity_nonneg v), Function.comp_apply, expLog]
end HaarLogCoords
end
open scoped Quaternion
open BlockAverages TorusFields TorusLumps MeasureTheory Set Real Metric
namespace WeylFormula
abbrev ImagSpace : Type := EuclideanSpace ℝ (Fin 3)
noncomputable def radialIntegrand (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  (if r < π then sinc r ^ 2 / (2 * π ^ 2) else 0) * φ (1 - cos r)
theorem haarLogDensity_mul_eq_radialIntegrand (φ : ℝ → ℝ) (v : ImagSpace) :
    haarLogDensity v * φ (1 - ((expUnit (toImaginary v) : UnitQuaternion) : ℍ[ℝ]).re) = radialIntegrand φ ‖v‖ := by
  rw [haarLogDensity, radialIntegrand, SharedEstimates.re_expUnit,
    show ‖toImaginary v‖ = ‖v‖ from bondImaginaryIsometry.norm_map v]
theorem volume_real_unitBall : (volume : Measure ImagSpace).real (ball 0 1) = π * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]; simp; positivity
theorem integral_Ioi_sq_mul_radialIntegrand (φ : ℝ → ℝ) : ∫ r in Ioi (0 : ℝ), r ^ 2 * radialIntegrand φ r =
      ∫ r in (0 : ℝ)..π, sin r ^ 2 / (2 * π ^ 2) * φ (1 - cos r) := by
  rw [intervalIntegral.integral_of_le pi_pos.le, integral_Ioc_eq_integral_Ioo,
    show Ioo (0 : ℝ) π = Ioi 0 ∩ Iio π from rfl, ← setIntegral_indicator measurableSet_Iio]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  by_cases h : r < π
  · rw [indicator_of_mem (mem_Iio.mpr h)]
    simp only [radialIntegrand, h, ite_true, sinc_of_ne_zero (mem_Ioi.mp hr).ne']
    field_simp [(mem_Ioi.mp hr).ne']
  · simp [radialIntegrand, h]
theorem integral_haarRealPartDensity_eq_integral_cos {φ : ℝ → ℝ} (hφ : Continuous φ) : ∫ t in (0 : ℝ)..2,
    φ t * haarRealPartDensity t = ∫ r in (0 : ℝ)..π, φ (1 - cos r) * haarRealPartDensity (1 - cos r) * sin r := by
  have hcont : Continuous fun t => φ t * haarRealPartDensity t := by unfold haarRealPartDensity; fun_prop
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := fun r => 1 - cos r)
    (f' := sin) (g := fun t => φ t * haarRealPartDensity t)
    (fun r _ => by simpa using (hasDerivAt_cos r).const_sub 1) continuous_sin.continuousOn hcont
  simp only [Function.comp, cos_zero, cos_pi, sub_self] at h; norm_num at h; exact h.symm
theorem haarRealPartDensity_one_sub_cos_mul_sin {r : ℝ} (h0 : 0 ≤ r) (hπ : r ≤ π) :
    haarRealPartDensity (1 - cos r) * sin r = 2 / π * sin r ^ 2 := by
  have hs : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have : 2 * (1 - cos r) - (1 - cos r) ^ 2 = sin r ^ 2 := by nlinarith [sin_sq_add_cos_sq r]
  rw [haarRealPartDensity, this, Real.sqrt_sq hs]; ring
end WeylFormula
open WeylFormula in
theorem weylIntegrationFormula_holds : WeylIntegrationFormula := by
  have hlaw (φ : ℝ → ℝ) (hφ : Continuous φ) : ∫ g : UnitQuaternion, φ (1 - ((g : UnitQuaternion) : ℍ[ℝ]).re) ∂haarUnit =
        ∫ t in (0 : ℝ)..2, φ t * haarRealPartDensity t := by
    have hc : Continuous fun g : UnitQuaternion => φ (1 - ((g : UnitQuaternion) : ℍ[ℝ]).re) :=
      hφ.comp (continuous_const.sub (Quaternion.continuous_re.comp continuous_subtype_val))
    rw [HaarLogCoords.integral_expLog _ hc]; simp only [haarLogDensity_mul_eq_radialIntegrand]
    rw [integral_fun_norm_addHaar (volume : Measure ImagSpace) (radialIntegrand φ), volume_real_unitBall]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul]
    rw [show (3 - 1 : ℕ) = 2 from rfl, integral_Ioi_sq_mul_radialIntegrand,
      integral_haarRealPartDensity_eq_integral_cos hφ]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Icc 0 π := by simpa [uIcc_of_le pi_pos.le] using hr
    rw [mul_assoc (φ _), haarRealPartDensity_one_sub_cos_mul_sin hr'.1 hr'.2]; have := pi_pos
    field_simp; ring
  have hz (s : ℝ) : partitionFn s = haarCharacterMean s := by
    have h := hlaw (fun t => Real.exp (s * (1 - t))) (by fun_prop); simp only [sub_sub_cancel] at h
    unfold partitionFn haarCharacterMean haarLaplace; rw [h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_; rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  refine ⟨hlaw, hz, fun s => ?_⟩; unfold logPartitionGap haarGap; rw [hz]
end YangMills.Construction.ColdStepAtMirrorFrames
