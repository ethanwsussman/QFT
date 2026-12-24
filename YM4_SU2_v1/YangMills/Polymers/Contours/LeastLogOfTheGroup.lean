import YangMills.Polymers.Chains.LeastQuarticGaugeProof
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Quaternion
namespace YangMills.Construction.QuaternionLog
open YangMills.Construction.BlockAverages YangMills.Construction.LumpContours YangMills.Construction.GaugeFixing
theorem arccos_re_eq_norm_minimalLog_and_lt_pi (g : UnitQuaternion) (hg : g ≠ -1) :
    Real.arccos (g : ℍ[ℝ]).re = ‖((minimalLog g : imaginaryQuaternions) : ℍ[ℝ])‖ ∧
      ‖((minimalLog g : imaginaryQuaternions) : ℍ[ℝ])‖ < Real.pi := by
  refine ⟨arccos_re_eq_minimalLog_norm g, lt_of_le_of_ne (norm_minimalLog_le_pi g) fun hpi => hg ?_⟩
  apply Subtype.ext; show (g : ℍ[ℝ]) = -1
  have he := coe_expUnit_eq (minimalLog g); rw [expUnit_minimalLog, hpi] at he; simpa using he
/-- Radial extension of the unit logarithm. The inverse function theorem takes care of
the removable singularity of the arccosine formula at the identity. -/
def polarLog (q : ℍ[ℝ]) : ℍ[ℝ] := unitQuaternionLog (polarUnit q)

theorem minimalLog_eq_polarLog (g : UnitQuaternion) (hg : g ≠ -1) : (minimalLog g : ℍ[ℝ]) = polarLog g := by
  have h : ‖unitQuaternionLog g‖ < Real.pi := by
    rw [norm_unitQuaternionLog, arccos_re_eq_minimalLog_norm]
    exact (arccos_re_eq_norm_minimalLog_and_lt_pi g hg).2
  have he := minimalLog_expUnit ⟨unitQuaternionLog g, re_unitQuaternionLog g⟩ h
  rw [expUnit_unitQuaternionLog] at he; simp only [he, polarLog, BlockLines.polarUnit_coe, Submodule.coe_mk]

theorem contDiffAt_polarLog {q : ℍ[ℝ]} (hq : q ≠ 0) (ha : (polarUnit q : ℍ[ℝ]).re ≠ -1) :
    ContDiffAt ℝ 40 polarLog q := by
  let U : ℍ[ℝ] → ℍ[ℝ] := fun p => polarUnit p
  have hu : ContDiffAt ℝ 40 U q := by
    have hid : ContDiffAt ℝ 40 (fun p : ℍ[ℝ] => p) q := contDiffAt_id
    apply (((hid.norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul hid).congr_of_eventuallyEq
    exact (eventually_ne_nhds hq).mono fun _ hp => coe_polarUnit hp
  have hr : ContDiffAt ℝ 40 (fun p => (U p).re) q := ChartCoordinates.reCLM.contDiff.contDiffAt.comp q hu
  have hs : (U q).re ^ 2 + ‖pureComponent (U q)‖ ^ 2 = 1 := re_sq_add_norm_pureComponent_sq (polarUnit q)
  by_cases h : pureComponent (U q) = 0
  · have hs' : (U q).re ^ 2 = 1 := by simpa [h] using hs
    have h1 := (sq_eq_one_iff.mp hs').resolve_right ha
    have he : U q = 1 := by simpa [h, h1] using (re_add_pureComponent (U q)).symm
    have ht : Filter.Tendsto polarLog (nhds q) (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      change Filter.Tendsto (fun p => ‖unitQuaternionLog (polarUnit p)‖) _ _; simp only [norm_unitQuaternionLog]
      simpa only [h1, Real.arccos_one] using! (Real.continuous_arccos.tendsto (U q).re).comp hr.continuousAt.tendsto
    letI : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
    have hexp : ContDiffAt ℝ 40 (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) 0 :=
      (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : ℍ[ℝ])).contDiffAt
    have hi : ContDiffAt ℝ 40 qlog (U q) := by
      rw [he, ← exp_zero_eq_one]; exact hexp.to_localInverse hasFDerivAt_exp_zero_refl (by norm_num)
    refine (hi.comp q hu).congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually eventually_qlog_exp] with p hp
    simp only [polarLog, exp_unitQuaternionLog] at hp; exact hp.symm
  · have h1 : (U q).re ≠ 1 := fun h1 => by nlinarith [norm_pos_iff.mpr h]
    have hp : ContDiffAt ℝ 40 (fun p => pureComponent (U p)) q :=
      imaginaryQuaternions.subtypeL.contDiff.contDiffAt.comp q
        (GaugeMotions.pureComponentCLM.contDiff.contDiffAt.comp q hu)
    have hθ := (Real.contDiffAt_arccos ha h1 (n := 40)).comp q hr
    refine ((hθ.div (hp.norm ℝ h) (norm_ne_zero_iff.mpr h)).smul hp).congr_of_eventuallyEq ?_
    exact (hp.continuousAt.eventually_ne h).mono fun p h' => unitQuaternionLog_of_pure_ne_zero (g := polarUnit p) h'

theorem continuousOn_coe_minimalLog :
    ContinuousOn (fun g : UnitQuaternion => (minimalLog g : ℍ[ℝ])) {(-1 : UnitQuaternion)}ᶜ := by
  refine ContinuousOn.congr (f := fun g : UnitQuaternion => polarLog g) ?_ (fun g hg => minimalLog_eq_polarLog g hg)
  intro g hg
  have ha : (polarUnit (g : ℍ[ℝ]) : ℍ[ℝ]).re ≠ -1 := by
    rw [BlockLines.polarUnit_coe]; intro h
    obtain ⟨e, hlt⟩ := arccos_re_eq_norm_minimalLog_and_lt_pi g hg
    rw [h, Real.arccos_neg_one] at e; exact hlt.ne e.symm
  exact ((contDiffAt_polarLog (coe_unitQuaternion_ne_zero g) ha).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt

private theorem re_pos_of_near {q : ℍ[ℝ]} (hq : ‖q - 1‖ < 1) : 0 < q.re := by
  rw [norm_sub_rev] at hq; have h := (quaternion_re_le_norm (1 - q)).trans_lt hq
  rw [Quaternion.re_sub, Quaternion.re_one] at h; linarith

theorem polarLog_smooth (q : ℍ[ℝ]) (hq : q ∈ Metric.ball (1 : ℍ[ℝ]) 1) : ContDiffAt ℝ 40 polarLog q := by
  rw [Metric.mem_ball, dist_eq_norm] at hq; have hr := re_pos_of_near hq
  have hn : q ≠ 0 := fun e => by simp [e] at hr
  apply contDiffAt_polarLog hn; rw [coe_polarUnit hn, Quaternion.re_smul, smul_eq_mul]
  exact ne_of_gt (lt_trans neg_one_lt_zero (by positivity))

theorem minimalLog_near_one (g : UnitQuaternion) (hg : ‖(g : ℍ[ℝ]) - 1‖ < 1) : (minimalLog g : ℍ[ℝ]) = polarLog g := by
  apply minimalLog_eq_polarLog; intro h
  have hp := re_pos_of_near hg; rw [h] at hp
  change (0 : ℝ) < -1 at hp; norm_num at hp
theorem norm_minimalLog_neg_one : ‖((minimalLog (-1 : UnitQuaternion) : imaginaryQuaternions) : ℍ[ℝ])‖ = Real.pi := by
  rw [← arccos_re_eq_minimalLog_norm]; change Real.arccos ((-1 : ℍ[ℝ]).re) = Real.pi; simp
theorem norm_conj_unit (u : UnitQuaternion) (a : ℍ[ℝ]) : ‖(u : ℍ[ℝ]) * a * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ])‖ = ‖a‖ := by
  rw [norm_mul, norm_mul, BlockAverages.norm_coe_unitQuaternion, BlockAverages.norm_coe_unitQuaternion, one_mul, mul_one]
theorem coe_minimalLog_conj (u γ : UnitQuaternion) (hγ : γ ≠ -1) :
    ((minimalLog (u * γ * u⁻¹) : imaginaryQuaternions) : ℍ[ℝ]) =
      (u : ℍ[ℝ]) * ((minimalLog γ : imaginaryQuaternions) : ℍ[ℝ]) * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) := by
  let w : imaginaryQuaternions := ⟨(u : ℍ[ℝ]) * (minimalLog γ : ℍ[ℝ]) * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]),
    (GaugedCriticality.re_conj_unit _ _).trans (minimalLog γ).2⟩
  have hw : ‖(w : ℍ[ℝ])‖ < Real.pi := by
    rw [show (w : ℍ[ℝ]) = (u : ℍ[ℝ]) * (minimalLog γ : ℍ[ℝ]) * ((u⁻¹ : UnitQuaternion) : ℍ[ℝ]) by rfl, norm_conj_unit]
    exact (arccos_re_eq_norm_minimalLog_and_lt_pi γ hγ).2
  have hw' : expUnit w = u * γ * u⁻¹ :=
    (expUnit_conjugation (g := u) (w := minimalLog γ) (w' := w) rfl).trans (by rw [expUnit_minimalLog])
  exact congrArg (fun v : imaginaryQuaternions => (v : ℍ[ℝ])) ((congrArg minimalLog hw').symm.trans (minimalLog_expUnit w hw))
end YangMills.Construction.QuaternionLog
end
