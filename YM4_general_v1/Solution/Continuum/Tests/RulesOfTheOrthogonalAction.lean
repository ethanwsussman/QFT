import Solution.Gibbs.Tests.RegularityAndSupportsOfTheUnitKernelsProof  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  set_option autoImplicit false
section  namespace YangMills.Construction.Tower.MassivePropagator
noncomputable def resolvent (z : ℝ) (q : InfiniteLattice.AmbientSpace) : ℝ := (∑ μ, (2 - 2 * Real.cos (q μ)) + z)⁻¹
noncomputable def brillouinAverage (g : InfiniteLattice.AmbientSpace → ℝ) : ℝ := ((2 * Real.pi) ^ 4)⁻¹ * ∫ q in Set.Icc (fun _ : Fin 4 => -Real.pi) (fun _ => Real.pi), g q
def PowerBounds : Prop := ∃ C : ℝ, ∀ z : ℝ, 0 < z → brillouinAverage (resolvent z) ≤ C ∧ (z ≤ 1 → |brillouinAverage (fun q => resolvent z q ^ 2) - 1 / (16 * Real.pi ^ 2) * Real.log (1 / z)| ≤ C)
end YangMills.Construction.Tower.MassivePropagator  open MeasureTheory Set YangMills.Construction.InfiniteLattice YangMills.Construction.TorusMetric  noncomputable section  namespace YangMills.Construction.Tower.MassivePropagator
abbrev brillouinZone : Set AmbientSpace := Set.Icc (fun _ : Fin 4 => -Real.pi) (fun _ => Real.pi)
def quadraticRatio : ℝ := Real.pi ^ 2 / 4
def latticeSymbol (q : AmbientSpace) : ℝ := ∑ μ, (2 - 2 * Real.cos (q μ))
theorem sq_sub_two_sub_two_cos_le_pow_four (t : ℝ) : t ^ 2 - (2 - 2 * Real.cos t) ≤ t ^ 4 := by by_cases h : |t| ≤ 1; · { have h2 := (abs_le.1 (Real.cos_bound h)).2; rw [Even.pow_abs (show Even (4 : ℕ) from ⟨2, rfl⟩)] at h2; linarith [(show 0 ≤ t ^ 4 by positivity)] }; · { have h1 : 1 < |t| := not_le.1 h; nlinarith [Real.cos_le_one t, (one_le_sq_iff_one_le_abs t).mpr h1.le] }
theorem euclidNormVec_nonneg (q : AmbientSpace) : 0 ≤ euclidNormVec q := Real.sqrt_nonneg _
theorem euclidNormVec_sq (q : AmbientSpace) : euclidNormVec q ^ 2 = ∑ μ, q μ ^ 2 := by apply Parametrix.UnitKernelSupport.euclidNormVec_sq
theorem continuous_latticeSymbol : Continuous latticeSymbol := by unfold latticeSymbol; fun_prop
theorem latticeSymbol_nonneg (q : AmbientSpace) : 0 ≤ latticeSymbol q := Finset.sum_nonneg fun μ _ => by linarith [Real.cos_le_one (q μ)]
theorem latticeSymbol_le_sq (q : AmbientSpace) : latticeSymbol q ≤ euclidNormVec q ^ 2 := by rw [euclidNormVec_sq, latticeSymbol]; exact Finset.sum_le_sum fun μ _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := q μ)]
theorem jordan_le_latticeSymbol {q : AmbientSpace} (hq : q ∈ brillouinZone) : 4 / Real.pi ^ 2 * euclidNormVec q ^ 2 ≤ latticeSymbol q := by rw [euclidNormVec_sq, Finset.mul_sum, latticeSymbol]; refine Finset.sum_le_sum fun μ _ => ?_; linear_combination 2 * Real.cos_le_one_sub_mul_cos_sq (x := q μ) (abs_le.2 ⟨hq.1 μ, hq.2 μ⟩)
theorem sq_sub_latticeSymbol_le (q : AmbientSpace) : euclidNormVec q ^ 2 - latticeSymbol q ≤ euclidNormVec q ^ 4 := by change _ ≤ euclidNormVec q ^ (2 * 2); rw [pow_mul, euclidNormVec_sq, latticeSymbol, ← Finset.sum_sub_distrib]; refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg (f := fun μ => q μ ^ 2) fun _ _ => sq_nonneg _); exact Finset.sum_le_sum fun μ _ => (sq_sub_two_sub_two_cos_le_pow_four (q μ)).trans_eq (pow_mul (q μ) 2 2)
theorem integral_radial_polar (f : ℝ → ℝ) : ∫ q : AmbientSpace, f (euclidNormVec q) = 2 * Real.pi ^ 2 * ∫ y in Ioi (0 : ℝ), y ^ 3 * f y := by
  have h1 : ∫ q : AmbientSpace, f (euclidNormVec q) = ∫ x : EuclideanSpace ℝ (Fin 4), f ‖x‖ := by have h := ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm).integral_comp' (fun x : EuclideanSpace ℝ (Fin 4) => f ‖x‖); refine h ▸ integral_congr_ae (Filter.Eventually.of_forall fun q => ?_); simp only []; rw [AmbientPoints.euclidNormVec_eq_norm]; rfl
  rw [h1, integral_fun_norm_addHaar volume f, (show (volume : Measure (EuclideanSpace ℝ (Fin 4))).real (Metric.ball 0 1) = Real.pi ^ 2 / 2 by
    rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    simp [Nat.factorial]; positivity), finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul]; norm_num; ring
theorem setIntegral_euclidNormVec_le_radial (f : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R) : ∫ q in {q : AmbientSpace | euclidNormVec q ≤ R}, f (euclidNormVec q) =
      2 * Real.pi ^ 2 * ∫ y in (0 : ℝ)..R, y ^ 3 * f y := by
  have hS : MeasurableSet {q : AmbientSpace | euclidNormVec q ≤ R} := measurableSet_le SeparatedTuples.continuous_euclidNormVec.measurable measurable_const; rw [← integral_indicator hS]; change (∫ q : AmbientSpace, (Iic R).indicator f (euclidNormVec q)) = _; rw [integral_radial_polar, intervalIntegral.integral_of_le hR]
  rw [← show (Iic R).indicator (fun y => y ^ 3 * f y) = (fun y => y ^ 3 * (Iic R).indicator f y) from funext fun y => indicator_mul_right (i := y) _ (fun y => y ^ 3) f, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
theorem integrableOn_brillouinZone {g : AmbientSpace → ℝ} (hg : Continuous g) : IntegrableOn g brillouinZone := hg.continuousOn.integrableOn_compact isCompact_Icc
theorem brillouinZone_subset_euclidNormVec_le : brillouinZone ⊆ {q : AmbientSpace | euclidNormVec q ≤ 2 * Real.pi} := fun ⦃q⦄ hq => by refine (Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm q).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr fun i => ?_) two_pos.le); exact (Real.norm_eq_abs _).trans_le (abs_le.2 ⟨hq.1 i, hq.2 i⟩)
private theorem euclidNormVec_ball_subset {r R : ℝ} (h : r ≤ R) : {q : AmbientSpace | euclidNormVec q ≤ r} ⊆ Icc (fun _ => -R) (fun _ => R) := fun ⦃q⦄ hq =>
  have b := fun μ => abs_le.1 ((Parametrix.UnitKernelSupport.abs_apply_le_euclidNormVec q μ).trans (le_trans (show euclidNormVec q ≤ r from hq) h))
  ⟨fun μ => (b μ).1, fun μ => (b μ).2⟩
theorem setIntegral_brillouinZone_le_radial {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ r, 0 ≤ r → 0 ≤ f r) : ∫ q in brillouinZone, f (euclidNormVec q) ≤ 2 * Real.pi ^ 2 * ∫ y in (0 : ℝ)..(2 * Real.pi), y ^ 3 * f y := by rw [← setIntegral_euclidNormVec_le_radial f _ (by positivity)]; have hc : Continuous fun q : AmbientSpace => f (euclidNormVec q) := hf.comp SeparatedTuples.continuous_euclidNormVec; exact setIntegral_mono_set (hc.continuousOn.integrableOn_compact (isCompact_Icc.of_isClosed_subset (isClosed_le SeparatedTuples.continuous_euclidNormVec continuous_const) (euclidNormVec_ball_subset (le_refl (2 * Real.pi))))) (Filter.Eventually.of_forall fun q => hnn _ (euclidNormVec_nonneg q)) brillouinZone_subset_euclidNormVec_le.eventuallySubset
theorem quadraticRatio_pos : 0 < quadraticRatio := by unfold quadraticRatio; positivity
theorem one_le_quadraticRatio : 1 ≤ quadraticRatio := by unfold quadraticRatio; nlinarith [Real.pi_gt_three]
theorem resolvent_eq (z : ℝ) (q : AmbientSpace) : resolvent z q = (latticeSymbol q + z)⁻¹ := rfl
theorem continuous_resolvent {z : ℝ} (hz : 0 < z) : Continuous (resolvent z) := (continuous_latticeSymbol.add (continuous_const (y := z))).inv₀ fun q => (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz).ne'
theorem resolvent_pos {z : ℝ} (hz : 0 < z) (q : AmbientSpace) : 0 < resolvent z q := inv_pos.mpr (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz)
def radialResolvent (z r : ℝ) : ℝ := (r ^ 2 + z)⁻¹
theorem radialResolvent_pos {z : ℝ} (hz : 0 < z) (r : ℝ) : 0 < radialResolvent z r := inv_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg r) hz)
theorem continuous_radialResolvent {z : ℝ} (hz : 0 < z) : Continuous (radialResolvent z) := (by fun_prop : Continuous fun r : ℝ => r ^ 2 + z).inv₀ fun r => (add_pos_of_nonneg_of_pos (sq_nonneg r) hz).ne'
theorem sq_mul_radialResolvent_le_one {z : ℝ} (hz : 0 < z) (r : ℝ) : r ^ 2 * radialResolvent z r ≤ 1 := by exact mul_inv_le_one_of_le₀ (le_add_of_nonneg_right hz.le) (add_nonneg (sq_nonneg r) hz.le)
theorem resolvent_le_radialResolvent {z : ℝ} (hz : 0 < z) {q : AmbientSpace} (hq : q ∈ brillouinZone) : resolvent z q ≤ quadraticRatio * radialResolvent z (euclidNormVec q) := by rw [resolvent_eq, radialResolvent, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀' (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz), mul_add]; refine add_le_add ((div_le_iff₀' quadraticRatio_pos).mp ?_) (le_mul_of_one_le_left hz.le one_le_quadraticRatio); rw [div_eq_mul_inv, quadraticRatio, inv_div, mul_comm]; exact jordan_le_latticeSymbol hq
theorem radialResolvent_le_resolvent {z : ℝ} (hz : 0 < z) (q : AmbientSpace) : radialResolvent z (euclidNormVec q) ≤ resolvent z q := inv_anti₀ (add_pos_of_nonneg_of_pos (latticeSymbol_nonneg q) hz) (add_le_add (latticeSymbol_le_sq q) le_rfl)
theorem resolvent_sq_sub_radialResolvent_sq_le {z : ℝ} (hz : 0 < z) {q : AmbientSpace} (hq : q ∈ brillouinZone) : |resolvent z q ^ 2 - radialResolvent z (euclidNormVec q) ^ 2| ≤ 2 * quadraticRatio ^ 2 * radialResolvent z (euclidNormVec q) := by
  obtain ⟨hU, hW⟩ := resolvent_pos hz q, radialResolvent_pos hz (euclidNormVec q); obtain ⟨hUW, hWU, hs⟩ := resolvent_le_radialResolvent hz hq, radialResolvent_le_resolvent hz q, latticeSymbol_nonneg q; set U := resolvent z q with hUdef; set W := radialResolvent z (euclidNormVec q) with hWdef; have e : U - W = U * W * (euclidNormVec q ^ 2 - latticeSymbol q) := (by rw [hUdef, hWdef, resolvent_eq, radialResolvent, inv_sub_inv' (by positivity) (by positivity), add_sub_add_right_eq_sub, mul_right_comm]); have hb := quadraticRatio_pos; have gap : U - W ≤ quadraticRatio := by rw [e]; exact (mul_le_mul (mul_le_mul_of_nonneg_right hUW hW.le) (sq_sub_latticeSymbol_le q) (sub_nonneg.mpr (latticeSymbol_le_sq q)) (by positivity)).trans (le_of_eq_of_le (by ring) (mul_le_of_le_one_right hb.le (pow_le_one₀ (by positivity) (sq_mul_radialResolvent_le_one hz (euclidNormVec q)) (n := 2))))
  rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hW.le hWU 2)), sq_sub_sq, mul_comm (U + W)]; exact (mul_le_mul gap (show U + W ≤ 2 * quadraticRatio * W by linarith) (by positivity) hb.le).trans_eq (by ring)
def radialConstant : ℝ := 2 * Real.pi ^ 2 * (2 * Real.pi * (2 * Real.pi))
theorem integral_le_radialResolvent {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) {g : AmbientSpace → ℝ} (hg : Continuous g) (h : ∀ q ∈ brillouinZone, g q ≤ c * radialResolvent z (euclidNormVec q)) : ∫ q in brillouinZone, g q ≤ c * radialConstant := by have hf := continuous_radialResolvent hz; have hr := setIntegral_brillouinZone_le_radial hf (fun r _ => (radialResolvent_pos hz r).le); have hi : Continuous fun q : AmbientSpace => c * radialResolvent z (euclidNormVec q) := continuous_const.mul (hf.comp SeparatedTuples.continuous_euclidNormVec); refine (setIntegral_mono_on (integrableOn_brillouinZone hg) (integrableOn_brillouinZone hi) measurableSet_Icc h).trans ?_; rw [integral_const_mul,radialConstant]; refine mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) hc; have hM (y : ℝ) (hy : y ∈ Icc 0 (2 * Real.pi)) : y ^ 3 * radialResolvent z y ≤ 2 * Real.pi := (by rw [pow_succ',mul_assoc]; exact (mul_le_of_le_one_right hy.1 (sq_mul_radialResolvent_le_one hz y)).trans hy.2); simpa [mul_assoc, mul_left_comm, mul_comm] using intervalIntegral.integral_mono_on (a := 0) (b := 2 * Real.pi) (g := fun _ => 2 * Real.pi) (by positivity) (((continuous_pow 3).mul hf).intervalIntegrable (μ := volume) _ _) (continuous_const.intervalIntegrable (μ := volume) _ _) hM
theorem radialIntegral_radialResolvent_sq_eq {z : ℝ} (hz : 0 < z) (R : ℝ) : ∫ y in (0 : ℝ)..R, y ^ 3 *
    radialResolvent z y ^ 2 = 1 / 2 * (Real.log (R ^ 2 + z) + z * radialResolvent z R - Real.log z - 1) := by
  have hM := continuous_radialResolvent hz
  have hd (y : ℝ) : HasDerivAt (fun y => 1 / 2 * (Real.log (y ^ 2 + z) + z * radialResolvent z y))
    (y ^ 3 * radialResolvent z y ^ 2) y := by
    have hw : y ^ 2 + z ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg y) hz).ne'; have h0 : HasDerivAt (fun y : ℝ => y ^ 2 + z) (2 * y) y := (by simpa using (hasDerivAt_pow 2 y).add_const z); exact (((h0.log hw).fun_add ((h0.fun_inv hw).const_mul z)).const_mul (1 / 2 : ℝ)).congr_deriv (by unfold radialResolvent; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (Continuous.intervalIntegrable (by fun_prop) _ _)]; simp only [(show z * radialResolvent z 0 = 1 by simp [radialResolvent, hz.ne']), zero_pow (by decide : 2 ≠ 0), zero_add]; ring
theorem abs_setIntegral_resolvent_sq_sub_le {z : ℝ} (hz : 0 < z) : |(∫ q in brillouinZone, resolvent z q ^ 2) - ∫ q in brillouinZone, radialResolvent z (euclidNormVec q) ^ 2| ≤
      2 * quadraticRatio ^ 2 * radialConstant := by
  obtain ⟨hY, hM, hE⟩ := continuous_resolvent hz, continuous_radialResolvent hz, SeparatedTuples.continuous_euclidNormVec; have hb := quadraticRatio_pos; have hc1 : Continuous fun q : AmbientSpace => resolvent z q ^ 2 := (by fun_prop); have hc2 : Continuous fun q : AmbientSpace => radialResolvent z (euclidNormVec q) ^ 2 := (by fun_prop); rw [← integral_sub (integrableOn_brillouinZone hc1) (integrableOn_brillouinZone hc2)]; exact abs_integral_le_integral_abs.trans (integral_le_radialResolvent (c := 2 * quadraticRatio ^ 2) hz (by positivity) (hc1.sub hc2).abs fun _ hq => resolvent_sq_sub_radialResolvent_sq_le hz hq)
theorem abs_setIntegral_radialResolvent_sq_sub_log_le {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : |(∫ q in brillouinZone, radialResolvent z (euclidNormVec q) ^ 2) - Real.pi ^ 2 * Real.log (1 / z)| ≤
      (2 * Real.pi) ^ 4 + Real.pi ^ 2 := by
  have hM := continuous_radialResolvent hz; have hE := SeparatedTuples.continuous_euclidNormVec; have hc : Continuous fun q : AmbientSpace => radialResolvent z (euclidNormVec q) ^ 2 := (by fun_prop); have hlow := setIntegral_mono_set (integrableOn_brillouinZone hc) (Filter.Eventually.of_forall fun q => sq_nonneg (radialResolvent z (euclidNormVec q))) (euclidNormVec_ball_subset (r := 1) (R := Real.pi) (by linarith [Real.pi_gt_three])).eventuallySubset; have hhigh := setIntegral_brillouinZone_le_radial (f := fun r => radialResolvent z r ^ 2) (hM.pow 2) (fun _ _ => sq_nonneg _); rw [setIntegral_euclidNormVec_le_radial (fun r => radialResolvent z r ^ 2) 1 zero_le_one, radialIntegral_radialResolvent_sq_eq hz] at hlow; rw [radialIntegral_radialResolvent_sq_eq hz] at hhigh; rw [one_div, Real.log_inv, abs_le]; constructor
  · { have hl := Real.log_nonneg (show 1 ≤ (1 : ℝ)^2 + z by linarith); have hr := radialResolvent_pos hz 1; have hr' := mul_nonneg (sq_nonneg Real.pi) (mul_nonneg hz.le hr.le); rw [le_sub_iff_add_le]; refine le_trans ?_ hlow; linear_combination mul_nonneg (sq_nonneg Real.pi) hl + hr' + pow_nonneg (show 0 ≤ 2 * Real.pi by positivity) 4 }; · { have hl : Real.log ((2 * Real.pi) ^ 2 + z) ≤ (2 * Real.pi) ^ 2 := (by linarith [Real.log_le_sub_one_of_pos (show 0 < (2 * Real.pi) ^ 2 + z by positivity)]); have hr : z * radialResolvent z (2 * Real.pi) ≤ 1 := mul_inv_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg (2 * Real.pi))) (by positivity); linarith only [hhigh, mul_le_mul_of_nonneg_left hl (sq_nonneg Real.pi), mul_le_mul_of_nonneg_left hr (sq_nonneg Real.pi), sq_nonneg Real.pi, pow_nonneg Real.pi_pos.le 4] }
theorem powerBounds_holds : PowerBounds := by have hb := quadraticRatio_pos; set c : ℝ := ((2 * Real.pi) ^ 4)⁻¹ with hcdef; have hc : 0 < c := (by positivity); let A := quadraticRatio * radialConstant; let F := 2 * quadraticRatio ^ 2 * radialConstant + ((2 * Real.pi) ^ 4 + Real.pi ^ 2); exact ⟨c * max A F, fun z hz => ⟨mul_le_mul_of_nonneg_left ((integral_le_radialResolvent hz hb.le (continuous_resolvent hz) (fun _ hq => resolvent_le_radialResolvent hz hq)).trans (le_max_left A F)) hc.le, fun hz1 => (by rw [(show brillouinAverage (fun q => resolvent z q ^ 2) - 1 / (16 * Real.pi ^ 2) * Real.log (1 / z) = c * ((∫ q in brillouinZone, resolvent z q ^ 2) - Real.pi ^ 2 * Real.log (1 / z)) by rw [brillouinAverage, hcdef]; field_simp; ring), abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (((abs_sub_le _ _ _).trans (add_le_add (abs_setIntegral_resolvent_sq_sub_le hz) (abs_setIntegral_radialResolvent_sq_sub_log_le hz hz1))).trans (le_max_right A F)) hc.le)⟩⟩
end YangMills.Construction.Tower.MassivePropagator  end  end  section  open MeasureTheory  namespace YangMills.Construction.AdmissibleConstants  open YangMills.Construction.TestFunctions YangMills.Construction.InfiniteLattice
theorem isBoundedBorelCompactlySupported_of_lipschitz {f : AmbientSpace → ℝ} (hf : IsLipschitzFor euclidDistR4 f) {x : AmbientSpace} {R : ℝ} (hR : 0 < R) (hx : tsupport f ⊆ closedBallR4 x R) : InfiniteLattice.IsBoundedBorelCompactlySupported f := by have hc := Parametrix.UnitKernelSupport.continuous_of_isLipschitzFor_r4 hf; have hs : HasCompactSupport f := Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f) ((Parametrix.UnitKernelSupport.isBounded_closedBallR4 x hR.le).subset hx); exact ⟨hc.measurable, hs.exists_bound_of_continuous hc, hs⟩
end YangMills.Construction.AdmissibleConstants  end  section  open Filter Set Topology  noncomputable section  namespace YangMills.Construction.ReflectionPositivity  open TorusMetric
abbrev Space : Type := Fin 4 → ℝ
abbrev ScalarField : Type := Space → ℝ
abbrev Tuple := SeparatedTuples.SepTuple
abbrev tuplesSupportedIn := SeparatedTuples.supportedIn
abbrev Concatenable := SeparatedTuples.SepTuple.Composable
abbrev concat := SeparatedTuples.SepTuple.glue
alias concatenable_of_disjoint := SeparatedTuples.composable_of_mem_supportedIn
structure EuclidIsometry where
  toFun : Space → Space
  preserves_dist : ∀ x y, euclidNormVec (toFun x - toFun y) = euclidNormVec (x - y)
namespace EuclidIsometry
theorem contDiff_toFun (r : EuclidIsometry) : ContDiff ℝ 1 r.toFun := AmbientPoints.contDiff_of_preservesDist r.preserves_dist
theorem bijective_toFun (r : EuclidIsometry) : Function.Bijective r.toFun := AmbientPoints.bijective_of_preservesDist r.preserves_dist
def toPerm (r : EuclidIsometry) : Space ≃ Space := Equiv.ofBijective r.toFun r.bijective_toFun
def symm (r : EuclidIsometry) : EuclidIsometry where
  toFun := r.toPerm.symm
  preserves_dist x y := by rw [← r.preserves_dist]; have h : ∀ z, r.toFun (r.toPerm.symm z) = z := r.toPerm.apply_symm_apply; rw [h, h]
theorem toFun_symm (r : EuclidIsometry) (x : Space) : r.toFun (r.symm.toFun x) = x := r.toPerm.apply_symm_apply x
def toHomeo (r : EuclidIsometry) : Space ≃ₜ Space where
  toEquiv := r.toPerm
  continuous_toFun := r.contDiff_toFun.continuous
  continuous_invFun := r.symm.contDiff_toFun.continuous
def translate (v : Space) : EuclidIsometry where
  toFun x := x + v
  preserves_dist x y := by simp
theorem symm_translate (v x : Space) : (translate v).symm.toFun x = x - v := by apply (translate v).bijective_toFun.1; rw [toFun_symm]; simp [translate]
end EuclidIsometry  open EuclidIsometry
def pushFn (r : EuclidIsometry) (f : ScalarField) : ScalarField := f ∘ r.symm.toFun
theorem tsupport_pushFn (r : EuclidIsometry) (f : ScalarField) : tsupport (pushFn r f) = r.symm.toFun ⁻¹' tsupport f := tsupport_comp_eq_preimage f r.toHomeo.symm
theorem map_pushFn_mem (r : EuclidIsometry) (X : Tuple) : SeparatedTuples.IsDisjointlySupported (X.1.map (pushFn r)) := by refine ⟨fun g hg => ?_, ?_⟩; · { obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg; obtain ⟨h₁, h₂⟩ := X.2.1 f hf; refine ⟨ContDiff.comp h₁ r.symm.contDiff_toFun, ?_⟩; exact show IsCompact (tsupport (pushFn r f)) by simpa only [tsupport_pushFn] using! r.toHomeo.symm.isCompact_preimage.2 h₂ }; · { exact List.pairwise_map.2 (X.2.2.imp fun h => by rw [tsupport_pushFn, tsupport_pushFn]; exact h.preimage _) }
def push (r : EuclidIsometry) (X : Tuple) : Tuple := ⟨X.1.map (pushFn r), map_pushFn_mem r X⟩
theorem push_translate (v : Space) (X : Tuple) : (push (translate v) X).1 = X.1.map fun f x => f (x - v) := by exact List.map_congr_left fun f _ => funext fun x => by simp [pushFn, symm_translate]
theorem push_eq (r : EuclidIsometry) (X : Tuple) : SeparatedTuples.push r.toFun X = push r X := by
  have he : SeparatedTuples.pushList r.toFun X.1 = (push r X).1 := by rw [SeparatedTuples.pushList, (show SeparatedTuples.invMap r.toFun = r.symm.toFun from funext fun x => r.bijective_toFun.1 (((Function.rightInverse_invFun r.bijective_toFun.2) x).trans (r.toFun_symm x).symm))]; rfl
  rw [SeparatedTuples.push, dif_pos (show SeparatedTuples.IsDisjointlySupported (SeparatedTuples.pushList r.toFun X.1) from he.symm ▸ (push r X).2)]; exact Subtype.ext he
theorem push_translate_eq (v : Space) (X : Tuple) : SeparatedTuples.push (SeparatedTuples.translate v) X = push (translate v) X := push_eq (translate v) X
end YangMills.Construction.ReflectionPositivity  end  end  section  open Set  namespace YangMills.Construction.ReflectionPositivity
noncomputable def maxNorm (x : Space) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun μ => |x μ|
theorem maxNorm_eq_norm (x : Space) : maxNorm x = ‖x‖ := @LatticeConventions.supNorm_eq_norm x
noncomputable def centredCube (r : ℝ) : Set Space := {x | maxNorm x < r}
end YangMills.Construction.ReflectionPositivity  end  section  open Matrix MeasureTheory  namespace YangMills.Construction.OrthogonalAction  open Orthogonal InfiniteLattice
noncomputable def matMap (Q : orthogonalGroupFour) : AmbientSpace → AmbientSpace := fun x => Q.1 *ᵥ x
