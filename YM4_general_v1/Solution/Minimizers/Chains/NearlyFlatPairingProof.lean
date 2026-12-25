import Solution.Polymers.Contours.AMoveReadAtZero  import Solution.Minimizers.Chains.BoundsOfTheReferenceProof  set_option autoImplicit false
section  open scoped Quaternion  namespace YangMills.Construction.TorusFields  open YangMills.Construction.BlockAverages  variable {n : ℕ}
alias coe_inv_unitQuaternion := _root_.YangMills.Construction.BlockAverages.coe_unitQuaternion_inv
theorem norm_unitQuaternion (g : UnitQuaternion) : ‖(g : ℍ[ℝ])‖ = 1 := by apply BlockAverages.norm_coe_unitQuaternion
theorem re_star_mul_inv_inv (q : ℍ[ℝ]) (v : UnitQuaternion) : (star q * (((v⁻¹)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = (q * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by rw [inv_inv, coe_inv_unitQuaternion, GaugedChains.quaternion_re_mul_comm, ← Quaternion.re_star, star_mul, star_star]
theorem sq_norm_unitQuaternion_sub_one (g : UnitQuaternion) : ‖(g : ℍ[ℝ]) - 1‖ ^ 2 = 2 * (1 - (g : ℍ[ℝ]).re) := by rw [BlockAverages.norm_unitQuaternion_sub_one_sq]; ring
theorem re_unitQuaternion_conj (g h : UnitQuaternion) : ((g * h * g⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = (h : ℍ[ℝ]).re := by rw [Submonoid.coe_mul, Submonoid.coe_mul, GaugedChains.quaternion_re_mul_comm, ← mul_assoc, GaugeFixing.coe_inv_mul_coe, one_mul]
theorem holonomy_gaugeTransform (g : TorusSite n → UnitQuaternion) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : holonomy (gaugeTransform g U) x μ ν = g x * holonomy U x μ ν * (g x)⁻¹ := by unfold holonomy gaugeTransform; simp only [mul_inv_rev, inv_inv, (show x + unitStep n μ + unitStep n ν = x + unitStep n ν + unitStep n μ by abel)]; group
theorem plaquetteEnergy_gaugeTransform (g : TorusSite n → UnitQuaternion) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : plaquetteEnergy (gaugeTransform g U) x μ ν = plaquetteEnergy U x μ ν := by unfold plaquetteEnergy; rw [holonomy_gaugeTransform, re_unitQuaternion_conj]
theorem holonomy_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : holonomy (translate u U) x μ ν = holonomy U (x + u) μ ν := by unfold holonomy translate; have e1 : x + unitStep n μ + u = x + u + unitStep n μ := (by abel); rw [e1, (show x + unitStep n ν + u = x + u + unitStep n ν by abel)]
theorem curvature_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : curvature (translate u U) x μ ν = curvature U (x + u) μ ν := by unfold curvature; rw [holonomy_translate]
theorem plaquetteEnergy_translate (u : TorusSite n) (U : TorusField n) (x : TorusSite n) (μ ν : Fin 4) : plaquetteEnergy (translate u U) x μ ν = plaquetteEnergy U (x + u) μ ν := by unfold plaquetteEnergy; rw [holonomy_translate]
theorem continuous_curvature (x : TorusSite n) (μ ν : Fin 4) : Continuous fun U : TorusField n => curvature U x μ ν := ((show Continuous fun U : TorusField n => ((holonomy U x μ ν : UnitQuaternion) : ℍ[ℝ]) from continuous_subtype_val.comp (show Continuous fun U : TorusField n => holonomy U x μ ν by
      unfold holonomy
      fun_prop)).sub continuous_const).norm
theorem holonomy_trivialField (x : TorusSite n) (μ ν : Fin 4) : holonomy (trivialField n) x μ ν = 1 := by simp [holonomy, trivialField]
theorem expUnit_zero : expUnit 0 = 1 := YangMills.Construction.BlockAverages.expUnit_at_zero
theorem continuous_perturb {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) : Continuous fun t : Fin k → ℝ => perturb c X t U := continuous_pi fun x => continuous_pi fun i => Continuous.mul (continuous_expUnit.comp (by
  refine continuous_finsetSum _ fun l _ => ?_; split_ifs
  · exact (continuous_apply l).smul continuous_const
  · exact continuous_const)) continuous_const
theorem perturb_zero {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) : perturb c X (0 : Fin k → ℝ) U = U := by unfold perturb; funext x i; simp [expUnit_zero]
end YangMills.Construction.TorusFields  namespace YangMills.Construction.FieldMoves  section Calculus  variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem iteratedFDeriv_comp_affine_zero (L : E' →L[ℝ] E) {f : E → F} {p : E} {k : ℕ} (hf : ContDiffAt ℝ k f p) (v : Fin k → E') : iteratedFDeriv ℝ k (fun τ => f (p + L τ)) 0 v = iteratedFDeriv ℝ k f p fun i => L (v i) := by have hg : ContDiffAt ℝ k (fun z => f (p + z)) (L 0) := (by exact (show ContDiffAt ℝ k f (p + L 0) by simpa using hf).comp (L 0) (contDiffAt_const.add contDiffAt_id : ContDiffAt ℝ k (fun z : E => p + z) (L 0))); exact show iteratedFDeriv ℝ k ((fun z => f (p + z)) ∘ L) 0 v = _ by rw [(IteratedDerivative.iteratedFDeriv_comp_linearAt L hg), iteratedFDeriv_comp_add_left' k p]; simp
end Calculus  open BondMoves
/-- Reindexing repeated bonds adds all the parameters assigned to each index. -/ noncomputable def pullParamsCLM {i : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (p : Fin i → κ) : (Fin i → ℝ) →L[ℝ] (κ → ℝ) := directions p (fun _ => (1 : ℝ))
theorem pullParamsCLM_single {i : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (p : Fin i → κ) (s : Fin i) : pullParamsCLM p (Pi.single s 1) = Pi.single (p s) 1 := directions_single p (fun _ => (1 : ℝ)) s
theorem abs_iteratedFDeriv_two_le_of_mixed_difference {U : (Fin 2 → ℝ) → ℝ} {h M e : ℝ} (hh : 0 < h) (hC : ∀ σ : Fin 2 → ℝ, (∀ i, 0 ≤ σ i ∧ σ i ≤ h) → ContDiffAt ℝ 3 U σ) (h3 : ∀ σ : Fin 2 → ℝ, (∀ i, 0 ≤ σ i ∧ σ i ≤ h) → ∀ ι : Fin 3 → Fin 2, |iteratedFDeriv ℝ 3 U σ fun l => Pi.single (ι l) 1| ≤ M) (hd : |U ![h, h] - U ![h, 0] - U ![0, h] + U 0| ≤ e) : |iteratedFDeriv ℝ 2 U 0 fun l => Pi.single l 1| ≤ e / h ^ 2 + 2 * M * h := by
  let u : Fin 2 → ℝ := Pi.single 1 1; let v : Fin 2 → ℝ := Pi.single 0 1
  have pt (s t : ℝ) : s • u + t • v = ![t, s] := funext fun i => by fin_cases i <;> simp [u, v]
  have sq (s t : ℝ) (a : 0 ≤ s) (b : s ≤ h) (c : 0 ≤ t) (d : t ≤ h) (i) : 0 ≤ (s • u + t • v) i ∧ (s • u + t • v) i ≤ h := by rw [pt]; fin_cases i <;> simp [a, b, c, d]
  rw [iteratedFDeriv_two_apply]; refine YangMills.Construction.Calculus.abs_mixed_fderiv_le_of_mixed_difference (G := U) (u := u) (v := v) (M := M) (e := e) hh (fun s t a b c d => hC _ (sq s t a b c d)) (by intro s t a b c d; have H := h3 _ (sq s t a b c d) ![1,0,1]; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply] at H; exact H) ?_ ?_
  · intro s t a b c d; have H := h3 _ (sq s t a b c d) ![0,0,1]; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply] at H; exact H
  · have e2 := pt h 0; have e3 := pt 0 h; simp only [zero_smul, add_zero, zero_add] at e2 e3; rw [pt, e2, e3, sub_right_comm]; exact hd
theorem abs_iteratedFDeriv_one_le_of_difference {U : (Fin 2 → ℝ) → ℝ} {h M e : ℝ} (hh : 0 < h) (hC : ∀ s : ℝ, 0 ≤ s → s ≤ h → ContDiffAt ℝ 2 U ![s, 0]) (h2 : ∀ s : ℝ, 0 ≤ s → s ≤ h → |iteratedFDeriv ℝ 2 U ![s, 0] fun _ => Pi.single 0 1| ≤ M) (hd : |U ![h, 0] - U 0| ≤ e) : |iteratedFDeriv ℝ 1 U 0 fun _ => Pi.single 0 1| ≤ e / h + M * h := by
  set u : Fin 2 → ℝ := Pi.single 0 1 with hu
  have pt (s : ℝ) : s • u = ![s, 0] := funext fun i => by fin_cases i <;> simp [hu]
  rw [iteratedFDeriv_one_apply]; have hsub := Calculus.abs_fderiv_sub_slope_le (G := U) (x := 0) (u := u) (M := M) hh (fun s hs => by rw [zero_add, pt]; exact hC s hs.1 hs.2) (fun s hs => by rw [zero_add, pt]; simpa only [iteratedFDeriv_two_apply, hu] using h2 s hs.1 hs.2); rw [zero_add, pt] at hsub; exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hsub)).trans (add_le_add (by rw [abs_div, abs_of_pos hh]; exact div_le_div_of_nonneg_right hd hh.le) le_rfl)
end YangMills.Construction.FieldMoves  end  noncomputable section  open scoped Quaternion  namespace YangMills.Construction.QuaternionLog  open BlockAverages
def imPartLinear : ℍ[ℝ] →ₗ[ℝ] imaginaryQuaternions where
  toFun q := ⟨q.im, Quaternion.re_im q⟩
  map_add' a b := Subtype.ext (Quaternion.im_add a b)
  map_smul' c a := Subtype.ext (Quaternion.im_smul a c)
def imPartL : ℍ[ℝ] →L[ℝ] imaginaryQuaternions := LinearMap.toContinuousLinearMap imPartLinear
theorem coe_imPartL (q : ℍ[ℝ]) : ((imPartL q : imaginaryQuaternions) : ℍ[ℝ]) = q.im := rfl
def logNearOne : ℍ[ℝ] → imaginaryQuaternions := fun q => imPartL (qlog q)
theorem logNearOne_one : logNearOne 1 = 0 := by rw [logNearOne, qlog_one, map_zero]
theorem contDiffAt_logNearOne : ContDiffAt ℝ 3 logNearOne 1 := imPartL.contDiff.contDiffAt.comp 1 contDiffAt_qlog_one
theorem exp_logNearOne : ∀ᶠ q in nhds (1 : ℍ[ℝ]), ‖q‖ = 1 → NormedSpace.exp ((logNearOne q : imaginaryQuaternions) : ℍ[ℝ]) = q := by
  filter_upwards [Metric.ball_mem_nhds (1 : ℍ[ℝ]) qlogRadii_spec.right_pos] with q hq hunit; have hnear : ‖q - 1‖ < rightRadius := (by simpa [Metric.mem_ball, dist_eq_norm] using hq); have hre := re_qlog hunit hnear
  suffices him : ((imPartL (qlog q) : imaginaryQuaternions) : ℍ[ℝ]) = qlog q by rw [logNearOne, him, qlogRadii_spec.exp_qlog q hnear]
  rw [coe_imPartL]
  ext <;> simp [hre]
end YangMills.Construction.QuaternionLog  end  namespace YangMills.Construction.FreeBondCharts
-- Both the field and its gauge-fixed chart move by a left translation on each free bond.
-- A coordinate change contributes a Hessian term on every pair of bonds,
-- and a first derivative term only on the diagonal.
end YangMills.Construction.FreeBondCharts  noncomputable section  namespace YangMills.Construction.FreeBondMoves  open scoped Quaternion  open TorusFields QuaternionLogarithm ColdStepAtMirrorFrames  open BlockAverages (imaginaryQuaternions)  variable {m : ℕ}
theorem toImaginary_add (v w : ImaginaryCoord) : toImaginary (v + w) = toImaginary v + toImaginary w := bondImaginaryIsometry.map_add v w
theorem toImaginary_smul (c : ℝ) (v : ImaginaryCoord) : toImaginary (c • v) = c • toImaginary v := bondImaginaryIsometry.map_smul c v
-- Mixed
end YangMills.Construction.FreeBondMoves  namespace YangMills.Construction.TorusPaths  open scoped Quaternion  section  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.QuaternionLogarithm YangMills.Construction.ColdStepAtMirrorFrames  variable {n k : ℕ}
abbrev BondWord (n : ℕ) : Type := List (TorusBond n × Bool)
def orientedValue (s : Bool) (g : UnitQuaternion) : UnitQuaternion := if s then g else g⁻¹
def wordHolonomy (U : TorusField n) : BondWord n → UnitQuaternion
  | [] => 1
  | e :: r => orientedValue e.2 (U e.1.1 e.1.2) * wordHolonomy U r
open BondMoves QuaternionExponential
def orientedFactor (s : Bool) (g : UnitQuaternion) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := let L := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (g : ℍ[ℝ])
  if s then L else ChartCoordinates.starCLM.comp L
theorem norm_orientedFactor_le (s : Bool) (g : UnitQuaternion) : ‖orientedFactor s g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by cases s; · { change ‖star (q * (g : ℍ[ℝ]))‖ ≤ _; rw [norm_star, norm_mul, norm_unitQuaternion, mul_one, one_mul] }; · { change ‖q * (g : ℍ[ℝ])‖ ≤ _; rw [norm_mul, norm_unitQuaternion, mul_one, one_mul] }
def letterValue (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (e : TorusBond n × Bool) (t : Fin k → ℝ) : ℍ[ℝ] := orientedFactor e.2 (U e.1.1 e.1.2) (NormedSpace.exp ((bondMoveLinear c X e.1 t : imaginaryQuaternions) : ℍ[ℝ]))
theorem letterValue_eq (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (e : TorusBond n × Bool) (t : Fin k → ℝ) : letterValue c X U e t = ((orientedValue e.2 (perturb c X t U e.1.1 e.1.2) : UnitQuaternion) : ℍ[ℝ]) := by rw [perturb_eq_expUnit_mul]; unfold letterValue orientedFactor orientedValue; cases e.2 <;> rfl
theorem contDiff_letterValue (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (e : TorusBond n × Bool) : ContDiff ℝ ⊤ (letterValue c X U e) := (orientedFactor e.2 (U e.1.1 e.1.2)).contDiff.comp (contDiff_exp_imaginary.comp (bondMoveLinear c X e.1).contDiff)
def letterDerivBound : ℝ := ((iteratedDerivBounded_holds 3).choose * 3) ^ 3
theorem one_le_letterDerivBound : 1 ≤ letterDerivBound := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (iteratedDerivBounded_holds 3).choose_spec.1 (by norm_num))
theorem norm_iteratedFDeriv_letterValue_le (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (hk : k ≤ 3) (U : TorusField n) (e : TorusBond n × Bool) {j : ℕ} (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j (letterValue c X U e) 0‖ ≤ letterDerivBound := by let C := (iteratedDerivBounded_holds 3).choose; have hc : 1 ≤ C := (iteratedDerivBounded_holds 3).choose_spec.1; have h : ‖bondMoveLinear c X e.1‖ ≤ k := (norm_bondMoveLinear_le c X e.1).trans (by simp [show ∀ i, ‖X i‖ = 1 from hX]); refine (norm_iteratedFDeriv_moved_le _ (norm_orientedFactor_le e.2 (U e.1.1 e.1.2)) (bondMoveLinear c X e.1) 0 ((iteratedDerivBounded_holds 3).choose_spec.2 j hj _)).trans ?_; rw [← mul_pow]; exact (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hc) (norm_nonneg (bondMoveLinear c X e.1))) (mul_le_mul_of_nonneg_left (h.trans (show (k : ℝ) ≤ 3 by exact_mod_cast hk)) (zero_le_one.trans hc)) j).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc (show (1 : ℝ) ≤ 3 by norm_num)) hj)
def perturbedHolonomy (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (w : BondWord n) (t : Fin k → ℝ) : ℍ[ℝ] := ((wordHolonomy (perturb c X t U) w : UnitQuaternion) : ℍ[ℝ])
theorem perturbedHolonomy_cons (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (e : TorusBond n × Bool) (w : BondWord n) : perturbedHolonomy c X U (e :: w) = fun t => letterValue c X U e t * perturbedHolonomy c X U w t := funext fun t => by exact (@letterValue_eq _ k c X U e t).symm ▸ (by rfl)
theorem contDiff_perturbedHolonomy (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (U : TorusField n) (w : BondWord n) : ContDiff ℝ ⊤ (perturbedHolonomy c X U w) := by
  induction w with
  | nil => exact contDiff_const
  | cons e r ih => rw [perturbedHolonomy_cons]; exact (contDiff_letterValue c X U e).mul ih
theorem norm_iteratedFDeriv_perturbedHolonomy_le (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (hX : AreUnitVectors X) (hk : k ≤ 3) (U : TorusField n) (w : BondWord n) {j : ℕ} (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j (perturbedHolonomy c X U w) 0‖ ≤ (8 * letterDerivBound) ^ w.length := by
  have hA : 0 ≤ letterDerivBound := zero_le_one.trans one_le_letterDerivBound
  induction w generalizing j with
  | nil => change ‖iteratedFDeriv ℝ j (fun _ : Fin k → ℝ => (1 : ℍ[ℝ])) 0‖ ≤ _; cases j <;> simp [iteratedFDeriv_succ_const]
  | cons e r ih =>
    rw [perturbedHolonomy_cons]
    have h := _root_.YangMills.Construction.FiniteProductEstimates.iteratedFDeriv_mul_le_pow_add (contDiff_letterValue c X U e) (contDiff_perturbedHolonomy c X U r) 0 (n := j) (by exact_mod_cast le_top) (p := 1) (q := 1) (F := letterDerivBound) (G := (8 * letterDerivBound) ^ r.length) (fun i hi => by simpa using norm_iteratedFDeriv_letterValue_le c X hX hk U e (j := i) (hi.trans hj)) (fun i hi => by simpa using ih (j := i) (hi.trans hj))
    rw [one_add_one_eq_two] at h; refine h.trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj).trans_eq (by norm_num)) (by positivity)
theorem _root_.YangMills.Construction.TorusContours.wordHolonomy_congr {m : ℕ} {W W' : TorusField m} (l : BondWord m) (h : ∀ e ∈ l, W e.1.1 e.1.2 = W' e.1.1 e.1.2) : wordHolonomy W l = wordHolonomy W' l := by
  induction l with
  | nil => rfl
  | cons e r ih => obtain ⟨he, hr⟩ := List.forall_mem_cons.mp h; exact congrArg₂ (· * ·) (congrArg (orientedValue e.2) he) (ih hr)
theorem wordHolonomy_perturb_update (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (t : Fin k → ℝ) (U : TorusField n) (w : BondWord n) (i₀ : Fin k) (s : ℝ) (hw : ∀ e ∈ w, c i₀ ≠ e.1) : wordHolonomy (perturb c X (Function.update t i₀ s) U) w = wordHolonomy (perturb c X t U) w := by refine TorusContours.wordHolonomy_congr w fun e he => ?_; unfold TorusFields.perturb; apply congrArg (fun z => BlockAverages.expUnit z * U e.1.1 e.1.2); refine Finset.sum_congr rfl fun i _ => ?_; by_cases hi : i = i₀; · { subst i; rw [if_neg (hw e he), if_neg (hw e he)] }; · { rw [Function.update_of_ne hi] }
end  open YangMills.Construction.BlockAverages YangMills.Construction.TorusFields YangMills.Construction.QuaternionLogarithm  variable {m k : ℕ} {ι : Type}
def wordAverage (κ : ℝ) (I : Finset ι) (ws : ι → BondWord m) (W : TorusField m) : ℍ[ℝ] := κ • ∑ e ∈ I, ((wordHolonomy W (ws e) : UnitQuaternion) : ℍ[ℝ])
def alignmentDefect (v : UnitQuaternion) (q : ℍ[ℝ]) : ℝ := ‖q‖ - (q * ((v⁻¹ : UnitQuaternion) : ℍ[ℝ])).re
end YangMills.Construction.TorusPaths  open scoped Quaternion  namespace YangMills.Construction.ResponseInTheExpansion  open TorusFields  variable {n : ℕ}
theorem mixedDeriv_sum {k : ℕ} {ι : Type} (s : Finset ι) (w : ι → ℝ) (F : ι → TorusField n → ℝ) (W : TorusField n) (c : Fin k → TorusBond n) (X : Fin k → BlockAverages.imaginaryQuaternions) (hF : ∀ i ∈ s, ContDiff ℝ ⊤ fun σ : Fin k → ℝ => F i (perturb c X σ W)) : mixedDeriv (fun W' => ∑ i ∈ s, w i * F i W') W c X = ∑ i ∈ s, w i * mixedDeriv (F i) W c X := by unfold mixedDeriv; have hs (i) (hi : i ∈ s) : ContDiffAt ℝ k (fun σ => w i * F i (perturb c X σ W)) 0 := (((contDiff_const (c := w i)).mul (hF i hi)).of_le le_top).contDiffAt; rw [iteratedFDeriv_fun_sum_apply hs, ContinuousMultilinearMap.sum_apply]; refine Finset.sum_congr rfl fun i hi => ?_; have hf : ContDiffAt ℝ k (fun σ => F i (perturb c X σ W)) 0 := ((hF i hi).of_le le_top).contDiffAt; exact congrArg (fun T => T (fun l => Pi.single l 1)) (iteratedFDeriv_const_smul_apply' (a := w i) hf)
end YangMills.Construction.ResponseInTheExpansion  namespace YangMills.Construction.LevelAction  open BlockAverages hiding unitStep  open TorusFields TorusPaths Classical  variable {n k : ℕ}
def plaquetteWord (p : TorusPlaquette n) : BondWord n := [((p.1, p.2.1), true), ((p.1 + unitStep n p.2.1, p.2.2), true), ((p.1 + unitStep n p.2.2, p.2.1), false), ((p.1, p.2.2), false)]
theorem holonomy_eq_wordHolonomy_plaquetteWord (W : TorusField n) (p : TorusPlaquette n) : holonomy W p.1 p.2.1 p.2.2 = wordHolonomy W (plaquetteWord p) := by simp [holonomy, wordHolonomy, plaquetteWord, orientedValue, mul_assoc]
abbrev realPartCLM := ChartCoordinates.reCLM
theorem norm_realPartCLM_le : ‖realPartCLM‖ ≤ 1 := by exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by change ‖q.re‖ ≤ 1 * ‖q‖; simpa [Quaternion.inner_def] using abs_real_inner_le_norm q (1 : ℍ[ℝ])
def perturbedPlaquetteEnergy (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) (p : TorusPlaquette n) (σ : Fin k → ℝ) : ℝ := plaquetteEnergy (perturb c Xs σ W) p.1 p.2.1 p.2.2
theorem perturbedPlaquetteEnergy_eq (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) (p : TorusPlaquette n) : perturbedPlaquetteEnergy c Xs W p = (fun σ => (-(realPartCLM ∘ perturbedHolonomy c Xs W (plaquetteWord p))) σ + 1) := funext fun σ => by change 1 - ((holonomy (perturb c Xs σ W) p.1 p.2.1 p.2.2 : UnitQuaternion) : ℍ[ℝ]).re = _; rw [holonomy_eq_wordHolonomy_plaquetteWord, sub_eq_add_neg]; exact add_comm _ _
theorem contDiff_perturbedPlaquetteEnergy (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) (p : TorusPlaquette n) : ContDiff ℝ ⊤ (perturbedPlaquetteEnergy c Xs W p) := by rw [perturbedPlaquetteEnergy_eq]; exact (realPartCLM.contDiff.comp (contDiff_perturbedHolonomy c Xs W _)).neg.add contDiff_const
def plaquetteEnergyMixedDeriv (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) (p : TorusPlaquette n) : ℝ := iteratedFDeriv ℝ k (perturbedPlaquetteEnergy c Xs W p) 0 fun l => Pi.single l 1
theorem abs_plaquetteEnergyMixedDeriv_le (hk1 : 1 ≤ k) (hk : k ≤ 3) (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (hX : AreUnitVectors Xs) (W : TorusField n) (p : TorusPlaquette n) : |plaquetteEnergyMixedDeriv c Xs W p| ≤ (8 * letterDerivBound) ^ 4 := by refine (CoordinateJetScaling.norm_apply_basis_le (iteratedFDeriv ℝ k (perturbedPlaquetteEnergy c Xs W p) 0)).trans ?_; rw [perturbedPlaquetteEnergy_eq, iteratedFDeriv_add_const_apply hk1, iteratedFDeriv_neg_apply, norm_neg]; exact (realPartCLM.norm_iteratedFDeriv_comp_left (contDiff_perturbedHolonomy c Xs W (plaquetteWord p)).contDiffAt (n := k) le_top).trans ((mul_le_of_le_one_left (norm_nonneg _) norm_realPartCLM_le).trans (norm_iteratedFDeriv_perturbedHolonomy_le c Xs hX hk W (plaquetteWord p) hk))
theorem plaquetteEnergyMixedDeriv_eq_zero (c : Fin k → TorusBond n) (Xs : Fin k → imaginaryQuaternions) (W : TorusField n) (p : TorusPlaquette n) (l₀ : Fin k) (hl : ∀ e ∈ plaquetteWord p, c l₀ ≠ e.1) : plaquetteEnergyMixedDeriv c Xs W p = 0 := by refine CoordinateJetScaling.fullJet_eq_zero_of_update (f := perturbedPlaquetteEnergy c Xs W p) l₀ fun σ => ?_; unfold perturbedPlaquetteEnergy plaquetteEnergy; rw [holonomy_eq_wordHolonomy_plaquetteWord, holonomy_eq_wordHolonomy_plaquetteWord, wordHolonomy_perturb_update c Xs σ W _ l₀ 0 hl]
theorem card_plaquettes_with_vertex_le [NeZero n] (y : TorusSite n) : (Finset.univ.filter fun p : TorusPlaquette n => y ∈ plaquetteVertices p.1 p.2.1 p.2.2).card ≤ 64 := by let f : Fin 4 × Fin 4 × Fin 4 → TorusPlaquette n := fun q => (![y,y - unitStep n q.1,y - unitStep n q.2.1,y - unitStep n q.1 - unitStep n q.2.1] q.2.2,q.1,q.2.1); refine (Finset.card_le_card_of_surjOn (s := Finset.univ) f ?_).trans_eq (by simp); rintro ⟨x,μ,ν⟩ hp; have hy : y ∈ plaquetteVertices x μ ν := (Finset.mem_filter.mp hp).2; simp only [plaquetteVertices,List.mem_cons,List.not_mem_nil,or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> [use (μ,ν,0); use (μ,ν,1); use (μ,ν,2); use (μ,ν,3)] <;> simp [f,add_assoc,sub_sub]
end YangMills.Construction.LevelAction  end  section  open scoped Quaternion  noncomputable section  namespace YangMills.Construction.GroupMeans  open YangMills.Construction.BlockAverages
alias unitQuat_coe_mul := _root_.YangMills.Construction.GaugeFixing.coe_mul_unitQuaternion
variable {E : Type} (I : Finset E)
theorem finset_card_pos_real (hI : I.Nonempty) : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
theorem average_const (hI : I.Nonempty) (c : ℝ) : average I (fun _ => c) = c := by rw [average, Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ (finset_card_pos_real I hI).ne']
theorem average_add (f g : E → ℝ) : average I (fun e => f e + g e) = average I f + average I g := by simp only [average, Finset.sum_add_distrib, mul_add]
theorem average_const_mul (c : ℝ) (f : E → ℝ) : average I (fun e => c * f e) = c * average I f := by simp only [average, ← Finset.mul_sum]; ring
theorem average_mono {f g : E → ℝ} (h : ∀ e ∈ I, f e ≤ g e) : average I f ≤ average I g := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
theorem quatAverage_add (f g : E → ℍ[ℝ]) : quatAverage I (fun e => f e + g e) = quatAverage I f + quatAverage I g := by simp only [quatAverage, Finset.sum_add_distrib, smul_add]
theorem quatAverage_mul_left (a : ℍ[ℝ]) (f : E → ℍ[ℝ]) : quatAverage I (fun e => a * f e) = a * quatAverage I f := by simp only [quatAverage, ← Finset.mul_sum, mul_smul_comm]
theorem quatAverage_mul_right (a : ℍ[ℝ]) (f : E → ℍ[ℝ]) : quatAverage I (fun e => f e * a) = quatAverage I f * a := by simp only [quatAverage, ← Finset.sum_mul, smul_mul_assoc]
theorem quatAverage_const (hI : I.Nonempty) (c : ℍ[ℝ]) : quatAverage I (fun _ => c) = c := by rw [quatAverage, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, one_div, inv_smul_smul₀ (finset_card_pos_real I hI).ne']
theorem quatAverage_sub_const (hI : I.Nonempty) (f : E → ℍ[ℝ]) (c : ℍ[ℝ]) : quatAverage I (fun e => f e - c) = quatAverage I f - c := by simp only [sub_eq_add_neg, quatAverage_add, quatAverage_const I hI]
theorem norm_quatAverage_le (_hI : I.Nonempty) (f : E → ℍ[ℝ]) : ‖quatAverage I f‖ ≤ average I fun e => ‖f e‖ := by rw [quatAverage, average, norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
theorem re_quatAverage (f : E → ℍ[ℝ]) : (quatAverage I f).re = average I fun e => (f e).re := by simp only [quatAverage, average, Quaternion.re_smul, smul_eq_mul, BlockAverages.CoordinateStep.re_finset_sum]
theorem average_sq_dist (hI : I.Nonempty) (g : E → UnitQuaternion) (T : UnitQuaternion) : average I (fun e => ‖(g e : ℍ[ℝ]) - T‖ ^ 2) = 2 - 2 * ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ])).re := by simp only [(fun e => show ‖(g e : ℍ[ℝ]) - T‖ ^ 2 = 2 + (-2) * ((g e : ℍ[ℝ]) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ])).re by rw [← GaugeFixing.norm_mul_inv_sub_one, GaugeFixing.norm_coe_sub_one_sq, unitQuat_coe_mul]; ring)]; rw [average_add, average_const I hI, average_const_mul, ← re_quatAverage, quatAverage_mul_right]; ring
theorem variance_eq (hI : I.Nonempty) (g : E → UnitQuaternion) : variance I g = 2 - 2 * ‖quatAverage I fun e => (g e : ℍ[ℝ])‖ := by rw [variance, average_sq_dist I hI, meanDirection, ChartFits.re_mul_unit_inv, mul_inv_cancel]; simp
theorem norm_quatAverage_unit_le_one (hI : I.Nonempty) (g : E → UnitQuaternion) : ‖quatAverage I fun e => (g e : ℍ[ℝ])‖ ≤ 1 := by exact (norm_quatAverage_le I hI _).trans (by simp only [BlockAverages.norm_coe_unitQuaternion, average_const I hI, le_refl])
theorem norm_quatAverage_sub_meanDirection (hI : I.Nonempty) (g : E → UnitQuaternion) : ‖(quatAverage I fun e => (g e : ℍ[ℝ])) - meanDirection I g‖ = variance I g / 2 := by rw [norm_sub_rev, meanDirection, ChartFits.norm_polarUnit_sub, abs_of_nonneg (sub_nonneg.mpr (norm_quatAverage_unit_le_one I hI g)), variance_eq I hI]; ring
def deviation (g : E → UnitQuaternion) (e : E) : ℝ := ‖(g e : ℍ[ℝ]) - meanDirection I g‖
theorem norm_pointwiseProd_sub_le (l : List (E → UnitQuaternion)) (e : E) : ‖((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ]) - (prodMeanDirections I l : UnitQuaternion)‖ ≤ (l.map fun g => deviation I g e).sum := by
  induction l with
  | nil => simp [pointwiseProd, prodMeanDirections]
  | cons g r ih => simpa only [pointwiseProd, prodMeanDirections, List.map_cons, List.prod_cons, List.sum_cons, deviation] using (ChartOverTop.coe_mul_sub_mul_le (g e) (meanDirection I g) (pointwiseProd r e) (prodMeanDirections I r)).trans (add_le_add le_rfl ih)
theorem average_deviation_cross_le (g : E → UnitQuaternion) (l : List (E → UnitQuaternion)) : average I (fun e => deviation I g e * (l.map fun g' => deviation I g' e).sum) ≤ ((l.length : ℝ) * variance I g + (l.map (variance I)).sum) / 2 := by
  induction l with
  | nil => simp [average]
  | cons g' r ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; simp only [mul_add, average_add]; have cross : average I (fun e => deviation I g e * deviation I g' e) ≤ average I (fun e => (1 / 2 : ℝ) * (deviation I g e ^ 2 + deviation I g' e ^ 2)) := average_mono I fun e _ => by nlinarith [sq_nonneg (deviation I g e - deviation I g' e)]
    rw [average_const_mul, average_add] at cross; change _ ≤ (1 / 2 : ℝ) * (variance I g + variance I g') at cross; push_cast; linarith
theorem norm_quatAverage_pointwiseProd_sub_le (hI : I.Nonempty) (l : List (E → UnitQuaternion)) : ‖quatAverage I (fun e => ((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ])) - (prodMeanDirections I l : UnitQuaternion)‖ ≤ (l.length / 2 : ℝ) * (l.map (variance I)).sum := by
  induction l with
  | nil => simp [pointwiseProd, prodMeanDirections, quatAverage_const I hI]
  | cons g r ih =>
    set u := meanDirection I g with hu; set B := prodMeanDirections I r with hBdef; set m := variance I g with hm; set Ms := (r.map (variance I)).sum with hMs
    simp only [(fun e => show ((pointwiseProd (g :: r) e : UnitQuaternion) : ℍ[ℝ]) = ((g e : ℍ[ℝ]) - u) * (((pointwiseProd r e : UnitQuaternion) : ℍ[ℝ]) - B) + (((g e : ℍ[ℝ]) - u) * B + (u : ℍ[ℝ]) * (pointwiseProd r e : ℍ[ℝ])) by rw [show pointwiseProd (g :: r) e = g e * pointwiseProd r e by simp [pointwiseProd], unitQuat_coe_mul,mul_sub,← add_assoc,sub_add_cancel,sub_mul,sub_add_cancel])]
    rw [(show prodMeanDirections I (g :: r) = u * B by simp [prodMeanDirections, hu, hBdef]), unitQuat_coe_mul, quatAverage_add, quatAverage_add, quatAverage_mul_right, quatAverage_mul_left, quatAverage_sub_const I hI, ← add_assoc, add_sub_assoc, ← mul_sub]; refine (norm_add_le _ _).trans ?_; rw [GaugeFixing.norm_coe_mul]; refine (add_le_add (norm_add_le _ _) ih).trans ?_
    have hc : ‖quatAverage I (fun e => ((g e : ℍ[ℝ]) - u) * (((pointwiseProd r e : UnitQuaternion) : ℍ[ℝ]) - B))‖ ≤ ((r.length : ℝ) * m + Ms) / 2 := (by refine (norm_quatAverage_le I hI _).trans (le_trans (average_mono I fun e _ => ?_) (average_deviation_cross_le I g r)); rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_pointwiseProd_sub_le I r e) (norm_nonneg _)); rw [(show ‖((quatAverage I fun e => (g e : ℍ[ℝ])) - u) * (B : ℍ[ℝ])‖ = m / 2 by rw [GaugeFixing.norm_mul_coe, hu, norm_quatAverage_sub_meanDirection I hI, hm])]; simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [Nat.cast_add, Nat.cast_one, ← hm, ← hMs]; linarith only [hc]
theorem norm_prodMeanDirections_sub_one_le (hI : I.Nonempty) (l : List (E → UnitQuaternion)) : ‖((prodMeanDirections I l : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ average I (fun e => ‖((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ]) - 1‖) + (l.length / 2 : ℝ) * (l.map (variance I)).sum := by refine (norm_sub_le_norm_sub_add_norm_sub _ (quatAverage I (fun e => ((pointwiseProd l e : UnitQuaternion) : ℍ[ℝ]))) _).trans ?_; rw [norm_sub_rev ((prodMeanDirections I l : UnitQuaternion) : ℍ[ℝ]), add_comm]; exact add_le_add (by rw [← quatAverage_sub_const I hI]; exact norm_quatAverage_le I hI _) (norm_quatAverage_pointwiseProd_sub_le I hI l)
theorem variance_le_average_sq_dist (hI : I.Nonempty) (g : E → UnitQuaternion) (T : UnitQuaternion) : variance I g ≤ average I fun e => ‖(g e : ℍ[ℝ]) - T‖ ^ 2 := by rw [variance_eq I hI, average_sq_dist I hI]; have h := quaternion_re_le_norm ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((T⁻¹ : UnitQuaternion) : ℍ[ℝ])); rw [GaugeFixing.norm_mul_coe] at h; linarith
theorem quatAverage_inv_eq_star (g : E → UnitQuaternion) : quatAverage I (fun e => (((g e)⁻¹ : UnitQuaternion) : ℍ[ℝ])) = star (quatAverage I fun e => (g e : ℍ[ℝ])) := by simp only [Quaternion.star_smul, star_sum, quatAverage, BlockAverages.coe_unitQuaternion_inv]
theorem meanDirection_variance_inv (hI : I.Nonempty) (g : E → UnitQuaternion) : meanDirection I (fun e => (g e)⁻¹) = (meanDirection I g)⁻¹ ∧ variance I (fun e => (g e)⁻¹) = variance I g := by constructor; · { simp only [quatAverage_inv_eq_star I, polarUnit_star, meanDirection] }; · { rw [variance_eq I hI, variance_eq I hI, quatAverage_inv_eq_star I, norm_star] }
theorem norm_sub_meanDirection_le (hI : I.Nonempty) (g : E → UnitQuaternion) (V : UnitQuaternion) : ‖(V : ℍ[ℝ]) - meanDirection I g‖ ≤ 2 * Real.sqrt (‖quatAverage I fun e => (g e : ℍ[ℝ])‖ - ((quatAverage I fun e => (g e : ℍ[ℝ])) * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re) + 2 * variance I g := by
  set M := quatAverage I fun e => (g e : ℍ[ℝ]) with hM; set u := meanDirection I g with hu; set r := ‖M‖ with hr; have hr1 : r ≤ 1 := norm_quatAverage_unit_le_one I hI g; have hfit : r - (M * ((V⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = r * (‖(V : ℍ[ℝ]) - u‖ ^ 2 / 2) := (by rw [norm_sub_rev, ← GaugeFixing.norm_mul_inv_sub_one, GaugeFixing.norm_coe_sub_one_sq, ChartFits.re_mul_unit_inv]; change r - r * ((u * V⁻¹ : UnitQuaternion) : ℍ[ℝ]).re = _; ring); rw [hfit]; have hs : variance I g = 2 - 2 * r := variance_eq I hI g; have hd : ‖(V : ℍ[ℝ]) - u‖ ≤ 2 := (by simpa only [norm_coe_unitQuaternion, one_add_one_eq_two] using norm_sub_le (V : ℍ[ℝ]) (u : ℍ[ℝ])); set d := ‖(V : ℍ[ℝ]) - u‖; rw [hs]; by_cases hh : 1 / 2 ≤ r
  · suffices d ≤ 2 * Real.sqrt (r * (d ^ 2 / 2)) by linarith
    · have h4 : (d / 2) ^ 2 ≤ r * (d ^ 2 / 2) := (by nlinarith [sq_nonneg d]); linarith [Real.le_sqrt_of_sq_le h4]
  · rw [not_le] at hh; nlinarith [Real.sqrt_nonneg (r * (d ^ 2 / 2))]
end YangMills.Construction.GroupMeans  end  namespace YangMills.Construction.TurnedMeans  open YangMills.Construction.BlockAverages (UnitQuaternion)  open YangMills.Construction.GroupMeans (meanDirection quatAverage average variance)  variable {E : Type} (I : Finset E)  open GroupMeans
-- Center at the retained mean, so the retained terms cancel from the full sum.
end YangMills.Construction.TurnedMeans  namespace YangMills.Construction.FlatPairing  open LatticeFractionalIntegration FiniteDifferences  section Triangles
noncomputable abbrev PointTriple : Type := Lattice4 × Lattice4 × Lattice4
noncomputable def tripleNorm (κ : ℝ) (t : PointTriple) : ℝ := κ * ((supNorm t.1 : ℝ) + supNorm t.2.1 + supNorm t.2.2)
variable {κ ρ B : ℝ} {D : Set Lattice4} {P0 : Lattice4 × Lattice4 → ℝ} {P1 : Lattice4 × Lattice4 → ℍ[ℝ]}
theorem scaledPairNorm_nonneg (hκ : 0 ≤ κ) (a : Lattice4 × Lattice4) : 0 ≤ scaledPairNorm κ a := by unfold scaledPairNorm; positivity
theorem tripleNorm_nonneg (hκ : 0 ≤ κ) (a : PointTriple) : 0 ≤ tripleNorm κ a := by unfold tripleNorm; positivity
theorem finiteDiffBound_edges (hκ : 0 ≤ κ) {W : Type} [NormedAddCommGroup W] {Bf : ℝ} {f : Lattice4 × Lattice4 → W} (hB : 0 ≤ Bf) (h : FiniteDiffBound (scaledPairNorm κ) 3 (D ×ˢ D) Bf f) : FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf (fun t => f (t.1, t.2.1)) ∧ FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf (fun t => f (t.2.1, t.2.2)) ∧ FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf (fun t => f (t.2.2, t.1)) := by
  have project (p : PointTriple →+ Lattice4 × Lattice4) (hp : ∀ t ∈ D ×ˢ D ×ˢ D, p t ∈ D ×ˢ D) (hn : ∀ t, scaledPairNorm κ (p t) ≤ tripleNorm κ t) : FiniteDiffBound (tripleNorm κ) 3 (D ×ˢ D ×ˢ D) Bf (fun t => f (p t)) := h.pullback (scaledPairNorm_nonneg hκ) p p (map_add p) hn hB hp; refine ⟨project (AddMonoidHom.mk' (fun t => (t.1, t.2.1)) (fun _ _ => rfl)) (fun _ h => ⟨h.1, h.2.1⟩) ?_, project (AddMonoidHom.mk' (fun t => (t.2.1, t.2.2)) (fun _ _ => rfl)) (fun _ h => ⟨h.2.1, h.2.2⟩) ?_, project (AddMonoidHom.mk' (fun t => (t.2.2, t.1)) (fun _ _ => rfl)) (fun _ h => ⟨h.2.2, h.1⟩) ?_⟩
  all_goals
    intro t; simp only [scaledPairNorm, tripleNorm, AddMonoidHom.mk'_apply]; refine mul_le_mul_of_nonneg_left ?_ hκ; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.1), (Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.2.1), (Nat.cast_nonneg _ : (0 : ℝ) ≤ supNorm t.2.2)]
end Triangles
-- Fan
-- Estimates
