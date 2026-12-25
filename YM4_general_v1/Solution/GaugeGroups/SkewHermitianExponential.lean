import Solution.GaugeGroups.Datum  set_option autoImplicit false
/-! The determinant-one subgroup as a gauge datum. -/  namespace YangMills.GaugeGroups  open Complex NormedSpace selfAdjoint Unitary  open scoped Matrix.Norms.L2Operator
/-- The argument is continuous on a finite spectrum, even when it contains −1. This gives the finite-dimensional version of Mathlib's expUnitary_argSelfAdjoint. -/ private theorem exp_arg_finite {A : Type} [CStarAlgebra A] (u : unitary A) (h : (spectrum ℂ (u : A)).Finite) : expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext; rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' _ _ (u : A) (hg := (h.image _).continuousOn _) (hf := h.continuousOn _)]
  conv_rhs => rw [← cfc_id' ℂ (u : A)]
  congr! 1 with y hy
  have hy₁ : ‖y‖ = 1 := spectrum.norm_eq_one_of_unitary u.property hy; simpa [← exp_eq_exp_ℂ, (Complex.ext (by simp [log_re, hy₁]) (by simp [log_im]) : I * y.arg = Complex.log y)] using Complex.exp_log (show y ≠ 0 by intro hy'; simp [hy'] at hy₁)
theorem unitary_connected (n : ℕ) : ConnectedSpace (Matrix.unitaryGroup (Fin n) ℂ) := Function.Surjective.connectedSpace (f := expUnitary (A := Matrix (Fin n) (Fin n) ℂ)) ( fun u => ⟨argSelfAdjoint u, exp_arg_finite u (Matrix.finite_spectrum u.val)⟩) continuous_expUnitary
end YangMills.GaugeGroups  namespace YangMills.GaugeGroups
def specialGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) := (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (Fin n) ℂ).subtype).ker
theorem specialGroup_properties {n : ℕ} (hn : 2 ≤ n) (hc : ConnectedSpace (Matrix.unitaryGroup (Fin n) ℂ)) : IsClosed (specialGroup n : Set (Matrix.unitaryGroup (Fin n) ℂ)) ∧ IsConnected (specialGroup n : Set (Matrix.unitaryGroup (Fin n) ℂ)) ∧ specialGroup n ≠ ⊥ := by
  let i : Fin n := ⟨0, by omega⟩; have hdet : Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.val.det) := continuous_subtypeVal.matrix_det; let d (U : Matrix.unitaryGroup (Fin n) ℂ) (k : Fin n) := if k = i then star U.val.det else 1; have hd : Continuous d := by refine continuous_pi fun k => ?_; open Classical in exact if h : k = i then (by simp only [d, ite_eq_left h]; exact hdet.star) else (by simp only [d, ite_eq_right h]; exact continuous_const)
  have hu (U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix.diagonal (d U) ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun k => by
    unfold d
    split
    · exact Unitary.star_mem (Matrix.det_of_mem_unitary U.property)
    · exact (unitary ℂ).one_mem)
  let r (U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix.unitaryGroup (Fin n) ℂ := ⟨Matrix.diagonal (d U) * U.val, Submonoid.mul_mem _ (hu U) U.property⟩; have hm (U : Matrix.unitaryGroup (Fin n) ℂ) : r U ∈ specialGroup n := (by change (Matrix.diagonal (d U) * U.val).det = 1; rw [Matrix.det_mul, Matrix.det_diagonal]; simpa [d, Finset.prod_ite_eq'] using (Matrix.det_of_mem_unitary U.property).1); have he : (specialGroup n : Set (Matrix.unitaryGroup (Fin n) ℂ)) = Set.range r := (by ext U; exact ⟨fun hU => ⟨U, Subtype.ext (by change U.val.det = 1 at hU; simp [r, d, hU])⟩, by rintro ⟨V, rfl⟩; exact hm V⟩); refine ⟨isClosed_eq hdet continuous_const, he ▸ isConnected_range (show Continuous r from (hd.matrix_diagonal.mul continuous_subtypeVal).subtype_mk _), fun h => ?_⟩; let j : Fin n := ⟨1, hn⟩; have hji : j ≠ i := (by intro e; exact Nat.one_ne_zero (congrArg Fin.val e)); have h1 := hm (-1); rw [h, Subgroup.mem_bot] at h1; have hj := congrArg (fun U : Matrix.unitaryGroup (Fin n) ℂ => U.val j j) h1; norm_num [r, Unitary.coe_neg, d, hji, Matrix.diagonal_mul] at hj
end YangMills.GaugeGroups  namespace YangMills.GaugeGroups
/-- The defining representation with the normalized trace. -/
noncomputable def specialUnitaryDatum (n : ℕ) (hn : 2 ≤ n) : GaugeDatum := let h := specialGroup_properties hn (unitary_connected n)
  { d := n, c := n, c_pos := by exact_mod_cast (show 0 < n by omega)
    G := specialGroup n, isClosed_G := h.1, isConnected_G := h.2.1, G_ne_bot := h.2.2 }
end YangMills.GaugeGroups  section  open scoped Topology  open Filter  noncomputable section  namespace YangMills.GaugeGroups  namespace ClosedSubmonoid  variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A]
theorem norm_exp_le [NormOneClass A] (a : A) : ‖NormedSpace.exp a‖ ≤ Real.exp ‖a‖ := by obtain ⟨h1, h2⟩ := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a, NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖a‖; rw [← Real.exp_eq_exp_ℝ] at h2; rw [← h1.tsum_eq]; refine tsum_of_norm_bounded h2 fun n => ?_; rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (norm_pow_le a n) (by positivity)
theorem norm_pow_sub_pow_le [NormOneClass A] {P Q : A} {M : ℝ} (hP : ‖P‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hM : 1 ≤ M) (n : ℕ) : ‖P ^ n - Q ^ n‖ ≤ n * M ^ n * ‖P - Q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hM0 : 0 ≤ M := zero_le_one.trans hM; have hQn : ‖Q ^ n‖ ≤ M ^ (n + 1) := ((norm_pow_le Q n).trans (pow_le_pow_left₀ (norm_nonneg Q) hQ n)).trans (pow_le_pow_right₀ hM n.le_succ); rw [(show P ^ (n + 1) - Q ^ (n + 1) = P * (P ^ n - Q ^ n) + (P - Q) * Q ^ n by rw [pow_succ' P, pow_succ' Q, mul_sub, sub_mul]; abel)]
    exact ((norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul hP ih (norm_nonneg _) hM0))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hQn (norm_nonneg _))))).trans_eq (by push_cast; ring)
theorem tendsto_mul_norm_exp_mul_exp_sub_exp (X Y : A) : Tendsto (fun n : ℕ => (n : ℝ) * ‖NormedSpace.exp ((n : ℝ)⁻¹ • X) * NormedSpace.exp ((n : ℝ)⁻¹ • Y) - NormedSpace.exp ((n : ℝ)⁻¹ • (X + Y))‖) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_mono_right (fun x hx => Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)) (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)
  have h3 := ((show HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y) - NormedSpace.exp (t • (X + Y))) 0 0 by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ))).fun_sub (hasDerivAt_exp_smul_const (𝕂 := ℝ) (X + Y) (0 : ℝ))
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, sub_self] at h; exact h).tendsto_slope_zero.comp hn).norm
  rw [norm_zero] at h3; refine h3.congr fun n => ?_; simp only [Function.comp_apply, zero_add, inv_inv, zero_smul, NormedSpace.exp_zero, mul_one, sub_self, sub_zero, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
theorem tendsto_exp_mul_exp_pow [NormOneClass A] (X Y : A) : Tendsto (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • X) * NormedSpace.exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  rw [← tendsto_sub_nhds_zero_iff]; have hlim := (tendsto_mul_norm_exp_mul_exp_sub_exp X Y).const_mul (Real.exp (‖X‖ + ‖Y‖)); rw [mul_zero] at hlim; refine squeeze_zero_norm' ?_ hlim; filter_upwards [eventually_ge_atTop 1] with n hn; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have ht0 : 0 ≤ (n : ℝ)⁻¹ := (by positivity); have hQ : NormedSpace.exp ((n : ℝ)⁻¹ • (X + Y)) ^ n = NormedSpace.exp (X + Y) := (by rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0, one_smul]); have hM : 1 ≤ Real.exp ((n : ℝ)⁻¹ * (‖X‖ + ‖Y‖)) := Real.one_le_exp (by positivity); have hnorm : ∀ Z : A, ‖(n : ℝ)⁻¹ • Z‖ = (n : ℝ)⁻¹ * ‖Z‖ := fun Z => by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  have key := norm_pow_sub_pow_le (show ‖NormedSpace.exp ((n : ℝ)⁻¹ • X) * NormedSpace.exp ((n : ℝ)⁻¹ • Y)‖ ≤ Real.exp ((n : ℝ)⁻¹ * (‖X‖ + ‖Y‖)) by
    refine (norm_mul_le _ _).trans ?_; rw [mul_add, Real.exp_add]
    exact mul_le_mul ((norm_exp_le _).trans (Real.exp_le_exp.mpr (hnorm X).le)) ((norm_exp_le _).trans (Real.exp_le_exp.mpr (hnorm Y).le)) (norm_nonneg _) (Real.exp_pos _).le) (show ‖NormedSpace.exp ((n : ℝ)⁻¹ • (X + Y))‖ ≤ Real.exp ((n : ℝ)⁻¹ * (‖X‖ + ‖Y‖)) by
    exact (norm_exp_le _).trans (Real.exp_le_exp.mpr (by rw [hnorm]; exact mul_le_mul_of_nonneg_left (norm_add_le X Y) ht0))) hM n
  rw [hQ, ← Real.exp_nat_mul, (show (n : ℝ) * ((n : ℝ)⁻¹ * (‖X‖ + ‖Y‖)) = ‖X‖ + ‖Y‖ by rw [← mul_assoc, mul_inv_cancel₀ hn0, one_mul])] at key; exact key.trans_eq (by ring)
def tangentSet (S : Set A) : Set A := {X | ∀ t : ℝ, NormedSpace.exp (t • X) ∈ S}
variable {S : Submonoid A}
theorem zero_mem_tangentSet : (0 : A) ∈ tangentSet (S : Set A) := fun t => by rw [smul_zero, NormedSpace.exp_zero]; exact S.one_mem
theorem smul_mem_tangentSet {X : A} (hX : X ∈ tangentSet (S : Set A)) (a : ℝ) : a • X ∈ tangentSet (S : Set A) := fun t => by rw [smul_smul]; exact hX (t * a)
theorem add_mem_tangentSet [NormOneClass A] (hS : IsClosed (S : Set A)) {X Y : A} (hX : X ∈ tangentSet (S : Set A)) (hY : Y ∈ tangentSet (S : Set A)) : X + Y ∈ tangentSet (S : Set A) := fun t => by rw [smul_add]; exact hS.mem_of_tendsto (tendsto_exp_mul_exp_pow (t • X) (t • Y)) (Eventually.of_forall fun n => by rw [smul_smul, smul_smul]; exact S.pow_mem (S.mul_mem (hX _) (hY _)) n)
theorem sub_mem_tangentSet [NormOneClass A] (hS : IsClosed (S : Set A)) {X Y : A} (hX : X ∈ tangentSet (S : Set A)) (hY : Y ∈ tangentSet (S : Set A)) : X - Y ∈ tangentSet (S : Set A) := by rw [sub_eq_add_neg, ← neg_one_smul ℝ Y]; exact add_mem_tangentSet hS hX (smul_mem_tangentSet hY _)
def tangentSubmodule [NormOneClass A] (hS : IsClosed (S : Set A)) : Submodule ℝ A where
  carrier := tangentSet (S : Set A)
  add_mem' := add_mem_tangentSet hS
  zero_mem' := zero_mem_tangentSet
  smul_mem' := fun a _ hX => smul_mem_tangentSet hX a
theorem isClosed_tangentSet {T : Set A} (hT : IsClosed T) : IsClosed (tangentSet T) := by rw [(show tangentSet T = ⋂ t : ℝ, (fun X : A => NormedSpace.exp (t • X)) ⁻¹' T by ext X; simp [tangentSet])]; exact isClosed_iInter fun t => hT.preimage (NormedSpace.exp_continuous.comp (continuous_const_smul t))
theorem exp_smul_mul_exp_smul_neg (X : A) (t : ℝ) : NormedSpace.exp (t • X) * NormedSpace.exp (t • -X) = 1 := by rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem exp_smul_neg_mul_exp_smul (X : A) (t : ℝ) : NormedSpace.exp (t • -X) * NormedSpace.exp (t • X) = 1 := by rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, NormedSpace.exp_zero]
theorem conj_mem_tangentSet {X Y : A} (hX : X ∈ tangentSet (S : Set A)) (hY : Y ∈ tangentSet (S : Set A)) (t : ℝ) : NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X) ∈ tangentSet (S : Set A) := fun s => by let u : Aˣ := ⟨NormedSpace.exp (t • X), NormedSpace.exp (t • -X), exp_smul_mul_exp_smul_neg X t, exp_smul_neg_mul_exp_smul X t⟩; rw [← smul_mul_assoc, ← mul_smul_comm, (show NormedSpace.exp (NormedSpace.exp (t • X) * (s • Y) * NormedSpace.exp (t • -X)) = NormedSpace.exp (t • X) * NormedSpace.exp (s • Y) * NormedSpace.exp (t • -X) from NormedSpace.exp_units_conj u (s • Y))]; exact S.mul_mem (S.mul_mem (hX t) (hY s)) (show NormedSpace.exp (t • -X) ∈ S by rw [smul_neg, ← neg_smul]; exact hX (-t))
theorem mul_sub_mul_mem_tangentSet [NormOneClass A] (hS : IsClosed (S : Set A)) {X Y : A} (hX : X ∈ tangentSet (S : Set A)) (hY : Y ∈ tangentSet (S : Set A)) : X * Y - Y * X ∈ tangentSet (S : Set A) := by
  exact (isClosed_tangentSet hS).mem_of_tendsto (show HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X)) (X * Y - Y * X) 0 by
    have h := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)).mul_const Y).fun_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)); simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one, mul_neg, ← sub_eq_add_neg] at h
    exact h).tendsto_slope_zero (Eventually.of_forall fun t => smul_mem_tangentSet (sub_mem_tangentSet hS (conj_mem_tangentSet hX hY _) (conj_mem_tangentSet hX hY _)) _)
variable [FiniteDimensional ℝ A]
theorem exists_forall_norm_lt_exp_mem_eq_zero (hS : IsClosed (S : Set A)) (hR : ∀ a ∈ S, ∀ b : A, a * b = 1 → b ∈ S) (V : Submodule ℝ A) (hV : ∀ w ∈ V, w ∈ tangentSet (S : Set A) → w = 0) : ∃ ε > 0, ∀ y ∈ V, ‖y‖ < ε → NormedSpace.exp y ∈ S → y = 0 := by
  by_contra hcon; push_neg at hcon; choose y hyV hyε hyS hy0 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity); have hpos : ∀ k, 0 < ‖y k‖ := fun k => norm_pos_iff.mpr (hy0 k); have hK : IsCompact (Metric.sphere (0 : A) 1 ∩ (V : Set A)) := (isCompact_sphere 0 1).inter_right V.closed_of_finiteDimensional; have huK : ∀ k, ‖y k‖⁻¹ • y k ∈ Metric.sphere (0 : A) 1 ∩ (V : Set A) := fun k => by exact ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne'], V.smul_mem _ (hyV k)⟩
  obtain ⟨w, ⟨hw1, hwV⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq huK; have hylim : Tendsto (fun k => ‖y (φ k)‖) atTop (𝓝 0) := squeeze_zero (fun k => norm_nonneg _) (fun k => (hyε (φ k)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hnonneg : ∀ t : ℝ, 0 ≤ t → NormedSpace.exp (t • w) ∈ S := fun t ht => by
    have hlow : Tendsto (fun k => t - ‖y (φ k)‖) atTop (𝓝 t) := by have h := (tendsto_const_nhds (x := t)).sub hylim; rwa [sub_zero] at h
    refine hS.mem_of_tendsto ((NormedSpace.exp_continuous.tendsto _).comp (show Tendsto (fun k => ((⌊t / ‖y (φ k)‖⌋₊ : ℕ) : ℝ) • y (φ k)) atTop (𝓝 (t • w)) by
      refine ((show Tendsto (fun k => ((⌊t / ‖y (φ k)‖⌋₊ : ℕ) : ℝ) * ‖y (φ k)‖) atTop (𝓝 t) by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => (by have h := (div_lt_iff₀ (hpos (φ k))).mp (Nat.lt_floor_add_one (t / ‖y (φ k)‖)); rw [add_mul, one_mul] at h; exact show t - ‖y (φ k)‖ ≤ ((⌊t / ‖y (φ k)‖⌋₊ : ℕ) : ℝ) * ‖y (φ k)‖ by linarith)) (fun k => ?_)
        · exact (le_div_iff₀ (hpos (φ k))).mp (Nat.floor_le (div_nonneg ht (hpos (φ k)).le))).smul hlim).congr fun k => ?_
      simp only [Function.comp_apply, smul_smul, mul_assoc, mul_inv_cancel₀ (hpos (φ k)).ne', mul_one])) (Eventually.of_forall fun k => ?_)
    exact show NormedSpace.exp (((⌊t / ‖y (φ k)‖⌋₊ : ℕ) : ℝ) • y (φ k)) ∈ S by rw [Nat.cast_smul_eq_nsmul ℝ, NormedSpace.exp_nsmul]; exact S.pow_mem (hyS (φ k)) _
  suffices hw : w ∈ tangentSet (S : Set A) by rw [(hV w hwV hw), mem_sphere_zero_iff_norm, norm_zero] at hw1; exact zero_ne_one hw1
  intro t; rcases le_or_gt 0 t with ht | ht
  · { exact hnonneg t ht }; · { exact hR _ (hnonneg (-t) (by linarith)) _ (by rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, NormedSpace.exp_zero]) }
theorem exists_nhds_one_forall_mem_eq_exp [NormOneClass A] (hS : IsClosed (S : Set A)) (hR : ∀ a ∈ S, ∀ b : A, a * b = 1 → b ∈ S) {U : Set A} (hU : U ∈ 𝓝 (0 : A)) : ∃ N ∈ 𝓝 (1 : A), ∀ a ∈ S, a ∈ N → ∃ x ∈ tangentSet (S : Set A), x ∈ U ∧ NormedSpace.exp x = a := by
  obtain ⟨V, hWV⟩ := Submodule.exists_isCompl (tangentSubmodule hS); obtain ⟨ε, hε, hsmall⟩ := exists_forall_norm_lt_exp_mem_eq_zero hS hR V (fun w hwV hwT => Submodule.disjoint_def.mp hWV.disjoint w hwT hwV); let p : A →L[ℝ] A := LinearMap.toContinuousLinearMap ((tangentSubmodule hS).projection V hWV); let r : A →L[ℝ] A := ContinuousLinearMap.id ℝ A - p; obtain ⟨hp0, hr0⟩ := (map_zero p : p 0 = 0), (map_zero r : r 0 = 0); have he1 : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (p 0) := (by rw [hp0]; exact hasStrictFDerivAt_exp_zero); have he2 : HasStrictFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) (r 0) := (by rw [hr0]; exact hasStrictFDerivAt_exp_zero); have hB : {z : A | p z ∈ U ∧ ‖r z‖ < ε} ∈ 𝓝 (0 : A) := by have h2 : ⇑r ⁻¹' Metric.ball 0 ε ∈ 𝓝 (0 : A) := r.continuous.continuousAt.preimage_mem_nhds (by rw [hr0]; exact Metric.ball_mem_nhds 0 hε); filter_upwards [(show ⇑p ⁻¹' U ∈ 𝓝 (0 : A) from p.continuous.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hU)), h2] with z hz1 hz2; exact ⟨hz1, mem_ball_zero_iff.mp hz2⟩
  refine ⟨(fun z => NormedSpace.exp (p z) * NormedSpace.exp (r z)) '' {z : A | p z ∈ U ∧ ‖r z‖ < ε},
    by rw [← (show Filter.map (fun z => NormedSpace.exp (p z) * NormedSpace.exp (r z)) (𝓝 0) =
        𝓝 (1 : A) by rw [(show HasStrictFDerivAt (fun z => NormedSpace.exp (p z) * NormedSpace.exp (r z))
            ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 by
          refine ((he1.comp 0 p.hasStrictFDerivAt).fun_mul' (he2.comp 0 r.hasStrictFDerivAt)).congr_fderiv ?_
          ext z; simp [hp0, hr0, r]).map_nhds_eq_of_equiv, hp0, hr0, NormedSpace.exp_zero, one_mul])]; exact Filter.image_mem_map hB, ?_⟩
  rintro a haS ⟨z, ⟨hzU, hzε⟩, rfl⟩; obtain ⟨hpW, hrV⟩ := (Submodule.projection_apply_mem hWV z : p z ∈ tangentSet (S : Set A)), (Submodule.sub_projection_mem hWV z : r z ∈ V); refine ⟨p z, hpW, hzU, ?_⟩; have hexpS : NormedSpace.exp (r z) ∈ S := by rw [← (show NormedSpace.exp ((-1 : ℝ) • p z) * (NormedSpace.exp (p z) * NormedSpace.exp (r z)) = NormedSpace.exp (r z) by rw [← mul_assoc, neg_one_smul, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, NormedSpace.exp_zero, one_mul])]; exact S.mul_mem (hpW (-1)) haS
  show NormedSpace.exp (p z) = NormedSpace.exp (p z) * NormedSpace.exp (r z)
  rw [hsmall (r z) hrV hzε hexpS, NormedSpace.exp_zero, mul_one]
end ClosedSubmonoid  namespace GaugeDatum  open scoped Matrix.Norms.Operator  variable (D : GaugeDatum)
private theorem d_pos : 0 < D.d := by obtain ⟨g,hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp D.G_ne_bot; by_contra! h; exact hg (Subtype.ext (Subtype.ext (by ext i j; exact absurd i.isLt (by omega))))
private def groupSubmonoid : Submonoid (Matrix (Fin D.d) (Fin D.d) ℂ) where
  carrier := {M | D.toMatrix.symm M ∈ D.groupSet}
  mul_mem' := by rintro a b ⟨g, hg⟩ ⟨h, hh⟩; exact ⟨g * h, congrArg₂ (· * ·) hg hh⟩
  one_mem' := ⟨1, rfl⟩
private theorem mem_groupSubmonoid_of_mul_eq_one : ∀ a ∈ D.groupSubmonoid, ∀ b, a * b = 1 → b ∈ D.groupSubmonoid := by
  rintro a ⟨g, hg⟩ b hab; refine ⟨g⁻¹, ?_⟩; have hinv : (((g⁻¹ : D.G) : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ) * a = 1 := by rw [← (show ((g : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ) = a from hg)]; exact congrArg (fun u : D.G => ((u : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ)) (inv_mul_cancel g)
  show (((g⁻¹ : D.G) : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ) = b
  exact Eq.trans (b := (((g⁻¹ : D.G) : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ) * (a * b)) (by rw [hab, mul_one]) (by rw [← mul_assoc, hinv, one_mul])
private theorem isClosed_groupSubmonoid : IsClosed (D.groupSubmonoid : Set (Matrix (Fin D.d) (Fin D.d) ℂ)) := by rw [(show (D.groupSubmonoid : Set (Matrix (Fin D.d) (Fin D.d) ℂ)) = Set.range (fun g : D.G => ((g : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ)) from rfl)]; exact (isCompact_range (continuous_subtype_val.comp continuous_subtype_val)).isClosed
theorem coe_lieAlgebra : (D.traceLieAlgebra : Set D.TraceMatrix) = D.oneParameterSet := by
  have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩
  let W : Submodule ℝ D.TraceMatrix := {
      carrier := D.oneParameterSet, add_mem' := fun hX hY => ClosedSubmonoid.add_mem_tangentSet D.isClosed_groupSubmonoid hX hY
      zero_mem' := ClosedSubmonoid.zero_mem_tangentSet (S := D.groupSubmonoid)
      smul_mem' := fun a _ hX => ClosedSubmonoid.smul_mem_tangentSet (S := D.groupSubmonoid) hX a }
  rw [(show D.traceLieAlgebra = W from Submodule.span_eq W)]; rfl
theorem mul_sub_mul_mem_lieAlgebra {X Y : D.TraceMatrix} (hX : X ∈ D.traceLieAlgebra) (hY : Y ∈ D.traceLieAlgebra) : X * Y - Y * X ∈ D.traceLieAlgebra := by have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩; rw [← SetLike.mem_coe, D.coe_lieAlgebra] at hX hY ⊢; exact ClosedSubmonoid.mul_sub_mul_mem_tangentSet D.isClosed_groupSubmonoid hX hY
theorem setOf_exists_exp_eq_mem_nhds_one {U : Set D.traceLieAlgebra} (hU : U ∈ 𝓝 (0 : D.traceLieAlgebra)) : {g : D.G | ∃ w ∈ U, D.exp (w : D.TraceMatrix) = D.toSpace g} ∈ 𝓝 (1 : D.G) := by have : Nonempty (Fin D.d) := ⟨⟨0, D.d_pos⟩⟩; obtain ⟨U1, hU1, hU1U⟩ := (mem_nhds_subtype _ _ _).mp hU; let ι : Matrix (Fin D.d) (Fin D.d) ℂ →ₗ[ℝ] D.TraceMatrix := LinearMap.id; have hιc : Continuous ι := LinearMap.continuous_of_finiteDimensional ι; have hU0 : ι ⁻¹' U1 ∈ 𝓝 (0 : Matrix (Fin D.d) (Fin D.d) ℂ) := hιc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU1); obtain ⟨N, hN, hNS⟩ := ClosedSubmonoid.exists_nhds_one_forall_mem_eq_exp D.isClosed_groupSubmonoid D.mem_groupSubmonoid_of_mul_eq_one hU0; filter_upwards [((show Continuous (fun g : D.G => ((g : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ)) from continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds (x := (1 : D.G)) hN)] with g hg; obtain ⟨x, hxT, hxU, hxg⟩ := hNS _ ⟨g, rfl⟩ hg; exact ⟨⟨D.toMatrix.symm x, (show D.toMatrix.symm x ∈ D.traceLieAlgebra by rw [← SetLike.mem_coe, D.coe_lieAlgebra]; exact hxT)⟩, hU1U hxU, hxg⟩
end GaugeDatum  end YangMills.GaugeGroups  end  end  section  open scoped Matrix  namespace YangMills.GaugeGroups  namespace SkewHermitian  open Complex  variable {n : Type*} [Fintype n] [DecidableEq n]
theorem eq_of_exp_mul_I_eq {a b : ℝ} (hab : |a - b| < 2 * Real.pi) (h : Complex.exp (a * I) = Complex.exp (b * I)) : a = b := by obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h; have him := congrArg Complex.im hk; simp at him; have h2 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := (by rw [show (k : ℝ) * (2 * Real.pi) = a - b by linarith]; exact hab); rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h2; have hk1 : |(k : ℝ)| < 1 := (by nlinarith [Real.pi_pos]); have hk0 : k = 0 := Int.abs_lt_one_iff.mp (show |k| < 1 by exact_mod_cast hk1); subst hk0; simpa using him
omit [Fintype n] [DecidableEq n] in
theorem isHermitian_neg_I_smul {w : Matrix n n ℂ} (hw : wᴴ = -w) : (-I • w).IsHermitian := by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hw]; simp
omit [Fintype n] [DecidableEq n] in
theorem I_smul_neg_I_smul (w : Matrix n n ℂ) : I • (-I • w) = w := by rw [smul_smul]; simp
theorem norm_toEuclideanCLM_neg_I_smul (w : Matrix n n ℂ) : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (-I • w)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) w‖ := by rw [map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul]
open scoped Matrix.Norms.Operator in
theorem conjTranspose_eq_neg_of_unitary_exp {X : Matrix n n ℂ} (h : ∀ t : ℝ, star (NormedSpace.exp (t • X)) * NormedSpace.exp (t • X) = 1) : Xᴴ = -X := by
  have hfg : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) = NormedSpace.exp (t • -X) := fun t => by
    rw [← (show (NormedSpace.exp (t • X))⁻¹ = NormedSpace.exp (t • Xᴴ) by
      apply Matrix.inv_eq_left_inv; rw [show t • Xᴴ = (t • X)ᴴ by rw [Matrix.conjTranspose_smul, star_trivial], Matrix.exp_conjTranspose]
      exact h t), (show (NormedSpace.exp (t • X))⁻¹ = NormedSpace.exp (t • -X) by rw [smul_neg, Matrix.exp_neg])]
  simpa using ((hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ (0 : ℝ)).unique ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hfg)))
theorem exp_I_smul_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) : NormedSpace.exp (I • A) = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary (Matrix.diagonal fun j => Complex.exp (hA.eigenvalues j * I)) := by
  have hinv : (hA.eigenvectorUnitary : Matrix n n ℂ)⁻¹ = star (hA.eigenvectorUnitary : Matrix n n ℂ) := Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2); have hunit : IsUnit (hA.eigenvectorUnitary : Matrix n n ℂ) := (Unitary.toUnits hA.eigenvectorUnitary).isUnit; have hconj : ∀ M : Matrix n n ℂ, Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary M = (hA.eigenvectorUnitary : Matrix n n ℂ) * M * (hA.eigenvectorUnitary : Matrix n n ℂ)⁻¹ := fun M => by rw [Unitary.conjStarAlgAut_apply, hinv]
  have hdiag : NormedSpace.exp (I • (RCLike.ofReal ∘ hA.eigenvalues : n → ℂ)) = fun j => Complex.exp (hA.eigenvalues j * I) := by rw [Pi.exp_def]; funext j; rw [← Complex.exp_eq_exp_ℂ]; simp [mul_comm]
  conv_lhs => rw [hA.spectral_theorem, hconj]
  rw [hconj, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_conj _ _ hunit, ← Matrix.diagonal_smul, Matrix.exp_diagonal, hdiag]
theorem abs_eigenvalues_le {A : Matrix n n ℂ} (hA : A.IsHermitian) (j : n) : |hA.eigenvalues j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ := by
  have hv : ‖hA.eigenvectorBasis j‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j; have hAv : Matrix.toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j) = hA.eigenvalues j • hA.eigenvectorBasis j := by apply WithLp.ofLp_injective; rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]; exact hA.mulVec_eigenvectorBasis j
  exact le_of_le_of_eq (b := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖hA.eigenvectorBasis j‖) (le_of_eq_of_le (b := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (hA.eigenvectorBasis j)‖) (Eq.trans (b := ‖hA.eigenvalues j • hA.eigenvectorBasis j‖) (by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]) (by rw [hAv])) (ContinuousLinearMap.le_opNorm _ _)) (by rw [hv, mul_one])
theorem commute_of_commute_exp_I_smul {A X : Matrix n n ℂ} (hA : A.IsHermitian) (hlt : ∀ j, |hA.eigenvalues j| < Real.pi) (hX : Commute X (NormedSpace.exp (I • A))) : Commute X A := by
  rw [exp_I_smul_eq hA] at hX; have hY := hX.map (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary).symm; rw [StarAlgEquiv.symm_apply_apply] at hY
  have hYΛ : Commute ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary).symm X)
      (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := by
    refine Matrix.ext fun j k => ?_; have hjk := congrFun (congrFun hY.eq j) k; simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hjk ⊢
    open Classical in refine if h0 : (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary).symm X j k = 0 then (by rw [h0, zero_mul, mul_zero]) else ?_
    · have he : Complex.exp (hA.eigenvalues k * I) = Complex.exp (hA.eigenvalues j * I) := by rw [mul_comm (Complex.exp (hA.eigenvalues j * I))] at hjk; exact mul_left_cancel₀ h0 hjk
      rw [Function.comp_apply, Function.comp_apply, (show hA.eigenvalues k = hA.eigenvalues j by refine eq_of_exp_mul_I_eq ?_ he; obtain ⟨hk, hj⟩ := abs_lt.mp (hlt k), abs_lt.mp (hlt j); exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩), mul_comm]
  have hXA := hYΛ.map (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary); rwa [StarAlgEquiv.apply_symm_apply, ← hA.spectral_theorem] at hXA
theorem eq_zero_of_exp_I_smul_eq_one {A : Matrix n n ℂ} (hA : A.IsHermitian) (hlt : ∀ j, |hA.eigenvalues j| < 2 * Real.pi) (h : NormedSpace.exp (I • A) = 1) : A = 0 := by rw [exp_I_smul_eq hA] at h; have hE : (Matrix.diagonal fun j => Complex.exp (hA.eigenvalues j * I)) = 1 := (by have := congrArg (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hA.eigenvectorUnitary).symm h; rwa [StarAlgEquiv.symm_apply_apply, map_one] at this); rw [← hA.eigenvalues_eq_zero_iff]; funext j; have hj := congrFun (congrFun hE j) j; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hj; show hA.eigenvalues j = 0; exact eq_of_exp_mul_I_eq (b := 0) (by rw [sub_zero]; exact hlt j) (by rw [hj, Complex.ofReal_zero, zero_mul, Complex.exp_zero])
theorem commute_of_commute_exp {w X : Matrix n n ℂ} (hw : wᴴ = -w) (hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) w‖ < Real.pi) (hX : Commute X (NormedSpace.exp w)) : Commute X w := by have hH := isHermitian_neg_I_smul hw; have hc := commute_of_commute_exp_I_smul (X := X) hH (fun j => (abs_eigenvalues_le hH j).trans_lt (by rw [norm_toEuclideanCLM_neg_I_smul]; exact hnorm)) (by rwa [I_smul_neg_I_smul]); have := hc.smul_right I; rwa [I_smul_neg_I_smul] at this
theorem eq_of_exp_eq {w₁ w₂ : Matrix n n ℂ} (h₁ : w₁ᴴ = -w₁) (h₂ : w₂ᴴ = -w₂) (hn₁ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) w₁‖ < Real.pi) (hn₂ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) w₂‖ < Real.pi) (h : NormedSpace.exp w₁ = NormedSpace.exp w₂) : w₁ = w₂ := by
  have hc : Commute w₂ w₁ := commute_of_commute_exp h₁ hn₁ (by rw [h]; exact (Commute.refl w₂).exp_right); have hW : (w₁ - w₂)ᴴ = -(w₁ - w₂) := by rw [Matrix.conjTranspose_sub, h₁, h₂]; abel
  have hexp : NormedSpace.exp (w₁ - w₂) = 1 :=
    calc NormedSpace.exp (w₁ - w₂) = NormedSpace.exp w₁ * NormedSpace.exp (-w₂) := by rw [sub_eq_add_neg, Matrix.exp_add_of_commute _ _ hc.symm.neg_right]
      _ = NormedSpace.exp w₂ * NormedSpace.exp (-w₂) := by rw [h]
      _ = NormedSpace.exp (w₂ + -w₂) := (Matrix.exp_add_of_commute _ _ (Commute.refl w₂).neg_right).symm
      _ = 1 := by rw [add_neg_cancel, NormedSpace.exp_zero]
  obtain ⟨hnW, hH⟩ := (show ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (w₁ - w₂)‖ < 2 * Real.pi by rw [map_sub]; exact (norm_sub_le _ _).trans_lt (by linarith)), isHermitian_neg_I_smul hW; have h0 := eq_zero_of_exp_I_smul_eq_one hH (fun j => (abs_eigenvalues_le hH j).trans_lt (by rw [norm_toEuclideanCLM_neg_I_smul]; exact hnW)) (by rwa [I_smul_neg_I_smul]); exact sub_eq_zero.mp (show w₁ - w₂ = 0 by rw [← I_smul_neg_I_smul (w₁ - w₂), h0, smul_zero])
end SkewHermitian  namespace GaugeDatum  variable (D : GaugeDatum)
theorem star_eq_neg_of_mem_oneParameterSet {X : D.TraceMatrix} (hX : X ∈ D.oneParameterSet) : star X = -X := by apply D.toMatrix.injective; rw [toMatrix_star, toMatrix_neg]; apply SkewHermitian.conjTranspose_eq_neg_of_unitary_exp; intro t; obtain ⟨g, hg⟩ := hX t; have hU : ((g : Matrix.unitaryGroup (Fin D.d) ℂ) : Matrix (Fin D.d) (Fin D.d) ℂ) = NormedSpace.exp (t • D.toMatrix X) := hg; rw [← hU]; exact Unitary.star_mul_self_of_mem (g : Matrix.unitaryGroup (Fin D.d) ℂ).2
theorem star_eq_neg_of_mem_lieAlgebra {w : D.TraceMatrix} (hw : w ∈ D.traceLieAlgebra) : star w = -w := by
  change w ∈ Submodule.span ℝ D.oneParameterSet at hw
  induction hw using Submodule.span_induction with
  | mem X hX => exact D.star_eq_neg_of_mem_oneParameterSet hX
  | zero => rw [star_zero, neg_zero]
  | add X Y _ _ hX hY => rw [star_add, hX, hY, neg_add]
  | smul r X _ hX => apply D.toMatrix.injective; rw [toMatrix_star, toMatrix_smul, Matrix.conjTranspose_smul, ← toMatrix_star, hX, toMatrix_neg, toMatrix_neg, toMatrix_smul, star_trivial, smul_neg]
theorem continuous_opNorm : Continuous D.opNorm := continuous_norm.comp (show D.TraceMatrix →ₗ[ℝ] (EuclideanSpace ℂ (Fin D.d) →L[ℂ] EuclideanSpace ℂ (Fin D.d)) from
    { toFun := fun M => Matrix.toEuclideanCLM (𝕜 := ℂ) (D.toMatrix M), map_add' := fun A B => by rw [toMatrix_add, map_add]
      map_smul' := fun r A => by
        rw [toMatrix_smul, RingHom.id_apply, ← algebraMap_smul ℂ r (D.toMatrix A), map_smul]; ext v i
        simp [Complex.real_smul] }).continuous_of_finiteDimensional
theorem commute_of_commute_exp {w X : D.TraceMatrix} (hw : star w = -w) (hnorm : D.opNorm w < Real.pi) (hX : X * D.exp w = D.exp w * X) : X * w = w * X := by exact SkewHermitian.commute_of_commute_exp (X := D.toMatrix X) (show (D.toMatrix w)ᴴ = -D.toMatrix w by rw [← toMatrix_star, hw, toMatrix_neg]) hnorm hX
theorem eq_of_exp_eq {w₁ w₂ : D.TraceMatrix} (h₁ : star w₁ = -w₁) (h₂ : star w₂ = -w₂) (hn₁ : D.opNorm w₁ < Real.pi) (hn₂ : D.opNorm w₂ < Real.pi) (h : D.exp w₁ = D.exp w₂) : w₁ = w₂ := by have h₁' : (D.toMatrix w₁)ᴴ = -D.toMatrix w₁ := (by rw [← toMatrix_star, h₁, toMatrix_neg]); exact D.toMatrix.injective (SkewHermitian.eq_of_exp_eq h₁' (show (D.toMatrix w₂)ᴴ = -D.toMatrix w₂ by rw [← toMatrix_star, h₂, toMatrix_neg]) hn₁ hn₂ h)
