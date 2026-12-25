import Solution.Response.Frames.AdmissibilityFromChordBounds  import Solution.Expansion.Observables.LocalChainAboveALevel  import Solution.Expansion.Coupling.CompositionKeepsTheCoefficientProof  import Solution.Expansion.Coupling.DensityOfTheStepIsLocalProof  import Solution.Polymers.Contours.ColdAlongAMoveProof  import Solution.Expansion.Coupling.NumberOfALocalDensityProof  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  import Solution.Response.Contours.DensitiesAgainstAMirror  set_option autoImplicit false
section  open scoped Classical  noncomputable section  open scoped Quaternion  namespace YangMills.Construction  open BlockAverages hiding unitStep gaugeTransform IsCold  open TorusFields TorusLumps  namespace AbelianSecondOrder  section Calc  variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem iteratedDeriv_along_line (G : E → ℝ) (α : E) (t : ℝ) {k : ℕ} (hk : k ≤ 3) (hG : ContDiffAt ℝ 3 G (t • α)) : iteratedDeriv k (fun s : ℝ => G (s • α)) t = iteratedFDeriv ℝ k G (t • α) (fun _ => α) := by rw [iteratedDeriv_eq_iteratedFDeriv]; let L := ContinuousLinearMap.toSpanSingleton ℝ α; change iteratedFDeriv ℝ k (G ∘ L) t (fun _ => 1) = _; rw [IteratedDerivative.iteratedFDeriv_comp_linearAt L (show ContDiffAt ℝ k G (L t) from hG.of_le (by exact_mod_cast hk)), ContinuousMultilinearMap.compContinuousLinearMap_apply]; simp only [L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
theorem multilinear_apply_const_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => ι → ℝ) ℝ) (α : ι → ℝ) : T (fun _ => α) = ∑ c : Fin k → ι, (∏ l, α (c l)) * T (fun l => Pi.single (c l) 1) := by
  have hα : α = ∑ b, α b • (Pi.single b 1 : ι → ℝ) := by simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using (Finset.univ_sum_single α).symm
  conv_lhs => rw [hα, T.map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [T.map_smul_univ (fun l => α (c l)) (fun l => Pi.single (c l) 1)]; simp
theorem taylor_second_order_bound (g : ℝ → ℝ) {γ M : ℝ} (hγ : 0 < γ) (hC : ∀ t ∈ Set.Icc 0 γ, ContDiffAt ℝ 3 g t) (hM : ∀ t ∈ Set.Icc 0 γ, |iteratedDeriv 3 g t| ≤ M) : |g γ - g 0 - γ * iteratedDeriv 1 g 0 - γ ^ 2 / 2 * iteratedDeriv 2 g 0| ≤ M * γ ^ 3 / 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 γ) := uniqueDiffOn_Icc hγ; have h0 : (0 : ℝ) ∈ Set.Icc 0 γ := Set.left_mem_Icc.2 hγ.le; have hon : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.Icc 0 γ) := fun t ht => by have := (hC t ht).contDiffWithinAt (s := Set.Icc 0 γ); exact_mod_cast this
  have h1 := taylor_mean_remainder_bound (n := 2) (C := M) hon (Set.right_mem_Icc.2 hγ.le) (fun y hy => by exact (iteratedDerivWithin_eq_iteratedDeriv (n := 2 + 1) hu (hC y hy) hy).symm ▸ hM y hy); have at_zero (i : ℕ) (hi : i ≤ 3) := iteratedDerivWithin_eq_iteratedDeriv (n := i) hu ((hC 0 h0).of_le (by exact_mod_cast hi)) h0; have t2 : taylorWithinEval g 2 (Set.Icc 0 γ) 0 γ = g 0 + γ * iteratedDeriv 1 g 0 + γ ^ 2 / 2 * iteratedDeriv 2 g 0 := by rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval]; norm_num [Nat.factorial, smul_eq_mul, at_zero 1 (by decide), at_zero 2 (by decide)] <;> ring <;> simp
  rw [t2, sub_add_eq_sub_sub, sub_add_eq_sub_sub] at h1; simpa [Nat.factorial, Real.norm_eq_abs] using h1
end Calc  variable {n : ℕ}
abbrev OffsetBond : Type := Offset × Fin 4
-- Lattice
theorem offsetSupNorm_le_of_inBox {r : ℕ} {u : Offset} (h : OffsetInBox r u) : offsetSupNorm u ≤ r := by apply ColdStepAtMirrorFrames.NearUniformTop.offsetSupNorm_le_of_withinRadius <;> assumption
section Torus
def offsetBond (Y : TorusSite n) (b : TorusBond n) : OffsetBond := (offsetFrom Y b.1, b.2)
theorem supDist_eq_offsetSupNorm (Y z : TorusSite n) : _root_.YangMills.Construction.TorusFields.supDist z Y = offsetSupNorm (offsetFrom Y z) := rfl
variable [NeZero n]
theorem bondFrom_offsetBond (Y : TorusSite n) (b : TorusBond n) : bondFrom Y (offsetBond Y b) = b := by simp [bondFrom, offsetBond, add_siteOfInt_offsetFrom]
theorem offsetBond_bondFrom (Y : TorusSite n) (u : OffsetBond) (hu : ∀ i, 2 * |u.1 i| < n) : offsetBond Y (bondFrom Y u) = u := by simp [bondFrom, offsetBond, offsetFrom_add_siteOfInt Y u.1 hu]
theorem sum_offsetBond_le_tsum (Y : TorusSite n) (F : OffsetBond → ℝ) (hF : ∀ u, 0 ≤ F u) (hs : Summable F) : ∑ b : TorusBond n, F (offsetBond Y b) ≤ ∑' u, F u := by rw [← Finset.sum_image (Function.LeftInverse.injective (bondFrom_offsetBond Y)).injOn]; exact hs.sum_le_tsum _ fun u _ => hF u
end Torus  section Weights  variable {ℓ : StepParameters}
theorem weightRate_pos (hfit : ℓ.Admissible) : 0 < ℓ.weightRate := by unfold StepParameters.weightRate; positivity [hfit.rt_pos]
theorem exp_le_weight (m : ℕ) : Real.exp (ℓ.weightRate * m) ≤ ℓ.weight m := by unfold StepParameters.weight; simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (((m : ℝ) / ℓ.n₁) ^ 16000)) (Real.exp_pos (ℓ.weightRate * m)).le
attribute [local irreducible] StepParameters.weight in
theorem stepWeight_pos (m : ℕ) : 0 < ℓ.weight m := lt_of_lt_of_le (Real.exp_pos _) (exp_le_weight (ℓ := ℓ) m)
theorem div_weight_le_exp {C : ℝ} (hC : 0 ≤ C) (m : ℕ) : C / ℓ.weight m ≤ C * Real.exp (-ℓ.weightRate * m) := by apply MirrorDensities.div_weight_le_mul_exp <;> assumption
end Weights
-- Units
section RotationStep
theorem add_siteOfInt_unitStep [NeZero n] (Y : TorusSite n) (u : Offset) (i : Fin 4) : Y + siteOfInt u + unitStep n i = Y + siteOfInt (u + latticeStep i) := by rw [siteOfInt_add, latticeStep, FrameTorusAction.siteOfInt_single, add_assoc]
end RotationStep
-- Conj
section Cut
def cutAngles (Y : TorusSite n) (r : ℕ) (β : OffsetBond → ℝ) (b : TorusBond n) : ℝ := if BondOffsetInBox r (offsetBond Y b) then β (offsetBond Y b) else 0
def offsetBoxBonds (r : ℕ) : Finset OffsetBond := ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(r : ℤ)) r) ×ˢ Finset.univ).filter (BondOffsetInBox r)
theorem mem_offsetBoxBonds {r : ℕ} {u : OffsetBond} : u ∈ offsetBoxBonds r ↔ BondOffsetInBox r u := by simp only [offsetBoxBonds, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true]; exact ⟨fun h => h.2, fun h => ⟨fun i => abs_le.1 (h.1 i), h⟩⟩
variable [NeZero n]
theorem abs_cutAngles_le {Y : TorusSite n} {r : ℕ} {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) (b : TorusBond n) : |cutAngles Y r β b| ≤ K * (1 + (r : ℝ)) := by unfold cutAngles; split_ifs with hb; · { refine (hK _).trans ?_; exact mul_le_mul_of_nonneg_left (by linarith [(show (offsetSupNorm (offsetBond Y b).1 : ℝ) ≤ r by exact_mod_cast offsetSupNorm_le_of_inBox hb.1)]) hK0 }; · { simp only [abs_zero]; positivity }
theorem cutAngles_bondFrom {Y : TorusSite n} {r : ℕ} (β : OffsetBond → ℝ) (hr : 2 * r < n) (b : OffsetBond) (hb : BondOffsetInBox r b) : cutAngles Y r β (bondFrom Y b) = β b := by rw [cutAngles, offsetBond_bondFrom Y b (fun k => show 2 * |b.1 k| < n by have := hb.1 k; omega), if_pos hb]
theorem sum_cutAngles_mul (Y : TorusSite n) (r : ℕ) (β : OffsetBond → ℝ) (F : TorusBond n → ℝ) (hr : 2 * r < n) : ∑ b, cutAngles Y r β b * F b = ∑ u ∈ offsetBoxBonds r, β u * F (bondFrom Y u) := by
  have e : ∑ b, cutAngles Y r β b * F b = ∑ b ∈ Finset.univ.filter (fun b => BondOffsetInBox r (offsetBond Y b)), β (offsetBond Y b) * F b := by rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun b _ => ?_; unfold cutAngles; split_ifs <;> simp
  rw [e]; have hin (u) (hu : u ∈ offsetBoxBonds r) (k) : 2 * |u.1 k| < n := (by have := (mem_offsetBoxBonds.1 hu).1 k; omega); exact Finset.sum_nbij' (offsetBond Y) (bondFrom Y) (fun b hb => mem_offsetBoxBonds.2 (Finset.mem_filter.1 hb).2) (fun u hu => (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa only [offsetBond_bondFrom Y u (hin u hu)] using! mem_offsetBoxBonds.1 hu⟩)) (fun b _ => bondFrom_offsetBond Y b) (fun u hu => offsetBond_bondFrom Y u (hin u hu)) (fun b _ => (by rw [bondFrom_offsetBond]))
end Cut  variable {ℓ : StepParameters} {d : ℕ} {C : ℝ} {h : LocalDensity}
-- Limits on multiples of d
-- It suffices to take the scalar limit in one fixed unit direction.
section Span  variable [NeZero n]
theorem supDist_siteOfInt (u : Offset) (hu : ∀ k, 2 * |u k| < n) : _root_.YangMills.Construction.TorusFields.supDist (0 : TorusSite n) (0 + siteOfInt u) = offsetSupNorm u := by rw [_root_.YangMills.Construction.TorusFields.supDist_comm, _root_.YangMills.Construction.AbelianSecondOrder.supDist_eq_offsetSupNorm, offsetFrom_add_siteOfInt 0 u hu]
end Span
theorem abs_le_offsetSupNorm (u : Offset) (k : Fin 4) : |u k| ≤ (offsetSupNorm u : ℤ) := by apply LatticeFractionalIntegration.PowerWeightKernel.abs_apply_le_supNorm
theorem exp_le_split {δ t r s s' : ℝ} (hδ : 0 ≤ δ) (h1 : r ≤ t) (h2 : s ≤ t) (h3 : s' ≤ t) : Real.exp (-δ * t) ≤ Real.exp (-(δ / 2) * r) * (Real.exp (-(δ / 4) * s) * Real.exp (-(δ / 4) * s')) := by rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
-- Beta
def symmetricAngle (ω : Fin 4 → Fin 4 → ℝ) (c : OffsetBond) : ℝ := (1 / 2) * ∑ ν, ((c.1 ν : ℤ) : ℝ) * ω ν c.2
theorem symmetricAngle_step (ω : Fin 4 → Fin 4 → ℝ) (u : Offset) (i j : Fin 4) : symmetricAngle ω (u + latticeStep i, j) = symmetricAngle ω (u, j) + (1 / 2) * ω i j := by simp only [symmetricAngle, latticeStep, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, mul_add]; congr 2; rw [Fintype.sum_eq_single i]; · { simp }; · { intro ν hν; simp [hν] }
theorem abs_angle_entry_le (ω : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : |ω i j| ≤ ‖ω‖ := (norm_le_pi_norm (ω i) j).trans (norm_le_pi_norm ω i)
theorem abs_symmetricAngle_le (ω : Fin 4 → Fin 4 → ℝ) (c : OffsetBond) : |symmetricAngle ω c| ≤ 2 * ‖ω‖ * (1 + (offsetSupNorm c.1 : ℝ)) := by have h (ν) (_ : ν ∈ Finset.univ) : |((c.1 ν : ℤ) : ℝ) * ω ν c.2| ≤ (offsetSupNorm c.1 : ℝ) * ‖ω‖ := (by rw [abs_mul]; exact mul_le_mul (by exact_mod_cast abs_le_offsetSupNorm c.1 ν) (abs_angle_entry_le ω ν c.2) (abs_nonneg _) (by positivity)); have hb := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ h); simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hb; unfold symmetricAngle; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; push_cast at hb; linarith only [hb, norm_nonneg ω]
-- Value
def thirdOrderConstant (ℓ : StepParameters) (C K : ℝ) : ℝ := C * (K * ∑' u, decayWeight (ℓ.weightRate / 3) 1 u) ^ 3
theorem sum_cutAngles_bound {n : ℕ} [NeZero n] (hfit : ℓ.Admissible) (Y : TorusSite n) (r : ℕ) {β : OffsetBond → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) : ∑ b : TorusBond n, |cutAngles Y r β b| * Real.exp (-(ℓ.weightRate / 3) * _root_.YangMills.Construction.TorusFields.supDist Y b.1) ≤ K * ∑' u, decayWeight (ℓ.weightRate / 3) 1 u := by
  have hr := weightRate_pos hfit; have hs := summable_decayWeight (b := ℓ.weightRate / 3) (by positivity) 1; refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_offsetBond_le_tsum Y _ (decayWeight_nonneg _ _) hs) hK0); rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ => ?_
  rw [TorusFields.supDist_comm Y b.1, supDist_eq_offsetSupNorm]; simp only [decayWeight, pow_one, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le; rw [cutAngles]
  split; · { exact hK _ }; · { rw [abs_zero]; positivity }
-- Close
def pairDecayWeight (ℓ : StepParameters) (cc : OffsetBond × OffsetBond) : ℝ := decayWeight (ℓ.weightRate / 4) 1 cc.1 * decayWeight (ℓ.weightRate / 4) 1 cc.2
theorem summable_pairDecayWeight (hfit : ℓ.Admissible) : Summable (pairDecayWeight ℓ) := by have hr := weightRate_pos hfit; exact Summable.mul_of_nonneg (summable_decayWeight (by positivity) 1) (summable_decayWeight (by positivity) 1) (decayWeight_nonneg _ _) (decayWeight_nonneg _ _)
theorem pairDecayWeight_nonneg (cc : OffsetBond × OffsetBond) : 0 ≤ pairDecayWeight ℓ cc := mul_nonneg (decayWeight_nonneg _ _ _) (decayWeight_nonneg _ _ _)
def boxCloseConstant (ℓ : StepParameters) (C K : ℝ) : ℝ := C * K ^ 2 * ∑' cc, pairDecayWeight ℓ cc
theorem norm_pair_le {K : ℝ} {β : OffsetBond → ℝ} (hK0 : 0 ≤ K) (hK : ∀ b, |β b| ≤ K * (1 + (offsetSupNorm b.1 : ℝ))) {C E F r : ℝ} (cc : OffsetBond × OffsetBond) (hC0 : 0 ≤ C) (hE : |E| ≤ C * (r * (Real.exp (-(F / 4) * offsetSupNorm cc.1.1) * Real.exp (-(F / 4) * offsetSupNorm cc.2.1)))) : ‖β cc.1 * β cc.2 * E‖ ≤ C * K ^ 2 * r * (decayWeight (F / 4) 1 cc.1 * decayWeight (F / 4) 1 cc.2) := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul (hK cc.1) (hK cc.2) (abs_nonneg _) (by positivity)) hE (abs_nonneg _) (by positivity)).trans_eq (by simp only [decayWeight, pow_one]; ring)
-- Value Beta
-- Choose one threshold for the combined cubic error.
-- Statement
end AbelianSecondOrder  end YangMills.Construction  end  end  namespace YangMills.Construction  open scoped Quaternion  open TorusLumps
-- The action approaches twice pi squared uniformly in the refinement factor.
end YangMills.Construction  noncomputable section  namespace YangMills.Construction.TorusLumps  open scoped Quaternion Topology  open Filter
def planeLow : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def planeHigh : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
def unitPlaneInt (u : Fin 6) (i j : Fin 4) : ℤ := (if i = planeLow u ∧ j = planeHigh u then 1 else 0) - (if i = planeHigh u ∧ j = planeLow u then 1 else 0)
def unitPlane (u : Fin 6) (i j : Fin 4) : ℝ := (unitPlaneInt u i j : ℝ)
theorem unitPlaneInt_antisymm : ∀ u i j, unitPlaneInt u i j = - unitPlaneInt u j i := by decide
theorem unitPlaneInt_ends : ∀ u w, unitPlaneInt u (planeLow w) (planeHigh w) = if u = w then 1 else 0 := by decide
private theorem unitPlaneInt_diag : ∀ u i, unitPlaneInt u i i = 0 := by decide
private theorem index_pairs_cover : ∀ i j : Fin 4, i = j ∨ ∃ w, (i = planeLow w ∧ j = planeHigh w) ∨ (i = planeHigh w ∧ j = planeLow w) := by decide
theorem sum_upper_eq_sum_planes (f : Fin 4 → Fin 4 → ℝ) : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ u, f (planeLow u) (planeHigh u) := by simp [Fin.sum_univ_four, Fin.sum_univ_six, planeLow, planeHigh]; ring
theorem antisymm_eq_sum_planes {M : Type} [AddCommGroup M] [Module ℝ M] (A : Fin 4 → Fin 4 → M) (hA : ∀ i j, A i j = - A j i) (i j : Fin 4) : A i j = ∑ u, unitPlane u i j • A (planeLow u) (planeHigh u) := by rcases index_pairs_cover i j with rfl | ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩; · { have h2 : (2 : ℝ) • A i i = 0 := (by simpa only [two_smul, add_eq_zero_iff_eq_neg] using! hA i i); simp [unitPlane, unitPlaneInt_diag, ((smul_eq_zero.mp h2).resolve_left two_ne_zero : A i i = 0)] }; · { simp [unitPlane, unitPlaneInt_ends, ite_smul] }; · { rw [hA (planeHigh w) (planeLow w)]; simp [unitPlane, unitPlaneInt_antisymm _ (planeHigh w) (planeLow w), unitPlaneInt_ends, ite_smul, neg_ite] }
def reflectionSign (a x : Fin 4) : ℤ := if x = a then -1 else 1
theorem reflectionSign_in_plane : ∀ (a : Fin 4) (u : Fin 6) (i j : Fin 4), (a = planeLow u ∨ a = planeHigh u) → reflectionSign a i * reflectionSign a j * unitPlaneInt u i j = - unitPlaneInt u i j := by decide
theorem reflectionSign_off_plane : ∀ (a : Fin 4) (u : Fin 6) (i j : Fin 4), a ≠ planeLow u → a ≠ planeHigh u → reflectionSign a i * reflectionSign a j * unitPlaneInt u i j = unitPlaneInt u i j := by decide
theorem exists_axis_separating : ∀ u v : Fin 6, u ≠ v → ∃ a, (a = planeLow u ∨ a = planeHigh u) ∧ a ≠ planeLow v ∧ a ≠ planeHigh v := by decide
theorem exists_perm_to_plane (u : Fin 6) : ∃ p : Equiv.Perm (Fin 4), ∀ x y, unitPlaneInt 0 (p x) (p y) = unitPlaneInt u x y := by fin_cases u; · { exact ⟨1, by decide⟩ }; · { exact ⟨Equiv.swap 1 2, by decide⟩ }; · { exact ⟨Equiv.swap 1 3, by decide⟩ }; · { exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide⟩ }; · { exact ⟨Equiv.swap 1 3 * Equiv.swap 0 1, by decide⟩ }; · { exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩ }
theorem quadratic_two_planes (c : Fin 6 → Fin 6 → ℝ) (u v : Fin 6) (a b : ℝ) : ∑ w, ∑ w', ((a * (if u = w then 1 else 0)) + (b * (if v = w then 1 else 0))) * ((a * (if u = w' then 1 else 0)) + (b * (if v = w' then 1 else 0))) * c w w' =
      a * a * c u u + a * b * c u v + b * a * c v u + b * b * c v v := by simp only [add_mul, mul_add, Finset.sum_add_distrib]; simp [mul_ite, ite_mul]; ring
