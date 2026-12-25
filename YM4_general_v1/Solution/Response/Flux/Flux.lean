import Solution.Geometry.Hessians.SupportHessian
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel  open GaugeDatum.ExponentialLocalCharts Filter Wilson  open scoped Topology  variable (S : SimpleModel)
theorem curve_add (x : S.D.traceLieAlgebra) (a b : ℝ) : S.curve x (a+b) = S.curve x a * S.curve x b := by apply toSpace_injective; rw [curve,curve,curve,toSpace_mul,toSpace_expToGroup,toSpace_expToGroup,toSpace_expToGroup, add_smul,Submodule.coe_add]; apply S.D.toMatrix.injective; rw [GaugeDatum.toMatrix_mul]; change NormedSpace.exp (S.D.toMatrix ((↑(a • x) : S.D.TraceMatrix) + ↑(b • x))) = NormedSpace.exp (S.D.toMatrix ↑(a • x)) * NormedSpace.exp (S.D.toMatrix ↑(b • x)); rw [GaugeDatum.toMatrix_add]; exact Matrix.exp_add_of_commute _ _ (((Commute.refl (S.D.toMatrix x)).smul_left a).smul_right b)
theorem curve_sub (x : S.D.traceLieAlgebra) (a b : ℝ) : S.curve x (a-b) = S.curve x a * (S.curve x b)⁻¹ := by rw [eq_mul_inv_iff_mul_eq, ← S.curve_add,sub_add_cancel]
/-- Two far returns of a one-parameter subgroup give a group element near 1. Subtract its small logarithm from the displacement. They commute because a skew-Hermitian logarithm of operator norm less than π has the same commutant. -/ theorem exists_periodic : ∃ X : S.D.traceLieAlgebra, X ≠ 0 ∧ S.curve X 1 = 1 := by
  let x := S.basis ⟨0,S.dim_pos⟩; have hx : 0 < ‖x‖ := (by rw [show ‖x‖ = 1 from S.basis.norm_eq_one _]; exact one_pos); let : SecondCountableTopology S.D.G := S.secondCountable; obtain ⟨g,r,hr,ht⟩ := CompactSpace.tendsto_subseq (fun k : ℕ => S.curve x k); let d (n) := (r (n+1) : ℝ) - r n
  obtain ⟨n,w,⟨hw,hπ⟩,he⟩ := ((show Tendsto (fun n => S.curve x (d n)) atTop (𝓝 1) by
    have h' := (ht.comp (tendsto_add_atTop_nat 1)).mul ht.inv; rw [mul_inv_cancel] at h'
    exact h'.congr fun n => (S.curve_sub x _ _).symm).eventually (S.D.setOf_exists_exp_eq_mem_nhds_one (inter_mem (Metric.ball_mem_nhds (0 : S.D.traceLieAlgebra) hx) (GaugeDatum.ExponentialNeighbourhood.setOf_opNorm_lt_pi_mem_nhds_zero S.D)))).exists
  let X : S.D.traceLieAlgebra := d n • x; have hd : 1 ≤ d n := le_sub_iff_add_le'.mpr (by exact_mod_cast hr (Nat.lt_succ_self n)); have hE : S.D.exp w = S.D.exp X := he.trans (toSpace_expToGroup X); have hc := S.D.commute_of_commute_exp (X := (X:S.D.TraceMatrix)) (S.D.star_eq_neg_of_mem_lieAlgebra w.property) hπ (by rw [hE]; exact (Commute.refl (S.D.toMatrix X)).exp_right.eq)
  refine ⟨X-w,sub_ne_zero.mpr (show X ≠ w by
    have hl : ‖w‖ < ‖x‖ := (by simpa using hw); apply ne_of_apply_ne norm; apply ne_of_gt
    exact lt_of_lt_of_le hl (by rw [show X = d n • x from rfl,norm_smul,Real.norm_eq_abs, abs_of_pos (one_pos.trans_le hd)]; exact le_mul_of_one_le_left hx.le hd)),?_⟩
  apply toSpace_injective; rw [curve,one_smul,toSpace_expToGroup,Submodule.coe_sub,toSpace_one]; refine Eq.trans ?_ (exp_mul_exp_neg_eq_one (w:S.D.TraceMatrix))
  conv_rhs => rw [hE]
  apply S.D.toMatrix.injective; rw [GaugeDatum.toMatrix_mul]; change NormedSpace.exp (S.D.toMatrix ((X:S.D.TraceMatrix) - w)) = NormedSpace.exp (S.D.toMatrix X) * NormedSpace.exp (S.D.toMatrix (-w)); rw [sub_eq_add_neg,GaugeDatum.toMatrix_add,GaugeDatum.toMatrix_neg]; exact Matrix.exp_add_of_commute _ _ (Commute.neg_right (show Commute (S.D.toMatrix X) (S.D.toMatrix w) from hc))
namespace Flux  variable {S} (X : S.D.traceLieAlgebra) {n : ℕ} [NeZero n]
/-- A periodic potential with a single unit of flux through the 01-plane. The links across the seam implement the transition between gauges. -/ def angle (z : Site n) (i : Fin 4) : ℝ := if i = 0 then if (z 0).val+1=n then -((z 1).val:ℝ)/n else 0
  else if i = 1 then ((z 0).val:ℝ)/((n:ℝ)^2) else 0
def field (X : S.D.traceLieAlgebra) (n : ℕ) [NeZero n] : Wilson.Field S.model n := fun z i => S.curve X (angle z i)
private theorem next (a : ZMod n) : ((a+1).val:ℝ) = (a.val:ℝ)+1 - if a.val+1=n then (n:ℝ) else 0 := by
  have he : ((a.val + 1 : ℕ) : ZMod n) = a + 1 := (by simp); by_cases h : a.val+1=n
  · { rw [ite_eq_left h,← he,h,ZMod.natCast_self,ZMod.val_zero, (show (a.val:ℝ)+1 = n by exact_mod_cast h),sub_self,Nat.cast_zero] }; · { rw [ite_eq_right h,sub_zero,← he,ZMod.val_natCast_of_lt (show a.val+1 < n by have := a.val_lt; omega)]; push_cast; rfl }
private theorem flux01 (z : Site n) : angle z 0 + angle (z+Pi.single 0 1) 1 - angle (z+Pi.single 1 1) 0 - angle z 1 = ((n:ℝ)^2)⁻¹ - if (z 0).val+1=n ∧ (z 1).val+1=n then 1 else 0 := by
  simp only [angle,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne (show (0 : Fin 4) ≠ 1 by decide), Pi.single_eq_of_ne (show (1 : Fin 4) ≠ 0 by decide), add_zero,next]; have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  by_cases h : (z 0).val+1=n <;> by_cases h' : (z 1).val+1=n <;>
    simp [h,h'] <;> field_simp <;> ring
/-- The oriented unit 01-plane. -/ def form (i j : Fin 4) : ℝ := if i = 0 ∧ j = 1 then 1 else if j = 0 ∧ i = 1 then -1 else 0
theorem form_flip (i j : Fin 4) : form i j = -form j i := by unfold form; split_ifs <;> norm_num; omega
private theorem phase_lt (hX : S.curve X 1 = 1) (z : Site n) (i j : Fin 4) (hij : i < j) : S.curve X (angle z i + angle (z+Pi.single i 1) j - angle (z+Pi.single j 1) i - angle z j) = S.curve X (((n:ℝ)^2)⁻¹ * form i j) := by
  by_cases h : i = 0 ∧ j = 1
  · obtain ⟨rfl,rfl⟩ := h; rw [flux01,S.curve_sub]
    split <;> simp [hX,S.curve_zero,form]
  have hj₀ : j ≠ 0 := (by omega); have hj₁ : j ≠ 1 := by omega
  rw [(by simp [angle,Pi.single_eq_of_ne hj₀.symm,Pi.single_eq_of_ne hj₁.symm] : angle (z+Pi.single j 1) i = angle z i),show angle (z+Pi.single i 1) j = 0 by simp [angle,hj₀,hj₁],
    show angle z j = 0 by simp [angle,hj₀,hj₁],add_zero,sub_self,sub_zero]
  simp [form,h,hj₀]
/-- The holonomy is constant even on the seam. The periodic generator removes the integer jump in the curl of the chosen potential. -/ theorem phase (hX : S.curve X 1 = 1) (z : Site n) (i j : Fin 4) : S.curve X (angle z i + angle (z+Pi.single i 1) j - angle (z+Pi.single j 1) i - angle z j) = S.curve X (((n:ℝ)^2)⁻¹ * form i j) := by
  rcases lt_trichotomy i j with h|rfl|h; · { exact phase_lt X hX z i j h }; · { rw [(show form i i = 0 by linarith [form_flip i i]),mul_zero,add_sub_cancel_right,sub_self] }
  rw [(show angle z i + angle (z+Pi.single i 1) j - angle (z+Pi.single j 1) i - angle z j = 0 - (angle z j + angle (z+Pi.single j 1) i - angle (z+Pi.single i 1) j - angle z i) by ring),S.curve_sub,phase_lt X hX z j i h,form_flip i j,mul_neg,← zero_sub,S.curve_sub]
theorem energy (hX : S.curve X 1 = 1) (z : Site n) (i j : Fin 4) (hij : i < j) : Wilson.energy S.model (field X n) ⟨(z,i,j),hij⟩ = if i = 0 ∧ j = 1 then 1 - S.model.normalizedRealTrace (S.curve X ((n:ℝ)^2)⁻¹) else 0 := by
  change 1 - S.model.normalizedRealTrace (S.curve X (angle z i) * S.curve X (angle (z+Pi.single i 1) j) * (S.curve X (angle (z+Pi.single j 1) i))⁻¹ * (S.curve X (angle z j))⁻¹ : S.D.G) = _; rw [← S.curve_add,← S.curve_sub,← S.curve_sub]; rw [phase X hX z i j]; have hj : j ≠ 0 := by omega
  by_cases h : i = 0 ∧ j = 1 <;> simp [form,h,hj,S.curve_zero]
  exact sub_eq_zero.mpr S.trace_one.symm
/-- Classical action of the unit flux on the refined torus. -/ def cost (m : ℕ) : ℝ := (m:ℝ)^4 * (1 - S.model.normalizedRealTrace (S.curve X ((m:ℝ)^2)⁻¹))
theorem action_eq (hX : S.curve X 1 = 1) : Wilson.action S.model (field X n) = cost X n := by
  classical
  let e (z : Site n) : Face n := ⟨(z,0,1),show (0 : Fin 4) < 1 from by decide⟩; have he : Function.Injective e := fun _ _ h => congrArg (fun p : Face n => p.1.1) h; have hh (z : Site n) : Wilson.energy S.model (field X n) (e z) = 1 - S.model.normalizedRealTrace (S.curve X ((n:ℝ)^2)⁻¹) := (by simpa [e] using energy X hX z 0 1 (by decide)); rw [Wilson.action,← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)), Finset.sum_image he.injOn]
  · simp [hh,Finset.sum_const,Site,ZMod.card,cost,mul_sub]
  rintro ⟨⟨z,i,j⟩,hij⟩ _ hp; rw [energy X hX]; exact ite_eq_right (by rintro ⟨rfl,rfl⟩; exact hp (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩))
theorem cost_limit : Tendsto (cost X) atTop (𝓝 (‖X‖^2/2)) := by have hn : Tendsto (fun m : ℕ => ((m:ℝ)^2)⁻¹) atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_mono_right (fun t ht => Set.mem_compl_singleton_iff.mpr (ne_of_gt ht)) (tendsto_inv_atTop_nhdsGT_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)); refine (((((S.curve_hasDerivAt X).tendsto_slope_zero.comp hn).norm).pow 2).div_const 2).congr ?_; intro m; have he := S.energy_eq 1 (S.curve X ((m:ℝ)^2)⁻¹); rw [inv_one,one_mul,norm_sub_rev] at he; simp only [Function.comp_apply, zero_add, inv_inv, S.curve_zero,norm_smul,Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m:ℝ)),cost,he]; ring
