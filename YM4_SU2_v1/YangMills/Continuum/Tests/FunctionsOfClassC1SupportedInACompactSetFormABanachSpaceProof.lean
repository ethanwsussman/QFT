import YangMills.Continuum.Tests.C1Supported
import YangMills.Gibbs.Reflection.ApproximationWithALimitOnEveryTupleIsBoundedProof
noncomputable section
open Filter Set Topology TopologicalSpace
namespace YangMills.Construction.C1Banach
open TestFunctions TorusMetric
-- Calculus
theorem partialDerivR4_eq_fderiv_apply {f : (Fin 4 → ℝ) → ℝ} {L : (Fin 4 → ℝ) →L[ℝ] ℝ} {y : Fin 4 → ℝ}
    (hL : HasFDerivAt f L y) (i : Fin 4) : partialDerivR4 i f y = L (Pi.single i 1) := (hL.hasLineDerivAt _).lineDeriv
theorem exists_uniform_limit_of_uniformCauchy {α β : Type*} [NormedAddCommGroup β]
    [CompleteSpace β] (g : ℕ → α → β) (hg : ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ z, ‖g m z - g n z‖ ≤ δ) :
    ∃ l : α → β, TendstoUniformly g l atTop := by
  have hc : CauchySeq (fun n => UniformFun.ofFun (g n)) := by
    refine (UniformFun.hasBasis_uniformity_of_basis α β Metric.uniformity_basis_dist_le).cauchySeq_iff.mpr ?_
    simpa only [Function.comp_def, UniformFun.mem_gen, UniformFun.toFun_ofFun, Set.mem_ofPred_eq, dist_eq_norm] using hg
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨UniformFun.toFun L, UniformFun.tendsto_iff_tendstoUniformly.mp hL⟩
theorem uniformNorm_le {g : (Fin 4 → ℝ) → ℝ} {ε : ℝ} (hg : ∀ x, |g x| ≤ ε) : uniformNorm g ≤ ε := ciSup_le hg
section Members
variable {W : Compacts (Fin 4 → ℝ)}
theorem contDiff_of_mem (h : c1Supported W) : ContDiff ℝ 1 (h : (Fin 4 → ℝ) → ℝ) := (mem_c1Supported.mp h.2).1
theorem hasCompactSupport_of_mem (h : c1Supported W) : HasCompactSupport (h : (Fin 4 → ℝ) → ℝ) :=
  W.isCompact.of_isClosed_subset (isClosed_tsupport _) (mem_c1Supported.mp h.2).2
theorem hasFDerivAt_of_mem (h : c1Supported W) (y : Fin 4 → ℝ) : HasFDerivAt (h : (Fin 4 → ℝ) → ℝ)
    (fderiv ℝ (h : (Fin 4 → ℝ) → ℝ) y) y := ((contDiff_of_mem h).differentiable one_ne_zero y).hasFDerivAt
open ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
theorem abs_apply_le_norm (h : c1Supported W) (x : Fin 4 → ℝ) : |(h : (Fin 4 → ℝ) → ℝ) x| ≤ ‖h‖ :=
  (norm_le_uniformNorm (contDiff_of_mem h).continuous (hasCompactSupport_of_mem h) x).trans (uniformNorm_le_c1NormR4 _)
theorem abs_partialDeriv_le_norm (h : c1Supported W) (i : Fin 4) (x : Fin 4 → ℝ) :
    |partialDerivR4 i (h : (Fin 4 → ℝ) → ℝ) x| ≤ ‖h‖ :=
  ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.norm_partialDerivR4_le_c1NormR4
    (f := (h : (Fin 4 → ℝ) → ℝ)) ⟨contDiff_of_mem h, hasCompactSupport_of_mem h⟩ i x
theorem norm_le_of_pointwise (h : c1Supported W) {ε : ℝ} (h0 : ∀ x, |(h : (Fin 4 → ℝ) → ℝ) x| ≤ ε)
    (h1 : ∀ i x, |partialDerivR4 i (h : (Fin 4 → ℝ) → ℝ) x| ≤ ε) : ‖h‖ ≤ ε :=
  max_le (uniformNorm_le h0) (ciSup_le fun i => uniformNorm_le (h1 i))
theorem c1_norm_nonneg (h : c1Supported W) : 0 ≤ ‖h‖ := (abs_nonneg _).trans (abs_apply_le_norm h 0)
/-- The value and its four first partials, restricted to the support cube. -/
def firstJet (W : Compacts (Fin 4 → ℝ)) :
    c1Supported W →ₗ[ℝ] C(W, ℝ × (Fin 4 → ℝ)) where
  toFun f := ⟨fun x => (f.1 x, fun i => partialDerivR4 i f.1 x), by
    refine ((contDiff_of_mem f).continuous.comp continuous_subtypeVal).prodMk (continuous_pi fun i => ?_)
    simp_rw [partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _)]
    exact (((contDiff_of_mem f).continuous_fderiv one_ne_zero).comp continuous_subtypeVal).clm_apply continuous_const⟩
  map_add' f g := by
    refine ContinuousMap.ext fun x => Prod.ext rfl (funext fun i => ?_)
    change partialDerivR4 i (f.1 + g.1) x = partialDerivR4 i f.1 x + partialDerivR4 i g.1 x
    rw [partialDerivR4_eq_fderiv_apply ((hasFDerivAt_of_mem f _).add (hasFDerivAt_of_mem g _)),
      partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _), partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem g _)]
    rfl
  map_smul' c f := by
    refine ContinuousMap.ext fun x => Prod.ext rfl (funext fun i => ?_)
    change partialDerivR4 i (c • f.1) x = c • partialDerivR4 i f.1 x
    rw [partialDerivR4_eq_fderiv_apply ((hasFDerivAt_of_mem f _).const_smul c),
      partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _)]
    rfl

theorem firstJet_norm (f : c1Supported W) : ‖firstJet W f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (c1_norm_nonneg f)).mpr fun x => ?_) ?_
  · exact max_le (abs_apply_le_norm f x)
      ((pi_norm_le_iff_of_nonneg (c1_norm_nonneg f)).mpr fun i => abs_partialDeriv_le_norm f i x)
  have h (x : W) := (firstJet W f).norm_coe_le_norm x
  refine norm_le_of_pointwise f (fun x => ?_) (fun i x => ?_)
  · by_cases hx : x ∈ W
    · exact (le_max_left _ _).trans (h ⟨x,hx⟩)
    rw [image_eq_zero_of_notMem_tsupport fun e => hx (f.2.2 e),abs_zero]; exact norm_nonneg _
  · by_cases hx : x ∈ W
    · exact (norm_le_pi_norm ((firstJet W f) ⟨x,hx⟩).2 i).trans ((le_max_right _ _).trans (h ⟨x,hx⟩))
    rw [partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _),
      fderiv_of_notMem_tsupport ℝ (fun e => hx (f.2.2 e))]
    simp
end Members

theorem c1Core (W : Compacts (Fin 4 → ℝ)) : NormedSpace.Core ℝ (c1Supported W) where
  norm_nonneg := c1_norm_nonneg
  norm_smul c f := by simp only [← firstJet_norm, map_smul, norm_smul]
  norm_triangle f g := by simpa only [← map_add, firstJet_norm] using norm_add_le (firstJet W f) (firstJet W g)
  norm_eq_zero_iff f := by
    refine ⟨fun h => Subtype.ext (funext fun x => abs_nonpos_iff.mp ((abs_apply_le_norm f x).trans h.le)), ?_⟩
    rintro rfl; rw [← firstJet_norm,map_zero,norm_zero]

/-- The uniform C¹ topology on this space differs from pointwise convergence. -/
def Supported (W : Compacts (Fin 4 → ℝ)) : Type := ↥(c1Supported W)
variable (W : Compacts (Fin 4 → ℝ)) in
instance : AddCommGroup (Supported W) := inferInstanceAs (AddCommGroup (c1Supported W))
instance {W : Compacts (Fin 4 → ℝ)} : Module ℝ (Supported W) := inferInstanceAs (Module ℝ (c1Supported W))
instance {W : Compacts (Fin 4 → ℝ)} : Norm (Supported W) := inferInstanceAs (Norm (c1Supported W))

instance instGroup (W : Compacts (Fin 4 → ℝ)) : NormedAddCommGroup (Supported W) :=
  NormedAddCommGroup.ofCore (show NormedSpace.Core ℝ (Supported W) from c1Core W)
instance instSpace (W : Compacts (Fin 4 → ℝ)) : NormedSpace ℝ (Supported W) :=
  NormedSpace.ofCore (show NormedSpace.Core ℝ (Supported W) from c1Core W)

def jetEmbedding (W : Compacts (Fin 4 → ℝ)) : Supported W →ₗᵢ[ℝ] C(W, ℝ × (Fin 4 → ℝ)) := ⟨firstJet W, firstJet_norm⟩

instance separableSpace_supported (W : Compacts (Fin 4 → ℝ)) : SeparableSpace (Supported W) :=
  (jetEmbedding W).isometry.isEmbedding.separableSpace

theorem norm_sub_le_two_mul_dist {W : Compacts (Fin 4 → ℝ)} (h : c1Supported W) (x y : Fin 4 → ℝ) :
    ‖(h : (Fin 4 → ℝ) → ℝ) x - (h : (Fin 4 → ℝ) → ℝ) y‖ ≤ 2 * ‖h‖ * euclidDistR4 x y :=
  ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.norm_sub_le_two_mul_c1NormR4
    (f := (h : (Fin 4 → ℝ) → ℝ)) ⟨contDiff_of_mem h, hasCompactSupport_of_mem h⟩ x y

/-- Both the values and the derivatives converge uniformly on all of space. -/
instance instComplete (W : Compacts (Fin 4 → ℝ)) : CompleteSpace (Supported W) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_; let u : ℕ → c1Supported W := v
  have hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, ‖u a - u b‖ < ε := by
    simpa only [dist_eq_norm] using! Metric.cauchySeq_iff.1 hv
  let F : ℕ → (Fin 4 → ℝ) → ℝ := fun k => (u k : (Fin 4 → ℝ) → ℝ)
  have hFd (k y) : HasFDerivAt (F k) (fderiv ℝ (F k) y) y := hasFDerivAt_of_mem (u k) y
  have hD (a) (b) (y) : ‖fderiv ℝ (F a) y - fderiv ℝ (F b) y‖ ≤ 4 * ‖u a - u b‖ := by
    have hder : HasFDerivAt ((u a - u b : c1Supported W) : (Fin 4 → ℝ) → ℝ)
        (fderiv ℝ (F a) y - fderiv ℝ (F b) y) y := (hFd a y).sub (hFd b y)
    have hn := c1_norm_nonneg (u a - u b)
    refine hder.le_of_lipschitz (C := ⟨4 * ‖u a - u b‖, by positivity⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm, dist_eq_norm]; refine (norm_sub_le_two_mul_dist (u a - u b) x y).trans ?_
    exact (mul_le_mul_of_nonneg_left (Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm _)
      (mul_nonneg (by norm_num) hn)).trans_eq (by change _ = (4 * ‖u a - u b‖) * ‖x - y‖; ring)
  obtain ⟨f, tf⟩ := exists_uniform_limit_of_uniformCauchy F (fun ε hε => by
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun a ha b hb x => (abs_apply_le_norm (u a - u b) x).trans (hN a ha b hb).le⟩)
  obtain ⟨L, tL⟩ := exists_uniform_limit_of_uniformCauchy (fun k y => fderiv ℝ (F k) y) <| by
    intro δ hδ; obtain ⟨M, hM⟩ := hC (δ / 4) (div_pos hδ four_pos)
    exact ⟨M, fun m hm n hn z => (hD m n z).trans (by linarith [(hM m hm n hn).le])⟩
  have hpt : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := tf.tendsto_at
  have hφ : ∀ y, HasFDerivAt f (L y) y := hasFDerivAt_of_tendstoUniformly tL hFd hpt
  have hLc : Continuous L := tL.continuous <| Frequently.of_forall fun k =>
    (contDiff_of_mem (u k)).continuous_fderiv (by norm_num)
  have hC1 : IsC1R4 f := by
    have hfd : fderiv ℝ f = L := funext fun y => (hφ y).fderiv
    exact contDiff_one_iff_fderiv.mpr ⟨fun y => (hφ y).differentiableAt, hfd ▸ hLc⟩
  have hsupp : tsupport f ⊆ W := by
    refine closure_minimal (fun x hx => ?_) W.isCompact.isClosed; by_contra hxW
    have h0 (k) : F k x = 0 := image_eq_zero_of_notMem_tsupport fun hk => hxW ((mem_c1Supported.mp (u k).2).2 hk)
    suffices hlim : Tendsto (fun k => F k x) atTop (𝓝 0) from hx (tendsto_nhds_unique (hpt x) hlim)
    · simp [h0]
  have hfV : f ∈ c1Supported W := mem_c1Supported.mpr ⟨hC1, hsupp⟩
  let z : Supported W := (⟨f,hfV⟩ : c1Supported W); refine ⟨z, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  simp only [dist_eq_norm]; change ∀ᶠ a in atTop, ‖u a - ⟨f, hfV⟩‖ < ε
  have hε2 := half_pos hε
  filter_upwards [Metric.tendstoUniformly_iff.1 tf _ hε2, Metric.tendstoUniformly_iff.1 tL _ hε2]
    with a hP hQ
  refine lt_of_le_of_lt (norm_le_of_pointwise _ (fun x => ?_) (fun i x => ?_)) (half_lt_self hε)
  · have hb := (hP x).le; rwa [dist_comm, dist_eq_norm] at hb
  · have hb := (hQ x).le; rw [dist_comm, dist_eq_norm] at hb
    have hdiff : HasFDerivAt ((u a - ⟨f, hfV⟩ : c1Supported W) : (Fin 4 → ℝ) → ℝ)
        (fderiv ℝ (F a) x - L x) x := (hFd a x).sub (hφ x)
    rw [partialDerivR4_eq_fderiv_apply hdiff]
    have hle := (fderiv ℝ (F a) x - L x).le_opNorm (Pi.single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at hle; exact hle.trans hb
end YangMills.Construction.C1Banach
