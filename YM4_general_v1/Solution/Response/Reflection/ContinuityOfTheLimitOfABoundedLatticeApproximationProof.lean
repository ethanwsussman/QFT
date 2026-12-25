import Solution.Continuum.Tests.C1Supported  import Solution.Continuum.Geometry.GeometryAndFreeKernelOfATestPairProof  set_option autoImplicit false
noncomputable section  open Filter Set Topology TopologicalSpace  namespace YangMills.Construction.C1Banach  open TestFunctions
-- Calculus
theorem partialDerivR4_eq_fderiv_apply {f : (Fin 4 → ℝ) → ℝ} {L : (Fin 4 → ℝ) →L[ℝ] ℝ} {y : Fin 4 → ℝ} (hL : HasFDerivAt f L y) (i : Fin 4) : partialDerivR4 i f y = L (Pi.single i 1) := (hL.hasLineDerivAt _).lineDeriv
theorem exists_uniform_limit_of_uniformCauchy {α β : Type*} [NormedAddCommGroup β] [CompleteSpace β] (g : ℕ → α → β) (hg : ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ z, ‖g m z - g n z‖ ≤ δ) : ∃ l : α → β, TendstoUniformly g l atTop := by obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (show CauchySeq (fun n => UniformFun.ofFun (g n)) by refine (UniformFun.hasBasis_uniformity_of_basis α β Metric.uniformity_basis_dist_le).cauchySeq_iff.mpr ?_; simpa only [Function.comp_def, UniformFun.mem_gen, UniformFun.toFun_ofFun, Set.mem_ofPred_eq, dist_eq_norm] using hg); exact ⟨UniformFun.toFun L, UniformFun.tendsto_iff_tendstoUniformly.mp hL⟩
theorem uniformNorm_le {g : (Fin 4 → ℝ) → ℝ} {ε : ℝ} (hg : ∀ x, |g x| ≤ ε) : uniformNorm g ≤ ε := ciSup_le hg
section Members  variable {W : Compacts (Fin 4 → ℝ)}
theorem contDiff_of_mem (h : c1Supported W) : ContDiff ℝ 1 (h : (Fin 4 → ℝ) → ℝ) := (mem_c1Supported.mp h.2).1
theorem hasCompactSupport_of_mem (h : c1Supported W) : HasCompactSupport (h : (Fin 4 → ℝ) → ℝ) := W.isCompact.of_isClosed_subset (isClosed_tsupport _) (mem_c1Supported.mp h.2).2
theorem hasFDerivAt_of_mem (h : c1Supported W) (y : Fin 4 → ℝ) : HasFDerivAt (h : (Fin 4 → ℝ) → ℝ) (fderiv ℝ (h : (Fin 4 → ℝ) → ℝ) y) y := ((contDiff_of_mem h).differentiable one_ne_zero y).hasFDerivAt
open ReflectionPositivity.ApproximatingSequences.BoundedOfLimits in
theorem abs_apply_le_norm (h : c1Supported W) (x : Fin 4 → ℝ) : |(h : (Fin 4 → ℝ) → ℝ) x| ≤ ‖h‖ := (norm_le_uniformNorm (contDiff_of_mem h).continuous (hasCompactSupport_of_mem h) x).trans (uniformNorm_le_c1NormR4 _)
theorem abs_partialDeriv_le_norm (h : c1Supported W) (i : Fin 4) (x : Fin 4 → ℝ) : |partialDerivR4 i (h : (Fin 4 → ℝ) → ℝ) x| ≤ ‖h‖ := ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.norm_partialDerivR4_le_c1NormR4 (f := (h : (Fin 4 → ℝ) → ℝ)) ⟨contDiff_of_mem h, hasCompactSupport_of_mem h⟩ i x
theorem norm_le_of_pointwise (h : c1Supported W) {ε : ℝ} (h0 : ∀ x, |(h : (Fin 4 → ℝ) → ℝ) x| ≤ ε) (h1 : ∀ i x, |partialDerivR4 i (h : (Fin 4 → ℝ) → ℝ) x| ≤ ε) : ‖h‖ ≤ ε := max_le (uniformNorm_le h0) (ciSup_le fun i => uniformNorm_le (h1 i))
theorem c1_norm_nonneg (h : c1Supported W) : 0 ≤ ‖h‖ := (abs_nonneg _).trans (abs_apply_le_norm h 0)
/-- The value and its four first partials, restricted to the support cube. -/
def firstJet (W : Compacts (Fin 4 → ℝ)) : c1Supported W →ₗ[ℝ] C(W, ℝ × (Fin 4 → ℝ)) where
  toFun f := ⟨fun x => (f.1 x, fun i => partialDerivR4 i f.1 x), by
    refine ((contDiff_of_mem f).continuous.comp continuous_subtypeVal).prodMk (continuous_pi fun i => ?_)
    simp_rw [partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _)]
    exact (((contDiff_of_mem f).continuous_fderiv one_ne_zero).comp continuous_subtypeVal).clm_apply continuous_const⟩
  map_add' f g := ContinuousMap.ext fun x => Prod.ext rfl (funext fun i => by
    change partialDerivR4 i (f.1 + g.1) x = partialDerivR4 i f.1 x + partialDerivR4 i g.1 x
    rw [partialDerivR4_eq_fderiv_apply ((hasFDerivAt_of_mem f _).add (hasFDerivAt_of_mem g _)), partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _), partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem g _)]
    rfl)
  map_smul' c f := by refine ContinuousMap.ext fun x => Prod.ext rfl (funext fun i => show partialDerivR4 i (c • f.1) x = c • partialDerivR4 i f.1 x from ?_); rw [partialDerivR4_eq_fderiv_apply ((hasFDerivAt_of_mem f _).const_smul c), partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _)]; rfl
theorem firstJet_norm (f : c1Supported W) : ‖firstJet W f‖ = ‖f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (c1_norm_nonneg f)).mpr fun x => (max_le (abs_apply_le_norm f x) ((pi_norm_le_iff_of_nonneg (c1_norm_nonneg f)).mpr fun i => abs_partialDeriv_le_norm f i x))) ?_
  have h (x : W) := (firstJet W f).norm_coe_le_norm x; refine norm_le_of_pointwise f (fun x => ?_) (fun i x => ?_)
  · open Classical in refine if hx : x ∈ W then (le_max_left _ _).trans (h ⟨x,hx⟩) else ?_
    rw [image_eq_zero_of_notMem_tsupport fun e => hx (f.2.2 e),abs_zero]; exact norm_nonneg _
  · open Classical in refine if hx : x ∈ W then (norm_le_pi_norm ((firstJet W f) ⟨x,hx⟩).2 i).trans ((le_max_right _ _).trans (h ⟨x,hx⟩)) else ?_
    rw [partialDerivR4_eq_fderiv_apply (hasFDerivAt_of_mem f _), fderiv_of_notMem_tsupport ℝ (fun e => hx (f.2.2 e))]; simp
end Members
theorem c1Core (W : Compacts (Fin 4 → ℝ)) : NormedSpace.Core ℝ (c1Supported W) where
  norm_nonneg := c1_norm_nonneg
  norm_smul c f := by simp only [← firstJet_norm, map_smul, norm_smul]
  norm_triangle f g := by simpa only [← map_add, firstJet_norm] using norm_add_le (firstJet W f) (firstJet W g)
  norm_eq_zero_iff f := ⟨fun h => Subtype.ext (funext fun x => abs_nonpos_iff.mp ((abs_apply_le_norm f x).trans h.le)), by rintro rfl; rw [← firstJet_norm,map_zero,norm_zero]⟩
/-- The uniform C¹ topology on this space differs from pointwise convergence. -/ def Supported (W : Compacts (Fin 4 → ℝ)) : Type := ↥(c1Supported W)
variable (W : Compacts (Fin 4 → ℝ)) in
instance : AddCommGroup (Supported W) := inferInstanceAs (AddCommGroup (c1Supported W))
instance {W : Compacts (Fin 4 → ℝ)} : Module ℝ (Supported W) := inferInstanceAs (Module ℝ (c1Supported W))
instance {W : Compacts (Fin 4 → ℝ)} : Norm (Supported W) := inferInstanceAs (Norm (c1Supported W))
instance instGroup (W : Compacts (Fin 4 → ℝ)) : NormedAddCommGroup (Supported W) := NormedAddCommGroup.ofCore (show NormedSpace.Core ℝ (Supported W) from c1Core W)
instance instSpace (W : Compacts (Fin 4 → ℝ)) : NormedSpace ℝ (Supported W) := NormedSpace.ofCore (show NormedSpace.Core ℝ (Supported W) from c1Core W)
def jetEmbedding (W : Compacts (Fin 4 → ℝ)) : Supported W →ₗᵢ[ℝ] C(W, ℝ × (Fin 4 → ℝ)) := ⟨firstJet W, firstJet_norm⟩
instance separableSpace_supported (W : Compacts (Fin 4 → ℝ)) : SeparableSpace (Supported W) := (jetEmbedding W).isometry.isEmbedding.separableSpace
theorem norm_sub_le_two_mul_dist {W : Compacts (Fin 4 → ℝ)} (h : c1Supported W) (x y : Fin 4 → ℝ) : ‖(h : (Fin 4 → ℝ) → ℝ) x - (h : (Fin 4 → ℝ) → ℝ) y‖ ≤ 2 * ‖h‖ * euclidDistR4 x y := ReflectionPositivity.ApproximatingSequences.BoundedOfLimits.norm_sub_le_two_mul_c1NormR4 (f := (h : (Fin 4 → ℝ) → ℝ)) ⟨contDiff_of_mem h, hasCompactSupport_of_mem h⟩ x y
/-- Both the values and the derivatives converge uniformly on all of space. -/ instance instComplete (W : Compacts (Fin 4 → ℝ)) : CompleteSpace (Supported W) := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv => ?_; let u : ℕ → c1Supported W := v; have hC : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, ‖u a - u b‖ < ε := (by simpa only [dist_eq_norm] using! Metric.cauchySeq_iff.1 hv); let F : ℕ → (Fin 4 → ℝ) → ℝ := fun k => (u k : (Fin 4 → ℝ) → ℝ); have hFd (k y) : HasFDerivAt (F k) (fderiv ℝ (F k) y) y := hasFDerivAt_of_mem (u k) y; have hD (a) (b) (y) : ‖fderiv ℝ (F a) y - fderiv ℝ (F b) y‖ ≤ 4 * ‖u a - u b‖ := by have hn := c1_norm_nonneg (u a - u b); refine (show HasFDerivAt ((u a - u b : c1Supported W) : (Fin 4 → ℝ) → ℝ) (fderiv ℝ (F a) y - fderiv ℝ (F b) y) y from (hFd a y).sub (hFd b y)).le_of_lipschitz (C := ⟨4 * ‖u a - u b‖, by positivity⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_); rw [dist_eq_norm, dist_eq_norm]; exact (norm_sub_le_two_mul_dist (u a - u b) x y).trans (by exact (mul_le_mul_of_nonneg_left (Parametrix.UnitKernelSupport.euclidNormVec_le_two_mul_norm _) (mul_nonneg (by norm_num) hn)).trans_eq (by change _ = (4 * ‖u a - u b‖) * ‖x - y‖; ring))
  obtain ⟨f, tf⟩ := exists_uniform_limit_of_uniformCauchy F (fun ε hε => by
    obtain ⟨N, hN⟩ := hC ε hε
    exact ⟨N, fun a ha b hb x => (abs_apply_le_norm (u a - u b) x).trans (hN a ha b hb).le⟩)
  obtain ⟨L, tL⟩ := exists_uniform_limit_of_uniformCauchy (fun k y => fderiv ℝ (F k) y) <| by intro δ hδ; obtain ⟨M, hM⟩ := hC (δ / 4) (div_pos hδ four_pos); exact ⟨M, fun m hm n hn z => (hD m n z).trans (by linarith [(hM m hm n hn).le])⟩
  have hpt : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (f x)) := tf.tendsto_at; have hφ : ∀ y, HasFDerivAt f (L y) y := hasFDerivAt_of_tendstoUniformly tL hFd hpt
  have hLc : Continuous L := tL.continuous <| Frequently.of_forall fun k => (contDiff_of_mem (u k)).continuous_fderiv (by norm_num)
  have hC1 : IsC1R4 f := (by have hfd : fderiv ℝ f = L := funext fun y => (hφ y).fderiv; exact contDiff_one_iff_fderiv.mpr ⟨fun y => (hφ y).differentiableAt, hfd ▸ hLc⟩); have hsupp : tsupport f ⊆ W := (by refine closure_minimal (fun x hx => ?_) W.isCompact.isClosed; by_contra hxW; have h0 (k) : F k x = 0 := image_eq_zero_of_notMem_tsupport fun hk => hxW ((mem_c1Supported.mp (u k).2).2 hk); exact hx (tendsto_nhds_unique (hpt x) (show Tendsto (fun k => F k x) atTop (𝓝 0) by simp [h0]))); have hfV : f ∈ c1Supported W := mem_c1Supported.mpr ⟨hC1, hsupp⟩; let z : Supported W := (⟨f,hfV⟩ : c1Supported W); refine ⟨z, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  simp only [dist_eq_norm]; change ∀ᶠ a in atTop, ‖u a - ⟨f, hfV⟩‖ < ε
  have hε2 := half_pos hε
  filter_upwards [Metric.tendstoUniformly_iff.1 tf _ hε2, Metric.tendstoUniformly_iff.1 tL _ hε2]
    with a hP hQ
  exact lt_of_le_of_lt (norm_le_of_pointwise _ (fun x => (by have hb := (hP x).le; rwa [dist_comm, dist_eq_norm] at hb)) (fun i x => (by have hb := (hQ x).le; rw [dist_comm, dist_eq_norm] at hb; rw [partialDerivR4_eq_fderiv_apply (show HasFDerivAt ((u a - ⟨f, hfV⟩ : c1Supported W) : (Fin 4 → ℝ) → ℝ) (fderiv ℝ (F a) x - L x) x from (hFd a x).sub (hφ x))]; have hle := (fderiv ℝ (F a) x - L x).le_opNorm (Pi.single i 1); rw [Pi.norm_single, norm_one, mul_one] at hle; exact hle.trans hb))) (half_lt_self hε)
end YangMills.Construction.C1Banach  end  section  open Filter Set TopologicalSpace  namespace YangMills.Construction.AdmissibleConstants.DiagonalSubsequence  variable {P : Type} [MetricSpace P]
noncomputable def ballUnion [ProperSpace P] [Nonempty P] (T : Finset (ℕ × ℕ)) : Set P := ⋃ p ∈ T, Metric.closedBall (denseSeq P p.1) (1 / ((p.2 : ℝ) + 1))
theorem isCompact_ballUnion [ProperSpace P] [Nonempty P] (T : Finset (ℕ × ℕ)) : IsCompact (ballUnion (P := P) T) := T.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
theorem exists_ballUnion_cover [ProperSpace P] [Nonempty P] {K : Set P} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) : ∃ T, K ⊆ ballUnion T ∧ ∀ y ∈ ballUnion T, ∃ x ∈ K, dist y x < δ := by obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ); have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := (by positivity); have hx (x : P) : ∃ a : ℕ, dist x (denseSeq P a) < 1 / ((m : ℝ) + 1) := (denseRange_denseSeq P).exists_dist_lt x hr; choose a ha using hx; obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball (denseSeq P (a x)) (1 / ((m : ℝ) + 1))) fun x _ => Metric.isOpen_ball.mem_nhds (ha x); classical refine ⟨t.image fun x => (a x, m), fun y hy => ?_, fun y hy => ?_⟩; · { obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hy); exact mem_iUnion₂.2 ⟨(a x, m), Finset.mem_image_of_mem _ hxt, Metric.ball_subset_closedBall hyx⟩ }; · { obtain ⟨p, hp, hy'⟩ := mem_iUnion₂.1 hy; obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hp; refine ⟨x, htK x hxt, ?_⟩; have h₁ : dist y (denseSeq P (a x)) ≤ 1 / ((m : ℝ) + 1) := hy'; have h₂ := ha x; rw [dist_comm] at h₂; linarith [dist_triangle y (denseSeq P (a x)) x] }
end YangMills.Construction.AdmissibleConstants.DiagonalSubsequence  end  section  open Filter Function Topology  namespace YangMills.Construction.ReflectionPositivity.LimitContinuity  open YangMills.Construction.InfiniteLattice YangMills.Construction.SeparatedTuples
private theorem componentAt_eq (Y : SepTuple) {i : ℕ} (hi : i < Y.1.length) : Y.componentAt i = Y.1[i] := List.getD_eq_getElem _ _ hi
private theorem componentAt_isC1c (Y : SepTuple) {i : ℕ} (hi : i < Y.1.length) : IsC1c (Y.componentAt i) := (componentAt_eq Y hi).symm ▸ Y.2.1 _ (List.getElem_mem hi)
private theorem ofFn_componentAt (Y : SepTuple) {k : ℕ} (h : Y.size = k) : List.ofFn (fun i : Fin k => Y.componentAt i) = Y.1 := by subst k; exact (congrArg List.ofFn (show (fun i : Fin Y.size => Y.componentAt i) = Y.1.get from funext fun i => componentAt_eq Y i.isLt)).trans (List.ofFn_get Y.1)
open TestFunctions (c1Supported)  open TopologicalSpace (Compacts)
private theorem isDisjointlySupported_ofFn {k : ℕ} {O : Fin k → Compacts AmbientSpace} (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j))) (f : (i : Fin k) → c1Supported (O i)) : IsDisjointlySupported (List.ofFn fun i => (f i : RealValued)) := by exact ⟨fun g hg => (by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hg; exact ⟨(f i).2.1, (O i).isCompact.of_isClosed_subset (isClosed_tsupport _) (f i).2.2⟩), List.pairwise_ofFn.2 fun i j hij => (Disjoint.mono (f i).2.2 (f j).2.2 (hd (ne_of_lt hij)))⟩
private noncomputable def multilinearOfEntrywise {σ : TupleFunctional} (hσ : σ.IsEntrywiseLinear) {k : ℕ} (O : Fin k → Compacts AmbientSpace) (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j))) : MultilinearMap (RingHom.id ℝ) (fun i => c1Supported (O i)) ℝ := by
  let T : ((i : Fin k) → c1Supported (O i)) → SepTuple := fun f => ⟨List.ofFn fun i => (f i : RealValued), isDisjointlySupported_ofFn hd f⟩
  have linear [DecidableEq (Fin k)] (m : (i : Fin k) → c1Supported (O i)) (i : Fin k) (x y : c1Supported (O i))
    (a b : ℝ) : σ (T (update m i (a • x + b • y))) = a * σ (T (update m i x)) + b * σ (T (update m i y)) := by
    refine hσ k i a b _ _ _ (isDisjointlySupported_ofFn hd (update m i x)) (isDisjointlySupported_ofFn hd (update m i y)) (isDisjointlySupported_ofFn hd (update m i (a • x + b • y))) ?_ ?_ ?_; · { intro j hj; rw [update_of_ne hj, update_of_ne hj] }; · { rw [update_self, update_self, update_self]; rfl }; · { intro j hj; rw [update_of_ne hj, update_of_ne hj] }
  exact { toFun := fun f => σ (T f), map_update_add' := fun m i x y => by simpa using linear m i x y 1 1
          map_update_smul' := fun m i c x => by simpa using linear m i x x c 0 }
noncomputable def onSupports {F : TupleFunctional} (hm : F.IsEntrywiseLinear) {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise (fun i j => Disjoint (O i : Set AmbientSpace) (O j))) : MultilinearMap (RingHom.id ℝ) (fun i => C1Banach.Supported (O i)) ℝ := multilinearOfEntrywise hm O hd
theorem isAdmissiblyContinuous_of_continuous (F : TupleFunctional) (hm : F.IsEntrywiseLinear) (hC : ∀ {n : ℕ} (O : Fin n → Compacts AmbientSpace) (hd : Pairwise fun i j => Disjoint (O i : Set AmbientSpace) (O j)), Continuous (onSupports hm O hd)) : F.IsAdmissiblyContinuous := by
  classical
  rintro r₀ s X ⟨-, hlen, A, hAc, hAd, hsup, hconv⟩; let O (i : Fin X.size) : Compacts AmbientSpace := ⟨A i, hAc i⟩; let Φ := onSupports hm O hAd; let w (i : Fin X.size) : C1Banach.Supported (O i) := ⟨X.componentAt i, (componentAt_isC1c X i.2).1, Set.subset_union_right.trans (hsup r₀ le_rfl i)⟩; have hi (r) (hr : r₀ ≤ r) (i : Fin X.size) : i.val < (s r).1.length := lt_of_lt_of_eq i.isLt (hlen r hr).symm
  let v (r : ℕ) (i : Fin X.size) : C1Banach.Supported (O i) := if hr : r₀ ≤ r then
      ⟨(s r).componentAt i, (componentAt_isC1c (s r) (hi r hr i)).1, Set.subset_union_left.trans (hsup r hr i)⟩
    else w i
  have hv' (r) (hr : r₀ ≤ r) (i : Fin X.size) : ((show c1Supported (O i) from v r i) : RealValued) = (s r).componentAt i := by have h : v r i = (⟨(s r).componentAt i, (componentAt_isC1c (s r) (hi r hr i)).1, Set.subset_union_left.trans (hsup r hr i)⟩ : c1Supported (O i)) := dite_eq_left hr; exact congrArg (fun x : c1Supported (O i) => x.1) h
  have evaluate (z : ∀ i, c1Supported (O i)) (Y : SepTuple) (h : List.ofFn (fun i => (z i : RealValued)) = Y.1) : Φ z = F Y := congrArg F (show (⟨_, isDisjointlySupported_ofFn (O := O) hAd z⟩ : SepTuple) = Y from Subtype.ext h)
  have hw := evaluate w X (ofFn_componentAt X rfl); have hΦ : Continuous Φ := hC O hAd
  have ht := (hΦ.tendsto _).comp (show Tendsto v atTop (𝓝 w) by
    refine tendsto_pi_nhds.mpr fun i => tendsto_iff_norm_sub_tendsto_zero.mpr ((hconv i).congr' ?_); filter_upwards [eventually_ge_atTop r₀] with r hr
    rw [← hv' r hr i]; rfl); rw [hw] at ht
  refine ht.congr' ?_; filter_upwards [eventually_ge_atTop r₀] with r hr; exact evaluate (v r) (s r) (by simp only [hv' r hr]; exact ofFn_componentAt (s r) (hlen r hr))
