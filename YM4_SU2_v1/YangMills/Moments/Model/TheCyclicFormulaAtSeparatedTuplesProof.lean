import YangMills.Moments.Correlations.CenteredTestsOnToriProof
import YangMills.Moments.Correlations.FarLevelNearTheScale
import YangMills.StepBounds.TheClassesHaveMembersAtEveryScaleProof

open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace YangMills.Construction.TotalDensities
open TestFunctions CyclicFormula TopAux.NonemptyTestClasses

/-- An even cycle whose edges induce the same reflection has positive
kernel. This covers every pair and the collinear quartet. -/
theorem cycleKernel_pos_of_common_reflection {k : ℕ} [NeZero k] (hk : 2 ≤ k) (he : Even k)
    (σ : Equiv.Perm (Fin k)) (x : Fin k → EuclideanFourSpace) (hne : ∀ i j, i ≠ j → x i ≠ x j) (e : EuclideanFourSpace)
    (h : ∀ i, inversionMatrix (x (σ i) - x (σ (i+1))) = inversionMatrix e) : 0 < cycleKernel σ x := by
  have hI := inversionMatrix_properties
  refine mul_pos (Finset.prod_pos fun i _ => ?_) ?_
  · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr
      (hne _ _ (σ.injective.ne (MomentLaw.SharedEstimates.fin_ne_add_one hk i))))
    positivity
  · simp only [h, List.ofFn_const, List.prod_replicate]
    obtain ⟨m, hm⟩ := he; rw [hm, ← two_mul, pow_mul, sq, hI.2.1, one_pow, hI.2.2.2]; norm_num

private theorem dist_of_mem_scaledBump {r : ℝ} (hr : 0 < r) (v : EuclideanFourSpace) (x : Fin 4 → ℝ)
    (hx : x ∈ tsupport (scaledBump r v.ofLp)) : dist (WithLp.toLp 2 x : EuclideanFourSpace) v ≤ r / 16 :=
  (AmbientPoints.dist_toLp_eq_euclidNormVec x v.ofLp).trans_le (tsupport_scaledBump_subset hr _ hx)

/-- Positivity on a product of separated bump supports works for both the reference
pair and the smooth quartet witnessing non-Gaussianity. -/
theorem positive_bump_cycle {k : ℕ} [NeZero k] (hk : 2 ≤ k) (v : Fin k → EuclideanFourSpace) {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hsep : ∀ i j, i ≠ j → Disjoint (tsupport (scaledBump r (v i).ofLp))
    (tsupport (scaledBump r (v j).ofLp))) (hmem : (1 : Equiv.Perm (Fin k)) ∈ unorientedCyclicOrders k)
    (hpos : ∀ x ∈ Metric.closedBall v (r / 16), (∀ i j, i ≠ j → x i ≠ x j) → ∀ σ, 0 < cycleKernel σ x) :
    0 < cyclicMomentFormula k (fun i x => a * scaledBump r (v i).ofLp x.ofLp) := by
  let f (i : Fin k) := scaledBump r (v i).ofLp
  let w (x : Fin k → EuclideanFourSpace) := ∏ i, a * f i (x i).ofLp
  have heval (i : Fin k) : Continuous (fun x : Fin k → EuclideanFourSpace => WithLp.ofLp (x i)) :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_apply i)
  have hw : Continuous w := continuous_finsetProd _ fun i _ =>
    continuous_const.mul ((scaledBump_contDiff r _).continuous.comp (heval i))
  have hs (x) (hx : x ∈ tsupport w) (i) : WithLp.ofLp (x i) ∈ tsupport (f i) := by
    suffices h : tsupport w ⊆ (fun y : Fin k → EuclideanFourSpace => WithLp.ofLp (y i)) ⁻¹' tsupport (f i) from h hx
    refine closure_minimal (fun y hy => subset_tsupport (f i) ?_) ((isClosed_tsupport _).preimage (heval i))
    exact fun h => hy (Finset.prod_eq_zero (Finset.mem_univ i) (mul_eq_zero_of_right a h))
  have hball : tsupport w ⊆ Metric.closedBall v (r / 16) := by
    refine @fun x hx => Metric.mem_closedBall.2 ((dist_pi_le_iff (by positivity : 0 ≤ r / 16)).2 fun i => ?_)
    simpa only [WithLp.toLp_ofLp] using dist_of_mem_scaledBump hr (v i) _ (hs x hx i)
  have hne (x) (hx : x ∈ tsupport w) (i j) (hij : i ≠ j) : x i ≠ x j :=
    fun h => Set.disjoint_left.1 (hsep i j hij) (hs x hx i) (h.symm ▸ hs x hx j)
  have hcompact : HasCompactSupport w := (isCompact_closedBall v _).of_isClosed_subset (isClosed_tsupport _) hball
  have hint (σ : Equiv.Perm (Fin k)) : 0 < ∫ x, w x * cycleKernel σ x := by
    have hc : Continuous (fun x => w x * cycleKernel σ x) := continuous_of_tsupport fun x hx => hw.continuousAt.mul
      (cyclicKernel_continuousAt hk σ x (hne x (tsupport_mul_subset_left (f := w) (g := cycleKernel σ) hx)))
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := v)
      (hcompact.mul_right (f' := cycleKernel σ)) ?_ ?_
    · intro x; by_cases hz : w x = 0
      · simp [hz]
      have hx := subset_tsupport w hz
      exact mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg ha.le (scaledBump_nonneg _ _ _))
        (hpos x (hball hx) (hne x hx) σ).le
    · have hv : w v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
        mul_ne_zero ha.ne' (by rw [show f i (v i).ofLp = 1 from scaledBump_self _ _]; norm_num)
      have hx := subset_tsupport w hv; exact mul_ne_zero hv (hpos v (hball hx) (hne v hx) σ).ne'
  exact mul_pos (by split_ifs <;> norm_num) (Finset.sum_pos (fun σ _ => hint σ) ⟨1, hmem⟩)

attribute [local irreducible] cycleKernel cyclicMomentFormula in
/-- Non-Gaussianity only needs one smooth quartet. The cycle integrand is positive
at four distinct points on a line, and remains positive on a product neighborhood. -/
theorem exists_smooth_positive_four_cycle :
    ∃ X : TestSpaces.SepTupleOfCard 4, (∀ i, ContDiff ℝ ∞ (X.1 i)) ∧ 0 < shortDistanceLimit X.1 := by
  classical
  let e : EuclideanFourSpace := EuclideanSpace.single 0 1; have he : ‖e‖ = 1 := by simp [e]
  let v (i : Fin 4) : EuclideanFourSpace := (i.val : ℝ) • e
  have hdist (i j : Fin 4) (hij : i ≠ j) : 1 ≤ dist (v i) (v j) := by
    have hval : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
    rw [dist_eq_norm]; change 1 ≤ ‖(i.val : ℝ) • e - (j.val : ℝ) • e‖
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs hval
  have hne (i j : Fin 4) (hij : i ≠ j) : v i ≠ v j := dist_pos.mp (zero_lt_one.trans_le (hdist i j hij))
  have hpos : ∀ᶠ w in 𝓝 v, ∀ σ : Equiv.Perm (Fin 4), 0 < cycleKernel σ w := by
    refine eventually_all.2 fun σ =>
      (cyclicKernel_continuousAt (by decide : 2 ≤ 4) σ v hne).eventually
        (Ioi_mem_nhds (cycleKernel_pos_of_common_reflection (by decide) (by decide) σ v hne e (fun i => ?_)))
    unfold v; rw [← sub_smul]; apply inversionMatrix_properties.2.2.1
    have hi := σ.injective.ne (MomentLaw.SharedEstimates.fin_ne_add_one (by decide) i)
    exact sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hi)
  obtain ⟨δ, hδ, hδpos⟩ := Metric.eventually_nhds_iff.1 hpos
  let r : ℝ := min δ 1; have hr : 0 < r := lt_min hδ one_pos
  let f (i : Fin 4) := scaledBump r (WithLp.ofLp (v i))
  have hf (i : Fin 4) : ContDiff ℝ ∞ (f i) := scaledBump_contDiff _ _
  have hsep (i j : Fin 4) (hij : i ≠ j) : Disjoint (tsupport (f i)) (tsupport (f j)) := by
    refine Set.disjoint_left.2 fun x hi hj => ?_
    linarith only [hdist i j hij, dist_triangle_left (v i) (v j) (WithLp.toLp 2 x),
      dist_of_mem_scaledBump hr (v i) x hi, dist_of_mem_scaledBump hr (v j) x hj, min_le_right δ 1]
  let X : TestSpaces.SepTupleOfCard 4 := ⟨f,
    ⟨fun i => ⟨(hf i).of_le (by simp), scaledBump_hasCompactSupport hr _, subset_univ _⟩,
      fun _ _ hij => hsep _ _ hij⟩⟩
  refine ⟨X, hf, ?_⟩
  have hp := positive_bump_cycle (by norm_num : 2 ≤ 4) v hr one_pos hsep
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by change (1 : Fin 4) ≤ -1; decide⟩)
    (fun x hx _ => hδpos (y := x) ((Metric.mem_closedBall.1 hx).trans_lt
      (by dsimp [r]; linarith only [min_le_left δ (1 : ℝ), hδ])))
  simp only [one_mul] at hp; exact hp

end YangMills.Construction.TotalDensities
