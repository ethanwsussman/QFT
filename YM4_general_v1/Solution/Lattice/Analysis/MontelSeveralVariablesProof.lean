import Solution.Lattice.Coordinates.CovariantAdjointsBySummationByParts  import Solution.Response.Frames.EntryBoundOfASymmetricSystem  set_option autoImplicit false
section  open Filter Topology  namespace YangMills.Construction.Analytic
theorem holomorphicFixedPointProperty_holds : HolomorphicFixedPointProperty := fun m k Y Φ Ω R hR hΩ hdef han h0 hlip => by
  have hcont : Continuous Y := continuousOn_univ.mp (Y.convexOn.continuousOn isOpen_univ); obtain ⟨c, _, hc, _, hlow⟩ : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ t, c * ‖t‖ ≤ Y t ∧ Y t ≤ C * ‖t‖ := by
    simpa only [zero_add, pow_one] using FinitePowerEstimates.bounds_of_positive_homogeneous 0
      hcont (fun t ht => lt_of_le_of_ne (apply_nonneg Y t) fun he => ht (hdef t he.symm))
      (fun s t hs => by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs, zero_add, pow_one])
  let x (n : ℕ) (z : Fin k → ℂ) := (fun t => Φ (t, z))^[n] 0; have hx (n z) : x (n + 1) z = Φ (x n z, z) := Function.iterate_succ_apply' _ _ _
  let Δ (n : ℕ) (z : Fin k → ℂ) := x (n + 1) z - x n z
  have hzero : Y 0 ≤ R := (map_zero Y).le.trans hR.le
  -- One invariant controls the domain, analyticity, contraction and every invariant set.
  have iter (z) (hz : z ∈ Ω) (n : ℕ) : Y (x n z) ≤ R ∧ AnalyticAt ℂ (x n) z ∧ Y (Δ n z) ≤ (1/2)^n * (R/4) ∧ ∀ C : Set (Fin m → ℂ), 0 ∈ C → (∀ t ∈ C, Y t ≤ R → Φ (t,z) ∈ C) → x n z ∈ C := by
    induction n with
    | zero => exact ⟨hzero, analyticAt_const, by change Y (Φ (0,z) - 0) ≤ _; simpa using h0 z hz, fun _ hc _ => hc⟩
    | succ n ih =>
      have hb : Y (x (n+1) z) ≤ R := by have hd := hlip z hz (x n z) 0 ih.1 hzero; rw [sub_zero] at hd; have ht := map_add_le_add Y (Φ (x n z,z) - Φ (0,z)) (Φ (0,z)); rw [sub_add_cancel] at ht; rw [hx]; linarith [ih.1, h0 z hz]
      exact ⟨hb, (by rw [show x (n+1) = Φ ∘ (fun w => (x n w,w)) from funext (hx n)]; exact (han z hz _ ih.1).comp (f := fun w => (x n w,w)) (ih.2.1.prod analyticAt_id)), (by have hd := hlip z hz _ _ hb ih.1; rw [← hx, ← hx] at hd; exact hd.trans ((mul_le_mul_of_nonneg_left ih.2.2.1 (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring))), fun C hc f => (hx n z).symm ▸ f _ (ih.2.2.2 C hc f) ih.1⟩
  let w z := ∑' n, Δ n z; have hu : TendstoUniformlyOn x w atTop Ω := (by have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right (R / 4 / c); have hb (n) (z) (hz : z ∈ Ω) : ‖Δ n z‖ ≤ (1 / 2) ^ n * (R / 4 / c) := (by rw [← mul_div_assoc, le_div_iff₀ hc, mul_comm]; exact (hlow _).1.trans ((iter z hz n).2.2.1)); exact (tendstoUniformlyOn_tsum_nat hs hb).congr (Eventually.of_forall fun n z _ => (Finset.sum_range_sub (fun i => x i z) n).trans (sub_zero _))); have hw := Coordinates.ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_limit hΩ (fun n => (show AnalyticOnNhd ℂ (x n) Ω from fun z hz => (iter z hz n).2.1).differentiableOn) hu.tendstoLocallyUniformlyOn; refine ⟨w, fun z hz => ?_⟩; have ht := hu.tendsto_at hz; have hb := le_of_tendsto ((hcont.tendsto _).comp ht) (Eventually.of_forall fun n => (iter z hz n).1); refine ⟨hw z hz, (by have hs : Tendsto (fun n => x (n + 1) z) atTop (𝓝 (w z)) := ht.comp (tendsto_add_atTop_nat 1); exact tendsto_nhds_unique (((han z hz (w z) hb).continuousAt).tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)) (hs.congr (fun n => hx n z))), hb, fun C hC hC0 hinv => ?_⟩
  · exact hC.mem_of_tendsto ht (Eventually.of_forall fun n => (iter z hz n).2.2.2 C hC0 hinv)
end YangMills.Construction.Analytic  end  section  open Filter Set Topology  namespace YangMills.Construction.ComplexAnalysis.Montel  open YangMills.Construction.Coordinates  variable {n : ℕ}  open scoped UniformConvergence
/-- Schwarz gives equicontinuity on the open set. Arzelà–Ascoli in the compact-open topology supplies a locally uniformly convergent subsequence. -/ theorem exists_holomorphic_subseq {O : Set (ComplexCoordinates n)} (hO : IsOpen O) (f : ℕ → ComplexCoordinates n → ℂ) (hf : ∀ j, ComplexCoordinates.IsHolomorphicIn (N' := 1) O fun z _ => f j z) {M : ℝ} (hM : ∀ j, ∀ z ∈ O, ‖f j z‖ ≤ M) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ComplexCoordinates n → ℂ, ComplexCoordinates.IsHolomorphicIn (N' := 1) O (fun z _ => g z) ∧ ∀ z ∈ O, Tendsto (fun l => f (φ l) z) atTop (𝓝 (g z)) := by
  classical
  letI : LocallyCompactSpace O := hO.locallyCompactSpace; let F : ℕ → C(O, ℂ) := fun j => ⟨fun z => f j z, (continuousOn_pi.1 (hf j).2.1 0).domRestrict⟩; have hE : Equicontinuous (fun g : range F => (g.val : O → ℂ)) := fun x => Metric.equicontinuousAt_iff.mpr fun ε hε => by obtain ⟨δ,hδ,hvar⟩ := ComplexCoordinates.variation_lt_of_bounded hO x.2 M hε; exact ⟨δ,hδ,fun z hz => by rintro ⟨_, j, rfl⟩; rw [dist_comm]; exact hvar _ (hf j) (hM j) z hz⟩
  obtain ⟨g, -, φ, hφ, hg⟩ := (show IsCompact (closure (range F)) by
    letI : T2Space (O →ᵤ[{K | IsCompact K}] ℂ) := UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := fun g : C(O, ℂ) => (g : O → ℂ)) (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => hE.equicontinuousOn K) ?_
    refine fun _ _ x _ => ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, ?_⟩; rintro _ ⟨j, rfl⟩
    change f j x ∈ Metric.closedBall 0 M; simpa using hM j x x.2).tendsto_subseq (x := F) fun j => subset_closure (mem_range_self j)
  let G (z : ComplexCoordinates n) := if hz : z ∈ O then g ⟨z,hz⟩ else 0; have hlim : TendstoLocallyUniformlyOn (fun l => f (φ l)) G atTop O := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, show G ∘ ((↑) : O → ComplexCoordinates n) = (g : O → ℂ) from funext fun z => dif_pos z.2]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hg
  have hd (j) := (ComplexCoordinates.HolomorphicDifferentiable.holomorphicIn_scalar_iff.mp (hf (φ j))).2; have ha := ComplexCoordinates.PowerSeriesHolomorphy.analyticOnNhd_of_limit hO hd hlim; exact ⟨φ, hφ, G, ComplexCoordinates.HolomorphicDifferentiable.holomorphicIn_scalar_iff.mpr ⟨hO, ha.differentiableOn⟩, fun _ hz => hlim.tendsto_at hz⟩
