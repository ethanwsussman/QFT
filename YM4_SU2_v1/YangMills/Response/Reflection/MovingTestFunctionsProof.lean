import YangMills.Continuum.Spectrum.NormsReflectionsCubesAndLatticesOfFourSpace
import YangMills.Response.Reflection.FactsOnSeparatedTuplesOfFourSpaceProof
open Filter Function Metric Set Topology
namespace YangMills.Construction.ReflectionPositivity.MovingTests
open YangMills.Construction.ReflectionPositivity.EuclidIsometry
open SeparatedTuples (TendstoAdmissibly)
open SeparatedTuples.SepTuple (componentAt juxt juxt_val)
open YangMills.Construction.TestFunctions (partialDerivR4 c1NormR4 uniformNorm IsC1R4)
private noncomputable def translateFn (u : Space) (g : ScalarField) : ScalarField := fun x => g (x - u)
private theorem translateFn_zero (g : ScalarField) : translateFn 0 g = g := funext fun x => by simp [translateFn]
private theorem translateFn_split (a b : Space) (g : ScalarField) :
    translateFn a g = translateFn (a - b) (translateFn b g) := funext fun x => by
  simp only [translateFn]; congr 1; abel
private theorem tsupport_translateFn_subset {u : Space} {δ : ℝ} (g : ScalarField) (hu : ‖u‖ ≤ δ) :
    tsupport (translateFn u g) ⊆ cthickening δ (tsupport g) := by
  refine closure_minimal (fun x hx => ?_) isClosed_cthickening
  exact mem_cthickening_of_dist_le x (x - u) δ _ (subset_tsupport g hx) (by simpa [dist_eq_norm] using hu)
/-- Translation is uniformly continuous in the function and all first partials. -/
theorem eventually_translation_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
    (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (v : Space) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ u in 𝓝 v, (∀ x,
    ‖g (x - u) - g (x - v)‖ ≤ ε) ∧ ∀ i x, ‖partialDerivR4 i ((fun y => g (y - u)) - (fun y => g (y - v))) x‖ ≤ ε := by
  have shift {f : Space → E} (hc : Continuous f) (hk : HasCompactSupport f) :
      ∀ᶠ u in 𝓝 v, ∀ x, ‖f (x - u) - f (x - v)‖ ≤ ε := by
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 (hk.uniformContinuous_of_continuous hc) ε hε
    filter_upwards [Metric.ball_mem_nhds v hδ] with u hu x
    rw [← dist_eq_norm]; exact (H (show dist (x - u) (x - v) < δ by rwa [dist_sub_left])).le
  have hder (i : Fin 4) := shift
    ((hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := Pi.single i (1 : ℝ)))) (hs.fderiv_apply ℝ _)
  filter_upwards [shift hg.continuous hs, eventually_all.2 hder] with u h0 h1
  refine ⟨h0, fun i x => ?_⟩
  have hd (z : Space) : HasFDerivAt (fun y => g (y - z)) (fderiv ℝ g (x - z)) x :=
    (hasFDerivAt_comp_sub z).2 ((hg.differentiable one_ne_zero) _).hasFDerivAt
  change ‖lineDeriv ℝ ((fun y => g (y - u)) - (fun y => g (y - v))) x (Pi.single i 1)‖ ≤ ε
  rw [(((hd u).sub (hd v)).hasLineDerivAt _).lineDeriv]; exact h1 i x
private theorem tendsto_c1NormR4_translateFn_sub {g : ScalarField} (hg : IsC1R4 g) (hs : HasCompactSupport g) :
    Tendsto (fun u : Space => c1NormR4 (translateFn u g - g)) (𝓝 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun u => ?_, fun a ha => ?_⟩
  · exact ha.trans_le (le_max_of_le_left (Real.iSup_nonneg fun _ => norm_nonneg _))
  · filter_upwards [eventually_translation_bounds hg hs 0 (half_pos ha)] with u hu
    simp only [sub_zero] at hu
    exact lt_of_le_of_lt (max_le (ciSup_le hu.1) (ciSup_le fun i => ciSup_le (hu.2 i))) (half_lt_self ha)
private theorem admissiblyTendsto_of_translates (G : Tuple) (s : ℕ → Tuple) (u : ℕ → ℕ → Space) (hu : ∀ i,
    Tendsto (u i) atTop (𝓝 0)) (r₂ : ℕ) (hlen : ∀ r, r₂ ≤ r → (s r).size = G.size) (hs : ∀ r, r₂ ≤ r → ∀ i, i <
    G.size → componentAt (s r) i = translateFn (u i r) (componentAt G i)) : ∃ r₀ : ℕ, TendstoAdmissibly r₀ s G := by
  have hget (i : Fin G.size) : componentAt G i = G.1[(i : ℕ)]'i.2 := List.getD_eq_getElem _ _ i.2
  have hC (i : Fin G.size) : SeparatedTuples.IsC1c (componentAt G i) := by
    rw [hget i]; exact G.2.1 _ (List.getElem_mem i.2)
  have hlt : ∀ i j : Fin G.size, i < j →
      Disjoint (tsupport (componentAt G i)) (tsupport (componentAt G j)) := fun i j hij => by
    rw [hget i, hget j]; exact List.pairwise_iff_getElem.1 G.2.2 i j i.2 j.2 hij
  have hdisj : ∀ i j : Fin G.size, i ≠ j → Disjoint (tsupport (componentAt G i)) (tsupport (componentAt G j)) :=
    fun i j hij => (lt_or_gt_of_ne hij).elim (fun h => hlt i j h) (fun h => (hlt j i h).symm)
  obtain ⟨δ, hδ0, hδ⟩ := SeparatedTuplesR4.exists_disjoint_cthickenings
    (fun i => (hC i).2) (fun ⦃i j⦄ => hdisj i j)
  have hsmall : ∀ᶠ r in atTop, ∀ i : Fin G.size, ‖u i r‖ ≤ δ :=
    eventually_all.2 fun i => (hu i).norm.eventually_le_const (by simpa using hδ0)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop 1))
  refine ⟨max r₂ R, (hR _ (le_max_right _ _)).2, fun n hn => hlen n ((le_max_left _ _).trans hn),
    fun i => cthickening δ (tsupport (componentAt G i)), fun i => (hC i).2.cthickening,
    fun _ _ hij => hδ hij, fun n hn i => ?_, fun i => ?_⟩
  · rw [hs n ((le_max_left _ _).trans hn) i i.2]
    exact union_subset (tsupport_translateFn_subset _ ((hR n ((le_max_right _ _).trans hn)).1 i))
      (self_subset_cthickening _)
  · refine ((tendsto_c1NormR4_translateFn_sub (hC i).1 (hC i).2).comp (hu i)).congr' ?_
    filter_upwards [eventually_ge_atTop r₂] with n hn
    simp only [comp_apply, hs n hn i i.2]
private theorem getD_map_translateFn (L : List ScalarField) (a : Space) (i : ℕ) :
    (L.map (translateFn a)).getD i 0 = translateFn a (L.getD i 0) := List.getD_map L 0 (n := i) (translateFn a)
private theorem getD_append_map_translateFn_right (Y L : List ScalarField) (a b : Space) (i : ℕ) :
    (Y ++ L.map (translateFn a)).getD i 0 =
      translateFn (if i < Y.length then 0 else a - b) ((Y ++ L.map (translateFn b)).getD i 0) := by
  by_cases hi : i < Y.length
  · rw [if_pos hi, translateFn_zero, List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
  · have hle : Y.length ≤ i := not_lt.1 hi
    rw [if_neg hi, List.getD_append_right _ _ _ _ hle, List.getD_append_right _ _ _ _ hle,
      getD_map_translateFn, getD_map_translateFn, ← translateFn_split]
private theorem push_translate_val (v : Space) (X : Tuple) :
    (push (translate v) X).1 = X.1.map (translateFn v) := by apply ReflectionPositivity.push_translate
private theorem eventually_concatenable_translate (X Y : Tuple) {w : ℕ → Space} {v : Space}
    (hw : Tendsto (fun r => w r - v) atTop (𝓝 0))
    (hY : Concatenable Y (push (translate v) X)) : ∀ᶠ r in atTop, Concatenable Y (push (translate (w r)) X) := by
  have hall : ∀ᶠ r in atTop, ∀ f ∈ {f | f ∈ Y.1}, ∀ h ∈ {h | h ∈ X.1},
      Disjoint (tsupport f) (tsupport (translateFn (w r) h)) := by
    refine (eventually_all_finite (List.finite_toSet Y.1)).2 fun f hf =>
      (eventually_all_finite (List.finite_toSet X.1)).2 fun h hh => ?_
    have hm : translateFn v h ∈ (push (translate v) X).1 := (push_translate_val v X).symm ▸ List.mem_map_of_mem hh
    have hd : Disjoint (tsupport (translateFn v h)) (tsupport f) := (hY f hf (translateFn v h) hm).symm
    obtain ⟨d, hd0, H⟩ := hd.exists_cthickenings (((push (translate v) X).2.1 _ hm).2) (isClosed_tsupport _)
    filter_upwards [hw.norm.eventually_le_const (show ‖(0 : Space)‖ < d by simpa using hd0)] with r hr
    rw [translateFn_split (w r) v h]
    exact (H.mono (tsupport_translateFn_subset _ hr) (self_subset_cthickening _)).symm
  filter_upwards [hall] with r hr f hf g hg
  rw [push_translate_val] at hg; obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hg; exact hr f hf h hh
theorem moving_tests : TranslatesTendsto := fun X w v hw Y hY => by
  simp only [push_translate_eq] at hY ⊢
  have hu : Tendsto (fun r => w r - v) atTop (𝓝 0) := by simpa using hw.sub_const v
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_concatenable_translate X Y hu hY)
  have hv (r) (hr : R ≤ r) : (juxt Y (push (translate (w r)) X)).1 = Y.1 ++ X.1.map (translateFn (w r)) := by
    rw [juxt_val (hR r hr), push_translate_val]
  have hg : (juxt Y (push (translate v) X)).1 = Y.1 ++ X.1.map (translateFn v) := by
    rw [juxt_val hY, push_translate_val]
  refine admissiblyTendsto_of_translates _ _
    (fun i r => if i < Y.1.length then 0 else w r - v) (fun i => ?_) R ?_ ?_
  · by_cases hi : i < Y.1.length
    · simp [hi]
    · simpa [hi] using hu
  · intro r hr; simp [SeparatedTuples.SepTuple.size, hv r hr, hg]
  · intro r hr i _; simp only [componentAt]
    rw [hv r hr, hg]; exact getD_append_map_translateFn_right _ _ _ _ _
end YangMills.Construction.ReflectionPositivity.MovingTests
