import YangMills.Polymers.Contours.BondInCoordinates
import YangMills.Polymers.Contours.MovesOfAField
import YangMills.Polymers.Contours.AdmissionReadsVOnItsHullProof
open scoped Quaternion
namespace YangMills.Construction.StepSettings
open BlockAverages LumpContours ColdStepAtMirrorFrames TorusFields TorusLumps FieldMoves
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def ChartSetting.densityAt (s : ChartSetting R n) (W : TorusField (n * R.params.side)) : ℝ :=
  ∑ y, R.siteDensity (n * R.params.side) y W s.support s.labelling
theorem ChartSetting.totalDensity_eq_densityAt (s : ChartSetting R n) (η : FreeCoords s.free) :
    s.totalDensity η = s.densityAt (s.field η) := TorusLumps.sum_sitesInBlocks_univ _
structure ChartSetting.IsNear (s : ChartSetting R n) (θ : ℝ) (W : TorusField (n * R.params.side)) : Prop where
  torusHotLumps_eq : torusHotLumps R.params W = torusHotLumps R.params s.fine
  eq_off_free : ∀ x i, (x, i) ∉ s.free → W x i = s.fine x i
  curvature_lt : ∀ b ∈ s.free, ∀ (x : TorusSite (n * R.params.side)) (μ ν : Fin 4), μ < ν →
    supDist x b.1 ≤ 3 * R.range → curvature W x μ ν < θ
structure ChartSetting.Hypotheses (s : ChartSetting R n) : Prop where
  admissible : R.params.Admissible
  expansions : R.HasExpansions
  isAdmissible : s.IsAdmissible
  range_large : 2 ^ 20 * (R.params.side + R.params.n₀ + 1) ≤ R.range
  n₀_le : R.params.n₀ ≤ n
variable {s : ChartSetting R n}
theorem ChartSetting.Hypotheses.isBlockTorusSide (h : s.Hypotheses) :
    IsBlockTorusSide R.params (n * R.params.side) := IsBlockTorusSide.of_coarse_floor h.n₀_le
theorem ChartSetting.Hypotheses.side_dvd (_h : s.Hypotheses) : R.params.side ∣ n * R.params.side := Dvd.intro_left n rfl
theorem ChartSetting.Hypotheses.threshold_pos (h : s.Hypotheses) : 0 < R.params.threshold := h.admissible.σ_pos
theorem ChartSetting.Hypotheses.inBalls_zero (h : s.Hypotheses) : s.InBalls 0 :=
  s.inBalls_zero (R.ballRadius_pos_of_threshold h.threshold_pos).le
theorem ChartSetting.IsNear.isHullState {θ : ℝ} {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W)
    (h : s.Hypotheses) : IsHullState R.params R.range W s.support := by
  unfold IsHullState torusHotSites; rw [hg.torusHotLumps_eq, ← h.isAdmissible.hotLumps_eq 0 h.inBalls_zero]
  exact h.isAdmissible.isHull 0 h.inBalls_zero
theorem ChartSetting.IsAdmissible.clusterFactor_eq_of_agree (hs : s.IsAdmissible)
    (he : R.HasExpansions) (hn : IsBlockTorusSide R.params (n * R.params.side))
    (hr : R.params.side + 1 < 4 * R.range) {W : TorusField (n * R.params.side)}
    (hw : ∀ x i, (x, i) ∉ s.free → W x i = s.fine x i)
    {X : Finset (TorusSite (n * R.params.side))} (hX : X ∈ chainComponents R.range s.support) :
    R.clusterFactor (n * R.params.side) W s.support s.labelling X =
      R.clusterFactor (n * R.params.side) s.fine s.support s.labelling X := by
  have hX' := subset_of_mem_chainComponents hX
  refine he.2.reads_class _ hn _ _ _ _ _ _ X hX' hX' ?_ (fun _ _ _ _ => rfl); intro b hb _
  apply hw; intro hf; have := hs.far_from_support b hf b.1 (Finset.mem_union_left _ (hX' hb))
  rw [supDist_self] at this; omega
theorem ChartSetting.IsNear.clusterFactor_eq {θ : ℝ} {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W)
    (h : s.Hypotheses) {X : Finset (TorusSite (n * R.params.side))} (hX : X ∈ chainComponents R.range s.support) :
    R.clusterFactor (n * R.params.side) W s.support s.labelling X =
      R.clusterFactor (n * R.params.side) s.fine s.support s.labelling X :=
  h.isAdmissible.clusterFactor_eq_of_agree h.expansions h.isBlockTorusSide
    (by have := h.range_large; omega) hg.eq_off_free hX
noncomputable def ChartSetting.fineFactorProd (s : ChartSetting R n) : ℝ :=
  ∏ X ∈ chainComponents R.range s.support, R.clusterFactor (n * R.params.side) s.fine s.support s.labelling X
omit [NeZero n] in
theorem ChartSetting.field_apply_of_not_mem (s : ChartSetting R n) (η : FreeCoords s.free)
    (x : TorusSite (n * R.params.side)) (i : Fin 4) (hx : (x, i) ∉ s.free) : s.field η x i = s.fine x i := dif_neg hx
theorem ChartSetting.Hypotheses.clusterFactor_fine_ne_zero (h : s.Hypotheses)
    {X : Finset (TorusSite (n * R.params.side))} (hX : X ∈ chainComponents R.range s.support) :
    R.clusterFactor (n * R.params.side) s.fine s.support s.labelling X ≠ 0 := by
  rw [← h.isAdmissible.clusterFactor_eq_of_agree h.expansions h.isBlockTorusSide
    (by have := h.range_large; omega) (s.field_apply_of_not_mem 0) hX]
  exact h.isAdmissible.factor_ne_zero 0 h.inBalls_zero X hX
theorem ChartSetting.Hypotheses.fineFactorProd_pos (h : s.Hypotheses) : 0 < s.fineFactorProd := by
  refine Finset.prod_pos fun X hX => ?_
  exact lt_of_le_of_ne (h.expansions.2.factor_nonneg
    (n * R.params.side) h.isBlockTorusSide s.fine s.support s.labelling X) (h.clusterFactor_fine_ne_zero hX).symm
theorem ChartSetting.IsNear.labelWeight_pos_and_densityAt_eq {θ : ℝ} {W : TorusField (n * R.params.side)}
    (hg : s.IsNear θ W) (h : s.Hypotheses) : 0 < R.labelWeight (n * R.params.side) W s.support s.labelling ∧
      s.densityAt W = Real.log (R.labelWeight (n * R.params.side) W s.support s.labelling) -
          (Real.log (R.functional (n * R.params.side) (trivialField (n * R.params.side))) + Real.log s.fineFactorProd) +
        R.coupling * actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion W := by
  have hf := h.expansions.2.form (n * R.params.side) h.isBlockTorusSide W s.support s.labelling (hg.isHullState h)
  have e1 : ∏ X ∈ chainComponents (clusterRange R.coupling) s.support,
      R.clusterFactor (n * R.params.side) W s.support s.labelling X = s.fineFactorProd :=
    Finset.prod_congr rfl fun X hX => hg.clusterFactor_eq h hX
  have e2 : torusHotSites R.params W = torusHotSites R.params s.fine := by
    unfold torusHotSites; rw [hg.torusHotLumps_eq]
  rw [e1, e2] at hf
  have hD : 0 < R.functional (n * R.params.side) (trivialField (n * R.params.side)) :=
    h.expansions.1.positive _ h.isBlockTorusSide.coarse_floor _ (isCold_trivialField_of_pos h.threshold_pos _)
  have hP := h.fineFactorProd_pos
  have hpos : 0 < R.labelWeight (n * R.params.side) W s.support s.labelling := hf.symm ▸ (by positivity)
  refine ⟨hpos, ?_⟩
  rw [hf, Real.log_mul (by positivity) hP.ne', Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp]
  unfold ChartSetting.densityAt ChartSetting.coolRegion; ring
theorem ChartSetting.IsNear.of_close (h : s.Hypotheses) {θ ε : ℝ} {W W' : TorusField (n * R.params.side)}
    (hg : s.IsNear θ W) (hoff : ∀ x i, (x, i) ∉ s.free → W' x i = W x i)
    (hc : ∀ x i, ‖((W' x i : UnitQuaternion) : ℍ[ℝ]) - W x i‖ ≤ ε) (hθ : θ + 4 * ε ≤ R.params.threshold) :
    s.IsNear (θ + 4 * ε) W' := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hc 0 0)
  have hnew (b) (hb : b ∈ s.free) (x μ ν) (hlt : μ < ν) (hd : supDist x b.1 ≤ 3 * R.range) : curvature W' x μ ν <
    θ + 4 * ε := (curvature_le_add_of_close hc x μ ν).trans_lt (add_lt_add_left (hg.curvature_lt b hb x μ ν hlt hd) _)
  refine ⟨?_, fun x i hx => (hoff x i hx).trans (hg.eq_off_free x i hx), hnew⟩; rw [← hg.torusHotLumps_eq]
  apply torusHotLumps_eq_of_cold_changes h.admissible h.side_dvd; intro x μ ν hlt z hz i hne
  have hb : (z, i) ∈ s.free := Classical.byContradiction fun hn => hne (hoff z i hn)
  have hd : supDist x z ≤ 3 * R.range :=
    (supDist_le_four_of_mem_plaquetteVertices (x, μ, ν) (base_mem_plaquetteVertices x μ ν) hz).trans
      (by have := h.range_large; omega)
  exact ⟨(hnew _ hb x μ ν hlt hd).trans_le hθ, (hg.curvature_lt _ hb x μ ν hlt hd).trans_le (by linarith)⟩
theorem eventually_norm_perturb_sub_le {m k : ℕ} [NeZero m] (c : Fin k → TorusBond m)
    (X : Fin k → imaginaryQuaternions) (W : TorusField m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in nhds (0 : Fin k → ℝ), ∀ x i, ‖((perturb c X σ W x i : UnitQuaternion) : ℍ[ℝ]) - W x i‖ ≤ ε := by
  refine Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr fun i => ?_
  have hc : Continuous fun σ : Fin k → ℝ => ‖((perturb c X σ W x i : UnitQuaternion) : ℍ[ℝ]) - W x i‖ := by
    have h1 := (continuous_apply i).comp ((continuous_apply x).comp (continuous_perturb c X W))
    exact ((continuous_subtype_val.comp h1).sub continuous_const).norm
  exact (hc.tendsto 0).eventually (ge_mem_nhds (by simpa [perturb_zero] using hε))
omit [NeZero n] in
theorem perturb_apply_of_not_mem_free {k : ℕ} {c : Fin k → TorusBond (n * R.params.side)}
    (hc : ∀ l, c l ∈ s.free) (X : Fin k → imaginaryQuaternions) (σ : Fin k → ℝ)
    (W : TorusField (n * R.params.side)) (x : TorusSite (n * R.params.side)) (i : Fin 4) (hx : (x, i) ∉ s.free) :
    perturb c X σ W x i = W x i := perturb_apply_of_ne c X σ W (x, i) fun l e => hx (e ▸ hc l)
theorem ChartSetting.IsNear.eventually_perturb (h : s.Hypotheses) {θ : ℝ} {W : TorusField (n * R.params.side)}
    (hg : s.IsNear θ W) (hθ : θ < R.params.threshold) {k : ℕ} {c : Fin k → TorusBond (n * R.params.side)}
    (hc : ∀ l, c l ∈ s.free) (X : Fin k → imaginaryQuaternions) :
    ∀ᶠ σ in nhds (0 : Fin k → ℝ), s.IsNear ((θ + R.params.threshold) / 2) (perturb c X σ W) := by
  have hε : 0 < (R.params.threshold - θ) / 8 := by linarith
  filter_upwards [eventually_norm_perturb_sub_le c X W hε] with σ hσ
  have := ChartSetting.IsNear.of_close h hg
    (fun x i hx => perturb_apply_of_not_mem_free hc X σ W x i hx) hσ (by linarith)
  have e : θ + 4 * ((R.params.threshold - θ) / 8) = (θ + R.params.threshold) / 2 := by ring
  rwa [e] at this
def ChartSetting.ActionSmooth (s : ChartSetting R n) (N₃ : ℝ) : Prop :=
  ∀ (θ : ℝ) (W : TorusField (n * R.params.side)), θ < R.params.threshold → s.IsNear θ W →
    ∀ (k : ℕ) (c : Fin k → TorusBond (n * R.params.side)) (X : Fin k → imaginaryQuaternions), (∀ l, c l ∈ s.free) →
    ContDiffAt ℝ 3 (fun σ : Fin k → ℝ =>
        actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion (perturb c X σ W)) 0 ∧
      (2 ≤ k → k ≤ 3 → AreUnitVectors X →
        |mixedDeriv (actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion) W c X| ≤ N₃)
theorem ChartSetting.IsNear.densityAt_smooth (h : s.Hypotheses) {N₃ : ℝ} (hA : s.ActionSmooth N₃) {θ : ℝ}
    {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W) (hθ : θ < R.params.threshold) {k : ℕ}
    {c : Fin k → TorusBond (n * R.params.side)} (hc : ∀ l, c l ∈ s.free) (X : Fin k → imaginaryQuaternions) :
    ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => s.densityAt (perturb c X σ W)) 0 ∧
      (2 ≤ k → k ≤ 3 → AreUnitVectors X → 0 ≤ R.coupling →
        |mixedDeriv s.densityAt W c X| ≤ (R.params.derivBound * R.coupling) ^ k + R.coupling * N₃) := by
  obtain ⟨hpos, -⟩ := hg.labelWeight_pos_and_densityAt_eq h
  have haway (l) (z) (hz : z ∈ s.support) : clusterRange R.coupling ≤ supDist (c l).1 z := by
    have h1 := h.isAdmissible.far_from_support (c l) (hc l) z (Finset.mem_union_left _ hz)
    have h2 := h.range_large
    have h3 : R.range = clusterRange R.coupling := rfl; omega
  obtain ⟨hD, hb⟩ := h.expansions.2.smooth (n * R.params.side) h.isBlockTorusSide W s.support s.labelling
    (hg.isHullState h) hpos k c X haway
  obtain ⟨hAC, hAb⟩ := hA θ W hθ hg k c X hc
  have hne : R.labelWeight (n * R.params.side) (perturb c X (0 : Fin k → ℝ) W) s.support s.labelling ≠ 0 := by
    exact (@perturb_zero _ k c X W).symm ▸ hpos.ne'
  have hL : ContDiffAt ℝ 3 (fun σ : Fin k → ℝ =>
      Real.log (R.labelWeight (n * R.params.side) (perturb c X σ W) s.support s.labelling)) 0 := hD.log hne
  set cst := Real.log (R.functional (n * R.params.side) (trivialField (n * R.params.side))) +
    Real.log s.fineFactorProd with hcst
  have hev : (fun σ : Fin k → ℝ => s.densityAt (perturb c X σ W)) =ᶠ[nhds 0]
      fun σ => Real.log (R.labelWeight (n * R.params.side) (perturb c X σ W) s.support s.labelling) - cst +
        R.coupling • actionAtLevel R.params.coupling R.params.side R.depth s.coolRegion (perturb c X σ W) := by
    filter_upwards [hg.eventually_perturb h hθ hc X] with σ hσ using (hσ.labelWeight_pos_and_densityAt_eq h).2
  have hbase := hL.sub (contDiffAt_const (c := cst))
  refine ⟨(hbase.add (hAC.const_smul R.coupling)).congr_of_eventuallyEq hev, @fun k2 k3 hu hx => ?_⟩
  have hk : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast k3
  unfold mixedDeriv
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds,
    fun_iteratedFDeriv_add_apply (i := k) (hbase.of_le hk) ((hAC.of_le hk).const_smul R.coupling),
    iteratedFDeriv_sub_const_apply (show 1 ≤ k by omega) cst, iteratedFDeriv_const_smul_apply' (a := R.coupling) (hAC.of_le hk),
    ContinuousMultilinearMap.add_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add (hb (by omega) k3 hu) ?_)
  rw [abs_mul, abs_of_nonneg hx]; exact mul_le_mul_of_nonneg_left (hAb k2 k3 hu) hx
end YangMills.Construction.StepSettings
namespace YangMills.Construction
open BlockAverages TorusFields FieldMoves StepSettings TorusLumps ExponentialSums ColdStepAtMirrorFrames
variable {R : StepSetup} {n : ℕ} [NeZero n] {s : ChartSetting R n}
theorem StepSettings.ChartSetting.Hypotheses.clusterFactor_ne_zero (h : s.Hypotheses) {θ : ℝ}
    {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W) :
    ∀ X ∈ chainComponents (clusterRange R.coupling) s.support,
      R.clusterFactor (n * R.params.side) W s.support s.labelling X ≠ 0 := fun X hX => by
  exact (hg.clusterFactor_eq h hX).symm ▸ h.clusterFactor_fine_ne_zero hX
theorem StepSettings.ChartSetting.Hypotheses.abs_siteDensity_sub_le_of_agree (h : s.Hypotheses) {θ θ' : ℝ}
    {W W' : TorusField (n * R.params.side)} (hg : s.IsNear θ W)
    (hg' : s.IsNear θ' W') (β : TorusBond (n * R.params.side)) (hag : ∀ x i, (x, i) ≠ β → W x i = W' x i)
    (y : TorusSite (n * R.params.side)) (m : ℕ) (hm : m + 2 ≤ supDist y β.1) (hr : (R.range : ℝ) / 64 ≤ m) :
    |R.siteDensity (n * R.params.side) y W s.support s.labelling -
        R.siteDensity (n * R.params.side) y W' s.support s.labelling| ≤
      Real.exp (-R.params.decayRate * m) := by
  have hside : 2 * m + 2 < n * R.params.side := by
    have := two_mul_supDist_le y β.1; omega
  refine h.expansions.2.forget (n * R.params.side) (n * R.params.side) h.isBlockTorusSide h.isBlockTorusSide W W'
    s.support s.support s.labelling s.labelling y y m
    (hg.isHullState h) (hg'.isHullState h) (h.clusterFactor_ne_zero hg) (h.clusterFactor_ne_zero hg') hr
    ⟨hside, hside, ?_, fun _ _ => Iff.rfl, fun _ _ _ _ _ => rfl, fun _ i => by simp⟩
  refine @fun b hb => hag _ _ fun e => ?_
  have h1 := supDist_add_le_of_offsetInBox y hb.1
  have h2 : (bondFrom y b).1 = β.1 := congrArg Prod.fst e; simp only [bondFrom] at h2
  rw [h2] at h1; omega
theorem FieldMoves.perturb_eq_of_ne {m : ℕ} (c : Fin 2 → TorusBond m) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField m) (j : Fin 2) {σ σ' : Fin 2 → ℝ} (hσ : ∀ l, l ≠ j → σ l = σ' l)
    (x : TorusSite m) (i : Fin 4) (hne : (x, i) ≠ c j) : perturb c X σ W x i = perturb c X σ' W x i := by
  simp only [BondMoves.perturb_eq_expUnit_mul, BondMoves.bondMoveLinear_apply]
  congr 2; refine Finset.sum_congr rfl fun l _ => ?_
  rcases (open Classical in Decidable.em (l = j)) with rfl | hl
  · simp [Ne.symm hne]
  · rw [hσ l hl]
theorem FieldMoves.norm_perturb_sub_le {m : ℕ} {τ ε : ℝ}
    (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ → ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (c : Fin 2 → TorusBond m) {X : Fin 2 → imaginaryQuaternions} (hu : AreUnitVectors X) {σ : Fin 2 → ℝ}
    (hτ : ∀ l, |σ l| ≤ τ) (W : TorusField m)
    (x : TorusSite m) (i : Fin 4) : ‖((perturb c X σ W x i : UnitQuaternion) : ℍ[ℝ]) - W x i‖ ≤ ε := by
  rw [BondMoves.perturb_eq_expUnit_mul, Submonoid.coe_mul, ← sub_one_mul, norm_mul, norm_unitQuaternion, mul_one]
  have hσ : ‖σ‖ ≤ τ := (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hτ 0))).mpr hτ
  have hop : ‖BondMoves.bondMoveLinear c X (x, i)‖ ≤ 2 := by
    simpa only [Fin.sum_univ_two, hu 0, hu 1, one_add_one_eq_two] using BondMoves.norm_bondMoveLinear_le c X (x, i)
  exact hstep _ ((BondMoves.bondMoveLinear c X (x, i)).le_of_opNorm_le_of_le hop hσ)
theorem StepSettings.ChartSetting.Hypotheses.isNear_perturb (h : s.Hypotheses) {τ ε θ : ℝ}
    (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ → ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (hθ : θ + 4 * ε ≤ R.params.threshold)
    {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W) {c : Fin 2 → TorusBond (n * R.params.side)}
    (hc : ∀ l, c l ∈ s.free)
    {X : Fin 2 → imaginaryQuaternions} (hu : AreUnitVectors X) {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) :
    s.IsNear (θ + 4 * ε) (perturb c X σ W) :=
  ChartSetting.IsNear.of_close h hg (fun x i hx => perturb_apply_of_not_mem_free hc X σ W x i hx)
    (norm_perturb_sub_le hstep c hu hτ W) hθ
theorem StepSettings.ChartSetting.Hypotheses.alongPair_bounds (h : s.Hypotheses) {N₃ : ℝ}
    (hA : s.ActionSmooth N₃) {τ ε θ : ℝ}
    (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ → ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (hθ : θ + 4 * ε < R.params.threshold)
    {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W) {c : Fin 2 → TorusBond (n * R.params.side)}
    (hc : ∀ l, c l ∈ s.free)
    {X : Fin 2 → imaginaryQuaternions} (hu : AreUnitVectors X) (hcomm : CommutingPair c X) (hx : 0 ≤ R.coupling)
    {σ : Fin 2 → ℝ} (hτ : ∀ l, |σ l| ≤ τ) :
    ContDiffAt ℝ 3 (alongPair s.densityAt c X W) σ ∧ ∀ (k : ℕ) (ι : Fin k → Fin 2), 2 ≤ k → k ≤ 3 →
      |iteratedFDeriv ℝ k (alongPair s.densityAt c X W) σ fun l => Pi.single (ι l) 1| ≤
        (R.params.derivBound * R.coupling) ^ k + R.coupling * N₃ := by
  have hg₁ := h.isNear_perturb hstep hθ.le hg hc hu hτ
  have hC : ContDiffAt ℝ 3 (alongPair s.densityAt c X W) σ :=
    contDiffAt_alongPair hcomm σ (hg₁.densityAt_smooth h hA hθ hc X).1
  refine ⟨hC, fun k ι k2 k3 => ?_⟩
  have hCk : ContDiffAt ℝ k (alongPair s.densityAt c X W) σ := hC.of_le (by exact_mod_cast k3)
  rw [← mixedDeriv_perturb_eq_iteratedFDeriv hcomm ι σ hCk]
  exact (hg₁.densityAt_smooth h hA hθ (fun l => hc (ι l)) (X ∘ ι)).2 k2 k3 (fun l => hu (ι l)) hx
theorem DensityDifferences.abs_second_difference_le {a b c d e : ℝ} (h1 : |a - c| ≤ e) (h2 : |b - d| ≤ e) :
    |a - b - c + d| ≤ 2 * e := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem FieldMoves.perturb_corner_fst {m : ℕ} (c : Fin 2 → TorusBond m) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField m) (u t : ℝ) (x : TorusSite m)
    (i : Fin 4) (hne : (x, i) ≠ c 0) : perturb c X ![u, t] W x i = perturb c X ![0, t] W x i :=
  perturb_eq_of_ne c X W 0 (fun l hl => by fin_cases l <;> simp_all) x i hne
theorem FieldMoves.perturb_corner_snd {m : ℕ} (c : Fin 2 → TorusBond m) (X : Fin 2 → imaginaryQuaternions)
    (W : TorusField m) (u t : ℝ) (x : TorusSite m)
    (i : Fin 4) (hne : (x, i) ≠ c 1) : perturb c X ![t, u] W x i = perturb c X ![t, 0] W x i :=
  perturb_eq_of_ne c X W 1 (fun l hl => by fin_cases l <;> simp_all) x i hne
noncomputable def StepSettings.StepSetup.differenceConstant (R : StepSetup) : ℝ :=
  4 * Real.exp (3 * R.params.decayRate) * expLatticeSum (R.params.decayRate / 2)
theorem DensityDifferences.pair_zero : (![0, 0] : Fin 2 → ℝ) = 0 := funext fun i => by
  fin_cases i <;> simp
namespace MirrorDensities
noncomputable def siteWeight (R : StepSetup) (r : ℕ) {N : ℕ} (z y : TorusSite N) : ℝ :=
  Real.exp (3 * R.params.decayRate) * Real.exp (-R.params.decayRate * r / 4) *
    Real.exp (-(R.params.decayRate / 2) * _root_.YangMills.Construction.TorusFields.supDist y z)
theorem exp_le_siteWeight {N k r : ℕ} {z y : TorusSite N} (hδ : 0 < R.params.decayRate) (hr : r / 2 ≤ k)
    (hy : TorusFields.supDist y z ≤ k) : Real.exp (-R.params.decayRate * ((k - 2 : ℕ) : ℝ)) ≤ siteWeight R r z y := by
  have hr' : (r : ℝ) ≤ 2 * ((k - 2 : ℕ) : ℝ) + 5 := by exact_mod_cast (show r ≤ 2 * (k - 2) + 5 by omega)
  have hy' : (TorusFields.supDist y z : ℝ) ≤ ((k - 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show TorusFields.supDist y z ≤ k - 2 + 2 by omega)
  rw [siteWeight, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [hδ, mul_le_mul_of_nonneg_left hr' hδ.le, mul_le_mul_of_nonneg_left hy' hδ.le]
theorem sum_siteWeight_le {N : ℕ} [NeZero N] (r : ℕ) (z : TorusSite N) (hδ : 0 < R.params.decayRate) :
    ∑ y : TorusSite N, 4 * siteWeight R r z y ≤ R.differenceConstant * Real.exp (-R.params.decayRate * r / 4) := by
  unfold siteWeight StepSetup.differenceConstant; rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_torus_exp_le (half_pos hδ) z) (by positivity)) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq ?_
  ring
end MirrorDensities
open MirrorDensities in
theorem StepSettings.ChartSetting.Hypotheses.abs_second_difference_alongPair_le (h : s.Hypotheses) {τ ε θ : ℝ}
    (hstep : ∀ a : imaginaryQuaternions, ‖a‖ ≤ 2 * τ → ‖((expUnit a : UnitQuaternion) : ℍ[ℝ]) - 1‖ ≤ ε)
    (hθ : θ + 4 * ε ≤ R.params.threshold)
    {W : TorusField (n * R.params.side)} (hg : s.IsNear θ W) {c : Fin 2 → TorusBond (n * R.params.side)}
    (hc : ∀ l, c l ∈ s.free)
    {X : Fin 2 → imaginaryQuaternions} (hu : AreUnitVectors X) (hfar : R.range / 2 < supDist (c 0).1 (c 1).1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ τ) (hδ : 0 < R.params.decayRate) :
    |alongPair s.densityAt c X W ![t, t] - alongPair s.densityAt c X W ![t, 0] -
        alongPair s.densityAt c X W ![0, t] + alongPair s.densityAt c X W 0| ≤
      R.differenceConstant * Real.exp (-R.params.decayRate * supDist (c 0).1 (c 1).1 / 4) := by
  have hstepd (σ : Fin 2 → ℝ) (hσ : ∀ l, σ l = 0 ∨ σ l = t) : s.IsNear (θ + 4 * ε) (perturb c X σ W) := by
    refine h.isNear_perturb hstep hθ hg hc hu fun l => ?_
    rcases hσ l with e | e <;> rw [e]
    · simpa using ht0.trans ht
    · rwa [abs_of_nonneg ht0]
  have g11 := hstepd ![t, t] (fun l => by fin_cases l <;> simp)
  have g10 := hstepd ![t, 0] (fun l => by fin_cases l <;> simp)
  have g01 := hstepd ![0, t] (fun l => by fin_cases l <;> simp)
  have g00 := hstepd ![0, 0] (fun l => by fin_cases l <;> simp)
  rw [← DensityDifferences.pair_zero]; have hr := h.range_large
  simp only [alongPair, ChartSetting.densityAt]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => ?_).trans
    (sum_siteWeight_le (supDist (c 0).1 (c 1).1) (c 0).1 hδ))
  let d₀ := supDist y (c 0).1
  let d₁ := supDist y (c 1).1; let m := max d₀ d₁
  have tri : supDist (c 0).1 (c 1).1 ≤ d₀ + d₁ := by
    simpa only [supDist_comm (c 0).1 y] using supDist_triangle (c 0).1 y (c 1).1
  have hm : (R.range : ℝ) / 64 ≤ ((m - 2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show R.range ≤ (m - 2) * 64 by omega)
  refine le_trans (b := 2 * Real.exp (-R.params.decayRate * ((m - 2 : ℕ) : ℝ))) ?_ ?_
  · rcases le_total d₁ d₀ with hcase | hcase
    · have he : m - 2 + 2 ≤ d₀ := by omega
      exact DensityDifferences.abs_second_difference_le
        (h.abs_siteDensity_sub_le_of_agree g11 g01 (c 0) (perturb_corner_fst c X W t t) y (m - 2) he hm)
        (h.abs_siteDensity_sub_le_of_agree g10 g00 (c 0) (perturb_corner_fst c X W t 0) y (m - 2) he hm)
    · have he : m - 2 + 2 ≤ d₁ := by omega
      rw [sub_right_comm]
      exact DensityDifferences.abs_second_difference_le
        (h.abs_siteDensity_sub_le_of_agree g11 g10 (c 1) (perturb_corner_snd c X W t t) y (m - 2) he hm)
        (h.abs_siteDensity_sub_le_of_agree g01 g00 (c 1) (perturb_corner_snd c X W t 0) y (m - 2) he hm)
  · exact mul_le_mul (by norm_num)
      (exp_le_siteWeight (R := R) (r := supDist (c 0).1 (c 1).1) (k := m) hδ (by omega) (le_max_left d₀ d₁)) (by positivity) (by norm_num)
end YangMills.Construction
