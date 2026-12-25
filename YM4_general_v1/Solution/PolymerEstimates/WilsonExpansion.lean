import Solution.Geometry.TorusSymmetries.ActionSymmetry
noncomputable section  namespace YangMills.GaugeGroups.SimpleModel.RG  open Construction Blocking MeasureTheory  open Construction.TorusFields (TorusSite TorusBond TorusIsometry supDist siteOfInt supportDiam supDist_self)  open Construction.TorusLumps (StepParameters clusterRange thickening chainComponents subset_thickening_self translateSet glueLabel)  open scoped Classical  variable {S : SimpleModel}  namespace Initial  open Construction.WilsonExpansion (weight_pos)
local instance : SecondCountableTopology S.D.G := S.secondCountable
def pointLabelSpace (S : SimpleModel) : LabelSpace S := @LabelSpace.mk S Unit inferInstance inferInstance (Measure.dirac ()) inferInstance (fun _ _ ω => ω) (fun _ => measurable_snd) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => MeasurePreserving.id _) (fun _ _ _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => rfl)
variable (ℓ : StepParameters) (β : ℝ)
def wilsonComponentFactor (n : ℕ) (W : S.Links n) (Y : Finset (TorusSite n)) (_ω : Y → (pointLabelSpace S).Ω) (X : Finset (TorusSite n)) : ℝ := open Classical in
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X) else 0
def wilsonHullWeight (n : ℕ) (W : S.Links n) (Y : Finset (TorusSite n)) (_ω : Y → (pointLabelSpace S).Ω) : ℝ := open Classical in
  if h : n = 0 then 0 else
    haveI : NeZero n := ⟨h⟩
    if Y = minimalHull ℓ (clusterRange β) W then extend (bare S β) n W else 0
variable {ℓ β}  section  variable {n : ℕ} [NeZero n]
theorem wilsonComponentFactor_eq (W : S.Links n) (Y : Finset (TorusSite n)) (ω : Y → (pointLabelSpace S).Ω) (X : Finset (TorusSite n)) : wilsonComponentFactor ℓ β n W Y ω X = if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X)
      else 0 := by simp [wilsonComponentFactor, NeZero.ne n]
theorem wilsonHullWeight_eq (W : S.Links n) (Y : Finset (TorusSite n)) (ω : Y → (pointLabelSpace S).Ω) : wilsonHullWeight ℓ β n W Y ω = if Y = minimalHull ℓ (clusterRange β) W then extend (bare S β) n W else 0 := by simp only [wilsonHullWeight, dite_eq_right (NeZero.ne n)]
theorem wilsonWeight_trivialField : extend (bare S β) n 1 = 1 := by have h := bare_eq S β (1 : S.Links n); rw [wilsonAction_trivialField, mul_zero, Real.exp_zero] at h; exact h
end  section
theorem centered_zero : centered S (fun _ _ _ => 0) = fun _ _ _ => 0 := funext fun n => funext fun y => funext fun W => by simp [centered]
theorem mixedDeriv_zero {n k : ℕ} (W : S.Links n) (c : Fin k → TorusBond n) (X : Fin k → S.D.traceLieAlgebra) : mixedDeriv S (fun _ : S.Links n => (0 : ℝ)) W c X = 0 := by unfold mixedDeriv; have : (fun σ : Fin k → ℝ => (0 : ℝ)) = 0 := rfl; exact this.symm ▸ (by simp)
attribute [local irreducible] StepParameters.weight in
theorem wilsonWeight_coldExpansion (hfit : ℓ.Admissible) : ColdExpansion S ℓ 0 β (extend (bare S β)) (fun _ _ _ => 0) where
  positive := fun n _ _ W _ => by rw [bare_eq]; exact Real.exp_pos _
  smooth := fun n _ _ y W _ k c X => contDiffAt_const
  gauge := fun _ _ _ _ _ _ _ => rfl
  translation := fun _ _ _ _ _ _ _ => rfl
  form := fun n _ _ W _ => by rw [bare_eq, wilsonWeight_trivialField, Real.log_exp, Real.log_one, centered_zero]; simp [actionAtLevel]
  decay := fun n _ _ y W _ k c X _ _ _ => by rw [mixedDeriv_zero, abs_zero]; exact div_nonneg (ite_nonneg hfit.E₃_pos.le hfit.E_pos.le) (weight_pos ℓ (supportDiam y c)).le
  local_density := fun n n' _ _ _ _ y y' W W' m _ _ _ _ _ k h X _ _ _ => by simp only [centered_zero, mixedDeriv_zero, sub_zero, abs_zero]; exact div_nonneg hfit.E_pos.le (weight_pos ℓ m).le
  no_curvature_term := fun A A' _ _ => by simpa only [(fun (c c' : (Fin 4 → ℤ) × Fin 4) (X X' : S.D.traceLieAlgebra) => show secondDerivLimit S (fun _ _ _ => 0) c c' X X' = 0 by simp only [secondDerivLimit, mixedDeriv_zero]; exact (tendsto_const_nhds).limUnder_eq)] using hasSum_zero
variable {ℓ : StepParameters} {n : ℕ} [NeZero n] {W : S.Links n} {Y X : Finset (TorusSite n)}
theorem wilsonComponentFactor_of_hull {β : ℝ} (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) (hr : 2 ^ 16 ≤ clusterRange β) (hY : IsHullState S ℓ (clusterRange β) W Y) (hX : X ∈ chainComponents (clusterRange β) Y) (ω : Y → (pointLabelSpace S).Ω) : wilsonComponentFactor ℓ β n W Y ω X = if X = thickening (2 * clusterRange β) (lumpCore ℓ W X) then Real.exp (-β * componentEnergy ℓ W X)
      else 0 := by rw [wilsonComponentFactor_eq, localLumpCore, hotLumpsOn_biUnion_eq_lumpCore hfit hLn hr hY.1 hX, localEnergy_eq_componentEnergy hfit hLn hr hY hX]
end  section  variable {n : ℕ} [NeZero n]
theorem wilsonAction_translate (W : S.Links n) (v : Fin 4 → ℤ) : wilsonAction S Finset.univ (translate S (siteOfInt v) W) = wilsonAction S Finset.univ W := by let g : TorusIsometry := ⟨1, fun _ => 1, -v, fun _ => Or.inl rfl⟩; refine wilsonAction_of_transports (g := g) (@fun x k => ?_); have hk : g.axisPerm.symm k = k := rfl; rw [ite_eq_left (rfl : g.axisSign (g.axisPerm.symm k) = 1), hk]; simp [translate, (show g.mapSite x + siteOfInt v = x by funext i; simp [g, Construction.TorusFields.TorusIsometry.mapSite, siteOfInt])]
end
theorem measurable_wilsonWeight {n : ℕ} [NeZero n] : Measurable (extend (bare S β) n) := by
  rw [(show extend (bare S β) n = fun U => Real.exp (-β * wilsonAction S Finset.univ U) from funext (bare_eq S β))]
  exact (show Measurable (fun U : S.Links n => Real.exp (-β * wilsonAction S Finset.univ U)) from (Real.continuous_exp.comp (continuous_const.mul (continuous_wilsonAction Finset.univ))).measurable)
instance isProbabilityMeasure_pointLabelSpace : IsProbabilityMeasure (pointLabelSpace S).μ := by show IsProbabilityMeasure (Measure.dirac ()); infer_instance
theorem wilsonWeight_hullExpansion (hfit : ℓ.Admissible) (hr : 2 ^ 16 ≤ clusterRange β) (hβ : 1 ≤ β) (C : ℝ) (hCd : C ≤ ℓ.derivBound) (hone : 1 ≤ ℓ.derivBound) (hD : ∀ (n : ℕ) [NeZero n] (W : S.Links n), ContDiffThreeAt S (wilsonAction S Finset.univ) W ∧ ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → S.D.traceLieAlgebra), 1 ≤ k → k ≤ 3 → AreUnitVectors S X →
        |mixedDeriv S (wilsonAction S Finset.univ) W c X| ≤ C) :
    HullExpansion S ℓ 0 β (extend (bare S β)) (fun _ _ _ => 0) (pointLabelSpace S) (wilsonHullWeight ℓ β) (wilsonComponentFactor ℓ β) (fun _ _ _ _ _ => 0) where
  nonneg := fun n _ _ W Y ω _ => by rw [wilsonHullWeight_eq, bare_eq]; exact ite_nonneg (Real.exp_pos _).le le_rfl
  borel := fun n _ hs Y => by
    refine ⟨?_, fun X => ?_, fun y => ?_⟩
    · have hF : Measurable fun W : S.Links n => if Y = minimalHull ℓ (clusterRange β) W then extend (bare S β) n W else 0 := Measurable.ite (measurableSet_hotLumpPredicate hfit hs.1 fun H => Y = thickening (2 * clusterRange β) (H.biUnion id)) measurable_wilsonWeight measurable_const
      convert hF.comp measurable_fst using 2 with p; simp only [wilsonHullWeight_eq, Function.comp]
      open Classical in exact if h : Y = minimalHull ℓ (clusterRange β) p.1 then (by simp [h, minimalHull_isHullState]) else (by simp [h])
    · convert (show Measurable fun W : S.Links n => if X = thickening (2 * clusterRange β) (localLumpCore ℓ W X) then Real.exp (-β * localEnergy ℓ W X)
          else 0 by
        refine MeasurableFibres.measurable_of_eqOn_fibres (hotPlaquettes ℓ) (fun A => measurableSet_hotPlaquettes_eq A) fun W₀ => ⟨fun W => if X = thickening (2 * clusterRange β) (localLumpCore ℓ W₀ X) then Real.exp (-β * ∑ p ∈ localNearPlaquettes ℓ W₀ X, plaquetteEnergy S W p.1 p.2.1 p.2.2) else 0,
          ?_, fun W hW => ?_⟩
        · have hc : Continuous fun W : S.Links n => Real.exp (-β * ∑ p ∈ localNearPlaquettes ℓ W₀ X, plaquetteEnergy S W p.1 p.2.1 p.2.2) := Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_plaquetteEnergy p.1 p.2.1 p.2.2)); split_ifs
          · { exact hc.measurable }; · { exact measurable_const }
        · suffices he : localLumpCore ℓ W X = localLumpCore ℓ W₀ X by simp only [localEnergy, localNearPlaquettes, he]
          refine localLumpCore_congr hfit hs.1 fun x μ ν hlt _ => ?_
          simpa [hotPlaquettes, hlt] using (show (x, μ, ν) ∈ hotPlaquettes ℓ W ↔ (x, μ, ν) ∈ hotPlaquettes ℓ W₀ by rw [hW])).comp measurable_fst using 2 with p
      simp only [wilsonComponentFactor_eq, Function.comp]
    · simp only [ite_self]; exact measurable_const
  sum := fun n _ hs W => by simp only [wilsonHullWeight_eq, lintegral_const, measure_univ, mul_one, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, minimalHull_isHullState, and_self, ite_true]
  gauge := fun n _ hs W Y ω g hY => by simp only [wilsonHullWeight_eq, minimalHull_congr (torusHotLumps_gaugeTransform hfit hs.1 g W), bare_eq, wilsonAction_gaugeTransform]
  translation := fun n _ hs W Y ω u hu hY => by
    obtain ⟨v, rfl⟩ := hu; simp only [wilsonHullWeight_eq]
    suffices hset : translateSet (siteOfInt fun i => (ℓ.side : ℤ) * v i) Y = minimalHull ℓ (clusterRange β)
      (translate S (siteOfInt fun i => (ℓ.side : ℤ) * v i) W) ↔ Y = minimalHull ℓ (clusterRange β) W by simp only [hset, bare_eq, wilsonAction_translate]
    unfold minimalHull; rw [(torusHotSites_translate hfit hs.1 v W), ClusterExpansionOfAStep.TranslationInvariance.thickening_translateSet]; exact (ClusterExpansionOfAStep.TranslationInvariance.translateSetEquiv (siteOfInt (fun i => (ℓ.side : ℤ) * v i) : TorusSite n)).injective.eq_iff
  form := fun n _ hs W Y ω hY => by
    unfold HullExpansion.FactorizationAt; simp only [wilsonWeight_trivialField, Finset.sum_const_zero, add_zero, one_mul, wilsonHullWeight_eq, actionAtLevel]; by_cases hYe : Y = minimalHull ℓ (clusterRange β) W
    · { rw [ite_eq_left hYe, bare_eq, wilsonAction_univ_eq_add_sum_componentEnergy hfit hs.1 hr hY.1, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]; congr 1; refine Finset.prod_congr rfl fun X hX => ?_; rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY hX]; rw [hYe] at hX; rw [ite_eq_left (eq_thickening_lumpCore_of_mem_chainComponents hfit hs.1 hr hX)] }; · { rw [ite_eq_right hYe]; by_contra h; refine hYe (eq_minimalHull_of_forall_eq_thickening hY fun X hX => ?_); by_contra hne; exact h (by rw [Finset.prod_eq_zero hX (show wilsonComponentFactor ℓ β n W Y ω X = 0 by rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY hX, ite_eq_right hne]), mul_zero]) }
  factor_nonneg := fun n _ _ W Y ω X => by rw [wilsonComponentFactor_eq]; exact ite_nonneg (Real.exp_pos _).le le_rfl
  one_rule := fun n n' _ _ hs hs' W W' Y Y' ω ω' X X' y y' m h1 h2 _ _ hb hbox hf _ => by
    have M : LocalMatch ℓ W W' X X' y y' m := {
        admissible := hfit, side_dvd := hs.1, side_dvd' := hs'.1, big := CongruentAdmission.lt_of_isBlockTorusSide hfit hs, big' := CongruentAdmission.lt_of_isBlockTorusSide hfit hs', box_lt := h1, box_lt' := h2, sameBlock := hb, congruent := hbox, agree := hf }
    rw [wilsonComponentFactor_eq, wilsonComponentFactor_eq]; by_cases hc : X = thickening (2 * clusterRange β) (localLumpCore ℓ W X)
    · { have hc' := M.eq_thickening_localLumpCore hr hc; rw [ite_eq_left hc, ite_eq_left hc', M.localEnergy_eq hr hc hc'] }; · { rw [ite_eq_right hc, ite_eq_right fun h => hc (M.symm.eq_thickening_localLumpCore hr h)] }
  reads_class := fun n _ hs W W' Y Y' ω ω' X _ _ hb _ => by
    suffices he : localLumpCore ℓ W X = localLumpCore ℓ W' X by rw [wilsonComponentFactor_eq, wilsonComponentFactor_eq, he, localEnergy_eq_of_agree hb he]
    exact localLumpCore_congr hfit hs.1 fun x μ ν _ hc => by rw [curvature_eq_on_vertices (P := fun z => z ∈ X) (W := W) (W' := W') (fun z i => hb (z, i)) hc]
  empty := fun n _ _ W ω y _ => by simp [centered]
  forget := fun n n' _ _ _ _ W W' Y Y' ω ω' y y' m _ _ _ _ _ _ => by simp only [sub_self, abs_zero]; exact (Real.exp_pos _).le
  forget_cold := fun n n' _ _ _ _ W W' Y ω ω' y y' m _ _ _ _ _ => by simp only [centered_zero, sub_self, abs_zero]; exact (Real.exp_pos _).le
  smooth := fun n _ hs W Y ω hY hpos k c X hfar => by
    have hYe : Y = minimalHull ℓ (clusterRange β) W := Decidable.byContradiction fun hne => by rw [wilsonHullWeight_eq, ite_eq_right hne] at hpos; exact lt_irrefl _ hpos
    have hfar' : ∀ l, ∀ z ∈ torusHotSites S ℓ W, clusterRange β ≤ supDist (c l).1 z := fun l z hz => hfar l z (hY.1 (subset_thickening_self _ _ hz))
    have hE : (fun σ : Fin k → ℝ => wilsonHullWeight ℓ β n (perturb S c X σ W) Y ω) =ᶠ[nhds 0]
        fun σ => Real.exp (-β * wilsonAction S Finset.univ (perturb S c X σ W)) := by
      filter_upwards [eventually_torusHotLumps_perturb_eq hfit hs.1 (by omega) c X hfar'] with σ hσ; rw [wilsonHullWeight_eq, ite_eq_left (hYe.trans (minimalHull_congr hσ.symm)), bare_eq]
    have hc3 := (hD n W).1 k c X; refine ⟨((contDiffAt_const.mul hc3).exp).congr_of_eventuallyEq hE, fun hk1 hk3 hX => ?_⟩
    · have hE' : (fun σ : Fin k → ℝ => Real.log (wilsonHullWeight ℓ β n (perturb S c X σ W) Y ω)) =ᶠ[nhds 0]
          (-β) • fun σ : Fin k → ℝ => wilsonAction S Finset.univ (perturb S c X σ W) := by
        filter_upwards [hE] with σ hσ; rw [hσ, Real.log_exp]; simp
      unfold mixedDeriv; rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hE' k).eq_of_nhds, iteratedFDeriv_const_smul_apply (hc3.of_le (by exact_mod_cast hk3))]; have hb := (hD n W).2 k c X hk1 hk3 hX; unfold mixedDeriv at hb; simp only [_root_.smul_apply, smul_eq_mul, abs_mul, abs_neg]; rw [abs_of_pos (by linarith : (0 : ℝ) < β)]; exact (mul_le_mul_of_nonneg_left (hb.trans hCd) (zero_le_one.trans hβ)).trans ((mul_comm _ _).trans_le (le_self_pow₀ (show (1 : ℝ) ≤ ℓ.derivBound * β by nlinarith) (by omega)))
  price := fun n _ hs W Y ω P hY hP hother => by
    refine lintegral_le_const (Filter.Eventually.of_forall fun ν => ?_); split_ifs with hz
    · exact zero_le
    · push Not at hz; have hcond (X) (hX : X ∈ P) : X = thickening (2 * clusterRange β) (lumpCore ℓ W X) := (by by_contra hne; exact hz X hX (by rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY (hP hX), ite_eq_right hne])); apply ENNReal.ofReal_le_ofReal; have hprod : ∏ X ∈ P, wilsonComponentFactor ℓ β n W Y (glueLabel Y (P.biUnion id) ω ν) X = Real.exp (-β * ∑ X ∈ P, componentEnergy ℓ W X) := (by rw [Finset.mul_sum, Real.exp_sum]; exact Finset.prod_congr rfl fun X hX => by rw [wilsonComponentFactor_of_hull hfit hs.1 hr hY (hP hX), ite_eq_left (hcond X hX)]); rw [hprod, Finset.sum_const_zero, Real.exp_zero, mul_one, excessLength_eq_zero hfit hs.1 hr hcond]; apply Real.exp_le_exp.mpr; rw [Nat.cast_zero, mul_zero, sub_zero, neg_mul, neg_le_neg_iff, mul_assoc β, mul_assoc β]; refine mul_le_mul_of_nonneg_left (le_trans ?_ (card_hot_le_sum_componentEnergy hfit hs.1 hr hY.1 hP)) (by linarith); apply mul_le_mul_of_nonneg_right _ (by positivity); linarith [mul_le_mul_of_nonneg_right hfit.κ_le (sq_nonneg ℓ.threshold)]
end Initial  open Initial
/-- The induction begins with zero cold correction. On the large-field part only the minimal hull contributes, with one label and one factor per component. -/ theorem wilsonWeightHasExpansion (S : SimpleModel) : ∃ C₀ : ℝ, ∀ ℓ : StepParameters, ℓ.Admissible → C₀ ≤ ℓ.derivBound → ∀ β : ℝ, ℓ.y₁ ≤ β → HasExpansion S ℓ 0 β (extend (bare S β)) := by
  obtain ⟨C, hC0, hC⟩ := wilsonDerivatives S; refine ⟨C, fun ℓ hfit hCd β hβ => ?_⟩; have hβ1 : 1 ≤ β := hfit.y₁_ge.trans hβ; have hr : 2 ^ 16 ≤ clusterRange β := hfit.range_ge.trans (Construction.WilsonExpansion.clusterRange_mono (by linarith [hfit.y₁_ge]) hβ); exact ⟨fun n _ _ => ⟨measurable_wilsonWeight, fun W => (le_of_le_of_eq (Real.exp_pos _).le (bare_eq S β _).symm), fun g W => (by simp only [bare_eq, wilsonAction_gaugeTransform]), fun g W W' h => (by simp only [bare_eq, wilsonAction_of_transports h])⟩, fun _ _ _ => 0, wilsonWeight_coldExpansion hfit, pointLabelSpace S, wilsonHullWeight ℓ β, wilsonComponentFactor ℓ β, fun _ _ _ _ _ => 0, wilsonWeight_hullExpansion hfit hr hβ1 C hCd hfit.Cder_ge hC⟩
