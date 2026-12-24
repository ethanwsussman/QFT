import YangMills.Response.Contours.SizeOfAClassProof
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace YangMills.Construction.ClusterExpansionOfAStep
open TorusFields TorusLumps CoreColumns StepGas StepSettings
namespace GasColumns
open scoped Classical
variable {R : StepSetup} {n : ℕ} [NeZero n]
noncomputable def decaySumBound (δ : ℝ) : ℝ := (2 / (1 - Real.exp (-(δ / 3) / 4))) ^ 4
theorem sum_abs_le_of_far_from_one (P P' : Finset (TorusSite n)) (hP : P.Nonempty) (d g m₀ : ℕ)
    (hd : ∀ z ∈ P, ∀ z' ∈ P', d ≤ supDist z z') (hdm : 2 * (m₀ + g) ≤ d) (E : TorusSite n → ℝ) (K δ : ℝ)
    (hK : 0 ≤ K) (hδ : 0 < δ) (H : ∀ (y : TorusSite n) (m : ℕ), m₀ ≤ m →
      ((∀ z ∈ P, m + g ≤ supDist y z) ∨ (∀ z ∈ P', m + g ≤ supDist y z)) → |E y| ≤ K * Real.exp (-δ * m)) :
    ∑ y, |E y| ≤ K * Real.exp (δ * g) * decaySumBound δ * P.card * Real.exp (-(δ * d / 3)) := by
  set B : ℝ := Real.exp (-(δ * d / 3)) with hB
  have hy (y) : |E y| ≤ K * Real.exp (δ * g) * B * ∑ z ∈ P, Real.exp (-(δ / 3) * supDist y z) := by
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image P (supDist y) hP
    -- A nearest point in P also bounds the distance to P' from below.
    let r := supDist y z; let m := max r (d - r) - g
    have hfar : (∀ u ∈ P, m + g ≤ supDist y u) ∨ (∀ u ∈ P', m + g ≤ supDist y u) := by
      rcases le_total (d - r) r with h | h
      · exact Or.inl fun u hu => le_trans (by omega : m + g ≤ r) (hmin u hu)
      · right; intro u hu; have hu' := (hd z hz u hu).trans (supDist_triangle z y u)
        rw [supDist_comm z y] at hu'; omega
    have h1 := H y m (by omega) hfar
    have hreal : (d : ℝ) + supDist y z ≤ 3 * ((m : ℝ) + g) := by
      exact_mod_cast (show d + supDist y z ≤ 3 * (m + g) by omega)
    have h2 : Real.exp (-δ * m) ≤ Real.exp (δ * g) * B * Real.exp (-(δ / 3) * supDist y z) := by
      rw [hB, ← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 hK).trans ?_); rw [← mul_assoc K, ← mul_assoc K]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun u => Real.exp (-(δ / 3) * supDist y u)) (fun _ _ => (Real.exp_pos _).le) hz) (by positivity)
  refine (Finset.sum_le_sum (fun y _ => hy y)).trans ?_; rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum (z) (_ : z ∈ P) := sum_exp_neg_mul_supDist_le (β := δ / 3) (by positivity) z
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum) (by positivity : 0 ≤ K * Real.exp (δ * g) * B)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]; unfold decaySumBound; ring

theorem setGap_le_nearGap {θ θ' : GasSupport R n} (h : ¬ θ.FarApart θ') : setGap θ.core θ'.core ≤ nearGap R.range := by
  simp only [GasSupport.FarApart, not_forall, not_lt] at h; obtain ⟨z, hz, z', hz', hzz⟩ := h
  have h1 := setGap_le (GasSupport.parentBlock_mem_core (θ := θ) hz)
    (GasSupport.parentBlock_mem_core (θ := θ') hz')
  have h2 := TorusBalls.supDist_parentBlock_le_div_add_one R.params.side z z'
  have h3 := Nat.div_le_self (supDist z z') R.params.side
  unfold nearGap; omega
noncomputable def loss (rt : ℝ) : ℝ := 2 * Real.exp (7 * rt / 64 * 2) * decaySumBound (7 * rt / 64)

/- The logarithm is a sum of local block terms. In its mixed difference
    every block is far from at least one of the two changed spins. -/
theorem doubleRatioBound_of_gap (G : GasGround R n) (hfit : R.params.Admissible)
    (hr : 192 * loss R.params.rt / R.params.rt ≤ R.range)
    (hset : ∀ σ : G.Config, G.pairConstraint.IsAdmissible σ → (G.settingOf (G.familyOf σ)).IsAdmissible) (lam : ℝ)
    (hpos : ∀ c, G.pairConstraint.IsAdmissible c → 0 < G.weight c)
    (hlog : ∀ c, G.pairConstraint.IsAdmissible c → Real.log (G.weight c) =
      ∑ Y, (G.settingOf (G.familyOf c)).blockActivity lam Y)
    (hloc : ∀ (s s' : ChartSetting R n) (Y : TorusSite n) (m : ℕ), s.IsAdmissible → s'.IsAdmissible →
      (R.range : ℝ) / (4 * R.params.side) ≤ m → SettingsAgreeNear s s' Y Y m →
      |s.blockActivity lam Y - s'.blockActivity lam Y| ≤ Real.exp (-(7 * R.params.rt / 64) * m))
    {i j : G.GasSpin} (hA : nearGap R.range < setGap i.1.core j.1.core) : G.pairConstraint.DoubleRatioBound G.weight i j
      ((i.1.core.card : ℝ) * Real.exp (-(R.params.rt * (setGap i.1.core j.1.core : ℝ) / 32))) := by
  let d := setGap i.1.core j.1.core; let δ := 7 * R.params.rt / 64
  have hrt := hfit.rt_pos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hi := core_nonempty_of_gasSpin G i; unfold nearGap at hA
  have hdm : 2 * (R.range + 2) ≤ d := by unfold d; omega
  have hk : loss R.params.rt ≤ Real.exp (R.params.rt * d / 192) := by
    have he := (div_le_iff₀ hrt).mp (hr.trans (show (R.range : ℝ) ≤ d by exact_mod_cast (show R.range ≤ d by omega)))
    linarith [Real.add_one_le_exp (R.params.rt * d / 192)]
  intro σ τ s hσ hτ hd; let a := Function.update σ i s; let b := Function.update τ i s
  let c := Function.update σ i (G.pairConstraint.vacant i)
  let e := Function.update τ i (G.pairConstraint.vacant i)
  have hc := Dobrushin.isAdmissible_update_vacant_of_isAdmissible_update hσ
  have he := Dobrushin.isAdmissible_update_vacant_of_isAdmissible_update hτ
  let F := fun (q : G.Config) (Y : TorusSite n) => (G.settingOf (G.familyOf q)).blockActivity lam Y
  let E := fun Y => (F a Y - F b Y) - (F c Y - F e Y)
  have near (Y : TorusSite n) (m : ℕ) (hm : R.range ≤ m)
      (hfar : (∀ z ∈ i.1.core, m + 2 ≤ supDist Y z) ∨ (∀ z ∈ j.1.core, m + 2 ≤ supDist Y z)) :
      |E Y| ≤ 2 * Real.exp (-δ * m) := by
    have hm' : (R.range : ℝ) / (4 * R.params.side) ≤ m := by
      have hL : (1 : ℝ) ≤ R.params.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.params.side)
      rw [div_le_iff₀ (by positivity)]
      exact (Nat.cast_le.mpr hm).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
    have key (k : G.GasSpin) (hf : ∀ z ∈ k.1.core, m + 2 ≤ supDist Y z)
        {x y : G.Config} (hx : G.pairConstraint.IsAdmissible x) (hy : G.pairConstraint.IsAdmissible y)
        (heq : ∀ l, l ≠ k → x l = y l) : |F x Y - F y Y| ≤ Real.exp (-δ * m) :=
      hloc _ _ Y m (hset x hx) (hset y hy) hm' (agree_of_one_far_spin G hfit.L_odd hf heq)
    dsimp only [E]; rw [two_mul]
    rcases hfar with h | h
    · rw [sub_sub_sub_comm]
      exact (abs_sub _ _).trans (add_le_add (key i h hσ hc (fun k hk => by simp only [a, c, Function.update_of_ne hk]))
        (key i h hτ he (fun k hk => by simp only [b, e, Function.update_of_ne hk])))
    · have heq (u : G.SpinValue i) (k : G.GasSpin) (hk : k ≠ j) :
          Function.update σ i u k = Function.update τ i u k := by
        by_cases hki : k = i
        · subst k; simp
        · simp only [Function.update_of_ne hki, hd k hk]
      exact (abs_sub _ _).trans (add_le_add (key j h hσ hτ (heq s)) (key j h hc he (heq _)))
  have hs := sum_abs_le_of_far_from_one i.1.core j.1.core hi d 2 R.range
    (fun _ hy _ hy' => setGap_le hy hy') hdm E 2 δ (by norm_num) hδ near
  refine (GasComparison.mul_le_exp_mul_of_abs_log_sub_le (hpos b hτ) (hpos a hσ) (hpos e he) (hpos c hc) ?_).1
  rw [hlog a hσ, hlog b hτ, hlog c hc, hlog e he, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  change |∑ Y, E Y| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans ?_); push_cast
  calc loss R.params.rt * (i.1.core.card : ℝ) * Real.exp (-(δ * d / 3))
      ≤ Real.exp (R.params.rt * d / 192) * (i.1.core.card : ℝ) * Real.exp (-(δ * d / 3)) := by gcongr
    _ = _ := by
      rw [mul_comm _ (i.1.core.card : ℝ), mul_assoc, ← Real.exp_add]; dsimp [δ, d]; ring_nf
end GasColumns
open scoped Classical
open GasColumns in
theorem gasColumnsSmall_proof (hw : GasIsActivityBounded) (hs : GasConfigIsAdmissibleSetting)
    (hcl : Dobrushin.ActivityConditionalLawsStatement) (hcount : ClusterSumBound) (hf1 : CouplingFloorExists)
    (hl : FastDensityLocality) (hlog : LogIntegralEqSumActivity) (hmass : SettingMassEqIntegral) :
    GasColumnsSmall := by
  refine AtSmallStepRate.mono (hw.and (hl.and (hlog.and hmass))) ?_
  rintro T hT ⟨⟨y₁, hw⟩, ⟨yL, hl⟩, ⟨yM, hlog⟩, ⟨yS, hmass⟩⟩
  let A (rt : ℝ) := (2 / (1 - Real.exp (-(rt / 2 ^ 8)))) ^ 4
  let K := max 1 (max (16 * A T.rt) (192 * loss T.rt / T.rt))
  obtain ⟨yF, hF⟩ := StepFloors.eventuallyAbove T hT K 1 (lt_of_lt_of_le (by positivity) (le_max_left _ _)) one_pos
  let y₂ := max (max yL yM) (max yS yF); have hc := hT.gasRate_pos
  obtain ⟨y₃, hs⟩ := hs T hT; obtain ⟨y₄, hf1⟩ := hf1 T.gasRate T.side T.rt hc
  refine ⟨max y₁ (max y₂ (max y₃ (max y₄ T.floorMin))), fun y hy R hR hxx n _ G hG off => ?_⟩
  simp only [y₂, max_le_iff] at hy; obtain ⟨b₁, ⟨⟨bL, bM⟩, bS, bF⟩, b₃, b₄, b₆⟩ := hy
  have hx := hR.le_coupling; have hfit := hR.params_admissible hT b₆
  have hcf : R.params.RangeFloor T.gasRate := by
    rw [hR.params_eq]; exact fun x hx' => hf1 x (b₄.trans hx')
  have hy₁ : R.params.y₁ ≤ R.coupling := by rwa [hR.params_eq]
  have hn₀ : T.n₀ ≤ n := by simpa only [hR.n₀_eq] using GasGround.canonical_side_le hG
  have hset := fun c => hs y b₃ R hR hxx n G hG c
  have hbound : K ≤ R.range := (hF R.coupling (bF.trans hx)).range_ge
  have hr' : 192 * loss R.params.rt / R.params.rt ≤ R.range := by
    rw [hR.rt_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hbound)
  have h := hw y b₁ R hR hxx n G hG off; have hrt' : 0 < R.params.rt := hR.rt_eq ▸ hT.rt_pos
  have hcore := core_nonempty_of_gasSpin G
  have hsum (y' : TorusSite n) : ∑ i : G.GasSpin with y' ∈ i.1.core,
      G.spinActivity T.gasRate i * (i.1.core.card : ℝ) ^ 4 *
      Real.exp (2 * R.params.rt * (siteDiameter i.1.core : ℝ)) ≤ Real.exp (-(8 * T.gasRate * R.coupling)) := by
    exact gasSumAtBlock_le hcount G Finset.univ hfit hc hcf hy₁ y'
  obtain ⟨p1, p2, -, hlaw⟩ := hcl G.GasSpin G.SpinValue G.pairConstraint (G.referenceMeasureOff off) G.weight
    (G.spinActivity T.gasRate) h
  -- The range floor already absorbs both the exponential shift and the lattice sum.
  have hr1 : (1 : ℝ) ≤ R.range := (le_max_left _ _).trans hbound
  have hcx : (2 ^ 16 + 2 ^ 7 * R.params.rt) * R.range ≤ T.gasRate * R.coupling :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by norm_num : (4 : ℕ) ≠ 0)) (by positivity)).trans (hcf _ hy₁).2
  have hcol : Real.exp (-(8 * T.gasRate * R.coupling)) *
      (8 * columnConstant R.params.rt (nearGap R.range)) ≤ 1 / 2 := by
    have ha : 16 * A R.params.rt ≤ R.range := by
      rw [hR.rt_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hbound)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      _ = Real.exp (-(8 * T.gasRate * R.coupling) + R.params.rt / 32 * nearGap R.range) *
          (16 * A R.params.rt) := by
        rw [Real.exp_add]; unfold columnConstant A; ring
      _ ≤ Real.exp (-(8 * T.gasRate * R.coupling) + R.params.rt / 32 * nearGap R.range) * Real.exp R.range :=
        mul_le_mul_of_nonneg_left (ha.trans (by linarith only [Real.add_one_le_exp (R.range : ℝ)])) (Real.exp_pos _).le
      _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff, nearGap]
        push_cast; nlinarith only [hcx, hr1, hrt', mul_le_mul_of_nonneg_left hr1 hrt'.le]
  refine ⟨h, ⟨p1, p2, fun Y => ?_, fun Y => ?_⟩⟩
  · let M := Finset.univ.filter fun i : G.GasSpin => Y ∈ i.1.core
    haveI : IsProbabilityMeasure (G.gibbsLawOff off) := p1
    calc
      _ ≤ (G.gibbsLawOff off).real (⋃ i ∈ M, {σ : G.Config | σ i ≠ G.pairConstraint.vacant i}) := by
        refine measureReal_mono (fun σ hσ => ?_) (measure_ne_top _ _); by_contra hn
        exact hσ fun i hi => Classical.byContradiction fun hne =>
          hn (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.mem_core⟩) hne)
      _ ≤ ∑ i ∈ M, (G.gibbsLawOff off).real {σ : G.Config | σ i ≠ G.pairConstraint.vacant i} :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ M, G.spinActivity T.gasRate i := Finset.sum_le_sum fun i _ => hlaw i
      _ ≤ Real.exp (-(8 * T.gasRate * R.coupling)) := by
        exact (Finset.sum_le_sum fun i _ => spinActivity_le_weight G T.gasRate hfit i).trans (hsum Y)
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hcx, hr1, hrt', mul_le_mul_of_nonneg_left hr1 hrt'.le])
  · have hw := GasComparison.coreWeightFrom_pos G Y; refine ⟨@fun i j => ?_, hw, @fun i j hij => ?_, fun j => ?_⟩
    · have := h.activity_nonneg i
      unfold GasGround.influenceMatrix spinInfluenceBound; positivity
    · unfold GasGround.influenceMatrix spinInfluenceBound
      refine Dobrushin.kernel_change_le hcl h i j hij _ fun ht => ?_
      have hn : nearGap R.range < setGap i.1.core j.1.core := lt_of_not_ge fun hn => by
        have hD : (setGap i.1.core j.1.core : ℝ) ≤ nearGap R.range := Nat.cast_le.mpr hn
        have hc1 : (1 : ℝ) ≤ i.1.core.card := by exact_mod_cast Finset.card_pos.mpr (hcore i)
        exact ht.not_ge (one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_exp (by
          linarith [mul_le_mul_of_nonneg_left hD hrt'.le])))
      have hA : i.1.FarApart j.1 := by by_contra hh; exact hn.not_ge (setGap_le_nearGap hh)
      refine ⟨fun _ _ => Or.inr (Or.inr hA),
        (i.1.core.card : ℝ) * Real.exp (-(R.params.rt * (setGap i.1.core j.1.core : ℝ) / 32)),
        by positivity, ?_, doubleRatioBound_of_gap G hfit hr' hset T.lam h.pos_of_admissible ?_ ?_ hn⟩
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
        linarith [show 0 ≤ R.params.rt / 32 * (nearGap R.range : ℝ) by positivity]
      · intro c hc; obtain ⟨-, hp, hm⟩ := hmass y bS R hR n hn₀ _ (hset c hc)
        rw [GasGround.weight, if_pos hc, hm, ENNReal.toReal_ofReal hp.le]
        exact hlog y bM R hR n hn₀ _ (hset c hc)
      · intro s s' Y m hs hs' hm ha
        rw [hR.rt_eq, neg_mul]; exact (hl y bL R hR n n hn₀ hn₀ s s' Y Y m hs hs' hm ha).1
    · have m2 := columnSumBound_holds n G.GasSpin (fun i => i.1.core) (G.spinActivity T.gasRate)
        Y R.params.rt _ (nearGap R.range) hrt' hcore h.activity_nonneg hsum j
      refine m2.trans ?_; rw [div_eq_mul_one_div (G.coreWeightFrom Y j) 2]
      rw [mul_left_comm _ (8 : ℝ), ← mul_assoc] at hcol; exact mul_le_mul_of_nonneg_left hcol (hw j).le
open Dobrushin BlockAverages ColdStepAtMirrorFrames RenormalizationStepParameters
namespace GasActivity
variable {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n)
theorem referenceMeasureOff_vacant (off : G.GasSpin → Prop) (i : G.GasSpin) :
    G.referenceMeasureOff off i {G.pairConstraint.vacant i} = 1 := by
  change G.referenceMeasureOff off i {Sum.inl ()} = 1; rw [← Measure.restrict_apply_univ]
  unfold GasGround.referenceMeasureOff; split_ifs
  · rw [map_inl_dirac_unit, dirac_vacant_restrict, Measure.dirac_apply_of_mem (Set.mem_univ _)]
  · rw [withNoneMeasure_restrict_vacant, Measure.dirac_apply_of_mem (Set.mem_univ _)]
theorem setLIntegral_compl_vacant_le (off : G.GasSpin → Prop) (i : G.GasSpin) (f : G.SpinValue i → ℝ≥0∞) : ∫⁻ s in
    {G.pairConstraint.vacant i}ᶜ, f s ∂G.referenceMeasureOff off i ≤ ∫⁻ v, f (Sum.inr v) ∂G.spinStateMeasure i := by
  change ∫⁻ s in {Sum.inl ()}ᶜ, f s ∂G.referenceMeasureOff off i ≤ _
  have hnull : (Measure.map Sum.inl (Measure.dirac ()) : Measure (G.SpinValue i)).restrict {Sum.inl ()}ᶜ = 0 := by
    rw [map_inl_dirac_unit, restrict_dirac' measurableSet_vacant.compl]; simp
  unfold GasGround.referenceMeasureOff; split_ifs
  · rw [hnull, lintegral_zero_measure]; exact bot_le
  · unfold withNoneMeasure
    have h : MeasurableEmbedding (Sum.inr : G.SpinState i → G.SpinValue i) :=
      ⟨Sum.inr_injective, measurable_inr, fun _ hs => hs.inr_image⟩
    rw [Measure.restrict_add, hnull, zero_add, ← h.lintegral_map]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
theorem weightDensity_eq (σ : G.Config) : G.pairConstraint.weightDensity G.weight σ = ENNReal.ofReal (G.weight σ) := by
  unfold PairConstraint.weightDensity GasGround.weight
  split_ifs <;> simp
theorem lintegral_compl_vacant_le_of {c : ℝ} (off : G.GasSpin → Prop)
    (i : G.GasSpin) (σ : G.Config) (hσ : G.pairConstraint.IsAdmissible σ) (D : G.SpinValue i → ℝ≥0∞)
    (size : ∀ σ : G.Config, G.pairConstraint.IsAdmissible σ →
      σ i = Sum.inl () → (∀ j, σ j = Sum.inl () ∨ i.1.FarApart j.1) →
      ∫⁻ v, D (Sum.inr v) * ENNReal.ofReal (G.weight (Function.update σ i (Sum.inr v))) ∂(G.spinStateMeasure i) ≤
        ENNReal.ofReal (G.spinActivity c i) * ENNReal.ofReal (G.weight σ)) :
    ∫⁻ s in {G.pairConstraint.vacant i}ᶜ,
        D s * G.pairConstraint.weightDensity G.weight (Function.update σ i s) ∂G.referenceMeasureOff off i ≤
      ENNReal.ofReal (G.spinActivity c i) *
        G.pairConstraint.weightDensity G.weight (Function.update σ i (G.pairConstraint.vacant i)) := by
  refine (setLIntegral_compl_vacant_le G off i
    (fun s => D s * G.pairConstraint.weightDensity G.weight (Function.update σ i s))).trans ?_
  set σ₀ := Function.update σ i (G.pairConstraint.vacant i) with hσ₀
  have hadm : G.pairConstraint.IsAdmissible σ₀ := VacantSpin.isAdmissible_update_vacant G.pairConstraint hσ i
  have hup (s) : Function.update σ₀ i s = Function.update σ i s := by simp only [hσ₀, Function.update_idem]
  by_cases hcomp : ∀ j, σ₀ j = Sum.inl () ∨ i.1.FarApart j.1
  · simpa only [weightDensity_eq, hup] using size σ₀ hadm (by simp [hσ₀]; rfl) hcomp
  · simp only [not_forall, not_or] at hcomp; obtain ⟨j, hj, hA⟩ := hcomp
    have hji : j ≠ i := by
      rintro rfl; exact hj (by simp [hσ₀]; rfl)
    have hz (v : G.SpinState i) : G.pairConstraint.weightDensity G.weight (Function.update σ i (Sum.inr v)) = 0 := by
      refine if_neg fun hv => ?_; have := hv i j hji.symm
      simp only [Function.update_self, Function.update_of_ne hji] at this; rcases this with h | h | h
      · cases h
      · apply hj; simpa only [hσ₀, Function.update_of_ne hji] using h
      · exact hA h
    simp only [hz]; simp
end GasActivity
open GasActivity in
theorem gasIsActivityBounded (hS : InsertClassMassBound) (hFac : ActivityIsMeasurable)
    (hAllow : AllowedStatesMeasurable) (hs : GasConfigIsAdmissibleSetting)
    (hb : WeightedResponses.gasIntegrandMeasurableStatement) (hd : SettingMassEqIntegral) : GasIsActivityBounded := by
  have hsz := clusterIntegralWithLabelWeight_holds hS hd hFac hAllow hs
  refine AtSmallStepRate.mono (AtSmallStepRate.and hsz hd) ?_; rintro T hT ⟨⟨y₁, hsz⟩, ⟨y₂, hd⟩⟩
  obtain ⟨y₃, hs⟩ := hs T hT; obtain ⟨y₄, hb⟩ := hb T hT
  refine ⟨max y₁ (max y₂ (max y₃ y₄)), fun y hy R hR hxx n _ G hG off => ?_⟩
  obtain ⟨b₁, ⟨b₂, hThresholdRightRight⟩⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  obtain ⟨b₃, b₄⟩ := max_le_iff.mp hThresholdRightRight
  have hn₀ : T.n₀ ≤ n := by simpa only [hR.n₀_eq] using GasGround.canonical_side_le hG
  have hmeas : Measurable G.weight := by
    convert (hb y b₄ R hR hxx n G hG _ isCaseFunctional_one).ennreal_toReal using 2 with σ
    unfold GasGround.gasIntegrand GasGround.weight
    split_ifs <;> simp [ChartSetting.settingIntegral, settingMass]
  have hpos (σ : G.Config) (hσ : G.pairConstraint.IsAdmissible σ) : 0 < G.weight σ := by
    obtain ⟨-, hp, hm⟩ := hd y b₂ R hR n hn₀ _ (hs y b₃ R hR hxx n G hG σ hσ)
    rwa [GasGround.weight, if_pos hσ, hm, ENNReal.toReal_ofReal hp.le]
  exact
    { measurableSet_admissible := GasWeight.measurableSet_admissible G
      measurable := hmeas
      pos_of_admissible := hpos
      measurableSet_vacant := fun i => measurableSet_vacant (α := G.SpinState i)
      measure_vacant := referenceMeasureOff_vacant G off
      activity_nonneg := fun i => (Real.exp_pos _).le
      lintegral_compl_vacant_le := fun i σ hσ => by
        simpa only [one_mul] using lintegral_compl_vacant_le_of G (c := T.gasRate) off i σ hσ (fun _ => 1)
          (fun τ ht hv ha => by
            exact hsz y b₁ R hR hxx n G τ i hG ht hv ha (fun _ => 1)
              fun hrow hside hfar a => by
                simpa only [GasGround.scoredLabelIntegrand, Finset.sum_const_zero, Real.exp_zero,
                  ENNReal.ofReal_one, mul_one] using G.ofReal_exp_supportPrice_mul_scored_le_one
                    (WeightedResponses.PriceBoundsScore.zero_of_hull hrow.2) hside hfar a) }
end YangMills.Construction.ClusterExpansionOfAStep
