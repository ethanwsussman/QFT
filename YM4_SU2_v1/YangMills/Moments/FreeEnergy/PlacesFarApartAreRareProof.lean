import YangMills.Flow.FreeEnergy.SitesAlongAClassProof
import YangMills.Moments.Correlations.TheChainMovesWithATranslationProof
import YangMills.Moments.FreeEnergy.BadBlocksArePaid
import YangMills.Flow.FreeEnergy.FreeEnergyBeforeTheFloor
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.HullsInEveryVolume
open TorusFields TorusLumps StepSettings RenormalizationStepParameters StepCosts StepReturn StepMarks WeightedResponses BlockAverages
  LumpContours ColdStepAtMirrorFrames FreeEnergies HullTrees TopLevelSites ClusterExpansionOfAStep ResponseInTheExpansion
section Count
variable {ℓ : TorusLumps.StepParameters} {n : ℕ} [NeZero n]
open Classical
-- Each separated unit can be charged to a distinct centre, whether it
-- comes from a hot plaquette or a bad block.
private theorem card_le_charges (hfit : ℓ.Admissible) (hLn : ℓ.side ∣ n) {W : TorusField n} {r : ℕ}
    {A : Finset (TorusSite n)} (hA : Separated (2 ^ 17 + 8 * r) A) (B : Finset (TorusSite n))
    (hh : ∀ z ∈ A, ContainsHotPlaquette ℓ W (box z (4 * r)) ∨ ∃ b ∈ B, b ∈ box z (4 * r)) :
    A.card ≤ (torusHotLumps ℓ W).card + B.card := by
  let C := (torusHotLumps ℓ W).image lumpCenter ∪ B
  have hch (z) (hz : z ∈ A) : ∃ v ∈ C, supDist v z ≤ 2 ^ 14 + 4 * r := by
    rcases hh z hz with ⟨p, hp, hs⟩ | ⟨b, hb, hin⟩
    · simp only [TorusFields.plaquettesIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hv := base_mem_plaquetteVertices p.1 p.2.1 p.2.2
      have hl := (mem_torusHotLumps_iff ℓ hfit hLn W (torusLumpOf ℓ p.1)).mpr
        ⟨p.1, p.2.1, p.2.2, hp.1, hs, p.1, hv, rfl⟩
      refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem lumpCenter hl),
        (supDist_triangle _ p.1 z).trans (Nat.add_le_add ?_ (mem_box_iff.1 (hp.2 _ hv)))⟩
      have hm := exists_centre_of_torusLumpOf hfit hLn p.1
      rw [TorusFields.supDist_comm, lumpCenter, dif_pos hm]; exact hm.choose_spec _ (mem_torusLumpOf_self p.1)
    · exact ⟨b, Finset.mem_union_right _ hb, (mem_box_iff.1 hin).trans (Nat.le_add_left _ _)⟩
  choose! v hv hd using hch
  refine le_trans (b := C.card) (Finset.card_le_card_of_injOn v hv ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _))
  intro z hz z' hz' he; by_contra hne
  have h₁ := hd z hz
  have h₂ := hd z' hz'; rw [← he] at h₂
  have hsep := hA z hz z' hz' hne
  have ht := TorusFields.supDist_triangle_left z (v z) z'; omega
end Count
variable {A D : Type} [MeasurableSpace A] [MeasurableSpace D] {μ : Measure A} {ρ : Measure D}
  [SFinite ρ] {w : A × D → ℝ} in
private theorem withDensity_snd_preimage (hw : Measurable w) {B : Set D} (hB : MeasurableSet B) :
    ((μ.prod ρ).withDensity fun u => ENNReal.ofReal (w u)) (Prod.snd ⁻¹' B) =
      ∫⁻ a, ∫⁻ d in B, ENNReal.ofReal (w (a, d)) ∂ρ ∂μ := by
  have hB' : MeasurableSet ((Prod.snd : A × D → D) ⁻¹' B) := measurable_snd hB
  rw [withDensity_apply _ hB', ← lintegral_indicator hB',
    lintegral_prod _ (hw.ennreal_ofReal.indicator hB').aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_indicator hB]; exact lintegral_congr fun d => rfl
variable (R : StepSetup) {n : ℕ} [NeZero n] in
private theorem sum_stepBaseLaw_le (W : TorusField (n * R.params.side)) :
    ∑ b : BaseChoice R.params.side n, baseLaw (R := R) W b ≤ 1 := by
  classical
  unfold baseLaw
  rw [Finset.sum_ite_mem Finset.univ, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : ((baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)).card : ℝ) = 0
  · simp [h0]
  · rw [mul_one_div, div_self h0]

variable {ℓ : TorusLumps.StepParameters} {n : ℕ} [NeZero n] in
private theorem prod_bondKernel_le (x Cl : ℝ) (W : TorusField (n * ℓ.side)) (V : TorusField n) (b : BaseChoice ℓ.side n)
    (hom : ∀ e : TorusBond n, logPartitionGap (ℓ.coupling * x * meanNorm ℓ W b e) ≤ Cl) :
    ∏ c : (stepBlockFrame ℓ.side n).Cell × Fin 4,
        bondKernel ℓ x (readAtLevel (stepBlockFrame ℓ.side n) 0 W) (readAtLevel (stepBlockFrame ℓ.side n) 1 V) b c ≤
      Real.exp (-(ℓ.coupling * x) * ∑ e : TorusBond n, bondFit ℓ W V b e + 4 * (n : ℝ) ^ 4 * Cl) := by
  rw [ClusterExpansionOfAStep.prod_bondKernel_eq ℓ x W V b]
  apply Real.exp_le_exp.mpr; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 := Finset.sum_le_card_nsmul Finset.univ
    (fun e : TorusBond n => logPartitionGap (ℓ.coupling * x * meanNorm ℓ W b e)) Cl (fun e _ => hom e)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, card_torusSite] at h2
  have h3 : ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4 := by simp
  rw [h3] at h2; linarith
section BadMass
open scoped Classical
variable (R : StepSetup) {n : ℕ} [NeZero n]
private def badOutcomes (k : ℕ) : Set (StepOutcome R.params n) :=
  {d | k ≤ (((d.2.2 : Finset (TorusBond (n * R.params.side)))).image fun e => parentBlock R.params.side e.1).card}
private def badOutcomeMass (k : ℕ) (W : TorusField (n * R.params.side)) : ENNReal :=
  ∫⁻ d in badOutcomes R (n := n) k, ENNReal.ofReal (stepOutcomeDensity R W d) ∂(stepReferenceMeasure R.params n)
private theorem measurableSet_badOutcomes (k : ℕ) : MeasurableSet (badOutcomes R (n := n) k) := by
  have h : MeasurableSet {bad : BondSet (n * R.params.side) | k ≤ (by classical exact
      ((bad : Finset (TorusBond (n * R.params.side))).image fun e => parentBlock R.params.side e.1).card)} :=
    MeasurableSpace.measurableSet_top
  exact (measurable_snd.comp measurable_snd) h
private theorem badOutcomeMass_mul_le (hS : StepTransitionDensityBounds) (hc : IsCutoff R.ballRadius R.barrierFn)
    (hB : R.HasMeasurableMarkLaw n) (k : ℕ) (W : TorusField (n * R.params.side)) (e Kk : ℝ) (he : 0 ≤ e) (hKk : 0 ≤ Kk)
    (hpt : ∀ (b : BaseChoice R.params.side n) (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side))),
      b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W) → markLaw R W V bad ≠ 0 →
      k ≤ (bad.image fun e => parentBlock R.params.side e.1).card →
      (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
        bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
          (readAtLevel (stepBlockFrame R.params.side n) 1 V) b c) * e ≤ Kk) :
    badOutcomeMass R k W * ENNReal.ofReal e ≤ ENNReal.ofReal Kk := by
  have hbm := measurableSet_badOutcomes R (n := n) k
  let f (d : StepOutcome R.params n) := ENNReal.ofReal (stepOutcomeDensity R W d) * ENNReal.ofReal e
  have hm : Measurable f :=
    (((WeightedResponses.measurable_stepOutcomeDensity R (n := n) hS hB).comp
      (measurable_prodMk_left (x := W))).ennreal_ofReal).mul_const _
  unfold badOutcomeMass
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hbm,
    WeightedResponses.lintegral_stepReferenceMeasure (hm.indicator hbm)]
  refine le_trans (b := ∑ b : BaseChoice R.params.side n, ENNReal.ofReal (Kk * baseLaw (R := R) W b))
    (Finset.sum_le_sum fun b _ => ?_) ?_
  · refine le_trans (b := ∫⁻ _ : TorusField n, ENNReal.ofReal (Kk * baseLaw (R := R) W b) ∂(fieldHaar n))
      (lintegral_mono fun V => ?_) (by simp)
    have hb₀ := mul_nonneg hKk (ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field (R := R) W b)
    have hs : ∑ bad : BondSet (n * R.params.side), markLaw R W V bad = 1 := FreeEnergiesOfTheFlow.sum_markLaw R W V
    refine le_trans (b := ∑ bad : BondSet (n * R.params.side),
      ENNReal.ofReal (Kk * baseLaw (R := R) W b * markLaw R W V bad)) (Finset.sum_le_sum ?_) ?_
    · intro bad _; by_cases hd : (b, V, bad) ∈ badOutcomes R (n := n) k
      · rw [Set.indicator_of_mem hd]
        change ENNReal.ofReal (stepOutcomeDensity R W (b, V, bad)) * ENNReal.ofReal e ≤ _
        rw [← ENNReal.ofReal_mul' he]; apply ENNReal.ofReal_le_ofReal
        change stepTransitionDensity R.params R.coupling W b V * markLaw R W V bad * e ≤ _
        by_cases hb : b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W)
        · by_cases hz : markLaw R W V bad = 0
          · simp [hz]
          have hp := mul_le_mul_of_nonneg_left (hpt b V bad hb hz hd)
            (mul_nonneg (ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field (R := R) W b) (FreeEnergiesOfTheFlow.markLaw_nonneg R hc W V bad))
          simp only [stepTransitionDensity, baseLaw, if_pos hb] at hp ⊢; linarith only [hp]
        · simp [stepTransitionDensity, baseLaw, hb]
      · rw [Set.indicator_of_notMem hd]; exact bot_le
    · erw [← ENNReal.ofReal_sum_of_nonneg fun (bad : BondSet (n * R.params.side)) _ =>
        mul_nonneg hb₀ (FreeEnergiesOfTheFlow.markLaw_nonneg R hc W V bad), ← Finset.mul_sum, hs, mul_one]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg hKk
      (ClusterExpansionOfAStep.SmoothOffHull.baseLaw_nonneg_of_field (R := R) W b), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hKk (sum_stepBaseLaw_le R W))
end BadMass
section Chances
variable {ℓ : TorusLumps.StepParameters} {T : StageTower ℓ} {β Z Cm : ℝ}
open Classical in
private theorem hotLumps_probability_le {u n : ℕ} [NeZero n] (hPay : functionalBoundByLumpPrice)
    (hL : StageFacts T β Z Cm u n) (k : ℕ) :
    (markedSampleLaw T β u n).real {w | k ≤ (torusHotLumps ℓ (topField ℓ u n w)).card} ≤
      Real.exp ((Real.log 2 + 2 * ℓ.E + Cm) * (n : ℝ) ^ 4) *
        Real.exp (-((T.stage u).coupling * ℓ.κ * ℓ.threshold ^ 2 * (k : ℝ))) := by
  have hfit := hL.admissible
  have hSm := measurableSet_hotLumpPredicate ℓ n (fun H => k ≤ H.card)
  have ha : 0 ≤ ℓ.coupling := by have := hfit.a_ge; linarith
  rw [← Real.exp_add, ← sub_eq_add_neg, mul_assoc (T.stage u).coupling, mul_assoc (T.stage u).coupling]
  refine hL.event_le hPay hSm (@fun W hW => ?_)
  have hk : (k : ℝ) ≤ ((torusHotLumps ℓ W).card : ℝ) := by exact_mod_cast hW
  exact le_add_of_nonneg_of_le (TorusFields.actionAtLevel_nonneg ha _ _ _ _)
    (mul_le_mul_of_nonneg_left hk (mul_nonneg hfit.κ_pos.le (sq_nonneg _)))
private theorem badBlocks_measure_eq {s n : ℕ} [NeZero n] (hS : StepTransitionDensityBounds)
    (hcoin : T.MarksMeasurable) (k : ℕ) : Measurable (badOutcomeMass (T.stage s).toStepSetup (n := n) k) ∧
    (markedSampleLaw T β (s + 1) n) (Prod.snd ⁻¹' badOutcomes (T.stage s).toStepSetup (n := n) k) = ∫⁻ a,
    badOutcomeMass (T.stage s).toStepSetup k (topField ℓ s (n * ℓ.side) a) ∂(markedSampleLaw T β s (n * ℓ.side)) := by
  have hw := WeightedResponses.measurable_stepOutcomeDensity (T.stage s).toStepSetup (n := n) hS (hcoin s n)
  have htop : Measurable fun u : MarkedSample ℓ s (n * ℓ.side) × StepOutcome ℓ n =>
      ((topField ℓ s (n * ℓ.side) u.1, u.2) : TorusField (n * ℓ.side) × StepOutcome ℓ n) :=
    ((MarkedSample.measurable_topField ℓ s (n * ℓ.side)).comp measurable_fst).prodMk measurable_snd
  exact ⟨(hw.ennreal_ofReal :).lintegral_prod_right',
    withDensity_snd_preimage (μ := markedSampleLaw T β s (n * ℓ.side)) (ρ := stepReferenceMeasure ℓ n)
      (hw.comp htop) (measurableSet_badOutcomes (T.stage s).toStepSetup (n := n) k)⟩
end Chances
-- Numbers
-- In both branches the input volume is at most the volume one step below.
private theorem event_exponent_le {N X Y C b r L4 Cl Cd : ℝ} (hN : 0 ≤ N) (hX : 1 ≤ X) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hrL : r ≤ L4) (hY : Y ≤ 2 * X) (hCl : 4 * Cl ≤ Cd * X) :
    (b + (C + 6 * Y)) * (N * r) + 4 * N * Cl ≤ (L4 * (b + |C| + 12) + Cd) * X * N := by
  have h1 : b + (C + 6 * Y) ≤ (b + |C| + 12) * X := by
    nlinarith [le_abs_self C, mul_le_mul_of_nonneg_left hX (add_nonneg hb (abs_nonneg C))]
  have h2 := mul_le_mul h1 (mul_le_mul_of_nonneg_left hrL hN) (mul_nonneg hN hr) (by positivity)
  linarith only [h2, mul_le_mul_of_nonneg_left hCl hN]
private theorem cost_paid {a b c d m N p t u : ℝ} (h : t * (d * m) ≤ t * (a + b * c ^ 2 * N + p * u))
    (G : ℝ) : -(p * t) * u + G + (-(t * a) - t * b * c ^ 2 * N) ≤ G - t * d * m := by
  linarith
-- In either event at least half the separated sites are paid for, at a
-- coupling no smaller than half the observed stage coupling.
private theorem unit_charge_le {d u s A k p : ℝ} (hd : d ≤ p / 4) (hu : u ≤ 2 * s) (ha : A ≤ 2 * k)
    (hu0 : 0 ≤ u) (ha0 : 0 ≤ A) (hp : 0 ≤ p) (hs : 0 ≤ s) : d * u * A ≤ s * p * k := by
  calc _ ≤ p / 4 * (2 * s) * (2 * k) := mul_le_mul (mul_le_mul hd hu hu0 (by positivity)) ha ha0 (by positivity)
    _ = _ := by ring
-- The same affine comparison pays for the two logarithms of the previous coupling.
private theorem log_affine_le {u v : ℝ} (hu : 0 < u) (hv : 1 ≤ v) (h : u ≤ 2 * v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : Real.log (a + b * u) ≤ Real.log (a + 2 * b) + Real.log v := by
  rw [← Real.log_mul (by positivity) (by positivity)]; apply Real.log_le_log (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left h hb.le, mul_le_mul_of_nonneg_left hv ha]

open Classical in
theorem separatedUnitsRare (hS : StageDensity.stageStateDensityStatement)
    (hMass : freeEnergyLowerBoundStatement) (hBad : badBlocksPaidByEnergy)
    (hM : flowFunctionalIntegral) (hPay : functionalBoundByLumpPrice) (hOm : LogPartitionGapLogGrowth)
    (hSD : StepTransitionDensityBounds) (hWB : chainMeasurabilityStatement) : separatedUnitsRareStatement := by
  unfold freeEnergyLowerBoundStatement at hMass
  choose! Cm yM HM using hMass
  obtain ⟨Co, hCo, hom⟩ := hOm
  refine ⟨fun Tb => (Tb.side : ℝ) ^ 4 * (Real.log 2 + 2 * Tb.E + |Cm Tb| + 12) +
    4 * Co * (Real.log (2 + 2 * Tb.coupling) + 1), ?_⟩
  have density : HullTrees.EventuallyInParameters (fun Tb _ y => StageDensity.stageStateDensityAt Tb y) := by
    intro a ha; obtain ⟨L₀, rt₀, hrt, hA⟩ := hS a ha
    exact ⟨L₀, rt₀, 0, hrt, fun L hodd hL₀ Tb hTa hTL hT _ _ hrtT _ =>
      ⟨0, fun _ _ _ _ _ _ => hA L hodd hL₀ Tb hTa hTL hT hrtT⟩⟩
  refine HullTrees.EventuallyInParameters.mono_above density fun Tb hD => ?_
  let R₀ := 4 * Tb.n₀ + 2 ^ 16
  have hN := StepFloors.N_pos hD 0; have hσ := hD.σ_pos
  obtain ⟨yF, hF⟩ := StepFloors.eventuallyAbove Tb hD
    (max (R₀ : ℝ) (Tb.N 0 * Tb.threshold)) 1 (lt_max_of_lt_right (by positivity)) one_pos
  refine ⟨max (yM Tb) (max yF (4 * Tb.B + 3)), @fun y hy Kr hfit _ hR A₁ => ?_⟩
  obtain ⟨hy2, hy4, hy6⟩ := (max_le_iff.mp hy).imp id max_le_iff.mp
  have hB0 : 0 < Tb.B := hfit.B_pos; have hκ0 : 0 < Tb.κ := hD.κ_pos
  have hcE0 : 0 < Tb.cE := hD.cE_pos; have ha1 : 1 ≤ Tb.coupling := hD.a_ge
  have hE1 : 1 ≤ Tb.E := hfit.E_ge; have hyone : 1 ≤ y := by linarith
  have hRange (x : ℝ) (hx : y ≤ x) : R₀ ≤ clusterRange x := by
    exact_mod_cast (le_max_left (R₀ : ℝ) _).trans (hF x (hy4.trans hx)).range_ge
  have A₂ := HM Tb hD y hy2 hR
  intro g β K m T u n _ hAt A hne hap; have hrun := hAt.chain; have hcoin := hrun.marks
  have hProb : ∀ (s n' : ℕ) [NeZero n'], IsProbabilityMeasure (markedSampleLaw T β s n') := fun s n' _ =>
    (hWB.2.2 (Tb.stepParameters y) hfit hD.L_gt T hrun.cutoff_bottom hcoin β s n').1
  have hFacts : ∀ (j n' : ℕ) [NeZero n'], HullChainAtLevel Tb y g β K m T j n' →
      StageFacts T β (∫ W, wilsonWeight β (fineSide (Tb.stepParameters y).side j n') W
          ∂(fieldHaar (fineSide (Tb.stepParameters y).side j n')))
        (Cm Tb + 6 * Real.log (T.stage j).coupling) j n' := fun j n' _ h =>
    let hs := MomentLaw.ChainTranslation.isBlockTorusSide_of_level hD h
    let hx := (hrun.reads_flow.onFamily j h.le).le_coupling
    let tower := hrun.reads_flow.toIsTowerAtParameters.mono h.le
    stageFacts_of hfit hM tower hs (hyone.trans hx) (hRange _ hx)
      (fun hr => A₂ β j hr n' hs) (topFieldDensity_of_state A₁ tower hcoin hs)
  have hyu : y ≤ (T.stage u).coupling := (hrun.reads_flow.onFamily u hAt.le).le_coupling
  have hsideN := MomentLaw.ChainTranslation.isBlockTorusSide_of_level hD hAt
  have hLn : (Tb.stepParameters y).side ∣ n := hsideN.1
  set X : ℝ := Real.log (stageCoupling T u) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, Real.le_log_iff_exp_le (by show 0 < (T.stage u).coupling; linarith)]
    show Real.exp 1 ≤ (T.stage u).coupling; linarith [Real.exp_one_lt_d9]
  set k : ℕ := (A.card + 1) / 2 with hk
  have hAk : (A.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show A.card ≤ 2 * k by omega)
  have hn4 : (0 : ℝ) ≤ (n : ℝ) ^ 4 := by positivity
  set bb : ℝ := Real.log 2 + 2 * Tb.E with hbb
  have hbb0 : 0 ≤ bb := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  have hL4 : (1 : ℝ) ≤ (Tb.side : ℝ) ^ 4 :=
    one_le_pow₀ (by exact_mod_cast (le_trans (by norm_num) hD.L_ge : 1 ≤ Tb.side))
  have hlg : 0 ≤ Real.log (2 + 2 * Tb.coupling) := Real.log_nonneg (by linarith)
  set Cd : ℝ := 4 * Co * (Real.log (2 + 2 * Tb.coupling) + 1) with hCd
  set ee : ℝ := Real.exp (((Tb.side : ℝ) ^ 4 * (Real.log 2 + 2 * Tb.E + |Cm Tb| + 12) + Cd) * X * (n : ℝ) ^ 4 -
    unitDecayRate Tb * stageCoupling T u * (A.card : ℝ)) with hee
  have hee0 : 0 < ee := Real.exp_pos _; have hxu0 : 0 < (T.stage u).coupling := by linarith
  have hc1 : unitDecayRate Tb ≤ Tb.κ * Tb.threshold ^ 2 / 4 := by
    unfold unitDecayRate; linarith [min_le_left (Tb.κ * Tb.threshold ^ 2) Tb.cE]
  have hc2 : unitDecayRate Tb ≤ Tb.cE / 4 := by
    unfold unitDecayRate; linarith [min_le_right (Tb.κ * Tb.threshold ^ 2) Tb.cE]
  have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hHot : (markedSampleLaw T β u n).real
      {w | k ≤ (torusHotLumps (Tb.stepParameters y) (topField (Tb.stepParameters y) u n w)).card} ≤ ee := by
    refine (hotLumps_probability_le hPay (hFacts u n hAt) k).trans ?_
    rw [← Real.exp_add, hee]; apply Real.exp_le_exp.mpr
    have h1 := event_exponent_le (N := (n : ℝ) ^ 4) (X := X) (Y := X) (C := Cm Tb)
      (b := bb) (Cl := 0) (Cd := Cd) hn4 hX1 hbb0 zero_le_one hL4 (by linarith)
      (by rw [mul_zero]; positivity)
    simp only [mul_one, mul_zero, add_zero] at h1
    have h2 : unitDecayRate Tb * (T.stage u).coupling * (A.card : ℝ) ≤
        (T.stage u).coupling * Tb.κ * Tb.threshold ^ 2 * (k : ℝ) := by
      rw [mul_assoc (T.stage u).coupling]
      exact unit_charge_le hc1 (by linarith) hAk hxu0.le hA0 (by positivity) hxu0.le
    rw [← sub_eq_add_neg]; exact sub_le_sub h1 h2
  -- There are only two events. Each accounts for at least half the sites.
  suffices (markedSampleLaw T β u n).real {w | ∀ z ∈ A, IsUnit T u n w z} ≤ ee + ee by
    rw [← two_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) hee0.le)
  have := hProb u n
  cases u with
  | zero =>
    refine (measureReal_mono (@fun w hw => ?_)).trans (hHot.trans (le_add_of_nonneg_right hee0.le))
    have h1 : A.card ≤ (torusHotLumps (Tb.stepParameters y) (topField (Tb.stepParameters y) 0 n w)).card := by
      simpa using card_le_charges hfit hLn (W := topField (Tb.stepParameters y) 0 n w) hap ∅
        fun z hz => Or.elim (hw z hz) Or.inl (fun h => False.elim h)
    have h2 : 1 ≤ A.card := Finset.card_pos.mpr hne
    show k ≤ _; omega
  | succ s =>
    have hAtS := HullChainAtLevel.down s n hAt; have hLs := hFacts s (n * (Tb.stepParameters y).side) hAtS
    have hon := hrun.reads_flow.onFamily s hAtS.le
    have hys : y ≤ (T.stage s).coupling := hon.le_coupling
    have hd : |(T.stage (s + 1)).coupling - (T.stage s).coupling| ≤ 2 * Tb.B :=
      (hrun.reads_flow.step_data s hAtS.le).2.2
    obtain ⟨hd1, hd2⟩ := abs_le.mp hd
    have hxs0 : 0 < (T.stage s).coupling := by linarith
    have fl := hF (T.stage s).coupling (hy4.trans hys)
    have hrf : RangesAdmissible (clusterRange (T.stage s).coupling) (clusterRange (T.stage s).nextCoupling) :=
      ⟨hon.isStep.2.2, le_trans (Nat.le_add_left _ _) (hRange _ hyu), fl.radius_ge.1⟩
    have hρ : (T.stage s).anchorRadius = Tb.ρA := hon.anchorRadius_eq
    have hcs : IsCutoff ((Tb.stepParameters y).threshold / 64) (T.stage s).barrierFn := by
      rw [T.stage_barrierFn_eq_base]; exact hrun.cutoff_bottom
    have hpaid := hBad Tb y hD hfit (T.stage s) hρ hcs hrf (StepFloors.cold_tail_le hD fl (le_max_right _ _)) n hsideN
    set Cl : ℝ := Co * Real.log (2 + Tb.coupling * (T.stage s).coupling) with hCl
    have hax : 0 ≤ Tb.coupling * (T.stage s).coupling := by positivity
    have hom' (W : TorusField (n * (Tb.stepParameters y).side)) (b : BaseChoice (Tb.stepParameters y).side n)
        (e : TorusBond n) : logPartitionGap ((Tb.stepParameters y).coupling * (T.stage s).coupling *
          meanNorm (Tb.stepParameters y) W b e) ≤ Cl := by
      have hr0 : 0 ≤ meanNorm (Tb.stepParameters y) W b e := norm_nonneg _
      have hr1 : meanNorm (Tb.stepParameters y) W b e ≤ 1 := norm_contourMean_le _ _ _ _ _
      have hs0 := mul_nonneg hax hr0
      refine (hom _ hs0).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hCo.le)
      exact add_le_add le_rfl (mul_le_of_le_one_right hax hr1)
    set Kk : ℝ := Real.exp (4 * (n : ℝ) ^ 4 * Cl - (T.stage s).coupling * Tb.cE * (k : ℝ)) with hKk
    obtain ⟨hgm, hset⟩ := badBlocks_measure_eq (s := s) (n := n) hSD hcoin k
    have hbadc := hset.trans_le (lintegral_topField_le hPay hLs _ hgm Kk (Real.exp_pos _).le fun W => by
      refine badOutcomeMass_mul_le (T.stage s).toStepSetup (n := n) hSD hcs (hcoin s n) k W _ Kk
        (Real.exp_pos _).le (Real.exp_pos _).le (@fun b V bad hb hc hkb => ?_)
      have hp := hpaid V W b bad hb hc
      have hk1 := prod_bondKernel_le (T.stage s).coupling Cl W V b (hom' W b)
      refine (mul_le_mul_of_nonneg_right hk1 (Real.exp_pos _).le).trans ?_; rw [← Real.exp_add, hKk]
      have hcost := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkb) hcE0.le).trans hp
      exact Real.exp_le_exp.mpr (cost_paid (mul_le_mul_of_nonneg_left hcost hxs0.le) _))
    have hxu2 : (T.stage (s + 1)).coupling ≤ 2 * (T.stage s).coupling := by linarith
    have hxs2 : (T.stage s).coupling ≤ 2 * (T.stage (s + 1)).coupling := by linarith
    have hlog := log_affine_le hxs0 (hyone.trans hyu) hxs2
    have hYle : Real.log (T.stage s).coupling ≤ 2 * X := by
      have h := hlog 0 1 le_rfl one_pos; rw [zero_add, one_mul, zero_add, mul_one] at h
      have h2 : Real.log 2 ≤ X := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by linarith)
      rw [two_mul]; exact h.trans (add_le_add h2 le_rfl)
    have hCle : 4 * Cl ≤ Cd * X := by
      have h := hlog 2 Tb.coupling (by norm_num) (zero_lt_one.trans_le ha1); change _ ≤ _ + X at h
      rw [hCl, hCd, ← mul_assoc, mul_assoc (4 * Co), add_mul, one_mul]
      exact mul_le_mul_of_nonneg_left (h.trans (add_le_add (le_mul_of_one_le_right hlg hX1) le_rfl)) (by positivity)
    have hBadReal : (markedSampleLaw T β (s + 1) n).real
        (Prod.snd ⁻¹' badOutcomes (T.stage s).toStepSetup (n := n) k) ≤ ee := by
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hbadc).trans ?_
      rw [hKk, ← Real.exp_add, hee]; apply Real.exp_le_exp.mpr
      have h1 := event_exponent_le (N := (n : ℝ) ^ 4) (X := X) (Y := Real.log (T.stage s).coupling) (C := Cm Tb)
        (b := bb) (L4 := (Tb.side : ℝ) ^ 4) (Cl := Cl) (Cd := Cd) hn4 hX1 hbb0 (zero_le_one.trans hL4) le_rfl hYle hCle
      have e1 : ((n * (Tb.stepParameters y).side : ℕ) : ℝ) ^ 4 = (n : ℝ) ^ 4 * (Tb.side : ℝ) ^ 4 := by
        exact (congrArg (· ^ 4) (Nat.cast_mul n Tb.side)).trans (mul_pow _ _ _)
      rw [e1, ← add_sub_assoc]; exact sub_le_sub h1 (unit_charge_le hc2 hxu2 hAk hxu0.le hA0 hcE0.le hxs0.le)
    refine (measureReal_mono (s₂ := ({w | k ≤ (torusHotLumps (Tb.stepParameters y) (topField (Tb.stepParameters y) (s + 1) n w)).card} ∪
      (Prod.snd ⁻¹' badOutcomes (T.stage s).toStepSetup (n := n) k))) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add hHot hBadReal))
    intro w hw
    let B := (show Finset (TorusBond (n * (Tb.stepParameters y).side)) from w.2.2.2).image
      fun e => parentBlock (Tb.stepParameters y).side e.1
    have hcard : A.card ≤
        (torusHotLumps (Tb.stepParameters y) (topField (Tb.stepParameters y) (s + 1) n w)).card + B.card := by
      refine card_le_charges hfit hLn hap B fun z hz => ?_
      rcases hw z hz with h | ⟨b, hb, hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨_, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hin⟩
    change k ≤ (torusHotLumps (Tb.stepParameters y) (topField (Tb.stepParameters y) (s + 1) n w)).card ∨ k ≤ B.card
    omega
end YangMills.Construction.HullsInEveryVolume
end
