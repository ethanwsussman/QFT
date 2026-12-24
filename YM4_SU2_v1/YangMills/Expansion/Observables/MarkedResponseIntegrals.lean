import YangMills.Response.Observables.ResponseOfAStepIsBorelProof
import YangMills.Polymers.Contours.MarkedIntegralsAreTheGasProof
import YangMills.Response.Observables.ColdConditionsHaveOneConstantProof
import YangMills.Expansion.Observables.ManyLevelsOfSeveralSupportsProof
import YangMills.Expansion.Observables.MeanOverAStepOfTheStatesProof
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory
namespace YangMills.Construction
open StepSettings TorusLumps TorusFields StepGas RenormalizationStepParameters WeightedResponses
  ResponseInTheExpansion ShareFamilies ClusterExpansionOfAStep BlockAverages ColdStepAtMirrorFrames BlockPlaces StepCosts
namespace ResponseInTheExpansion.MarkedResponseIntegrals
open scoped Classical
/-- Facts about marked configurations used in the one-step response integral. -/
structure Inputs : Prop where
  shapes : CoarseLabelMeasureByShapes
  one : ConfigurationSupportedOnCoarseHull
  borel : ConfigurationWeightMeasurable
  addUp : ConfigurationWeightsSum
  hulls : CoarseHullIsHullState
  scored : ScoredMassStatement
  score : BondScoreProperties
  density : StepTransitionDensityBounds
structure LevelInputs (R : StepSetup) (A : ResponseSetup R) : Prop where
  inputs : Inputs
  forms : R.IsWellPosed
  resp : A.HasControl
section Majorant
variable {R : StepSetup} (A : ResponseSetup R)
private def scored (m : ℕ) [NeZero m] (Yt : Finset (TorusSite m)) (p : TorusField m × (Yt → R.labels.Ω)) : ℝ :=
  (if IsHullState R.params (clusterRange R.coupling) p.1 Yt then R.labelWeight m p.1 Yt p.2 else 0) *
    Real.exp (∑ y : Yt, A.score (p.2 y))
variable {A} {m : ℕ} [NeZero m]
private theorem scored_measurable (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (Yt : Finset (TorusSite m)) :
    Measurable (scored A m Yt) := by
  refine Measurable.mul (h.forms.hasExpansions.2.borel m hb Yt).1 ?_
  exact (Finset.measurable_sum _ fun y _ => h.resp.price.borel.comp ((measurable_pi_apply y).comp measurable_snd)).exp
private theorem scored_nonneg (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (Yt : Finset (TorusSite m))
    (p : TorusField m × (Yt → R.labels.Ω)) : 0 ≤ scored A m Yt p := by
  unfold scored; refine mul_nonneg ?_ (Real.exp_pos _).le
  split_ifs with hh
  · exact h.forms.hasExpansions.2.nonneg m hb p.1 Yt p.2 hh
  · exact le_rfl
private def massBound (R : StepSetup) (m : ℕ) [NeZero m] : ℝ :=
  R.functional m (trivialField m) * 2 ^ Fintype.card (TorusSite m) * Real.exp (2 * R.params.E * Fintype.card (TorusSite m))
private theorem scored_fibre (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (Yt : Finset (TorusSite m)) (W : TorusField m) :
    ∫⁻ ω, ENNReal.ofReal (scored A m Yt (W, ω)) ∂(Measure.pi fun _ : Yt => R.labels.μ) ≤ ENNReal.ofReal (massBound R m) := by
  by_cases hh : IsHullState R.params (clusterRange R.coupling) W Yt
  · have hs := h.inputs.scored R.params R.depth R.coupling R.functional R.density R.labels R.labelWeight R.clusterFactor
      R.siteDensity A.score h.forms.admissible h.forms.admissible.E_ge h.forms.coupling_pos
      h.forms.range_ge_base h.forms.hasExpansions.1 h.forms.hasExpansions.2 h.resp.price m hb W
    have hm : Yt ∈ Finset.univ.filter (IsHullState R.params (clusterRange R.coupling) W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩
    refine le_trans (le_of_eq ?_) (le_trans (Finset.single_le_sum_of_canonicallyOrdered hm) hs)
    exact lintegral_congr fun ω => by simp only [scored, if_pos hh]
  · have : ∀ ω, scored A m Yt (W, ω) = 0 := fun ω => by simp [scored, hh]
    simp [this]
private theorem scored_integrable (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (Yt : Finset (TorusSite m)) :
    Integrable (scored A m Yt) ((fieldHaar m).prod (Measure.pi fun _ : Yt => R.labels.μ)) := by
  have hm := scored_measurable h hb Yt; refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (scored_nonneg h hb Yt))]
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  calc _ ≤ ∫⁻ _ : TorusField m, ENNReal.ofReal (massBound R m) ∂(fieldHaar m) := lintegral_mono fun W => scored_fibre h hb Yt W
    _ = ENNReal.ofReal (massBound R m) := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top
private theorem scored_section (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (Yt : Finset (TorusSite m)) (W : TorusField m) :
    Integrable (fun ω => scored A m Yt (W, ω)) (Measure.pi fun _ : Yt => R.labels.μ) := by
  have hm : Measurable fun ω => scored A m Yt (W, ω) := (scored_measurable h hb Yt).comp measurable_prodMk_left
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => scored_nonneg h hb Yt _)]
  exact lt_of_le_of_lt (scored_fibre h hb Yt W) ENNReal.ofReal_lt_top
end Majorant
section Cases
variable {R : StepSetup} (A : ResponseSetup R) {n : ℕ} [NeZero n]
def live (H : CaseFunction R n) (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
    (b : BaseChoice R.params.side n) (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ℝ :=
  if IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2 then H p.1 Yt p.2 bad b else 0
structure Tame (H : CaseFunction R n) : Prop where
  borel : ∀ (Yt : Finset (TorusSite (n * R.params.side))) (bad : Finset (TorusBond (n * R.params.side)))
    (b : BaseChoice R.params.side n), Measurable (live H Yt bad b)
  size : ∃ M : ℝ, ∀ (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side))) (ωt : Yt → R.labels.Ω)
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n),
    IsLiveState R.params R.coupling R.labelWeight W Yt ωt → |H W Yt ωt bad b| ≤ M * Real.exp (∑ y : Yt, A.score (ωt y))
variable (C : Finset (TorusSite n)) (V : TorusField n)
def product (H : CaseFunction R n) (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset
    (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) (p : TorusField (n * R.params.side) ×
    (Yt → R.labels.Ω)) : ℝ := (configurationWeight R C V bad Yt b p.1 p.2).toReal * live H Yt bad b p
private def gPlus (H : CaseFunction R n) (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (W : TorusField (n * R.params.side)) (ω : Yt → R.labels.Ω) : ENNReal :=
  ENNReal.ofReal (live H Yt bad b (W, ω))
private def gMinus (H : CaseFunction R n) (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (W : TorusField (n * R.params.side)) (ω : Yt → R.labels.Ω) : ENNReal :=
  ENNReal.ofReal (-live H Yt bad b (W, ω))
variable {A C V} {H : CaseFunction R n} {bad : Finset (TorusBond (n * R.params.side))}
  {Yt : Finset (TorusSite (n * R.params.side))} {b : BaseChoice R.params.side n}
private theorem weight_nonneg (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (W : TorusField (n * R.params.side)) (ω : Yt → R.labels.Ω)
    (hh : IsHullState R.params R.range W Yt) : 0 ≤ stepWeight R C V W Yt ω bad b := by
  exact R.stepWeight_nonneg_of_labelWeight_nonneg h.forms.isCutoff C V bad b
    (h.forms.hasExpansions.2.nonneg _ (IsBlockTorusSide.of_coarse_floor hn) W Yt ω hh)
private theorem product_integrable (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H) :
    Integrable (product C V H bad Yt b) ((fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : Yt => R.labels.μ)) := by
  obtain ⟨M, hM⟩ := hT.size
  obtain ⟨Cd, hC⟩ := (h.inputs.density R.params R.coupling n).2
  have hb := IsBlockTorusSide.of_coarse_floor hn
  have hm := (h.inputs.borel R h.forms n hn C V bad Yt b).ennreal_toReal.mul (hT.borel Yt bad b)
  refine ((scored_integrable h hb Yt).const_mul (|Cd| * |M|)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]; unfold product live configurationWeight
  by_cases hl : IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2
  · have hh : IsHullState R.params R.range p.1 Yt := hl.1
    rw [if_pos hh, if_pos hl, ENNReal.toReal_ofReal (weight_nonneg h hn p.1 p.2 hh), abs_mul,
      abs_of_nonneg (weight_nonneg h hn p.1 p.2 hh)]
    have hd := h.forms.hasExpansions.2.nonneg _ hb p.1 Yt p.2 hh
    have hw : stepWeight R C V p.1 Yt p.2 bad b ≤ R.labelWeight (n * R.params.side) p.1 Yt p.2 * |Cd| := by
      rw [SharedProofs.stepWeight_eq]
      have marks := (prod_marks_bounds R h.forms.isCutoff V p.1 (markedBonds R C) bad).2
      exact (mul_le_of_le_one_right (mul_nonneg hd (hC p.1 b V).1) marks).trans
        (mul_le_mul_of_nonneg_left ((hC p.1 b V).2.trans (le_abs_self Cd)) hd)
    have hH : |H p.1 Yt p.2 bad b| ≤ |M| * Real.exp (∑ y : Yt, A.score (p.2 y)) :=
      (hM p.1 Yt p.2 bad b hl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    simp only [scored, if_pos hl.1]
    calc _ ≤ (R.labelWeight (n * R.params.side) p.1 Yt p.2 * |Cd|) * (|M| * Real.exp (∑ y : Yt, A.score (p.2 y))) :=
          mul_le_mul hw hH (abs_nonneg _) (mul_nonneg hd (abs_nonneg _))
      _ = _ := by ring
  · rw [if_neg hl, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (scored_nonneg h hb Yt p)
private theorem term_formula (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H) (q : CoarseState R n)
    (hp : configurationMassWith R C V bad Yt b (gPlus H bad Yt b) q ≠ ⊤)
    (hm : configurationMassWith R C V bad Yt b (gMinus H bad Yt b) q ≠ ⊤) :
    ∫ W, ∫ ν, caseTerm R C V q H bad Yt b W ν ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) =
      (configurationMassWith R C V bad Yt b (gPlus H bad Yt b) q).toReal -
        (configurationMassWith R C V bad Yt b (gMinus H bad Yt b) q).toReal :=
  (signedCaseTerm_on_coarseState (H := H) h.inputs.borel h.forms hn q (live H Yt bad b) (hT.borel Yt bad b)
    (fun _ _ hl => by simp only [live, if_pos hl]) hp hm).2
variable (C V H bad Yt b) in
private def term (q : CoarseState R n) : ℝ :=
  ∫ W, ∫ ν, caseTerm R C V q H bad Yt b W ν ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
variable (C V H) in
def totalCaseIntegral : ℝ :=
  ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n,
    ∫ p, product C V H bad Yt b p ∂((fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : Yt => R.labels.μ))
/-- A marked term pushes forward to a single hull. Its value elsewhere is zero,
so the support calculation also gives integrability on every hull. -/
private theorem term_total (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H) (Y : Finset (TorusSite n)) :
    Integrable (fun ω => term C V H bad Yt b ⟨Y, ω⟩)
        (Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side) ∧
      ∫ ω, term C V H bad Yt b ⟨Y, ω⟩
          ∂(Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side) =
        if Y = coarseHull R.params.side R.range R.nextRange bad Yt C then
          ∫ p, product C V H bad Yt b p ∂((fieldHaar (n * R.params.side)).prod
            (Measure.pi fun _ : Yt => R.labels.μ)) else 0 := by
  by_cases hY : Y = coarseHull R.params.side R.range R.nextRange bad Yt C
  case neg =>
    have e (ω : Y → CoarseLabel R.labels.Ω R.params.side) : term C V H bad Yt b ⟨Y, ω⟩ = 0 := by
      have hz W ν : caseTerm R C V ⟨Y, ω⟩ H bad Yt b W ν = 0 := if_neg fun x => hY (congrArg Sigma.fst x.2.symm)
      simp [term, hz]
    simp [e, hY]
  subst Y; rw [if_pos rfl]
  have weight := h.inputs.borel R h.forms n hn C V bad Yt b
  have carry (g : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal)
      (hg : Measurable fun p : TorusField (n * R.params.side) × (Yt → R.labels.Ω) => g p.1 p.2) :=
    (ShapeMass.stateMass_properties C bad Yt b h.inputs.shapes
      (G := fun W ω => configurationWeight R C V bad Yt b W ω * g W ω)
      (weight.mul hg) (fun W ω hh => by simp [configurationWeight, hh])).2
  have fibre (g : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) (q : CoarseState R n) :
      ShapeMass.stateMass C bad Yt b (fun W ω => configurationWeight R C V bad Yt b W ω * g W ω) q =
        configurationMassWith R C V bad Yt b g q := by
    unfold ShapeMass.stateMass configurationMassWith; refine lintegral_congr fun W => lintegral_congr fun ν => ?_
    by_cases hh : IsHullState R.params R.range (q.fieldWithStoredLinks W) Yt <;>
      simp [configurationWeight, HullLocality.fillWeight, HullLocality.fill, hh, ite_mul]
  have hint := product_integrable (C := C) (V := V) (bad := bad) (Yt := Yt) (b := b) h hn hT
  obtain ⟨mp, ip⟩ := carry (gPlus H bad Yt b) (hT.borel Yt bad b).ennreal_ofReal
  obtain ⟨mm, im⟩ := carry (gMinus H bad Yt b) (hT.borel Yt bad b).neg.ennreal_ofReal
  simp_rw [fibre] at mp ip mm im
  have hpart (W ω) (a : ℝ) : configurationWeight R C V bad Yt b W ω * ENNReal.ofReal a =
      ENNReal.ofReal ((configurationWeight R C V bad Yt b W ω).toReal * a) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    unfold configurationWeight; split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  simp only [gPlus, gMinus, hpart, mul_neg] at ip im
  erw [← lintegral_prod (fun p => ENNReal.ofReal (product C V H bad Yt b p))
    hint.1.aemeasurable.ennreal_ofReal] at ip
  erw [← lintegral_prod (fun p => ENNReal.ofReal (-product C V H bad Yt b p))
    hint.1.aemeasurable.neg.ennreal_ofReal] at im
  have fp := ip.trans_ne hint.lintegral_lt_top.ne
  have fm := im.trans_ne hint.neg.lintegral_lt_top.ne
  have ap := ae_lt_top mp fp; have am := ae_lt_top mm fm
  have aeq : (fun ω => term C V H bad Yt b ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩)
      =ᵐ[Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side] _ :=
    (ap.and am).mono fun _ hw => term_formula h hn hT _ hw.1.ne hw.2.ne
  have i1 := integrable_toReal_of_lintegral_ne_top mp.aemeasurable fp
  have i2 := integrable_toReal_of_lintegral_ne_top mm.aemeasurable fm; refine ⟨(i1.sub i2).congr aeq.symm, ?_⟩
  rw [integral_congr_ae aeq, integral_sub i1 i2, integral_toReal mp.aemeasurable ap, integral_toReal mm.aemeasurable am,
    ip, im, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
private theorem mean_times_weight (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H)
    (q : CoarseState R n) (hfin : coarseStateMass R C V q ≠ ⊤) :
    caseMean R C V q H * coarseStateWeight R C V q = caseIntegral R C V q H := by
  by_cases h0 : coarseStateWeight R C V q = 0
  · rw [h0, mul_zero]
    have hz : coarseStateMass R C V q = 0 := by
      unfold coarseStateWeight at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
    symm; unfold caseIntegral
    refine Finset.sum_eq_zero fun bad hbad => Finset.sum_eq_zero fun Yt _ => Finset.sum_eq_zero fun b _ => ?_
    have hcase : configurationMass R C V bad Yt b q = 0 :=
      le_antisymm ((configurationMass_le_coarseStateMass q hbad).trans_eq hz) zero_le
    have vanish (g : TorusField (n * R.params.side) → (Yt → R.labels.Ω) → ENNReal) :
        configurationMassWith R C V bad Yt b g q = 0 := by
      have bound := configurationMassWith_le_mul_configurationMass (C := C) (V := V) (bad := bad)
        (b := b) h.inputs.borel h.forms hn q g (k := ⊤) (fun _ _ => le_top)
      rw [hcase, zero_mul] at bound; exact le_antisymm bound zero_le
    have z1 := vanish (gPlus H bad Yt b); have z2 := vanish (gMinus H bad Yt b)
    rw [term_formula h hn hT _ (z1.trans_ne ENNReal.zero_ne_top) (z2.trans_ne ENNReal.zero_ne_top), z1, z2]; simp
  · exact div_mul_cancel₀ _ h0
theorem sum_hull_caseMean (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H) (hs : IsBlockTorusSide R.params n) :
    (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState R.params R.nextRange V),
      ∫ ω, caseMean R (hotCoreSites R V) V ⟨Y, ω⟩ H * coarseStateWeight R (hotCoreSites R V) V ⟨Y, ω⟩
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)) = totalCaseIntegral (hotCoreSites R V) V H := by
  trans ∑ Y ∈ Finset.univ.filter (IsHullState R.params R.nextRange V),
    ∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
      ∑ b : BaseChoice R.params.side n,
      ∫ ω, term (hotCoreSites R V) V H bad Yt b ⟨Y, ω⟩ ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)
  · refine Finset.sum_congr rfl fun Y hY => ?_
    have hf := coarseStateMass_ae_lt_top h.inputs.one h.inputs.addUp h.inputs.hulls h.forms hs V Y hY
    rw [integral_congr_ae (hf.mono fun ω hω => mean_times_weight h hn hT _ hω.ne)]
    show ∫ ω, (∑ bad ∈ (markedBonds R (hotCoreSites R V)).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
        ∑ b : BaseChoice R.params.side n, term (hotCoreSites R V) V H bad Yt b ⟨Y, ω⟩)
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) = _
    rw [integral_finsetSum _ fun bad _ => integrable_finsetSum _ fun Yt _ => integrable_finsetSum _ fun b _ =>
      (term_total h hn hT Y).1]
    refine Finset.sum_congr rfl fun bad _ => ?_
    rw [integral_finsetSum _ fun Yt _ => integrable_finsetSum _ fun b _ => (term_total h hn hT Y).1]
    refine Finset.sum_congr rfl fun Yt _ => ?_; rw [integral_finsetSum _ fun b _ => (term_total h hn hT Y).1]
  unfold totalCaseIntegral
  simp_rw [Finset.sum_comm (s := Finset.univ.filter (IsHullState R.params R.nextRange V))]
  refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  have push Y := (term_total (C := hotCoreSites R V) (V := V) (bad := bad) (Yt := Yt) (b := b) h hn hT Y).2
  simp_rw [push]
  have hmem : coarseHull R.params.side R.range R.nextRange bad Yt (hotCoreSites R V) ∈
      Finset.univ.filter (IsHullState R.params R.nextRange V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h.inputs.hulls R.params h.forms.admissible R.range R.nextRange h.forms.range_le h.forms.nextRange_ge n hs.1 V bad Yt⟩
  rw [Finset.sum_ite_eq', if_pos hmem]
theorem cold_total (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (hT : Tame A H) :
    caseIntegral R ∅ V (emptyCoarseState R) H = totalCaseIntegral ∅ V H := by
  unfold caseIntegral totalCaseIntegral
  refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => Finset.sum_congr rfl fun b _ => ?_
  have hi := (term_total (C := ∅) (V := V) (bad := bad) (Yt := Yt) (b := b) h hn hT ∅).2
  let ω : (∅ : Finset (TorusSite n)) → CoarseLabel R.labels.Ω R.params.side := (emptyCoarseState R).2
  rwa [ClusterExpansionOfAStep.coarseHull_empty, if_pos rfl, Measure.pi_of_empty _ ω, integral_dirac] at hi
end Cases
/- Integrating the hull response over live labels gives the prescribed cold response. -/
section Sections
variable {R : StepSetup} {A : ResponseSetup R} {m : ℕ} [NeZero m]
private theorem score_le_exp (h : LevelInputs R A) {Y : Finset (TorusSite m)} (ω : Y → R.labels.Ω) (y : TorusSite m) :
    siteScore A.score Y ω y ≤ Real.exp (∑ z : Y, A.score (ω z)) := by
  unfold siteScore; split_ifs with hy
  · have h1 : A.score (ω ⟨y, hy⟩) ≤ ∑ z : Y, A.score (ω z) := Finset.single_le_sum
      (f := fun z : Y => A.score (ω z)) (fun z _ => h.resp.price.nonneg _) (Finset.mem_univ (⟨y, hy⟩ : Y))
    linarith [Real.add_one_le_exp (∑ z : Y, A.score (ω z))]
  · exact (Real.exp_pos _).le
private theorem exp_ge_one (h : LevelInputs R A) {Y : Finset (TorusSite m)} (ω : Y → R.labels.Ω) :
    1 ≤ Real.exp (∑ z : Y, A.score (ω z)) := Real.one_le_exp (Finset.sum_nonneg fun y _ => h.resp.price.nonneg _)
private theorem hull_bound (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (y : TorusSite m) (W : TorusField m)
    (Yt : Finset (TorusSite m)) (ω : Yt → R.labels.Ω)
    (hl : IsLiveState R.params R.coupling R.labelWeight W Yt ω) (hw : PlaquetteWeight (fineSide R.params.side R.depth m)) :
    |A.hull m y W Yt ω hw| ≤ (|A.cold m y (trivialField m) hw| + (|A.responseParams.C₀| + 1) * |weightNorm R.params.side R.depth hw|) *
      Real.exp (∑ z : Yt, A.score (ω z)) := by
  have hs := h.resp.bounds.size_hull m hb y W Yt ω hl hw; unfold centeredHullResponse at hs
  have hE := exp_ge_one h ω
  have hsc0 : 0 ≤ siteScore A.score Yt ω y := by
    exact _root_.YangMills.Construction.WeightedResponses.siteScore_nonneg_of_nonneg h.resp.price.nonneg _ _ _
  set E := Real.exp (∑ z : Yt, A.score (ω z))
  set Z := weightNorm R.params.side R.depth hw
  set Pf := A.cold m y (trivialField m) hw
  have hc : |A.responseParams.C₀ + siteScore A.score Yt ω y| ≤ (|A.responseParams.C₀| + 1) * E := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_nonneg hsc0, add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) hE) (score_le_exp h ω y)
  have hsize := hs.trans (le_abs_self _); rw [abs_mul] at hsize
  linarith only [abs_sub_abs_le_abs_sub (A.hull m y W Yt ω hw) Pf, hsize,
    le_mul_of_one_le_right (abs_nonneg Pf) hE, mul_le_mul_of_nonneg_right hc (abs_nonneg Z)]
private theorem labelWeight_measurable (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) {Yt : Finset (TorusSite m)}
    {W : TorusField m} (hh : IsHullState R.params (clusterRange R.coupling) W Yt) :
    Measurable fun ω => R.labelWeight m W Yt ω := by
  simpa only [Function.comp_def, if_pos hh] using
    (h.forms.hasExpansions.2.borel m hb Yt).1.comp (measurable_prodMk_left (x := W))
private theorem labelWeight_integrable (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) {Yt : Finset (TorusSite m)}
    {W : TorusField m} (hh : IsHullState R.params (clusterRange R.coupling) W Yt) :
    Integrable (fun ω => R.labelWeight m W Yt ω) (Measure.pi fun _ : Yt => R.labels.μ) := by
  refine (scored_section h hb Yt W).mono' (labelWeight_measurable h hb hh).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hd := h.forms.hasExpansions.2.nonneg m hb W Yt ω hh
  rw [scored, if_pos hh, Real.norm_eq_abs, abs_of_nonneg hd]; exact le_mul_of_one_le_right hd (exp_ge_one h ω)
private theorem hull_integrable (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) {Yt : Finset (TorusSite m)}
    {W : TorusField m} (hh : IsHullState R.params (clusterRange R.coupling) W Yt) (y : TorusSite m)
    (hw : PlaquetteWeight (fineSide R.params.side R.depth m)) :
    Integrable (fun ω => A.hull m y W Yt ω hw * R.labelWeight m W Yt ω) (Measure.pi fun _ : Yt => R.labels.μ) := by
  have hqm := (h.resp.bounds.hull_borel m hb y Yt hw).comp (measurable_prodMk_left (x := W))
  refine ((scored_section h hb Yt W).const_mul
    (|A.cold m y (trivialField m) hw| + (|A.responseParams.C₀| + 1) * |weightNorm R.params.side R.depth hw|)).mono'
    ((hqm.mul (labelWeight_measurable h hb hh)).aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_))
    (ae_of_all _ fun ω => ?_)
  · change (if IsLiveState R.params R.coupling R.labelWeight W Yt ω then A.hull m y W Yt ω hw else 0) *
      R.labelWeight m W Yt ω = A.hull m y W Yt ω hw * R.labelWeight m W Yt ω
    rcases (h.forms.hasExpansions.2.nonneg m hb W Yt ω hh).eq_or_lt with hz | hp
    · rw [← hz, mul_zero, mul_zero]
    · rw [if_pos (show IsLiveState R.params R.coupling R.labelWeight W Yt ω from ⟨hh, hp⟩)]
  · have hd := h.forms.hasExpansions.2.nonneg m hb W Yt ω hh
    rw [scored, if_pos hh, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
    rcases hd.eq_or_lt with hz | hp
    · simp [← hz]
    · rw [mul_comm (R.labelWeight m W Yt ω), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hull_bound h hb y W Yt ω ⟨hh, hp⟩ hw) hd
private theorem sum_integral_labelWeight (h : LevelInputs R A) (hb : IsBlockTorusSide R.params m) (W : TorusField m) :
    (open Classical in ∑ Yt ∈ Finset.univ.filter (IsHullState R.params (clusterRange R.coupling) W),
      ∫ ω, R.labelWeight m W Yt ω ∂(Measure.pi fun _ : Yt => R.labels.μ)) = R.functional m W := by
  have hs := h.forms.hasExpansions.2.sum m hb W
  have hD := (h.forms.functional_spec m hb.coarse_floor).2.1 W
  refine Eq.trans ?_ ((ENNReal.toReal_sum (ENNReal.sum_ne_top.mp
    (hs.trans_ne ENNReal.ofReal_ne_top))).symm.trans ((congrArg ENNReal.toReal hs).trans (ENNReal.toReal_ofReal hD)))
  refine Finset.sum_congr rfl fun Yt hY => ?_
  have hh := (Finset.mem_filter.mp hY).2
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h.forms.hasExpansions.2.nonneg m hb W Yt ω hh)
    (labelWeight_measurable h hb hh).aestronglyMeasurable
end Sections
section Value
variable {R : StepSetup} {A : ResponseSetup R} {n : ℕ} [NeZero n]
theorem caseResponse_isTame (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) (V : TorusField n) (Y : TorusSite n)
    (hw : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) : Tame A (caseResponse A V Y hw) := by
  have hb := IsBlockTorusSide.of_coarse_floor hn
  set c : ℝ := R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y hw with hc
  refine ⟨fun Yt bad b => ?_, ?_⟩
  · have hm := WeightedResponses.StepResponse.measurable_caseResponse (R := R) (A := A) (n := n)
      h.inputs.score h.resp h.forms.hasExpansions h.forms.admissible hb Y hw bad Yt b
    unfold live; simpa only [Function.comp_def] using hm.comp (measurable_prodMk_left (x := V))
  · refine ⟨∑ y ∈ sitesInBlocks R.params.side {Y}, (|A.cold (n * R.params.side) y (trivialField _) hw| +
      (|A.responseParams.C₀| + 1) * |weightNorm R.params.side R.depth hw|) + |c| * 16, fun W Yt ωt bad b hl => ?_⟩
    show |∑ y ∈ sitesInBlocks R.params.side {Y}, A.hull (n * R.params.side) y W Yt ωt hw + c * blockBondScores (R := R) W V b Y| ≤ _
    rw [add_mul]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hull_bound h hb y W Yt ωt hl hw)
    · rw [abs_mul]
      have bound := h.inputs.score.abs_incidentBondScores_le h.forms.admissible R.coupling W V b Y
      exact (mul_le_mul_of_nonneg_left bound (abs_nonneg c)).trans
        (le_mul_of_one_le_right (by positivity) (exp_ge_one h ωt))
private def fullPart (H : CaseFunction R n) (V : TorusField n) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) : ℝ :=
  if IsHullState R.params (clusterRange R.coupling) p.1 Yt then
    R.labelWeight (n * R.params.side) p.1 Yt p.2 * stepTransitionDensity R.params R.coupling p.1 b V * H p.1 Yt p.2 ∅ b else 0
private theorem sum_bad (h : LevelInputs R A) (hn : R.params.n₀ ≤ n) {H : CaseFunction R n}
    (hI : ∀ W Yt ω (bad bad' : Finset (TorusBond (n * R.params.side))) b, H W Yt ω bad b = H W Yt ω bad' b)
    (C : Finset (TorusSite n)) (V : TorusField n) (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (p : TorusField (n * R.params.side) × (Yt → R.labels.Ω)) :
    ∑ bad ∈ (markedBonds R C).powerset, product C V H bad Yt b p = fullPart H V Yt b p := by
  unfold fullPart; by_cases hh : IsHullState R.params (clusterRange R.coupling) p.1 Yt
  · rw [if_pos hh]
    conv_rhs => rw [← mul_one (_ * H p.1 Yt p.2 ∅ b), ← sum_markProduct_real R C V p.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun bad _ => ?_; unfold product configurationWeight
    rw [if_pos (show IsHullState R.params R.range p.1 Yt from hh), ENNReal.toReal_ofReal (weight_nonneg h hn p.1 p.2 hh),
      SharedProofs.stepWeight_eq]
    rcases (h.forms.hasExpansions.2.nonneg _ (IsBlockTorusSide.of_coarse_floor hn) p.1 Yt p.2 hh).eq_or_lt with hz | hp
    · simp only [← hz, zero_mul]
    · unfold live; have hl : IsLiveState R.params R.coupling R.labelWeight p.1 Yt p.2 := ⟨hh, hp⟩
      rw [if_pos hl, hI p.1 Yt p.2 bad ∅ b]; ring
  · rw [if_neg hh]; refine Finset.sum_eq_zero fun bad _ => ?_
    unfold product configurationWeight
    rw [if_neg (show ¬ IsHullState R.params R.range p.1 Yt from hh)]; simp
def integratedHull {R : StepSetup} (A : ResponseSetup R) (m : ℕ) [NeZero m] (z : TorusSite m) (W : TorusField m)
    (hw : PlaquetteWeight (fineSide R.params.side R.depth m)) : ℝ :=
  ∑ Yt ∈ Finset.univ.filter (IsHullState R.params (clusterRange R.coupling) W),
    ∫ ω, A.hull m z W Yt ω hw * R.labelWeight m W Yt ω ∂(Measure.pi fun _ : Yt => R.labels.μ)
theorem totalCaseIntegral_from_hulls (h : LevelInputs R A) (hn : R.params.n₀ ≤ n)
    (C : Finset (TorusSite n)) (V : TorusField n) (Y : TorusSite n) (hw : PlaquetteWeight (fineSide R.params.side (R.depth + 1) n)) :
    totalCaseIntegral C V (caseResponse A V Y hw) = ∫ W, ∑ b : BaseChoice R.params.side n, stepTransitionDensity R.params R.coupling W b V *
      (∑ z ∈ sitesInBlocks R.params.side {Y}, integratedHull A (n * R.params.side) z W hw +
        R.params.coupling / 2 * A.coeff * blockMean R.params.side (R.depth + 1) n Y hw * blockBondScores (R := R) W V b Y *
          R.functional (n * R.params.side) W) ∂(fieldHaar (n * R.params.side)) := by
  have hT := caseResponse_isTame h hn V Y hw
  have hsum := sum_bad h hn (H := caseResponse A V Y hw) (fun _ _ _ _ _ _ => rfl) C V
  have hfi (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) : Integrable (fullPart
    (caseResponse A V Y hw) V Yt b) ((fieldHaar (n * R.params.side)).prod (Measure.pi fun _ : Yt => R.labels.μ)) := by
    rw [← funext (hsum Yt b)]; exact integrable_finsetSum _ fun bad _ => product_integrable h hn hT
  trans ∫ W, ∑ Yt : Finset (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n,
    ∫ ω, fullPart (caseResponse A V Y hw) V Yt b (W, ω)
      ∂(Measure.pi fun _ : Yt => R.labels.μ) ∂(fieldHaar (n * R.params.side))
  · unfold totalCaseIntegral
    rw [Finset.sum_comm, integral_finsetSum _ fun Yt _ => integrable_finsetSum _ fun b _ =>
      (hfi Yt b).integral_prod_left]
    refine Finset.sum_congr rfl fun Yt _ => ?_
    rw [Finset.sum_comm, integral_finsetSum _ fun b _ => (hfi Yt b).integral_prod_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← integral_prod _ (hfi Yt b), ← integral_finsetSum _ fun bad _ => product_integrable h hn hT]
    exact integral_congr_ae (ae_of_all _ (hsum Yt b))
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  have hb := IsBlockTorusSide.of_coarse_floor hn
  dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_; unfold integratedHull
  rw [← sum_integral_labelWeight h hb W, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun Yt _ => ?_
  by_cases hh : IsHullState R.params (clusterRange R.coupling) W Yt
  case neg => simp [fullPart, hh]
  rw [if_pos hh]
  rw [← integral_finsetSum _ (fun z _ => hull_integrable h hb hh z hw), ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ fun z _ => hull_integrable h hb hh z hw)
      ((labelWeight_integrable h hb hh).const_mul _), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [fullPart, if_pos hh, caseResponse, ← Finset.sum_mul]; ring
end Value
end ResponseInTheExpansion.MarkedResponseIntegrals
end YangMills.Construction
end
end

open MeasureTheory
namespace YangMills.Construction.WeightedResponses
open TorusFields TorusLumps StepSettings StepGas StepCosts BlockAverages BlockPlaces ClusterExpansionOfAStep ResponseInTheExpansion
open ResponseInTheExpansion.MarkedResponseIntegrals

theorem responseEqCaseIntegral (inputs : MarkedResponseIntegrals.Inputs)
    (hMean : BlockMeanIsLinearAndLocal) : responseEqCaseIntegralStatement := by
  classical
  intro R A hL hR hA; let facts : LevelInputs R A := ⟨inputs, hR, hA⟩
  have hval (n : ℕ) [NeZero n] (hn : R.params.n₀ ≤ n) (C : Finset (TorusSite n)) (V : TorusField n) (y : TorusSite n) :
      totalCaseIntegral C V (caseResponse A V y (constOneWeight _)) = blockResponseIntegral A V y := by
    rw [totalCaseIntegral_from_hulls facts hn]; unfold blockResponseIntegral
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    rw [(hMean R.params.side hR.admissible.L_odd (R.depth + 1) n y).1, mul_one]
    unfold fieldBlockResponse; refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; unfold stepTransitionDensity baseLaw
    split_ifs <;> simp
  refine ⟨fun n _ hn y V => ?_, fun n _ hn y V => ?_⟩
  · have hT := caseResponse_isTame facts hn.coarse_floor V y (constOneWeight _)
    simp only [responseMass, ResponseSetup.hullStep, coarseWeightExpansion, coarseLabelSpace,
      StepSetup.nextRange, NeZero.ne n, dite_false]
    with_unfolding_all
      exact (sum_hull_caseMean (V := V) facts hn.coarse_floor hT hn).trans (hval n hn.coarse_floor _ V y)
  · exact (cold_total (V := V) facts hn (caseResponse_isTame facts hn V y _)).trans (hval n hn ∅ V y)
end YangMills.Construction.WeightedResponses
