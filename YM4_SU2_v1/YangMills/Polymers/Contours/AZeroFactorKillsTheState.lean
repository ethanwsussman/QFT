import YangMills.Polymers.Contours.FiniteProductMeasures
import YangMills.Polymers.Contours.FactorsOfAStep
import YangMills.Polymers.Contours.BallsAndBlocksOfATorusForm
import YangMills.Polymers.Contours.CountFloorCanBeMet
import YangMills.Polymers.Contours.TheKernelOfABond
open scoped Classical
namespace YangMills.Construction
open MeasureTheory TorusFields
namespace TorusLumps
noncomputable section
def valuesOn {I : Type} {S : I → Type} (Γ : Finset I) (τ : ∀ i : Γ, S i) : ∀ i, WithNone (S i) :=
  fun i => if h : i ∈ Γ then Sum.inr (τ ⟨i, h⟩) else Sum.inl ()
open BlockAverages
variable {Ω : Type} {L : ℕ}
abbrev ShapeLabelData (Ω : Type) {L : ℕ} {Y : Type} (σ : Y → Option (BlockShape L)) : Type :=
  (Σ y, storedOffsets (σ y)) → Ω
abbrev ShapeLinkData {L : ℕ} {Y : Type} (σ : Y → Option (BlockShape L)) : Type :=
  (Σ y, storedBonds (σ y)) → UnitQuaternion
def labelsOfShapes {Y : Type} (σ : Y → Option (BlockShape L)) (q : ShapeLabelData Ω σ × ShapeLinkData σ) :
    Y → CoarseLabel Ω L := fun y => labelOfShape (σ y) (fun o => q.1 ⟨y, o⟩, fun c => q.2 ⟨y, c⟩)
def CoarseLabelMeasureByShapes : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] (L : ℕ),
    SigmaFinite (coarseLabelMeasure μ L) ∧ (StandardBorelSpace Ω → StandardBorelSpace (CoarseLabel Ω L)) ∧
    ∀ (Y : Type) [Fintype Y] (σ : Y → Option (BlockShape L)),
      Measurable (labelsOfShapes (Ω := Ω) σ) ∧ Function.Injective (labelsOfShapes (Ω := Ω) σ) ∧
      Set.range (labelsOfShapes (Ω := Ω) σ) = {ω | ∀ y, labelShape (ω y) = σ y} ∧
      (Measure.pi fun _ : Y => coarseLabelMeasure μ L).restrict {ω | ∀ y, labelShape (ω y) = σ y} =
        ((Measure.pi fun _ : Σ y, storedOffsets (σ y) => μ).prod
          (Measure.pi fun _ : Σ y, storedBonds (σ y) => haarUnit)).map (labelsOfShapes σ)
def blockDataCount (L : ℕ) : ℕ := Fintype.card (Option (BlockShape L))
end
namespace WithNoneProduct
variable {I : Type} {S : I → Type}
theorem measurable_valuesOn [∀ i, MeasurableSpace (S i)] (Γ : Finset I) : Measurable (valuesOn (S := S) Γ) := by
  refine Measurable.of_eval fun i => ?_; unfold valuesOn; split_ifs
  · exact measurable_inr.comp (measurable_pi_apply _)
  · exact measurable_const
theorem pi_withNone_eq_sum_supports [Fintype I] [∀ i, MeasurableSpace (S i)]
    (ν : ∀ i, Measure (S i)) [∀ i, SigmaFinite (ν i)] : Measure.pi (fun i => withNoneMeasure (ν i)) =
      ∑ Γ : Finset I, Measure.map (valuesOn Γ) (Measure.pi fun i : Γ => ν i) := by
  apply Measure.pi_eq; intro s hs
  let d (i : I) : Measure (WithNone (S i)) := (Measure.dirac ()).map Sum.inl
  let t (i : I) : Measure (WithNone (S i)) := (ν i).map Sum.inr
  have hi (i) : withNoneMeasure (ν i) (s i) = t i (s i) + d i (s i) := (Measure.add_apply _ _ _).trans (add_comm _ _)
  simp_rw [Measure.finsetSum_apply, hi, Fintype.prod_add]; refine Finset.sum_congr rfl fun Γ _ => ?_
  let m (i : I) := if i ∈ Γ then t i else d i
  have : ∀ i, SigmaFinite (m i) := fun i => Measure.sigmaFinite_of_le (withNoneMeasure (ν i)) (by
    unfold m withNoneMeasure; split_ifs
    · exact Measure.le_add_left le_rfl
    · exact Measure.le_add_right le_rfl)
  have hm : Measure.map (valuesOn (S := S) Γ) (Measure.pi fun i : Γ => ν i) = Measure.pi m :=
    FiniteProductMeasures.map_pi_append_dirac (I := I) (J := Γ)
      (X := fun i => WithNone (S i)) (Y := fun j => S j.1) Subtype.val Subtype.val_injective (fun _ => Sum.inl ())
      (fun _ => Sum.inr) (fun _ => measurable_inr) (valuesOn Γ) (fun τ j => by simp [valuesOn, j.2])
      (fun τ i hi => by simp [valuesOn, show i ∉ Γ from fun h => hi ⟨⟨i, h⟩, rfl⟩])
      (fun i : Γ => ν i) m (fun j => by simp [m, t, j.2]) (fun i hi => by
        simp [m, d, show i ∉ Γ from fun h => hi ⟨⟨i, h⟩, rfl⟩, Measure.map_dirac' measurable_inl])
  rw [hm, Measure.pi_pi, ← Finset.prod_mul_prod_compl Γ]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i h => by simp [m, h])
    (Finset.prod_congr rfl fun i h => by simp [m, Finset.mem_compl.mp h])
end WithNoneProduct
end TorusLumps
noncomputable section
open TorusLumps StepSettings
namespace StepSettings
structure StepSetup.ReadsCaseTests (R : StepSetup) : Prop where
  hasExpansions : R.HasExpansions
  admissible : R.params.Admissible
  range_le : R.range ≤ R.nextRange + 1
  nextRange_ge : 2 ^ 16 ≤ R.nextRange
  range_ge_side : 2 ^ 40 * R.params.side ≤ R.range
theorem StepSetup.ReadsCaseTests.side_le_six_mul_range {R : StepSetup} (h : R.ReadsCaseTests) :
    R.params.side ≤ 6 * R.range := by
  have := h.range_ge_side; omega
theorem StepSetup.IsWellPosed.readsCaseTests {R : StepSetup} (h : R.IsWellPosed) : R.ReadsCaseTests :=
  ⟨h.hasExpansions, h.admissible, h.range_le, h.nextRange_ge, h.range_ge_side⟩
end StepSettings

namespace ClusterExpansionOfAStep
open BlockAverages LumpContours StepCosts
def BaseLawIsProduct : Prop := ∀ (R : StepSetup) (n : ℕ) [NeZero n] (W : TorusField (n * R.params.side))
    (b : BaseChoice R.params.side n), baseLaw (R := R) W b = ∏ y : (stepBlockFrame R.params.side n).Cell,
    blockBaseWeight R.params (stepHotLumps R.params W) y (b y)

def AdmissionIffComponentTests : Prop := ∀ R : StepSetup, R.ReadsCaseTests →
  ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n →
    ∀ (V : TorusField n) (q : CoarseState R n), IsHullState R.params R.nextRange V q.1 →
    ∀ (W : TorusField (n * R.params.side)) (Yt : Finset (TorusSite (n * R.params.side)))
      (ωt : Yt → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side)))
      (b : BaseChoice R.params.side n), bad ⊆ markedBonds R (hotCoreSites R V) →
      IsHullState R.params R.range W Yt → (coarseStateOf R (hotCoreSites R V) W Yt ωt bad b = q ↔
        (∀ X ∈ chainComponents R.nextRange q.1, (q.restrict X).IsAdmissibleCoarseState (hotNeighbourhoodOn R X V) X) ∧
          q.IsExtension (hotCoreSites R V) W Yt ωt bad b)

def CoarseWeightZeroOfFactorZero : Prop := ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n],
    IsBlockTorusSide R.params n → ∀ (V : TorusField n) (q : CoarseState R n), IsHullState R.params R.nextRange V q.1 →
    (∃ X ∈ chainComponents R.nextRange q.1, coarseFactor V q X = 0) → coarseStateWeight R (hotCoreSites R V) V q = 0

def CaseFactorProductStatement : Prop := ∀ S : StepSetup, S.ReadsCaseTests →
  ∀ (n : ℕ) [NeZero n], IsBlockTorusSide S.params n →
    ∀ (V : TorusField n) (q : CoarseState S n) (W : TorusField (n * S.params.side))
      (Y : Finset (TorusSite (n * S.params.side)))
      (ω : Y → S.labels.Ω) (bad : Finset (TorusBond (n * S.params.side))) (b : BaseChoice S.params.side n),
      IsHullState S.params S.nextRange V q.1 → bad ⊆ markedBonds S (hotCoreSites S V) →
      IsHullState S.params S.range W Y → IsBaseChoice S.params.baseDepth (stepHotLumps S.params W) b →
      coarseStateOf S (hotCoreSites S V) W Y ω bad b = q → ∏ X ∈ chainComponents S.nextRange q.1, coarseFactor V q X =
        (∏ Z ∈ chainComponents S.range q.labelSet, S.clusterFactor (n * S.params.side) W Y ω Z) *
        (∏ c ∈ markedBonds S (hotCoreSites S V) ∩ bondsOverBlocks S.params.side q.markedZone,
          if c ∈ bad then 1 - bondMark S V W c else bondMark S V W c) *
        ∏ y ∈ q.markedZone, blockBaseWeight S.params (stepHotLumps S.params W)
          (torusSiteInFrame (stepBlockFrame S.params.side n) 1 y)
          (b (torusSiteInFrame (stepBlockFrame S.params.side n) 1 y))

def CoarseStatesFormHullExpansion : Prop := ∀ R : StepSetup, R.IsWellPosed → R.ColdChainFits → ∀ h : CoarseLabelFacts R,
    HullExpansionStates R.params R.nextCoupling (kernelImage R.params R.coupling R.functional)
      (coarseLabelSpace R h) (coarseWeightExpansion R) (coarseFactorExpansion R)

def CoarseWeightExpansionGaugeInvariant : Prop := ∀ R : StepSetup, R.IsWellPosed → R.ColdChainFits →
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y →
    CoarseLabel R.labels.Ω R.params.side) (g : TorusSite n → UnitQuaternion), IsHullState R.params R.nextRange V Y →
    coarseWeightExpansion R n (gaugeTransform g V) Y (coarseGaugeAct (R := R) Y g ω) = coarseWeightExpansion R n V Y ω

def CoarseWeightExpansionTranslationInvariant : Prop :=
  ∀ R : StepSetup, R.IsWellPosed → R.ColdChainFits → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n →
    ∀ (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) (u : TorusSite n),
      IsBlockTranslation R.params u → IsHullState R.params R.nextRange V Y →
      coarseWeightExpansion R n (TorusFields.translate u V) (translateSet u Y) (translateLabel u Y ω) = coarseWeightExpansion R n V Y ω

namespace CoarseWeightZero
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem mem_baseSitesAt {F : BlockFrame} {J₀ : ℕ} {h : Finset (Finset (F.Site F.depth))}
    {b : F.Cell → F.Site F.depth} (hb : IsBaseChoice J₀ h b) (y : F.Cell) :
    b y ∈ baseSitesAt J₀ h y := TorusLumps.isBaseChoice_iff_membership.mp hb y
theorem blockBaseWeight_ne_zero {ℓ : StepParameters}
    {h : Finset (Finset ((stepBlockFrame ℓ.side n).Site 0))} {b : BaseChoice ℓ.side n}
    (hb : IsBaseChoice ℓ.baseDepth h b) (y : (stepBlockFrame ℓ.side n).Cell) : blockBaseWeight ℓ h y (b y) ≠ 0 := by
  unfold blockBaseWeight
  have hmem : b y ∈ baseSitesAt ℓ.baseDepth h y := mem_baseSitesAt hb y
  rw [if_pos hmem]; exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hmem))
end CoarseWeightZero
open CoarseWeightZero in
theorem coarseWeight_zero_of_factor_zero (hA : AdmissionIffComponentTests)
    (hF : CaseFactorProductStatement) : CoarseWeightZeroOfFactorZero := by
  rintro R hR n _ hside V q hq ⟨X, hX, h0⟩
  have hmass : coarseStateMass R (hotCoreSites R V) V q = 0 := by
    refine Finset.sum_eq_zero fun bad hbad => Finset.sum_eq_zero fun Yt _ => Finset.sum_eq_zero fun b _ => ?_
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun W =>
      lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ν => ?_))
    beta_reduce
    split_ifs with hcond
    · obtain ⟨hH, hS⟩ := hcond
      set W' := q.fieldWithStoredLinks W; set ω := q.fillLabels Yt ν
      suffices hw : stepWeight R (hotCoreSites R V) V W' Yt ω bad b = 0 by simp [hw]
      unfold stepWeight
      by_cases hb : b ∈ baseChoices R.params (readAtLevel (stepBlockFrame R.params.side n) 0 W')
      · have hIB : IsBaseChoice R.params.baseDepth (stepHotLumps R.params W') b := (Finset.mem_filter.mp hb).2
        have hb' := Finset.mem_powerset.mp hbad
        have hprod := hF R hR.readsCaseTests n hside V q W' Yt ω bad b hq hb' hH hIB hS
        have hext := ((hA R hR.readsCaseTests n hside V q hq W' Yt ω bad b hb' hH).mp hS).2
        rw [Finset.prod_eq_zero hX h0] at hprod; rcases mul_eq_zero.mp hprod.symm with h1 | h3
        · rcases mul_eq_zero.mp h1 with h1 | h2
          · obtain ⟨Xc, hXc, hΦ⟩ := Finset.prod_eq_zero_iff.mp h1
            have hYt : Xc ∈ chainComponents (clusterRange R.coupling) Yt := by
              refine mem_chainComponents_of_closed (r := R.range) (fun z hz => ((hext.mem_support_iff z).mp hz).1) ?_ hXc
              refine @fun u hu v hv hd => (hext.mem_support_iff v).mpr ⟨hv, ?_⟩
              by_contra hn; have hfar := hext.far_support v hv hn u (by simp [hu])
              rw [supDist_comm] at hfar; omega
            rw [hR.hasExpansions.2.form _ hside.mul_side W' Yt ω hH, Finset.prod_eq_zero hYt hΦ, mul_zero]; simp
          · obtain ⟨c, hcm, hc0⟩ := Finset.prod_eq_zero_iff.mp h2
            suffices hM : markProduct R (hotCoreSites R V) V W' bad = 0 by rw [hM, mul_zero]
            refine Finset.prod_eq_zero (Finset.mem_inter.mp hcm).1 ?_
            convert hc0
        · obtain ⟨y, _, hy0⟩ := Finset.prod_eq_zero_iff.mp h3; exact absurd hy0 (blockBaseWeight_ne_zero hIB _)
      · simp [baseLaw, hb]
    · rfl
  unfold coarseStateWeight; rw [hmass]; rfl
end ClusterExpansionOfAStep

namespace StepSettings
open BlockAverages
def coarseWeightSmoothStatement : Prop := ∀ R : StepSetup, R.IsWellPosed → 1 ≤ R.params.coupling * R.coupling →
    2 ^ 6 * (R.params.coupling + 1) ≤ R.params.derivBound → 0 < R.nextCoupling →
    R.coupling ≤ 1.01 * R.nextCoupling → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n →
    ∀ (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side),
      IsHullState R.params R.nextRange V Y → 0 < coarseWeightExpansion R n V Y ω →
      ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
        (∀ l, ∀ z ∈ Y, R.nextRange ≤ supDist (c l).1 z) →
        ContDiffAt ℝ 3 (fun σ : Fin k → ℝ => coarseWeightExpansion R n (perturb c X σ V) Y ω) 0 ∧
        (1 ≤ k → k ≤ 3 → AreUnitVectors X → |mixedDeriv (fun V' => Real.log (coarseWeightExpansion R n V' Y ω)) V c X| ≤
            (R.params.derivBound * R.nextCoupling) ^ k)

def coldFieldStateStatement : Prop := ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    (∀ (V : TorusField n) (ω : (∅ : Finset (TorusSite n)) → CoarseLabel R.labels.Ω R.params.side),
      coarseStateWeight R ∅ V ⟨∅, ω⟩ = kernelImage R.params R.coupling R.functional n V) ∧
    (IsBlockTorusSide R.params n → ∀ V : TorusField n, IsCold R.params.threshold V →
      hotCoreSites R V = ∅ ∧ ∀ Y : Finset (TorusSite n), IsHullState R.params R.nextRange V Y ↔ Y = ∅)

def coarseStatesSumStatement : Prop :=
  ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ V : TorusField n,
    (open Classical in ∑ Y ∈ Finset.univ.filter (IsHullState R.params R.nextRange V),
      ∫⁻ ω, ENNReal.ofReal (coarseStateWeight R (hotCoreSites R V) V ⟨Y, ω⟩)
        ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)) =
      ENNReal.ofReal (kernelImage R.params R.coupling R.functional n V)
end StepSettings

namespace ClusterExpansionOfAStep
namespace HullLocality
theorem sum_powerset_constrained_prod {B : Type} (M : Finset B) (m : B → ℝ) (must may : B → Prop)
    (hm : ∀ b, must b → may b) :
    ∑ bad ∈ M.powerset, (if (∀ b ∈ M, must b → b ∈ bad) ∧ (∀ b ∈ bad, may b) then
        ∏ b ∈ M, (if b ∈ bad then 1 - m b else m b) else 0) =
      ∏ b ∈ M, (if must b then 1 - m b else if may b then 1 else m b) := by
  -- Suppress forbidden choices by zeroing their factors before expanding.
  have h := Finset.prod_add (fun b => if may b then 1 - m b else 0)
    (fun b => if ¬ must b then m b else 0) M
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine Finset.sum_congr rfl fun t ht => ?_
    have hreq : (∀ b ∈ M, must b → b ∈ t) ↔ (∀ b ∈ M \ t, ¬ must b) := by
      simp only [Finset.mem_sdiff, and_imp, not_imp_not]
    rw [Finset.prod_ite (p := fun b => b ∈ t) (fun b => 1 - m b) m, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powerset.mp ht), Finset.filter_notMem_eq_sdiff]
    simp only [hreq, Finset.prod_ite_zero, ite_zero_mul_ite_zero, and_comm]
  · refine Finset.prod_congr rfl fun b _ => ?_; by_cases hu : must b
    · simp [hu, hm b hu]
    · by_cases hy : may b <;> simp [hu, hy]
end HullLocality

namespace ColdGasIdentity
theorem sum_powerset_avoiding_eq_prod {B : Type} [DecidableEq B] (M : Finset B) (P : B → Prop) [DecidablePred P]
    (m : B → ℝ) :
    ∑ bad ∈ M.powerset, (if ∀ c ∈ bad, ¬ P c then ∏ b ∈ M, (if b ∈ bad then 1 - m b else m b) else 0) =
      ∏ b ∈ M.filter P, m b := by
  have h := HullLocality.sum_powerset_constrained_prod M m (fun _ => False) (fun b => ¬ P b) (fun _ hf => hf.elim)
  simp only [false_imp_iff, implies_true, true_and, if_false] at h
  rw [Finset.prod_filter]; refine Eq.trans ?_ (h.trans ?_)
  · congr!
  · exact Finset.prod_congr rfl fun b _ => by by_cases hb : P b <;> simp [hb]
theorem sum_powerset_prod_complement_eq_one {B : Type} [DecidableEq B] (M : Finset B) (m : B → ℝ) :
    ∑ bad ∈ M.powerset, ∏ b ∈ M, (if b ∈ bad then 1 - m b else m b) = 1 := by
  simpa using sum_powerset_avoiding_eq_prod M (fun _ => False) m
end ColdGasIdentity

theorem sum_markProduct_real (R : StepSetup) {n : ℕ} [NeZero n] (C : Finset (TorusSite n)) (V : TorusField n)
    (W : TorusField (n * R.params.side)) : ∑ bad ∈ (markedBonds R C).powerset, markProduct R C V W bad = 1 := by
  exact ColdGasIdentity.sum_powerset_prod_complement_eq_one (markedBonds R C) (fun b => bondMark R V W b)

open BlockAverages LumpContours StepCosts
section Configurations
variable (S : StepSetup) {n : ℕ} [NeZero n]
def configurationWeight (C : Finset (TorusSite n)) (V : TorusField n) (bad : Finset (TorusBond (n * S.params.side)))
    (Y : Finset (TorusSite (n * S.params.side))) (b : BaseChoice S.params.side n)
    (W : TorusField (n * S.params.side)) (ω : Y → S.labels.Ω) : ENNReal :=
  if IsHullState S.params S.range W Y then ENNReal.ofReal (stepWeight S C V W Y ω bad b) else 0
def configurationMass (C : Finset (TorusSite n)) (V : TorusField n) (bad : Finset (TorusBond (n * S.params.side)))
    (Y : Finset (TorusSite (n * S.params.side))) (b : BaseChoice S.params.side n) (q : CoarseState S n) : ENNReal :=
  ∫⁻ W, ∫⁻ ν : q.unlabelled Y → S.labels.Ω, (if IsHullState S.params S.range (q.fieldWithStoredLinks W) Y ∧
          coarseStateOf S C (q.fieldWithStoredLinks W) Y (q.fillLabels Y ν) bad b = q then
        ENNReal.ofReal (stepWeight S C V (q.fieldWithStoredLinks W) Y (q.fillLabels Y ν) bad b) else 0)
      ∂(Measure.pi fun _ => S.labels.μ) ∂(fieldHaar (n * S.params.side))

def ConfigurationWeightMeasurable : Prop := ∀ R : StepSettings.StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n],
    R.params.n₀ ≤ n → ∀ (C : Finset (TorusFields.TorusSite n)) (V : TorusFields.TorusField n) (bad : Finset
    (TorusFields.TorusBond (n * R.params.side))) (Yt : Finset (TorusFields.TorusSite (n * R.params.side)))
    (b : StepCosts.BaseChoice R.params.side n), Measurable fun q : TorusFields.TorusField
    (n * R.params.side) × (Yt → R.labels.Ω) => configurationWeight R C V bad Yt b q.1 q.2

def ConfigurationWeightsSum : Prop := ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤
    n → ∀ (C : Finset (TorusSite n)) (V : TorusField n), ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset
    (TorusSite (n * R.params.side)), ∑ b : BaseChoice R.params.side n, ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω,
    configurationWeight R C V bad Yt b W ωt ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side)) =
    ENNReal.ofReal (kernelImage R.params R.coupling R.functional n V)

def ConfigurationSupportedOnCoarseHull : Prop :=
  ∀ R : StepSetup, R.IsWellPosed → ∀ (n : ℕ) [NeZero n], R.params.n₀ ≤ n →
    ∀ (C : Finset (TorusSite n)) (V : TorusField n)
    (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
    (b : StepCosts.BaseChoice R.params.side n),
    (∀ q : CoarseState R n, q.1 ≠ coarseHull R.params.side R.range R.nextRange bad Yt C →
        configurationMass R C V bad Yt b q = 0) ∧
    Measurable (fun ω =>
      configurationMass R C V bad Yt b ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩) ∧
    ∫⁻ ω, configurationMass R C V bad Yt b ⟨coarseHull R.params.side R.range R.nextRange bad Yt C, ω⟩
        ∂(Measure.pi fun _ => coarseLabelMeasure R.labels.μ R.params.side) =
      ∫⁻ W, ∫⁻ ωt : Yt → R.labels.Ω, configurationWeight R C V bad Yt b W ωt
        ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
end Configurations
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set
variable {R : StepSetup} {n : ℕ} [NeZero n]
theorem coarseHull_empty (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side))) :
    coarseHull R.params.side R.range R.nextRange bad Yt (∅ : Finset (TorusSite n)) = ∅ := by
  simp [coarseHull, storedBlocks, coreBlocks, attachedSites, sitesInBlocks, thickening]
theorem coarseStateMass_eq_sum (C : Finset (TorusSite n)) (V : TorusField n) (q : CoarseState R n) :
    coarseStateMass R C V q = ∑ bad ∈ (markedBonds R C).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
      ∑ b : BaseChoice R.params.side n, configurationMass R C V bad Yt b q := rfl
theorem configurationMass_measurable (hC : ConfigurationSupportedOnCoarseHull) (hR : R.IsWellPosed)
    (hn : R.params.n₀ ≤ n) (C : Finset (TorusSite n)) (V : TorusField n) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n) (Y : Finset (TorusSite n)) :
    Measurable fun ω : Y → CoarseLabel R.labels.Ω R.params.side => configurationMass R C V bad Yt b ⟨Y, ω⟩ := by
  by_cases h : Y = coarseHull R.params.side R.range R.nextRange bad Yt C
  · subst Y; exact (hC R hR n hn C V bad Yt b).2.1
  · simp only [fun ω => (hC R hR n hn C V bad Yt b).1 ⟨Y, ω⟩ h]; exact measurable_const
theorem coarseStateMass_measurable (hC : ConfigurationSupportedOnCoarseHull) (hR : R.IsWellPosed)
    (hn : R.params.n₀ ≤ n) (C : Finset (TorusSite n)) (V : TorusField n) (Y : Finset (TorusSite n)) :
    Measurable fun ω : Y → CoarseLabel R.labels.Ω R.params.side => coarseStateMass R C V ⟨Y, ω⟩ :=
  Finset.measurable_sum _ fun bad _ => Finset.measurable_sum _ fun Yt _ =>
    Finset.measurable_sum _ fun b _ => configurationMass_measurable hC hR hn C V bad Yt b Y
theorem sum_lintegral_coarseStateMass (hC : ConfigurationSupportedOnCoarseHull) (hA : ConfigurationWeightsSum)
    (hR : R.IsWellPosed) (hn : R.params.n₀ ≤ n) (C : Finset (TorusSite n)) (V : TorusField n) (S : Finset
    (Finset (TorusSite n))) (hS : ∀ bad Yt, coarseHull R.params.side R.range R.nextRange bad Yt C ∈ S) : ∑ Y ∈
    S, ∫⁻ ω, coarseStateMass R C V ⟨Y, ω⟩ ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side) =
    ENNReal.ofReal (kernelImage R.params R.coupling R.functional n V) := by
  have hm := configurationMass_measurable hC hR hn C V
  conv_lhs =>
    enter [2, Y]
    simp only [coarseStateMass_eq_sum]
    rw [lintegral_finsetSum _ fun bad _ => Finset.measurable_sum _ fun Yt _ =>
      Finset.measurable_sum _ fun b _ => hm bad Yt b Y]
    enter [2, bad]
    rw [lintegral_finsetSum _ fun Yt _ => Finset.measurable_sum _ fun b _ => hm bad Yt b Y]
    enter [2, Yt]
    rw [lintegral_finsetSum _ fun b _ => hm bad Yt b Y]
  rw [← hA R hR n hn C V, Finset.sum_comm]; refine Finset.sum_congr rfl fun bad _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun Yt _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single_of_mem _ (hS bad Yt)]
  · exact (hC R hR n hn C V bad Yt b).2.2
  · intro Y _ hY
    rw [lintegral_congr fun ω => (hC R hR n hn C V bad Yt b).1 ⟨Y, ω⟩ hY]; simp
theorem expansion_of_wellPosed (hR : R.IsWellPosed) : HasExpansion R.params R.depth R.coupling R.functional :=
  ⟨hR.functional_spec, R.density, hR.hasExpansions.1, R.labels, R.labelWeight, R.clusterFactor,
    R.siteDensity, hR.hasExpansions.2⟩
theorem coldFieldState_holds (hC : ConfigurationSupportedOnCoarseHull) (hA : ConfigurationWeightsSum)
    (hK : KernelImageIsDensity) : coldFieldStateStatement := by
  refine @fun R hR n _ hn => ⟨fun V ω => ?_, fun hside V hV => ?_⟩
  · have himage := hK R.params hR.admissible R.depth R.coupling R.functional hR.coupling_pos
      hR.range_ge_base (expansion_of_wellPosed hR) n hn
    have hm := sum_lintegral_coarseStateMass hC hA hR hn ∅ V {∅} fun bad Yt =>
      Finset.mem_singleton.mpr (coarseHull_empty (R := R) bad Yt)
    rw [Finset.sum_singleton, Measure.pi_of_empty _ ω,
      lintegral_dirac' _ (coarseStateMass_measurable hC hR hn ∅ V ∅)] at hm
    unfold coarseStateWeight; rw [hm, ENNReal.toReal_ofReal (himage.2.2.1 V)]
  · have hhot : torusHotLumps R.params V = ∅ := Finset.eq_empty_of_forall_notMem fun l hl => by
      obtain ⟨x, μ, ν, h1, h2, -⟩ := (mem_torusHotLumps_iff R.params hR.admissible hside.1 V l).mp hl
      exact absurd (hV x μ ν h1) (not_lt.mpr h2)
    have hsites : torusHotSites R.params V = ∅ := by simp [torusHotSites, hhot]
    refine ⟨by simp [hotCoreSites, hsites, thickening], fun Y => ⟨fun hY => ?_, ?_⟩⟩
    · refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨l, hl, -⟩ := hY.2 _ (Finset.mem_image_of_mem _ hy); simp [hhot] at hl
    · rintro rfl; simp [IsHullState, hsites, thickening, chainComponents]
theorem coarseStateMass_ae_lt_top (hC : ConfigurationSupportedOnCoarseHull) (hA : ConfigurationWeightsSum)
    (hH : CoarseHullIsHullState) (hR : R.IsWellPosed) (hside : IsBlockTorusSide R.params n)
    (V : TorusField n) (Y : Finset (TorusSite n)) (hY : Y ∈ Finset.univ.filter (IsHullState R.params R.nextRange V)) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side),
      coarseStateMass R (hotCoreSites R V) V ⟨Y, ω⟩ < ⊤ := by
  apply ae_lt_top (coarseStateMass_measurable hC hR hside.coarse_floor (hotCoreSites R V) V Y)
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_trans ?_ (sum_lintegral_coarseStateMass hC hA hR hside.coarse_floor (hotCoreSites R V) V
      (Finset.univ.filter (IsHullState R.params R.nextRange V)) fun bad Yt =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hH R.params hR.admissible R.range R.nextRange hR.range_le hR.nextRange_ge n hside.1 V bad Yt⟩).le)
  exact Finset.single_le_sum (f := fun Y : Finset (TorusSite n) =>
    ∫⁻ ω, coarseStateMass R (hotCoreSites R V) V ⟨Y, ω⟩
      ∂(Measure.pi fun _ : Y => coarseLabelMeasure R.labels.μ R.params.side)) (fun _ _ => zero_le) hY
theorem coarseStatesSum (hC : ConfigurationSupportedOnCoarseHull) (hA : ConfigurationWeightsSum)
    (hH : CoarseHullIsHullState) : coarseStatesSumStatement := by
  intro R hR n _ hside V
  rw [← sum_lintegral_coarseStateMass hC hA hR hside.coarse_floor (hotCoreSites R V) V
    (Finset.univ.filter (IsHullState R.params R.nextRange V)) fun bad Yt => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hH R.params hR.admissible R.range R.nextRange hR.range_le hR.nextRange_ge n hside.1 V bad Yt⟩]
  refine Finset.sum_congr rfl fun Y hY => lintegral_congr_ae ?_
  exact (coarseStateMass_ae_lt_top hC hA hH hR hside V Y hY).mono fun ω hω => ENNReal.ofReal_toReal hω.ne
end ClusterExpansionOfAStep

namespace StateMeasurability
open BlockAverages LumpContours
/-- A countable collection of measurable charts detects measurability on the ambient space. -/
theorem measurable_of_charts {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (e : ∀ i, X i → α)
    (he : ∀ i, MeasurableEmbedding (e i)) (hcover : ∀ a, ∃ i, a ∈ Set.range (e i)) {f : α → β}
    (hf : ∀ i, Measurable (f ∘ e i)) : Measurable f := fun ⦃t⦄ ht => by
  have eq : f ⁻¹' t = ⋃ i, e i '' ((f ∘ e i) ⁻¹' t) := by
    ext a
    constructor
    · intro ha; obtain ⟨i, x, rfl⟩ := hcover a
      exact Set.mem_iUnion.mpr ⟨i, x, ha, rfl⟩
    · intro ha; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
      obtain ⟨x, hx, rfl⟩ := hi
      exact hx
  exact eq.symm ▸ MeasurableSet.iUnion fun i => (he i).measurableSet_image' (hf i ht)
theorem measurable_of_countable_cover {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i)) (hcover : ∀ a, ∃ i, a ∈ S i) {f : α → β} (hf : ∀ i,
    Measurable fun x : S i => f x) : Measurable f := measurable_of_charts (fun i => (Subtype.val : S i → α))
    (fun i => MeasurableEmbedding.subtypeVal (hS i)) (fun a => (hcover a).imp fun i hi => ⟨⟨a, hi⟩, rfl⟩) hf
theorem measurable_active_cover {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Zero β]
    [Countable ι] {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a})
    (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i))
    (hcover : ∀ a, p a → ∃ i, a ∈ S i) (f : α → β) (hf : ∀ i, Measurable fun x : S i => f x) :
    Measurable fun a => if p a then f a else 0 := by
  refine measurable_of_restrict_of_restrict_compl hp ?_ ?_
  · let A := {a | p a}
    refine measurable_of_countable_cover (fun i => (Subtype.val : A → α) ⁻¹' S i)
      (fun i => measurable_subtype_coe (hS i)) (fun a => hcover a a.2) fun i => ?_
    have hl := Measurable.subtype_mk (p := fun a => a ∈ S i)
      (f := fun x : ((Subtype.val : A → α) ⁻¹' S i) => x.1.1) (h := fun x => x.2)
      (measurable_subtype_coe.comp measurable_subtype_coe)
    convert (hf i).comp hl using 1
    exact funext fun x => if_pos x.1.2
  · convert (measurable_const : Measurable fun _ : ({a | p a}ᶜ : Set α) => (0 : β)) using 1
    exact funext fun x => if_neg x.2
section StateObservables
variable {Ω : Type} [MeasurableSpace Ω] {L : ℕ}
theorem measurable_blockConfig_toProd : Measurable (BlockLabels.toProd : BlockLabels Ω L → _) := comap_measurable _
theorem measurable_siteLabel (o : BlockOffset L) : Measurable fun s : BlockLabels Ω L => s.siteLabel o :=
  (measurable_pi_apply o).comp
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_blockConfig_toProd)))
theorem measurable_linkValue (b : BlockBond L) : Measurable fun s : BlockLabels Ω L => s.linkValue b :=
  (measurable_pi_apply b).comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_blockConfig_toProd))))
def getOrDefault {α : Type} (m : WithNone α) (d : α) : α := Sum.elim (fun _ => d) id m
theorem measurable_getOrDefault {α : Type} [MeasurableSpace α] :
    Measurable fun p : WithNone α × α => getOrDefault p.1 p.2 := fun ⦃t⦄ ht => by
  have e : (fun p : WithNone α × α => getOrDefault p.1 p.2) ⁻¹' t =
      (Set.range (Sum.inl : Unit → WithNone α) ×ˢ t) ∪ ((Sum.inr '' t) ×ˢ Set.univ) := by
    ext ⟨m, d⟩
    rcases m with u | a <;> simp [getOrDefault]
  rw [e]; exact (measurableSet_range_inl.prod ht).union (ht.inr_image.prod MeasurableSet.univ)
def storedLink (ℓ : CoarseLabel Ω L) (b : BlockBond L) : WithNone UnitQuaternion :=
  Sum.elim (fun _ => Sum.inl ()) (fun s => s.linkValue b) ℓ
def storedSiteLabel (ℓ : CoarseLabel Ω L) (o : BlockOffset L) : WithNone Ω :=
  Sum.elim (fun _ => Sum.inl ()) (fun s => s.siteLabel o) ℓ
end StateObservables
variable {R : StepSetup} {n : ℕ} [NeZero n]
def coarseLabelAt (q : CoarseState R n) (y : TorusSite n) : CoarseLabel R.labels.Ω R.params.side :=
  if h : y ∈ q.1 then q.2 ⟨y, h⟩ else Sum.inl ()
theorem markAt_eq_elim (q : CoarseState R n) (y : TorusSite n) :
    q.markAt y = Sum.elim (fun _ => none) some (coarseLabelAt q y) := by
  unfold CoarseState.markAt coarseLabelAt; split_ifs with h
  · rcases q.2 ⟨y, h⟩ with u | s <;> rfl
  · rfl
theorem measurable_coarseLabelAt (Y : Finset (TorusSite n)) (y : TorusSite n) :
    Measurable fun ω : Y → CoarseLabel R.labels.Ω R.params.side => coarseLabelAt (⟨Y, ω⟩ : CoarseState R n) y := by
  unfold coarseLabelAt; by_cases h : y ∈ Y
  · simp only [dif_pos h]; exact measurable_pi_apply (⟨y, h⟩ : Y)
  · simp only [dif_neg h]; exact measurable_const
theorem fieldWithStoredLinks_eq (q : CoarseState R n) (W : TorusField (n * R.params.side))
    (x : TorusSite (n * R.params.side)) (i : Fin 4) : q.fieldWithStoredLinks W x i =
      getOrDefault (storedLink (coarseLabelAt q (parentBlock R.params.side x)) (siteOffset x, i)) (W x i) := by
  rw [CoarseState.fieldWithStoredLinks, markAt_eq_elim]
  rcases coarseLabelAt q (parentBlock R.params.side x) with u | s
  · rfl
  · simp only [Sum.elim_inr, storedLink]
    rcases s.linkValue (siteOffset x, i) with u | g <;> rfl
theorem labelAt_eq_storedSiteLabel (q : CoarseState R n) (z : TorusSite (n * R.params.side)) :
    q.labelAt z = storedSiteLabel (coarseLabelAt q (parentBlock R.params.side z)) (siteOffset z) := by
  rw [CoarseState.labelAt, markAt_eq_elim]
  rcases coarseLabelAt q (parentBlock R.params.side z) with u | s <;> rfl
theorem measurable_fieldWithStoredLinks (Y : Finset (TorusSite n)) :
    Measurable fun p : (Y → CoarseLabel R.labels.Ω R.params.side) × TorusField (n * R.params.side) =>
      CoarseState.fieldWithStoredLinks (⟨Y, p.1⟩ : CoarseState R n) p.2 := by
  refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => ?_; simp only [fieldWithStoredLinks_eq]
  have h1 : Measurable fun p : (Y → CoarseLabel R.labels.Ω R.params.side) × TorusField (n * R.params.side) =>
      storedLink (coarseLabelAt (⟨Y, p.1⟩ : CoarseState R n) (parentBlock R.params.side x)) (siteOffset x, i) :=
    ((measurable_const (a := Sum.inl ())).sumElim (measurable_linkValue (siteOffset x, i))).comp
      ((measurable_coarseLabelAt Y _).comp measurable_fst)
  suffices h2 : Measurable fun p : (Y → CoarseLabel R.labels.Ω R.params.side) × TorusField (n * R.params.side) =>
      p.2 x i from measurable_getOrDefault.comp (h1.prodMk h2)
  · exact (measurable_pi_apply i).comp ((measurable_pi_apply x).comp measurable_snd)
theorem measurable_storedField (Y : Finset (TorusSite n)) : Measurable fun ω : Y →
    CoarseLabel R.labels.Ω R.params.side => CoarseState.storedField (⟨Y, ω⟩ : CoarseState R n) :=
  (measurable_fieldWithStoredLinks Y).comp (measurable_id.prodMk measurable_const)
theorem measurable_labelAt (Y : Finset (TorusSite n)) (z : TorusSite (n * R.params.side)) : Measurable fun ω : Y →
    CoarseLabel R.labels.Ω R.params.side => CoarseState.labelAt (⟨Y, ω⟩ : CoarseState R n) z := by
  simp only [labelAt_eq_storedSiteLabel]
  exact ((measurable_const (a := Sum.inl ())).sumElim (measurable_siteLabel (siteOffset z))).comp (measurable_coarseLabelAt Y _)
structure ShapeEquivalent (q q' : CoarseState R n) : Prop where
  support_eq : q.1 = q'.1
  shape_eq : ∀ y, labelShape (coarseLabelAt q y) = labelShape (coarseLabelAt q' y)
theorem present_iff_isRight {α : Type} (a : WithNone α) : a ≠ Sum.inl () ↔ a.isRight = true := by cases a <;> simp
private theorem isRight_eq_of_shape {α β : Type} [Fintype α] {f g : α → WithNone β}
    {df : DecidablePred fun o => f o ≠ Sum.inl ()} {dg : DecidablePred fun o => g o ≠ Sum.inl ()}
    (he : @Finset.filter α (fun o => f o ≠ Sum.inl ()) df Finset.univ =
      @Finset.filter α (fun o => g o ≠ Sum.inl ()) dg Finset.univ) (o : α) : (f o).isRight = (g o).isRight := by
  have := Iff.of_eq (congrArg (fun s : Finset α => o ∈ s) he)
  rw [Bool.eq_iff_iff]; simpa [present_iff_isRight] using this
theorem markAt_shape {q q' : CoarseState R n} (h : ShapeEquivalent q q') (y : TorusSite n) :
    (q.markAt y = none ∧ q'.markAt y = none) ∨ ∃ s s', q.markAt y = some s ∧ q'.markAt y = some s' ∧
    s.isCore = s'.isCore ∧ s.badBond = s'.badBond ∧ (∀ o, (s.siteLabel o).isRight = (s'.siteLabel o).isRight) ∧
    s.basePoint = s'.basePoint ∧ ∀ b, (s.linkValue b).isRight = (s'.linkValue b).isRight := by
  have hs := h.shape_eq y; rw [markAt_eq_elim, markAt_eq_elim]
  rcases hq : coarseLabelAt q y with u | s <;> rcases hq' : coarseLabelAt q' y with u' | s'
  · left; simp
  · simp [hq, hq', labelShape] at hs
  · simp [hq, hq', labelShape] at hs
  · rw [hq, hq'] at hs; simp only [labelShape, BlockLabels.shape, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    exact Or.inr ⟨s, s', rfl, rfl, h1, h2, isRight_eq_of_shape h3, h4, isRight_eq_of_shape h5⟩
theorem markedZone_eq {q q' : CoarseState R n} (h : ShapeEquivalent q q') : q.markedZone = q'.markedZone := by
  unfold CoarseState.markedZone; refine h.support_eq.symm ▸ Finset.filter_congr fun y _ => ?_
  rcases markAt_shape h y with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _⟩ <;> simp [h1, h2]
theorem storedBadBonds_eq {q q' : CoarseState R n} (h : ShapeEquivalent q q') :
    q.storedBadBonds = q'.storedBadBonds := by
  refine Finset.filter_congr fun b _ => ?_
  rcases markAt_shape h (parentBlock R.params.side b.1) with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _, h3, _⟩
  · simp [h1, h2]
  · simp [h1, h2, h3]
theorem storedFieldBonds_eq {q q' : CoarseState R n} (h : ShapeEquivalent q q') :
    q.storedFieldBonds = q'.storedFieldBonds := by
  refine Finset.filter_congr fun b _ => ?_
  rcases markAt_shape h (parentBlock R.params.side b.1) with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _, _, _, _, h3⟩
  · simp [h1, h2]
  · simp only [h1, h2, Option.some.injEq, exists_eq_left']
    rw [present_iff_isRight, present_iff_isRight, h3]
theorem labelAt_isRight_eq {q q' : CoarseState R n} (h : ShapeEquivalent q q')
    (z : TorusSite (n * R.params.side)) : (q.labelAt z).isRight = (q'.labelAt z).isRight := by
  unfold CoarseState.labelAt
  rcases markAt_shape h (parentBlock R.params.side z) with ⟨h1, h2⟩ | ⟨s, s', h1, h2, _, _, h3, _⟩
  · simp [h1, h2]
  · simp [h1, h2, h3]
theorem labelSet_eq {q q' : CoarseState R n} (h : ShapeEquivalent q q') : q.labelSet = q'.labelSet := by
  refine Finset.filter_congr fun z _ => ?_; rw [present_iff_isRight, present_iff_isRight, labelAt_isRight_eq h z]
omit [NeZero n] in
theorem fillLabels_apply_or_default (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side)))
    (d : Yt → R.labels.Ω) (ν : q.unlabelled Yt → R.labels.Ω) :
    q.fillLabels Yt ν = fun z : Yt => getOrDefault (q.labelAt z)
      (if h : (z : TorusSite (n * R.params.side)) ∈ q.unlabelled Yt then ν ⟨z, h⟩ else d z) := by
  funext z; unfold CoarseState.fillLabels
  split
  · rename_i a hz
    simp [hz, getOrDefault]
  · rename_i u hz
    have hm : (z : TorusSite (n * R.params.side)) ∈ q.unlabelled Yt := Finset.mem_filter.mpr ⟨z.2, by rw [hz]⟩
    simp [hz, getOrDefault, hm]
omit [NeZero n] in
theorem measurable_fillLabels (q : CoarseState R n) (Yt : Finset (TorusSite (n * R.params.side))) :
    Measurable (q.fillLabels Yt) := measurable_pi_iff.mpr fun z => by
  unfold CoarseState.fillLabels; split
  · exact measurable_const
  · exact measurable_pi_apply _
end StateMeasurability

namespace BlockPlaces
open TorusBalls
variable {n L : ℕ}
/-- Lifting a site to an integer preserves its residue within a block. -/
theorem cast_intCast_emod (z : ℤ) : (((z : ZMod (n * L)).cast : ℤ) % (L : ℤ)) = z % (L : ℤ) := by
  rw [ZMod.coe_intCast, Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (dvd_mul_left L n))]
theorem shiftedResidue (z : ℤ) : (((z : ZMod (n * L)).cast : ℤ) + ((L : ℤ) - 1) / 2) % (L : ℤ) =
      (z + ((L : ℤ) - 1) / 2) % (L : ℤ) := by rw [Int.add_emod, cast_intCast_emod, ← Int.add_emod]
theorem parentBlock_blockSite [NeZero n] [NeZero L] (y : TorusSite n) (o : BlockOffset L) :
    parentBlock L (blockSite y o : TorusSite (n * L)) = y := funext fun i => by
  have hpos : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  simp only [parentBlock, blockSite, siteOfInt]
  rw [parentBlock_intCast, add_assoc, sub_add_cancel, add_comm, Int.add_mul_ediv_left _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (o i).2), zero_add, ZMod.intCast_zmod_cast]
theorem siteOffset_blockSite [NeZero n] [NeZero L] (y : TorusSite n) (o : BlockOffset L) :
    siteOffset (blockSite y o : TorusSite (n * L)) = o := funext fun i => by
  simp only [siteOffset, blockSite, siteOfInt]
  rw [shiftedResidue, add_assoc, sub_add_cancel, add_comm, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (o i).2)]
  ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (o i).2]
theorem blockSite_parentBlock_siteOffset [NeZero n] [NeZero L] (x : TorusSite (n * L)) :
    blockSite (parentBlock L x) (siteOffset x) = x := by
  let f : TorusSite n × BlockOffset L → TorusSite (n * L) := fun p => blockSite p.1 p.2
  have hleft : Function.LeftInverse (fun z => (parentBlock L z, siteOffset z)) f := fun p =>
    Prod.ext (parentBlock_blockSite p.1 p.2) (siteOffset_blockSite p.1 p.2)
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hleft.injective, by simp [TorusSite, BlockOffset, ZMod.card, mul_pow]⟩
  obtain ⟨⟨y, o⟩, rfl⟩ := hb.2 x; simp only [f, parentBlock_blockSite, siteOffset_blockSite]
theorem sameParent_supDist_le [NeZero n] [NeZero L] {u v : TorusSite (n * L)} (h : parentBlock L u = parentBlock L v) :
    supDist u v ≤ L := by
  have hu := blockSite_parentBlock_siteOffset u
  have hv := blockSite_parentBlock_siteOffset v; rw [h] at hu
  set y := parentBlock L v
  set o := siteOffset u; set o' := siteOffset v
  have hd : (blockSite y o' : TorusSite (n * L)) =
      blockSite y o + siteOfInt (fun i => ((o' i : ℕ) : ℤ) - ((o i : ℕ) : ℤ)) := funext fun i => by
    simp only [blockSite, siteOfInt, Pi.add_apply]; push_cast; ring
  rw [← hu, ← hv, hd]; refine supDist_add_siteOfInt_le _ _ _ fun i => ?_
  have h1 := (o i).2
  have h2 := (o' i).2; omega
theorem supDist_parentBlock_le_one [NeZero n] [NeZero L] (hL : 2 ≤ L) (p q : TorusSite (n * L))
    (h : supDist p q ≤ 1) : supDist (parentBlock L p) (parentBlock L q) ≤ 1 := by
  have h1 := supDist_parentBlock_le_div_add_one L p q
  have h2 : supDist p q / L = 0 := Nat.div_eq_of_lt (by omega); omega
theorem sum_blockOffset_eq_sum_sitesInBlocks [NeZero n] [NeZero L] {M : Type} [AddCommMonoid M] (Y : TorusSite n)
    (f : TorusSite (n * L) → M) : ∑ o : BlockOffset L, f (blockSite Y o) = ∑ z ∈ sitesInBlocks L {Y}, f z := by
  refine Finset.sum_bij (fun o _ => blockSite Y o) (fun o _ => ?_) ?_ ?_ (fun _ _ => rfl)
  · simp [sitesInBlocks, parentBlock_blockSite]
  · intro o _ o' _ he; simpa only [siteOffset_blockSite] using congrArg (siteOffset (L := L)) he
  · intro z hz; have h : parentBlock L z = Y := by simpa [sitesInBlocks] using hz
    exact ⟨siteOffset z, Finset.mem_univ _, h ▸ blockSite_parentBlock_siteOffset z⟩

theorem card_sitesInBlocks_singleton_eq [NeZero n] [NeZero L] (Y : TorusSite n) :
    (sitesInBlocks L {Y}).card = L ^ 4 := by
  simpa [BlockOffset] using (sum_blockOffset_eq_sum_sitesInBlocks (L := L) Y (fun _ => (1 : ℕ))).symm
theorem card_sitesInBlocks_eq [NeZero n] [NeZero L] (S : Finset (TorusSite n)) :
    (sitesInBlocks L S).card = S.card * L ^ 4 := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, card_sitesInBlocks_singleton_eq] using
    (TorusLumps.sum_sitesInBlocks_fibres (L := L) S (fun _ => (1 : ℕ))).symm
theorem card_bonds_inBlocks_le [NeZero n] [NeZero L] {S : Finset (TorusSite n)}
    (T : Finset (TorusBond (n * L))) (hT : ∀ b ∈ T, parentBlock L b.1 ∈ S) : T.card ≤ S.card * L ^ 4 * 4 := by
  have hsub : T ⊆ sitesInBlocks L S ×ˢ (Finset.univ : Finset (Fin 4)) := fun b hb =>
    Finset.mem_product.mpr ⟨by simpa [sitesInBlocks] using hT b hb, Finset.mem_univ _⟩
  exact (Finset.card_le_card hsub).trans (by simp [card_sitesInBlocks_eq])
end BlockPlaces

namespace ClusterExpansionOfAStep
variable {n : ℕ} [NeZero n]
theorem mem_coreBlocks_iff_exists {L r : ℕ} [NeZero L] {A : Finset (TorusSite (n * L))} {y : TorusSite n} :
    y ∈ coreBlocks L r A ↔ ∃ p : TorusSite (n * L), parentBlock L p = y ∧ ∃ z ∈ A, _root_.YangMills.Construction.TorusFields.supDist p z ≤ 4 * r := by
  simp only [coreBlocks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter,
    sitesInBlocks, Finset.mem_singleton, TorusFields.mem_thickening]
theorem exists_parentBlock_eq (L : ℕ) [NeZero L] (y : TorusSite n) : ∃ z : TorusSite (n * L), parentBlock L z = y :=
  ⟨_, BlockPlaces.parentBlock_blockSite y (fun _ => 0 : BlockOffset L)⟩
theorem mem_union_coreBlocks_iff {L r : ℕ} [NeZero L] {C : Finset (TorusSite n)}
    {A : Finset (TorusSite (n * L))} (h : sitesInBlocks L C ⊆ A) {y : TorusSite n} :
    y ∈ C ∪ coreBlocks L r A ↔ ∃ p : TorusSite (n * L), parentBlock L p = y ∧ ∃ z ∈ A, supDist p z ≤ 4 * r := by
  rw [Finset.mem_union, mem_coreBlocks_iff_exists]; refine ⟨fun hy => hy.elim (fun hc => ?_) id, Or.inr⟩
  obtain ⟨p, rfl⟩ := exists_parentBlock_eq L y
  exact ⟨p, rfl, p, h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩), by simp [supDist_self]⟩
theorem exists_near_of_mem_coreBlocks {L r : ℕ} [NeZero L] {A : Finset (TorusSite (n * L))}
    {u : TorusSite (n * L)} (hu : parentBlock L u ∈ coreBlocks L r A) : ∃ z ∈ A, supDist u z ≤ 4 * r + L := by
  obtain ⟨x, hx, z, hz, hxz⟩ := mem_coreBlocks_iff_exists.mp hu
  have h := BlockPlaces.sameParent_supDist_le hx.symm
  exact ⟨z, hz, (supDist_triangle u x z).trans (by omega)⟩

namespace ClassNeighbourhood
variable {R : StepSetup} (s : ChartSetting R n) (c : SettingCore R n)
abbrev pieceSites : Finset (TorusSite (n * R.params.side)) :=
  open Classical in c.badBonds.image Prod.fst ∪ s.support ∪ sitesInBlocks R.params.side c.core
theorem mem_storedBlockSet {Y : TorusSite n} : Y ∈ s.storedBlockSet c ↔ ∃ z : TorusSite (n * R.params.side),
    parentBlock R.params.side z = Y ∧ ∃ v ∈ pieceSites s c, TorusFields.supDist z v ≤ 4 * R.range := by
  rw [ChartSetting.storedBlockSet, ChartSetting.storedComponents, clusterComponents, biUnion_chainComponents]
  exact mem_union_coreBlocks_iff (fun _ hz => Finset.mem_union_right _ hz)
end ClassNeighbourhood
end ClusterExpansionOfAStep
end
end YangMills.Construction
