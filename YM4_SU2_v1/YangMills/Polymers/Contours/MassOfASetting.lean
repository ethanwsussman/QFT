import YangMills.Polymers.Contours.ClassesOfTheGas
import YangMills.Polymers.Contours.SumOfTheDensities
import YangMills.Polymers.Contours.ColdExpansionOfTheImage
import YangMills.Polymers.Contours.FloorsOfTheParameters
import YangMills.Polymers.Contours.LabelDataOfAStep
open scoped Classical
noncomputable section
namespace YangMills.Construction
open MeasureTheory TorusLumps StepSettings StepGas RenormalizationStepParameters Dobrushin
open TorusFields
variable {R : StepSetup} {n : ℕ}
namespace StepGas
def CoarseFactorExpansionMeasurable : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ S : StepSetup, S.OnParameters T y → S.IsWellPosed →
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide S.params n → ∀ Y : Finset (TorusSite n), ∀ X : Finset (TorusSite n),
        Measurable fun p : TorusField n × (Y → CoarseLabel S.labels.Ω S.params.side) => coarseFactorExpansion S n p.1 Y p.2 X

def CoarseWeightExpansionMeasurable : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ S : StepSetup, S.OnParameters T y → S.IsWellPosed →
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide S.params n → ∀ Y : Finset (TorusSite n),
      open Classical in
      Measurable fun p : TorusField n × (Y → CoarseLabel S.labels.Ω S.params.side) =>
        if IsHullState S.params S.nextRange p.1 Y then coarseWeightExpansion S n p.1 Y p.2 else 0

def GasGround.spinActivity [NeZero n] (G : GasGround R n) (c : ℝ) (i : G.GasSpin) : ℝ :=
  clusterWeight R.params.side c R.coupling R.range i.1
end StepGas
def ClusterExpansionOfAStep.GasIsActivityBounded : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤
    1.01 * R.coupling → ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → ∀ off : G.GasSpin →
    Prop, G.pairConstraint.IsActivityBounded (G.referenceMeasureOff off) G.weight (G.spinActivity T.gasRate)

variable [NeZero n]
open scoped ENNReal
section CaseWeights
open BlockAverages LumpContours ColdStepAtMirrorFrames StepCosts
abbrev ClusterExpansionOfAStep.CaseFunctional (R : StepSetup) (n : ℕ) : Type :=
  (W : TorusField (n * R.params.side)) → (support : Finset (TorusSite (n * R.params.side))) →
    (support → R.labels.Ω) → Finset (TorusBond (n * R.params.side)) → BaseChoice R.params.side n → ℝ≥0∞
structure ClusterExpansionOfAStep.IsCaseFunctional (F : ClusterExpansionOfAStep.CaseFunctional R n) : Prop where
  measurable : ∀ (support : Finset (TorusSite (n * R.params.side)))
    (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n),
    Measurable fun p : TorusField (n * R.params.side) × (support → R.labels.Ω) => F p.1 support p.2 bad b
  gauge_invariant : ∀ (W : TorusField (n * R.params.side)) (support : Finset (TorusSite (n * R.params.side)))
    (ω : support → R.labels.Ω) (bad : Finset (TorusBond (n * R.params.side))) (b : BaseChoice R.params.side n)
    (u : TorusSite (n * R.params.side) → UnitQuaternion),
    IsHullState R.params R.range W support → 0 < R.labelWeight (n * R.params.side) W support ω →
    (∀ c, u (toTorusSite (n * R.params.side) (b c)) = 1) →
    (∀ y : TorusSite n, u (blockSite y fun _ => ⟨(R.params.side - 1) / 2, by
      have := NeZero.pos R.params.side
      omega⟩) = 1) →
    F (gaugeTransform u W) support (R.labels.act support u ω) bad b = F W support ω bad b
theorem ClusterExpansionOfAStep.isCaseFunctional_one : ClusterExpansionOfAStep.IsCaseFunctional
    (R := R) (n := n) (fun _ _ _ _ _ => 1) := ⟨fun _ _ _ => measurable_const, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
def StepGas.GasGround.CaseAvoids (G : GasGround R n) (A : Finset (TorusSite n))
    (bad : Finset (TorusBond (n * R.params.side))) (support : Finset (TorusSite (n * R.params.side))) : Prop :=
  (∀ c ∈ bad, c ∉ G.recordedBad → parentBlock R.params.side c.1 ∉ A) ∧
    ∀ z ∈ support, z ∉ G.recordedSites → parentBlock R.params.side z ∉ A
def StepGas.GasGround.caseIntegrand (G : GasGround R n) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (bad : Finset (TorusBond (n * R.params.side))) (support : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) (W : TorusField (n * R.params.side))
    (ν : G.state.unlabelled support → R.labels.Ω) : ℝ≥0∞ :=
  if IsHullState R.params R.range (G.state.fieldWithStoredLinks W) support ∧
      coarseStateOf R G.cut (G.state.fieldWithStoredLinks W) support (G.state.fillLabels support ν) bad b =
        G.state then
    F (G.state.fieldWithStoredLinks W) support (G.state.fillLabels support ν) bad b *
      ENNReal.ofReal (stepWeight R G.cut G.coarse (G.state.fieldWithStoredLinks W) support
        (G.state.fillLabels support ν) bad b)
  else 0
def StepGas.GasGround.caseIntegral (G : GasGround R n) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (bad : Finset (TorusBond (n * R.params.side))) (support : Finset (TorusSite (n * R.params.side)))
    (b : BaseChoice R.params.side n) : ℝ≥0∞ := ∫⁻ W, ∫⁻ ν : G.state.unlabelled support →
    R.labels.Ω, G.caseIntegrand F bad support b W ν ∂(Measure.pi fun _ => R.labels.μ) ∂(fieldHaar (n * R.params.side))
def StepGas.GasGround.caseMass (G : GasGround R n) (A : Finset (TorusSite n))
    (F : ClusterExpansionOfAStep.CaseFunctional R n) : ℝ≥0∞ :=
  ∑ bad ∈ (markedBonds R G.cut).powerset, ∑ support : Finset (TorusSite (n * R.params.side)),
    if G.CaseAvoids A bad support then ∑ b : BaseChoice R.params.side n, G.caseIntegral F bad support b else 0
theorem StepGas.GasGround.caseMass_empty_eq (G : GasGround R n) (X : ClusterExpansionOfAStep.CaseFunctional R n) :
    G.caseMass ∅ X = ∑ bad ∈ (markedBonds R G.cut).powerset, ∑ Yt : Finset (TorusSite (n * R.params.side)),
      ∑ b : BaseChoice R.params.side n, G.caseIntegral X bad Yt b := by
  refine Finset.sum_congr rfl fun bad _ => Finset.sum_congr rfl fun Yt _ => ?_
  exact if_pos (⟨fun _ _ _ => by simp, fun _ _ _ => by simp⟩ : G.CaseAvoids ∅ bad Yt)
def StepSettings.ChartSetting.settingIntegral (s : ChartSetting R n) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (bad : Finset (TorusBond (n * R.params.side))) : ℝ≥0∞ :=
  ∫⁻ η, F (s.field η) s.support s.labelling bad s.bases * ENNReal.ofReal (s.cutoffProduct η * Real.exp (-s.potential η))
def StepGas.GasGround.gasIntegrand (G : GasGround R n) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (σ : G.Config) : ℝ≥0∞ :=
  if G.pairConstraint.IsAdmissible σ then (G.settingOf (G.familyOf σ)).settingIntegral F (G.badBondsOf σ) else 0
def StepGas.GasGround.gasMass (G : GasGround R n) (A : Finset (TorusSite n))
    (F : ClusterExpansionOfAStep.CaseFunctional R n) : ℝ≥0∞ :=
  ∫⁻ σ, G.gasIntegrand F σ ∂Measure.pi (G.referenceMeasure A)
def WeightedResponses.gasIntegrandMeasurableStatement : Prop := ∀ T : ParameterAssignment, T.Admissible →
    ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y → R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → ∀ F : ClusterExpansionOfAStep.CaseFunctional R n,
    ClusterExpansionOfAStep.IsCaseFunctional F → Measurable (G.gasIntegrand F)
theorem StepGas.GasGround.familyOf_allVacant (G : GasGround R n) : G.familyOf G.allVacant = GasFamily.empty :=
  funext fun θ => by
    unfold GasGround.familyOf GasGround.allVacant GasFamily.empty
    by_cases h : G.IsGasSupport θ <;> simp [h]
theorem StepGas.GasGround.settingMass_ne_top_of_weight_pos (G : GasGround R n)
    (hpos : ∀ σ, G.pairConstraint.IsAdmissible σ → 0 < G.weight σ)
    (σ : G.Config) (ha : G.pairConstraint.IsAdmissible σ) :
    settingMass (G.settingOf (G.familyOf σ)) ≠ ⊤ := fun ht => by
  have hw := hpos σ ha; simp [GasGround.weight, ha, ht] at hw

/-- A factor depending only on the occupied sites and their labels is constant
on the remaining chart coordinates. -/
theorem StepGas.GasGround.gasIntegrand_labelFactor (G : GasGround R n)
    (hfin : ∀ σ, G.pairConstraint.IsAdmissible σ → settingMass (G.settingOf (G.familyOf σ)) ≠ ⊤)
    (h : (Yt : Finset (TorusSite (n * R.params.side))) → (Yt → R.labels.Ω) → ℝ) (σ : G.Config) : G.gasIntegrand
    (fun _ Yt ωt _ _ => ENNReal.ofReal (h Yt ωt)) σ = ENNReal.ofReal (h (G.settingOf (G.familyOf σ)).support
    (G.settingOf (G.familyOf σ)).labelling) * G.pairConstraint.weightDensity G.weight σ := by
  unfold GasGround.gasIntegrand Dobrushin.PairConstraint.weightDensity
  by_cases ha : G.pairConstraint.IsAdmissible σ
  · rw [if_pos ha, if_pos ha, GasGround.weight, if_pos ha, ENNReal.ofReal_toReal (hfin σ ha)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [if_neg ha, if_neg ha, mul_zero]

def ClusterExpansionOfAStep.CaseMassEqGasMass : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      ∀ (A : Finset (TorusSite n)) (F : ClusterExpansionOfAStep.CaseFunctional R n), ClusterExpansionOfAStep.IsCaseFunctional F →
        Measurable (G.gasIntegrand F) → G.caseMass A F =
          ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
            ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
              G.gasMass A F
end CaseWeights

def StepSettings.StepSetup.supportPrice (R : StepSetup) {n : ℕ} [NeZero n] (θ : GasSupport R n)
    (W : TorusField (n * R.params.side)) : ℝ :=
  R.coupling * R.params.κ * R.params.threshold ^ 2 * ((hotLumpsWithin R.params W θ.2).card : ℝ) +
    R.params.κ₁ * R.coupling * R.params.threshold ^ 2 * (excessLength R.params R.range θ.2 W : ℝ)
def StepSettings.ChartSetting.classExponent {R : StepSetup} {n : ℕ} [NeZero n]
    (s' : ChartSetting R n) (ch : ℝ) (θ : GasSupport R n) : ℝ := s'.densityNear θ.2 +
    R.supportPrice θ (s'.field 0) - 16 * ch * R.coupling * (supportUnitCount R.params.side R.range θ : ℝ)
def ClusterExpansionOfAStep.InsertClassMassBound : Prop :=
  AtSmallRateAndLargeCoupling fun T R =>
    ∀ (n : ℕ) [NeZero n] (G : StepGas.GasGround R n)
    (σ : G.Config) (i : G.GasSpin) (s : StepGas.SupportState i.1), G.IsCanonicalGround →
    G.pairConstraint.IsAdmissible σ →
    (G.settingOf (G.familyOf σ)).IsAdmissible → G.IsGasFamily ((G.familyOf σ).insertClass i.1 s) →
    (∀ θ, (G.familyOf σ).Occupies θ → i.1.FarApart θ) → (G.settingOf ((G.familyOf σ).insertClass i.1 s)).IsAdmissible →
    (∀ b ∈ i.1.1, 1 - StepSettings.bondMark R G.coarse (G.frameField (StepGas.GasFamily.single i.1 s)) b ≠ 0) →
    StepGas.settingMass (G.settingOf ((G.familyOf σ).insertClass i.1 s)) ≤ ENNReal.ofReal (Real.exp
        ((G.settingOf ((G.familyOf σ).insertClass i.1 s)).classExponent T.gasRate i.1)) *
        StepGas.settingMass (G.settingOf (G.familyOf σ))

namespace StepSettings
/-- Forgetting all test factors identifies each restricted mass with a partition function.
The empty family also fixes its reference weight. -/
def GroundGasPartition : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → G.groundSetting.IsAdmissible ∧ 0 < G.coldWeight ∧
      G.coldWeight = ∫ η, G.groundSetting.cutoffProduct η * Real.exp (-G.groundSetting.potential η) ∧
      Measurable (G.pairConstraint.weightDensity G.weight) ∧ ∀ A, G.caseMass A (fun _ _ _ _ _ => 1) =
        ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
          ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
          G.partitionFunction A

def coarseStateGasStatement : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → G.groundSetting.IsAdmissible ∧ 0 < G.coldWeight ∧
      G.coldWeight = ∫ η, G.groundSetting.cutoffProduct η * Real.exp (-G.groundSetting.potential η) ∧
      coarseStateMass R G.cut G.coarse G.state =
        ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
          ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
            G.partitionFunction ∅ ∧
      coarseStateWeight R G.cut G.coarse G.state = R.functional (n * R.params.side) (trivialField (n * R.params.side)) *
          (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) * G.coldWeight * G.xi ∅

def SettingsAgreeOfGroundsAgree : Prop := ∀ (R : StepSetup) (n n' : ℕ) [NeZero n] [NeZero n'] (G : GasGround R n)
    (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n') (m : ℕ), Odd R.params.side → 2 ≤
    n → 2 ≤ n' → GroundsAgreeNear G G' Y Y' m → SettingsAgreeAwayFromFrames G.groundSetting G'.groundSetting Y Y' m
end StepSettings

open StepCosts
open BlockAverages (UnitQuaternion)
def StepGas.GasGround.IsPairwiseFarApart (G : GasGround R n) (Γ : Finset G.GasSpin) : Prop :=
  ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → i.1.FarApart j.1
def StepGas.GasGround.familyBadBonds (G : GasGround R n) (Γ : Finset G.GasSpin) :
    Finset (TorusBond (n * R.params.side)) := G.recordedBad ∪ Γ.biUnion fun i => i.1.1
def StepGas.GasGround.familySites (G : GasGround R n) (Γ : Finset G.GasSpin) : Finset (TorusSite (n * R.params.side)) :=
  G.recordedSites ∪ Γ.biUnion fun i => i.1.2
abbrev SpinFamilies.FamilyState (G : GasGround R n) (Γ : Finset G.GasSpin) : Type := ∀ i : Γ, SupportState i.1.1
def StepGas.GasGround.familyData (G : GasGround R n) {Γ : Finset G.GasSpin}
    (c : SpinFamilies.FamilyState G Γ) : GasFamily R n := fun θ =>
  if h : G.IsGasSupport θ then valuesOn (S := fun i : G.GasSpin => SupportState i.1) Γ c ⟨θ, h⟩ else Sum.inl ()
def StepGas.GasGround.familySetting (G : GasGround R n) {Γ : Finset G.GasSpin}
    (c : SpinFamilies.FamilyState G Γ) : ChartSetting R n := G.settingOf (G.familyData c)
/-- Replace the links in the family cores, keeping all other links fixed. -/
def StepGas.GasGround.insertLinks (G : GasGround R n) (Γ : Finset G.GasSpin)
    (a : ∀ i : Γ, i.1.1.coreBonds → UnitQuaternion) (W : TorusField (n * R.params.side)) :
    TorusField (n * R.params.side) := fun x k =>
  if h : ∃ i : Γ, (x, k) ∈ i.1.1.coreBonds then a h.choose ⟨_, h.choose_spec⟩ else W x k
def StepGas.GasGround.familyActivity (G : GasGround R n) {Γ : Finset G.GasSpin}
    (c : SpinFamilies.FamilyState G Γ) : ℝ≥0∞ :=
  if ∀ i : Γ, G.IsAllowed i.1.1 (c i) then ∏ i : Γ, ENNReal.ofReal (G.activity i.1.1 (c i)) else 0
def SpinFamilies.cellBlock (L n : ℕ) [NeZero L] (c : (stepBlockFrame L n).Cell) : TorusSite n :=
  toTorusSite (F := stepBlockFrame L n) (j := 1) n c
def StepGas.GasGround.basesOfOffsets (G : GasGround R n) (Γ : Finset G.GasSpin)
    (o : ∀ i : Γ, i.1.1.core → BlockOffset R.params.side) : BaseChoice R.params.side n := fun c =>
  if h : ∃ i : Γ, SpinFamilies.cellBlock R.params.side n c ∈ i.1.1.core then
    frameBlockSite R.params.side n (SpinFamilies.cellBlock R.params.side n c) (o h.choose ⟨_, h.choose_spec⟩)
  else G.groundBases c
def StepGas.GasGround.freeBlocks (G : GasGround R n) (Γ : Finset G.GasSpin) : Finset (TorusSite n) :=
  Finset.univ \ (coreBlocks R.params.side R.range G.anchorSites ∪ Γ.biUnion fun i => i.1.core)
def StepGas.GasGround.remainingMarks (G : GasGround R n) (free bad : Finset (TorusBond (n * R.params.side)))
    (W : TorusField (n * R.params.side)) : ℝ :=
  ∏ β ∈ markedBonds R G.cut \ free,
    if β ∈ bad then 1 - bondMark R G.coarse W β else bondMark R G.coarse W β
def StepGas.GasGround.restIntegrand (G : GasGround R n) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
    (free : Finset (TorusBond (n * R.params.side)))
    (ν : G.state.unlabelled Yt → R.labels.Ω) (W : TorusField (n * R.params.side)) : ℝ≥0∞ :=
  if IsHullState R.params R.range W Yt ∧ coarseStateOf R G.cut W Yt (G.state.fillLabels Yt ν) bad b = G.state then
    F W Yt (G.state.fillLabels Yt ν) bad b *
      ENNReal.ofReal (R.labelWeight (n * R.params.side) W Yt (G.state.fillLabels Yt ν) * baseLaw W b *
        (∏ c : (stepBlockFrame R.params.side n).Cell × Fin 4,
          bondKernel R.params R.coupling (readAtLevel (stepBlockFrame R.params.side n) 0 W)
            (readAtLevel (stepBlockFrame R.params.side n) 1 G.coarse) b c) *
        G.remainingMarks free bad W)
  else 0
namespace SpinFamilies
variable {G : GasGround R n} {Γ : Finset G.GasSpin}
theorem familyData_self (c : FamilyState G Γ) (i : Γ) : G.familyData c i.1.1 = Sum.inr (c i) := by
  rw [GasGround.familyData, dif_pos i.1.2]
  show valuesOn (S := fun i : G.GasSpin => SupportState i.1) Γ c i.1 = _; rw [valuesOn, dif_pos i.2]
theorem familyData_of_forall_ne (c : FamilyState G Γ) {θ : GasSupport R n} (h : ∀ i : Γ, i.1.1 ≠ θ) :
    G.familyData c θ = Sum.inl () := by
  unfold GasGround.familyData
  if hs : G.IsGasSupport θ then ?pos else rw [dif_neg hs]
  · rw [dif_pos hs]; unfold valuesOn; rw [dif_neg fun hm => h ⟨_, hm⟩ rfl]
theorem occupies_familyData_iff (c : FamilyState G Γ) {θ : GasSupport R n} :
    (G.familyData c).Occupies θ ↔ ∃ i : Γ, i.1.1 = θ := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn; simp [GasFamily.Occupies, familyData_of_forall_ne c (not_exists.mp hn)] at h
  · rintro ⟨i, rfl⟩; simp [GasFamily.Occupies, familyData_self]
theorem coresDisjoint_familyData (hΓ : G.IsPairwiseFarApart Γ) (hr : R.params.side ≤ 2 * R.range)
    (c : FamilyState G Γ) : (G.familyData c).CoresDisjoint := fun θ θ' h h' y hy hy' => by
  obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp h
  obtain ⟨j, rfl⟩ := (occupies_familyData_iff c).mp h'
  by_contra hne
  exact (hΓ i.1 i.2 j.1 j.2 (show i.1 ≠ j.1 from fun e => hne (congrArg Subtype.val e))).false_of_mem_cores hr hy hy'
theorem state_familyData (c : FamilyState G Γ) (i : Γ) (h : (G.familyData c).Occupies i.1.1) :
    (G.familyData c).state h = c i := by simp only [GasFamily.state, familyData_self]; rfl
theorem exists_occupied_familyData (c : FamilyState G Γ) (P : GasSupport R n → Prop) :
    (∃ θ, (G.familyData c).Occupies θ ∧ P θ) ↔ ∃ i : Γ, P i.1.1 := by
  refine ⟨?_, fun ⟨i, hi⟩ => ⟨_, (occupies_familyData_iff c).mpr ⟨i, rfl⟩, hi⟩⟩; rintro ⟨θ, h, hθ⟩
  obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp h; exact ⟨i, hθ⟩
theorem bases_familySetting {c : FamilyState G Γ} (hs : (G.familyData c).CoresDisjoint) :
    (G.familySetting c).bases = G.basesOfOffsets Γ fun i => (c i).2.2 := funext fun e => by
  show (match (G.familyData c).baseAt (cellBlock R.params.side n e) with
    | Sum.inr o => frameBlockSite R.params.side n (cellBlock R.params.side n e) o
    | Sum.inl _ => G.groundBases e) = _
  unfold GasGround.basesOfOffsets; by_cases h : ∃ i : Γ, cellBlock R.params.side n e ∈ i.1.1.core
  · have hi : (G.familyData c).Occupies h.choose.1.1 := (occupies_familyData_iff c).mpr ⟨h.choose, rfl⟩
    rw [dif_pos h, BoxAgreement.baseAt_eq_of_mem_core hs hi h.choose_spec, state_familyData]
  · have hnone : (G.familyData c).baseAt (cellBlock R.params.side n e) = Sum.inl () := by
      apply BoxAgreement.baseAt_eq_inl_of_forall_not_mem
      intro θ hθ; obtain ⟨i, rfl⟩ := (occupies_familyData_iff c).mp hθ
      exact fun hy => h ⟨i, hy⟩
    rw [dif_neg h, hnone]
theorem familyOf_valuesOn (τ : ∀ i : Γ, G.SpinState i.1) :
    G.familyOf (valuesOn Γ τ) = G.familyData fun i => (τ i).1 := funext fun θ => by
  unfold GasGround.familyOf GasGround.familyData
  if hθ : G.IsGasSupport θ then ?pos else simp only [dif_neg hθ]
  · simp only [dif_pos hθ]; unfold valuesOn
    split_ifs <;> rfl
theorem isAdmissible_valuesOn (τ : ∀ i : Γ, G.SpinState i.1) :
    G.pairConstraint.IsAdmissible (valuesOn Γ τ) ↔ G.IsPairwiseFarApart Γ := by
  constructor
  · intro ha i hi j hj hij; simpa [GasGround.pairConstraint, valuesOn, hi, hj] using ha i j hij
  · intro hΓ i j hij
    if hi : i ∈ Γ then ?pos else exact Or.inl (by simp [valuesOn, hi])
    · if hj : j ∈ Γ then exact Or.inr (Or.inr (hΓ i hi j hj hij)) else ?neg
      · exact Or.inr (Or.inl (by simp [valuesOn, hj]))
private theorem occupiedBiUnion {α : Type} [DecidableEq α] (c : FamilyState G Γ) (f : GasSupport R n → Finset α) :
    (Finset.univ.filter fun θ => (G.familyData c).Occupies θ).biUnion f = Γ.biUnion fun i => f i.1 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_occupied_familyData c (fun θ => x ∈ f θ)]
  exact ⟨fun ⟨i, hx⟩ => ⟨i.1, i.2, hx⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
theorem badBondsOf_valuesOn (τ : ∀ i : Γ, G.SpinState i.1) : G.badBondsOf (valuesOn Γ τ) = G.familyBadBonds Γ := by
  rw [GasGround.badBondsOf, familyOf_valuesOn, occupiedBiUnion, GasGround.familyBadBonds]
theorem gasIntegrand_valuesOn (hΓ : G.IsPairwiseFarApart Γ) (F : ClusterExpansionOfAStep.CaseFunctional R n)
    (τ : ∀ i : Γ, G.SpinState i.1) : G.gasIntegrand F (valuesOn Γ τ) =
      (G.familySetting fun i => (τ i).1).settingIntegral F (G.familyBadBonds Γ) := by
  unfold GasGround.gasIntegrand
  rw [if_pos ((isAdmissible_valuesOn (G := G) τ).mpr hΓ), badBondsOf_valuesOn, familyOf_valuesOn]; rfl
theorem sites_familyData (c : FamilyState G Γ) : (G.familyData c).sites = Γ.biUnion fun i => i.1.2 :=
  occupiedBiUnion c Prod.snd
theorem support_familySetting (c : FamilyState G Γ) : (G.familySetting c).support = G.familySites Γ := by
  show G.recordedSites ∪ (G.familyData c).sites = _; exact (sites_familyData c).symm ▸ (by rfl)
end SpinFamilies

namespace StepGas
def LogPartitionEqSumDensities : Prop :=
  AtSmallRateAndLargeCoupling fun T S => S.nextCoupling ≤ 1.01 * S.coupling → ∀ (n : ℕ) [NeZero n]
    (G : GasGround S n), G.IsCanonicalGround → (0 < G.xi ∅ ∧ Real.log (G.xi ∅) = ∑ Y : TorusSite n, G.blockDensity Y) ∧
      ∀ Y : TorusSite n, 0 ≤ G.blockDensity Y ∧ G.blockDensity Y ≤ Real.exp (-(6 * T.gasRate * S.coupling))

def SettingMassEqIntegral : Prop := AtSmallRateAndLargeCoupling fun T S =>
    ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ s : ChartSetting S n, s.IsAdmissible →
    Integrable (fun η => s.cutoffProduct η * Real.exp (-s.potential η)) ∧ 0 < ∫ η, s.cutoffProduct η *
    Real.exp (-s.potential η) ∧ settingMass s = ENNReal.ofReal (∫ η, s.cutoffProduct η * Real.exp (-s.potential η))

def HullStateIsHotCase : Prop := ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    ∀ S : StepSetup, S.OnParameters T y → S.IsWellPosed → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide S.params n →
    ∀ (V : TorusField n) (q : CoarseState S n), IsHullState S.params S.nextRange V q.1 →
    (∀ X ∈ chainComponents S.nextRange q.1, coarseFactor V q X ≠ 0) → (hotCaseGround S V q).IsCanonicalHot

def MarkedIntegralEqPartitionOfCouplingLe : Prop := AtSmallRateAndLargeCoupling fun T S => S.nextCoupling ≤
    1.01 * S.coupling → ∀ (n : ℕ) [NeZero n], T.n₀ ≤ n → ∀ V : TorusField n, IsCold (9 / 8 * T.threshold) V →
    (∀ A : Finset (TorusSite n), S.markedIntegral A V = S.functional (n * S.params.side)
    (trivialField (n * S.params.side)) * ((coldCaseGround S V).partitionFunction A).toReal) ∧
    ∀ Y : TorusSite n, (coldCaseGround S V).blockDensity Y = S.blockDensity n Y V

def ExpectationsCloseOfGroundsAgreeNear : Prop :=
  AtSmallRateAndLargeCoupling fun T S => S.nextCoupling ≤ 1.01 * S.coupling → ∀ (n n' : ℕ) [NeZero n] [NeZero n']
    (G : GasGround S n) (G' : GasGround S n') (Y : TorusSite n) (Y' : TorusSite n') (N : ℕ)
    (A : Finset (TorusSite n)) (A' : Finset (TorusSite n')),
    G.IsCanonicalGround → G'.IsCanonicalGround → 16 * S.frameReach ≤ N → GroundsAgreeNear G G' Y Y' N →
    BlockSetsAgreeNear A A' Y Y' N → MeasurableSet (G.NoSpinMeets Y) → MeasurableSet (G'.NoSpinMeets Y') →
    |(G.gibbsLaw A).real (G.NoSpinMeets Y) - (G'.gibbsLaw A').real (G'.NoSpinMeets Y')| ≤
      Real.exp (-(2 * T.gasRate * S.coupling) - T.rt * N / 2 ^ 8)

open ProbabilityTheory CoreColumns
def GasGround.influenceMatrix (G : GasGround R n) (c : ℝ) : G.GasSpin → G.GasSpin → ℝ :=
  spinInfluenceBound (nearGap R.range) R.params.rt (fun i => i.1.core) (G.spinActivity c)
def GasGround.coreWeightFrom (G : GasGround R n) (Y : TorusSite n) (i : G.GasSpin) : ℝ :=
  coreWeight (R.params.rt / 2 ^ 6) Y i.1.core
theorem GasSupport.Meets.mem_core {θ : GasSupport R n} {Y : TorusSite n} (h : θ.Meets Y) : Y ∈ θ.core := by
  rcases h with ⟨b, hb, rfl⟩ | ⟨z, hz, rfl⟩
  · exact GasSupport.parentBlock_mem_core (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  · exact GasSupport.parentBlock_mem_core (Finset.mem_union_right _ hz)
structure GasGround.HasSmallColumns (G : GasGround R n) (off : G.GasSpin → Prop) (c : ℝ)
    (h : G.pairConstraint.IsActivityBounded (G.referenceMeasureOff off) G.weight (G.spinActivity c)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure (G.gibbsLawOff off)
  isSpecification : G.pairConstraint.IsSpecification (G.gibbsLawOff off)
    (G.pairConstraint.singleSiteKernel (G.referenceMeasureOff off) h.measurable_weightDensity)
  meets_le : ∀ Y, (G.gibbsLawOff off).real (G.NoSpinMeets Y)ᶜ ≤ Real.exp (-(7 * c * R.coupling))
  columns : ∀ Y, G.pairConstraint.HasDobrushinColumns (G.referenceMeasureOff off)
    h.measurable_weightDensity (G.influenceMatrix c) (G.coreWeightFrom Y)

def GasSumNearBlockBound : Prop :=
  ∀ (R : StepSetup) (n : ℕ) [NeZero n] (G : GasGround R n) (c κ B : ℝ) (Y : TorusSite n)
    (I₀ : Finset G.GasSpin) (t : G.GasSpin → ℝ), R.params.Admissible → 0 < c → R.params.RangeFloor c →
    R.params.y₁ ≤ R.coupling → 0 < κ → 0 ≤ B → (∀ i ∈ I₀, t i ≤ B * (G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 *
      Real.exp (2 * R.params.rt * (i.1.coreDiam : ℝ))) * Real.exp (-(κ * (setGap {Y} i.1.core : ℝ)))) →
    ∑ i ∈ I₀, t i ≤ B * Real.exp (-(8 * c * R.coupling)) * (2 / (1 - Real.exp (-(κ / 4)))) ^ 4

theorem core_nonempty_of_gasSpin {S : StepSetup} {N : ℕ} [NeZero N] (G : GasGround S N) (i : G.GasSpin) :
    i.1.core.Nonempty := by
  obtain ⟨z, hz⟩ := i.2.isCluster.1; exact ⟨_, GasSupport.parentBlock_mem_core (θ := i.1) hz⟩
theorem exists_mem_supDist_eq_setGap {N : ℕ} [NeZero N] (x : TorusSite N) {X : Finset (TorusSite N)}
    (h : X.Nonempty) : ∃ y ∈ X, supDist x y = setGap {x} X := by
  simpa only [Finset.mem_singleton, exists_eq_left] using setGap_attained (Finset.singleton_nonempty x) h
theorem spinActivity_le_weight {S : StepSetup} {N : ℕ} [NeZero N] (G : GasGround S N)
    (c : ℝ) (hfit : S.params.Admissible) (i : G.GasSpin) : G.spinActivity c i ≤
    G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 * Real.exp (2 * S.params.rt * (i.1.coreDiam : ℝ)) := by
  have hrt := hfit.rt_pos
  have hw : 0 ≤ G.spinActivity c i := (Real.exp_pos _).le
  have hcard : (1 : ℝ) ≤ (i.1.core.card : ℝ) ^ 4 :=
    one_le_pow₀ (by exact_mod_cast (core_nonempty_of_gasSpin G i).card_pos)
  exact (le_mul_of_one_le_right hw hcard).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
theorem gasSumAtBlock_le (hC : ClusterSumBound) {S : StepSetup} {N : ℕ} [NeZero N] (G : GasGround S N)
    {c : ℝ} (I₀ : Finset G.GasSpin) (hfit : S.params.Admissible) (hc : 0 < c) (hfl : S.params.RangeFloor c)
    (hx : S.params.y₁ ≤ S.coupling) (y : TorusSite N) : ∑ i ∈ I₀.filter (fun i => y ∈ i.1.core), G.spinActivity c i *
    (i.1.core.card : ℝ) ^ 4 * Real.exp (2 * S.params.rt * (i.1.coreDiam : ℝ)) ≤ Real.exp (-(8 * c * S.coupling)) := by
  let J := I₀.filter (fun i => y ∈ i.1.core)
  have hsub : J.image Subtype.val ⊆ supportsAtBlock S.params.side (clusterRange S.coupling) y :=
    Finset.image_subset_iff.mpr fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2.isCluster, (Finset.mem_filter.mp hi).2⟩
  refine le_trans ?_ (hC S.params c hfit hc hfl S.coupling hx N y)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun θ _ _ => by
    unfold clusterWeight
    positivity)
  rw [Finset.sum_image (fun _ _ _ _ hh => Subtype.ext hh)]; rfl
theorem gasSumNearBlockBound_of_clusterSumBound (hC : ClusterSumBound) : GasSumNearBlockBound := by
  intro S N _ G c κ B x I₀ t hfit hc hfl hx hκ hB ht
  set u : G.GasSpin → ℝ := fun i =>
    G.spinActivity c i * (i.1.core.card : ℝ) ^ 4 * Real.exp (2 * S.params.rt * (i.1.coreDiam : ℝ)) with hu
  have hu0 (i) : 0 ≤ u i := by simp only [hu, GasGround.spinActivity, clusterWeight]; positivity
  let w (d : ℕ) := Real.exp (-(κ * d))
  have hsum := sum_gap_le I₀ (fun i : G.GasSpin => i.1.core) {x} u w (fun i => setGap {x} i.1.core)
    (Real.exp_pos _).le hu0 (fun _ => (Real.exp_pos _).le) (gasSumAtBlock_le hC G I₀ hfit hc hfl hx)
    (fun v => TorusSums.sum_exp_neg_supDist_le v hκ) (fun i => by
      obtain ⟨y, hy, e⟩ := exists_mem_supDist_eq_setGap x (core_nonempty_of_gasSpin G i)
      exact ⟨y, hy, x, Finset.mem_singleton_self _, (supDist_comm y x).trans e⟩)
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at hsum
  rw [mul_assoc B]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hB)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by rw [← mul_assoc]; exact ht i hi
end StepGas

namespace ClusterExpansionOfAStep
def GasColumnsSmall : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → ∀ off : G.GasSpin → Prop,
      ∃ h : G.pairConstraint.IsActivityBounded (G.referenceMeasureOff off) G.weight (G.spinActivity T.gasRate),
        G.HasSmallColumns off T.gasRate h

def PartitionRatioBounds : Prop := ∀ (R : StepSetup) (n : ℕ) [NeZero n] (G : GasGround R n) (c : ℝ),
    (∀ off : G.GasSpin → Prop,
      ∃ h : G.pairConstraint.IsActivityBounded (G.referenceMeasureOff off) G.weight (G.spinActivity c),
        G.HasSmallColumns off c h) →
    (∀ Y, MeasurableSet (G.NoSpinMeets Y)) ∧ (∀ A, 0 < G.xi A) ∧ G.xi Finset.univ = 1 ∧
    (∀ A Y, (G.gibbsLaw A).real (G.NoSpinMeets Y) = G.xi (insert Y A) / G.xi A) ∧
    ∀ A Y, 1 - Real.exp (-(7 * c * R.coupling)) ≤ G.xi (insert Y A) / G.xi A ∧ G.xi (insert Y A) / G.xi A ≤ 1

structure FamilyAdmission {R : StepSetup} {n : ℕ} [NeZero n] (G : GasGround R n) : Prop where
  admissible : R.params.Admissible
  range_ge : 2 ^ 40 * R.params.side ≤ R.range
  weight_empty : G.HasWeightAt GasFamily.empty 0
  of_weight : ∀ γ : GasFamily R n, ∀ η, G.HasWeightAt γ η → (G.settingOf γ).IsAdmissible
def FamilyAdmissionAtParameters : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → FamilyAdmission G

def GroundsShareInnerGas : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤
    1.01 * R.coupling → ∀ (n n' : ℕ) [NeZero n] [NeZero n'] (G : GasGround R n) (G' : GasGround R n')
    (Y : TorusSite n) (Y' : TorusSite n') (N : ℕ) (A : Finset (TorusSite n)) (A' : Finset (TorusSite n')),
    G.IsCanonicalGround → G'.IsCanonicalGround → 16 * R.frameReach ≤ N → GroundsAgreeNear G G' Y Y' N →
    BlockSetsAgreeNear A A' Y Y' N → Nonempty (SharedInnerGas G G' Y Y' N (N - 6 * R.frameReach) A A')

theorem measurePreserving_subtype_of_equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (f : α ≃ᵐ β) (hf : MeasurePreserving f μ ν) {P : α → Prop} {Q : β → Prop}
    (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {b | Q b}) (hPQ : ∀ a, P a ↔ Q (f a)) :
    ∃ g : {a // P a} ≃ᵐ {b // Q b}, (∀ a, (g a : β) = f a) ∧
      MeasurePreserving g (μ.comap Subtype.val) (ν.comap Subtype.val) := by
  let g : {a // P a} ≃ᵐ {b // Q b} :=
    { toEquiv := f.toEquiv.subtypeEquiv hPQ
      measurable_toFun := (f.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (f.symm.measurable.comp measurable_subtype_coe).subtype_mk }
  refine ⟨g, fun _ => rfl, g.measurable, ?_⟩; ext t ht
  have himg : (Subtype.val '' t : Set β) = f '' (Subtype.val '' (g ⁻¹' t)) := by
    rw [← Set.image_comp]; change _ = (Subtype.val ∘ g) '' (g ⁻¹' t)
    rw [Set.image_comp, Set.image_preimage_eq _ g.surjective]
  erw [Measure.map_apply g.measurable ht, comap_subtype_coe_apply hP,
    comap_subtype_coe_apply hQ, himg, ← hf.measure_preimage_equiv, f.preimage_image]
  rfl
theorem measurePreserving_withDensity_of_equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (g : α ≃ᵐ β) (hg : MeasurePreserving g μ ν) {a : α → ENNReal} {b : β → ENNReal} (hab : ∀ x, a x = b (g x)) :
    MeasurePreserving g (μ.withDensity a) (ν.withDensity b) := ⟨g.measurable, by
  ext t ht
  rw [Measure.map_apply g.measurable ht, withDensity_apply _ (g.measurable ht), withDensity_apply _ ht,
    ← hg.setLIntegral_comp_preimage_emb g.measurableEmbedding]
  exact setLIntegral_congr_fun (g.measurable ht) fun x _ => hab x⟩
theorem measurePreserving_withNone_of_equiv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (g : α ≃ᵐ β) (hg : MeasurePreserving g μ ν) :
    ∃ v : WithNone α ≃ᵐ WithNone β, v (Sum.inl ()) = Sum.inl () ∧ (∀ a, v (Sum.inr a) = Sum.inr (g a)) ∧
      MeasurePreserving v (withNoneMeasure μ) (withNoneMeasure ν) := by
  refine ⟨MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) g, rfl, fun _ => rfl, ?_⟩
  refine ⟨MeasurableEquiv.measurable _, ?_⟩; unfold withNoneMeasure
  rw [Measure.map_add _ _ (MeasurableEquiv.measurable _), Measure.map_map (MeasurableEquiv.measurable _) measurable_inl,
    Measure.map_map (MeasurableEquiv.measurable _) measurable_inr]
  have e1 : (MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) g : WithNone α → WithNone β) ∘ Sum.inl = Sum.inl := rfl
  have e2 : (MeasurableEquiv.sumCongr (MeasurableEquiv.refl Unit) g : WithNone α → WithNone β) ∘ Sum.inr =
      Sum.inr ∘ g := rfl
  rw [e1, e2, ← Measure.map_map measurable_inr g.measurable, hg.map_eq]

def GasDensityForgets : Prop := AtSmallRateAndLargeCoupling fun T R => R.nextCoupling ≤ 1.01 * R.coupling →
    ∀ (n n' : ℕ) [NeZero n] [NeZero n']
    (G : GasGround R n) (G' : GasGround R n') (Y : TorusSite n) (Y' : TorusSite n') (N : ℕ),
    G.IsCanonicalGround → G'.IsCanonicalGround → 16 * R.frameReach ≤ N → GroundsAgreeNear G G' Y Y' N →
    |G.blockDensity Y - G'.blockDensity Y'| ≤ Real.exp (-(T.gasRate * R.coupling) - T.rt * N / 2 ^ 8)

def GasConfigIsAdmissibleSetting : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround → ∀ σ : G.Config,
      G.pairConstraint.IsAdmissible σ → (G.settingOf (G.familyOf σ)).IsAdmissible

open BlockAverages SpinFamilies LumpContours ColdStepAtMirrorFrames
def CaseIntegrandMeasurable : Prop :=
  ∀ R : StepSetup, R.params.Admissible → R.HasExpansions → IsCutoff R.ballRadius R.barrierFn →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      (∀ (F : CaseFunctional R n), IsCaseFunctional F → ∀ (bad : Finset (TorusBond (n * R.params.side)))
        (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n),
        Measurable fun p : TorusField (n * R.params.side) × (G.state.unlabelled Yt → R.labels.Ω) =>
          G.caseIntegrand F bad Yt b p.1 p.2) ∧
      (∀ (F : CaseFunctional R n), IsCaseFunctional F → ∀ (bad free : Finset (TorusBond (n * R.params.side)))
        (Yt : Finset (TorusSite (n * R.params.side))) (b : BaseChoice R.params.side n)
        (ν : G.state.unlabelled Yt → R.labels.Ω),
        Measurable (G.restIntegrand F bad Yt b free ν)) ∧
      ∀ i : G.GasSpin, MeasurableSet {s : SupportState i.1 | G.IsAllowed i.1 s} ∧
        Measurable fun v : G.SpinState i => G.activity i.1 v.1

def GroundCasesAreFamilies : Prop := ∀ R : StepSetup, 64 * R.params.side ≤ R.range →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      (∀ Γ, G.IsPairwiseFarApart Γ → G.familyBadBonds Γ ⊆ markedBonds R G.cut) ∧
      (∀ Γ Γ', G.IsPairwiseFarApart Γ → G.IsPairwiseFarApart Γ' → G.familyBadBonds Γ = G.familyBadBonds Γ' →
        G.familySites Γ = G.familySites Γ' → Γ = Γ') ∧
      (∀ Γ A, G.IsPairwiseFarApart Γ →
        (G.CaseAvoids A (G.familyBadBonds Γ) (G.familySites Γ) ↔ ∀ i ∈ Γ, ¬ i.1.Touches A)) ∧
      ∀ (bad : Finset (TorusBond (n * R.params.side))) (Yt : Finset (TorusSite (n * R.params.side)))
        (b : BaseChoice R.params.side n) (W : TorusField (n * R.params.side)) (ν : G.state.unlabelled Yt → R.labels.Ω),
        bad ⊆ markedBonds R G.cut → IsHullState R.params R.range (G.state.fieldWithStoredLinks W) Yt →
        coarseStateOf R G.cut (G.state.fieldWithStoredLinks W) Yt (G.state.fillLabels Yt ν) bad b = G.state →
        ∃ Γ, G.IsPairwiseFarApart Γ ∧ bad = G.familyBadBonds Γ ∧ Yt = G.familySites Γ

def NonzeroCaseBasesAreGroundOffsets : Prop := ∀ R : StepSetup, R.params.Admissible → 64 * R.params.side ≤ R.range →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      ∀ (F : CaseFunctional R n) Γ, G.IsPairwiseFarApart Γ → ∀ (b : BaseChoice R.params.side n)
        (W : TorusField (n * R.params.side)) (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω),
        G.caseIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) b W ν ≠ 0 → ∃ o, b = G.basesOfOffsets Γ o

def FamilyCaseSumEqIntegral : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      64 * R.params.side ≤ R.range ∧
      ∀ (F : CaseFunctional R n), IsCaseFunctional F → Measurable (G.gasIntegrand F) → ∀ Γ, G.IsPairwiseFarApart Γ →
        ∑ b : BaseChoice R.params.side n, G.caseIntegral F (G.familyBadBonds Γ) (G.familySites Γ) b =
          ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
            ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
            ∫⁻ τ, G.gasIntegrand F (valuesOn Γ τ) ∂Measure.pi (fun i : Γ => G.spinStateMeasure i)

def FamilyInnerLintegral : Prop :=
  ∀ T : ParameterAssignment, T.Admissible → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      64 * R.params.side ≤ R.range ∧
      ∀ (F : CaseFunctional R n), IsCaseFunctional F → ∀ Γ, G.IsPairwiseFarApart Γ → ∀ (c : FamilyState G Γ)
        (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω),
        (∀ (i : Γ) (z : TorusSite (n * R.params.side)) (hz : z ∈ i.1.1.2) (hr : z ∈ G.state.unlabelled (G.familySites Γ)),
          ν ⟨z, hr⟩ = (c i).2.1 ⟨z, hz⟩) →
        ∫⁻ W, G.caseIntegrand F (G.familyBadBonds Γ) (G.familySites Γ) (G.familySetting c).bases
            (G.insertLinks Γ (fun i => (c i).1) W) ν ∂fieldHaar (n * R.params.side) =
          ENNReal.ofReal (R.functional (n * R.params.side) (trivialField (n * R.params.side))) *
            ENNReal.ofReal (∏ X ∈ chainComponents R.nextRange G.state.1, coarseFactor G.coarse G.state X) *
            (G.familyActivity c * (G.familySetting c).settingIntegral F (G.familyBadBonds Γ))

def FamilyRecoversState : Prop := ∀ R : StepSetup, 64 * R.params.side ≤ R.range →
    ∀ (n : ℕ) [NeZero n] (G : GasGround R n), G.IsCanonicalGround →
      ∀ Γ, G.IsPairwiseFarApart Γ → ∀ (c : FamilyState G Γ) η (ν : G.state.unlabelled (G.familySites Γ) → R.labels.Ω),
          coarseStateOf R G.cut ((G.familySetting c).field η) (G.familySites Γ)
            (G.state.fillLabels (G.familySites Γ) ν) (G.familyBadBonds Γ) (G.familySetting c).bases = G.state

def _root_.YangMills.Construction.StepGas.GasGround.familyCore (G : GasGround R n) (γ : GasFamily R n) :
    SettingCore R n := ⟨G.cut, G.recordedBad ∪ (Finset.univ.filter fun θ => γ.Occupies θ).biUnion Prod.fst⟩
end ClusterExpansionOfAStep

open ClusterExpansionOfAStep
theorem ImageDensities.wellPosed_of_floor {T : ParameterAssignment} (hT : T.Admissible) {y : ℝ} (hy₀ : T.floorMin ≤ y)
    (hy₁ : 1 ≤ y) {R : StepSetup} (hon : R.OnParameters T y) (hmoved : |R.nextCoupling - R.coupling| ≤ 2 * T.B)
    (hArr : R.IsSymmetricWeight)
    (hF : T.FloorConditions (2 ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17) 1 R.coupling) : R.IsWellPosed := by
  have hxpos : 0 < R.coupling := lt_of_lt_of_le one_pos (hy₁.trans hon.le_coupling)
  obtain ⟨_, hstable⟩ := hF.stable_nearby
  obtain ⟨_, _, hr1, -⟩ := hstable _ hmoved
  have hr : (2 : ℝ) ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17 ≤ clusterRange R.coupling := hF.range_ge
  have hr' : 2 ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17 ≤ clusterRange R.coupling := by exact_mod_cast hr
  refine ⟨hon.isStep.1, hon.params_admissible hT hy₀, hon.cutoff_at_ball hT, hr1, ?_, ?_, ?_, hxpos, hArr⟩
  all_goals
    simp only [StepSetup.range, StepSetup.nextRange, hon.side_eq, hon.n₀_eq]; omega
def StepGas.GasGround.totalDensity (G : GasGround R n) (lam : ℝ) (Y : TorusSite n) : ℝ :=
  G.groundSetting.blockActivity lam Y + G.blockDensity Y
variable (R)
def ImageDensities.groundDensity (G : GasGround R n) (lam : ℝ) (Y : TorusSite n) : ℝ := G.totalDensity lam Y +
      R.nextCoupling * levelShare R.params.coupling R.params.side (R.depth + 1) G.region Y G.coarse -
    (coldCaseGround R (trivialField n)).totalDensity lam Y
def StepSettings.StepSetup.stateDensity (lam : ℝ) (m : ℕ) (Y : TorusSite m) (V : TorusField m)
    (Y' : Finset (TorusSite m)) (ω : Y' → CoarseLabel R.labels.Ω R.params.side) : ℝ :=
  if h : m = 0 then 0 else
    haveI : NeZero m := ⟨h⟩
    ImageDensities.groundDensity R (hotCaseGround R V ⟨Y', ω⟩) lam Y
def ImageDensities.ImageHasHullExpansion : Prop :=
  ∃ rt₀ : ChainParameters → ℝ, (∀ c, 0 < rt₀ c) ∧ ∀ T : ParameterAssignment, T.Admissible → T.ColdStepHolds →
    T.rt ≤ rt₀ T.toChainParameters → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ∀ R : StepSetup, R.OnParameters T y →
      R.IsWellPosed → R.nextCoupling = R.shiftedCoupling T.lam → |R.nextCoupling - R.coupling| ≤ 2 * R.params.B →
        ∀ h : CoarseLabelFacts R,
          HullExpansionDisplay R.params (R.depth + 1) R.nextCoupling (kernelImage R.params R.coupling R.functional)
            (R.renormalizedDensity T.lam) (coarseLabelSpace R h) (coarseWeightExpansion R) (coarseFactorExpansion R)
            (R.stateDensity T.lam)

namespace ClusterExpansionOfAStep
theorem ComponentPrice.stateDensity_eq {R : StepSetup} {n : ℕ} [NeZero n] (lam : ℝ)
    (z : TorusSite n) (V : TorusField n) (Y : Finset (TorusSite n)) (ω : Y → CoarseLabel R.labels.Ω R.params.side) :
    R.stateDensity lam n z V Y ω = ImageDensities.groundDensity R (hotCaseGround R V ⟨Y, ω⟩) lam z :=
  dif_neg (NeZero.ne n)
def componentPenalty (R : StepSetup) (cE : ℝ) {n : ℕ} [NeZero n] (V : TorusField n) (P : Finset (Finset (TorusSite n)))
    (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) : ℝ :=
  -R.coupling * (6 * R.params.κ * R.params.threshold ^ 2 *
        ((open Classical in (torusHotLumps R.params V).filter (· ⊆ P.biUnion id)).card : ℝ) +
      R.params.κ / 4 * R.params.threshold ^ 2 *
        (hotLumpsInAttached R.params R.range W bad Yt (hotCoreSites R V) (P.biUnion id) : ℝ) +
      cE * (badBlocksInAttached R.params R.range bad Yt (hotCoreSites R V) (P.biUnion id) : ℝ) +
      R.params.κ₁ * R.params.threshold ^ 2 *
        (lengthInAttached R.params R.range W bad Yt (hotCoreSites R V) (P.biUnion id) : ℝ))
def componentExponent (R : StepSetup) (cE CE : ℝ) {n : ℕ} [NeZero n] (V : TorusField n) (P : Finset
    (Finset (TorusSite n))) (W : TorusField (n * R.params.side)) (bad : Finset (TorusBond (n * R.params.side)))
    (Yt : Finset (TorusSite (n * R.params.side))) : ℝ := componentPenalty R cE V P W bad Yt +
    CE * (R.range : ℝ) ^ 8 * Real.log R.coupling * ((nearSites R.nextRange (P.biUnion id)).card : ℝ)

def ImageStateDensityMeasurable : Prop := AtSmallRateAndLargeCoupling fun T R => R.IsWellPosed →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ (n : ℕ) [NeZero n], IsBlockTorusSide R.params n → ∀ (Y : Finset (TorusSite n)) (y' : TorusSite n),
      open Classical in
      Measurable fun q : TorusField n × (Y → CoarseLabel R.labels.Ω R.params.side) =>
        if IsHullState R.params R.nextRange q.1 Y ∧ ∀ X ∈ chainComponents R.nextRange Y, coarseFactorExpansion R n q.1 Y q.2 X ≠ 0
        then R.stateDensity T.lam n y' q.1 Y q.2 else 0

def ImageHasHullExpansionRegularity : Prop := AtSmallRateAndLargeCoupling fun T R => R.IsWellPosed →
    R.nextCoupling ≤ 1.01 * R.coupling → ∀ h : CoarseLabelFacts R,
      HullExpansionRegularity R.params R.nextCoupling (coarseLabelSpace R h) (coarseWeightExpansion R) (coarseFactorExpansion R)
        (R.stateDensity T.lam)

def ImageHasHullExpansionPrice : Prop := AtSmallRateAndLargeCoupling fun T R => R.IsWellPosed →
    R.nextCoupling = R.shiftedCoupling T.lam → |R.nextCoupling - R.coupling| ≤ 2 * R.params.B →
    ∀ h : CoarseLabelFacts R,
      HullExpansionPrice R.params R.nextCoupling (coarseLabelSpace R h) (coarseFactorExpansion R) (R.stateDensity T.lam)

theorem imageHasHullExpansionRegularity_holds (hS : StepSettings.coarseWeightSmoothStatement)
    (hIS : StepGas.CoarseWeightExpansionMeasurable) (hIF : StepGas.CoarseFactorExpansionMeasurable)
    (hID : ImageStateDensityMeasurable) : ImageHasHullExpansionRegularity := by
  refine AtSmallStepRate.mono hID ?_; rintro T hT ⟨y₃, h₃⟩
  obtain ⟨y₁, h₁⟩ := hIS T hT; obtain ⟨y₂, h₂⟩ := hIF T hT
  refine ⟨max (max y₁ y₂) (max y₃ 1), fun y hy R htab hwell hnext h => ?_⟩
  obtain ⟨⟨hy₁, hy₂⟩, hy₃, hy₆⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  have hyx := htab.le_coupling; have hxx := htab.isStep.2.1
  have hder : R.params.derivBound = T.derivBound := by rw [htab.params_eq]; rfl
  have hax : 1 ≤ R.params.coupling * R.coupling := htab.coupling_eq.symm ▸ (by nlinarith [hT.a_ge])
  have hx'pos : 0 < R.nextCoupling := by linarith [hwell.coupling_pos]
  refine ⟨fun n _ hb Y => ⟨h₁ y hy₁ R htab hwell n hb Y, h₂ y hy₂ R htab hwell n hb Y, fun y' =>
    h₃ y hy₃ R htab hwell hnext n hb Y y'⟩, ?_⟩
  intro n _ hb W Y ω hh hpos k c X hfar
  exact hS R hwell hax (by rw [htab.coupling_eq, hder]; exact hT.Cder_ge) hx'pos hxx n hb W Y ω hh hpos k c X hfar
end ClusterExpansionOfAStep
end YangMills.Construction

namespace YangMills.Construction.StepReturn
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames YangMills.Construction.StepSettings YangMills.Construction.RenormalizationStepParameters YangMills.Construction.TorusLumps YangMills.Construction.ClusterExpansionOfAStep YangMills.Construction.CouplingUniqueness YangMills.Construction.ImageColdExpansion YangMills.Construction.ImageDensities YangMills.Construction.StepFloors
theorem expansionReturnsAtAdmissibleParameters_of_parts (hS : CoarseStatesFormHullExpansion)
    (hC : ImageHasColdExpansion) (hOne : ColdExpansionCouplingUnique) (hLab : CoarseLabelsStandard)
    (hImg : KernelImageIsDensity) (hD : ImageHasHullExpansion) (hReg : ImageHasHullExpansionRegularity)
    (hP : ImageHasHullExpansionPrice) : ExpansionHoldsAtAdmissibleParameters := by
  obtain ⟨⟨rt₀, hrt₀, hC⟩, ⟨rt₁, hrt₁, hP⟩, ⟨rt₂, hrt₂, hD⟩⟩ := hC, AtSmallStepRate.and hP hReg, hD
  refine ⟨fun _ => 0, fun c => min (min (rt₀ c) (rt₁ c)) (rt₂ c), fun _ _ => 1, fun _ _ _ => 0, fun _ _ _ => 0,
    fun c => lt_min (lt_min (hrt₀ c) (hrt₁ c)) (hrt₂ c), fun _ _ => one_pos, ?_⟩
  intro T hT _ hrt hσ1 _ _ hCold
  obtain ⟨yC, hyC⟩ := hC T hT hCold ((hrt.trans (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨yD, hyD⟩ := hD T hT hCold (hrt.trans (min_le_right _ _))
  obtain ⟨⟨yP, hyP⟩, yR, hyR⟩ := hP T hT ((hrt.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hCpos : (0 : ℝ) < 2 ^ 40 * T.side + 4 * T.n₀ + 2 ^ 17 := by positivity
  obtain ⟨yF, hyF⟩ := StepFloors.eventuallyAbove T hT _ 1 hCpos one_pos
  refine ⟨max (max (max yC yD) (max yR yP)) (max yF T.floorMin), fun y hy t x D hx hrow => ?_⟩
  obtain ⟨⟨hThresholdLeftLeft, hThresholdLeftRight⟩, ⟨h5, h6⟩⟩ := (max_le_iff.mp hy).imp max_le_iff.mp max_le_iff.mp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := max_le_iff.mp hThresholdLeftLeft, max_le_iff.mp hThresholdLeftRight
  have hfit : (T.stepParameters y).Admissible := hT.fits y h6
  have hxpos : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le one_pos hfit.y₁_ge) hx
  have hF := hyF x (h5.trans hx); have hrow' := hrow
  obtain ⟨hA, f, hc, Λ, Dq, Φ, φ, hh⟩ := hrow
  let R₀ : StepSetup := ⟨T.stepParameters y, t, x, x, D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩
  have hstep₀ : R₀.OnParameters T y := ⟨rfl, rfl, rfl, hx, ⟨⟨hc, hh⟩, by
    show x ≤ 1.01 * x
    exact le_mul_of_one_le_left hxpos.le (by norm_num), by
    show clusterRange x ≤ clusterRange x + 1
    exact Nat.le_succ _⟩⟩
  obtain ⟨hcold, hmove⟩ := hyC y h1 R₀ hstep₀ hA
  let R : StepSetup := ⟨T.stepParameters y, t, x, R₀.shiftedCoupling T.lam, D, f, Λ, Dq, Φ, φ, T.ρA, T.cutoff⟩
  have hB : |R₀.shiftedCoupling T.lam - x| ≤ 2 * T.B := hmove
  obtain ⟨hx1, hx2, hr1, _⟩ := hF.stable_nearby.2 _ hB
  have hstep : R.OnParameters T y := ⟨rfl, rfl, rfl, hx, ⟨⟨hc, hh⟩, hx1, hr1⟩⟩
  have hforms := ImageDensities.wellPosed_of_floor hT h6 hfit.y₁_ge hstep hB hA hF
  have hL2 : 2 ≤ R.params.side := by
    have := hfit.L_ge
    show 2 ≤ (T.stepParameters y).side; omega
  have hlab := hLab R hL2
  have hframes : R.ColdChainFits := ⟨T.δ₁, T.lam, T.σA, T.cg, T.N, hT.chain, hT.σ_le, hσ1⟩
  have hst := hS R hforms hframes hlab; have hdi := hyD y h2 R hstep hforms rfl hmove hlab
  have hre := hyR y h3 R hstep hforms hx2 hlab
  have hpr := hyP y h4 R hstep hforms rfl hmove hlab
  refine ⟨R₀.shiftedCoupling T.lam, ⟨⟨?_, R₀.renormalizedDensity T.lam, hcold, coarseLabelSpace R hlab, coarseWeightExpansion R,
    coarseFactorExpansion R, R.stateDensity T.lam, hullExpansion_of_parts hst hdi hre hpr⟩, hmove⟩, fun x'' f'' h'' => ?_⟩
  · intro n _ hn
    obtain ⟨_, hm, hnn, hg, hi⟩ := hImg (T.stepParameters y) hfit t x D hxpos hforms.range_ge_base hrow' n hn
    exact ⟨hm, hnn, hg, hi⟩
  · exact hOne T hT y h6 t _ _ _ _ _ h'' hcold
end YangMills.Construction.StepReturn
end
