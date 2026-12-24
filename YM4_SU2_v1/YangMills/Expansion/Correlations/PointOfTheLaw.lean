import YangMills.Response.Bounds.CumulantOfMomentsUnderAShiftProof
import YangMills.Response.Observables.TorusBoundOfTheFlow
import YangMills.Expansion.FreeEnergy.NoisesOfTheChain
import YangMills.Response.Observables.LawOfTheDrawsBelow
namespace YangMills.Construction.MomentLaw
open TestFunctions LevelTestFunctions
noncomputable def supDist (x y : EuclideanFourSpace) : ℝ := ⨆ a : Fin 4, |x a - y a|
structure IsSupTestFamily {k : ℕ} (R d : ℝ) (φ : Fin k → EuclideanFourSpace → ℝ) : Prop where
  abs_le_one : ∀ i x, |φ i x| ≤ 1
  lipschitz : ∀ i x y, |φ i x - φ i y| ≤ supDist x y
  hasCompactSupport : ∀ i, HasCompactSupport (φ i)
  abs_coord_le : ∀ i, ∀ x ∈ tsupport (φ i), ∀ a, |x a| ≤ R
  le_supDist : ∀ i j, i ≠ j → ∀ x ∈ tsupport (φ i), ∀ y ∈ tsupport (φ j), d ≤ supDist x y
variable {k : ℕ}
structure _root_.YangMills.Construction.LevelTestFunctions.LevelData.SupAdmissible
    (P : LevelData k) (L : ℕ) (R d : ℝ) : Prop where
  isSupTestFamily : IsSupTestFamily R d P.fn
  scaleLevel_le : P.scaleLevel ≤ P.windowLevel
  support_small : 2 * R * (L : ℝ) ^ P.scaleLevel ≤ (P.period L : ℝ) / 4 * (L : ℝ) ^ P.windowLevel
  centered : P.center = 0
  radius_nonneg : 0 ≤ R
end YangMills.Construction.MomentLaw
noncomputable section
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps RenormalizationStepParameters StepSettings StepReturn WeightedResponses LevelTestFunctions TestFunctions
variable {k : ℕ}
instance (P : LevelData k) (L : ℕ) [NeZero L] : NeZero (P.period L) :=
  ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))⟩
structure MomentParameters where
  table : ParameterAssignment
  response : ResponseParameters
  floor : ℝ
  g : ℝ
  k : ℕ
  [k_ne : NeZero k]
  R : ℝ
  d : ℝ
attribute [instance] MomentParameters.k_ne
abbrev MomentParameters.stepParams (Λ : MomentParameters) : TorusLumps.StepParameters := Λ.table.stepParameters Λ.floor
/-- The scale of the supports, capped at one to control the exponential tail. -/
def MomentParameters.separationRate (Λ : MomentParameters) : ℝ := min (Λ.d / (2 * Λ.stepParams.side)) 1

structure MomentPoint (Λ : MomentParameters) where
  data : LevelData Λ.k
  β : ℝ
  tower : StageTower Λ.stepParams
  resp : ∀ t, ResponseSetup (tower.stage t).toStepSetup
  supAdmissible : data.SupAdmissible Λ.stepParams.side Λ.R Λ.d
  side_le : Λ.stepParams.side * Λ.stepParams.n₀ ≤ data.period Λ.stepParams.side
  flowBounds : IsBoundedFlow Λ.stepParams (couplingWindowTop Λ.stepParams Λ.g) β data.windowLevel
  wellPosed : ∀ j ≤ data.windowLevel, (tower.stage j).toStepSetup.IsWellPosed
  coeff_bound : ∀ t ≤ data.windowLevel, |(resp t).coeff - 1| ≤
    Λ.floor * ResponseInTheExpansion.couplingsAlongFlow Λ.stepParams β t ^ (-(1 / 2) : ℝ)
  controlled : (⟨Λ.response, resp⟩ : FreeEnergies.ScoredStageTower tower).ControlledFlow β data.windowLevel
  image : FreeEnergies.IsImageTower Λ.table Λ.floor tower β data.windowLevel
  cold_zero : ∀ (n : ℕ) [NeZero n] (y : TorusSite n) (W : TorusField n) (h : PlaquetteWeight n)
    (h' : PlaquetteWeight (fineSide Λ.stepParams.side (tower.stage 0).depth n)), HEq h h' →
      (resp 0).cold n y W h' = siteResponse y W h
def ForAllParameters (Q : MomentParameters → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ Tb : ParameterAssignment, Tb.coupling = a → Tb.side = L → Tb.Admissible → Tb.ColdStepHolds →
      Tb.HoldsFrom SelectedColdRegimeAt →
      Tb.rt ≤ rt₀ Tb.toChainParameters → C₀ ≤ Tb.derivBound → ∀ Kr : ResponseParameters,
      (∀ y : ℝ, Kr.Admissible (Tb.stepParameters y)) →
      ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ExpansionReturnsAt (Tb.stepParameters y) →
        (∀ β : ℝ, y ≤ β → HasExpansion (Tb.stepParameters y) 0 β (wilsonWeight β)) →
        ∀ g : ℝ, 0 < g → y ≤ (g ^ 2)⁻¹ → ∀ (k : ℕ) [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d →
          Q ⟨Tb, Kr, y, g, k, R, d⟩
def ForAllPoints (Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop) : Prop :=
  ForAllParameters fun Λ => ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S
def scoredTower {Λ : MomentParameters} (S : MomentPoint Λ) : FreeEnergies.ScoredStageTower S.tower :=
  ⟨Λ.response, S.resp⟩
def barycentreFunction {Λ : MomentParameters} (S : MomentPoint Λ) (i : Fin Λ.k) : FreeEnergies.FinePlaquetteFunction := fun b =>
  S.data.fn i (WithLp.toLp 2 fun a => (Λ.stepParams.side : ℝ) ^ S.data.windowLevel /
    (Λ.stepParams.side : ℝ) ^ S.data.scaleLevel * LevelTestFunctions.circleRep (S.data.period Λ.stepParams.side)
      (b a / (Λ.stepParams.side : ℝ) ^ S.data.windowLevel - S.data.center a))
namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
theorem storedStageOnFlow {j : ℕ} (hj : j ≤ S.data.windowLevel) :
    ResponseInTheExpansion.StageOnFlow Λ.table Λ.response Λ.floor S.β j ⟨S.tower.stage j, S.resp j⟩ :=
  S.controlled.stageOnFlow j hj
theorem startsAtWilson : ResponseInTheExpansion.StageTower.StartsAtWilson S.tower S.β := S.controlled.startsAtWilson
theorem isCutoff : ColdStepAtMirrorFrames.IsCutoff (Λ.stepParams.threshold / 64) S.tower.base.barrierFn :=
  S.controlled.isCutoff_bottom
theorem marksMeasurable : S.tower.MarksMeasurable := S.controlled.marksMeasurable
theorem stage_depth (t : ℕ) : (S.tower.stage t).depth = t := S.tower.stage_depth_of_zero S.startsAtWilson.depth_eq t
theorem stage_anchorRadius (t : ℕ) : (S.tower.stage t).anchorRadius = Λ.table.ρA :=
  (S.tower.stage_anchorRadius_eq_base t).trans (S.storedStageOnFlow (Nat.zero_le _)).onFamily.onFamily.anchorRadius_eq
theorem towerAtCutoffOfPoint {t : ℕ} (ht : t ≤ S.data.windowLevel) :
    ResponseInTheExpansion.IsTowerAtParameters Λ.table Λ.floor S.tower S.β t := S.controlled.towerAtCutoff ht
def coupling (u : ℕ) : ℝ := (couplingFlow Λ.stepParams S.β u).1
def scaleCoupling : ℝ := S.coupling S.data.scaleLevel
def range : ℕ := clusterRange S.scaleCoupling

/-- Allow four sites for the two buffers and one for rounding the two source positions. -/
def supportGap (u : ℕ) : ℝ := Λ.separationRate * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u) - 5

/-- The cluster range grows by at most one per level going backwards.
Budget for all the steps back from the scale before stopping the comparison. -/
def separatedBelow (t : ℕ) : Prop :=
  ∀ u < t, 2 ^ 10 * ((S.range : ℝ) + ((S.data.scaleLevel - u : ℕ) : ℝ)) + 9 ≤ S.supportGap u

section
open scoped Classical
def lastSeparated : ℕ := Nat.findGreatest S.separatedBelow S.data.scaleLevel

theorem lastSeparated_le_scaleLevel : S.lastSeparated ≤ S.data.scaleLevel := Nat.findGreatest_le _
theorem separatedBelow_lastSeparated : S.separatedBelow S.lastSeparated :=
  Nat.findGreatest_spec (P := S.separatedBelow) (m := 0) (Nat.zero_le _) fun u hu => absurd hu (Nat.not_lt_zero u)
theorem not_separatedBelow_succ (ht : S.lastSeparated < S.data.scaleLevel) :
    ¬ S.separatedBelow (S.lastSeparated + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) ht
end

abbrev levelSide (u : ℕ) : ℕ := S.data.sideAt Λ.stepParams.side u
theorem fineSide_period {u d : ℕ} (h : u + d = S.data.windowLevel) :
    fineSide Λ.stepParams.side d (S.data.period Λ.stepParams.side) = S.levelSide u := by
  rw [fineSide_eq, levelSide, LevelData.sideAt, ← h, Nat.add_sub_cancel_left]
theorem n₀_le_period : Λ.stepParams.n₀ ≤ S.data.period Λ.stepParams.side :=
  (Nat.le_mul_of_pos_left _ (NeZero.pos Λ.stepParams.side)).trans S.side_le
theorem period_le_levelSide (u : ℕ) : S.data.period Λ.stepParams.side ≤ S.levelSide u :=
  Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos _) _)
theorem n₀_le_levelSide (u : ℕ) : Λ.stepParams.n₀ ≤ S.levelSide u := S.n₀_le_period.trans (S.period_le_levelSide u)
theorem blockSide_of_lt {u : ℕ} (hu : u < S.data.windowLevel) : IsBlockTorusSide Λ.stepParams (S.levelSide u) :=
  ⟨Dvd.dvd.mul_left (dvd_pow_self _ (Nat.sub_pos_of_lt hu).ne') _, S.side_le.trans (S.period_le_levelSide u)⟩
def rangeSq : ℕ := S.range ^ 2
def logIndex : ℕ := ⌈4 * Real.log S.scaleCoupling⌉₊
def coeff (j : ℕ) : ℝ := (S.resp j).coeff
def weight (i : Fin Λ.k) (m : ℕ) : PlaquetteWeight m := S.data.testWeight Λ.stepParams.side i m
def law (u n : ℕ) [NeZero n] : Measure (MarkedSample Λ.stepParams u n) := markedSampleLaw S.tower S.β u n
def supportAt (u n : ℕ) [NeZero n] (i : Fin Λ.k) : Finset (TorusSite n) :=
  ResponseInTheExpansion.weightSupportSites Λ.stepParams.side u n (S.weight i (fineSide Λ.stepParams.side u n))
def supportTotal (u n : ℕ) [NeZero n] (i : Fin Λ.k) (q : StageState S.tower u n) : ℝ :=
  ResponseInTheExpansion.supportResponseTotal (S.resp u) (S.weight i _) q.1 q.2.1 q.2.2
def state (u n : ℕ) [NeZero n] (w : MarkedSample Λ.stepParams u n) : StageState S.tower u n := stageState S.tower u n w
def meanScore (u n : ℕ) [NeZero n] (i : Fin Λ.k) (q : StageState S.tower u n) : ℝ :=
  ResponseInTheExpansion.meanSiteScore (S.resp u).score (S.supportAt u n i) q.2.1 q.2.2
/-- Use the centering of the conditional product itself. The final cumulant is invariant under these shifts. -/
def kappa (u n : ℕ) [NeZero n] (i : Fin Λ.k) : ℝ :=
  FreeEnergies.centering (scoredTower S) (barycentreFunction S i) u n
/-- The test functions are centered at the origin at every stage. -/
def originSite (_point : MomentPoint Λ) (_u n : ℕ) : TorusSite n := 0
/-- Allow one lattice unit for the test plaquette within its cell. -/
def radius : ℕ := ⌈1 + |Λ.R| * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - S.lastSeparated)⌉₊
end MomentPoint
end YangMills.Construction.MomentLaw
end
noncomputable section
namespace YangMills.Construction.MomentLaw
open MeasureTheory Filter
section
open TorusFields WeightedResponses ChainNoise LevelTestFunctions ResponseInTheExpansion
namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
theorem lastSeparated_le : S.lastSeparated ≤ S.data.windowLevel := by
  exact S.lastSeparated_le_scaleLevel.trans S.supAdmissible.scaleLevel_le
/-- The marked law at each stage of the comparison window. -/
abbrev Draw (u : ℕ) := MarkedSample Λ.stepParams u (S.levelSide u)
abbrev stageLaw (u : ℕ) := S.law u (S.levelSide u)
abbrev atStage (u : ℕ) := S.state u (S.levelSide u)

theorem blockSide_period (hn : 3 ≤ Λ.stepParams.n₀) :
    TorusLumps.IsBlockTorusSide Λ.stepParams (S.data.period Λ.stepParams.side) := by
  refine ⟨?_, S.side_le⟩; have hL : 0 < Λ.stepParams.side := Nat.pos_of_ne_zero (NeZero.ne _)
  suffices hm : S.data.sideExponent ≠ 0 from Dvd.dvd.mul_left (dvd_pow_self _ hm) 2
  intro h; have hs := S.side_le; simp [LevelData.period, h] at hs
  have : 1 * 3 ≤ Λ.stepParams.side * Λ.stepParams.n₀ := Nat.mul_le_mul hL hn; omega

theorem blockSide_mul_pow (hn : 3 ≤ Λ.stepParams.n₀) (d : ℕ) : TorusLumps.IsBlockTorusSide Λ.stepParams
    (S.data.period Λ.stepParams.side * Λ.stepParams.side ^ d) := ⟨(S.blockSide_period hn).1.mul_right _,
    S.side_le.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne _)) _))⟩

end MomentPoint
abbrev SampleObservable (Λ : MomentParameters) : Type 1 := (S : MomentPoint Λ) → S.Draw S.lastSeparated → ℝ
end

open TorusFields TorusLumps StepSettings WeightedResponses ResponseInTheExpansion BlockAverages HullTrees
variable {Λ : MomentParameters}
def bottomProduct (c : Fin Λ.k → ℝ) (B : Finset (Fin Λ.k)) : SampleObservable Λ := fun S w =>
  ∏ i ∈ B, (curvatureObservable (S.weight i _) (bottomField Λ.stepParams S.lastSeparated (S.levelSide S.lastSeparated) w) - c i)
def responseProduct (B : Finset (Fin Λ.k)) : SampleObservable Λ := fun S w =>
  ∏ i ∈ B, S.supportTotal S.lastSeparated (S.levelSide S.lastSeparated) i (S.atStage S.lastSeparated w)
namespace MomentPoint
variable (S : MomentPoint Λ)
def kappaAtLast (i : Fin Λ.k) : ℝ := S.kappa S.lastSeparated (S.levelSide S.lastSeparated) i
end MomentPoint
end YangMills.Construction.MomentLaw
end
