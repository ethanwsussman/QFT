import YangMills.Response.SumOverTheLevelsOfTheFlow
import YangMills.Response.Observables.ResponseAlongTheFlow
open scoped Classical
namespace YangMills.Construction.HullTrees
open MeasureTheory TorusFields TorusLumps StepSettings WeightedResponses
noncomputable section
open RenormalizationStepParameters StepReturn ColdStepAtMirrorFrames FreeEnergies
def unitDecayRate (Tb : ParameterAssignment) : ℝ := (1 / 4) * min (Tb.κ * Tb.threshold ^ 2) Tb.cE
def separatedUnitRate (Tb : ParameterAssignment) : ℝ := unitDecayRate Tb / (2 ^ 13 * (Tb.side : ℝ) ^ 4)
def hullDecayRate (Tb : ParameterAssignment) : ℝ := min (separatedUnitRate Tb / 10 ^ 4) (Real.log Tb.side / (4 * Tb.B))
theorem unitDecayRate_pos {Tb : ParameterAssignment} (h : Tb.Admissible) : 0 < unitDecayRate Tb :=
  mul_pos (by norm_num) (lt_min (mul_pos h.κ_pos (pow_pos h.σ_pos 2)) h.cE_pos)
theorem separatedUnitRate_pos {Tb : ParameterAssignment} (h : Tb.Admissible) : 0 < separatedUnitRate Tb := by
  have hside : 0 < Tb.side := by have := h.L_ge; omega
  exact div_pos (unitDecayRate_pos h) (by positivity)
theorem hullDecayRate_pos_of_admissible {Tb : ParameterAssignment} (h : Tb.Admissible) : 0 < hullDecayRate Tb := by
  have hL : (1 : ℝ) < Tb.side := by exact_mod_cast (lt_of_lt_of_le (by norm_num) h.L_ge : 1 < Tb.side)
  have hB : 0 < Tb.B := zero_lt_one.trans_le h.B_ge
  exact lt_min (div_pos (separatedUnitRate_pos h) (by norm_num)) (div_pos (Real.log_pos hL) (by positivity))
def treeBranching (L : ℕ) : ℕ := L / 100
def EventuallyInParameters (P : ParameterAssignment → ResponseParameters → ℝ → Prop) : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (rt₀ : ChainParameters → ℝ) (C₀ : ℝ), (∀ c, 0 < rt₀ c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L →
    ∀ Tb : ParameterAssignment, Tb.coupling = a → Tb.side = L → Tb.Admissible → Tb.ColdStepHolds →
      Tb.HoldsFrom SelectedColdRegimeAt → Tb.rt ≤ rt₀ Tb.toChainParameters →
      C₀ ≤ Tb.derivBound → ∃ M : ℝ, ∀ Kr : ResponseParameters, M ≤ Kr.Kc → Kr.η₃ = Tb.η₃ → Kr.N₀ = Tb.N 0 →
        (∀ y : ℝ, Kr.Admissible (Tb.stepParameters y)) →
        (∃ Cs y₁ : ℝ, 0 ≤ Cs ∧ ∀ y : ℝ, y₁ ≤ y → ReturnsAtParameters Tb Kr Cs y) →
        ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → ExpansionReturnsAt (Tb.stepParameters y) →
          (∀ β : ℝ, y ≤ β → HasExpansion (Tb.stepParameters y) 0 β (wilsonWeight β)) → P Tb Kr y
def torusSideAtLevel (L K m u : ℕ) : ℕ := fineSide L (K - u) (2 * L ^ m)
structure HullChain (Tb : ParameterAssignment) (y g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y)) : Prop where
  volume_le : Tb.side * Tb.n₀ ≤ 2 * Tb.side ^ m
  cutoff_bottom : IsCutoff ((Tb.stepParameters y).threshold / 64) T.base.barrierFn
  marks : T.MarksMeasurable
  reads_flow : IsImageTower Tb y T β K
theorem HullChain.floor_le {Tb : ParameterAssignment} {y g β : ℝ} {K m : ℕ}
    {T : StageTower (Tb.stepParameters y)} (h : HullChain Tb y g β K m T) : ∀ j ≤ K, y ≤
    (couplingFlow (Tb.stepParameters y) β j).1 := fun _ hj => h.reads_flow.toIsTowerAtParameters.le_flowCouplings hj

structure HullChainAtLevel (Tb : ParameterAssignment) (y g β : ℝ) (K m : ℕ) (T : StageTower (Tb.stepParameters y))
    (u n : ℕ) : Prop where
  chain : HullChain Tb y g β K m T
  le : u ≤ K
  side_eq : n = torusSideAtLevel Tb.side K m u
theorem HullChainAtLevel.dimensions {Tb : ParameterAssignment} {y g β : ℝ} {K m u n : ℕ}
    {T : StageTower (Tb.stepParameters y)} (h : HullChainAtLevel Tb y g β K m T u n) (hD : Tb.Admissible) :
    2 ≤ m ∧ n = 2 * (Tb.stepParameters y).side ^ (m + (K - u)) ∧ fineSide (Tb.stepParameters y).side u n =
    2 * (Tb.stepParameters y).side ^ (m + K) ∧ IsBlockTorusSide (Tb.stepParameters y) n ∧ 64 ≤ n := by
  have hL : 2 ^ 40 ≤ Tb.side := hD.L_ge
  have hN : 4096 ≤ Tb.n₀ := hD.n₀_ge
  have hu := h.le
  have he : n = 2 * Tb.side ^ m * Tb.side ^ (K - u) := h.side_eq.symm ▸ fineSide_eq _ _ _
  have hv : Tb.side * Tb.n₀ ≤ 2 * Tb.side ^ m := h.chain.volume_le
  have hm : 2 ≤ m := by
    by_contra h; have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · simp only [pow_zero, mul_one] at hv; nlinarith
    · simp only [pow_one] at hv; nlinarith
  have hside : n = 2 * Tb.side ^ (m + (K - u)) := by rw [he, pow_add, mul_assoc]
  have hbig : Tb.side * Tb.n₀ ≤ n := he.symm ▸ hv.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  refine ⟨hm, hside, ?_, ⟨?_, hbig⟩, le_trans (by nlinarith) hbig⟩
  · show fineSide Tb.side u n = 2 * Tb.side ^ (m + K); rw [fineSide_eq, hside, mul_assoc, ← pow_add]
    congr 2; omega
  · exact hside.symm ▸ Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) 2
variable {ℓ : TorusLumps.StepParameters}
theorem HullChainAtLevel.down {Tb : ParameterAssignment} {y g β : ℝ} {K m : ℕ}
    {T : StageTower (Tb.stepParameters y)} (u n : ℕ) (h : HullChainAtLevel Tb y g β K m T (u + 1) n) :
    HullChainAtLevel Tb y g β K m T u (n * (Tb.stepParameters y).side) := by
  refine ⟨h.chain, by have := h.le; omega, ?_⟩
  have e : K - u = K - (u + 1) + 1 := by
    have := h.le; omega
  show n * Tb.side = torusSideAtLevel Tb.side K m u
  rw [h.side_eq]; simp only [torusSideAtLevel]
  rw [e, fineSide, fineSide_eq, fineSide_eq]; ring

def stageCoupling (T : StageTower ℓ) (u : ℕ) : ℝ := (T.stage u).coupling
def stageRange (T : StageTower ℓ) (u : ℕ) : ℕ := clusterRange (T.stage u).coupling
def hullSet (T : StageTower ℓ) (u n : ℕ) [NeZero n] (w : MarkedSample ℓ u n) : Finset (TorusSite n) :=
  (stageState T u n w).2.1
def labelSize (T : StageTower ℓ) (s₁ : ℝ) : (t : ℕ) → (T.stage t).labels.Ω → ℝ
  | 0, _ => 0
  | t + 1, ω => coarseLabelScore s₁ (labelSize T s₁ t) ω
def siteSize (T : StageTower ℓ) (s₁ : ℝ) (u n : ℕ) [NeZero n] (w : MarkedSample ℓ u n) (y : TorusSite n) : ℝ :=
  siteScore (labelSize T s₁ u) (stageState T u n w).2.1 (stageState T u n w).2.2 y
def totalSize (T : StageTower ℓ) (s₁ : ℝ) (u n : ℕ) [NeZero n] (w : MarkedSample ℓ u n) : ℝ :=
  ∑ y : TorusSite n, siteSize T s₁ u n w y
variable {n : ℕ}
def hullClass (r : ℕ) (Y : Finset (TorusSite n)) (y : TorusSite n) : Finset (TorusSite n) :=
  Y.filter (ChainConnected r Y y)
def hullRadius (r : ℕ) (Y : Finset (TorusSite n)) (z : TorusSite n) : ℕ := (hullClass r Y z).sup (supDist z)
def box [NeZero n] (y : TorusSite n) (m : ℕ) : Finset (TorusSite n) := thickening m {y}
theorem mem_box_iff [NeZero n] {z q : TorusSite n} {m : ℕ} : q ∈ box z m ↔ supDist q z ≤ m := by
  simp [box, TorusFields.mem_thickening]
def ContainsHotPlaquette (ℓ : TorusLumps.StepParameters) [NeZero n] (W : TorusField n) (B : Finset (TorusSite n)) : Prop :=
  ∃ p ∈ plaquettesIn B, ℓ.threshold ≤ curvature W p.1 p.2.1 p.2.2
def ContainsBadBlock (ℓ : TorusLumps.StepParameters) : (u n : ℕ) → MarkedSample ℓ u n → Finset (TorusSite n) → Prop
  | 0, _, _, _ => False
  | _ + 1, n, w, B => ∃ b : TorusBond (n * ℓ.side),
      b ∈ (show Finset (TorusBond (n * ℓ.side)) from w.2.2.2) ∧ parentBlock ℓ.side b.1 ∈ B
def IsUnit (T : StageTower ℓ) (u n : ℕ) [NeZero n] (w : MarkedSample ℓ u n) (z : TorusSite n) : Prop :=
  ContainsHotPlaquette ℓ (topField ℓ u n w) (box z (4 * stageRange T u)) ∨
    ContainsBadBlock ℓ u n w (box z (4 * stageRange T u))
def Separated (d : ℕ) (S : Finset (TorusSite n)) : Prop := ∀ a ∈ S, ∀ b ∈ S, a ≠ b → d ≤ supDist a b
def HasSeparatedChildren (T : StageTower ℓ) (k : ℕ) : (u n : ℕ) → [NeZero n] → MarkedSample ℓ u n → TorusSite n → Prop
  | 0, _, _, _, _ => False
  | u + 1, n, _, w, y => ∃ S : Finset (TorusSite (n * ℓ.side)), S.card = k ∧ S ⊆ hullSet T u (n * ℓ.side) w.1 ∧
      (∀ z ∈ S, parentBlock ℓ.side z ∈ box y (2 * stageRange T (u + 1))) ∧ Separated (40 * stageRange T u) S
end

open RenormalizationStepParameters WeightedResponses ResponseInTheExpansion in
theorem hullFamily_has_response {P : ParameterAssignment → ResponseParameters → ℝ → Prop}
    (h : EventuallyInParameters P) (hRet : responseReturnsStatement) :
    HoldsOnParameterFamilies (fun T y => ∃ Kr : ResponseParameters, Kr.Admissible (T.stepParameters y) ∧ P T Kr y) := by
  intro a ha; obtain ⟨L₁, rt₁, C₁, hp₁, h₁⟩ := h a ha
  obtain ⟨L₂, rt₂, hp₂, h₂⟩ := hRet a ha
  refine ⟨max L₁ L₂, fun c => min (rt₁ c) (rt₂ c), C₁, fun c => lt_min (hp₁ c) (hp₂ c), ?_⟩
  intro L ho hL Tb haT hTL hD hCold hSel hrt hC
  obtain ⟨hL₁, hL₂⟩ := max_le_iff.mp hL; obtain ⟨r₁, r₂⟩ := le_min_iff.mp hrt
  obtain ⟨M, hM⟩ := h₁ L ho hL₁ Tb haT hTL hD hCold hSel r₁ hC
  obtain ⟨Kr, hK, hη, hN, hFit, hs⟩ := h₂ Tb haT (hTL.symm ▸ hL₂) hD hCold (basicColdRegime_of_selected hSel) r₂ M
  obtain ⟨y₀, hy₀⟩ := hM Kr hK hη hN hFit hs; exact ⟨y₀, fun y hy hR hW => ⟨Kr, hFit y, hy₀ y hy hR hW⟩⟩

open Filter
def topFieldDensity {ℓ : TorusLumps.StepParameters} (T : StageTower ℓ) (β Z : ℝ) (u n : ℕ) [NeZero n] : Prop :=
  ∀ G : TorusField n → ENNReal, Measurable G → (∀ W, G W ≠ ⊤) →
    ENNReal.ofReal Z * ∫⁻ w, G (topField ℓ u n w) ∂(markedSampleLaw T β u n) =
      ∫⁻ W, G W * ENNReal.ofReal ((T.stage u).functional n W) ∂(fieldHaar n)

noncomputable section
variable {ℓ : StepParameters}
def localHullUpdate (T : StageTower ℓ) (s₁ : ℝ) (j n : ℕ) [NeZero n]
    (lo : Finset (TorusSite (n * ℓ.side)) × (TorusSite (n * ℓ.side) → ℝ))
    (bad : Finset (TorusBond (n * ℓ.side))) (C Q : Finset (TorusSite n)) : Finset (TorusSite n) × (TorusSite n → ℝ) :=
  let R := (T.stage j).toStepSetup
  let Z := coreBlocks ℓ.side R.range (attachedSites ℓ.side R.range bad lo.1 C) ∩ Q
  let Y := thickening (R.nextRange / 2) Z ∩ Q
  (Y, fun y => if y ∈ Z then s₁ + ∑ z ∈ sitesInBlocks ℓ.side {y} ∩ lo.1, lo.2 z else if y ∈ Y then s₁ else 0)
def localHullData (T : StageTower ℓ) (s₁ : ℝ) : (j n : ℕ) → [NeZero n] → MarkedSample ℓ j n → Finset (TorusSite n) →
    Finset (TorusSite n) × (TorusSite n → ℝ)
  | 0, n, _, w, Q => (hullSet T 0 n w ∩ Q, fun _ => 0)
  | j + 1, n, _, w, Q =>
    localHullUpdate T s₁ j n (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q))
      ((show Finset (TorusBond (n * ℓ.side)) from w.2.2.2).filter fun b => b.1 ∈ sitesInBlocks ℓ.side Q)
      (hotCoreSites (T.stage j).toStepSetup w.2.2.1 ∩ Q) Q
def localCoreZone (T : StageTower ℓ) (s₁ : ℝ) (j n : ℕ) [NeZero n] (w : MarkedSample ℓ (j + 1) n)
    (Q : Finset (TorusSite n)) : Finset (TorusSite n) :=
  coreBlocks ℓ.side (T.stage j).toStepSetup.range (attachedSites ℓ.side (T.stage j).toStepSetup.range
      ((show Finset (TorusBond (n * ℓ.side)) from w.2.2.2).filter fun b => b.1 ∈ sitesInBlocks ℓ.side Q)
      (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)).1
      (hotCoreSites (T.stage j).toStepSetup w.2.2.1 ∩ Q)) ∩ Q
def coreZone (T : StageTower ℓ) (j n : ℕ) [NeZero n] (w : MarkedSample ℓ (j + 1) n) : Finset (TorusSite n) :=
  storedBlocks ℓ.side (T.stage j).toStepSetup.range (show Finset (TorusBond (n * ℓ.side)) from w.2.2.2)
    (hullSet T j (n * ℓ.side) w.1) (hotCoreSites (T.stage j).toStepSetup w.2.2.1)
theorem siteSize_step {ℓ : StepParameters} (T : StageTower ℓ) (s₁ : ℝ) (i n : ℕ) [NeZero n]
    (w : MarkedSample ℓ (i + 1) n) (z : TorusSite n) : siteSize T s₁ (i + 1) n w z =
      if z ∈ hullSet T (i + 1) n w then
        if z ∈ coreZone T i n w then
          s₁ + ∑ o : BlockOffset ℓ.side, siteSize T s₁ i (n * ℓ.side) w.1 (blockSite z o)
        else s₁
      else 0 := by
  by_cases hh : z ∈ hullSet T (i + 1) n w
  · rw [if_pos hh]; unfold hullSet at hh; rw [siteSize, siteScore, dif_pos hh]
    simp only [stageState, coarseStateOf, labelSize]; split
    · rename_i hs
      rw [if_pos (show z ∈ coreZone T i n w from hs)]
      simp only [coarseLabelScore, blockConfigAt, siteSize, siteScore]; congr 1
      refine Finset.sum_congr rfl fun o _ => ?_
      split <;> rfl
    · rename_i hs
      rw [if_neg (show z ∉ coreZone T i n w from hs)]; rfl
  rw [if_neg hh]; unfold hullSet at hh; rw [siteSize, siteScore, dif_neg hh]

def localHullBox {n : ℕ} [NeZero n] (T : StageTower ℓ) (u : ℕ) (y : TorusSite n) (D : ℝ) : Finset (TorusSite n) :=
  box y (⌊2 * D⌋₊ + stageRange T u)
def localWeight (T : StageTower ℓ) (s₁ : ℝ) (u n : ℕ) [NeZero n] (y : TorusSite n) (D : ℝ)
    (w : MarkedSample ℓ u n) : ℝ :=
  if y ∈ (localHullData T s₁ u n w (localHullBox T u y D)).1 then
    (localHullData T s₁ u n w (localHullBox T u y D)).2 y else 0
end

def hullClassRadiusTailStatement : Prop :=
  EventuallyInParameters fun P _ y => ∀ (g β : ℝ) (K m : ℕ) (T : WeightedResponses.StageTower (P.stepParameters y))
    (u n : ℕ) [NeZero n], HullChainAtLevel P y g β K m T u n → ∀ (z : TorusFields.TorusSite n) (D : ℕ),
      (WeightedResponses.markedSampleLaw T β u n).real
        {w | z ∈ hullSet T u n w ∧ D ≤ hullRadius (stageRange T u) (hullSet T u n w) z} ≤
        Real.exp (-(hullDecayRate P * stageCoupling T u * (1 + (D : ℝ) / stageRange T u)))

def totalSizeExpMomentStatement : Prop :=
  ∃ CE : RenormalizationStepParameters.ParameterAssignment → ℝ, EventuallyInParameters fun P R y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (P.stepParameters y)) (u n : ℕ) [NeZero n], HullChainAtLevel P y g β K m T u n →
    Integrable (fun w => Real.exp (totalSize T R.s₁ u n w)) (WeightedResponses.markedSampleLaw T β u n) ∧
      ∫ w, Real.exp (totalSize T R.s₁ u n w) ∂(WeightedResponses.markedSampleLaw T β u n) ≤
        Real.exp (CE P * Real.log (stageCoupling T u) * (n : ℝ) ^ 4)

def localHullSubsetStatement : Prop := HullTrees.EventuallyInParameters fun Tb Kr y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (Tb.stepParameters y)),
    ∀ (u n : ℕ) [NeZero n], HullTrees.HullChainAtLevel Tb y g β K m T u n →
      ∀ w : WeightedResponses.MarkedSample (Tb.stepParameters y) u n, (∀ Q : Finset (TorusFields.TorusSite n),
        (HullTrees.localHullData T Kr.s₁ u n w Q).1 ⊆ HullTrees.hullSet T u n w ∧
        ∀ z ∈ (HullTrees.localHullData T Kr.s₁ u n w Q).1,
          (HullTrees.localHullData T Kr.s₁ u n w Q).2 z ≤ HullTrees.siteSize T Kr.s₁ u n w z) ∧
      ∀ z ∈ hullSet T u n w, localWeight T Kr.s₁ u n z ((hullRadius (stageRange T u) (hullSet T u n w) z : ℝ) + 1) w =
          siteSize T Kr.s₁ u n w z

def uniformSiteSizeMomentStatement : Prop := EventuallyInParameters fun P R y => ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (β : ℝ) (K m : ℕ) (T : WeightedResponses.StageTower (P.stepParameters y)) (u n : ℕ) [NeZero n],
      HullChainAtLevel P y 1 β K m T u n → ∀ (z : TorusFields.TorusSite n) (k : ℕ), 1 ≤ k →
        Integrable (fun w => siteSize T R.s₁ u n w z ^ k) (WeightedResponses.markedSampleLaw T β u n) ∧
        ∫ w, siteSize T R.s₁ u n w z ^ k ∂(WeightedResponses.markedSampleLaw T β u n) ≤ C k

def separatedUnitsRareStatement : Prop :=
  ∃ CE : RenormalizationStepParameters.ParameterAssignment → ℝ, EventuallyInParameters fun P _ y => ∀ (g β : ℝ) (K m : ℕ)
    (T : WeightedResponses.StageTower (P.stepParameters y)) (u n : ℕ) [NeZero n], HullChainAtLevel P y g β K m T u n →
    ∀ A : Finset (TorusFields.TorusSite n), A.Nonempty → Separated (2 ^ 17 + 8 * stageRange T u) A →
      (WeightedResponses.markedSampleLaw T β u n).real {w | ∀ z ∈ A, IsUnit T u n w z} ≤
        2 ^ (1 + A.card) * Real.exp (CE P * Real.log (stageCoupling T u) * (n : ℝ) ^ 4 -
          unitDecayRate P * stageCoupling T u * (A.card : ℝ))

def separatedUnitsBoundStatement : Prop :=
  HullTrees.EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ) (T : WeightedResponses.StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n],
    HullTrees.HullChainAtLevel Tb y g β K m T u n →
    ∀ S : Finset (TorusFields.TorusSite n), HullTrees.Separated (30 * HullTrees.stageRange T u) S →
      (WeightedResponses.markedSampleLaw T β u n).real {w | ∀ z ∈ S, HullTrees.IsUnit T u n w z} ≤
        Real.exp (-(HullTrees.separatedUnitRate Tb * HullTrees.stageCoupling T u * (S.card : ℝ)))

def UnitOrSeparatedChildren : Prop := EventuallyInParameters fun Tb _ y => ∀ (g β : ℝ) (K m : ℕ)
    (T : StageTower (Tb.stepParameters y)) (u n : ℕ) [NeZero n], HullChainAtLevel Tb y g β K m T u n →
    ∀ (w : MarkedSample (Tb.stepParameters y) u n) (z : TorusSite n), z ∈ hullSet T u n w →
    IsUnit T u n w z ∨ HasSeparatedChildren T (treeBranching (Tb.stepParameters y).side) u n w z
end YangMills.Construction.HullTrees
