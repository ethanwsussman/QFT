import YangMills.Moments.Correlations.GaussianChainOfTheLaw
import YangMills.Flow.Coupling.LatticeFormsHaveATreeGaugeProof
import YangMills.Expansion.Bounds.ContoursByOffsets
noncomputable section
namespace YangMills.Construction
namespace MomentLaw.TreeGaugeSubspace
open TorusFields
@[reducible] def levelBondFintype (L : ℕ) [NeZero L] : (s n : ℕ) → [NeZero n] → Fintype (LevelBond L s n)
  | 0, n, _ => inferInstanceAs (Fintype (TorusBond n))
  | s + 1, n, _ => by
    letI := levelBondFintype L s (n * L)
    exact inferInstanceAs (Fintype (LevelBond L s (n * L) ⊕ TorusBond n))

variable {L : ℕ} [NeZero L] {n : ℕ}
theorem chainLower_add {s : ℕ} (X Y : LevelChain L (s + 1) n) : chainLower (X + Y) = chainLower X + chainLower Y := rfl

def chainDefectLinear (s n : ℕ) [NeZero n] (e : Fin 3) (c : TorusBond n) : LevelChain L (s + 1) n →ₗ[ℝ] ℝ :=
  LinearMap.proj c ∘ₗ LinearMap.proj e ∘ₗ chainTopLinear (s + 1) n -
    contourLin (L := L) c ∘ₗ LinearMap.proj e ∘ₗ chainTopLinear s (n * L) ∘ₗ chainLowerLinear s n
theorem chainDefect_add [NeZero n] {s : ℕ} (X Y : LevelChain L (s + 1) n) (e : Fin 3) (c : TorusBond n) :
    chainDefect (X + Y) e c = chainDefect X e c + chainDefect Y e c := (chainDefectLinear s n e c).map_add X Y

end MomentLaw.TreeGaugeSubspace
open MeasureTheory ProbabilityTheory
namespace CompletedForms
section Levels
variable {L : ℕ} [NeZero L]
def truncateTop : (j s n : ℕ) → j ≤ s → MomentLaw.LevelChain L s n → MomentLaw.LevelChain L j n
  | 0, s, n, _, X => MomentLaw.chainTop s n X
  | _ + 1, 0, _, h, _ => absurd h (by omega)
  | j + 1, s + 1, n, h, X =>
      MomentLaw.attachTop (truncateTop j s (n * L) (Nat.le_of_succ_le_succ h) (MomentLaw.chainLower X))
        (MomentLaw.chainTop (s + 1) n X)
def levelPair : (d s n : ℕ) → d + 1 ≤ s → MomentLaw.LevelChain L s n →
    MomentLaw.ColourForm (WeightedResponses.fineSide L d n) × MomentLaw.ColourForm (WeightedResponses.fineSide L d n * L)
  | _, 0, _, h, _ => absurd h (by omega)
  | 0, s + 1, n, _, X => (MomentLaw.chainTop (s + 1) n X, MomentLaw.chainTop s (n * L) (MomentLaw.chainLower X))
  | d + 1, s + 1, n, h, X => levelPair d s (n * L) (Nat.le_of_succ_le_succ h) (MomentLaw.chainLower X)
open MomentLaw in
theorem measurable_levelPair : ∀ (d s n : ℕ) (h : d + 1 ≤ s), Measurable (levelPair (L := L) d s n h)
  | _, 0, _, h => absurd h (by omega)
  | 0, s + 1, n, _ => (measurable_chainTop (s + 1) n).prodMk ((measurable_chainTop s (n * L)).comp (measurable_chainLower s n))
  | d + 1, s + 1, n, h => (measurable_levelPair d s (n * L) (Nat.le_of_succ_le_succ h)).comp (measurable_chainLower s n)
open MomentLaw in
theorem chainTop_truncateTop : ∀ (j s n : ℕ) (h : j ≤ s) (X : LevelChain L s n),
    chainTop j n (truncateTop j s n h X) = chainTop s n X
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h, _ => absurd h (by omega)
  | _ + 1, _ + 1, _, _, _ => rfl
open MomentLaw in
theorem chainBottom_truncateTop (l : ℕ) : ∀ (j n : ℕ) (h : j ≤ l + j) (X : LevelChain L (l + j) n),
    chainBottom j n (truncateTop j (l + j) n h X) = chainTop l (WeightedResponses.fineSide L j n) (chainDescend l j n X)
  | 0, _, _, _ => rfl
  | j + 1, n, h, X => chainBottom_truncateTop l j (n * L) (Nat.le_of_succ_le_succ h) (chainLower X)
def extendChain (a ρA : ℝ) (u : ℕ) : (j n : ℕ) → [NeZero n] → MomentLaw.LevelChain L j n →
    MomentLaw.StepFluctuation L u (WeightedResponses.fineSide L j n) → MomentLaw.LevelChain L (j + 1) n
  | 0, n, _, Z, η => MomentLaw.attachTop (s := 0)
      (MomentLaw.pushColours a ρA L u (MomentLaw.chainTop 0 n Z) + MomentLaw.extendFluctuation (n := n) η) Z
  | j + 1, n, _, Z, η =>
      MomentLaw.attachTop (extendChain a ρA u j (n * L) (MomentLaw.chainLower Z) η) (MomentLaw.chainTop (j + 1) n Z)
open MomentLaw in
abbrev AdjacentLevelFactorization (a ρA : ℝ) {s n : ℕ} [NeZero n] (μ : Measure (LevelChain L s n)) : Prop := ∀ (j : ℕ)
    (hj : j + 1 ≤ s), μ.map (truncateTop (j + 1) s n hj) = ((μ.map (truncateTop j s n (Nat.le_of_succ_le hj))).prod
    (fluctuationGaussian a L 1 (s - j - 1) (WeightedResponses.fineSide L j n))).map
    (fun w => extendChain a ρA (s - j - 1) j n w.1 w.2)
def cumulativeScores (a : ℝ) (τ l : ℕ) (w : ∀ m : ℕ, WeightedResponses.PlaquetteWeight m) :
    (j n : ℕ) → [NeZero n] → MomentLaw.LevelChain L j n → ℝ
  | 0, _, _, _ => 0
  | j + 1, n, _, Z => cumulativeScores a τ l w j (n * L) (MomentLaw.chainLower Z) +
      if l + j + 1 ≤ τ then
        a * ∑ c : TorusFields.TorusBond n, ResponseInTheExpansion.bondBlockMean L (l + j + 1) n (w _) c *
          ((1 / 2) * ∑ e : Fin 3, MomentLaw.chainDefect Z e c ^ 2 - 3 / (2 * a))
      else 0
open MomentLaw WeightedResponses in
theorem cumulativeScores_self (a : ℝ) (τ : ℕ) (w : ∀ m : ℕ, PlaquetteWeight m) : ∀ (j n : ℕ) [NeZero n] (Z : LevelChain L j n),
    cumulativeScores a τ τ w j n Z = 0 := fun j => by
  induction j with
  | zero => intro n _ Z; rfl
  | succ j ih =>
    intro n _ Z; simp only [cumulativeScores, ih, if_neg (show ¬ τ + j + 1 ≤ τ from by omega), add_zero]
end Levels
def descendForm (Λ : MomentLaw.MomentParameters) (l m : ℕ) [NeZero m] (Z : MomentLaw.ColourForm m)
    (η : MomentLaw.StepFluctuation Λ.stepParams.side l m) : MomentLaw.ColourForm (m * Λ.stepParams.side) := fun e b =>
  MomentLaw.pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z e b + MomentLaw.extendFluctuation η e b
namespace AcrossStep
open MomentLaw TorusFields
variable {L : ℕ} [NeZero L] {m : ℕ} [NeZero m]
variable (q : BondBilinear (m * L)) (hb : TorusBond m → ℝ) (a : ℝ)
def stepDirectional (Z : ColourForm m) (X A : ColourForm (m * L)) : ℝ :=
  (1 / 2) * (colourEval q X A + colourEval q A X) -
    a * ∑ c : TorusBond m, hb c * ∑ e : Fin 3, (Z e c - MomentLaw.contourAverage L (X e) c) * MomentLaw.contourAverage L (A e) c
def stepEnergy (Z : ColourForm m) (X : ColourForm (m * L)) : ℝ := (1 / 2) * colourEval q X X + a *
    ∑ c : TorusBond m, hb c * ((1 / 2) * ∑ e : Fin 3, (Z e c - MomentLaw.contourAverage L (X e) c) ^ 2 - 3 / (2 * a))
end AcrossStep
end CompletedForms
namespace MomentLaw
open Classical in
def unitExtension {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n] (b : Fin 3 × ChartBondIndex L u n) : ColourForm (n * L) :=
  extendFluctuation (EuclideanSpace.single b (1 : ℝ))
end MomentLaw
namespace MomentLaw.MomentPoint
variable {Λ : MomentLaw.MomentParameters} (S : MomentLaw.MomentPoint Λ)
def completedForm (l j n : ℕ) [NeZero n] (i : Fin Λ.k) (Z : MomentLaw.LevelChain Λ.stepParams.side j n) : ℝ :=
  (1 / 2) * MomentLaw.colourEval (S.supportForm l (WeightedResponses.fineSide Λ.stepParams.side j n) i)
      (MomentLaw.chainBottom j n Z) (MomentLaw.chainBottom j n Z) +
    CompletedForms.cumulativeScores Λ.stepParams.coupling S.lastSeparated l (S.weight i) j n Z
def levelStepValue (l m : ℕ) [NeZero m] (i : Fin Λ.k) (Z : MomentLaw.ColourForm m) (X : MomentLaw.ColourForm
    (m * Λ.stepParams.side)) : ℝ := CompletedForms.AcrossStep.stepEnergy (S.supportForm l (m * Λ.stepParams.side) i)
    (ResponseInTheExpansion.bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _)) Λ.stepParams.coupling Z X
def levelStepGradient (l m : ℕ) [NeZero m] (i : Fin Λ.k) (Z : MomentLaw.ColourForm m)
    (X : MomentLaw.ColourForm (m * Λ.stepParams.side)) (b : Fin 3 × MomentLaw.ChartBondIndex Λ.stepParams.side l m) :
    ℝ := CompletedForms.AcrossStep.stepDirectional (S.supportForm l (m * Λ.stepParams.side) i)
    (ResponseInTheExpansion.bondBlockMean Λ.stepParams.side (l + 1) m
    (S.weight i _)) Λ.stepParams.coupling Z X (unitExtension b)
end MomentLaw.MomentPoint
end YangMills.Construction
end

namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory FiniteProductMoments
/-- Common Gaussian estimates on the chain. Index zero bounds coupling between
gradients of separated insertions, index one bounds the completed forms. -/
def completedFormEstimatesStatement : Prop := ForAllPoints fun Λ C c _ S => ∀ s : ℕ, s = S.data.windowLevel →
    ∀ μ : Measure (LevelChain Λ.stepParams.side s (S.data.period Λ.stepParams.side)),
    IsCanonicalGaussian (levelEnergy Λ.stepParams.coupling s (S.data.period Λ.stepParams.side)) μ →
    (∀ (j : ℕ) (hj : j ≤ s), s - j ≤ S.lastSeparated → ∀ i : Fin Λ.k,
      HasLpBound μ Λ.k (fun X => S.completedForm (s - j) j (S.data.period Λ.stepParams.side) i
        (CompletedForms.truncateTop j s (S.data.period Λ.stepParams.side) hj X))
        ((1 + |C 1|) * ((Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - (s - j))) ^ 5)) ∧
    ∀ (j : ℕ) (hj : j + 1 ≤ s), s - j - 1 < S.lastSeparated →
      ∃ w : Fin Λ.k → Fin 3 × ChartBondIndex Λ.stepParams.side (s - j - 1)
          (WeightedResponses.fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) → ℝ,
        (∀ i b, HasLpBound μ Λ.k (fun X => S.levelStepGradient (s - j - 1)
            (WeightedResponses.fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) i
            (CompletedForms.levelPair j s (S.data.period Λ.stepParams.side) hj X).1
            (CompletedForms.levelPair j s (S.data.period Λ.stepParams.side) hj X).2 b) (w i b)) ∧
        ∀ i i', i ≠ i' → ∑ b, ∑ b', w i b * |fluctuationCov Λ.stepParams.coupling Λ.stepParams.side 1 (s - j - 1)
              (WeightedResponses.fineSide Λ.stepParams.side j (S.data.period Λ.stepParams.side)) b b'| * w i' b' ≤
          |C 0| * ((Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - (s - j - 1))) ^ 8 *
            Real.exp (-(c * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - (s - j - 1))))

end YangMills.Construction.MomentLaw

namespace YangMills.Construction.CompletedForms
open MeasureTheory ProbabilityTheory
def IsQuadraticStep {Λ : MomentLaw.MomentParameters} (S : MomentLaw.MomentPoint Λ) (l m : ℕ) [NeZero m] : Prop :=
  ∀ i : Fin Λ.k, ∃ (Sm : Matrix (Fin 3 × MomentLaw.ChartBondIndex Λ.stepParams.side l m)
        (Fin 3 × MomentLaw.ChartBondIndex Λ.stepParams.side l m) ℝ)
      (lin : MomentLaw.ColourForm m → Fin 3 × MomentLaw.ChartBondIndex Λ.stepParams.side l m → ℝ) (c₀ : ℝ),
      Sm.IsSymm ∧ ∀ (Z : MomentLaw.ColourForm m) (η : MomentLaw.StepFluctuation Λ.stepParams.side l m),
        S.levelStepValue l m i Z (descendForm Λ l m Z η) =
          (1 / 2) * MomentLaw.colourEval (S.supportForm (l + 1) m i) Z Z + c₀ + ∑ b, lin Z b * η b +
            (1 / 2) * ∑ b, ∑ b', Sm b b' * η b * η b' ∧
        ∀ b, lin Z b + ∑ b', Sm b b' * η b' = S.levelStepGradient l m i Z (descendForm Λ l m Z η) b
def completedFormAcrossStepStatement : Prop :=
  MomentLaw.ForAllPoints fun Λ _ _ _ S => MomentLaw.ClassicalQuadraticBase S ∧
    ∀ l, l < S.lastSeparated → ∀ (m : ℕ) [NeZero m], m = S.levelSide (l + 1) → IsQuadraticStep S l m
end YangMills.Construction.CompletedForms

namespace YangMills.Construction.MomentLaw.TreeGaugeConstruction
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
open TorusFields TorusBlocks TorusLumps StepCosts TopLevelSites TorusContours TorusPaths WeightedResponses
  LatticeFractionalIntegration FlatPairing
open BlockAverages hiding unitStep stepDisplacement
section Torus
variable {L n : ℕ} [NeZero L] [NeZero n]
theorem exists_potential_of_axial (hL : Odd L) (h2 : 2 ≤ n) (A : TorusBond (n * L) → ℝ)
    (ψ : TorusSite n → ℝ) : ∃ ψ' : TorusSite (n * L) → ℝ, (∀ Y, ψ' (blockCentreSite L Y) = ψ Y) ∧
      ∀ b ∉ chartBonds L n, latticeGradient ψ' b = A b := by
  classical
  let F := stepBlockFrame L n; let ofSite : TorusSite (n * L) → F.Site F.depth := torusSiteInFrame F 0
  let ofCell : TorusSite n → F.Cell := torusSiteInFrame F 1
  have hi : Function.Injective ofSite := BlockTrees.torusSiteInFrame_injective F 0 BlockOffsets.period_zero
  have hj : Function.Injective ofCell := BlockTrees.torusSiteInFrame_injective F 1 BlockOffsets.period_one
  obtain ⟨g, hg, hd⟩ := FlatLinearization.exists_of_treeDifferences (F := F) hL (fun _ => h2)
    (fun z => ψ (Function.invFun ofCell z)) (fun b => A (Function.invFun ofSite b.1, b.2))
  refine ⟨fun x => g (ofSite x), fun Y => ?_, ?_⟩
  · have he : ofSite (blockCentreSite L Y) = cellCentre F.depth (ofCell Y) := by
      unfold ofSite blockCentreSite ofCell F; rw [BlockOffsets.torusSiteInFrame_siteOfInt]
      exact (BlockOffsets.cellCentre_siteOfCoords (L := L) (n := n) (fun i => ((Y i).cast : ℤ))).symm
    change g (ofSite (blockCentreSite L Y)) = ψ Y; rw [he, hg, Function.leftInverse_invFun hj Y]
  · rintro ⟨x, i⟩ hb
    have ht : IsAxialTreeBond (F := F) (ofSite x, i) := by
      by_contra h; exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have he : ofSite (x + unitStep (n * L) i) = ofSite x + BlockAverages.unitStep F.depth i := by
      unfold ofSite F
      rw [BlockTrees.torusSiteInFrame_add, BlockTrees.torusSiteInFrame_unitStep]; rfl
    change g (ofSite (x + unitStep (n * L) i)) - g (ofSite x) = A (x, i)
    rw [he]; simpa only [Function.leftInverse_invFun hi x] using hd (ofSite x, i) ht
private noncomputable def signedStep {E : Type*} [Neg E] (u : Fin 4 → E) (st : PathStep) : E :=
  if st.2 then u st.1 else - u st.1
private theorem sum_signedStep_reverse {E : Type*} [AddCommGroup E] (u : Fin 4 → E) (l : List PathStep) :
    ((reversePath l).map (signedStep u)).sum = -(l.map (signedStep u)).sum := by
  have e : (signedStep u ∘ fun st : PathStep => (st.1, !st.2)) = (fun v : E => -v) ∘ signedStep u := by
    funext st; rcases st with ⟨i, b⟩
    cases b <;> simp [signedStep]
  rw [reversePath, List.map_map, List.map_reverse, e, ← List.map_map]
  exact (List.sum_neg_reverse (l.map (signedStep u))).symm
private theorem sum_signedStep_contour {E : Type*} [AddCommGroup E] (u : Fin 4 → E) (L : ℕ) (h : Fin 4 → ℤ)
    (π : Equiv.Perm (Fin 4)) (i : Fin 4) : ((bondContour L h π i).map (signedStep u)).sum = L • u i := by
  simp only [bondContour, List.map_append, List.sum_append, sum_signedStep_reverse,
    List.map_replicate, List.sum_replicate, signedStep, if_true]
  abel
/-- The contour of a gradient depends only on its endpoints. A constant
one-form adds its value on the net displacement, even for a winding path. -/
theorem contourAverage_affine (hL : Odd L) (f : TorusSite (n * L) → ℝ) (w : Fin 4 → ℝ) (c : TorusBond n) :
    contourAverage L (latticeGradient f + constantOneForm w) c =
      f (blockCentreSite L (c.1 + unitStep n c.2)) - f (blockCentreSite L c.1) + L • w c.2 := by
  let W := latticeGradient f + constantOneForm (n := n * L) w
  have path (x : TorusSite (n * L)) (l : List PathStep) : sumAlongWord W (pathToWord x l) =
    f (x + (l.map (signedStep (unitStep (n * L)))).sum) - f x + (l.map (signedStep w)).sum := by
    induction l generalizing x with
    | nil => simp [pathToWord, sumAlongWord]
    | cons st r ih =>
      obtain ⟨i, s⟩ := st
      have hw (e : TorusBond (n * L) × Bool) (v : BondWord (n * L)) :
          sumAlongWord W (e :: v) = (if e.2 then W e.1 else -W e.1) + sumAlongWord W v := by
        simp [sumAlongWord]
      cases s <;> simp only [pathToWord, Bool.false_eq_true, if_true, if_false, hw, ih] <;>
        simp [W, signedStep, latticeGradient, constantOneForm, sub_eq_add_neg, add_assoc] <;> ring
  have endpt : TorusBlocks.blockCentreSite L c.1 + L • unitStep (n * L) c.2 =
      TorusBlocks.blockCentreSite L (c.1 + unitStep n c.2) := by
    rw [← FrameTorusAction.siteOfInt_basisVector, ← FrameTorusAction.siteOfInt_basisVector,
      ContourMeans.blockCentreSite_add]
    refine congrArg (TorusBlocks.blockCentreSite L c.1 + ·) (funext fun i => ?_)
    simp [Pi.smul_apply, siteOfInt, nsmul_eq_mul]
  have he : ∀ e ∈ contourIndex L, sumAlongWord W (contourWord L c.1 c.2 e) =
      f (blockCentreSite L (c.1 + unitStep n c.2)) - f (blockCentreSite L c.1) + L • w c.2 := by
    intro e _; rw [contourWord, path, sum_signedStep_contour, sum_signedStep_contour, endpt]
  change contourAverage L W c = _
  rw [contourAverage, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    TorusContours.contourWeight_mul_card hL, one_mul]
end Torus
-- Chains
variable {L : ℕ} [NeZero L]
/-- Subtracting this correction preserves the energy. Its existence for
each individual direction is enough for the scalar Gaussian marginals. -/
theorem exists_flat_gauge (hL : Odd L) (a : ℝ) : ∀ (s n : ℕ) [NeZero n], 2 ≤ n → ∀ (X : LevelChain L s n)
    (ψ : Fin 3 → TorusSite n → ℝ), ∃ k : LevelChain L s n, levelEnergy a s n k = 0 ∧
      chainTop s n k = (fun e => latticeGradient (ψ e)) ∧ IsTreeGauge s n (X - k)
  | 0, n, _, _, _, ψ => by
    refine ⟨fun e => latticeGradient (ψ e), ?_, rfl, trivial⟩
    show ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), curlNorm (fun e => latticeGradient (ψ e)) p ^ 2 = 0
    have hc (e p) : curl (latticeGradient (ψ e)) p = 0 := ResponseInTheExpansion.curl_latticeGradient (ψ e) p
    simp [curlNorm, hc]
  | s + 1, n, _, h2, X, ψ => by
    choose ψ' hc ht using fun e : Fin 3 => exists_potential_of_axial hL h2 (chainTop s (n * L) (chainLower X) e) (ψ e)
    obtain ⟨k, hk, htop, htree⟩ := exists_flat_gauge hL a s (n * L)
      (h2.trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero (NeZero.ne L)))) (chainLower X) ψ'
    let Z := attachTop k fun e => latticeGradient (ψ e)
    have hz (e c) : chainDefect Z e c = 0 := by
      show latticeGradient (ψ e) c - contourAverage L (chainTop s (n * L) k e) c = 0
      rw [htop]; show latticeGradient (ψ e) c - contourAverage L (latticeGradient (ψ' e)) c = 0
      have ha := contourAverage_affine hL (ψ' e) 0 c
      rw [show constantOneForm (n := n * L) 0 = 0 from rfl, add_zero, Pi.zero_apply, smul_zero, add_zero] at ha
      rw [ha, hc, hc]; simp [latticeGradient]
    refine ⟨Z, ?_, rfl, ⟨fun e b hb => ?_, htree⟩⟩
    · simp [levelEnergy, hz]; exact hk
    · have hsub : chainTop s (n * L) (chainLower X - k) = chainTop s (n * L) (chainLower X) - chainTop s (n * L) k :=
        (chainTopLinear (L := L) s (n * L)).map_sub (chainLower X) k
      show chainTop s (n * L) (chainLower X - k) e b = 0
      rw [hsub, htop, Pi.sub_apply, Pi.sub_apply, ht e b hb, sub_self]
end YangMills.Construction.MomentLaw.TreeGaugeConstruction

namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Classical
namespace GaussianEnergy
variable {V : Type} [AddCommGroup V] [Module ℝ V]
structure IsPsd (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Prop where
  comm : ∀ x y, B x y = B y x
  nonneg : ∀ x, 0 ≤ B x x
theorem IsPsd.sq_le {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsPsd B) (x y : V) : (B x y) ^ 2 ≤ B x x * B y y :=
  LinearMap.BilinForm.apply_sq_le_of_symm (B := B) h.nonneg ⟨fun x y => h.comm x y⟩ x y
theorem IsPsd.vanish {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : IsPsd B) {x : V} (hx : B x x = 0) (y : V) : B x y = 0 := by
  have h1 := h.sq_le x y; rw [hx, zero_mul] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
theorem variance_of_form {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : IsPsd B) (w : V) :
    gaussianVariance (fun x => B x x) (B w) = B w w := by
  exact @gaussianVariance_eq_of_attained_bound V _ _ ⊤ _ _ _ (hB.nonneg w) (hB.sq_le w) ⟨w, rfl, rfl⟩
def IsSumOfSquares (E : V → ℝ) : Prop := ∃ (J : Type) (_ : Fintype J) (l : J → V →ₗ[ℝ] ℝ), ∀ x, E x = ∑ j, l j x ^ 2
theorem IsSumOfSquares.comp {W : Type} [AddCommGroup W] [Module ℝ W] {E : W → ℝ} (hE : IsSumOfSquares E)
    (A : V →ₗ[ℝ] W) : IsSumOfSquares fun x => E (A x) := by
  obtain ⟨J, _, l, hl⟩ := hE; exact ⟨J, inferInstance, fun j => (l j).comp A, fun x => by simp [hl]⟩
theorem IsSumOfSquares.factor {E : V → ℝ} (hE : IsSumOfSquares E) :
    ∃ (J : Type) (_ : Fintype J) (T : V →ₗ[ℝ] EuclideanSpace ℝ J), ∀ x, E x = ‖T x‖ ^ 2 := by
  obtain ⟨J, _, l, hl⟩ := hE
  let T : V →ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi l
  refine ⟨J, inferInstance, T, fun x => ?_⟩; rw [hl, EuclideanSpace.norm_sq_eq]; simp [T]
theorem form_of_squares {E : V → ℝ} (hE : IsSumOfSquares E) : ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, IsPsd B ∧ ∀ x, B x x = E x := by
  obtain ⟨J, _, T, hT⟩ := hE.factor
  refine ⟨(innerₗ (EuclideanSpace ℝ J)).compl₁₂ T T, ⟨fun x y => real_inner_comm (T y) (T x),
    fun x => real_inner_self_nonneg (x := T x)⟩, fun x => ?_⟩
  exact (real_inner_self_eq_norm_sq (T x)).trans (hT x).symm
end GaussianEnergy
-- Level Chains
variable {L : ℕ} [NeZero L]
namespace GaussianEnergy
theorem levelEnergy_sumOfSquares {a : ℝ} (ha : 0 ≤ a) :
    ∀ (s n : ℕ) [NeZero n], IsSumOfSquares (levelEnergy (L := L) a s n)
  | 0, n, _ => by
    refine ⟨{p // p ∈ TorusFields.plaquettesIn (Finset.univ : Finset (TorusFields.TorusSite n))} × Fin 3, inferInstance,
      fun q => (WeightedResponses.curlAtLinear q.1.1).comp (LinearMap.proj q.2), fun X => ?_⟩
    simp only [Fintype.sum_prod_type, levelEnergy, curlNorm_sq]
    rw [← Finset.sum_coe_sort] <;> rfl
  | s + 1, n, _ => by
    obtain ⟨J, _, l, hl⟩ := levelEnergy_sumOfSquares ha s (n * L)
    let D (i : TorusFields.TorusBond n × Fin 3) :=
      Real.sqrt a • TreeGaugeSubspace.chainDefectLinear (L := L) s n i.2 i.1
    refine ⟨J ⊕ (TorusFields.TorusBond n × Fin 3), inferInstance,
      Sum.elim (fun j => (l j).comp (chainLowerLinear (L := L) s n)) D, fun X => ?_⟩
    rw [levelEnergy, hl]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, D,
      LinearMap.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt ha, Finset.mul_sum] <;> rfl

variable {a : ℝ}
noncomputable def levelEnergyForm (ha : 0 ≤ a) (s n : ℕ) [NeZero n] : LinearMap.BilinForm ℝ (LevelChain L s n) :=
  (form_of_squares (levelEnergy_sumOfSquares (L := L) ha s n)).choose
theorem levelEnergyForm_psd (ha : 0 ≤ a) (s n : ℕ) [NeZero n] : IsPsd (levelEnergyForm (L := L) ha s n) :=
  (form_of_squares (levelEnergy_sumOfSquares (L := L) ha s n)).choose_spec.1
theorem levelEnergyForm_self (ha : 0 ≤ a) (s n : ℕ) [NeZero n] (X : LevelChain L s n) : levelEnergyForm ha s n X X =
    levelEnergy a s n X := (form_of_squares (levelEnergy_sumOfSquares (L := L) ha s n)).choose_spec.2 X
theorem levelEnergy_nonneg (ha : 0 ≤ a) (s n : ℕ) [NeZero n] (X : LevelChain L s n) : 0 ≤ levelEnergy a s n X :=
  ((levelEnergyForm_psd ha s n).nonneg X).trans_eq (levelEnergyForm_self ha s n X)
theorem map_levelEnergyForm {s n : ℕ} [NeZero n] (ha : 0 ≤ a) {μ : Measure (LevelChain L s n)}
    (hμ : IsCanonicalGaussian (levelEnergy a s n) μ) (w : LevelChain L s n) :
    μ.map (levelEnergyForm ha s n w) = gaussianReal 0 (levelEnergyForm ha s n w w).toNNReal := by
  have hB := levelEnergyForm_psd (L := L) ha s n
  have hv := variance_of_form hB w; simp only [levelEnergyForm_self] at hv
  rw [levelEnergyForm_self, ← hv]; apply hμ.map_eq; intro x hx
  rw [hB.comm w x]; exact hB.vanish ((levelEnergyForm_self ha s n x).trans hx) w
theorem levelEnergyForm_polar (ha : 0 ≤ a) (s n : ℕ) [NeZero n] (X Y : LevelChain L s n) :
    2 * levelEnergyForm ha s n X Y = levelEnergy a s n (X + Y) - levelEnergy a s n X - levelEnergy a s n Y := by
  simp only [← levelEnergyForm_self ha, map_add, LinearMap.add_apply, (levelEnergyForm_psd ha s n).comm Y X]
  ring
theorem levelEnergyForm_succ (ha : 0 ≤ a) (s n : ℕ) [NeZero n] (X Y : LevelChain L (s + 1) n) :
    levelEnergyForm ha (s + 1) n X Y = levelEnergyForm ha s (n * L) (chainLower X) (chainLower Y) +
      a * ∑ c : TorusFields.TorusBond n, ∑ e : Fin 3, chainDefect X e c * chainDefect Y e c := by
  have h := levelEnergyForm_polar ha (s + 1) n X Y
  have h' := levelEnergyForm_polar ha s (n * L) (chainLower X) (chainLower Y)
  simp only [levelEnergy, TreeGaugeSubspace.chainLower_add, TreeGaugeSubspace.chainDefect_add, add_sq,
    mul_assoc (2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

end GaussianEnergy
end YangMills.Construction.MomentLaw

namespace YangMills.Construction.MomentLaw.ChainMinimum
open TorusFields TorusLumps TorusPaths WeightedResponses ResponseInTheExpansion RenormalizationStepParameters
variable {L : ℕ} [NeZero L] {a cK : ℝ} {n₀ : ℕ}
theorem kineticForm_eq (a : ℝ) (L u : ℕ) {n : ℕ} [NeZero n] (X : ColourForm n) :
    kineticForm a L u X = ∑ e : Fin 3, maxwellForm a L u (X e) (X e) := rfl
theorem levelEnergy_succ (a : ℝ) (s n : ℕ) [NeZero n] (X : LevelChain L (s + 1) n) :
    levelEnergy a (s + 1) n X = levelEnergy a s (n * L) (chainLower X) +
      a * ∑ c : TorusBond n, ∑ e : Fin 3, chainDefect X e c ^ 2 := by simp only [levelEnergy]
structure ScaleFlowBounds (a cK : ℝ) (L n₀ : ℕ) [NeZero L] : Prop where
  a_pos : 0 < a
  cK_pos : 0 < cK
  L_pos : 0 < L
  le_step : ∀ (u n : ℕ) [NeZero n], n₀ ≤ n → ∀ (W : TorusBond (n * L) → ℝ) (B : TorusBond n → ℝ),
    maxwellForm a L (u + 1) B B ≤ maxwellForm a L u W W + a * ∑ c : TorusBond n, (_root_.YangMills.Construction.MomentLaw.contourAverage L W c - B c) ^ 2
  form_zero : ∀ (m : ℕ) [NeZero m] (A : TorusBond m → ℝ),
    maxwellForm a L 0 A A = ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), curl A p ^ 2
  coercive : ∀ (u n : ℕ) [NeZero n], n₀ ≤ n → ∀ A : TorusBond n → ℝ,
    2 * cK * ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), curl A p ^ 2 ≤ maxwellForm a L u A A
theorem ScaleFlowBounds.le_mul_side (F : ScaleFlowBounds a cK L n₀) {n : ℕ} (hn : n₀ ≤ n) : n₀ ≤ n * L :=
  hn.trans (Nat.le_mul_of_pos_right n F.L_pos)
theorem levelEnergy_zero (n : ℕ) [NeZero n] (X : LevelChain L 0 n) (h : ∀ A : TorusBond n → ℝ, maxwellForm a L 0 A A =
      ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), curl A p ^ 2) :
    levelEnergy a 0 n X = kineticForm a L 0 (chainTop 0 n X) := by
  simp only [levelEnergy, curlNorm_sq, kineticForm_eq, h]; rw [Finset.sum_comm]
theorem kineticForm_top_le (F : ScaleFlowBounds a cK L n₀) : ∀ (s n : ℕ) [NeZero n], n₀ ≤ n →
    ∀ X : LevelChain L s n, kineticForm a L s (chainTop s n X) ≤ levelEnergy a s n X := fun s => by
  induction s with
  | zero => exact fun n _ _ X => (levelEnergy_zero (a := a) n X (F.form_zero n)).ge
  | succ s ih =>
    intro n _ hn X; rw [levelEnergy_succ, kineticForm_eq]
    refine le_trans ?_ (add_le_add (ih (n * L) (F.le_mul_side hn) (chainLower X)) le_rfl)
    rw [kineticForm_eq, Finset.sum_comm (s := (Finset.univ : Finset (TorusBond n))),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    simpa only [chainDefect, sub_sq_comm] using
      F.le_step s n hn (chainTop s (n * L) (chainLower X) e) (chainTop (s + 1) n X e)
end YangMills.Construction.MomentLaw.ChainMinimum
