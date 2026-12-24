import YangMills.Moments.Correlations.ChainObeysTheFirstLevelProof
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.CompletedForms
open MomentLaw TorusFields TorusPaths TorusLumps WeightedResponses ResponseInTheExpansion StepCosts LevelTestFunctions
namespace AcrossStep
section Quadratic
variable {L : ℕ} [NeZero L] {m : ℕ} [NeZero m]
variable (q : BondBilinear (m * L)) (hb : TorusBond m → ℝ) (a : ℝ)
-- The derivative is bilinear in the coarse/fine pair and the fine direction.
-- Restricting the pair to (0, X) gives its symmetric Hessian.
private theorem stepDirectional_comm (A B : ColourForm (m * L)) :
    stepDirectional q hb a 0 A B = stepDirectional q hb a 0 B A := by
  simp only [stepDirectional, Pi.zero_apply, zero_sub, neg_mul]; rw [add_comm (colourEval q A B)]
  refine congrArg (fun z : ℝ => (1 / 2) * (colourEval q B A + colourEval q A B) - a * z) ?_
  exact Finset.sum_congr rfl fun c _ => by
    exact congrArg (hb c * ·) (Finset.sum_congr rfl fun e _ => congrArg Neg.neg (mul_comm _ _))
private theorem stepDirectional_sum {ι : Type} [Fintype ι] (Z : ColourForm m) (X : ColourForm (m * L))
    (N : ι → ColourForm (m * L)) (η : ι → ℝ) :
    stepDirectional q hb a Z X (∑ i, η i • N i) = ∑ i, stepDirectional q hb a Z X (N i) * η i := by
  have h : IsLinearMap ℝ (stepDirectional q hb a Z X) := by
    refine ⟨@fun A B => ?_, @fun r A => ?_⟩
    · simp only [stepDirectional, colourEval_add_left, colourEval_add_right, Pi.add_apply, contourAverage_add,
        mul_add, Finset.sum_add_distrib]
      ring
    · simp only [stepDirectional, colourEval_smul_left, colourEval_smul_right, Pi.smul_apply, contourAverage_smul,
        smul_eq_mul, mul_sub, mul_add, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
  have he := map_sum (h.mk' _) (fun i => η i • N i) Finset.univ
  simp only [map_smul, smul_eq_mul] at he; exact he.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
private noncomputable def stepConstant : ℝ := a * ∑ c : TorusBond m, hb c * (-(3 / (2 * a)))
private theorem stepEnergy_eq_gap (Z : ColourForm m) (X : ColourForm (m * L)) :
    stepEnergy q hb a Z X = (1 / 2) * colourEval q X X +
      a / 2 * ∑ c : TorusBond m, hb c * ∑ e : Fin 3, (Z e c - _root_.YangMills.Construction.MomentLaw.contourAverage L (X e) c) ^ 2 + stepConstant hb a := by
  unfold stepEnergy stepConstant
  have key : ∀ c : TorusBond m, hb c * ((1 / 2) * ∑ e : Fin 3, (Z e c - contourAverage L (X e) c) ^ 2 - 3 / (2 * a)) =
      (1 / 2) * (hb c * ∑ e : Fin 3, (Z e c - _root_.YangMills.Construction.MomentLaw.contourAverage L (X e) c) ^ 2) + hb c * (-(3 / (2 * a))) :=
    fun c => by ring
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private theorem stepEnergy_add (Z : ColourForm m) (P R : ColourForm (m * L)) : stepEnergy q hb a Z (P + R) =
    stepEnergy q hb a Z P + stepDirectional q hb a Z P R + (1 / 2) * stepDirectional q hb a 0 R R := by
  unfold stepEnergy stepDirectional
  have key (c : TorusBond m) : hb c * ((1 / 2) * ∑ e : Fin 3, (Z e c - contourAverage L ((P + R) e) c) ^ 2 -
    3 / (2 * a)) = hb c * ((1 / 2) * ∑ e : Fin 3, (Z e c - contourAverage L (P e) c) ^ 2 - 3 / (2 * a)) -
    hb c * ∑ e : Fin 3, (Z e c - contourAverage L (P e) c) * contourAverage L (R e) c -
    1 / 2 * (hb c * ∑ e : Fin 3, (0 - contourAverage L (R e) c) * contourAverage L (R e) c) := by
    simp only [Pi.add_apply, contourAverage_add, Fin.sum_univ_three]; ring
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, colourEval_add_left, colourEval_add_right, colourEval_add_right]
  simp only [Pi.zero_apply]; ring
private theorem stepEnergy_expansion {ι : Type} [Fintype ι] (N : ι → ColourForm (m * L)) (Z : ColourForm m)
    (P : ColourForm (m * L)) (η : ι → ℝ) : stepEnergy q hb a Z (P + ∑ x, η x • N x) =
      stepEnergy q hb a Z P + ∑ x, stepDirectional q hb a Z P (N x) * η x +
      (1 / 2) * ∑ x, ∑ y, stepDirectional q hb a 0 (N x) (N y) * η x * η y := by
  rw [stepEnergy_add, stepDirectional_sum, stepDirectional_sum]; congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [stepDirectional_comm q hb a _ (N x), stepDirectional_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring
private theorem stepDirectional_across {ι : Type} [Fintype ι] (N : ι → ColourForm (m * L)) (Z : ColourForm m)
    (P : ColourForm (m * L)) (η : ι → ℝ) (x : ι) : stepDirectional q hb a Z (P + ∑ y, η y • N y) (N x) =
      stepDirectional q hb a Z P (N x) + ∑ y, stepDirectional q hb a 0 (N x) (N y) * η y := by
  rw [← stepDirectional_sum, stepDirectional_comm]
  simp only [stepDirectional, colourEval_add_left, colourEval_add_right, Pi.add_apply, contourAverage_add,
    sub_add_eq_sub_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply, zero_sub, neg_mul,
    Finset.sum_neg_distrib, mul_neg]
  ring
end Quadratic
open scoped Classical in
private theorem extendFluctuation_eq_sum {L : ℕ} [NeZero L] {u n : ℕ} [NeZero n] (η : StepFluctuation L u n) :
    extendFluctuation η = ∑ x, η x • unitExtension x := by
  have h := congrArg (GaussianDescent.extendLin (L := L) u n) ((EuclideanSpace.basisFun _ ℝ).sum_repr η).symm
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h; exact h
variable {Λ : MomentParameters} (S : MomentPoint Λ)
variable (R : ClassicalQuadraticStep S)
include R in
private theorem colourEval_across
    {l : ℕ} (hl : l < S.data.windowLevel) (m : ℕ) [NeZero m] (hm : Λ.stepParams.n₀ ≤ m) (i : Fin Λ.k)
    (Z : ColourForm m) : (1 / 2) * colourEval (S.supportForm (l + 1) m i) Z Z =
      (1 / 2) * colourEval (S.supportForm l (m * Λ.stepParams.side) i)
        (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z)
        (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z) +
      Λ.stepParams.coupling / 2 * ∑ c : TorusBond m, bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _) c *
        ∑ e : Fin 3, (Z e c - contourAverage Λ.stepParams.side
          (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z e) c) ^ 2 := by
  simp only [colourEval, pushColours]
  rw [Finset.sum_congr rfl fun e _ => R l hl m hm i (Z e), Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
    ← mul_assoc (1 / 2 : ℝ) Λ.stepParams.coupling,
    show 1 / 2 * Λ.stepParams.coupling = Λ.stepParams.coupling / 2 by ring]
  congr 1; refine congrArg (Λ.stepParams.coupling / 2 * ·) ?_
  rw [Finset.sum_comm]; simp only [Finset.mul_sum, sub_sq_comm]
end AcrossStep
open AcrossStep in
theorem completedFormAcrossStep_holds
    (hSp : ClusterExpansionOfAStep.LevelShareSplits) (hS : ShareFamilies.LevelSharesFormCurvatureFamily)
    (h₂ : classicalFormsAnnihilateClosedStatement) : completedFormAcrossStepStatement := by
  unfold completedFormAcrossStepStatement ForAllPoints
  refine forAllParameters_iff.mpr ?_
  filter_upwards [eventually_momentConditions, ForAllPoints.eventually h₂] with Λ cond ⟨_, _, _, _, _, f₂⟩
  refine ⟨fun _ => 0, 1, Λ.floor, one_pos, le_rfl, fun S => ?_⟩
  obtain ⟨R, base⟩ := classicalQuadraticRecursion_holds hSp hS cond.table S
    (fun t ht n _ hn y h => (f₂ S t ht n hn y h).2.2)
  refine ⟨base, @fun l hl m _ hm => ?_⟩; unfold IsQuadraticStep; intro i
  have hlt : S.lastSeparated ≤ S.data.windowLevel := S.lastSeparated_le_scaleLevel.trans S.supAdmissible.scaleLevel_le
  have hn : Λ.stepParams.n₀ ≤ m := hm ▸ S.n₀_le_levelSide (l + 1)
  have hform := colourEval_across S R (lt_of_lt_of_le hl hlt : l < S.data.windowLevel) m hn i
  let D := stepDirectional (S.supportForm l (m * Λ.stepParams.side) i)
    (bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _)) Λ.stepParams.coupling
  refine ⟨fun x y => D 0 (unitExtension x) (unitExtension y),
    fun Z x => D Z (pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z) (unitExtension x),
    stepConstant (bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _)) Λ.stepParams.coupling, ?_, ?_⟩
  · ext x y; exact stepDirectional_comm _ _ _ _ _
  · intro Z η
    have hX : descendForm Λ l m Z η =
        pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l Z + ∑ x, η x • unitExtension x := by
      rw [← extendFluctuation_eq_sum]; rfl
    refine ⟨?_, fun x => ?_⟩
    · rw [MomentPoint.levelStepValue, hX, stepEnergy_expansion, stepEnergy_eq_gap, hform Z]
    · rw [MomentPoint.levelStepGradient, hX, stepDirectional_across]
end YangMills.Construction.CompletedForms
