import YangMills.Response.Observables.SeparationAtAStoppingLevel
import YangMills.Moments.Correlations.TheFlowAboveTheWindow
import YangMills.Expansion.Observables.LocalChainAboveALevel
import YangMills.Response.Observables.MarkedStepDisintegration
import YangMills.Response.Correlations.CyclicFormulaOfTheLaw
import YangMills.Polymers.States.FiniteGaussianIntegrationByParts
import YangMills.Moments.Correlations.FarLevelExponentialBounds
import YangMills.Moments.Correlations.MomentParameterFilters
namespace YangMills.Construction.MomentLaw
open MeasureTheory ProbabilityTheory
def farLevelNearScaleStatement : Prop :=
  ForAllPoints fun Λ C _ _ S =>
    (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - S.lastSeparated) ≤ C 0 * (S.range : ℝ) ∧
    |S.coupling S.lastSeparated - S.scaleCoupling| ≤ C 0 * Real.log S.scaleCoupling

def farLevelSupportSitesStatement : Prop := ForAllPoints fun Λ C _ _ S =>
    (∀ i : Fin Λ.k, ((S.data.supportSites Λ.stepParams.side S.lastSeparated i).card : ℝ) ≤ C 0 * (S.range : ℝ) ^ 4) ∧
    (S.radius : ℝ) ≤ C 0 * (S.range : ℝ) ∧ ∀ i, ∀ y ∈ S.data.supportSites Λ.stepParams.side S.lastSeparated i,
    TorusFields.supDist y (S.originSite S.lastSeparated (S.levelSide S.lastSeparated)) ≤ S.radius

section
open TestFunctions
theorem supDist_le_norm_sub (x y : EuclideanFourSpace) : supDist x y ≤ ‖x - y‖ := by
  rw [← dist_eq_norm]; exact ciSup_le fun a => by simpa only [Real.dist_eq] using PiLp.dist_apply_le x y a
theorem supTestFamilyIsTestFamily (k : ℕ) (R d : ℝ) (φ : Fin k → EuclideanFourSpace → ℝ)
    (h : IsSupTestFamily R d φ) : IsSeparatedLipschitzFamily (2 * R) d φ := by
  refine ⟨fun i => ?_, h.abs_le_one, fun i x hx => ?_, fun i j hij x hx y hy => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]; simpa using (h.lipschitz i x y).trans (supDist_le_norm_sub x y)
  · rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_two_mul_of_abs_le x R (h.abs_coord_le i x hx)
  · exact (h.le_supDist i j hij x hx y hy).trans (by rw [dist_eq_norm]; exact supDist_le_norm_sub x y)
end

namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)

theorem floor_le_coupling (j : ℕ) (hj : j ≤ S.data.windowLevel) : Λ.floor ≤ S.coupling j :=
  (S.towerAtCutoffOfPoint hj).le_flowCouplings le_rfl

theorem abs_coupling_succ_sub_le (j : ℕ) (hj : j ≤ S.data.windowLevel) :
    |S.coupling (j + 1) - S.coupling j| ≤ 2 * Λ.stepParams.B := by
  have st := S.storedStageOnFlow hj
  have h : |(S.tower.stage j).nextCoupling - (S.tower.stage j).coupling| ≤ 2 * Λ.table.B := st.onFamily.abs_sub_le
  rwa [st.nextCoupling_eq, st.coupling_eq] at h

theorem abs_coupling_sub_le (u v : ℕ) (huv : u ≤ v) (hv : v ≤ S.data.windowLevel) :
    |S.coupling v - S.coupling u| ≤ 2 * Λ.stepParams.B * ((v : ℝ) - (u : ℝ)) := by
  rw [← Nat.cast_sub huv]
  exact ResponseInTheExpansion.abs_sub_le_mul_nat_sub_of_succ_le _ huv
    (fun i _ hi => S.abs_coupling_succ_sub_le i (hi.le.trans hv))

end MomentPoint

open TorusLumps WeightedResponses in
def liveStatesStatement : Prop := ForAllPoints fun Λ _ _ _ S => ∀ u ≤ S.data.windowLevel,
    ∀ (n : ℕ) [NeZero n], IsBlockTorusSide Λ.stepParams n → ∀ᵐ w ∂(S.law u n), IsLiveState Λ.stepParams
    (S.tower.stage u).coupling (S.tower.stage u).labelWeight (S.state u n w).1 (S.state u n w).2.1 (S.state u n w).2.2

/-- Separation gives both an exact centered moment and an error estimate on the same law. -/
def separatedBlock {Λ : MomentParameters} (S : MomentPoint Λ) (B : Finset (Fin Λ.k)) (C : ℝ) : Prop :=
  let t := S.lastSeparated
  let F := WeightedResponses.conditionalCenteredProduct S.tower S.β S.coeff t (S.levelSide t)
    (fun i => S.weight i _) B S.kappaAtLast
  (∫ w, bottomProduct S.kappaAtLast B S w ∂(S.stageLaw t)) = (∫ w, F w ∂(S.stageLaw t)) ∧
    ∀ᵐ w ∂(S.stageLaw t), |F w - responseProduct B S w| ≤ C * ∏ i ∈ B, S.meanScore t (S.levelSide t) i (S.atStage t w)
def productApproxAtLastSeparatedStatement : Prop := ForAllPoints fun Λ _ _ X₀ S => ∀ B : Finset (Fin Λ.k),
    ∃ err, separatedBlock S B err ∧ (X₀ ≤ S.scaleCoupling → err ≤ S.scaleCoupling ^ (-(12 : ℝ)))

section
open WeightedResponses
def weightsSitesBelowScaleStatement : Prop := ForAllPoints fun Λ C _ _ S => ∀ u ≤ S.data.scaleLevel, ∀ i : Fin Λ.k,
    weightNorm Λ.stepParams.side u (S.weight i (fineSide Λ.stepParams.side u (S.levelSide u))) ≤ 1 ∧
      ((S.data.supportSites Λ.stepParams.side u i).card : ℝ) ≤
        C 0 * (Λ.stepParams.side : ℝ) ^ (4 * (S.data.scaleLevel - u))

abbrev scaleWindowBounds {Λ : MomentParameters} (S : MomentPoint Λ) (C : ℝ) : Prop :=
  (Λ.stepParams.side : ℝ) ^ (-(S.logIndex : ℝ) / 4) ≤ S.scaleCoupling⁻¹ ∧
  4 * (S.logIndex : ℝ) ≤ (S.data.windowLevel : ℝ) - (S.data.scaleLevel : ℝ) ∧
  C * Real.log S.scaleCoupling ≤ S.scaleCoupling / 2 ∧ S.lastSeparated + 2 * S.logIndex + 3 ≤ S.data.windowLevel ∧
  ∀ u, S.lastSeparated ≤ u → u ≤ S.lastSeparated + 2 * S.logIndex + 3 →
    |S.coupling u - S.scaleCoupling| ≤ C * Real.log S.scaleCoupling ∧ S.scaleCoupling ^ 4 ≤ (S.levelSide u : ℝ)

abbrev scaleWindowAtPoint (Λ : MomentParameters) (C : ℕ → ℝ) (_c X₀ : ℝ) (S : MomentPoint Λ) : Prop :=
  X₀ ≤ S.scaleCoupling → scaleWindowBounds S (C 0)

def scaleWindowStatement : Prop := ForAllPoints scaleWindowAtPoint
end

noncomputable section
open Cumulants.OrderedPartitionRecursion
section
open Finset
section Polynomials
open MvPolynomial Matrix
variable {σ : Type} [Fintype σ] [DecidableEq σ]
namespace GaussianSquareCalculus
def halfQuadraticForm (P : Matrix σ σ ℝ) : MvPolynomial σ ℝ := C (1 / 2) * ∑ a, ∑ b, C (P a b) * (X a * X b)
lemma pderiv_halfQuadraticForm {Q : Matrix σ σ ℝ} (hQ : Q.IsSymm) (c : σ) :
    pderiv c (halfQuadraticForm Q) = ∑ b, C (Q c b) * X b := by
  rw [halfQuadraticForm, pderiv_C_mul]; simp only [map_sum, pderiv_C_mul]
  simp only [pderiv_mul, pderiv_X, Pi.single_apply, mul_add,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_add_distrib]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e : ∑ a, C (Q a c) * X a = ∑ a, C (Q c a) * X a := Finset.sum_congr rfl fun a _ => by rw [hQ.apply a c]
  rw [e, ← two_mul, show (2 : MvPolynomial σ ℝ) = C 2 by simp [map_ofNat], ← mul_assoc, ← C_mul]; norm_num
end GaussianSquareCalculus
open GaussianSquareCalculus
lemma pderiv_finset_prod (c : σ) {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    pderiv c (∏ j ∈ S, f j) = ∑ j ∈ S, pderiv c (f j) * ∏ l ∈ S.erase j, f l :=
  Cumulants.OrderedPartitionRecursion.derivation_prod (pderiv c) S f
variable (E : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
lemma GaussianSquareCalculus.map_C_mul (r : ℝ) (H : MvPolynomial σ ℝ) : E (C r * H) = r * E H := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
variable (G : Matrix σ σ ℝ) (hE : ∀ a H, E (X a * H) = ∑ c, G a c * E (pderiv c H))
include hE in
private lemma map_halfQuadraticForm_mul (P : Matrix σ σ ℝ) (F : MvPolynomial σ ℝ) : E (halfQuadraticForm P * F) =
    (1 / 2) * (P * G).trace * E F + (1 / 2) * ∑ a, ∑ c, (P * G) a c * E (X a * pderiv c F) := by
  have h1 (a b) : E (C (P a b) * (X a * X b) * F) = P a b * (G b a * E F + ∑ c, G b c * E (X a * pderiv c F)) := by
    have e : (C (P a b) * (X a * X b) * F : MvPolynomial σ ℝ) = C (P a b) * (X b * (X a * F)) := by ring
    rw [e, map_C_mul, hE]
    simp only [pderiv_mul, map_add, mul_add, Finset.sum_add_distrib]; congr 2
    simp only [pderiv_X, Pi.single_apply, ite_mul, one_mul, zero_mul, apply_ite E,
      map_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [halfQuadraticForm, mul_assoc, map_C_mul]
  simp only [Finset.sum_mul, map_sum, h1, mul_add, Finset.sum_add_distrib]; congr 1
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  · congr 1; refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
private lemma halfQuadraticForm_mul_eq (P Q : Matrix σ σ ℝ) :
    halfQuadraticForm (P * Q) = C (1 / 2) * ∑ a, ∑ c, C (P a c) * (X a * ∑ b, C (Q c b) * X b) := by
  rw [halfQuadraticForm]; congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [C_mul, mul_assoc, mul_left_comm]
variable {ι : Type} [DecidableEq ι] (Q : ι → Matrix σ σ ℝ)
include hE in
private lemma map_halfQuadraticForm_mul_prod_step (hQ : ∀ i, (Q i).IsSymm) (P : Matrix σ σ ℝ) (S : Finset ι) : E
    (halfQuadraticForm P * ∏ j ∈ S, halfQuadraticForm (Q j)) = (1 / 2) * (P * G).trace * E (∏ j ∈ S, halfQuadraticForm
    (Q j)) + ∑ j ∈ S, E (halfQuadraticForm (P * G * Q j) * ∏ l ∈ S.erase j, halfQuadraticForm (Q l)) := by
  rw [map_halfQuadraticForm_mul E G hE]; congr 1
  simp only [pderiv_finset_prod, pderiv_halfQuadraticForm (hQ _)]
  have step (j) : E (halfQuadraticForm (P * G * Q j) * ∏ l ∈ S.erase j, halfQuadraticForm (Q l)) = (1 / 2) *
    ∑ a, ∑ c, (P * G) a c * E (X a * ((∑ b, C (Q j c b) * X b) * ∏ l ∈ S.erase j, halfQuadraticForm (Q l))) := by
    rw [halfQuadraticForm_mul_eq, mul_assoc, map_C_mul]
    simp only [Finset.sum_mul, map_sum, mul_assoc, map_C_mul]
  simp only [step, ← Finset.mul_sum]; congr 1; simp only [Finset.mul_sum, map_sum]
  exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
private abbrev orderedTraceSum {τ κ : Type} [Fintype τ] [DecidableEq τ] [DecidableEq κ]
    (Q : κ → Matrix τ τ ℝ) := Cumulants.OrderedPartitionRecursion.orderedTraceSum (3 / 2) Q
end Polynomials
end
open GaussianSquareCalculus
section
open Finset Matrix
variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {m : ℕ}
private def cyclicTrace {n : ℕ} (R : Fin n → Matrix τ τ ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((List.ofFn fun c : Fin n => R (σ c)).prod).trace
private theorem orderedTraceSum_eq_cyclic {n : ℕ} [NeZero n] (hn : 2 ≤ n) (R : Fin n → Matrix τ τ ℝ)
    (hR : ∀ σ, cyclicTrace R ((Equiv.neg (Fin n)).trans σ) = cyclicTrace R σ) :
    orderedTraceSum R (R 0) (Finset.univ.erase 0) = 3 * (if n = 2 then 1 / 2 else 1) *
        ∑ σ ∈ CyclicFormula.unorientedCyclicOrders n, cyclicTrace R σ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show orderedTraceSum R (R 0) (Finset.univ.erase 0) =
    (3 / 2) * ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0),
      cyclicTrace R σ from Cumulants.OrderedPartitionRecursion.orderedTraceSum_univ_erase_zero _ R]
  by_cases h2 : m + 1 = 2
  · obtain rfl : m = 1 := by omega
    rw [if_pos h2]
    simp only [CyclicFormula.unorientedCyclicOrders, show (-1 : Fin (1 + 1)) = 1 by rfl, le_refl, and_true]; ring
  · rw [if_neg h2, mul_one]
    have hne : (1 : Fin (m + 1)) ≠ -1 := by
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
      intro he; have := congrArg Fin.val he
      simp only [Fin.val_one, Fin.coe_neg_one] at this; omega
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0)
      (fun σ => σ 1 ≤ σ (-1)) (cyclicTrace R)
    have hcyc : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0).filter
        (fun σ => σ 1 ≤ σ (-1)) = CyclicFormula.unorientedCyclicOrders (m + 1) := by
      rw [Finset.filter_filter]; rfl
    have hother : ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => σ 0 = 0).filter (fun σ =>
      ¬ σ 1 ≤ σ (-1)), cyclicTrace R σ = ∑ σ ∈ CyclicFormula.unorientedCyclicOrders (m + 1), cyclicTrace R σ := by
      refine Finset.sum_equiv (Equiv.mulRight (Equiv.neg (Fin (m + 1)))) ?_ fun σ _ => (hR σ).symm
      intro σ
      simp only [CyclicFormula.unorientedCyclicOrders, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.neg_apply, neg_zero, neg_neg, not_le]
      exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h (σ.injective.ne hne.symm)⟩
    rw [← hsplit, hcyc, hother]; ring
namespace GaussianSquareCalculus
def threeCopies (r : Matrix τ τ ℝ) : Matrix (τ × Fin 3) (τ × Fin 3) ℝ := Matrix.blockDiagonal fun _ => r
private lemma threeCopies_isSymm {r : Matrix τ τ ℝ} (h : r.IsSymm) : (threeCopies r).IsSymm := by
  rw [Matrix.IsSymm, threeCopies, Matrix.blockDiagonal_transpose, h.eq]
private lemma threeCopies_mul (P Q : Matrix τ τ ℝ) : threeCopies P * threeCopies Q = threeCopies (P * Q) :=
  (Matrix.blockDiagonal_mul (fun _ : Fin 3 => P) (fun _ => Q)).symm
end GaussianSquareCalculus
end
open Finset MvPolynomial Matrix
section GaussianLaw
variable {k : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
lemma _root_.YangMills.SharedProofs.jointCumulant_map {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ν : Measure Ω} {T : Ω → Ω'} (hT : Measurable T) {X : Fin k → Ω' → ℝ} (hX : ∀ i, Measurable (X i)) :
    jointCumulant (ν.map T) X = jointCumulant ν (fun i ω => X i (T ω)) := by
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1; refine Finset.prod_congr rfl fun J _ => ?_
  rw [integral_map hT.aemeasurable (Finset.measurable_prod _ (fun i _ => hX i)).aestronglyMeasurable]
private lemma eval_halfQuadraticForm (w : σ → ℝ) (P : Matrix σ σ ℝ) :
    MvPolynomial.eval w (halfQuadraticForm P) = (1 / 2) * (w ⬝ᵥ P *ᵥ w) := by
  simp only [halfQuadraticForm, map_mul, map_sum, eval_C, eval_X, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
private lemma eval_threeCopies {τ : Type} [Fintype τ] [DecidableEq τ] (W : Fin 3 → τ → ℝ) (R : Matrix τ τ ℝ) :
    MvPolynomial.eval (fun p : τ × Fin 3 => W p.2 p.1) (halfQuadraticForm (threeCopies R)) =
      ∑ e : Fin 3, MvPolynomial.eval (W e) (halfQuadraticForm R) := by
  simp only [eval_halfQuadraticForm, ← Finset.mul_sum]; congr 1
  simp only [dotProduct, mulVec, Fintype.sum_prod_type_right, threeCopies, Matrix.blockDiagonal_apply]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1; simp
/-- Apply Stein's identity directly with the actual covariance. Each closed
cycle has one free colour, contributing a factor of three to its trace. -/
theorem gaussianQuadraticCumulant [NeZero k] (hk : 2 ≤ k)
    (G : Matrix σ σ ℝ) (Q : Fin k → Matrix σ σ ℝ) (hQ : ∀ i, (Q i).IsSymm)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (z : Ω → σ × Fin 3 → ℝ) (E : MvPolynomial (σ × Fin 3) ℝ →ₗ[ℝ] ℝ) (he : ∀ P, E P = ∫ ω, MvPolynomial.eval (z ω) P ∂ν)
    (hs : ∀ a P, E (X a * P) = ∑ c, threeCopies G a c * E (pderiv c P)) (hrev : ∀ π : Equiv.Perm (Fin k),
      Matrix.trace (List.ofFn fun c : Fin k => Q (π (-c)) * G).prod =
      Matrix.trace (List.ofFn fun c : Fin k => Q (π c) * G).prod) :
    jointCumulant ν (fun i ω => ∑ e : Fin 3, (1 / 2) * ((fun a => z ω (a, e)) ⬝ᵥ (Q i).mulVec fun a => z ω (a, e))) =
      3 * (if k = 2 then 1 / 2 else 1) * ∑ π ∈ CyclicFormula.unorientedCyclicOrders k,
        Matrix.trace (List.ofFn fun c : Fin k => Q (π c) * G).prod := by
  let F i := halfQuadraticForm (threeCopies (Q i))
  have hM (J : Finset (Fin k)) : ∫ ω, ∏ i ∈ J, ∑ e : Fin 3, (1 / 2) *
      ((fun a => z ω (a, e)) ⬝ᵥ (Q i).mulVec fun a => z ω (a, e)) ∂ν = E (∏ i ∈ J, F i) := by
    rw [he]; refine integral_congr_ae (ae_of_all ν fun ω => ?_)
    simp only [map_prod]
    exact Finset.prod_congr rfl fun i _ => by
      simpa only [F, eval_halfQuadraticForm] using (eval_threeCopies (fun e a => z ω (a, e)) (Q i)).symm
  have hE1 : E 1 = 1 := by simp [he]
  simp only [jointCumulant, hM]; refine Eq.trans ?_ (orderedTraceSum_eq_cyclic hk (fun i => Q i * G) hrev)
  refine Cumulants.OrderedPartitionRecursion.cumulant_eq_orderedTrace (3 / 2) (fun i => Q i * G)
    (fun S => E (∏ j ∈ S, F j)) (fun P S => E (halfQuadraticForm (threeCopies P) * ∏ j ∈ S, F j))
    (fun P => P * G) (fun P j => P * G * Q j) (fun _ _ => Matrix.mul_assoc _ _ _) ?_
    (by simpa using hE1) 0 (Q 0) ?_ (Finset.mem_univ _)
  · intro P S
    have h := map_halfQuadraticForm_mul_prod_step E (threeCopies G) hs
      (fun i => threeCopies (Q i)) (fun i => threeCopies_isSymm (hQ i)) (threeCopies P) S
    simp only [threeCopies_mul] at h; unfold F
    rw [h]; congr 2; rw [threeCopies, Matrix.trace_blockDiagonal]
    simp <;> ring
  · exact fun S hi => congrArg E (Finset.mul_prod_erase S F hi).symm
end GaussianLaw
end

set_option linter.unusedSectionVars false
noncomputable section
section GaussianStep
variable {Ω ι : Type} [Fintype ι]
def gaussianStepQuadratic (S : Matrix ι ι ℝ) (W : Ω → ℝ) (l : Ω → ι → ℝ) (c : ℝ) (x : Ω × EuclideanSpace ℝ ι) : ℝ :=
  W x.1 + c + ∑ b, l x.1 b * x.2 b + (1 / 2) * ∑ b, ∑ b', S b b' * x.2 b * x.2 b'
def gaussianStepGradient (S : Matrix ι ι ℝ) (l : Ω → ι → ℝ) (b : ι) (x : Ω × EuclideanSpace ℝ ι) : ℝ :=
  l x.1 b + ∑ b', S b b' * x.2 b'
end GaussianStep
namespace GaussianStepCumulant
open GaussianSquareCalculus YangMills.Construction.Cumulants.OrderedPartitionRecursion
section Polys
open MvPolynomial Matrix
open scoped MatrixOrder
variable {σ : Type} [Fintype σ] [DecidableEq σ]
private def gaussianPolynomialIntegral (G : Matrix σ σ ℝ) (hG : G.PosSemidef) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun P := ∫ x : EuclideanSpace ℝ σ, eval (fun i => x i) P ∂(multivariateGaussian 0 G)
  map_add' P Q := by
    simp only [map_add]
    exact integral_add ((MomentMethod.integrable_and_stein_eval_multivariateGaussian G hG).1 P)
      ((MomentMethod.integrable_and_stein_eval_multivariateGaussian G hG).1 Q)
  map_smul' r P := by simp [smul_eval, integral_const_mul]
variable (G : Matrix σ σ ℝ)
private def centeredQuadPoly (l : σ → ℝ) (S : Matrix σ σ ℝ) : MvPolynomial σ ℝ :=
  ∑ b, C (l b) * X b + halfQuadraticForm S - C ((1 / 2) * (S * G).trace)
private def halfGradPoly (l : σ → ℝ) (S : Matrix σ σ ℝ) (b : σ) : MvPolynomial σ ℝ :=
  C (l b) + C (1 / 2) * ∑ b', C (S b b') * X b'
private def gradPoly (l : σ → ℝ) (S : Matrix σ σ ℝ) (b : σ) : MvPolynomial σ ℝ := C (l b) + ∑ b', C (S b b') * X b'
private lemma pderiv_linear (l : σ → ℝ) (c : σ) : pderiv c (∑ b, C (l b) * X b : MvPolynomial σ ℝ) = C (l c) := by
  simp only [map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
private lemma pderiv_centeredQuadPoly {S : Matrix σ σ ℝ} (hS : S.IsSymm) (l : σ → ℝ) (c : σ) :
    pderiv c (centeredQuadPoly G l S) = gradPoly l S c := by
  rw [centeredQuadPoly, map_sub, map_add, pderiv_halfQuadraticForm hS, pderiv_linear, gradPoly, pderiv_C, sub_zero]
variable (E : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hE : ∀ b F, E (X b * F) = ∑ c, G b c * E (pderiv c F))
include hE in
private lemma linearMap_centeredQuadPoly_mul (l : σ → ℝ) {S : Matrix σ σ ℝ} (hS : S.IsSymm) (F : MvPolynomial σ ℝ) :
    E (centeredQuadPoly G l S * F) = ∑ b, ∑ c, G b c * E (halfGradPoly l S b * pderiv c F) := by
  -- Centering cancels the trace in the quadratic integration by parts formula.
  rw [centeredQuadPoly, sub_mul, add_mul, map_sub, map_add, map_C_mul,
    map_halfQuadraticForm_mul E G hE, add_left_comm, add_sub_cancel_left]
  have hlin b : E (C (l b) * X b * F) = ∑ c, G b c * (l b * E (pderiv c F)) := by
    rw [mul_assoc, map_C_mul, hE, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  simp only [Finset.sum_mul, map_sum, hlin]
  simp only [halfGradPoly, add_mul, map_add, mul_assoc, Finset.sum_mul, map_sum,
    map_C_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hS.apply b a]; ring
private lemma integral_centeredQuadPoly_mul_prod {k : ℕ} (hG : G.PosSemidef) (l : σ → ℝ)
    {S : Matrix σ σ ℝ} (hS : S.IsSymm) (U : Finset (Fin k)) (P : Fin k → MvPolynomial σ ℝ)
    (D : Fin k → σ → MvPolynomial σ ℝ) (hD : ∀ j c, pderiv c (P j) = D j c) : ∫ η, eval (fun b => η b)
    (centeredQuadPoly G l S * ∏ j ∈ U, P j) ∂(multivariateGaussian 0 G) = ∑ j ∈ U, ∑ b, ∑ c, G b c *
    ∫ η, eval (fun b => η b) (halfGradPoly l S b * D j c * ∏ m ∈ U.erase j, P m) ∂(multivariateGaussian 0 G) := by
  change gaussianPolynomialIntegral G hG _ = _
  rw [linearMap_centeredQuadPoly_mul G (gaussianPolynomialIntegral G hG)
    (MomentMethod.integrable_and_stein_eval_multivariateGaussian G hG).2 l hS]
  simp only [MomentLaw.pderiv_finset_prod, hD, Finset.mul_sum, map_sum]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 2
  simp only [mul_assoc] <;> rfl
end Polys
open FiniteProductMoments

lemma moment_prod {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} {J : Finset α} {f : α → Ω → ℝ} {B : α → ℝ}
    (hf : ∀ j ∈ J, HasLpBound μ k (f j) (B j)) (hJ : J.card ≤ k) : Integrable (fun x => ∏ j ∈ J, f j x) μ ∧
      |∫ x, ∏ j ∈ J, f j x ∂μ| ≤ ∏ j ∈ J, B j := by
  have hm (j) (hj : j ∈ J) := (hf j hj).2.1.aestronglyMeasurable
  have hB (j) (hj : j ∈ J) := (hf j hj).1
  have h : ∫⁻ x, ‖∏ j ∈ J, f j x‖ₑ ∂μ ≤ ENNReal.ofReal (∏ j ∈ J, B j) := by
    rw [ENNReal.ofReal_prod_of_nonneg hB]
    have hp := (lintegral_prod_le_eLpNorm μ J hJ f hm).trans (Finset.prod_le_prod fun j hj => (hf j hj).2.2)
    simpa only [Real.enorm_eq_ofReal_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)] using hp
  refine ⟨⟨Finset.aestronglyMeasurable_fun_prod _ hm,
    hasFiniteIntegral_iff_enorm.2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg hB)).1
  simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm _).trans h

section Blocks
variable {k : ℕ} {Ω E ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι] [DecidableEq ι]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {γ : Measure E} [IsProbabilityMeasure γ]

private lemma moment_update {μ : Measure Ω} {P : Fin k → Ω → ℝ} {B : Fin k → ℝ}
    {f : Ω → ℝ} {a : ℝ} (i : Fin k) (hf : HasLpBound μ k f a) (hP : ∀ j, HasLpBound μ k (P j) (B j))
    (j : Fin k) : HasLpBound μ k (Function.update P i f j) (Function.update B i a j) := by
  by_cases h : j = i
  · simpa only [h, Function.update_self] using hf
  · simpa only [Function.update_of_ne h] using hP j
private lemma moment_product {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Fin k → Ω → ℝ} {B : Fin k → ℝ}
    (J : Finset (Fin k)) (hP : ∀ j, HasLpBound μ k (P j) (B j)) :
    Integrable (∏ j ∈ J, P j) μ ∧ |∫ x, (∏ j ∈ J, P j) x ∂μ| ≤ ∏ j ∈ J, B j := by
  rw [Finset.prod_fn]; exact moment_prod (fun j _ => hP j) (by simpa using Finset.card_le_univ J)
private lemma abs_integral_switch_le (T : Ω × E → ℝ) (P : Fin k → Ω × E → ℝ)
    (U : ι → Ω × E → ℝ) (V : Fin k → ι → Ω × E → ℝ) (G : ι → ι → ℝ)
    (τ ε : ℝ) (w : Fin k → ι → ℝ) (hτ : 1 ≤ τ) (hε₀ : 0 ≤ ε) (hw : ∀ j b, 0 ≤ w j b)
    (J : Finset (Fin k)) (i : Fin k) (hi : i ∈ J) (R : Finset (Fin k)) (hR : R ⊆ J.erase i)
    (sT : HasLpBound (ρ.prod γ) k T (τ + τ)) (sP : ∀ j, HasLpBound (ρ.prod γ) k (P j) τ)
    (sU : ∀ b, HasLpBound (ρ.prod γ) k (U b) (w i b)) (sV : ∀ j b, HasLpBound (ρ.prod γ) k (V j b) (w j b))
    (hε : ∀ j, i ≠ j → ∑ b, ∑ c, w i b * |G b c| * w j c ≤ ε) (stein : ∀ ξ : Ω,
      ∫ η, T (ξ, η) * ∏ l ∈ J.erase i, P l (ξ, η) ∂γ = ∑ j ∈ R, ∑ b, ∑ c, G b c * ∫ η, U b (ξ, η) * V j c (ξ, η) *
          ∏ l ∈ (J.erase i).erase j, P l (ξ, η) ∂γ) :
    Integrable (fun x => T x * ∏ l ∈ J.erase i, P l x) (ρ.prod γ) ∧
    |∫ x, T x * ∏ l ∈ J.erase i, P l x ∂(ρ.prod γ)| ≤ (k : ℝ) * (ε * τ ^ J.card) := by
  classical
  have hI : Integrable (fun x => T x * ∏ l ∈ J.erase i, P l x) (ρ.prod γ) := by
    have h := (moment_product J (moment_update (B := fun _ => τ) i sT sP)).1
    rwa [Finset.prod_update_of_mem hi, Finset.sdiff_singleton_eq_erase, Finset.prod_fn] at h
  refine ⟨hI, ?_⟩; let H := fun j b c x => U b x * V j c x * ∏ l ∈ (J.erase i).erase j, P l x
  have hH (j) (hj : j ∈ R) (b c : ι) : Integrable (H j b c) (ρ.prod γ) ∧
      |∫ x, H j b c x ∂(ρ.prod γ)| ≤ w i b * w j c * τ ^ J.card := by
    have h := moment_product J (moment_update i (sU b) (moment_update (B := fun _ => τ) j (sV j c) sP))
    simp only [Finset.prod_update_of_mem hi, Finset.sdiff_singleton_eq_erase,
      Finset.prod_update_of_mem (hR hj), Finset.prod_const] at h
    rw [← mul_assoc (U b), Finset.prod_fn] at h; refine ⟨h.1, h.2.trans ?_⟩; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hτ (Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
      (mul_nonneg (hw i b) (hw j c))
  have hmain : ∫ x, T x * ∏ l ∈ J.erase i, P l x ∂(ρ.prod γ) =
      ∑ j ∈ R, ∑ b, ∑ c, G b c * ∫ x, H j b c x ∂(ρ.prod γ) := by
    have hc (j) (hj : j ∈ R) (b c) := (hH j hj b c).1.integral_prod_left.const_mul (G b c)
    have hb (j) (hj : j ∈ R) (b) := integrable_finsetSum Finset.univ fun c _ => hc j hj b c
    rw [integral_prod _ hI]; simp only [stein]
    rw [integral_finsetSum R fun j hj => integrable_finsetSum Finset.univ fun b _ => hb j hj b]
    refine Finset.sum_congr rfl fun j hj => ?_; rw [integral_finsetSum Finset.univ fun b _ => hb j hj b]
    refine Finset.sum_congr rfl fun b _ => ?_; rw [integral_finsetSum Finset.univ fun c _ => hc j hj b c]
    exact Finset.sum_congr rfl fun c _ => by rw [integral_const_mul, integral_prod _ (hH j hj b c).1]
  rw [hmain]
  have hjBound (j) (hj : j ∈ R) : |∑ b, ∑ c, G b c * ∫ x, H j b c x ∂(ρ.prod γ)| ≤ ε * τ ^ J.card := by
    calc
      |∑ b, ∑ c, G b c * ∫ x, H j b c x ∂(ρ.prod γ)| ≤ ∑ b, ∑ c, |G b c| * (w i b * w j c * τ ^ J.card) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hH j hj b c).2 (abs_nonneg _)
      _ = (∑ b, ∑ c, w i b * |G b c| * w j c) * τ ^ J.card := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      _ ≤ _ := by
        gcongr
        exact hε j (Finset.ne_of_mem_erase (hR hj)).symm
  have hRk : (R.card : ℝ) ≤ k := by exact_mod_cast (show R.card ≤ k by simpa using Finset.card_le_univ R)
  calc
    |∑ j ∈ R, ∑ b, ∑ c, G b c * ∫ x, H j b c x ∂(ρ.prod γ)| ≤ ∑ j ∈ R, ε * τ ^ J.card :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hjBound)
    _ = (R.card : ℝ) * (ε * τ ^ J.card) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hRk (by positivity)
end Blocks
-- Main
open MvPolynomial Matrix
open scoped MatrixOrder
private lemma abs_integral_pow_le_integral {E : Type} [MeasurableSpace E] {γ : Measure E}
    [IsProbabilityMeasure γ] {f : E → ℝ} {k : ℕ} (hf : Integrable f γ) (hk : Integrable (fun η => |f η| ^ k) γ) :
    |∫ η, f η ∂γ| ^ k ≤ ∫ η, |f η| ^ k ∂γ := by
  have h := (convexOn_pow (𝕜 := ℝ) k).map_integral_le (f := fun η => |f η|) (μ := γ)
    (continuous_pow k).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun η => Set.mem_Ici.2 (abs_nonneg _)) hf.abs hk
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs) k).trans h
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
def gaussianStepConstant (k : ℕ) : ℝ := ∑ π : Finpartition (Finset.univ : Finset (Fin k)),
    ((π.parts.card - 1).factorial : ℝ) * (π.parts.card : ℝ) * (k : ℝ) ^ 2
lemma gaussianStepConstant_nonneg (k : ℕ) : 0 ≤ gaussianStepConstant k := Finset.sum_nonneg fun _ _ => by positivity
theorem abs_jointCumulant_sub_le {k : ℕ} (hk : 2 ≤ k) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (G : Matrix ι ι ℝ) (S : Fin k → Matrix ι ι ℝ) (W : Fin k → Ω → ℝ) (l : Fin k → Ω → ι → ℝ)
    (c : Fin k → ℝ) (w : Fin k → ι → ℝ) (A ε : ℝ)
    (hG : G.PosSemidef) (hS : ∀ i, (S i).IsSymm) (hA : 1 ≤ A) (hw : ∀ i b, 0 ≤ w i b)
    (sΦ : ∀ i, HasLpBound (ρ.prod (multivariateGaussian 0 G)) k (gaussianStepQuadratic (S i) (W i) (l i) (c i)) A)
    (sV : ∀ i b, HasLpBound (ρ.prod (multivariateGaussian 0 G)) k (gaussianStepGradient (S i) (l i) b) (w i b))
    (hε : ∀ i j, i ≠ j → ∑ b, ∑ b', w i b * |G b b'| * w j b' ≤ ε) :
    |jointCumulant (ρ.prod (multivariateGaussian 0 G)) (fun i => gaussianStepQuadratic (S i) (W i) (l i) (c i)) -
        jointCumulant ρ W| ≤ gaussianStepConstant k * A ^ k * ε := by
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = multivariateGaussian (0 : EuclideanSpace ℝ ι) G := ⟨_, rfl⟩; rw [← hγ] at sΦ sV ⊢
  haveI : IsProbabilityMeasure γ := hγ ▸ inferInstance
  have hk0 : k ≠ 0 := by omega
  have hk1 : 1 ≤ k := by omega
  have hε₀ : 0 ≤ ε := by
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    refine le_trans ?_ (hε _ _ h01)
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (hw _ b) (abs_nonneg _)) (hw _ c)
  let Tf : Fin k → Ω × EuclideanSpace ℝ ι → ℝ := fun i x => eval (fun b => x.2 b) (centeredQuadPoly G (l i x.1) (S i))
  let Uf : Fin k → ι → Ω × EuclideanSpace ℝ ι → ℝ := fun i b x => eval (fun b => x.2 b) (halfGradPoly (l i x.1) (S i) b)
  let Vf : Fin k → ι → Ω × EuclideanSpace ℝ ι → ℝ := fun i b => gaussianStepGradient (S i) (l i) b
  have hVe (i) (b) (x) : eval (fun b => x.2 b) (gradPoly (l i x.1) (S i) b) = Vf i b x := by
    simp [gradPoly, Vf, gaussianStepGradient]
  have hUe (i) (b) (x) : Uf i b x = (1 / 2) * (Vf i b x + l i x.1 b) := by
    simp only [Uf, Vf, halfGradPoly, gaussianStepGradient, map_add, map_mul, map_sum, eval_C, eval_X]; ring
  have hTe (i) (x) : Tf i x = ∑ b, l i x.1 b * x.2 b + (1 / 2) * ∑ b, ∑ b', S i b b' * x.2 b * x.2 b' -
      (1 / 2) * (S i * G).trace := by
    simp only [Tf, centeredQuadPoly, halfQuadraticForm, map_sub, map_add, map_mul, map_sum, eval_C, eval_X, mul_assoc]
  obtain ⟨n, hn⟩ : ∃ n : Fin k → ℝ, n = fun i => c i + (1 / 2) * (S i * G).trace := ⟨_, rfl⟩
  let Y i ξ := W i ξ + n i; let X i := gaussianStepQuadratic (S i) (W i) (l i) (c i)
  have hX (i) (x) : X i x = Tf i x + Y i x.1 := by
    rw [hTe]; simp only [X, Y, hn, gaussianStepQuadratic]; ring
  have liftFst {g : Ω → ℝ} {B : ℝ} (h : HasLpBound ρ k g B) : HasLpBound (ρ.prod γ) k (fun x => g x.1) B :=
    ⟨h.1, h.2.1.comp_measurePreserving measurePreserving_fst,
      (eLpNorm_comp_measurePreserving h.2.1.aestronglyMeasurable measurePreserving_fst).trans_le h.2.2⟩
  -- Apply conditional Jensen to the quadratic and its gradient alike.
  have average {f : Ω × EuclideanSpace ℝ ι → ℝ} {g : Ω → ℝ} {B : ℝ}
      (hf : HasLpBound (ρ.prod γ) k f B) (he : ∀ ξ, ∫ η, f (ξ, η) ∂γ = g ξ) : HasLpBound ρ k g B := by
    have hi := hf.2.1.integrable (by exact_mod_cast hk1)
    have hg : AEMeasurable g ρ := funext he ▸ hi.integral_prod_left.aemeasurable
    have hv := hf.moment hk0
    have hpt : ∀ᵐ ξ ∂ρ, |g ξ| ^ k ≤ ∫ η, |f (ξ, η)| ^ k ∂γ := by
      filter_upwards [hi.prod_right_ae, hv.1.prod_right_ae] with ξ hξ hξk
      rw [← he]; exact abs_integral_pow_le_integral hξ hξk
    have hdom := hv.1.integral_prod_left
    have hint : Integrable (fun ξ => |g ξ| ^ k) ρ :=
      hdom.mono_nonneg (hg.norm.pow_const k).aestronglyMeasurable (ae_of_all _ fun _ => by positivity) hpt
    refine HasLpBound.of_moment hk0 hg.aestronglyMeasurable hf.1 hint ((integral_mono_ae hint hdom hpt).trans ?_)
    rw [← integral_prod (fun x => |f x| ^ k) hv.1]; exact hv.2
  have hVint (i) (b) (ξ) : ∫ η, Vf i b (ξ, η) ∂γ = l i ξ b := by
    rw [hγ]
    have e (η : EuclideanSpace ℝ ι) : Vf i b (ξ, η) = eval (fun b => η b) (gradPoly (l i ξ) (S i) b) :=
      (hVe i b (ξ, η)).symm
    simp only [e]
    have hc (a) : gaussianPolynomialIntegral G hG (MvPolynomial.X a) = 0 := by
      simpa [gaussianPolynomialIntegral, pderiv_one] using
        (MomentMethod.integrable_and_stein_eval_multivariateGaussian G hG).2 a 1
    change gaussianPolynomialIntegral G hG (gradPoly (l i ξ) (S i) b) = _
    simp only [gradPoly, map_add, map_sum, map_C_mul, hc, mul_zero, Finset.sum_const_zero, add_zero]
    simp [gaussianPolynomialIntegral]
  have sL (i) (b) : HasLpBound (ρ.prod γ) k (fun x => l i x.1 b) (w i b) := liftFst (average (sV i b) (hVint i b))
  have sU (i) (b) : HasLpBound (ρ.prod γ) k (Uf i b) (w i b) := by
    refine (((sV i b).add hk1 (sL i b)).const_mul (1 / 2)).congr_le (fun x => (hUe i b x).symm) ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; exact le_of_eq (by ring)
  have hT0 (i) (ξ) : ∫ η, Tf i (ξ, η) ∂γ = 0 := by
    have h := integral_centeredQuadPoly_mul_prod G hG (l i ξ) (hS i) (∅ : Finset (Fin k))
      (fun _ => 0) (fun _ _ => 0) (by simp)
    rw [← hγ] at h; simpa only [Finset.prod_empty, mul_one, Finset.sum_empty, Tf] using h
  have sY₀ (i) : HasLpBound ρ k (Y i) A := average (f := X i) (sΦ i) fun ξ => by
    have ht : Integrable (fun η => Tf i (ξ, η)) γ := by
      rw [hγ]
      exact (MomentMethod.integrable_and_stein_eval_multivariateGaussian G hG).1 (centeredQuadPoly G (l i ξ) (S i))
    simp only [hX]
    rw [integral_add ht (integrable_const _), hT0, zero_add, integral_const, probReal_univ, one_smul]
  have sY (i) := liftFst (sY₀ i)
  have sT (i) : HasLpBound (ρ.prod γ) k (Tf i) (A + A) := by
    refine ((sΦ i).add hk1 ((sY i).const_mul (-1))).congr_le (fun x => ?_) (by simp)
    change X i x + -1 * Y i x.1 = Tf i x; rw [hX]; ring
  have hJcard (J : Finset (Fin k)) : J.card ≤ k := by simpa using Finset.card_le_univ J
  have hshift : jointCumulant ρ W = jointCumulant ρ Y := by
    have h := jointCumulant_add_const (μ := ρ) hk Y (fun i => -n i) (fun a D =>
      (moment_prod (J := D) (f := fun j x => Y j x + a j) (B := fun j => A + |a j|)
        (fun j _ => (sY₀ j).add hk1 (HasLpBound.const hk0 (a j))) (hJcard D)).1)
    simpa [Y] using h
  rw [hshift]; obtain ⟨u, hu⟩ : ∃ u : Finset (Fin k) → ℝ, u = fun J => A ^ J.card := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = (k : ℝ) ^ 2 * ε := ⟨_, rfl⟩
  have mX (J : Finset (Fin k)) := moment_prod (J := J) (f := X) (B := fun _ => A) (fun j _ => sΦ j) (hJcard J)
  have ha (J : Finset (Fin k)) : |∫ x, ∏ i ∈ J, X i x ∂(ρ.prod γ)| ≤ u J := by
    simpa only [Finset.prod_const, hu] using (mX J).2
  have hb (J : Finset (Fin k)) : |∫ ξ, ∏ i ∈ J, Y i ξ ∂ρ| ≤ u J := by
    simpa only [Finset.prod_const, hu] using
      (moment_prod (J := J) (f := Y) (B := fun _ => A) (fun j _ => sY₀ j) (hJcard J)).2
  have hd (J : Finset (Fin k)) : |∫ x, ∏ i ∈ J, X i x ∂(ρ.prod γ) - ∫ ξ, ∏ i ∈ J, Y i ξ ∂ρ| ≤ w₀ * u J := by
    let P (i j : Fin k) : Ω × EuclideanSpace ℝ ι → ℝ :=
      if i < j then X j else fun x => Y j x.1
    let Δ (i : Fin k) (x : Ω × EuclideanSpace ℝ ι) := Tf i x * ∏ j ∈ J.erase i, P i j x
    have hswitch (i) (hi : i ∈ J) : Integrable (Δ i) (ρ.prod γ) ∧
        |∫ x, Δ i x ∂(ρ.prod γ)| ≤ (k : ℝ) * (ε * A ^ J.card) := by
      let R : Finset (Fin k) := (J.erase i).filter (i < ·)
      have hs (j) : HasLpBound (ρ.prod γ) k (P i j) A := by
        by_cases hj : i < j
        · simpa only [P, if_pos hj] using sΦ j
        · simpa only [P, if_neg hj] using sY j
      refine abs_integral_switch_le (ρ := ρ) (γ := γ) (Tf i) (P i) (Uf i) Vf (fun b c =>
        G b c) A ε w hA hε₀ hw J i hi R (Finset.filter_subset _ _) (sT i) hs (sU i) sV (hε i) (fun ξ => ?_)
      let F (j : Fin k) : MvPolynomial ι ℝ :=
        if i < j then centeredQuadPoly G (l j ξ) (S j) + C (Y j ξ) else C (Y j ξ)
      let D (j : Fin k) (c : ι) : MvPolynomial ι ℝ :=
        if i < j then gradPoly (l j ξ) (S j) c else 0
      have hD (j c) : pderiv c (F j) = D j c := by
        by_cases hj : i < j <;> simp [F, D, hj, pderiv_centeredQuadPoly G (hS j)]
      have hF (j) (η : EuclideanSpace ℝ ι) : eval (fun b => η b) (F j) = P i j (ξ, η) := by
        by_cases hj : i < j
        · simp only [F, if_pos hj, map_add, eval_C, P, hX]; rfl
        · simp [F, P, hj]
      have h := integral_centeredQuadPoly_mul_prod G hG (l i ξ) (hS i) (J.erase i) F D hD
      rw [← hγ] at h; simp only [map_mul, map_prod, hF] at h
      refine h.trans ((Finset.sum_subset (Finset.filter_subset (i < ·) _) ?_).symm.trans ?_)
      · intro j hj hjR
        have hji : ¬ i < j := fun hlt => hjR (Finset.mem_filter.mpr ⟨hj, hlt⟩); simp [D, hji]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hji : i < j := (Finset.mem_filter.mp hj).2; simp only [D, if_pos hji, fun c η => hVe j c (ξ, η), Uf]
    have hform (x) : (∏ i ∈ J, X i x) - (∏ i ∈ J, Y i x.1) = ∑ i ∈ J, Δ i x := by
      have he (i) : X i x - Tf i x = Y i x.1 := by rw [hX]; ring
      have hf := Finset.prod_sub_ordered J (fun i => X i x) (fun i => Tf i x)
      simp only [he] at hf; rw [hf, sub_sub_cancel]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hr : (J.erase i).filter (i < ·) = J.filter (i < ·) := by
        rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
      have hl : (J.erase i).filter (fun j => ¬ i < j) = J.filter (· < i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, not_lt]
        simp only [lt_iff_le_and_ne, and_assoc, and_left_comm, and_comm]
      simp only [Δ, P, ite_apply, Finset.prod_ite, hr, hl]; ring
    have hIY : Integrable (fun x : Ω × EuclideanSpace ℝ ι => ∏ i ∈ J, Y i x.1) (ρ.prod γ) := (moment_prod
      (J := J) (f := fun j (x : Ω × EuclideanSpace ℝ ι) => Y j x.1) (B := fun _ => A) (fun j _ => sY j) (hJcard J)).1
    have he : ∫ x, ∏ i ∈ J, Y i x.1 ∂(ρ.prod γ) = ∫ ξ, ∏ i ∈ J, Y i ξ ∂ρ := by
      rw [integral_fun_fst (fun ξ => ∏ i ∈ J, Y i ξ), probReal_univ, one_smul]
    rw [← he, ← integral_sub (mX J).1 hIY, integral_congr_ae (ae_of_all _ hform),
      integral_finsetSum _ fun i hi => (hswitch i hi).1]
    have hcard : (J.card : ℝ) ≤ k := by exact_mod_cast hJcard J
    calc
      |∑ i ∈ J, ∫ x, Δ i x ∂(ρ.prod γ)| ≤ ∑ _i ∈ J, (k : ℝ) * (ε * A ^ J.card) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (hswitch i hi).2)
      _ ≤ w₀ * u J := by
        rw [Finset.sum_const, nsmul_eq_mul, hw₀, hu]
        calc _ ≤ (k : ℝ) * ((k : ℝ) * (ε * A ^ J.card)) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  refine (FiniteProductEstimates.abs_factorial_product_sum_sub_le Finset.univ
    (fun π : Finpartition (Finset.univ : Finset (Fin k)) => π.parts) (fun J => ∫ x, ∏ i ∈ J, X i x ∂(ρ.prod γ))
    (fun J => ∫ ξ, ∏ i ∈ J, Y i ξ ∂ρ) u w₀ (fun _ _ J _ => ha J) (fun _ _ J _ => hb J) (fun _ _ J _ => hd J)).trans ?_
  rw [gaussianStepConstant, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun π _ => ?_
  have hsum : ∑ J ∈ π.parts, J.card = k := by simpa using π.sum_card_parts
  rw [show ∏ J ∈ π.parts, u J = A ^ k by rw [hu, Finset.prod_pow_eq_pow_sum, hsum], hw₀]
  exact le_of_eq (by ring)
end GaussianStepCumulant
end

/-- Both the product and the Gaussian error are tails of the same level sum.
At the last contributing level the cap on the support gap still dominates the range. -/
theorem sum_to_lastSeparated {Λ : MomentParameters} (cond : MomentConditions Λ)
    {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (N : ℕ) : ∃ C : ℝ, ∀ S : MomentPoint Λ, ∑ u ∈
    Finset.range S.lastSeparated, D * ((Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u)) ^ N * Real.exp
    (-(c * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u))) ≤ C * Real.exp (-(c / 2 * (S.range : ℝ))) := by
  have hf : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  have hL : (2 : ℝ) ≤ Λ.stepParams.side := by
    exact_mod_cast (le_trans (by norm_num) hf.L_ge : 2 ≤ Λ.stepParams.side)
  let C := D * ((N.factorial : ℝ) * (2 / c) ^ N) / (1 - Real.exp (-(c / 2)))
  have hC : 0 ≤ C := div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  refine ⟨C, fun S => ?_⟩; by_cases ht : S.lastSeparated = 0
  · rw [ht, Finset.range_zero, Finset.sum_empty]; positivity
  let Y := (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel + 1 - S.lastSeparated)
  have hsum := ResponseInTheExpansion.sum_pow_mul_exp_le D c Λ.stepParams.side Y N
    S.lastSeparated hD hc hL (one_le_pow₀ (by linarith))
  have hts := S.lastSeparated_le_scaleLevel
  refine le_trans ?_ (hsum.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))) hC))
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi; unfold Y
    rw [← pow_add, show S.data.scaleLevel + 1 - S.lastSeparated +
      (S.lastSeparated - 1 - i) = S.data.scaleLevel - i by omega]
  obtain ⟨u, hu⟩ : ∃ u, u + 1 = S.lastSeparated := ⟨S.lastSeparated - 1, by omega⟩
  have hrate : Λ.separationRate ≤ 1 := min_le_right _ _
  have hgap := S.separatedBelow_lastSeparated u (by omega); unfold MomentPoint.supportGap at hgap
  unfold Y; rw [show S.data.scaleLevel + 1 - S.lastSeparated = S.data.scaleLevel - u by omega]
  linarith only [hgap, Nat.cast_nonneg (α := ℝ) S.range, Nat.cast_nonneg (α := ℝ) (S.data.scaleLevel - u),
    mul_le_of_le_one_left (by positivity : 0 ≤ (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u)) hrate]

theorem MomentPoint.eq_levelSide_of_fineSide_eq {Λ : MomentParameters} (S : MomentPoint Λ)
    {u N : ℕ} (hu : u ≤ S.lastSeparated) (hN : WeightedResponses.fineSide Λ.stepParams.side u N =
      WeightedResponses.fineSide Λ.stepParams.side S.lastSeparated (S.levelSide S.lastSeparated)) :
    N = S.levelSide u := by
  have hs := S.lastSeparated_le
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (NeZero.pos Λ.stepParams.side) u)
  rw [← WeightedResponses.fineSide_eq, hN]
  simp only [WeightedResponses.fineSide_eq, MomentPoint.levelSide, LevelTestFunctions.LevelData.sideAt,
    mul_assoc, ← pow_add, Nat.sub_add_cancel hs, Nat.sub_add_cancel (hu.trans hs)]

/-- Use the same error as in the tower estimate, indexed by the chosen insertions. -/
noncomputable def lastSeparationError {Λ : MomentParameters} (S : MomentPoint Λ)
    {p : ℕ} (idx : Fin p → Fin Λ.k) (Cp : ℝ) : ℝ := TransfersOffTheWalk.separationError
    (p := p) Λ.stepParams Cp Λ.response.C₀ S.supportGap S.lastSeparated (S.levelSide S.lastSeparated)
    (fun i => FreeEnergies.fineWeight (barycentreFunction S (idx i)) _)
open ResponseInTheExpansion.LocalChainFloorsAux in
theorem separationError_lastSeparated {Λ : MomentParameters} (cond : MomentConditions Λ)
    (C₁ C₂ : ℕ → ℝ) (hC₁ : ∀ p, 0 ≤ C₁ p) (hS : ∀ S : MomentPoint Λ, ∀ u ≤ S.data.scaleLevel, ∀ i : Fin Λ.k,
      WeightedResponses.weightNorm Λ.stepParams.side u
          (S.weight i (WeightedResponses.fineSide Λ.stepParams.side u (S.levelSide u))) ≤ 1 ∧
        ((S.data.supportSites Λ.stepParams.side u i).card : ℝ) ≤
          C₂ 0 * (Λ.stepParams.side : ℝ) ^ (4 * (S.data.scaleLevel - u))) :
    ∃ X₀ ≥ Λ.floor, ∀ (S : MomentPoint Λ) (B : Finset (Fin Λ.k)) (idx : Fin B.card → Fin Λ.k),
      X₀ ≤ S.scaleCoupling → lastSeparationError S idx (C₁ B.card) ≤ S.scaleCoupling ^ (-(12 : ℝ)) := by
  have hf : Λ.stepParams.Admissible := cond.table.fits _ cond.floor
  have hK := cond.response Λ.floor
  let c := Λ.separationRate
  have hL : 0 < (Λ.stepParams.side : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hf.L_ge : 0 < Λ.stepParams.side)
  have hc : 0 < c := lt_min (div_pos cond.d_pos (by positivity)) one_pos
  have hC₀ : 0 ≤ Λ.response.C₀ := hK.C₀_eq.symm ▸ (by linarith [hf.a_ge, hK.N₀_nonneg, hK.Kc_ge])
  -- Sum at the actual number of insertions, then maximize just the threshold.
  suffices fixed : ∀ p : ℕ, ∃ X ≥ Λ.floor, ∀ (S : MomentPoint Λ) (idx : Fin p → Fin Λ.k),
      X ≤ S.scaleCoupling → lastSeparationError S idx (C₁ p) ≤ S.scaleCoupling ^ (-(12 : ℝ)) by
    choose X hX h using fixed
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.range (Λ.k + 1)) X ⟨0, by simp⟩
    refine ⟨X p, hX p, fun S B idx hx => h B.card S idx ((hp B.card ?_).trans hx)⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ B))
  intro p
  let A := |C₂ 0|
  let A₀ := C₁ p * ((p : ℝ) * A) ^ 2 * (4 * Λ.response.C₀ * A) ^ p
  have hA₀ : 0 ≤ A₀ := by
    have := hC₁ p
    unfold A₀ A; positivity
  let δ := Λ.stepParams.rt * c / 2 ^ 8; have hrt := hf.rt_pos
  have hδ : 0 < δ := by unfold δ; positivity
  let D := A₀ * Real.exp (5 * Λ.stepParams.rt / 2 ^ 8)
  obtain ⟨C, hsum⟩ := sum_to_lastSeparated cond hδ
    (show 0 ≤ D by unfold D; positivity) (8 + 4 * p)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (eventually_mul_exp_neg_le_rpow_of_radius
    (by norm_num : (0 : ℝ) < 1 / 100) (by positivity : 0 < δ / 2) one_pos C 12)
  refine ⟨max Λ.floor X₁, le_max_left _ _, fun S idx hx => ?_⟩
  let q (u : ℕ) := (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u)
  let size u := A * q u ^ 4; let gap := S.supportGap
  have hbound : lastSeparationError S idx (C₁ p) ≤ ∑ u ∈ Finset.range S.lastSeparated,
      A₀ * q u ^ (8 + 4 * p) * Real.exp (-(Λ.stepParams.rt * gap u / 2 ^ 8)) := by
    refine (ResponseInTheExpansion.separationError_le_sum (ℓ := Λ.stepParams) (p := p)
      (C₁ p) Λ.response.C₀ (hC₁ _) hC₀ gap size (fun i => barycentreFunction S (idx i))
      S.lastSeparated (S.levelSide S.lastSeparated) ?_).trans_eq ?_
    · intro u hu N _ hN i; have he := S.eq_levelSide_of_fineSide_eq hu.le hN
      subst N; have h := (hS S u (hu.le.trans S.lastSeparated_le_scaleLevel) (idx i)).2
      rw [mul_comm 4 (S.data.scaleLevel - u), pow_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    refine Finset.sum_congr rfl fun u _ => ?_; unfold ResponseInTheExpansion.levelErrorTerm size A₀
    rw [pow_add (q u) 8, pow_mul (q u) 4 p, ← mul_assoc (4 * Λ.response.C₀), mul_pow (4 * Λ.response.C₀ * A)]
    ring
  have hr : S.scaleCoupling ^ ((1 : ℝ) / 100) ≤ 1 * ((S.range : ℝ) + 1) := by
    rw [one_mul]
    exact (show S.scaleCoupling ^ ((1 : ℝ) / 100) ≤ (S.range : ℝ) from Nat.le_ceil _).trans
      (le_add_of_nonneg_right one_pos.le)
  refine hbound.trans (le_trans ?_ ((hsum S).trans (hX₁ _ ((le_max_right _ _).trans hx) _ hr)))
  refine Finset.sum_le_sum fun u hu => ?_; unfold D δ gap q MomentPoint.supportGap c
  rw [mul_assoc (A₀ * _), mul_mul_mul_comm A₀ (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_eq (by ring))) (by positivity)

private theorem window_bounds_at_point {Λ : MomentParameters} (hf : Λ.stepParams.Admissible)
    (S : MomentPoint Λ) {C₀ : ℝ}
    (hnear : |S.coupling S.lastSeparated - S.scaleCoupling| ≤ C₀ * Real.log S.scaleCoupling)
    (hx1 : Real.exp 1 ≤ S.scaleCoupling)
    (hxw : 2 * |WeightedResponses.couplingWindowTop Λ.stepParams Λ.g| ≤ S.scaleCoupling)
    (hlog : (|C₀| + 40 * Λ.stepParams.B) * Real.log S.scaleCoupling ≤ S.scaleCoupling / 2) :
    scaleWindowBounds S (|C₀| + 40 * Λ.stepParams.B) := by
  have hBp : 0 < Λ.stepParams.B := hf.B_pos
  have hts : S.lastSeparated ≤ S.data.scaleLevel := S.lastSeparated_le_scaleLevel
  have hrs : |S.coupling S.data.windowLevel - S.scaleCoupling| ≤
      2 * Λ.stepParams.B * ((S.data.windowLevel : ℝ) - (S.data.scaleLevel : ℝ)) :=
    S.abs_coupling_sub_le S.data.scaleLevel S.data.windowLevel S.supAdmissible.scaleLevel_le le_rfl
  have hxK : S.coupling S.data.windowLevel ≤ WeightedResponses.couplingWindowTop Λ.stepParams Λ.g := S.flowBounds.2
  have hxpos : 0 < S.scaleCoupling := (Real.exp_pos 1).trans_le hx1
  have hlog1 : 1 ≤ Real.log S.scaleCoupling := (Real.le_log_iff_exp_le hxpos).mpr hx1
  have hN1 : 4 * Real.log S.scaleCoupling ≤ (S.logIndex : ℝ) := Nat.le_ceil _
  have hN2 : (S.logIndex : ℝ) < 4 * Real.log S.scaleCoupling + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN5 : (S.logIndex : ℝ) ≤ 5 * Real.log S.scaleCoupling := by linarith
  have hN3 : 3 ≤ S.logIndex := by exact_mod_cast (show (3 : ℝ) ≤ (S.logIndex : ℝ) by linarith)
  have hLr : (3 : ℝ) ≤ (Λ.stepParams.side : ℝ) := by
    exact_mod_cast (le_trans (by norm_num) hf.L_ge : 3 ≤ Λ.stepParams.side)
  have hlL : 1 ≤ Real.log (Λ.stepParams.side : ℝ) := by
    refine (Real.le_log_iff_exp_le (by linarith)).mpr ?_; linarith [Real.exp_one_lt_d9]
  have hwx : WeightedResponses.couplingWindowTop Λ.stepParams Λ.g ≤ S.scaleCoupling / 2 := by
    linarith [le_abs_self (WeightedResponses.couplingWindowTop Λ.stepParams Λ.g)]
  have hq : 4 * (S.logIndex : ℝ) ≤ (S.data.windowLevel : ℝ) - S.data.scaleLevel := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * Λ.stepParams.B by positivity)
    linarith only [hxK, hwx, (abs_le.mp hrs).1, hlog, mul_le_mul_of_nonneg_left hN5 hBp.le,
      mul_nonneg (abs_nonneg C₀) (show 0 ≤ Real.log S.scaleCoupling by linarith)]
  have hK4 : S.data.scaleLevel + 4 * S.logIndex ≤ S.data.windowLevel := by exact_mod_cast le_sub_iff_add_le'.mp hq
  have hlogN : 4 * Real.log S.scaleCoupling ≤ Real.log Λ.stepParams.side * S.logIndex :=
    hN1.trans (le_mul_of_one_le_left (by positivity) hlL)
  refine ⟨?_, hq, hlog, by omega, fun u hu hu' => ⟨?_, ?_⟩⟩
  · rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log (inv_pos.mpr hxpos), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  · have huK : u ≤ S.data.windowLevel := by omega
    have hd1 := S.abs_coupling_sub_le S.lastSeparated u hu huK
    have h2 : (u : ℝ) - S.lastSeparated ≤ 20 * Real.log S.scaleCoupling := by
      have h3 : (u : ℝ) ≤ ((S.lastSeparated + 2 * S.logIndex + 3 : ℕ) : ℝ) := by exact_mod_cast hu'
      push_cast at h3; linarith
    refine (abs_sub_le _ (S.coupling S.lastSeparated) _).trans ?_
    linarith [mul_le_mul_of_nonneg_left h2 hBp.le,
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (show 0 ≤ Real.log S.scaleCoupling by linarith)]
  · have hLpos : 0 < Λ.stepParams.side := Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : 0 < S.data.period Λ.stepParams.side := Nat.pos_of_ne_zero (NeZero.ne _)
    have huL : Λ.stepParams.side ^ S.logIndex ≤ S.levelSide u :=
      (Nat.pow_le_pow_right hLpos (by omega : S.logIndex ≤ S.data.windowLevel - u)).trans
        (Nat.le_mul_of_pos_left _ htop)
    refine le_trans ?_ (show (Λ.stepParams.side : ℝ) ^ S.logIndex ≤ (S.levelSide u : ℝ) by exact_mod_cast huL)
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
theorem scaleWindowStatement_of_farLevel (hF : farLevelNearScaleStatement)
    : scaleWindowStatement := by
  unfold farLevelNearScaleStatement ForAllPoints at hF
  unfold scaleWindowStatement ForAllPoints
  refine ForAllParameters.mono_on hF ?_; rintro Λ data ⟨C, _, _, -, -, hnear⟩
  obtain ⟨x₀, _, h₀⟩ := ExponentialPowerBounds.exists_mul_log_le_half (|C 0| + 40 * Λ.stepParams.B)
  refine ⟨fun _ => |C 0| + 40 * Λ.stepParams.B, 1,
    max Λ.floor (max x₀ (max (2 * |WeightedResponses.couplingWindowTop Λ.stepParams Λ.g|) (Real.exp 1))),
    one_pos, le_max_left _ _, fun S hx => ?_⟩
  simp only [max_le_iff] at hx; obtain ⟨-, hx0, hxw, hxe⟩ := hx
  exact window_bounds_at_point (Λ := Λ) (data.table.fits _ data.floor) S (hnear S).2 hxe hxw (h₀ _ hx0)

open TorusLumps RenormalizationStepParameters TorusFields LevelTestFunctions TestFunctions
theorem farLevelSupportSites_of_parts
    (hF : farLevelNearScaleStatement) (hW : weightsSitesBelowScaleStatement) : farLevelSupportSitesStatement := by
  unfold farLevelNearScaleStatement ForAllPoints at hF
  unfold weightsSitesBelowScaleStatement ForAllPoints at hW
  unfold farLevelSupportSitesStatement ForAllPoints
  refine (ForAllParameters.inter hF hW).mono_on ?_
  rintro Λ data ⟨⟨C₁, _, _, -, -, H₁⟩, C₂, _, _, -, -, H₂⟩; set A := |C₂ 0| * C₁ 0 ^ 4 with hAd
  set B := |Λ.R| * |C₁ 0| with hBd; have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨fun _ => A + B + 2, 1, Λ.floor, one_pos, le_rfl, fun S => ?_⟩
  have hts := S.lastSeparated_le_scaleLevel; have hLs := (H₁ S).1
  have hLpos : (0 : ℝ) < Λ.stepParams.side := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Λ.stepParams.side)
  have hZ : (0 : ℝ) < (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - S.lastSeparated) := by positivity
  have hZr := hLs.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg (α := ℝ) S.range))
  have hr : (1 : ℝ) ≤ (S.range : ℝ) := by
    have hpos : 0 < S.range := Nat.cast_pos.mp (pos_of_mul_pos_right (hZ.trans_le hZr) (abs_nonneg _))
    exact_mod_cast hpos
  refine ⟨fun i => ?_, ?_, supportSites_radius data.table.L_odd S.supAdmissible hts⟩
  · refine (H₂ S S.lastSeparated hts i).2.trans ?_; rw [pow_mul']
    refine (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hZ.le hLs 4) (by positivity) (abs_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, ← hAd]; exact mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
  · refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 + |Λ.R| *
        (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - S.lastSeparated))).le.trans ?_
    rw [hBd]
    nlinarith [mul_le_mul_of_nonneg_left hZr (abs_nonneg Λ.R), mul_nonneg hA (Nat.cast_nonneg (α := ℝ) S.range)]
end YangMills.Construction.MomentLaw
