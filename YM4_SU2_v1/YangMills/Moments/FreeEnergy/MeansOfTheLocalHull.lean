import YangMills.Expansion.FreeEnergy.LocalHullOfAChain
import YangMills.Expansion.Correlations.CouplingAtTheLevelOfARadiusProof
namespace YangMills.Construction.HullMeans
open MeasureTheory
open TorusLumps StepSettings TorusFields WeightedResponses HullTrees
  RenormalizationStepParameters StepReturn
-- Local Hull
variable {ℓ : StepParameters} (T : StageTower ℓ) (s₁ : ℝ)
open Classical
-- Every real function of the local data is measurable. At each step the
-- only new inputs are the finite pair of hot sites and bad bonds.
private theorem measurable_read_localHull (hC : ∀ (R : StepSetup) (n : ℕ) [NeZero n] (a : Finset (TorusSite n)),
      MeasurableSet {V : TorusField n | hotCoreSites R V = a})
    (hq : ∀ (n : ℕ) [NeZero n], Measurable (stageState T 0 n)) (j : ℕ) : ∀ (n : ℕ) [NeZero n] (Q : Finset (TorusSite n))
      (f : Finset (TorusSite n) × (TorusSite n → ℝ) → ℝ),
      Measurable fun w => f (localHullData T s₁ j n w Q) := by
  induction j with
  | zero =>
    intro n _ Q f
    have h0 (b : Finset (TorusSite n)) : MeasurableSet {w : MarkedSample ℓ 0 n | hullSet T 0 n w = b} :=
      hq n (measurable_snd (MeasurableFibres.measurableSet_sigma_fst (fun Y => Y = b)) : MeasurableSet {z : StageState T 0 n | z.2.1 = b})
    exact MeasurableFibres.measurable_of_countable_fibres (hullSet T 0 n) h0
      (fun Y _ => f (Y ∩ Q, fun _ => 0)) (fun _ => measurable_const)
  | succ j ih =>
    intro n _ Q f
    let d (w : MarkedSample ℓ (j+1) n) : Finset (TorusSite n) × Finset (TorusBond (n * ℓ.side)) :=
      (hotCoreSites (T.stage j).toStepSetup w.2.2.1, w.2.2.2)
    have hd : ∀ p, MeasurableSet {w | d w = p} := by
      have hm : Measurable fun u : MarkedSample ℓ j (n * ℓ.side) × StepOutcome ℓ n => u.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      exact MeasurableFibres.measurableSet_pair (f := fun w => (d w).1) (g := fun w => (d w).2)
        (fun a => (measurable_fst.comp (measurable_snd.comp measurable_snd)) (hC (T.stage j).toStepSetup n a))
        (fun a => hm (MeasurableSpace.measurableSet_top : MeasurableSet ({a} : Set (BondSet (n * ℓ.side)))))
    let F := fun p : Finset (TorusSite n) × Finset (TorusBond (n * ℓ.side)) =>
      fun x => f (localHullUpdate T s₁ j n x (p.2.filter fun b => b.1 ∈ sitesInBlocks ℓ.side Q) (p.1 ∩ Q) Q)
    exact MeasurableFibres.measurable_of_countable_fibres d hd
      (fun p w => F p (localHullData T s₁ j (n * ℓ.side) w.1 (sitesInBlocks ℓ.side Q)))
      (fun p => (ih _ (sitesInBlocks ℓ.side Q) (F p)).comp measurable_fst)
theorem measurable_localWeight (u n : ℕ) [NeZero n] (hC : ∀ (R : StepSetup) (n : ℕ) [NeZero n] (a : Finset (TorusSite n)),
      MeasurableSet {V : TorusField n | hotCoreSites R V = a})
    (hq : ∀ (n : ℕ) [NeZero n], Measurable (stageState T 0 n)) (y : TorusSite n) (D : ℝ) :
    Measurable (localWeight T s₁ u n y D) := by
  exact measurable_read_localHull T s₁ hC hq u n (localHullBox T u y D)
    fun d => if y ∈ d.1 then d.2 y else 0
theorem localHullData_bounded (hs : 0 ≤ s₁) (j : ℕ) : ∀ (n : ℕ) [NeZero n], ∃ B : ℝ, 0 ≤ B ∧
      ∀ (w : MarkedSample ℓ j n) (Q : Finset (TorusSite n)) (y : TorusSite n),
        0 ≤ (localHullData T s₁ j n w Q).2 y ∧ (localHullData T s₁ j n w Q).2 y ≤ B := by
  induction j with
  | zero => exact fun n _ => ⟨0, le_rfl, fun w Q y => ⟨le_rfl, le_rfl⟩⟩
  | succ j ih =>
    intro n _; obtain ⟨B, hB, h⟩ := ih (n * ℓ.side)
    refine ⟨s₁ + (Fintype.card (TorusSite (n * ℓ.side)) : ℝ) * B, by positivity, fun w Q y => ?_⟩
    simp only [localHullData, localHullUpdate]
    have hc : (0 : ℝ) ≤ (Fintype.card (TorusSite (n * ℓ.side)) : ℝ) * B := by positivity
    split_ifs
    · refine ⟨add_nonneg hs (Finset.sum_nonneg fun z _ => (h _ _ z).1), add_le_add_right ?_ _⟩
      refine (Finset.sum_le_card_nsmul _ _ B fun z _ => (h _ _ z).2).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hB
    · exact ⟨hs, by linarith⟩
    · exact ⟨le_rfl, by linarith⟩
theorem localWeight_bounded (hs : 0 ≤ s₁) (u n : ℕ) [NeZero n] : ∃ B : ℝ, ∀ (y : TorusSite n)
    (D : ℝ) (w : MarkedSample ℓ u n), 0 ≤ localWeight T s₁ u n y D w ∧ localWeight T s₁ u n y D w ≤ B := by
  obtain ⟨B, hB, h⟩ := localHullData_bounded T s₁ hs u n; refine ⟨B, fun y D w => ?_⟩
  unfold localWeight; split
  · exact h w _ y
  · exact ⟨le_rfl, hB⟩
end YangMills.Construction.HullMeans

namespace YangMills.Construction.HullTrees
open MeasureTheory RenormalizationStepParameters TorusLumps HullMeans
-- Fix the moment before absorbing the volume polynomial into the geometric tail.
theorem radius_sum_le (c Lr : ℝ) (hc : 0 < c) (hL : 1 ≤ Lr) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ (x b : ℝ) (k N : ℕ),
    1 ≤ x → b ≤ c * x / 8 → ∑ i ∈ Finset.range N, (16 * (k : ℝ) * (4 * (Lr * (96 * (x + i))) ^ 4)) ^ k *
    Real.exp b * Real.exp (-(c * x / 2) - c / 4 * i) ≤ C k := by
  let q := Real.exp (-(c / 8))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq0 : 0 < q := Real.exp_pos _
  let W := fun k : ℕ => (16 * (k : ℝ) * (4 * (Lr * 96) ^ 4)) ^ k
  let A := fun k => W k * (((4 * k).factorial : ℝ) / (c / 8) ^ (4 * k))
  have hA (k) : 0 ≤ A k := by unfold A W; positivity
  refine ⟨fun k => A k * (1 - q)⁻¹, fun k => mul_nonneg (hA k) (by positivity), fun x b k N hx hb => ?_⟩
  have hg := hasSum_geometric_of_lt_one hq0.le hq
  have hsum : ∑ i ∈ Finset.range N, q ^ i ≤ (1 - q)⁻¹ :=
    (hg.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq0.le i)).trans_eq hg.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (hA k)); rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (16 * (k : ℝ) * (4 * (Lr * (96 * (x + i))) ^ 4)) ^ k = W k * (x + i) ^ (4*k) := by
    unfold W
    rw [pow_mul, ← mul_pow, ← mul_assoc Lr, mul_pow (Lr * 96)]; simp only [mul_assoc]
  rw [he, mul_assoc (W k), mul_assoc (W k), mul_assoc ((x + i) ^ (4*k)), ← Real.exp_add]
  unfold A q; rw [mul_assoc (W k) _ (Real.exp _ ^ i), ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ((ExponentialPowerBounds.pow_mul_exp_le (4*k) (c := c / 8)
    (by positivity) (by positivity) _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)))
    (by unfold W; positivity)
  nlinarith
end YangMills.Construction.HullTrees
