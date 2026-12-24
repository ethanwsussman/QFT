import YangMills.Response.Observables.ProductsAlongTheChain
noncomputable section
namespace YangMills.Construction.ResponseInTheExpansion
open WeightedResponses
section
open TorusFields TorusLumps FreeEnergies TorusMetric TransfersOffTheWalk
variable {ℓ : TorusLumps.StepParameters}

/-- Size, support and separation for a family of sources up to its stopping level. -/
structure StoppedWeights (L k m : ℕ) [NeZero L] (d : ℝ) {p : ℕ}
    (g : Fin p → FinePlaquetteFunction) : Prop where
  size : ∀ i, weightNorm L k (fineWeight (g i) (fineSide L k (2 * L ^ m))) ≤ 1
  card : ∀ u < k, ∀ n : ℕ, ∀ [NeZero n], fineSide L u n = fineSide L k (2 * L ^ m) → ∀ i,
    ((weightSupportSites L u n (fineWeight (g i) (fineSide L u n))).card : ℝ) ≤ (40 * (d * (L:ℝ) ^ (k - u))) ^ 4
  apart : ∀ u < k, ∀ n : ℕ, ∀ [NeZero n], fineSide L (u+1) n = fineSide L k (2 * L ^ m) →
    SitesSeparated (fun i => weightSupportSites L (u+1) n (fineWeight (g i) (fineSide L (u+1) n)))
      (d / 2 * (L:ℝ) ^ (k - 1 - u) - 5)

def levelGap (L k : ℕ) (n : ℝ) (u : ℕ) : ℝ := n / 2 * (L:ℝ) ^ (k - 1 - u) - 5

theorem separatedAlongTower_of_weights {k M P p : ℕ} {g : Fin P → FinePlaquetteFunction} {D : ℕ → ℝ}
    (ha : ∀ u < k, ∀ n : ℕ, ∀ [NeZero n], fineSide ℓ.side (u + 1) n = fineSide ℓ.side k M →
      SitesSeparated (fun i => weightSupportSites ℓ.side (u + 1) n (fineWeight (g i) (fineSide ℓ.side (u + 1) n)))
        (D u))
    (e : Fin p → Fin P) (he : Function.Injective e)
    (x : ℕ → ℝ) (hr : ∀ u < k, 2 ^ 10 * (clusterRange (x u) : ℝ) ≤ D u ∧ 8 < D u) :
    ∀ s ≤ k, ∀ N : ℕ, ∀ [NeZero N], fineSide ℓ.side s N = fineSide ℓ.side k M →
      SeparatedAlongTower ℓ x D s N (fun i => fineWeight (g (e i)) _) := fun s => by
  induction s with
  | zero => exact fun _ _ _ _ => trivial
  | succ s ih =>
    exact fun hs N _ hN => ⟨⟨(hr s hs).1, (hr s hs).2, fun i j hij =>
        ha s hs N hN (e i) (e j) (fun h => hij (he h))⟩, ih (by omega) (N * ℓ.side) hN⟩
def levelErrorTerm (ℓ : TorusLumps.StepParameters) (Cp C₀ : ℝ) (D a : ℕ → ℝ) (p u : ℕ) : ℝ :=
  Cp * ((p : ℝ) * a u) ^ 2 * Real.exp (-(ℓ.rt * D u / 2 ^ 8)) * (4 * C₀ * a u) ^ p
theorem separationError_le_sum (Cp C₀ : ℝ) (hCp : 0 ≤ Cp) (hC₀ : 0 ≤ C₀) (D a : ℕ → ℝ) {p : ℕ} (g : Fin p → FinePlaquetteFunction) :
    ∀ (s n : ℕ) [NeZero n], (∀ u < s, ∀ (n' : ℕ) [NeZero n'], fineSide ℓ.side u n' = fineSide ℓ.side s n → ∀ i,
        ((weightSupportSites ℓ.side u n' (fineWeight (g i) (fineSide ℓ.side u n'))).card : ℝ) ≤ a u) →
      separationError ℓ Cp C₀ D s n (fun i => fineWeight (g i) (fineSide ℓ.side s n)) ≤
        ∑ u ∈ Finset.range s, levelErrorTerm ℓ Cp C₀ D a p u := fun s => by
  induction s with
  | zero => intro n _ _; simp [separationError]
  | succ s ih =>
    intro n _ hc; rw [Finset.sum_range_succ]
    have hcs := hc s (Nat.lt_succ_self s) (n * ℓ.side) rfl
    refine add_le_add (ih (n * ℓ.side) fun u hu n' _ he i => hc u (by omega) n' he i) ?_
    unfold levelErrorTerm; refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ?_ 2) hCp) (Real.exp_pos _).le
      simpa using! Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcs i)
    · simpa using! Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => by positivity) (fun i _ => mul_le_mul_of_nonneg_left (hcs i) (by positivity : 0 ≤ 4 * C₀))
end
theorem sum_pow_mul_exp_le (K b L n : ℝ) (a k : ℕ) (hK : 0 ≤ K) (hb : 0 < b) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    ∑ u ∈ Finset.range k, K * (n * L ^ (k - 1 - u)) ^ a * Real.exp (-(b * (n * L ^ (k - 1 - u)))) ≤
      K * ((a.factorial : ℝ) * (2 / b) ^ a) / (1 - Real.exp (-(b / 2))) * Real.exp (-(b / 2 * n)) := by
  have hr : Real.exp (-(b / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hr0 : 0 ≤ Real.exp (-(b / 2)) := (Real.exp_pos _).le
  have hterm (j : ℕ) : K * (n * L ^ j) ^ a * Real.exp (-(b * (n * L ^ j))) ≤
      K * ((a.factorial : ℝ) * (2 / b) ^ a) * Real.exp (-(b / 2 * n)) * Real.exp (-(b / 2)) ^ j := by
    set z := n * L ^ j with hz
    have hLj : 1 + (j : ℝ) ≤ L ^ j := by
      refine le_trans ?_ (pow_le_pow_left₀ zero_le_two hL j)
      simpa only [one_add_one_eq_two, mul_one] using one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) j
    have hzj : n + j ≤ z := hz.symm ▸ (by nlinarith)
    have h2 : z ^ a * Real.exp (-(b / 2 * z)) ≤ (a.factorial : ℝ) * (2 / b) ^ a := by
      calc _ ≤ (a.factorial : ℝ) / (b / 2) ^ a :=
             ExponentialPowerBounds.pow_mul_exp_neg_le a (by positivity) (by positivity)
           _ = _ := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
    have h4 : Real.exp (-(b * z)) = Real.exp (-(b / 2 * z)) * Real.exp (-(b / 2 * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-(b / 2 * z)) ≤ Real.exp (-(b / 2 * n)) * Real.exp (-(b / 2)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      nlinarith [(mul_le_mul_of_nonneg_left hzj (by positivity) : b / 2 * (n + j) ≤ b / 2 * z)]
    rw [h4, ← mul_assoc, mul_assoc K (z ^ a), mul_assoc (K * _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hK) h5 (Real.exp_pos _).le (by positivity)
  have hsum := Finset.sum_range_reflect (fun j => K * (n * L ^ j) ^ a * Real.exp (-(b * (n * L ^ j)))) k
  refine hsum.symm ▸ (Finset.sum_le_sum fun j _ => hterm j).trans ?_; rw [← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range k, Real.exp (-(b / 2)) ^ j ≤ (1 - Real.exp (-(b / 2)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr]
    exact (summable_geometric_of_lt_one hr0 hr).sum_le_tsum _ fun i _ => by positivity
  rw [div_eq_mul_inv _ (1 - Real.exp (-(b / 2))), mul_right_comm _ (1 - Real.exp (-(b / 2)))⁻¹]
  exact mul_le_mul_of_nonneg_left hgeom (by positivity)
open TorusFields TorusLumps FreeEnergies TorusMetric TransfersOffTheWalk
variable {Tb : RenormalizationStepParameters.ParameterAssignment} {y : ℝ}
theorem separatedAlongTower_of_tuple
    (hfit : (Tb.stepParameters y).Admissible) {T : StageTower (Tb.stepParameters y)} {S : ScoredStageTower T} {β : ℝ} {k m P p : ℕ} {n : ℝ}
    (hS : S.ControlledFlow β k) (hr : (1 : ℝ) ≤ clusterRange (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β k))
    (hn : 6144 * (clusterRange (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β k) : ℝ) ≤ n)
    {f : Fin P → FinePlaquetteFunction} (hf : StoppedWeights Tb.side k m n f)
    (e : Fin p → Fin P) (he : Function.Injective e) :
    SeparatedAlongTower (Tb.stepParameters y) (ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β) (levelGap (Tb.stepParameters y).side k n) k
      (2 * (Tb.stepParameters y).side ^ m)
      (fun i => fineWeight (f (e i)) (fineSide (Tb.stepParameters y).side k (2 * (Tb.stepParameters y).side ^ m))) := by
  let x := ClusterExpansionOfAStep.flowCoupling (Tb.stepParameters y) β
  let L : ℝ := (Tb.stepParameters y).side
  have hL : 2 ≤ L := by
    have h : (2 : ℝ) ^ 16 ≤ ((Tb.stepParameters y).side : ℝ) := by exact_mod_cast hfit.L_ge
    unfold L; linarith
  have step (t) (ht : t < k) : (clusterRange (x t) : ℝ) ≤ clusterRange (x (t + 1)) + 1 := by
    have hs := hS.isFlowStep t ht.le; have h := hs.onFamily.isStep.2.2
    change clusterRange (T.stage t).toStepSetup.coupling ≤ clusterRange (T.stage t).toStepSetup.nextCoupling + 1 at h
    rw [hs.coupling_eq, hs.nextCoupling_eq] at h; unfold x; exact_mod_cast h
  -- One unit of spare range propagates backwards since each spacing grows by at least two.
  let Fits (t : ℕ) := 2 ^ 10 * ((clusterRange (x t) : ℝ) + 1) + 5 ≤ n / 2 * L ^ (k - t)
  have last : Fits k := by simp only [Fits, x, Nat.sub_self, pow_zero, mul_one]; linarith only [hr, hn]
  have down (t) (ht : t < k) (ih : Fits (t + 1)) : Fits t := by
    unfold Fits at ih ⊢; rw [show k - t = k - (t + 1) + 1 by omega, pow_succ L, ← mul_assoc]
    have hpos : 0 ≤ n / 2 * L ^ (k - (t + 1)) := le_trans (by positivity) ih
    linarith only [ih, step t ht, mul_le_mul_of_nonneg_left hL hpos, (Nat.cast_nonneg (clusterRange (x (t + 1))) : (0 : ℝ) ≤ _)]
  refine separatedAlongTower_of_weights (ℓ := Tb.stepParameters y) (k := k)
    (M := 2 * Tb.side ^ m) (g := f) (D := levelGap Tb.side k n) hf.apart e he x ?_ k le_rfl _ rfl
  intro u hu
  have h := Nat.decreasingInduction (n := k) (motive := fun t _ => Fits t) down last (m := u + 1) hu
  unfold Fits at h
  change 2 ^ 10 * (clusterRange (x u) : ℝ) ≤ n / 2 * L ^ (k - 1 - u) - 5 ∧ 8 < n / 2 * L ^ (k - 1 - u) - 5
  rw [show k - 1 - u = k - (u + 1) by omega]
  constructor <;> linarith only [h, step u hu, (Nat.cast_nonneg (clusterRange (x (u + 1))) : (0 : ℝ) ≤ _)]
def separationErrorConstant (ℓ : TorusLumps.StepParameters) (C₀ Cp : ℝ) (p : ℕ) : ℝ :=
  (Cp * (p : ℝ) ^ 2 * (40 * (ℓ.side : ℝ)) ^ 8 * Real.exp (5 * ℓ.rt / 2 ^ 8) * (4 * C₀ * (40 * (ℓ.side : ℝ)) ^ 4) ^ p) *
      (((8 + 4 * p).factorial : ℝ) * (2 / (ℓ.rt / 2 ^ 9)) ^ (8 + 4 * p)) / (1 - Real.exp (-(ℓ.rt / 2 ^ 9 / 2)))
theorem separationError_of_tuple_le
    {ℓ : TorusLumps.StepParameters} (hfit : ℓ.Admissible) (C₀ Cp : ℝ) (hC₀ : 0 ≤ C₀) (hCp : 0 ≤ Cp) {k m P p : ℕ} {n : ℝ} (hn : 1 ≤ n)
    {f : Fin P → FinePlaquetteFunction} (hf : StoppedWeights ℓ.side k m n f) (e : Fin p → Fin P) :
    separationError ℓ Cp C₀ (levelGap ℓ.side k n) k (2 * ℓ.side ^ m)
        (fun i => fineWeight (f (e i)) (fineSide ℓ.side k (2 * ℓ.side ^ m))) ≤
      separationErrorConstant ℓ C₀ Cp p * Real.exp (-(ℓ.rt / 2 ^ 9 / 2 * n)) := by
  have hL2 : (2 : ℝ) ≤ (ℓ.side : ℝ) := by linarith [(show (2 : ℝ) ^ 16 ≤ (ℓ.side : ℝ) by exact_mod_cast hfit.L_ge)]
  have hrt := hfit.rt_pos
  have h1 := separationError_le_sum (ℓ := ℓ) Cp C₀ hCp hC₀ (levelGap ℓ.side k n) (fun u => (40 * (n * (ℓ.side : ℝ) ^ (k - u))) ^ 4)
    (fun i => f (e i)) k (2 * ℓ.side ^ m) (fun u hu n' _ he' i => hf.card u hu n' he' (e i))
  refine h1.trans ?_
  set K : ℝ := Cp * (p : ℝ) ^ 2 * (40 * (ℓ.side : ℝ)) ^ 8 * Real.exp (5 * ℓ.rt / 2 ^ 8) * (4 * C₀ * (40 * (ℓ.side : ℝ)) ^ 4) ^ p with hK
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ u ∈ Finset.range k, levelErrorTerm ℓ Cp C₀ (levelGap ℓ.side k n) (fun u => (40 * (n * (ℓ.side : ℝ) ^ (k - u))) ^ 4) p u =
      K * (n * (ℓ.side : ℝ) ^ (k - 1 - u)) ^ (8 + 4 * p) * Real.exp (-(ℓ.rt / 2 ^ 9 * (n * (ℓ.side : ℝ) ^ (k - 1 - u)))) := fun u hu => by
    have hu' := Finset.mem_range.1 hu; unfold levelErrorTerm levelGap
    have e1 : (ℓ.side : ℝ) ^ (k - u) = (ℓ.side : ℝ) * (ℓ.side : ℝ) ^ (k - 1 - u) := by
      rw [← pow_succ']; congr 1; omega
    simp only [e1]; set z := n * (ℓ.side : ℝ) ^ (k - 1 - u) with hz
    have e2 : n * ((ℓ.side : ℝ) * (ℓ.side : ℝ) ^ (k - 1 - u)) = (ℓ.side : ℝ) * z := by rw [hz]; ring
    have e3 : n / 2 * (ℓ.side : ℝ) ^ (k - 1 - u) = z / 2 := by rw [hz]; ring
    rw [e2, e3]
    have e4 : Real.exp (-(ℓ.rt * (z / 2 - 5) / 2 ^ 8)) = Real.exp (5 * ℓ.rt / 2 ^ 8) * Real.exp (-(ℓ.rt / 2 ^ 9 * z)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e4, hK]
    have e5 : (4 * C₀ * (40 * ((ℓ.side : ℝ) * z)) ^ 4) ^ p = (4 * C₀ * (40 * (ℓ.side : ℝ)) ^ 4) ^ p * z ^ (4 * p) := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    rw [e5, pow_add]; ring
  rw [Finset.sum_congr rfl hterm]
  exact (sum_pow_mul_exp_le K (ℓ.rt / 2 ^ 9) ℓ.side n (8 + 4 * p) k hK0 (by positivity) hL2 hn).trans (le_of_eq rfl)
end YangMills.Construction.ResponseInTheExpansion
