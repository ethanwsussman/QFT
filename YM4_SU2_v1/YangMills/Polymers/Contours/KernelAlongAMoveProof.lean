import YangMills.Polymers.Contours.JetsOfAMarkedFamilyProof
import YangMills.Polymers.Chains.LeastQuarticGaugeProof
import YangMills.Polymers.Observables.SizeOfTheMeanOfABond
noncomputable section
namespace YangMills.Construction.KernelVariation
open scoped Quaternion
open MeasureTheory
open BlockAverages LumpContours TorusFields TorusLumps BondMoves QuaternionExponential WeightedResponses TopLevelSites
open scoped Classical
def reMulCLM (q : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℝ := ChartCoordinates.reCLM ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] q
theorem reMulCLM_apply (q p : ℍ[ℝ]) : reMulCLM q p = (q * p).re := rfl
theorem norm_reMulCLM_le (q : ℍ[ℝ]) : ‖reMulCLM q‖ ≤ ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_; rw [reMulCLM_apply, Real.norm_eq_abs]
  exact (VariationRates.quaternion_abs_re_le_norm _).trans_eq (norm_mul _ _)
section SumOfRealParts
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
def sumReExp (q : ι → ℍ[ℝ]) (Ξ : ι → E →L[ℝ] imaginaryQuaternions) (τ : E) : ℝ :=
  ∑ i, reMulCLM (q i) (NormedSpace.exp ((Ξ i τ : imaginaryQuaternions) : ℍ[ℝ]))
theorem contDiff_reMulCLM_exp (q : ℍ[ℝ]) (Ξ : E →L[ℝ] imaginaryQuaternions) :
    ContDiff ℝ ⊤ fun τ => reMulCLM q (NormedSpace.exp ((Ξ τ : imaginaryQuaternions) : ℍ[ℝ])) :=
  (reMulCLM q).contDiff.comp (contDiff_exp_imaginary.comp Ξ.contDiff)
theorem contDiff_sumReExp (q : ι → ℍ[ℝ]) (Ξ : ι → E →L[ℝ] imaginaryQuaternions) : ContDiff ℝ ⊤ (sumReExp q Ξ) :=
  ContDiff.sum fun i _ => contDiff_reMulCLM_exp (q i) (Ξ i)
private theorem norm_iteratedFDeriv_reExpTerm_at (q : ℍ[ℝ]) (Ξ : E →L[ℝ] imaginaryQuaternions) (hq : ‖q‖ ≤ 1)
    {S C : ℝ} (hS : ‖Ξ‖ ≤ S) (hC0 : 0 ≤ C) {j : ℕ} (τ : E) (hC : ‖iteratedFDeriv ℝ j
    (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) (Ξ τ)‖ ≤ C) : ‖iteratedFDeriv ℝ j
    (fun τ => reMulCLM q (NormedSpace.exp ((Ξ τ : imaginaryQuaternions) : ℍ[ℝ]))) τ‖ ≤ C * S ^ j := by
  exact (norm_iteratedFDeriv_moved_le _ ((norm_reMulCLM_le q).trans hq) Ξ τ hC).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg Ξ) hS j) hC0)
theorem norm_iteratedFDeriv_reExpTerm_le (q : ℍ[ℝ]) (Ξ : E →L[ℝ] imaginaryQuaternions) (hq : ‖q‖ ≤ 1)
    {S C : ℝ} (hS : ‖Ξ‖ ≤ S) (hC0 : 0 ≤ C) {j : ℕ} (hC : ∀ v : imaginaryQuaternions,
      ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ C) (τ : E) :
    ‖iteratedFDeriv ℝ j (fun τ => reMulCLM q (NormedSpace.exp ((Ξ τ : imaginaryQuaternions) : ℍ[ℝ]))) τ‖ ≤
      C * S ^ j := norm_iteratedFDeriv_reExpTerm_at q Ξ hq hS hC0 τ (hC _)
theorem norm_iteratedFDeriv_sumReExp_le (q : ι → ℍ[ℝ]) (Ξ : ι → E →L[ℝ] imaginaryQuaternions) (hq : ∀ i, ‖q i‖ ≤ 1)
    (Ms : Finset ι) (hoff : ∀ i, i ∉ Ms → Ξ i = 0) {S C : ℝ} (hS : ∀ i, ‖Ξ i‖ ≤ S) (hC0 : 0 ≤ C) {j : ℕ} (hj : 1 ≤ j)
    (τ : E) (hC : ∀ i, ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ]))
    (Ξ i τ)‖ ≤ C) : ‖iteratedFDeriv ℝ j (sumReExp q Ξ) τ‖ ≤ Ms.card * (C * S ^ j) := by
  unfold sumReExp
  rw [iteratedFDeriv_fun_sum_apply fun i _ => ((contDiff_reMulCLM_exp (q i) (Ξ i)).of_le le_top).contDiffAt]
  rw [← Finset.sum_subset (Finset.subset_univ Ms) (by
    intro i _ hi; simp only [hoff i hi, zero_apply]
    rw [iteratedFDeriv_const_of_ne (show j ≠ 0 by omega)]
    rfl)]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    norm_iteratedFDeriv_reExpTerm_at (q i) (Ξ i) (hq i) (hS i) hC0 τ (hC i)) ?_)
  rw [nsmul_eq_mul]
theorem sumReExp_le_add (q : ι → ℍ[ℝ]) (Ξ : ι → E →L[ℝ] imaginaryQuaternions) (hq : ∀ i, ‖q i‖ ≤ 1)
    (Ms : Finset ι) (hoff : ∀ i, i ∉ Ms → Ξ i = 0) (τ τ' : E) : sumReExp q Ξ τ ≤ sumReExp q Ξ τ' + 2 * Ms.card := by
  have hone (i : ι) (w : imaginaryQuaternions) :
      |reMulCLM (q i) (NormedSpace.exp ((w : imaginaryQuaternions) : ℍ[ℝ]))| ≤ 1 := by
    rw [reMulCLM_apply]
    refine (VariationRates.quaternion_abs_re_le_norm _).trans ?_; rw [norm_mul]
    have h1 : ‖NormedSpace.exp ((w : imaginaryQuaternions) : ℍ[ℝ])‖ = 1 := WeightedResponses.norm_unitQuaternion (expUnit w)
    simpa only [h1, mul_one] using hq i
  rw [add_comm, ← sub_le_iff_le_add]; unfold sumReExp
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ Ms)
    (fun i _ hi => by simp [hoff i hi])]
  refine (Finset.sum_le_card_nsmul _ _ (2 : ℝ) fun i _ => ?_).trans (by rw [nsmul_eq_mul, mul_comm])
  linarith [(abs_le.mp (hone i (Ξ i τ))).2, (abs_le.mp (hone i (Ξ i τ'))).1]
end SumOfRealParts
theorem re_mul_inv_expUnit_mul (q : ℍ[ℝ]) (g : UnitQuaternion) (w : imaginaryQuaternions) :
    (q * (((expUnit w * g)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re = reMulCLM (q * ((g⁻¹ : UnitQuaternion) : ℍ[ℝ]))
        (NormedSpace.exp (((-w : imaginaryQuaternions) : imaginaryQuaternions) : ℍ[ℝ])) := by
  rw [mul_inv_rev, LeastQuarticGauge.expUnit_inv, reMulCLM_apply]
  simp only [Submonoid.coe_mul, mul_assoc]; rfl
theorem jetMajorant40 (he : IteratedDerivBounded) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ 40, ∀ v : imaginaryQuaternions,
      ‖iteratedFDeriv ℝ i (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := he 40
  exact ⟨C ^ 40, one_le_pow₀ hC, fun i hi v => (h i hi v).trans (pow_le_pow_right₀ hC hi)⟩

/-- At a fixed choice of bases the moving kernel is a product of normalized bond kernels. -/
def movedBaseKernel (ℓ : StepParameters) (x : ℝ) {n : ℕ} [NeZero n] (W : (stepBlockFrame ℓ.side n).GaugeField 0)
    (V : TorusField n) (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) :
    ℝ := ∏ y : (stepBlockFrame ℓ.side n).Cell × Fin 4, bondKernel ℓ x W
    (readAtLevel (stepBlockFrame ℓ.side n) 1 (perturb c X τ V)) b y

/-- Separate the pointwise derivative estimate from its uniform version. At the
origin, the exponential derivatives are needed only at the origin. -/
theorem movedBaseKernel_estimates (ℓ : StepParameters) (x : ℝ) (hA1 : 1 ≤ ℓ.coupling * x) {n : ℕ} [NeZero n]
    (W₀ : (stepBlockFrame ℓ.side n).GaugeField 0) (V : TorusField n)
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) :
    ContDiff ℝ 40 (movedBaseKernel ℓ x W₀ V b c X) ∧ (∀ τ, 0 < movedBaseKernel ℓ x W₀ V b c X τ) ∧
    (∀ τ, ∀ i ≤ 40, ∀ κ S Ch H : ℝ, 1 ≤ κ → (k : ℝ) ≤ κ → 1 ≤ S → ∑ l, ‖X l‖ ≤ κ * S →
      1 ≤ Ch → 0 ≤ H → (i.factorial : ℝ) ≤ H ^ i → (∀ j, 1 ≤ j → j ≤ i → ∀ v : imaginaryQuaternions, (τ = 0 → v = 0) →
        ‖iteratedFDeriv ℝ j (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ Ch) →
      ‖iteratedFDeriv ℝ i (movedBaseKernel ℓ x W₀ V b c X) τ‖ ≤ (H * Ch * (ℓ.coupling * x) * κ ^ 2 * S) ^ i *
        movedBaseKernel ℓ x W₀ V b c X τ) ∧
    ∀ τ τ', movedBaseKernel ℓ x W₀ V b c X τ ≤
      Real.exp (2 * (ℓ.coupling * x) * k) * movedBaseKernel ℓ x W₀ V b c X τ' := by
  set A : ℝ := ℓ.coupling * x with hA
  have hA0 : 0 ≤ A := by linarith
  let F : BlockFrame := stepBlockFrame ℓ.side n
  let β : F.Cell × Fin 4 → TorusBond n := fun y => (toTorusSite (F := F) (j := 1) n y.1, y.2)
  have hper : ∀ i, F.period 1 i = n := fun i => by simp [F, BlockFrame.period, stepBlockFrame, BlockFrame.top]
  have hβ : Function.Injective β := fun {y y'} h => by
    have hh := Prod.ext_iff.mp h
    have h1 : toTorusSite (F := F) (j := 1) n y.1 = toTorusSite (F := F) (j := 1) n y'.1 := hh.1
    exact Prod.ext (toTorusSite_injective hper h1) (hh.2 : y.2 = y'.2)
  let Ξ : F.Cell × Fin 4 → (Fin k → ℝ) →L[ℝ] imaginaryQuaternions := fun y => -bondMoveLinear c X (β y)
  let Ms : Finset (F.Cell × Fin 4) := Finset.univ.filter fun y => ∃ l, c l = β y
  have hoff (y) (hy : y ∉ Ms) : Ξ y = 0 := by
    have hno : ∀ l, c l ≠ β y := fun l hl => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl⟩)
    ext1 τ; simp only [Ξ, neg_apply, zero_apply]
    rw [bondMoveLinear_apply, Finset.sum_eq_zero fun l _ => if_neg (hno l), neg_zero]
  have hMs : (Ms.card : ℝ) ≤ k := by
    have h1 : Ms.image β ⊆ Finset.univ.image c := Finset.image_subset_iff.mpr fun y hy => by
      obtain ⟨l, hl⟩ := (Finset.mem_filter.mp hy).2; exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
    have h2 := Finset.card_le_card h1; rw [Finset.card_image_of_injective _ hβ] at h2
    exact_mod_cast h2.trans (Finset.card_image_le.trans (by simp) : (Finset.univ.image c).card ≤ k)
  let hots := hotLumps ℓ.grid ℓ.threshold (levelSites F 0) W₀
  let Wb : F.Cell × Fin 4 → ℍ[ℝ] := fun y => contourMean ℓ.baseDepth hots b W₀ y
  let qb : F.Cell × Fin 4 → ℍ[ℝ] := fun y =>
    Wb y * (((V (toTorusSite (F := F) (j := 1) n y.1) y.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])
  have hqb (y) : ‖qb y‖ ≤ 1 := by
    simp only [qb]
    rw [norm_mul, WeightedResponses.norm_unitQuaternion, mul_one]; exact norm_contourMean_le _ _ _ _ _
  let zz : ℝ := ∏ y : F.Cell × Fin 4, partitionFn (ℓ.coupling * x * ‖Wb y‖)
  have hzz : 0 < zz := Finset.prod_pos fun y _ => _root_.YangMills.Construction.TorusLumps.KernelMass.zero_lt_partitionFn _
  -- Incorporate the fixed normalizer in the exponent. It disappears after one derivative.
  let Eb := fun τ => A • sumReExp qb Ξ τ - Real.log zz
  have hterm (y) (τ) : (Wb y * (((readAtLevel F 1 (perturb c X τ V) y.1 y.2)⁻¹ : UnitQuaternion) : ℍ[ℝ])).re =
      reMulCLM (qb y) (NormedSpace.exp ((Ξ y τ : imaginaryQuaternions) : ℍ[ℝ])) := by
    have h1 : readAtLevel F 1 (perturb c X τ V) y.1 y.2 = expUnit (bondMoveLinear c X (β y) τ) *
      V (toTorusSite (F := F) (j := 1) n y.1) y.2 := perturb_eq_expUnit_mul _ _ _ _ _ _
    rw [h1, re_mul_inv_expUnit_mul]; rfl
  have hK : movedBaseKernel ℓ x W₀ V b c X = fun τ => Real.exp (Eb τ) := funext fun τ => by
    rw [show Eb τ = A * sumReExp qb Ξ τ - Real.log zz from rfl, Real.exp_sub, Real.exp_log hzz]
    simp only [movedBaseKernel, bondKernel, zz]; rw [Finset.prod_div_distrib, ← Real.exp_sum]
    congr 2; unfold sumReExp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_; rw [← hterm y τ]; rfl
  have hEs : ContDiff ℝ 40 Eb := (((contDiff_sumReExp qb Ξ).of_le le_top).const_smul A).sub contDiff_const
  rw [hK]; refine ⟨Real.contDiff_exp.comp hEs, fun τ => Real.exp_pos _, ?_, @fun τ τ' => ?_⟩
  · intro τ i hi κ S Ch H hκ hk hS1 hXS hCh1 hH hf hC
    have hMκ : (Ms.card : ℝ) ≤ κ := hMs.trans hk
    have hΞ (y) : ‖Ξ y‖ ≤ κ * S := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [Ξ, neg_apply, norm_neg]
      exact (bondMoveLinear c X (β y)).le_of_opNorm_le ((norm_bondMoveLinear_le c X (β y)).trans hXS) v
    let D := A * κ * Ch * (κ * S)
    have hDi (r : ℕ) (hr : 1 ≤ r) (hri : r ≤ i) : ‖iteratedFDeriv ℝ r Eb τ‖ ≤ D ^ r := by
      have hs := norm_iteratedFDeriv_sumReExp_le qb Ξ hqb Ms hoff hΞ
        (zero_le_one.trans hCh1) hr τ (fun y => hC r hr hri _ fun he => by rw [he, map_zero])
      have hc : ContDiffAt ℝ r (sumReExp qb Ξ) τ := ((contDiff_sumReExp _ _).of_le le_top).contDiffAt
      unfold Eb
      rw [iteratedFDeriv_sub_const_apply hr, iteratedFDeriv_const_smul_apply' hc, norm_smul, Real.norm_of_nonneg hA0]
      refine (mul_le_mul_of_nonneg_left hs hA0).trans ?_
      have hone := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA1 hκ) hCh1
      calc A * (Ms.card * (Ch * (κ * S) ^ r))
          ≤ A * (κ * (Ch * (κ * S) ^ r)) := by gcongr
        _ = A * κ * Ch * (κ * S) ^ r := by ring
        _ ≤ D ^ r := by
          unfold D; rw [mul_pow (A * κ * Ch) (κ * S)]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hone (show r ≠ 0 by omega)) (by positivity)
    have hb := ExponentialCompositionBounds.norm_iteratedFDeriv_exp_comp_le isOpen_univ hEs.contDiffOn
      (n := i) (by exact_mod_cast hi) (Set.mem_univ τ) le_rfl hDi
    refine hb.trans ?_
    calc (i.factorial : ℝ) * Real.exp (Eb τ) * D ^ i
        ≤ H ^ i * Real.exp (Eb τ) * D ^ i := by gcongr
      _ = (H * Ch * A * κ ^ 2 * S) ^ i * Real.exp (Eb τ) := by
          rw [mul_right_comm, ← mul_pow, show H * D =
            H * Ch * A * κ ^ 2 * S by unfold D; ring]
  · rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (sumReExp_le_add qb Ξ hqb Ms hoff τ τ') hA0
    have h2 := mul_le_mul_of_nonneg_left hMs hA0
    simp only [Eb, smul_eq_mul]; linarith
/-- The bound allows total direction norm up to `(k + 1) * S`. This includes unit directions
with `S = 1` and arbitrary directions with a prescribed total norm. -/
theorem movedBaseKernel_bounds {Ch : ℝ} (hCh1 : 1 ≤ Ch) (hC : ∀ i ≤ 40, ∀ v : imaginaryQuaternions,
      ‖iteratedFDeriv ℝ i (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) v‖ ≤ Ch)
    (ℓ : StepParameters) (x : ℝ) (ha : 1 ≤ ℓ.coupling) (hx : 1 ≤ x) {n : ℕ} [NeZero n]
    (W₀ : (stepBlockFrame ℓ.side n).GaugeField 0) (V : TorusField n)
    (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0)
    {k : ℕ} (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions) (S : ℝ)
    (hS1 : 1 ≤ S) (hXS : ∑ l, ‖X l‖ ≤ ((k : ℝ) + 1) * S) :
    ContDiff ℝ 40 (movedBaseKernel ℓ x W₀ V b c X) ∧ (∀ τ, 0 < movedBaseKernel ℓ x W₀ V b c X τ) ∧
    (∀ τ, ∀ i ≤ 40, ‖iteratedFDeriv ℝ i (movedBaseKernel ℓ x W₀ V b c X) τ‖ ≤
      ((Nat.factorial 40 : ℝ) * Ch * (ℓ.coupling * x) * ((k : ℝ) + 1) ^ 2 * S) ^ i * movedBaseKernel ℓ x W₀ V b c X τ) ∧
    ∀ τ τ', movedBaseKernel ℓ x W₀ V b c X τ ≤
      Real.exp (2 * (ℓ.coupling * x) * k) * movedBaseKernel ℓ x W₀ V b c X τ' := by
  obtain ⟨hreg, hpos, hjet, hosc⟩ := movedBaseKernel_estimates ℓ x
    (one_le_mul_of_one_le_of_one_le ha hx) W₀ V b c X
  refine ⟨hreg, hpos, fun τ i hi => hjet τ i hi (k + 1) S Ch (Nat.factorial 40)
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (le_add_of_nonneg_right zero_le_one) hS1 hXS hCh1
    (by positivity) ?_ (fun j _ hj v _ => hC j (hj.trans hi) v), hosc⟩
  exact_mod_cast i.factorial_le_pow.trans (Nat.pow_le_pow_left (hi.trans (by decide)) i)
theorem kernelAlongPerturbationBounds_of_iteratedDerivBounded : KernelAlongPerturbationBounds := by
  obtain ⟨Ch, hCh1, hC⟩ := jetMajorant40 QuaternionExponential.iteratedDerivBounded_holds
  have hfac1 : (1 : ℝ) ≤ (Nat.factorial 40 : ℝ) := by exact_mod_cast Nat.factorial_pos 40
  refine ⟨(Nat.factorial 40 : ℝ) * Ch, one_le_mul_of_one_le_of_one_le hfac1 hCh1, ?_⟩
  intro ℓ x ha hx n _ W V k c X hu
  let B := baseChoices ℓ W; let w : ℝ := 1 / (B.card : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let f := fun (b : (stepBlockFrame ℓ.side n).Cell → (stepBlockFrame ℓ.side n).Site 0) => movedBaseKernel ℓ x W V b c X
  have hdirs : ∑ l, ‖X l‖ ≤ ((k : ℝ) + 1) * 1 := by
    simp only [hu _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; linarith
  have hb := fun b => movedBaseKernel_bounds hCh1 hC ℓ x ha hx W V b c X 1 le_rfl hdirs
  have hs : ContDiff ℝ 40 (fun τ => ∑ b ∈ B, f b τ) := ContDiff.sum fun b _ => (hb b).1
  have hsum : kernelAlongPerturbation ℓ x W V c X = fun τ => w • ∑ b ∈ B, f b τ := rfl; rw [hsum]
  refine ⟨hs.const_smul w, fun τ => mul_nonneg hw (Finset.sum_nonneg fun b _ => ((hb b).2.1 τ).le), ?_, ?_⟩
  · intro τ i hi; have hi' : (i : WithTop ℕ∞) ≤ 40 := by exact_mod_cast hi
    rw [iteratedFDeriv_const_smul_apply' (hs.of_le hi').contDiffAt, norm_smul, Real.norm_of_nonneg hw,
      iteratedFDeriv_fun_sum_apply fun b _ => ((hb b).1.of_le hi').contDiffAt]
    simp only [smul_eq_mul]; rw [mul_left_comm _ w]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hw; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by simpa only [mul_one] using (hb b).2.2.1 τ i hi
  · intro τ; simp only [smul_eq_mul]; rw [mul_left_comm _ w]
    refine mul_le_mul_of_nonneg_left ?_ hw; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => (hb b).2.2.2 τ 0
end YangMills.Construction.KernelVariation
namespace YangMills.Construction
open scoped Quaternion Nat
open MeasureTheory BlockAverages LumpContours TorusFields TorusLumps KernelVariation
namespace KernelCumulants
theorem norm_iteratedFDeriv_exp_zero_le {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [Algebra ℚ 𝔸]
    [CompleteSpace 𝔸] {i : ℕ} (hi : 1 ≤ i) : ‖iteratedFDeriv ℝ i (NormedSpace.exp : 𝔸 → 𝔸) 0‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [(NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := 𝔸)).iteratedFDeriv_eq_sum_of_completeSpace, one_mul]
  have hp (v : Fin i → 𝔸) : ‖NormedSpace.expSeries ℝ 𝔸 i v‖ ≤ (i ! : ℝ)⁻¹ * ∏ l, ‖v l‖ := by
    have hn : ‖NormedSpace.expSeries ℝ 𝔸 i‖ ≤ (i ! : ℝ)⁻¹ := by
      unfold NormedSpace.expSeries
      have := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (𝕜 := ℝ) (A := 𝔸) (n := i) hi
      refine (norm_smul_le ((i ! : ℝ)⁻¹) (ContinuousMultilinearMap.mkPiAlgebraFin ℝ i 𝔸)).trans ?_
      rw [norm_inv, Real.norm_natCast]; exact le_of_le_of_eq (b := (i ! : ℝ)⁻¹ * 1) (by gcongr) (mul_one _)
    refine ((NormedSpace.expSeries ℝ 𝔸 i).le_opNorm v).trans ?_; gcongr
  calc ‖∑ σ : Equiv.Perm (Fin i), NormedSpace.expSeries ℝ 𝔸 i (fun l => m (σ l))‖
      ≤ ∑ σ : Equiv.Perm (Fin i), (i ! : ℝ)⁻¹ * ∏ l, ‖m l‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => (hp _).trans (le_of_eq ?_))
        congr 1; exact Equiv.prod_comp σ fun l => ‖m l‖
    _ = ∏ l, ‖m l‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        have : (i ! : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
        field_simp
theorem norm_expImaginary_at_zero {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun w : imaginaryQuaternions => NormedSpace.exp (w : ℍ[ℝ])) 0‖ ≤ 1 := by
  have h : AnalyticOnNhd ℝ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) Set.univ := fun x _ => NormedSpace.exp_analytic x
  have hc : ContDiff ℝ ⊤ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) := h.contDiff
  have hb := ScaleDerivatives.norm_iteratedFDeriv_affine_le (x := 0) (n := i)
    imaginaryQuaternions.subtypeL.toContinuousAffineMap (Submodule.norm_subtypeL_le imaginaryQuaternions)
    (hc.of_le le_top).contDiffAt (le_refl i)
  rw [ContinuousLinearMap.coe_toContinuousAffineMap, map_zero] at hb
  exact hb.trans (norm_iteratedFDeriv_exp_zero_le (𝔸 := ℍ[ℝ]) hi)
theorem factorial_le_two_pow {i : ℕ} (hi : i ≤ 3) : (i.factorial : ℝ) ≤ 2 ^ i := by
  interval_cases i <;> norm_num [Nat.factorial]
-- Through order three the derivative norms of log at one are 0, 1, 1, 2.
theorem log_bound {k : ℕ} (hk : 1 ≤ k) (hk3 : k ≤ 3) {a : ℝ} (ha : 0 ≤ a) : k ! * (∑ i ∈ Finset.range (k + 1),
    ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖) * (18 * a) ^ k ≤ (60 * a) ^ k := by
  rw [mul_pow, mul_pow, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hn (i : ℕ) : ‖iteratedFDerivWithin ℝ i Real.log (Set.Ioi 0) 1‖ =
      if i = 0 then (0 : ℝ) else ((i - 1).factorial : ℝ) := by
    rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (Set.mem_Ioi.mpr zero_lt_one),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    cases i with
    | zero => simp
    | succ i =>
      rw [iteratedDeriv_succ', Real.deriv_log', iteratedDeriv_eq_iterate, iter_deriv_inv]
      simp [norm_mul, norm_pow]
  simp_rw [hn]
  interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.factorial]
end KernelCumulants

open KernelCumulants in
/-- Differentiate the actual product of moved kernels under the integral. Its global
bound gives domination. At zero the sharper exponential estimate gives a relative
bound on each derivative, so that the normalization cancels on taking the log. -/

theorem TorusLumps.kernelMassCumulantBound : KernelMassCumulantBound := by
  intro ℓ x n _ Ξ _ μ₀ ρ W b V hs hρ hk hpos k c X
  classical
  let μ := μ₀.withDensity ρ; let F (ξ : Ξ) := movedBaseKernel ℓ x (W ξ) V (b ξ) c X
  let M (τ : Fin k → ℝ) := ∫ ξ, F ξ τ ∂μ
  have hF (ξ) := movedBaseKernel_estimates ℓ x hs (W ξ) V (b ξ) c X
  have hm (τ) : Measurable fun ξ => F ξ τ := Finset.measurable_fun_prod _ fun d _ => hk (perturb c X τ V) d
  have hmass (τ) : kernelMass ℓ x μ₀ ρ W b (perturb c X τ V) = M τ := by
    unfold M
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ξ => ((hF ξ).2.1 τ).le) (hm τ).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_withDensity_eq_lintegral_mul μ₀ hρ (hm τ).ennreal_ofReal).symm
  have hm0 : 0 < M 0 := by rwa [← hmass, perturb_zero]
  have hi : Integrable (fun ξ => F ξ 0) μ := Integrable.of_integral_ne_zero hm0.ne'
  obtain ⟨Ch, hCh, he⟩ := jetMajorant40 QuaternionExponential.iteratedDerivBounded_holds
  let S := 1 + ∑ l, ‖X l‖
  have hS : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hκ : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hX : ∑ l, ‖X l‖ ≤ ((k : ℝ) + 1) * S :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (zero_le_one.trans hS) hκ)
  let D := 2 * Ch * (ℓ.coupling * x) * ((k : ℝ) + 1) ^ 2 * S
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hCh) hs) (one_le_pow₀ hκ)) hS
  let B := Real.exp (2 * (ℓ.coupling * x) * k)
  have hdom (ξ) (i : ℕ) (hi : i ≤ 3) (τ : Fin k → ℝ) (_ : τ ∈ Set.univ) :
      ‖iteratedFDeriv ℝ i (F ξ) τ‖ ≤ D ^ 3 * B * F ξ 0 := by
    refine ((hF ξ).2.2.1 τ i (by omega) (k + 1) S Ch 2 hκ (by simp) hS hX hCh
      (by norm_num) (factorial_le_two_pow hi) (fun j _ hj v _ => he j (by omega) v)).trans ?_
    rw [mul_assoc (D ^ 3)]
    exact mul_le_mul (pow_le_pow_right₀ hD hi) ((hF ξ).2.2.2 τ 0) ((hF ξ).2.1 τ).le
      (pow_nonneg (zero_le_one.trans hD) _)
  obtain ⟨hreg, hder⟩ := ParametricIntegral.contDiffOnIntegralStatement_holds μ k 3 Set.univ F _
    isOpen_univ (hi.const_mul (D ^ 3 * B))
    (fun ξ => ((hF ξ).1.of_le (by exact_mod_cast (show (3 : ℕ) ≤ 40 by norm_num))).contDiffOn)
    (fun τ _ => (hm τ).aestronglyMeasurable) hdom
  have hsm : ContDiff ℝ 3 M := contDiffOn_univ.mp hreg
  refine ⟨by simpa only [hmass] using hsm.contDiffAt (x := 0), fun hk1 hk3 hu => ?_⟩
  have hk' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  have hdir : ∑ l, ‖X l‖ ≤ (3 : ℝ) * 1 := by
    simpa only [hu _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hk'
  let a := ℓ.coupling * x
  have hj (i : ℕ) (hi' : i ≤ k) : ‖iteratedFDeriv ℝ i M 0‖ ≤ (18 * a) ^ i * M 0 := by
    unfold M; rw [← integral_const_mul]
    refine hder i (by omega) 0 (Set.mem_univ _) _ (hi.const_mul ((18 * a) ^ i)) fun ξ => ?_
    have he0 := (hF ξ).2.2.1 0 i (by omega) 3 1 1 2 (by norm_num) hk' le_rfl hdir le_rfl
      (by norm_num) (factorial_le_two_pow (by omega)) (fun j hj _ v hv => by
        rw [hv rfl]
        exact norm_expImaginary_at_zero hj)
    rw [show 2 * 1 * (ℓ.coupling * x) * 3 ^ 2 * 1 = 18 * a by unfold a; ring] at he0
    exact he0
  let U := {τ | 0 < M τ}
  have hU : IsOpen U := isOpen_lt continuous_const hsm.continuous
  have hsU : ContDiffOn ℝ k M U := (hsm.of_le (by exact_mod_cast hk3 : (k : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hlog := PolymerCumulant.norm_iteratedFDeriv_log_le hk1 le_rfl hU (show 0 ∈ U from hm0) hsU (fun _ h => h) hj
  unfold mixedDeriv; simp_rw [hmass]; rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ k (fun τ => Real.log (M τ)) 0).le_opNorm (fun l => Pi.single l 1)).trans ?_
  simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  exact hlog.trans (log_bound hk1 hk3 (zero_le_one.trans hs))
end YangMills.Construction
end
