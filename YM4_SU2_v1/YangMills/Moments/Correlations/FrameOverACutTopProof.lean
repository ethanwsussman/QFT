import Mathlib.LinearAlgebra.Center
import Mathlib.Analysis.Calculus.Taylor
import YangMills.Response.Frames.FlatResponsesAreScalarProof
import YangMills.Flow.ColdIntegralIsTheColdStepProof
import YangMills.Moments.Correlations.CurlOverAReference
namespace YangMills.Construction.MomentMethod
open scoped Quaternion Classical
section
variable {F : BlockAverages.BlockFrame}
noncomputable def decayWeightedNorm (δ : ℝ) (Y : F.Cell) (D : F.Cell → Fin 4 → BlockAverages.imaginaryQuaternions) : ℝ :=
  ∑ z ∈ ColdStepAtMirrorFrames.finiteCells F, ∑ i : Fin 4,
    Real.exp (-(δ / 2 * (BlockAverages.cellSupDist Y z : ℝ))) * ‖D z i‖
def coldFormCoordinateStatement : Prop :=
  ∀ (a : ℝ) (L : ℕ) (c : ColdStepAtMirrorFrames.ColdChainParameters), Odd L → c.Admissible a L → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (F : BlockAverages.BlockFrame) (b : F.Site F.depth × Fin 4) (D : F.Cell → Fin 4 → BlockAverages.imaginaryQuaternions)
      (X : BlockAverages.imaginaryQuaternions), ColdStepAtMirrorFrames.IsBlockTorus L F →
      b ∈ BlockAverages.chordBonds (ColdStepAtMirrorFrames.finiteCells F) → ‖X‖ = 1 →
      (∀ u : ℝ, 0 ≤ u → u ≤ 1 → ColdStepAtMirrorFrames.IsSmallCurvature c.σA
        (ColdStepAtMirrorFrames.leftTranslate (fun y i => u • D y i) (BlockAverages.flatTopField (F := F)))) →
      ‖((ColdStepAtMirrorFrames.torusCoordinate a c.ρA b
          (ColdStepAtMirrorFrames.leftTranslate D (BlockAverages.flatTopField (F := F))) -
          WeightedResponses.flatLinearPart a c.ρA X b D : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        K * decayWeightedNorm c.δ₁ (BlockAverages.enclosingCell b.1) D ^ 2 ∧
      ‖((WeightedResponses.flatLinearPart a c.ρA X b D : BlockAverages.imaginaryQuaternions) : ℍ[ℝ])‖ ≤
        K * decayWeightedNorm c.δ₁ (BlockAverages.enclosingCell b.1) D
end

open BlockAverages ColdStepAtMirrorFrames WeightedResponses
namespace ColdFormCoordinate
variable {F : BlockFrame}
private noncomputable def allTopBonds (F : BlockFrame) : Finset (F.Site F.top × Fin 4) := finiteCells F ×ˢ Finset.univ
private theorem norm_sub_sub_deriv_le_of_deriv2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ → E) (K : ℝ)
    (hp : ∀ u ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 p u)
    (hK : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖deriv (deriv p) u‖ ≤ K) : ‖p 1 - p 0 - deriv p 0‖ ≤ K := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have h := taylor_mean_remainder_bound (n := 1) (f := p) (C := K) (a := 0) (b := 1)
    (fun t ht => ((hp t ht).of_le (by norm_num)).contDiffWithinAt)
    (Set.right_mem_Icc.2 zero_le_one) (fun t ht => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1 + 1) hu ((hp t ht).of_le (by norm_num)) ht,
        iteratedDeriv_succ, iteratedDeriv_one]
      exact hK t ht)
  have e := iteratedDerivWithin_eq_iteratedDeriv (n := 1) hu ((hp 0 h0).of_le (by norm_num)) h0
  rw [taylorWithinEval_succ p 0, taylor_within_zero_eval] at h
  rw [sub_sub]; simpa [Nat.factorial, e, iteratedDeriv_one] using h
private theorem contDiffAt_line_and_derivs {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : P → E) (v : P) (hJ : ContDiffAt ℝ 3 J 0) :
    ContDiffAt ℝ 3 (fun τ : ℝ => J (τ • v)) 0 ∧ deriv (fun τ : ℝ => J (τ • v)) 0 = fderiv ℝ J 0 v ∧
      deriv (deriv fun τ : ℝ => J (τ • v)) 0 = iteratedFDeriv ℝ 2 J 0 ![v, v] := by
  have hl : ContDiff ℝ 3 (fun t : ℝ => t • v) := contDiff_id.smul contDiff_const
  have hJ' : ContDiffAt ℝ 3 J ((0 : ℝ) • v) := by simpa using hJ
  refine ⟨hJ'.comp (0 : ℝ) hl.contDiffAt, ?_, ?_⟩
  · simpa using LineCalculus.deriv_along_line (d := v) (hJ.differentiableAt (by norm_num))
  · simpa [iteratedFDeriv_two_apply] using LineCalculus.second_deriv_along_line (d := v)
      (hJ.of_le (show (2 : WithTop ℕ∞) ≤ 3 from by norm_num))
private theorem eq_smul_of_unit_eigen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →ₗ[ℝ] E)
    (r : E → ℝ) (hT : ∀ X : E, ‖X‖ = 1 → T X = r X • X) (X₀ : E) (hX₀ : ‖X₀‖ = 1) (v : E) : T v = r X₀ • v := by
  obtain ⟨a, ha⟩ := T.exists_eq_smul_id_of_forall_notLinearIndependent fun x hi => by
    obtain ⟨u, hu, hxu⟩ := UnitSphereBounds.exists_unit_smul_of_unit X₀ hX₀ x
    apply (LinearIndependent.pair_iff' (hi.ne_zero 0)).1 hi (r u)
    change r u • x = T x; rw [hxu, map_smul, hT u hu, smul_comm]
  have hX : X₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hX₀]; exact one_ne_zero)
  have h : a = r X₀ := smul_left_injective ℝ hX (by
    simpa only [ha] using! hT X₀ hX₀)
  exact (congrArg (fun f : E →ₗ[ℝ] E => f v) ha).trans (congrArg (fun c : ℝ => c • v) h)

section Estimates
variable {a : ℝ} {L : ℕ} {c : ColdChainParameters}
private theorem estimatesAt_of (hc : c.Admissible a L) (hF : IsBlockTorus L F) {W : F.GaugeField F.top}
    (hW : IsSmallCurvature c.σA W) : c.EstimatesAt a c.σA W :=
  hc.estimates F c.σA W hF hc.positivity.2.2.2.1 le_rfl hW
private theorem contDiffThree_coordinate (hc : c.Admissible a L) (hF : IsBlockTorus L F) {b : F.Site F.depth × Fin 4}
    (hb : b ∈ chordBonds (finiteCells F)) {W : F.GaugeField F.top} (hW : IsSmallCurvature c.σA W) :
    ContDiffThreeAlongBonds (torusCoordinate a c.ρA b) W := fun k cc X =>
  (((estimatesAt_of hc hF hW).coordinates b hb).1 k cc X).contDiffAt
private noncomputable def halfRateWeight (δ : ℝ) (Y : F.Cell) (e : ↥(allTopBonds F)) : ℝ :=
  Real.exp (-(δ / 2 * (cellSupDist Y e.1.1 : ℝ)))
/-- Share the exponential decay equally between up to two derivative slots. -/
private theorem norm_coordinate_jet (hc : c.Admissible a L)
    (hF : IsBlockTorus L F) {b : F.Site F.depth × Fin 4} (hb : b ∈ chordBonds (finiteCells F)) {W : F.GaugeField F.top}
    (hW : IsSmallCurvature c.σA W) (v : ↥(allTopBonds F) → imaginaryQuaternions) (k : ℕ) (hk : 1 ≤ k) (hk₂ : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (formComposition (allTopBonds F) (torusCoordinate a c.ρA b) W) 0 (fun _ => v)‖ ≤
      c.N k * (∑ e, halfRateWeight c.δ₁ (enclosingCell b.1) e * ‖v e‖) ^ k := by
  have hδ := hc.positivity.1
  have hN := hc.positivity.2.2.2.2.2.1 k
  let Y := enclosingCell b.1; let w := halfRateWeight (F := F) c.δ₁ Y
  have jet := (formCompositionJet_holds imaginaryQuaternions F F.top (allTopBonds F) (torusCoordinate a c.ρA b) W
    (contDiffThree_coordinate hc hF hb hW)).2.2
  refine (jet k (fun cc => c.N k * ∏ i, w (cc i)) (by omega)
    (fun cc => mul_nonneg hN.le (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)) ?_ (fun _ => v)).trans ?_
  · refine @fun cc X hX => (((estimatesAt_of hc hF hW).coordinates b hb).2 k (fun j => (cc j).1) X hk hX).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    let d := (bondListDistance Y (fun i => (cc i).1) : ℝ)
    refine le_trans (b := ∏ _ : Fin k, Real.exp (-(c.δ₁ / 2 * d))) ?_
      (Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_)
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_le_exp]
      change -c.δ₁ * d ≤ _; have h : (k : ℝ) ≤ 2 := by exact_mod_cast hk₂
      have hd : 0 ≤ d := Nat.cast_nonneg _; nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg hδ.le hd)]
    · have h : cellSupDist Y (cc i).1.1 ≤ bondListDistance Y (fun j => (cc j).1) :=
        Finset.le_sup (f := fun j => cellSupDist Y (cc j).1.1) (Finset.mem_univ i)
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)))
  · rw [Finset.sum_pow', Fintype.piFinset_univ, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun cc _ => by simp only [w, Y, Finset.prod_mul_distrib, mul_assoc])
end Estimates

private theorem sum_halfRateWeight_eq (δ : ℝ) (Y : F.Cell) (D : F.Cell → Fin 4 → imaginaryQuaternions) :
    ∑ e : ↥(allTopBonds F), halfRateWeight δ Y e * ‖D e.1.1 e.1.2‖ = decayWeightedNorm δ Y D := by
  unfold halfRateWeight decayWeightedNorm
  rw [Finset.sum_coe_sort (allTopBonds F) fun e => Real.exp (-(δ / 2 * (cellSupDist Y e.1 : ℝ))) * ‖D e.1 e.2‖]
  unfold allTopBonds; rw [Finset.sum_product]
end ColdFormCoordinate

open ColdFormCoordinate in
theorem coldFormCoordinateStatement_holds (hFl : FlatCoordinatesScalar)
    : coldFormCoordinateStatement := fun a L c hL hc => by
  have hN1 : 0 < c.N 1 := hc.positivity.2.2.2.2.2.1 1
  have hN2 : 0 < c.N 2 := hc.positivity.2.2.2.2.2.1 2
  refine ⟨c.N 2 + c.N 1, by positivity, ?_⟩
  intro F b D X hF hb hX hsmall; obtain ⟨n, hn, hext⟩ := hF.2
  have hs : ∀ i, 0 < F.extent i := fun i => by rw [hext i]; omega
  set G := torusCoordinate a c.ρA b with hG
  set v : ↥(allTopBonds F) → imaginaryQuaternions := fun e => D e.1.1 e.1.2 with hv
  set P : ℝ → F.GaugeField F.top := fun u => leftTranslate (fun y i => u • D y i) (uniformField F F.top) with hP
  set p : ℝ → imaginaryQuaternions := fun u => G (P u) with hp
  set Sz := decayWeightedNorm c.δ₁ (enclosingCell b.1) D with hSz
  have hSz0 : 0 ≤ Sz := by
    refine Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun i _ => by positivity
  have hsmall' : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsSmallCurvature c.σA (P u) := fun u hu => hsmall u hu.1 hu.2
  have hzero (τ : ℝ) : extendByZero (τ • v) = fun y i => τ • D y i := funext fun y => funext fun i => by
    unfold extendByZero
    rw [dif_pos (show (y, i) ∈ allTopBonds F from
      Finset.mem_product.2 ⟨TopLevelSites.mem_finiteCells hs _, Finset.mem_univ _⟩)]
    rfl
  have hshift (u τ : ℝ) : P (u + τ) = leftTranslate (extendByZero (τ • v)) (P u) := by
    rw [hzero]; funext y i
    simp only [hP, leftTranslate, ColdStepAtMirrorFrames.uniformField, mul_one]
    rw [add_comm u τ, BlockAverages.expUnit_line_add]
  have hline (u : ℝ) : (fun τ : ℝ => formComposition (allTopBonds F) G (P u) (τ • v)) = fun τ => p (u + τ) := by
      funext τ; simp only [hp, hshift, formComposition]
  have hstep (u) (hu : u ∈ Set.Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 p u ∧ ‖deriv (deriv p) u‖ ≤ c.N 2 * Sz ^ 2 := by
    have hW := hsmall' u hu
    obtain ⟨hc3, -, -⟩ := formCompositionJet_holds imaginaryQuaternions F F.top (allTopBonds F) G (P u) (contDiffThree_coordinate hc hF hb hW)
    obtain ⟨l1, -, l3⟩ := contDiffAt_line_and_derivs _ v hc3; rw [hline u] at l1 l3
    constructor
    · have h1 : ContDiffAt ℝ 3 (fun x : ℝ => x - u) u := contDiffAt_id.sub contDiffAt_const
      have l1' : ContDiffAt ℝ 3 (fun τ => p (u + τ)) (u - u) := by simpa using l1
      simpa [Function.comp_def] using ContDiffAt.comp (g := fun τ => p (u + τ)) (f := fun x : ℝ => x - u) u l1' h1
    · have e1 : deriv (fun τ => p (u + τ)) = fun τ => deriv p (u + τ) := funext fun τ => deriv_comp_const_add p u τ
      rw [e1, deriv_comp_const_add (deriv p) u 0, add_zero] at l3; rw [l3]
      have h := norm_coordinate_jet hc hF hb hW v 2 (by decide) le_rfl
      rw [show (![v, v] : Fin 2 → _) = fun _ => v by funext i; fin_cases i <;> rfl]
      rwa [sum_halfRateWeight_eq] at h
  have hunif : P 0 = uniformField F F.top := funext fun y => funext fun i => by
    simp only [hP, leftTranslate, zero_smul, ColdStepAtMirrorFrames.uniformField, mul_one]
    exact TorusFields.expUnit_zero
  have hW0 : IsSmallCurvature c.σA (uniformField F F.top) := hunif ▸ hsmall' 0 (by simp)
  have hp0 : p 0 = 0 := by simp only [hp, hunif, hG]; exact (hFl a L c hL hc F b (0, 0) X hF hX).1
  have hp1 : p 1 = torusCoordinate a c.ρA b (leftTranslate D (uniformField F F.top)) := by
    simp only [hp, hP, one_smul, hG]
  have hd0 : deriv p 0 = flatLinearPart a c.ρA X b D ∧ ‖deriv p 0‖ ≤ c.N 1 * Sz := by
    obtain ⟨hc3, hsingle, -⟩ := formCompositionJet_holds imaginaryQuaternions F F.top (allTopBonds F) G (uniformField F F.top)
      (contDiffThree_coordinate hc hF hb hW0)
    obtain ⟨-, l2, -⟩ := contDiffAt_line_and_derivs _ v hc3
    have e1 : (fun τ : ℝ => formComposition (allTopBonds F) G (uniformField F F.top) (τ • v)) = p := funext fun τ => by
      simp only [formComposition, hzero, hp, hP]
    rw [e1] at l2
    rw [l2]; constructor
    case right =>
      have h := norm_coordinate_jet hc hF hb hW0 v 1 le_rfl (by decide)
      rwa [iteratedFDeriv_one_apply, sum_halfRateWeight_eq, pow_one] at h
    have e2 : v = ∑ e, singleBondForm e (v e) := (Finset.univ_sum_single v).symm
    nth_rewrite 1 [e2]
    rw [map_sum]
    have e3 (e : ↥(allTopBonds F)) : fderiv ℝ (formComposition (allTopBonds F) G (uniformField F F.top)) 0
      (singleBondForm e (v e)) = flatCoefficient a c.ρA X b e.1 • D e.1.1 e.1.2 := by
      let T : imaginaryQuaternions →ₗ[ℝ] imaginaryQuaternions :=
        (fderiv ℝ (formComposition (allTopBonds F) G (uniformField F F.top)) 0).toLinearMap ∘ₗ
        LinearMap.single ℝ (fun _ : ↥(allTopBonds F) => imaginaryQuaternions) e
      have hT (Y) (hY : ‖Y‖ = 1) : T Y = flatCoefficient a c.ρA Y b e.1 • Y := by
        have h := hsingle 1 ![e] ![Y] (by decide); rw [iteratedFDeriv_one_apply] at h
        have he : (fun i : Fin 1 => ((![e] : Fin 1 → ↥(allTopBonds F)) i).1) = ![e.1] := funext fun i => by
          fin_cases i
          rfl
        rw [he] at h
        change fderiv ℝ (formComposition (allTopBonds F) G (uniformField F F.top)) 0
          ((LinearMap.single ℝ (fun _ : ↥(allTopBonds F) => imaginaryQuaternions) e) Y) = _
        rw [LinearMap.coe_single]; exact h.trans (hFl a L c hL hc F b e.1 Y hF hY).2
      have h := eq_smul_of_unit_eigen T (fun Y => flatCoefficient a c.ρA Y b e.1) hT X hX (v e)
      simpa only [T, LinearMap.comp_apply, LinearMap.coe_single, singleBondForm] using! h
    simp only [e3]; rw [Finset.sum_coe_sort (allTopBonds F) fun e => flatCoefficient a c.ρA X b e • D e.1 e.2]
    unfold allTopBonds flatLinearPart; rw [Finset.sum_product]
  have hT := norm_sub_sub_deriv_le_of_deriv2 p _ (fun u hu => (hstep u hu).1) (fun u hu => (hstep u hu).2)
  rw [hp0, sub_zero, hp1, hd0.1] at hT
  have hlin := hd0.2; rw [hd0.1] at hlin
  exact ⟨hT.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN1.le) (sq_nonneg _)),
    hlin.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hN2.le) hSz0)⟩
end YangMills.Construction.MomentMethod
namespace YangMills.Construction.MomentLaw
open scoped Quaternion Classical
section
open BlockAverages LumpContours ColdStepAtMirrorFrames StepSettings StepCosts TorusFields TorusLumps
open TopLevelSites BlockTrees ColdStepAtMirrorFrames.BlockOffsets ColdStepAtMirrorFrames.SmallUnits
namespace FineFieldBounds
private theorem bond_numeric_bounds {T ω e κ y x : ℝ} (hκ : 1 ≤ κ) (hT : 0 ≤ T) (hω : 0 ≤ ω) (he : 0 ≤ e)
    (hω1 : ω ≤ 1 / 64) (he1 : e ≤ 1 / 64) (hκT : κ * T ≤ 1 / 64) (hx : x ≤ κ * T ^ 2 + ω + κ * T + e)
    (hy : y ≤ κ * T) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) : x + y ≤ 1 / 2 ∧ x + y ≤ 100 * κ ^ 2 * (T + ω) + e ∧
    6 * (x + y) ^ 2 + κ * T ^ 2 + ω ≤ 100 * κ ^ 2 * (T + ω + e) ^ 2 + ω := by
  have hκ2 : κ ≤ κ ^ 2 := by nlinarith
  have hsq := mul_le_mul_of_nonneg_left (show T ^ 2 ≤ T by nlinarith) (zero_le_one.trans hκ)
  -- Absorb the quadratic remainder once to control both the log and its error.
  have hlin : x + y ≤ 3 * κ * (T + ω) + e := by linarith [le_mul_of_one_le_left hω hκ]
  refine ⟨by linarith, hlin.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg hT hω)) le_rfl), ?_⟩
  have hsum : x + y ≤ 3 * κ * (T + ω + e) := by linarith [le_mul_of_one_le_left he hκ]
  have hT2 : κ * T ^ 2 ≤ κ ^ 2 * (T + ω + e) ^ 2 :=
    mul_le_mul hκ2 (pow_le_pow_left₀ hT (by linarith) 2) (sq_nonneg _) (sq_nonneg _)
  nlinarith only [pow_le_pow_left₀ (add_nonneg hx0 hy0) hsum 2, hT2,
    show 0 ≤ κ ^ 2 * (T + ω + e) ^ 2 by positivity]
variable {R : StepSetup} {n : ℕ} [NeZero n]
private theorem field_eq_expUnit_mul (A : TorusBond n → imaginaryQuaternions) (η : FreeCoords
    (coldSettingOver R (expField 1 A)).free) (b : (coldSettingOver R (expField 1 A)).free) : (coldSettingOver R
    (expField 1 A)).field η b.1.1 b.1.2 = expUnit (frameCoord R.params R.anchorRadius R.depth R.frameReach
    (expField 1 A) b.1 + toImaginary (η b)) * expUnit (crossingComponent R.params A b.1) := by
  let s := coldSettingOver R (expField 1 A)
  have hb : (b.1.1, b.1.2) ∈ s.free := b.2
  have hg : gaugeAt (R := R) s.fine = fun _ => 1 := funext fun z => ColdImage.EvaluationMaps.gaugeAt_trivialField z
  change s.field η b.1.1 b.1.2 = _; rw [ChartSetting.field, dif_pos hb]
  unfold chartLink; rw [hg]
  simp only [inv_one, one_mul, mul_one, crossingComponent, show s.coarse = expField 1 A from rfl, expField, one_smul]
  split_ifs
  · rfl
  · rw [_root_.YangMills.Construction.TorusFields.expUnit_zero, mul_one] <;> rfl
private theorem bond_estimates (A : TorusBond n → imaginaryQuaternions)
    (M : TorusBond (n * R.params.side) → imaginaryQuaternions) (o : TorusSite (n * R.params.side))
    (D : ℕ) (v ω κ : ℝ) (hN : FramesNearResponse R A M o D v ω κ)
    (hκ : 1 ≤ κ) (hv : 0 ≤ v) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 64) (hρ : R.ballRadius ≤ 1 / 64)
    (hsm : κ * (((D : ℝ) + 1) * v) ≤ 1 / 64)
    (η : FreeCoords (coldSettingOver R (expField 1 A)).free) (hη : ∀ b, coordNorm (η b) ≤ R.ballRadius)
    (c : TorusBond (n * R.params.side)) (hcD : TorusFields.supDist c.1 o ≤ D) :
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne ((coldSettingOver R (expField 1 A)).field η c.1 c.2) ≤
        100 * κ ^ 2 * (weightedBondSize o v c + ω) + freeCoordSize (coldSettingOver R (expField 1 A)) η c ∧
    ‖minimalLog ((coldSettingOver R (expField 1 A)).field η c.1 c.2) - M c -
        freeImaginaryCoord (coldSettingOver R (expField 1 A)) η c‖ ≤
        100 * κ ^ 2 * (weightedBondSize o v c + ω + freeCoordSize (coldSettingOver R (expField 1 A)) η c) ^ 2 + ω := by
  have hT0 : 0 ≤ weightedBondSize o v c := by unfold weightedBondSize; positivity
  by_cases hc : c ∈ (coldSettingOver R (expField 1 A)).free
  · have hch : c ∈ chartBonds R.params.side n := hc
    have hform := field_eq_expUnit_mul A η ⟨c, hc⟩; simp only at hform
    have hfr := hN.frame_le c hch hcD; have hre := hN.response_le c hch hcD
    have hcr := hN.crossing_le c hch hcD
    have hκT : κ * weightedBondSize o v c ≤ 1 / 64 := by
      have h1 : (TorusFields.supDist c.1 o : ℝ) ≤ D := by exact_mod_cast hcD
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hv) (zero_le_one.trans hκ)).trans hsm
    set T := weightedBondSize o v c; set W := (coldSettingOver R (expField 1 A)).field η c.1 c.2
    set w := frameCoord R.params R.anchorRadius R.depth R.frameReach (expField 1 A) c
    set y := crossingComponent R.params A c; set p := toImaginary (η ⟨c, hc⟩)
    rw [freeImaginaryCoord, dif_pos hc, freeCoordSize, dif_pos hc]
    have hp : ‖p‖ ≤ 1 / 64 := (hη ⟨c, hc⟩).trans hρ
    have hwn : ‖w‖ ≤ κ * T ^ 2 + ω + κ * T := by
      have hdecomp : w = (w + y - M c) + (M c - y) := by module
      exact hdecomp.symm ▸ (norm_add_le _ _).trans (add_le_add hfr hre)
    obtain ⟨hsmall, n1, n2⟩ := bond_numeric_bounds hκ hT0 hω (norm_nonneg _) hω1 hp hκT
      ((norm_add_le w p).trans (add_le_add hwn le_rfl)) hcr (norm_nonneg _) (norm_nonneg _)
    have hdist : _root_.YangMills.Construction.ColdStepAtMirrorFrames.BlockOffsets.distFromOne W ≤ ‖w + p‖ + ‖y‖ :=
      hform.symm ▸ (distFromOne_mul _ _).trans (add_le_add (distFromOne_expUnit_le _) (distFromOne_expUnit_le _))
    refine ⟨hdist.trans n1, ?_⟩
    have hl : ‖minimalLog W‖ ≤ 2 * (‖w + p‖ + ‖y‖) :=
      (ResponseInTheExpansion.LogarithmOneStep.norm_minimalLog_le_two_mul W).trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
    have hprod := SmallUnits.norm_log_mul_sub_le (l := minimalLog W) (x := w + p) (y := y)
      (by rw [GaugeFixing.expUnit_minimalLog, hform])
      (by linarith only [hsmall, hl]) (by linarith only [hsmall, norm_nonneg y])
      (by linarith only [hsmall, norm_nonneg (w + p)])
    have hdecomp : minimalLog W - M c - p = (minimalLog W - (w + p) - y) + (w + y - M c) := by module
    erw [hdecomp]; refine (norm_add_le _ _).trans (le_trans ?_ n2)
    nlinarith only [hprod, hfr, pow_le_pow_left₀ (norm_nonneg _) hl 2,
      mul_nonneg (norm_nonneg (w + p)) (norm_nonneg y), sq_nonneg (‖w + p‖ + ‖y‖)]
  · have h1 : (coldSettingOver R (expField 1 A)).field η c.1 c.2 = 1 := by rw [ChartSetting.field, dif_neg hc]; rfl
    have hch : c ∉ chartBonds R.params.side n := hc
    have hlog : minimalLog (1 : UnitQuaternion) = 0 := by
      rw [← _root_.YangMills.Construction.TorusFields.expUnit_zero]
      exact minimalLog_expUnit (by simpa using Real.pi_pos)
    rw [h1, freeImaginaryCoord, dif_neg hc, freeCoordSize, dif_neg hc, hN.eq_zero_of_not_mem c hch,
      hlog, distFromOne_one]
    simp only [sub_self, norm_zero, add_zero]
    constructor <;> positivity
end FineFieldBounds
open FineFieldBounds in
theorem fineFieldOverCutTop : fineFieldOverCutTopStatement := by
  intro R n _ A M o D v ω κ hN hκ hv hω hω1 hρ hsm η hη
  have hb := bond_estimates A M o D v ω κ hN hκ hv hω hω1 hρ hsm η hη
  refine ⟨fun c => ?_, fun c hc => (hb c hc).1, fun c hc => (hb c hc).2, fun c => ?_, hN.curl_le⟩
  · unfold freeCoordSize
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl
  · unfold freeImaginaryCoord freeCoordSize; split_ifs
    · exact le_rfl
    · simp
end

open ResponseInTheExpansion.LogarithmOneStep (frameLieForm responseOfLieForm_eq)
variable {P : TorusLumps.StepParameters} {n : ℕ} [NeZero n] in
private theorem decayWeightedNorm_frameLieForm (κ : ℝ) (t : ℕ) (A : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions)
    (Y : TorusFields.TorusSite n) :
    MomentMethod.decayWeightedNorm (F := TorusFields.torusFrame P.side t n) κ
      (StepCosts.torusSiteInFrame (TorusFields.torusFrame P.side t n) (TorusFields.torusFrame P.side t n).top Y)
      (frameLieForm (TorusFields.torusFrame P.side t n) A) = MomentLaw.weightedFormSize (κ / 2) Y A := by
  set F := TorusFields.torusFrame P.side t n with hFdef
  have hext : ∀ i, F.extent i = n := fun _ => rfl
  have hper := TopLevelSites.period_top_of_extent (F := F) hext
  unfold MomentMethod.decayWeightedNorm MomentLaw.weightedFormSize frameLieForm
  rw [← TopLevelSites.cellsOfSites_univ hext]; unfold TorusFields.cellsOfSites
  have hinj : Function.Injective (StepCosts.torusSiteInFrame (n := n) F F.top) :=
    Function.LeftInverse.injective (TopLevelSites.toTorusSite_torusSiteInFrame hper)
  erw [Finset.sum_image hinj.injOn, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun l _ => ?_
  have hdist : BlockAverages.cellSupDist (StepCosts.torusSiteInFrame F F.top Y) (StepCosts.torusSiteInFrame F F.top y) =
      TorusFields.supDist Y y := by
    rw [hFdef, TorusFrame.cellSupDist_torusFrame, TorusFrame.siteOfCell_torusSiteInFrame, TorusFrame.siteOfCell_torusSiteInFrame]
  erw [hdist, TopLevelSites.toTorusSite_torusSiteInFrame hper y]
theorem frameOverCutTop_holds (hcoord : MomentMethod.coldFormCoordinateStatement)
    (hmirror : ColdStepAtMirrorFrames.ReflectedFrameChainBounds)
    : MomentLaw.frameOverCutTopStatement := fun P c ha hodd hc => by
  obtain ⟨K₁, hK₁, hcoordAt⟩ := hcoord P.coupling P.side c hodd hc
  have hpos := hc.classical.1
  have hs₀ : 0 < c.s₀ := hpos.2.2.1
  have hK : 0 < c.K := hpos.2.2.2.2.2.1
  have hsσ : c.s₀ ≤ c.σA := by linarith [hc.inequalities.2.2.1]
  -- The Taylor and mirror errors multiply distinct terms in the conclusion.
  refine ⟨max K₁ (2 * c.K * (4 / 5 * c.s₀)), le_max_of_le_left hK₁, ?_⟩
  intro t m n _ A hm hbig hn64 hcold; have htwo : 2 ≤ n := by omega
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact Finset.sum_eq_zero fun c' _ => by
      rw [ResponseInTheExpansion.responseKernel_eq_zero_of_tree hodd htwo _ _ _ c' hb, zero_smul]
  set F := TorusFields.torusFrame P.side t n with hFdef; have hext : ∀ i, F.extent i = n := fun _ => rfl
  have hodd' : Odd F.blockSide := hodd
  have hF : ColdStepAtMirrorFrames.IsBlockTorus P.side F := ⟨rfl, n, hn64, fun _ => rfl⟩
  have hper := TopLevelSites.period_top_of_extent (F := F) hext
  have hNZ : NeZero (n * F.blockSide) := (inferInstance : NeZero (n * P.side))
  have hNZs : NeZero (n * (TorusLumps.stepBlockFrame P.side n).blockSide) := (inferInstance : NeZero (n * P.side))
  set x := StepCosts.torusSiteInFrame F F.depth b.1 with hx
  set Y := TorusLumps.parentBlock P.side b.1 with hY
  have hcell : BlockAverages.enclosingCell x = StepCosts.torusSiteInFrame F F.top Y :=
    TopLevelSites.enclosingCell_torusSiteInFrame hext b.1
  have hchord := (ResponseInTheExpansion.SharedEstimates.mem_chartBonds_iff hodd htwo t b).mp hb
  set D : F.Cell → Fin 4 → BlockAverages.imaginaryQuaternions := frameLieForm F A with hD
  have htranslate : ∀ u : ℝ, ColdStepAtMirrorFrames.leftTranslate (fun y i => u • D y i) (BlockAverages.flatTopField (F := F)) =
      TorusFields.readAtLevel F F.top (MomentLaw.expField u A) := fun u => by
    funext z l
    simp only [ColdStepAtMirrorFrames.leftTranslate, BlockAverages.flatTopField, mul_one]; rfl
  have hsmall : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ColdStepAtMirrorFrames.IsSmallCurvature c.s₀ (TorusFields.readAtLevel F F.top (MomentLaw.expField u A)) := by
    rintro u h0 h1 ⟨z, μ, ν⟩ hq
    exact lt_of_eq_of_lt (TopLevelSites.plaquetteDefect_readAtLevel_eq hper _ _ _ _) (hcold u h0 h1 _ μ ν hq)
  obtain ⟨hw, hf⟩ := hcoordAt F (x, b.2) D WeightedResponses.unitGenerator hF hchord
    TrivialHessian.norm_unitGenerator (fun u h0 h1 p hp => by
      rw [htranslate]
      exact (hsmall u h0 h1 p hp).trans_le hsσ)
  have hunit : ColdStepAtMirrorFrames.leftTranslate D (BlockAverages.flatTopField (F := F)) =
      TorusFields.readAtLevel F F.top (MomentLaw.expField 1 A) := by
    simpa only [one_smul] using htranslate 1
  rw [hunit] at hw
  have hnorm : MomentMethod.decayWeightedNorm c.δ₁ (BlockAverages.enclosingCell (x, b.2).1) D =
      MomentLaw.weightedFormSize (c.δ₁ / 2) Y A := by
    show MomentMethod.decayWeightedNorm c.δ₁ (BlockAverages.enclosingCell x) D = _
    rw [hcell]; exact decayWeightedNorm_frameLieForm (P := P) c.δ₁ t A Y
  rw [hnorm] at hw hf
  have hbounds := hmirror P.coupling P.side c ha hodd hc F m (4 / 5 * c.s₀)
    (TorusFields.readAtLevel F F.top (MomentLaw.expField 1 A)) hF hm (by positivity)
    (by linarith) (fun _ => hbig) (by
      rw [show 5 / 4 * (4 / 5 * c.s₀) = c.s₀ by ring]
      exact hsmall 1 zero_le_one le_rfl)
  have hcross : MomentLaw.crossingComponent P A b =
      if BlockAverages.IsCrossingBond (F := F) (x, b.2) then A (Y, b.2) else 0 := by
    unfold MomentLaw.crossingComponent
    have e1 := TopLevelSites.isCrossingBond_torusSiteInFrame_iff (F := TorusLumps.stepBlockFrame P.side n) (fun _ => rfl) hodd htwo b.1 b.2
    have e2 := TopLevelSites.isCrossingBond_torusSiteInFrame_iff (F := F) hext hodd' htwo b.1 b.2
    have e3 : BlockAverages.IsCrossingBond (F := TorusLumps.stepBlockFrame P.side n)
        (StepCosts.torusSiteInFrame (TorusLumps.stepBlockFrame P.side n) 0 b.1, b.2) ↔
          BlockAverages.IsCrossingBond (F := F) (x, b.2) :=
      e1.trans e2.symm
    simp only [e3]
    rfl
  rw [responseOfLieForm_eq (ℓ := P) P.coupling c.ρA t A b, hcross]; constructor
  · rw [add_sub_add_right_eq_sub, add_comm (_ * _ ^ 2 : ℝ)]
    refine (norm_sub_le_norm_sub_add_norm_sub (StepCosts.frameCoord P c.ρA t m (MomentLaw.expField 1 A) b)
      (ColdStepAtMirrorFrames.torusCoordinate P.coupling c.ρA (x, b.2)
        (TorusFields.readAtLevel F F.top (MomentLaw.expField 1 A)))
      (WeightedResponses.flatLinearPart P.coupling c.ρA WeightedResponses.unitGenerator (x, b.2) D)).trans ?_
    exact add_le_add ((hbounds.deviation_le (x, b.2) hchord).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
      (hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  · rw [add_sub_cancel_right]
    have hS : 0 ≤ MomentLaw.weightedFormSize (c.δ₁ / 2) Y A := Finset.sum_nonneg fun e _ => by positivity
    exact hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
end YangMills.Construction.MomentLaw
