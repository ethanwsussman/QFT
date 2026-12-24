import YangMills.Expansion.Observables.MeanOfASlotOfOrderTwoProof
import YangMills.Expansion.Bounds.FlatFormOfTheMeanProof
namespace YangMills.Construction
open MeasureTheory ColdStepAtMirrorFrames Interpolation WeightedResponses FamilyNorms
  ConvexObservables Calculus
open BlockAverages hiding bondSpread
namespace ResponseInTheExpansion
namespace ExponentLocality
open scoped Classical
variable {F : BlockFrame}
theorem bondDeriv_exponent_eq (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) {x : ℝ} {f : LocalFamily}
    {V : F.GaugeField F.top} (hV : IsSmallCurvature (5 / 4 * T.σ) V) (hfin : Finite F.Cell)
    (hXc : ∀ V' : F.GaugeField F.top, IsSmallCurvature (5 / 4 * T.σ) V' →
      CellExponentBounds false T.a T.chainParams.ρA T.ballRadius x T.κ T.Ct (frameRadius x) V')
    (hR : CentredExpansionBounds false T.a T.chainParams.ρA T.ballRadius T.κ T.decayRate T.E T.energyRatio T.Ct T.L (frameRadius x) f V)
    {k : ℕ} (c : Fin k → F.Site F.top × Fin 4) (X : Fin k → imaginaryQuaternions) (hk : k ≤ 3)
    (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) :
    bondDeriv (fun V' => (coldHalfLawAt T x f).exponent V' η) V c X =
      ∑ Y' ∈ finiteCells F, bondDeriv (fun V' => cellExponent false T.a T.chainParams.ρA x (frameRadius x) Y' V' η) V c X -
        ∑ y' ∈ sitesOfCells (finiteCells F) F.depth,
          bondDeriv (fun V' => centredExpansion false T.a T.chainParams.ρA (frameRadius x) f y' η V') V c X := by
  refine bondDeriv_sum_sub_of_eventuallyEq (G := fun W => (coldHalfLawAt T x f).exponent W η)
    (P := fun Y W => cellExponent false T.a T.chainParams.ρA x (frameRadius x) Y W η) (Q := fun y W =>
    centredExpansion false T.a T.chainParams.ρA (frameRadius x) f y η W) ?_ (fun Y _ => ?_) (fun y _ => ?_)
  · filter_upwards [eventually_isSmallCurvature_of_bondSpread hV c X] with τ hτ
    exact SecondOrderSlotMean.coldHalfLaw_exponent_eq T (hXc _ hτ) η hη
  · exact (KernelSlots.contDiffAt_alongSpread
      (G := fun ζ W => cellExponent false T.a T.chainParams.ρA x (frameRadius x) Y W ζ)
      ((hXc V hV).smooth Y η k c X fun b => (hη b).le)).of_le (by exact_mod_cast hk)
  · exact (KernelSlots.contDiffAt_alongSpread
      (G := centredExpansion false T.a T.chainParams.ρA (frameRadius x) f y)
      (hR.smooth y η k c X fun b => (hη b).le)).of_le (by exact_mod_cast hk)
theorem expansion_at_one (a A : ℝ) (m : ℕ) (f : LocalFamily) (y : F.Site F.depth) (η : StepVariable (finiteCells F)) :
    interpolatedExpansion 1 a A m f y η = fun V' => centredExpansion false a A m f y η V' :=
  funext (interpolatedExpansion_segmentEnd false a A m f y η)

theorem sum_sites_le_sum_fineBonds (r : ℝ) (Z : F.Cell) :
    ∑ y ∈ sitesOfCells (finiteCells F) F.depth, Real.exp (-(r * cellSupDist (enclosingCell y) Z)) ≤
      ∑ b ∈ fineBonds F, Real.exp (-(r * cellSupDist (enclosingCell b.1) Z)) := by
  unfold fineBonds; rw [Finset.sum_product]; refine Finset.sum_le_sum fun y _ => ?_
  exact Finset.single_le_sum (f := fun _ : Fin 4 => Real.exp (-(r * cellSupDist (enclosingCell y) Z)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin 4))
end ExponentLocality
open ExponentLocality in
theorem exponentLocality_holds (hS : FiniteSumSizeBound) (hTwo : IteratedFDerivParamDiff)
    (hFB : interpolatedFramesStatement) (hB : CellExponentsBounded)
    (hRw : CentredExpansionsBounded) (hG : CubicTorusCellGeometry) : exponentLocalityStatement := by
  classical
  obtain ⟨⟨Cq, Cz₀, Cr, hP⟩, ⟨-, hg2⟩⟩ := hFB, hG
  choose! Wc hWc0 hWc using hg2
  let budget (κ L : ℝ) := max (CellDistanceSums.expCellCount (6 * κ / 2)) (Wc (6 * κ) * L ^ 4)
  have h64 : EventuallyInParameters fun T => 1 ≤ T.Cs ∧ 64 ≤ T.n₀ ∧ 1 ≤ T.coupling :=
    .of_floors (fun _ => 1) 64 1 fun _ _ hs hn hg => ⟨hs, hn, hg⟩
  refine ⟨fun T q => |Cz₀ T q| + 1, fun U => |U.Cs * (1 + U.energyRatio) * (budget U.κ U.L)|,
    fun T q => by positivity, fun T => abs_nonneg _, ?_⟩
  refine EventuallyInParameters.mono_ordered (hP.and (h64.and (EventuallyInParameters.and hB hRw))) ?_
  rintro T hDr ⟨hPT, ⟨hc, h64', hy1⟩, hXb, hRb⟩
  intro t x f F V k c X l₀ hst hrow hk hX; have hfl : T.coupling ≤ x := hst.coupling_le
  have hx1 : 1 ≤ x := hy1.trans hfl; have hx : 0 < x := by linarith
  set Q := coldHalfLawAt T x f with hQ
  obtain ⟨hconv, -, hsz⟩ := ResponseInTheExpansion.singleColdLaw_bounds (hPT t x hfl) hst
  obtain ⟨hLF, -, n, hside, hn⟩ := hst.torus; have hoddF : Odd F.blockSide := hLF ▸ hDr.odd_L
  have hcub : IsLargeCubicTorus F := ⟨n, h64'.trans hn, hside⟩
  have hfin := hst.torus.finite_cells (by omega)
  have hκ : 0 < T.κ := hDr.κ_pos; have hr6 : 0 < 6 * T.κ := by positivity
  have hWb := hWc (6 * T.κ) hr6 F hoddF hcub (c l₀).1; rw [hLF] at hWb
  set W := max (CellDistanceSums.expCellCount (6 * T.κ / 2)) (Wc (6 * T.κ) * (T.L : ℝ) ^ 4) with hW
  have hW0 : 0 ≤ W := (CellDistanceSums.expCellCount_pos (half_pos hr6)).le.trans (le_max_left _ _)
  have hWy := (sum_sites_le_sum_fineBonds (F := F) (6 * T.κ) (c l₀).1).trans
    (hWb.trans (le_max_right (CellDistanceSums.expCellCount (6 * T.κ / 2)) _))
  have hWY : ∑ Y ∈ finiteCells F, Real.exp (-(6 * T.κ * cellSupDist Y (c l₀).1)) ≤ W := by
    refine le_trans ?_ (le_max_left (CellDistanceSums.expCellCount (6 * T.κ / 2)) (Wc (6 * T.κ) * (T.L : ℝ) ^ 4))
    simpa only [neg_mul] using CellDistanceSums.sum_exp_neg_dist_le hr6 (finiteCells F) (c l₀).1
  have hρ : 0 < T.ballRadius := div_pos hDr.σ_pos (by norm_num)
  have hCs : 0 < T.Cs := zero_lt_one.trans_le hc; have hV := hst.small_curvature
  have hXc (V' : F.GaugeField F.top) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') :=
    (hXb t x F V' false hfl hst.torus hV').1
  have hR := hRb t x f F V false hfl hrow hst.torus hV
  let Cz := Cz₀ (momentParameters T); set Sv := StepVariable (finiteCells F) with hSv
  set m := frameRadius x with hm; set Z : F.Cell := (c l₀).1 with hZ
  set D : ℝ := (_root_.YangMills.Construction.BlockAverages.bondListDiameter c : ℝ) with hD
  obtain ⟨Ψ', K', hΨ', hconvex, -, -⟩ := hconv; have hΨc : Continuous Ψ' := hconvex.smooth.continuous
  have hdens : ballDensity (cutoffFactor T.ballRadius T.p) (Q.exponent V) =
    ballDensity (cutoffFactor T.ballRadius T.p) Ψ' := CutoffExpectation.density_congr (fun η hη => (hΨ' η hη).symm)
  let Hb : F.Cell → Sv → ℝ := fun Y ζ => bondDeriv (fun V' => cellExponent false T.a T.chainParams.ρA x m Y V' ζ) V c X
  let Hr : F.Site F.depth → Sv → ℝ := fun y =>
    if k ≤ 2 then fun ζ => bondDeriv (fun V' => centredExpansion false T.a T.chainParams.ρA m f y ζ V') V c X else 0
  let sb : F.Cell → ℝ := fun Y => (bondSpan Y c : ℝ)
  let hb : F.Cell → ℝ := fun Y => T.Cs * Real.exp (-(2 ^ 5 * T.κ * sb Y))
  let hr : F.Site F.depth → ℝ := fun y => T.Cs * T.energyRatio * Real.exp (-(2 ^ 4 * T.κ * sb (enclosingCell y)))
  have hE₃ : T.E ≤ T.energyRatio := le_div_self (zero_le_one.trans hDr.one_le_E) hDr.η₃_pos hDr.η₃_le_one
  have hE₃0 : 0 < T.energyRatio := (zero_lt_one.trans_le hDr.one_le_E).trans_le hE₃
  have hCq1 (q) : |Cz q| ≤ |Cz q| + 1 := by linarith
  have sizeb (Y) : HasLocalSize T.ballRadius (cutoffFactor T.ballRadius T.p) Ψ' (fun q => |Cz q| + 1) x T.κ
      (hb Y) (fun b : ↥(chordBonds (finiteCells F)) => (cellSupDist (enclosingCell b.1.1) Y : ℝ)) (Hb Y) := by
    have h1 := hsz.exponent_deriv (segmentEnd false) Y k c X zero_le_one le_rfl (by omega) hX
    simp only [lawAtTop, extendByZero_id_univ, interpolatedBlockExponent_segmentEnd] at h1
    exact hasLocalSize_mono hCq1 (by positivity) le_rfl (hasLocalSize_congr_density hdens h1)
  have sizer : ∀ y, HasLocalSize T.ballRadius (cutoffFactor T.ballRadius T.p) Ψ' (fun q => |Cz q| + 1) x T.κ
      (hr y) (fun b : ↥(chordBonds (finiteCells F)) =>
        (cellSupDist (enclosingCell b.1.1) (enclosingCell y) : ℝ)) (Hr y) := fun y => by
    unfold Hr; split_ifs with hk₂
    swap
    · exact SlotExpectation.hasLocalSize_zero (by unfold hr; positivity) (fun _ => by positivity)
    have h1 := hsz.expansion_deriv 1 T.E f y k c X zero_le_one le_rfl
      (by linarith [hDr.one_le_E]) hst.family_bounded hk₂ hX
    simp only [lawAtTop, extendByZero_id_univ, expansion_at_one] at h1
    have hE : 0 < T.E := zero_lt_one.trans_le hDr.one_le_E; have hη := hDr.η₃_pos
    have hif : (if k = 2 then T.E / T.η₃ else T.E) ≤ T.energyRatio := by
      split
      exacts [le_rfl, hE₃]
    refine hasLocalSize_mono hCq1 (by split_ifs <;> positivity) ?_
      (hasLocalSize_congr_density hdens h1)
    simp only [hr, sb]
    have hrpow : x ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (mul_le_mul_of_nonneg_left hif hCs.le)) (Real.exp_pos _).le
    exact mul_le_of_le_one_right (by split_ifs <;> positivity) hrpow
  have hcb : ∀ Y, ContDiffOn ℝ 1 (Hb Y) {η : Sv | ∀ b, ‖η b‖ < T.ballRadius} := fun Y η hη => by
    have hs := (hXb t x F V false hfl hst.torus hV).2 Y k c X η (fun b => (hη b).le)
    have h1 := (hTwo (Fin k → ℝ) Sv k (fun q => cellExponent false T.a T.chainParams.ρA x m Y
      (leftTranslate (bondSpread c X q.1) V) q.2) η (fun l => Pi.single l 1)
      (hs.of_le (by exact_mod_cast (by omega : k + 1 ≤ 4)))).1
    exact (show ContDiffAt ℝ 1 (Hb Y) η from h1).contDiffWithinAt
  have hcr : ∀ y, ContDiffOn ℝ 1 (Hr y) {η : Sv | ∀ b, ‖η b‖ < T.ballRadius} := fun y η hη => by
    unfold Hr; split_ifs with hk₂
    swap
    · exact contDiffWithinAt_const
    have hs := hR.smooth y η k c X (fun b => (hη b).le)
    have h1 := (hTwo (Fin k → ℝ) Sv k (fun q => centredExpansion false T.a T.chainParams.ρA m f y q.2
      (leftTranslate (bondSpread c X q.1) V)) η (fun l => Pi.single l 1)
      (hs.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3)))).1
    exact h1.contDiffWithinAt
  -- One weighted estimate handles the cell exponent and the expansion at a site.
  have weighted {J : Type} (P : Finset J) (y : J → F.Cell) {C n : ℝ} (hC : 0 ≤ C) (hn : 16 ≤ n)
    (hsum : ∑ j ∈ P, Real.exp (-(6 * T.κ * cellSupDist (y j) Z)) ≤ W) : ∑ j ∈ P, C * Real.exp
    (-(n * T.κ * sb (y j))) * Real.exp (2 * T.κ * cellSupDist (y j) Z) ≤ C * W * Real.exp (-(2 ^ 3 * T.κ * D)) := by
    rw [mul_right_comm C W]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    simp only [mul_assoc C, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left ?_ hC
    have hD' : D ≤ sb (y j) := Nat.cast_le.2 (le_max_right _ _)
    have hd : (cellSupDist (y j) Z : ℝ) ≤ sb (y j) := Nat.cast_le.2 (PartMeanDeriv.cellSupDist_le_bondSpan (y j) c l₀)
    have hs : 0 ≤ sb (y j) := Nat.cast_nonneg _; apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hD' hκ.le, mul_le_mul_of_nonneg_left hd hκ.le,
      mul_le_mul_of_nonneg_right hn (mul_nonneg hκ.le hs)]
  set B : ℝ := (T.Cs * W + T.Cs * T.energyRatio * W) * Real.exp (-(2 ^ 3 * T.κ * D))
    with hB
  let H : F.Cell ⊕ F.Site F.depth → Sv → ℝ := Sum.elim Hb fun y ζ => - Hr y ζ
  let h : F.Cell ⊕ F.Site F.depth → ℝ := Sum.elim hb hr
  let center : F.Cell ⊕ F.Site F.depth → F.Cell := Sum.elim id enclosingCell
  let S : Finset (F.Cell ⊕ F.Site F.depth) := (finiteCells F).disjSum (sitesOfCells (finiteCells F) F.depth)
  have hpos (j) : 0 < h j := by
    rcases j with Y | y
    · simp only [h, Sum.elim_inl, hb]; positivity
    · simp only [h, Sum.elim_inr, hr]; positivity
  have hbudget : ∑ j ∈ S, h j * Real.exp (2 * T.κ * cellSupDist (center j) Z) ≤ B := by
    rw [Finset.sum_disjSum, hB, add_mul]
    exact add_le_add (weighted (finiteCells F) id (n := 2 ^ 5) hCs.le (by norm_num) hWY)
      (weighted (sitesOfCells (finiteCells F) F.depth) enclosingCell
        (C := T.Cs * T.energyRatio) (n := 2 ^ 4)
        (by positivity) (by norm_num) hWy)
  have smooth (j) : ContDiffOn ℝ 1 (H j) {η : Sv | ∀ b, ‖η b‖ < T.ballRadius} := by
    rcases j with Y | y
    · exact hcb Y
    · exact (hcr y).neg
  have hall := hS _ (F.Cell ⊕ F.Site F.depth) S T.ballRadius x T.κ B T.p Ψ' (fun q => |Cz q| + 1) H h
    (fun j b => (cellSupDist (enclosingCell b.1.1) (center j) : ℝ))
    (fun b => (cellSupDist (enclosingCell b.1.1) Z : ℝ)) hρ hDr.cutoff hΨc hx (fun q => by positivity)
    hpos smooth
    (fun j _ => by
      rcases j with Y | y
      · exact sizeb Y
      · exact hasLocalSize_neg (sizer y))
    ((Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (hpos j).le
      (Real.one_le_exp (show 0 ≤ 2 * T.κ * cellSupDist (center j) Z by positivity))).trans hbudget)
    (fun b => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hbudget (Real.exp_pos _).le)
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc (h j), ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hpos j).le
      have ht : (cellSupDist (enclosingCell b.1.1) Z : ℝ) ≤
          cellSupDist (enclosingCell b.1.1) (center j) + cellSupDist (center j) Z := by
        exact_mod_cast PatchLocality.cellSupDist_triangle (enclosingCell b.1.1) (center j) Z
      linarith only [mul_le_mul_of_nonneg_left ht hκ.le])
  have heqf : ∀ η : Sv, (∀ b, ‖η b‖ < T.ballRadius) → ∑ j ∈ S, H j η = regularExponentDeriv Q V c X η := ?heq
  refine ⟨?_, hasLocalSize_mono (fun q => le_of_eq (abs_of_nonneg (by positivity)))
    (by positivity) ?_ (cutoffLocalSize_congr hdens.symm heqf hall)⟩
  · have hc' : ContDiffOn ℝ 1 (fun η => ∑ j ∈ S, H j η) {η : Sv | ∀ b, ‖η b‖ < T.ballRadius} :=
      ContDiffOn.sum fun j _ => smooth j
    exact hc'.congr fun η hη => (heqf η hη).symm
  · exact mul_le_mul_of_nonneg_right ((le_of_eq (show
        T.Cs * W + T.Cs * T.energyRatio * W = T.Cs * (1 + T.energyRatio) * W by ring)).trans
        (le_abs_self _)) (Real.exp_pos _).le
  case heq =>
  intro η hη; rw [Finset.sum_disjSum]
  simp only [H, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
  by_cases hk₂ : k ≤ 2
  · simpa only [regularExponentDeriv, Hb, Hr, hk₂, ite_true, sub_eq_add_neg] using
      (bondDeriv_exponent_eq T hV hfin hXc hR c X hk η hη).symm
  · simp [regularExponentDeriv, Hr, hk₂]; rfl
end ResponseInTheExpansion
end YangMills.Construction

namespace YangMills.Construction.ResponseInTheExpansion.ThirdOrderSlot
open MeasureTheory
open BlockAverages hiding bondSpread
open ColdStepAtMirrorFrames Interpolation Cumulants ConvexObservables TorusComparison WeightedResponses
variable {F : BlockFrame}
open SecondOrderSlotMean (CumulantBoundsHold SizedObservable abs_ballCovariance_le)
private theorem boundedOnPolyball {ρ : ℝ} {u : StepVariable (finiteCells F) → ℝ}
    (hu : ∀ η, (∀ b, ‖η b‖ ≤ ρ) → ContinuousAt u η) : IsBoundedContinuousOn _ ρ u :=
  ⟨fun η hη => (hu η fun b => (hη b).le).continuousWithinAt, SmoothIncrementBounds.exists_bound_on_ball hu⟩
theorem abs_covariance_bondDeriv_exponent_le (hExp2 : lowOrderCumulantFormulas)
    (T : _root_.YangMills.Construction.ColdStepAtMirrorFrames.StepParameters) (hκ : 0 < T.κ) {Cq Cz : ℕ → ℝ}
    (hCq : ∀ q, 0 ≤ Cq q) (hCz : ∀ q, 0 ≤ Cz q) {T₀ A : ℝ} (hT₀ : 0 ≤ T₀) (hA : 0 ≤ A) {t : ℕ} {x h : ℝ}
    {f : LocalFamily} {V : F.GaugeField F.top} {Y : F.Cell} {K : AboveFrames F} (hh : 0 < h)
    (hst : IsAdmissibleAt T t x f F V) (hrow : IsRegularFamily T.L t T.n₀ T.σ T.decayRate T.E T.energyRatio f)
    (hfin : Finite F.Cell) (Ψ' : StepVariable (finiteCells F) → ℝ)
    (hd : ballDensity (cutoffFactor T.ballRadius T.p) ((coldHalfLawAt T x f).exponent V) =
      ballDensity (cutoffFactor T.ballRadius T.p) Ψ')
    (hρ : 0 < T.ballRadius) (hL : WeightedResponses.SumBounds.BallLawFacts T.ballRadius T.p Ψ')
    (cb : CumulantBoundsHold T.ballRadius x T.κ T₀ (cutoffFactor T.ballRadius T.p) Ψ'
      (fun b : ↥(chordBonds (finiteCells F)) => enclosingCell b.1.1))
    (hXb : CellExponentsBoundedAt T)
    (hR : CentredExpansionBounds false T.a T.chainParams.ρA T.ballRadius T.κ T.decayRate T.E T.energyRatio T.Ct T.L (frameRadius x) f V)
    (hEL : IsLocalExponentAt T Cz A) (hTW : localizedThirdOrderCovarianceBoundAt T Cq)
    (hsl : IsSlot (coldHalfLawAt T x f) Cq h Y K V) (c : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions)
    (hX : AreUnitVectors X) : |(coldHalfLawAt T x f).covariance V (fun η => K η V)
        (fun η => bondDeriv (fun V' => (coldHalfLawAt T x f).exponent V' η) V c X)| ≤
      (T₀ * (sizeConstantSum Cq 2 * sizeConstantSum Cz 2 * A) +
        T.Cs * (1 + ∑ q ∈ Finset.range 7, Cq q) * T.energyRatio) * h * Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) := by
  classical
  set Q := coldHalfLawAt T x f with hQ; set r := cutoffFactor T.ballRadius T.p with hr
  set y : ↥(chordBonds (finiteCells F)) → F.Cell := fun b => enclosingCell b.1.1 with hy
  set m := frameRadius x with hm; set E : ℝ := Real.exp (-(T.κ / 2 ^ 5 * bondSpan Y c)) with hE
  have hXc (V' : F.GaugeField F.top) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') :=
    (hXb t x F V' false hst.coupling_le hst.torus hV').1
  have ec (a g : StepVariable (finiteCells F) → ℝ) : ballCovariance r (Q.exponent V) a g = ballCovariance r Ψ' a g := by
    unfold ballCovariance ballExpectation; rw [hd]
  let Kv : StepVariable (finiteCells F) → ℝ := fun η => K η V
  let Dy : F.Cell → StepVariable (finiteCells F) → ℝ := fun Y' ζ =>
    bondDeriv (fun V' => cellExponent false T.a T.chainParams.ρA x m Y' V' ζ) V c X
  let Dr : F.Site F.depth → StepVariable (finiteCells F) → ℝ := fun y' ζ =>
    bondDeriv (fun V' => centredExpansion false T.a T.chainParams.ρA m f y' ζ V') V c X
  have hKv (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) : ContDiffAt ℝ 2 Kv η :=
    (KernelSlots.contDiffAt_top_of_joint (G := K) (hsl.smooth η 0 ![] ![] hη)).of_le (by norm_num)
  have hKt : IsBoundedContinuousOn _ T.ballRadius Kv := boundedOnPolyball fun η hη => (hKv η hη).continuousAt
  have hYt (Y') : IsBoundedContinuousOn _ T.ballRadius (Dy Y') := boundedOnPolyball fun η hη =>
    (SmoothSlices.contDiffAt_iteratedFDeriv_slice
      (fun q => cellExponent false T.a T.chainParams.ρA x m Y' (leftTranslate (bondSpread c X q.1) V) q.2)
      3 0 (fun l => Pi.single l 1) η ((hXc V hst.small_curvature).smooth Y' η 3 c X hη)).continuousAt
  have hRt (y') : IsBoundedContinuousOn _ T.ballRadius (Dr y') := boundedOnPolyball fun η hη =>
    (SmoothSlices.contDiffAt_iteratedFDeriv_slice
      (fun q => centredExpansion false T.a T.chainParams.ρA m f y' q.2 (leftTranslate (bondSpread c X q.1) V))
      3 0 (fun l => Pi.single l 1) η (hR.smooth y' η 3 c X hη)).continuousAt
  have eqBall (η : StepVariable (finiteCells F)) (hη : η ∈ openPolyball _ T.ballRadius) : bondDeriv (fun V' =>
    Q.exponent V' η) V c X = (∑ Z ∈ finiteCells F, Dy Z η) - ∑ z ∈ sitesOfCells (finiteCells F) F.depth, Dr z η := by
    exact ExponentLocality.bondDeriv_exponent_eq T hst.small_curvature hfin hXc hR c X (by norm_num) η hη
  have hsplit : Q.covariance V Kv (fun η => bondDeriv (fun V' => Q.exponent V' η) V c X) =
      ballCovariance r Ψ' Kv (fun η => ∑ Z ∈ finiteCells F, Dy Z η) -
        ∑ z ∈ sitesOfCells (finiteCells F) F.depth, ballCovariance r Ψ' Kv (Dr z) := by
    refine (ec Kv _).trans ?_
    have hInt := Freezing.ExpectationComparison.integrable_of_isBoundedContinuousOn hρ hL hKt
    refine (LocalCalculus.ballCovariance_congr (Ψ := Ψ') (p := T.p) (f := Kv) (f' := Kv) (fun _ _ => rfl) eqBall).trans ?_
    rw [Freezing.ExpectationComparison.ballCovariance_sub_right hρ hL hInt
        (IsBoundedContinuousOn.sum _ Dy fun Z _ => hYt Z) (IsBoundedContinuousOn.sum _ Dr fun z _ => hRt z),
      Freezing.ExpectationComparison.ballCovariance_sum_right hρ hL hInt _ Dr (fun z _ => hRt z)]
  have hsize0 : HasLocalSize T.ballRadius (cutoffFactor T.ballRadius T.p) (familyLawExponent 1 T.a T.chainParams.ρA x m f V)
      Cq x T.κ h (bondDistToCell Y) Kv := by
    have h1 := hsl.deriv_bound 0 ![] ![] (by norm_num) (fun i => i.elim0)
    change Q.HasSize Cq V h Y Kv; simpa [SharedProofs.bondDeriv_fin_zero, bondSpan, Kv] using h1
  have hcl : LocalizedObservable T.ballRadius x T.κ h T.p Cq Y
    (familyLawExponent 1 T.a T.chainParams.ρA x m f V) Kv := ⟨hKv, hsize0⟩
  have hrow' := hTW t x h f F V Y c X Kv hst.coupling_le hh hst.family_bounded hst.torus hst.small_curvature hX hcl
  simp only [ExponentLocality.expansion_at_one] at hrow'
  -- Localize the smooth part at the first bond before taking its covariance.
  let Z := (c 0).1; let d := BlockAverages.bondListDiameter c
  set Cy := T₀ * (sizeConstantSum Cq 2 * sizeConstantSum Cz 2 * A) with hCy
  have b1 : |ballCovariance r Ψ' Kv (fun η => ∑ Z ∈ finiteCells F, Dy Z η)| ≤ Cy * h * E := by
    have o₀ : SizedObservable T.ballRadius x T.κ r Ψ' y Cq h Y Kv :=
      ⟨fun η hη => ((hKv η fun b => (hη b).le).of_le (by norm_num)).contDiffWithinAt,
        hasLocalSize_congr_density hd hsize0, hh.le, hCq⟩
    obtain ⟨hs, hsize⟩ := hEL t x f F V 3 c X 0 hst hrow le_rfl hX
    have o₁ : SizedObservable T.ballRadius x T.κ r Ψ' y Cz (A * Real.exp (-(2 ^ 3 * T.κ * d))) Z
        (fun η => ∑ Z ∈ finiteCells F, Dy Z η) :=
      ⟨hs, hasLocalSize_congr_density hd hsize, by positivity, hCz⟩
    have h₁ := SecondOrderSlotMean.one_le_sizeConstantSum hCq 2
    have h₂ := SecondOrderSlotMean.one_le_sizeConstantSum hCz 2
    have dec := PartMeanDeriv.exp_decay_of_bond_cover (c := c) ![Y,Z] 0 ![0,d] (fun _ => 2 ^ 3 * T.κ)
      (κ := T.κ / 2 ^ 5) (δ := T.κ / 8) (by positivity) (by linarith) (fun _ => by linarith)
      fun l => ⟨1, SecondOrderSlotMean.cellSupDist_le_bondListDiameter c 0 l⟩
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, mul_zero,
      neg_zero, Real.exp_zero, one_mul] at dec
    refine (abs_ballCovariance_le cb (hExp2 _ r Ψ').1 o₀ o₁).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dec (show 0 ≤ Cy * h by unfold Cy; positivity))
    rw [hCy]; exact le_of_eq (by ring)
  show |Q.covariance V Kv _| ≤ _; rw [hsplit]
  have b2 : |∑ y' ∈ sitesOfCells (finiteCells F) F.depth, ballCovariance r Ψ' Kv (Dr y')| ≤
      T.Cs * (1 + ∑ q ∈ Finset.range 7, Cq q) * T.energyRatio * h * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) hrow')
    refine Finset.sum_congr rfl fun y' _ => ?_; rw [← ec]; rfl
  exact (abs_sub _ _).trans ((add_le_add b1 b2).trans_eq (by ring))
end YangMills.Construction.ResponseInTheExpansion.ThirdOrderSlot
