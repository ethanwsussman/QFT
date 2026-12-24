import YangMills.Expansion.Observables.EntriesOfTheHessianOfTheMirrorProof
import YangMills.Response.Frames.EntryBoundOfASymmetricSystem
import Mathlib.Algebra.Field.GeomSum
import YangMills.Moments.Correlations.MeansOfFormsAtAWeight
section

namespace YangMills.Construction.MomentLaw
def hessianOverExpFieldStatement : Prop :=
  ∀ (a : ℝ) (L : ℕ) [NeZero L] (c : ColdStepAtMirrorFrames.ColdChainParameters), 1 ≤ a → Odd L →
    2 ^ 40 ≤ L → c.Admissible a L →
    ∀ s₁ e₀ Cw : ℝ, 0 < s₁ → 0 ≤ e₀ → e₀ ≤ 1 / (64 * (L : ℝ)) → s₁ + 8 * e₀ < c.σA → 0 ≤ Cw →
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (u n : ℕ) [NeZero n], 64 ≤ n →
      ∀ (B : TorusFields.TorusBond n → BlockAverages.imaginaryQuaternions) (O : TorusFields.TorusSite n)
        (v sT : ℝ), 0 ≤ v → (∀ d, ‖B d‖ ≤ 4 * ((TorusFields.supDist d.1 O : ℝ) + 1) * v) →
      (∀ d, ‖B d‖ ≤ sT) → 4 * sT < s₁ →
      ∀ w : (TorusFields.torusFrame L u n).Site (TorusFields.torusFrame L u n).depth → Fin 4 →
          BlockAverages.imaginaryQuaternions,
      (∀ d : (TorusFields.torusFrame L u n).Site (TorusFields.torusFrame L u n).depth × Fin 4, ‖w d.1 d.2‖ ≤ e₀) →
      (∀ d : (TorusFields.torusFrame L u n).Site (TorusFields.torusFrame L u n).depth × Fin 4, ‖w d.1 d.2‖ ≤ Cw * v) →
      ∀ (b : ChartBondIndex L u n) (e : Fin 3) (q : ChartBondIndex L u n × Fin 3),
        |LinearResponse.bondCoordinateHessian
            (ColdStepAtMirrorFrames.chartedEnergyAt a w
              (TorusFields.readAtLevel (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).top
                (expField 1 B))) (b, e) q -
            (if q.2 = e then WeightedResponses.trivialHessian a L u n b q.1 else 0)| ≤
          P * Real.exp (-(c.δ₁ / 2 * ColdStepAtMirrorFrames.chordBondDist (TorusFields.torusFrame L u n) b q.1)) *
            (1 + (BlockAverages.cellSupDist (BlockAverages.enclosingCell b.1.1)
              (StepCosts.torusSiteInFrame (TorusFields.torusFrame L u n) (TorusFields.torusFrame L u n).top O) :
                ℝ)) * v
end YangMills.Construction.MomentLaw

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open BlockAverages ColdStepAtMirrorFrames TorusFrame
  StepCosts WeightedResponses LinearResponse
open TorusFields hiding unitStep
namespace HessianOverExpFieldSteps
section KernelEntries
variable {F : BlockFrame}
private theorem isSmallCurvature_leftTranslate (A : F.Site F.top → Fin 4 → imaginaryQuaternions) {sT s₁ : ℝ}
    (hA : ∀ y i, ‖A y i‖ ≤ sT) (h4 : 4 * sT < s₁) (ϑ : F.Site F.top → Fin 4 → ℝ) (hϑ : ∀ y i, 0 ≤ ϑ y i ∧ ϑ y i ≤ 1) :
    IsSmallCurvature s₁ (leftTranslate (fun y i => ϑ y i • A y i) (uniformField F F.top)) := by
  refine @fun p _ => (FlatBondVariation.plaquetteDefect_leftTranslate_le _ p sT ?_).trans_lt h4
  intro y i; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hϑ y i).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hϑ y i).2).trans (hA y i)
theorem one_add_mul_exp_le {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-(δ / 2 * t)) ≤ (1 + 4 / δ) * Real.exp (-(δ / 4 * t)) := by
  have h := ExponentialPowerBounds.one_add_le_mul_exp_div hδ (by norm_num : (0 : ℝ) < 4) ht
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, show δ / 4 * t + -(δ / 2 * t) = -(δ / 4 * t) by ring]
private theorem chartMixedDeriv_near_uniform (hE : ChartResponse.HessianEntryLipschitz)
    {a : ℝ} {L : ℕ} {c : ColdChainParameters} (ha : 1 ≤ a) (hL : Odd L) (hL0 : 2 ^ 40 ≤ L)
    (hc : c.Admissible a L) {s₁ e₀ Cw : ℝ} (hs₁ : 0 ≤ s₁) (he₀ : 0 ≤ e₀) (hroom : e₀ ≤ 1 / (64 * (L : ℝ)))
    (hcold : s₁ + 8 * e₀ < c.σA) (hCw : 0 ≤ Cw) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (A : F.Site F.top → Fin 4 → imaginaryQuaternions) (o : F.Cell)
      (v sT : ℝ) (b b' : ↥(chordBonds (finiteCells F))) (X X' : imaginaryQuaternions),
      IsBlockTorus L F → 0 ≤ v → ‖X‖ = 1 → ‖X'‖ = 1 → (∀ d : F.Site F.depth × Fin 4, ‖w d.1 d.2‖ ≤ e₀) →
      (∀ d : F.Site F.depth × Fin 4, ‖w d.1 d.2‖ ≤ Cw * v) →
      (∀ y i, ‖A y i‖ ≤ sT) → 4 * sT < s₁ → (∀ y i, ‖A y i‖ ≤ 4 * ((cellSupDist y o : ℝ) + 1) * v) →
      |chartMixedDeriv a w (leftTranslate A (uniformField F F.top))
            ![Sum.inl (b.1.1, b.1.2, X), Sum.inl (b'.1.1, b'.1.2, X')] -
          chartMixedDeriv a (fun _ _ => 0) (uniformField F F.top)
            ![Sum.inl (b.1.1, b.1.2, X), Sum.inl (b'.1.1, b'.1.2, X')]| ≤
        P * Real.exp (-(c.δ₁ / 2 * chordBondDist F b b')) * (1 + (cellSupDist (enclosingCell b.1.1) o : ℝ)) * v := by
  classical
  obtain ⟨C₁, hC₁, hmove⟩ := hE a L c ha hL hL0 hc
  have hδ : 0 < c.δ₁ := hc.positivity.1
  obtain ⟨S, hS0, hS⟩ := CellCounting.expWeightSumsBounded L (c.δ₁ / 4) hL (by positivity)
  obtain ⟨T, hT, hSum⟩ := TorusCells.cubicTorusCellGeometry.2 (c.δ₁ / 4) (by positivity)
  refine ⟨C₁ * (Cw * (T * (L : ℝ) ^ 4) + 16 * S) * (1 + 4 / c.δ₁), by positivity, ?_⟩
  intro F w A o v sT b b' X X' hF hv hX hX' hw hwv hAs hsT hA; obtain ⟨hFL, n, hn, hsd⟩ := id hF
  have hs : ∀ i, 2 ≤ F.extent i := fun i => by rw [hsd i]; omega
  have hs0 : ∀ i, 0 < F.extent i := fun i => by have := hs i; omega
  set Bn : Finset (F.Site F.top × Fin 4) := finiteCells F ×ˢ (Finset.univ : Finset (Fin 4)) with hBn
  have hodd : Odd F.blockSide := hFL ▸ hL; have hall := blocksCoverLowerLevel F hodd hs0
  have hub : ∀ d, d ∉ fineBonds F → w d.1 d.2 = 0 := fun d hd => False.elim (hd (by simp [fineBonds, hall]))
  have hvb : ∀ d, d ∉ Bn → A d.1 d.2 = 0 := fun d hd =>
    False.elim (hd (Finset.mem_product.2 ⟨TopLevelSites.mem_finiteCells hs0 _, Finset.mem_univ _⟩))
  have hpts : ∀ (θ : F.Site F.depth → Fin 4 → ℝ) (ϑ : F.Site F.top → Fin 4 → ℝ),
      (∀ z i, 0 ≤ θ z i ∧ θ z i ≤ 1) → (∀ y i, 0 ≤ ϑ y i ∧ ϑ y i ≤ 1) →
      IsAdmissibleChartPoint L c.σA (fun z i => (fun _ _ => (0 : imaginaryQuaternions)) z i + θ z i • w z i)
        (leftTranslate (fun y i => ϑ y i • A y i) (uniformField F F.top)) := fun θ ϑ hθ hϑ => by
    refine IsAdmissibleChartPoint.of_chord_bounds blocksCoverLowerLevel hF hL he₀ hroom hs₁ hcold _ _ (fun d hd => ?_)
      (isSmallCurvature_leftTranslate A hAs hsT ϑ hϑ)
    simp only [zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ d.1 d.2).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ d.1 d.2).2).trans (hw d)
  have hstep := hmove F (fun _ _ => 0) w (uniformField F F.top) A (fineBonds F) Bn
    (b.1.1, b.1.2, X) (b'.1.1, b'.1.2, X') hF hX hX' hub hvb hpts
  simp only [zero_add] at hstep; refine hstep.trans ?_
  set z : F.Cell := enclosingCell b.1.1 with hz
  set D : ℕ := cellSupDist z (enclosingCell b'.1.1) with hDd; set δ := c.δ₁ with hδd
  have hD0 : (chordBondDist F b b') = (D : ℝ) := rfl
  have hSs := hSum F hodd hF.2 z; rw [hFL] at hSs
  have hSc : ∑ y ∈ finiteCells F, Real.exp (-(δ / 4 * (cellSupDist y z : ℝ))) ≤ S := (hS F hFL z).2
  -- Treat chart bonds and top bonds with the same linear growth bound.
  let Q := C₁ * Real.exp (-(δ / 2 * (D : ℝ))) * (1 + 4 / δ) * (1 + (cellSupDist z o : ℝ)) * v
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hterm (y : F.Cell) (U : imaginaryQuaternions) (K : ℝ) (hK : 0 ≤ K)
      (hU : ‖U‖ ≤ K * ((cellSupDist y o : ℝ) + 1) * v) : C₁ * Real.exp (-(δ * (max D (cellSupDist z y) : ℕ))) * ‖U‖ ≤
        Q * K * Real.exp (-(δ / 4 * (cellSupDist y z : ℝ))) := by
    rw [BlockLines.cellSupDist_comm z y]
    let t := (cellSupDist y z : ℝ); let g := (cellSupDist z o : ℝ)
    have ht : 0 ≤ t := Nat.cast_nonneg _; have hg : 0 ≤ g := Nat.cast_nonneg _
    have htri : (cellSupDist y o : ℝ) ≤ t + g := by
      unfold t g; exact_mod_cast CellSums.cellSupDist_triangle hs0 y z o
    have hb : ‖U‖ ≤ K * ((1 + t) * (1 + g)) * v := hU.trans (by
      have : (cellSupDist y o : ℝ) + 1 ≤ (1 + t) * (1 + g) := by nlinarith
      gcongr)
    have he := ResponseInTheExpansion.exp_neg_max_le δ hδ.le D (cellSupDist y z)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he hC₁.le) hb (norm_nonneg _) (by positivity)).trans ?_
    calc _ = C₁ * Real.exp (-(δ / 2 * (D : ℝ))) * (K * (1 + g) * v) *
          ((1 + t) * Real.exp (-(δ / 2 * t))) := by unfold t; ring
      _ ≤ C₁ * Real.exp (-(δ / 2 * (D : ℝ))) * (K * (1 + g) * v) * ((1 + 4 / δ) * Real.exp (-(δ / 4 * t))) :=
        mul_le_mul_of_nonneg_left (one_add_mul_exp_le hδ ht) (by positivity)
      _ = _ := by unfold Q g t; ring
  have hsum1 : ∑ d ∈ fineBonds F, C₁ * Real.exp (-(δ * (max D (cellSupDist z (enclosingCell d.1)) : ℕ))) * ‖w d.1 d.2‖ ≤
      Q * Cw * (T * (L : ℝ) ^ 4) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hSs (mul_nonneg hQ hCw)); rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => hterm (enclosingCell d.1) (w d.1 d.2) Cw hCw ?_
    exact (hwv d).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hCw (le_add_of_nonneg_left (Nat.cast_nonneg _))) hv)
  have hsum2 : ∑ d ∈ Bn, C₁ * Real.exp (-(δ * (max D (cellSupDist z d.1) : ℕ))) * ‖A d.1 d.2‖ ≤ Q * 16 * S := by
    rw [hBn, Finset.sum_product]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hSc (show 0 ≤ Q * 16 by positivity)); rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      hterm y (A y i) 4 (by norm_num) (hA y i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  refine (add_le_add hsum1 hsum2).trans_eq ?_; rw [hD0]
  unfold Q; ring
end KernelEntries
end HessianOverExpFieldSteps
open HessianOverExpFieldSteps in
theorem hessianOverExpField_proof (hE : ChartResponse.HessianEntryLipschitz)
    (hCol : FlatHessian.HessianAtFlatIsColourDiagonal)
    (hK : ChartEnergyKernelBound) : hessianOverExpFieldStatement := by
  intro a L _ c ha hL hL0 hc s₁ e₀ Cw hs₁ he₀ hroom hcold hCw
  obtain ⟨P, hP, hnear⟩ := chartMixedDeriv_near_uniform hE ha hL hL0 hc hs₁.le he₀ hroom hcold hCw
  refine ⟨P, hP, ?_⟩; intro u n _ h64 B O v sT hv hB1 hB2 hsT w hw1 hw2 b e q
  have hF : IsBlockTorus L (torusFrame L u n) := ⟨rfl, n, h64, fun _ => rfl⟩
  set A : (torusFrame L u n).Site (torusFrame L u n).top → Fin 4 → imaginaryQuaternions :=
    fun y i => B (siteOfCell y, i) with hA
  have hVt : readAtLevel (torusFrame L u n) (torusFrame L u n).top (expField 1 B) =
      leftTranslate A (uniformField (torusFrame L u n) (torusFrame L u n).top) := funext fun y => funext fun i => by
    rw [readAtLevel_torusFrame]; simp [leftTranslate, uniformField, expField, hA]
  have hAs (y i) : ‖A y i‖ ≤ sT := hB2 _
  have hAo (y) (i) : ‖A y i‖ ≤
      4 * ((cellSupDist y (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top O) : ℝ) + 1) * v := by
    rw [cellSupDist_torusFrame, siteOfCell_torusSiteInFrame]; exact hB1 (siteOfCell y, i)
  have hcoldV := isSmallCurvature_leftTranslate A hAs hsT (fun _ _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  simp only [one_smul] at hcoldV
  have hsm : IsAdmissibleChartPoint L c.σA w
      (leftTranslate A (uniformField (torusFrame L u n) (torusFrame L u n).top)) :=
    IsAdmissibleChartPoint.of_chord_bounds blocksCoverLowerLevel hF hL he₀ hroom hs₁.le hcold _ _ (fun d _ => hw1 d) hcoldV
  have hfl : IsAdmissibleChartPoint L c.σA (fun _ _ => 0)
      (uniformField (torusFrame L u n) (torusFrame L u n).top) :=
    IsAdmissibleChartPoint.of_chord_bounds blocksCoverLowerLevel hF hL he₀ hroom hs₁.le hcold _ _ (fun d _ => by simpa using he₀)
      (ColdStepAtMirrorFrames.uniformField_small hs₁)
  rw [hVt]; let Vt := leftTranslate A (uniformField (torusFrame L u n) (torusFrame L u n).top)
  obtain ⟨Ck, hCk, hker⟩ := hK a L c ha hL hL0 hc
  have hEC : ContDiffAt ℝ 3 (chartedEnergyAt a w Vt) 0 :=
    _root_.YangMills.Construction.ColdStepAtMirrorFrames.ChartEnergyRows.contDiffAt_chartedEnergyAt fun k q => (hker _ w Vt hF hsm k q).1
  have hd : DifferentiableAt ℝ (fderiv ℝ (chartedEnergyAt a w Vt)) 0 :=
    (hEC.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  -- Put the row bond first so the distance to the origin is measured
  -- at the same bond as the inverse Hessian entry in the drift.
  have e1 : bondCoordinateHessian (chartedEnergyAt a w Vt) (b, e) q =
      chartMixedDeriv a w Vt ![ChartEnergyRows.bondDirection b (EuclideanSpace.single e 1),
        ChartEnergyRows.bondDirection q.1 (EuclideanSpace.single q.2 1)] := by
    rw [FlatHessian.chartMixedDeriv_chordDirections hEC]
    show secondDerivAlong (chartedEnergyAt a w Vt) 0 (bondCoordinateVector (b, e)) (bondCoordinateVector q) = _
    rw [ColdStepAtMirrorFrames.secondDerivAlong_of_differentiableAt _ _ _ _ hd]
    exact (hEC.isSymmSndFDerivAt (by norm_num)).eq (bondCoordinateVector q) (bondCoordinateVector (b, e))
  have e2 : chartMixedDeriv a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top)
      ![ChartEnergyRows.bondDirection b (EuclideanSpace.single e 1),
        ChartEnergyRows.bondDirection q.1 (EuclideanSpace.single q.2 1)] =
      if q.2 = e then trivialHessian a L u n b q.1 else 0 := by
    have h1 := hCol a L c ha hL hL0 hc (torusFrame L u n) b.1 q.1.1 e q.2 hF b.2 q.1.2
    have hf : ContDiffAt ℝ 3 (chartedEnergyAt a (fun _ _ => 0)
        (uniformField (torusFrame L u n) (torusFrame L u n).top)) 0 :=
      ColdStepAtMirrorFrames.ChartEnergyRows.contDiffAt_chartedEnergyAt fun k q => (hker _ _ _ hF hfl k q).1
    have he : bondImaginaryIsometry (EuclideanSpace.single 0 1) = unitGenerator := by
      change toImaginary (EuclideanSpace.single 0 1) = unitGenerator
      apply Subtype.ext; simp [toImaginary, unitGenerator]
    have h2 := TrivialHessian.trivialHessian_entry (a := a) (L := L) (u := u) (n := n) he (hf.of_le (by norm_num)) b q.1
    rw [h2, ← FlatHessian.chartMixedDeriv_chordDirections hf]
    simpa only [show e = q.2 ↔ q.2 = e from eq_comm] using! h1
  rw [e1, ← e2]
  exact hnear (torusFrame L u n) w A (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).top O)
    v sT b q.1 _ _ hF hv (FlatHessian.norm_colourUnit e) (FlatHessian.norm_colourUnit q.2)
    hw1 hw2 hAs hsT hAo
end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
open BlockAverages ColdStepAtMirrorFrames TorusFields WeightedResponses
namespace GaussianFluctuations
open scoped Classical

/-- Restrict the chart Hessian to one fixed colour. -/
private theorem entry_bound {a κ σ M lam : ℝ} {L u n : ℕ} (hσ : 0 < σ)
    (hrows : ChartEnergyHessianRows a lam κ σ M L (uniformField (torusFrame L u n) (torusFrame L u n).top))
    (hκ : 0 < κ) (i : ChartBondIndex L u n) : ∑ j, |trivialHessian a L u n i j| *
      (Real.exp (2 * κ * chordBondDist (torusFrame L u n) i j) - 1) ≤ lam / 16 := by
  obtain ⟨K, hsym, hK, hr, _⟩ := hrows
  obtain ⟨hs, hB⟩ := hK (fun _ _ => 0) ⟨fun b _ => by simp, by
    rw [TrivialHessian.chartedField_zero_uniform]
    exact uniformField_small hσ⟩
  obtain ⟨e, he⟩ := bondImaginaryIsometry.surjective unitGenerator
  have he1 := bondImaginaryIsometry.norm_map e; rw [he, TrivialHessian.norm_unitGenerator] at he1
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hr i)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Real.one_le_exp (by unfold chordBondDist; positivity)))
  have hb := hB j i e e; rw [← he1, mul_one, mul_one] at hb
  rw [secondDerivAlong_of_differentiableAt _ _ _ _
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))] at hb
  rw [TrivialHessian.trivialHessian_entry he (hs.of_le (by norm_num)) i j]; exact hb.trans_eq (hsym j i)

private theorem abs_inv_trivialHessian_le {a κ M lam σ c : ℝ} {L u n : ℕ} [NeZero L] [NeZero n] (hodd : Odd L)
    (hlam : 0 < lam) (hσ : 0 < σ) (hκ : 0 < κ) (hc : 0 < c) (hc1 : 2 * c * L ≤ κ) (hc2 : 4 * c * L ≤ 1)
    (hrows : ChartEnergyHessianRows a lam κ σ M L (uniformField (torusFrame L u n) (torusFrame L u n).top))
    (hp : (trivialHessian a L u n).PosDef) (hfl : ∀ v, lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v)
    (b b' : ChartBondIndex L u n) : |(trivialHessian a L u n)⁻¹ b b'| ≤
      2 / lam * Real.exp (-(2 * c * (TorusFields.supDist (TorusLumps.toTorusSite (n * L) b.1.1)
        (TorusLumps.toTorusSite (n * L) b'.1.1) : ℝ))) := by
  let F := torusFrame L u n; let D := chordBondDist F
  let H := trivialHessian a L u n; let x := H⁻¹.mulVec (Pi.single b' 1)
  have hx : H.mulVec x = Pi.single b' 1 := by
    unfold x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), Matrix.one_mulVec]
  have hdec : |x b| ≤ 2 / lam * Real.exp (-(2 * κ * D b b')) := by
    have hd := frameChord_pseudoMetric (F := F)
    refine LinearAlgebra.DecayingInverse.decay_of_symmetric_system D H lam (2 * κ) hlam
      (by positivity) hd.self hd.symm hd.triangle ?_ ?_ ?_ x b' hx b
    · intro i j; simpa using hp.isHermitian.apply j i
    · intro v; simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hfl v
    · exact fun i => (entry_bound hσ hrows hκ i).trans (by linarith)
  have hp' : ∀ i, F.period F.depth i = n * L := by simp [F, torusFrame, BlockFrame.period, BlockFrame.top]
  have hdist : siteSupDist b.1.1 b'.1.1 = TorusFields.supDist (TorusLumps.toTorusSite (n * L) b.1.1)
      (TorusLumps.toTorusSite (n * L) b'.1.1) :=
    ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist hp' _ _
  rw [← hdist, show (trivialHessian a L u n)⁻¹ b b' = x b by simp [x, H]]
  have hdist' : (siteSupDist b.1.1 b'.1.1 : ℝ) ≤ L * (D b b' + 1) :=
    SiteCellDistance.siteSupDist_le_blockSide (F := F) hodd b.1.1 b'.1.1
  by_cases h0 : D b b' = 0
  · have hub : |x b| ≤ 1 / lam := by
      simpa [x, H, single_one_dotProduct, one_div, Pi.single_apply, abs_ite, Finset.sum_ite_eq, Finset.sum_ite_eq'] using
        (SymmetricSystemGreenDecay.abs_dotProduct_inv_mulVec_le (trivialHessian a L u n) hlam hfl
          (Pi.single b 1) (Pi.single b' 1))
    rw [h0, zero_add, mul_one] at hdist'
    refine hub.trans ((show 1 / lam = 2 / lam * (1 / 2) by ring).le.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (by nlinarith : 1 / 2 ≤ -(2 * c * (siteSupDist b.1.1 b'.1.1 : ℝ)) + 1) (Real.add_one_le_exp _)
  · have hD1 : (1 : ℝ) ≤ D b b' := by
      unfold D chordBondDist at h0 ⊢; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)
    refine hdec.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
    have h1 := mul_le_mul_of_nonneg_left hdist' (show 0 ≤ 2 * c by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ D b b' + 1 by linarith)]
end GaussianFluctuations

/-- The uniform row bound gives exponential decay directly on each chain torus. -/
theorem gaussianChainFluctuations (hH : trivialHessianPosDefStatement) (hR : ChartEnergyHessianRowsEventually) :
    gaussianChainFluctuationsStatement := by
  classical
  intro a ha; obtain ⟨L₀, g⟩ := hR a ha; refine ⟨L₀, fun _ => 1, 0, fun _ => one_pos, ?_⟩
  intro L hodd hL Tb hTa hTL hT hCS hCH hrt hCd Kr hKr; subst hTa hTL
  obtain ⟨c₀, nss, ht, -⟩ := id hCS; have hc : c₀.Admissible Tb.coupling Tb.side := ht.2.2.2.2.2.2.2
  have hρ : 0 < c₀.ρA := by simpa only [ht.2.2.1] using hT.chain.2.2.2.1
  obtain ⟨M, g⟩ := g Tb.side hodd hL c₀ hc
  obtain ⟨κ, hκ, g⟩ := g M le_rfl; obtain ⟨η, hη, g⟩ := g κ hκ le_rfl
  obtain ⟨N, g⟩ := g (min η 1) (lt_min hη one_pos) (min_le_right _ _) (min_le_left _ _)
  obtain ⟨σ, hσ, g⟩ := g N le_rfl
  obtain ⟨p, hp⟩ := ColdStepAtMirrorFrames.existsCutoff_holds (σ / 64) (by positivity)
  obtain ⟨Cs, g⟩ := g σ hσ le_rfl p hp; obtain ⟨n₀, g⟩ := g Cs le_rfl 1 le_rfl
  obtain ⟨CE, g⟩ := g n₀ le_rfl; obtain ⟨y₀, g⟩ := g CE le_rfl
  have rows := g y₀ le_rfl; have hL0 : (0 : ℝ) < Tb.side := by exact_mod_cast hodd.pos
  let c := min (κ / (2 * Tb.side)) (1 / (4 * Tb.side))
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : 2 * c * Tb.side ≤ κ := by
    have := (le_div_iff₀ (show 0 < 2 * (Tb.side : ℝ) by positivity)).mp (show c ≤ _ from min_le_left _ _)
    linarith
  have hc2 : 4 * c * Tb.side ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 4 * (Tb.side : ℝ) by positivity)).mp (show c ≤ _ from min_le_right _ _)
    linarith
  refine ⟨0, fun y hy hret hrow g hg hgy k _ hk2 hk8 R d hd =>
    ⟨fun _ => 0, c, y, hc0, le_rfl, fun _ u n _ hn b b' => ?_⟩⟩
  have hHn := hH Tb.coupling Tb.side c₀ hT.a_ge hT.L_odd hT.L_ge hc hρ u n hn
  have he := GaussianFluctuations.abs_inv_trivialHessian_le (L := Tb.side) (u := u) (n := n)
    hodd hc.positivity.2.2.1 hc.positivity.2.2.2.1 hκ hc0 hc1 hc2
    (rows (torusFrame Tb.side u n) _ ⟨rfl, n, hn, fun _ => rfl⟩) hHn.1 hHn.2 b b'
  rwa [ht.2.1] at he
end YangMills.Construction.MomentLaw
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
namespace YangMills.Construction.MomentLaw
open GaussianDescent FormPolynomials
open TorusFields TorusLumps StepCosts WeightedResponses RenormalizationStepParameters TopLevelSites ColdStepAtMirrorFrames
  ResponseInTheExpansion
open BlockAverages hiding unitStep
namespace FormMeans
attribute [local instance] GaussianDescent.fluctuationGaussian_prob GaussianDescent.fluctuationSampleLaw_prob
section Steps
variable (a ρA : ℝ) (L : ℕ) [NeZero L]
variable (t : ℕ)

variable {L}
private abbrev FormFamily : Type := ∀ (m : ℕ) [NeZero m], ColourForm m → ℝ
private noncomputable def meanOf (L : ℕ) [NeZero L] (c : ℝ) (G : FormFamily) (d n : ℕ) [NeZero n] (A : ColourForm n) : ℝ :=
  ∫ w, G (fineSide L d n) (descendWithNoise a ρA t c d n A w) ∂(fluctuationSampleLaw a L t d n)
variable {a ρA t}
private theorem meanOf_zero (c : ℝ) (G : FormFamily) (n : ℕ) [NeZero n] (A : ColourForm n) :
    meanOf a ρA t L c G 0 n A = G n A := integral_dirac (α := Unit) (fun w => G n A) ()
variable (c : ℝ) (G : FormFamily) (hGg : ∀ (m : ℕ) [NeZero m], PolyGrowth (G m))
include hGg
private theorem meanOf_succ (d n : ℕ) [NeZero n] (A : ColourForm n) : meanOf a ρA t L c G (d + 1) n A =
    ∫ η, meanOf a ρA t L c G d (n * L) (fun e b => pushColours a ρA L (t + d) A e b +
    c * extendFluctuation η e b) ∂(fluctuationGaussian a L 1 (t + d) n) := by
  have hint := ((hGg _).descend_facts (a := a) (ρA := ρA) (L := L) (t := t) (d := d + 1) (n := n) c).1 A
  exact integral_prod (fun w : StepFluctuation L (t + d) n × FluctuationSample L t d (n * L) => G (fineSide L (d + 1) n) (descendWithNoise a ρA t c (d + 1) n A w)) hint
end Steps
section Noise
variable {a ρA : ℝ} {L : ℕ} [NeZero L] {t : ℕ}
variable {q : ENNReal}
private theorem noise_bound (hq : 1 ≤ q) {Nq : ENNReal} {n₀ : ℕ} (hn₀ : 64 ≤ n₀)
    (hC : ∀ (u m : ℕ) [NeZero m], 64 ≤ m → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ColourForm m), Measurable X →
      weightedCurvatureNorm μ (fun _ => 1) q (fun w => pushColours a ρA L u (X w)) ≤
        ENNReal.ofReal (1 / 2) * weightedCurvatureNorm μ (fun _ => 1) q X)
    (hN : ∀ (u m : ℕ) [NeZero m], n₀ ≤ m →
      weightedCurvatureNorm (fluctuationGaussian a L 1 u m) (fun _ => 1) q extendFluctuation ≤ Nq) :
    ∀ (d n : ℕ) [NeZero n], n₀ ≤ n →
      weightedCurvatureNorm (fluctuationSampleLaw a L t d n) (fun _ => 1) q (descendWithNoise a ρA t 1 d n 0) ≤
        ENNReal.ofReal (∑ j ∈ Finset.range d, (1 / 2 : ℝ) ^ j) * Nq
  | 0, n, _, hn => (FormMeansAtWeight.curvNorm_zero (m := n)
      (fluctuationSampleLaw a L t 0 n) (fun _ => 1) q).trans_le bot_le
  | d + 1, n, _, hn => by
    have hn' : n₀ ≤ n * L := hn.trans (Nat.le_mul_of_pos_right n (NeZero.pos L))
    have ih := noise_bound hq hn₀ hC hN d (n * L) hn'
    have hsplit : (descendWithNoise a ρA t 1 (d + 1) n 0 : FluctuationSample L t (d + 1) n → _) =
        fun w => descend a ρA t d (n * L) (extendFluctuation w.1) + descendWithNoise a ρA t 1 d (n * L) 0 w.2 := by
      funext w
      rw [descendWithNoise_zero_succ a ρA L t 1 d n w, one_smul] <;> rfl
    have hml : Measurable (fun η : StepFluctuation L (t + d) n => descend (L := L) a ρA t d (n * L) (extendFluctuation η)) :=
      (descend a ρA (L := L) t d (n * L)).continuous.measurable.comp
        ((extendLin (L := L) (t + d) n).continuous_of_finiteDimensional.measurable)
    have hm0 := (descended_noise_gaussian a ρA L t 1 d (n * L)).1
    have h1 := CurvatureMoments.prod_add_smul_le (fluctuationGaussian a L 1 (t + d) n)
      (fluctuationSampleLaw a L t d (n * L)) (fun _ => 1) hq hml hm0 1
    simp only [one_smul, abs_one, ENNReal.ofReal_one, one_mul] at h1
    have h4 := CurvatureMoments.curvNorm_descend_le (a := a) (ρA := ρA) (L := L) (θ := 1 / 2) (q := q)
      (fun _ _ _ _ => 1) t (fluctuationGaussian a L 1 (t + d) n) (fun u m _ h64 => hC u m h64 _ _) d
      (n * L) (hn₀.trans hn') _ ((extendLin (L := L) (t + d) n).continuous_of_finiteDimensional.measurable)
    refine hsplit.symm ▸ h1.trans ?_
    refine (add_le_add (h4.trans (mul_le_mul_right (hN (t + d) n hn) _)) ih).trans ?_
    rw [Finset.sum_range_succ, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (by norm_num), add_mul, add_comm]
end Noise
section Tower
open CompletedForms
variable {a ρA : ℝ} {L : ℕ} [NeZero L] {top : ℕ}

private theorem bottom_extend (u : ℕ) (F : FormFamily) :
    ∀ (d m : ℕ) [NeZero m] (X : LevelChain L d m) (η : StepFluctuation L u (fineSide L d m)),
      F _ (chainBottom (d + 1) m (extendChain a ρA u d m X η)) =
      F _ (pushColours a ρA L u (chainBottom d m X) + extendFluctuation η)
  | 0, _, _, _, _ => rfl
  | d + 1, m, _, X, η => bottom_extend u F d (m * L) (chainLower X) η

/-- Integrate from the bottom of the retained chain. The sample space stays
fixed throughout the induction, with one less level retained at each step. -/
private theorem tower [NeZero top] (t : ℕ) (c : ℝ) (G : FormFamily) (hGg : ∀ (m : ℕ) [NeZero m], PolyGrowth (G m))
    {D : ℕ} {μ : Measure (LevelChain L (t + D) top)} [IsProbabilityMeasure μ]
    (hdown : AdjacentLevelFactorization a ρA μ)
    (hbase : Integrable (fun x => G _ (c • chainTop t _ (chainDescend t D top x))) μ) : ∀ (e d : ℕ) (h : e + d = D),
      let g := fun x => meanOf a ρA t L c G e (fineSide L d top)
        (c • chainBottom d top (truncateTop (L := L) d (t + D) top (by omega) x))
      Integrable g μ ∧ (∫ x, g x ∂μ) = ∫ x, G _ (c • chainTop t _ (chainDescend t D top x)) ∂μ := by
  intro e
  induction e with
  | zero =>
    intro d h; rw [zero_add] at h; subst d
    simp only [meanOf_zero, chainBottom_truncateTop]; exact ⟨hbase, trivial⟩
  | succ e ih =>
    intro d h; let n := fineSide L d top; let k := t + D
    have hk : d + 1 ≤ k := by dsimp only [k]; omega
    let Q := truncateTop (L := L) (d + 1) k top hk
    let P := truncateTop (L := L) d k top (Nat.le_of_succ_le hk)
    let E := fun w : LevelChain L d top × StepFluctuation L (t + e) n => extendChain a ρA (t + e) d top w.1 w.2
    let γ := fluctuationGaussian a L 1 (t + e) n
    have hP : Measurable P := ChainDownward.measurable_truncateTop d k top (Nat.le_of_succ_le hk)
    have hQ : Measurable Q := ChainDownward.measurable_truncateTop (d + 1) k top hk
    have hE : Measurable E := ChainDownward.measurable_extendChain a ρA (t + e) d top
    have hp : μ.map Q = ((μ.map P).prod γ).map E := by
      have hstep := hdown d hk; rwa [show t + D - d - 1 = t + e by omega] at hstep
    let f : FormFamily := fun m _ A => meanOf a ρA t L c G e m (c • A)
    let F := fun Z : LevelChain L (d + 1) top => f _ (chainBottom (d + 1) top Z)
    have hF : Measurable F := ((hGg _).descend_facts (a := a) (ρA := ρA) (t := t) (L := L)
      (d := e) (n := fineSide L (d + 1) top) c).2.1.continuous.measurable.comp
      ((measurable_const_smul c).comp (measurable_chainBottom (d + 1) top))
    obtain ⟨hi, heq⟩ := ih (d + 1) (by omega)
    have hmap : Integrable F (μ.map Q) := (integrable_map_measure hF.aestronglyMeasurable hQ.aemeasurable).2 hi
    rw [hp] at hmap; have hprod : Integrable (fun w => F (E w)) ((μ.map P).prod γ) := hmap.comp_measurable hE
    have hstep (x) : (∫ η, F (E (x, η)) ∂γ) = meanOf a ρA t L c G (e + 1) n (c • chainBottom d top x) := by
      rw [meanOf_succ c G hGg, pushColours_smul]; refine integral_congr_ae (.of_forall fun η => ?_)
      refine (bottom_extend (a := a) (ρA := ρA) (t + e) f d top x η).trans ?_
      simp only [f, smul_add] <;> rfl
    have hI := hprod.integral_prod_left
    have he := (integral_map hQ.aemeasurable hF.aestronglyMeasurable).trans heq
    rw [hp, integral_map hE.aemeasurable hF.aestronglyMeasurable,
      integral_prod (fun w => F (E w)) hprod, integral_map hP.aemeasurable hI.aestronglyMeasurable] at he
    simpa only [Function.comp_def, hstep] using And.intro (hI.comp_measurable hP) he
end Tower
section Point
variable {Λ : MomentParameters} (S : MomentPoint Λ)
open CompletedForms
private theorem integrable_at_last (B : Finset (Fin Λ.k)) (c : ℝ) (D : ℕ)
    (μ : Measure (LevelChain Λ.stepParams.side (S.lastSeparated + D) (S.data.period Λ.stepParams.side)))
    [IsProbabilityMeasure μ] {C : ℝ} (hm : ∀ i : Fin Λ.k,
      let F := fun X => S.completedForm S.lastSeparated D (S.data.period Λ.stepParams.side) i
        (truncateTop D (S.lastSeparated + D) (S.data.period Λ.stepParams.side) (Nat.le_add_left _ _) X)
      FiniteProductMoments.HasLpBound μ Λ.k F C) :
    Integrable (fun x => S.formProduct S.lastSeparated _ B (c • chainTop S.lastSeparated _
      (chainDescend S.lastSeparated D _ x))) μ := by
  let m := S.data.period Λ.stepParams.side
  let A := fun x => chainTop S.lastSeparated _ (chainDescend (L := Λ.stepParams.side) S.lastSeparated D m x)
  let H := fun i x => (1 / 2) * colourEval (S.supportForm S.lastSeparated _ i) (A x) (A x)
  simp only [MomentPoint.completedForm, cumulativeScores_self, add_zero, chainBottom_truncateTop] at hm
  have hi := (GaussianStepCumulant.moment_prod (μ := μ) (k := Λ.k) (J := B) (f := H)
    (B := fun _ => C) (fun i _ => hm i) (by simpa using Finset.card_le_univ B)).1
  apply (hi.const_mul ((S.scaleCoupling * (c * c)) ^ B.card)).congr
  filter_upwards with x
  simp only [MomentPoint.formProduct, colourEval_scale, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_; unfold H A; ring
end Point
theorem formMeansStatement_holds (hCont : ForAllParameters responseContractionAt) (hMom : completedFormEstimatesStatement)
    (hFl : gaussianChainFluctuationsStatement) (hHess : stepHessianPosDefStatement) : formMeansStatement := by
  unfold completedFormEstimatesStatement ForAllPoints at hMom
  unfold gaussianChainFluctuationsStatement ForAllPoints at hFl
  unfold formMeansStatement ForAllPoints
  have hHess' := ForAllParameters.of_response (atResponseParameters_of_family hHess)
  refine (hCont.inter (hHess'.inter (ForAllParameters.inter hMom hFl))).mono_on ?_
  rintro Λ cond ⟨⟨Cw, _, hθ, hCon⟩, hH, ⟨C1, c1, X1, hc1, hX1, hMS⟩, ⟨C2, c2, X2, hc2, hX2, hFS⟩⟩
  have hD := cond.table; have hn0 : 4096 ≤ Λ.stepParams.n₀ := hD.n₀_ge
  let q : ENNReal := 8 * (Λ.k : ENNReal)
  refine ⟨fun _ => 2 * (12 * (Real.sqrt (2 / Λ.table.lam) * (eLpNorm id q (gaussianReal 0 1)).toReal)), 1, Λ.floor,
    one_pos, le_rfl, fun S => ?_⟩
  have hGg : ∀ B : Finset (Fin Λ.k), ∀ (m : ℕ) [NeZero m], PolyGrowth (S.formProduct S.lastSeparated m B) := fun B m _ =>
    polyGrowth_formProduct S _ m B
  refine ⟨@fun d n _ hd hn => ?_, ?_, ?_, @fun D hD μ hc hdown B => ?_⟩
  · have hq1 : (1 : ENNReal) ≤ q := by
      unfold q; exact_mod_cast (Nat.mul_pos (by decide : 0 < 8) (NeZero.pos Λ.k) : 1 ≤ 8 * Λ.k)
    have hqt : q ≠ ⊤ := by simpa [q] using ENNReal.natCast_ne_top (8 * Λ.k)
    have hθ1 : Cw * (Λ.stepParams.side : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 / 2 := by
      refine hθ.trans ?_
      suffices h1 : (Λ.stepParams.side : ℝ) ^ (-(1 / 4) : ℝ) ≤ 1 by nlinarith
      · exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hD.L_odd.pos) (by norm_num)
    have hrate : 0 ≤ Λ.stepParams.weightRate := div_nonneg hD.rt_pos.le (by norm_num)
    have hCq : ∀ (u m : ℕ) [NeZero m], 64 ≤ m → ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ColourForm m), Measurable X →
        weightedCurvatureNorm μ (fun _ => 1) q (fun w => pushColours Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side u (X w)) ≤
          ENNReal.ofReal (1 / 2) * weightedCurvatureNorm μ (fun _ => 1) q X := fun u m _ hm Ω _ μ X hX =>
      (hCon u m hm (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
        (isSlowlyVaryingPair_one (div_nonneg hrate (by norm_num))) Ω μ X _ hq1 hX).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal hθ1) _)
    have hN : ∀ (u m : ℕ) [NeZero m], Λ.stepParams.n₀ ≤ m →
        weightedCurvatureNorm (fluctuationGaussian Λ.stepParams.coupling Λ.stepParams.side 1 u m) (fun _ => 1) q extendFluctuation ≤
        ENNReal.ofReal (12 * (Real.sqrt (2 / Λ.table.lam) * (eLpNorm id q (gaussianReal 0 1)).toReal)) := fun u m _ hm => by
      refine GoodStateColdLaw.weightedCurvatureNorm_fluctuation_le hq1 hqt (hH u m hm) fun b => ?_
      exact (le_abs_self _).trans ((hFS S u m (by omega) b b).trans_eq (by simp [supDist_self]))
    have hsd : Λ.stepParams.n₀ ≤ n := (S.n₀_le_levelSide (S.lastSeparated + d)).trans_eq hn.symm
    have hx := noise_bound (t := S.lastSeparated) (a := Λ.stepParams.coupling) (ρA := Λ.table.ρA) (L := Λ.stepParams.side)
      (q := q) hq1 (n₀ := Λ.stepParams.n₀) (by omega) hCq hN d n hsd
    refine hx.trans ?_; rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (sum_geometric_two_le d)) _
  · exact fun n _ B A => meanOf_zero _ (fun m _ => S.formProduct S.lastSeparated m B) n A
  · exact fun d n _ B A => meanOf_succ _ (fun m _ => S.formProduct S.lastSeparated m B) (hGg B) d n A
  · haveI := hc.isProbabilityMeasure
    have hm := (hMS S _ hD μ hc).1 D (Nat.le_add_left _ _) (by omega); rw [Nat.add_sub_cancel] at hm
    exact tower S.lastSeparated (S.scaleCoupling ^ (-(1 / 2) : ℝ))
      (fun m _ => S.formProduct S.lastSeparated m B) (hGg B) hdown (integrable_at_last S B _ D μ hm)
end FormMeans
end YangMills.Construction.MomentLaw
