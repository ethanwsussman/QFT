import YangMills.Expansion.Bounds.BlockExpansionIsAdmittedProof
import YangMills.Expansion.Bounds.ScoreOfAFieldHasItsSizeProof
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Construction
open scoped Topology
open MeasureTheory ColdStepAtMirrorFrames Estimates BondIntegration IteratedDerivative
  TorusComparison FamilyNorms CellCounting SummableBounds ThirdDerivative
open BlockAverages hiding bondSpread
namespace Interpolation.ExpansionThirdDeriv
variable {F : BlockFrame}
def topVariationFields (Th : imaginaryQuaternions → imaginaryQuaternions →L[ℝ] imaginaryQuaternions) (s a ρA : ℝ)
    (m : ℕ) (c : Fin 3 → F.Site F.top × Fin 4) (X : Fin 3 → imaginaryQuaternions)
    (π : Equiv.Perm (Fin 3)) (b : ↥(chordBonds (finiteCells F))) (V : F.GaugeField F.top) (v : BondVector) : BondVector :=
  topVariationCoords Th s a ρA m (c (π 0)) (X (π 0)) b.1 V v
end Interpolation.ExpansionThirdDeriv
end YangMills.Construction

open scoped Topology
open YangMills.Construction.BlockAverages YangMills.Construction.ColdStepAtMirrorFrames
open YangMills.Construction.IteratedDerivative YangMills.Construction.Estimates
namespace YangMills.Construction.Interpolation
open TorusFreezing
theorem familyLawHessian {F : BlockFrame} [Fintype F.Cell] {ρ x κ C W u : ℝ}
    {Ψ : StepVariable (finiteCells F) → ℝ} {θ : F.Cell → StepVariable (finiteCells F) → ℝ}
    (hx : 1 ≤ x) (hκ : 0 < κ) (hC : 0 ≤ C) (hu : 0 < u) (hsum : ∀ η ∈ openPolyball _ ρ, Ψ η = ∑ z, θ z η)
    (hθ : ∀ z, IsLocalTermAt ρ κ (C * u) (x / u) bondCell realCellDist z (θ z))
    (hcells : ∀ z : F.Cell, ∑ y : F.Cell, Real.exp (-(2 * κ * realCellDist z y)) ≤ W) :
    ∀ b : FrameChordBond F, ∀ (η : StepVariable (finiteCells F)) (b' : FrameChordBond F) (e e' : BondVector),
        (∀ b, ‖η b‖ < ρ) → |secondDerivAlong Ψ η (bondVariation b e) (bondVariation b' e')| ≤
          C * W * x * Real.exp (-(2 * κ * realCellDist (bondCell b') (bondCell b))) * ‖e‖ * ‖e'‖ := by
  intro b η b' e e' hη; let E (y : F.Cell) := Real.exp (-(2 * κ * realCellDist (bondCell b) y))
  have hx0 : 0 ≤ x := zero_le_one.trans hx; have hEs : ∑ y, E y ≤ W := hcells _
  have hO := ColdStepAtMirrorFrames.isOpen_openPolyball (ι := FrameChordBond F) ρ
  have smooth (y η) (hη : η ∈ openPolyball _ ρ) : ContDiffAt ℝ 2 (θ y) η := (hθ y).smooth.contDiffAt (hO.mem_nhds hη)
  have first (η) (hη : η ∈ openPolyball _ ρ) (v) : fderiv ℝ Ψ η v = ∑ y, fderiv ℝ (θ y) η v := by
    have h : Ψ =ᶠ[𝓝 η] fun ζ => ∑ y, θ y ζ := by
      filter_upwards [hO.mem_nhds hη] with ζ hζ using hsum ζ hζ
    rw [h.fderiv_eq, fderiv_fun_sum (fun y _ => (smooth y η hη).differentiableAt (by norm_num))]; simp
  let v := bondVariation b e
  have eq : (fun ζ => fderiv ℝ Ψ ζ v) =ᶠ[𝓝 η] fun ζ => ∑ y, fderiv ℝ (θ y) ζ v := by
    filter_upwards [hO.mem_nhds hη] with ζ hζ using first ζ hζ v
  have diff (y : F.Cell) (_ : y ∈ Finset.univ) : DifferentiableAt ℝ (fun ζ => fderiv ℝ (θ y) ζ v) η :=
    (((smooth y η hη).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const v)
  have h2 : secondDerivAlong Ψ η v (bondVariation b' e') = ∑ y, secondDerivAlong (θ y) η v (bondVariation b' e') := by
    unfold secondDerivAlong; rw [eq.fderiv_eq, fderiv_fun_sum diff]; simp
  rw [h2]; let k := Real.exp (-(2 * κ * realCellDist (bondCell b') (bondCell b)))
  have each (y : F.Cell) : |secondDerivAlong (θ y) η v (bondVariation b' e')| ≤ C * x * k * E y * ‖e‖ * ‖e'‖ := by
    refine ((hθ y).second η hη b b' e e').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    rw [show C * u * (x / u) = C * x by field_simp, mul_assoc (C * x)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity); unfold k E; rw [← Real.exp_add]
    have ht : realCellDist (bondCell b') (bondCell b) ≤ realCellDist (bondCell b') y + realCellDist (bondCell b) y := by
      unfold realCellDist
      have h := PatchLocality.cellSupDist_triangle (bondCell b') y (bondCell b)
      rw [BlockLines.cellSupDist_comm y] at h; exact_mod_cast h
    have hn : 0 ≤ realCellDist (bondCell b) y := Nat.cast_nonneg _
    have h1 := le_max_left (realCellDist (bondCell b) y) (realCellDist (bondCell b') y)
    have h2 := le_max_right (realCellDist (bondCell b) y) (realCellDist (bondCell b') y)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left ht hκ.le, mul_le_mul_of_nonneg_left h1 hκ.le,
      mul_le_mul_of_nonneg_left h2 hκ.le, mul_nonneg hκ.le hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ => each y).trans ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  have hCW := mul_le_mul_of_nonneg_left hEs hC; have hk : 0 ≤ k := (Real.exp_pos _).le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)
  exact (le_of_eq (by ring : C * x * k * ∑ y, E y = C * (∑ y, E y) * x * k)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCW hx0) hk)

end YangMills.Construction.Interpolation
end

namespace YangMills.Construction
open BlockAverages ColdStepAtMirrorFrames Interpolation Estimates CellCounting SmoothSlices SummableBounds
  TorusComparison FamilyNorms BondCoordinates Topology
namespace Interpolation.BlockExpansionThirdOrder
-- Frames
theorem norm_imaginaryCoords (w : imaginaryQuaternions) : ‖imaginaryCoords w‖ = ‖w‖ := by
  rw [← ImaginaryCoordinates.norm_toImaginary, TopVariation.toImaginary_imaginaryCoords]
end Interpolation.BlockExpansionThirdOrder
end YangMills.Construction

namespace YangMills.Construction
open MeasureTheory BlockAverages ColdStepAtMirrorFrames Interpolation BondIntegration Cumulants
  ConvexObservables TorusComparison Estimates CellCounting FamilyNorms SummableBounds
namespace ThirdOrderCovariance
section BallLaws
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} {p : ℝ → ℝ}
theorem ballCovariance_eq_of_ballDensity_eq {Φ₁ Φ₂ : BondField ι → ℝ}
    (h : ballDensity (cutoffFactor ρ p) Φ₁ = ballDensity (cutoffFactor ρ p) Φ₂) (f g : BondField ι → ℝ) :
    ballCovariance (cutoffFactor ρ p) Φ₁ f g = ballCovariance (cutoffFactor ρ p) Φ₂ f g := by
  simp only [ballCovariance, TorusFreezing.RemainderProof.ballExpectation_congr_of_density h]
private def CovLe (ρ : ℝ) (p : ℝ → ℝ) (Ψ A f : BondField ι → ℝ) (B : ℝ) : Prop :=
  Integrable (fun η => f η * ballDensity (cutoffFactor ρ p) Ψ η) ∧
    Integrable (fun η => A η * f η * ballDensity (cutoffFactor ρ p) Ψ η) ∧ |ballCovariance (cutoffFactor ρ p) Ψ A f| ≤ B

private theorem CovLe.add {Ψ A f g : BondField ι → ℝ} {B C : ℝ}
    (hf : CovLe ρ p Ψ A f B) (hg : CovLe ρ p Ψ A g C) : CovLe ρ p Ψ A (fun η => f η + g η) (B + C) := by
  refine ⟨by simpa only [add_mul, Pi.add_def] using hf.1.add hg.1,
    by simpa only [mul_add, add_mul, Pi.add_def] using hf.2.1.add hg.2.1, ?_⟩
  have he : ballCovariance (cutoffFactor ρ p) Ψ A (fun η => f η + g η) =
      ballCovariance (cutoffFactor ρ p) Ψ A f + ballCovariance (cutoffFactor ρ p) Ψ A g := by
    simp only [ballCovariance, mul_add]
    rw [BallExpectation.add hf.1 hg.1, BallExpectation.add hf.2.1 hg.2.1]; ring
  rw [he]; exact (abs_add_le _ _).trans (add_le_add hf.2.2 hg.2.2)
private theorem ballCovariance_le_of_average {Ψ A D : BondField ι → ℝ} {B : ℝ}
    {f : Equiv.Perm (Fin 3) → BondField ι → ℝ}
    (hD : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → D η = (1 / 6) * ∑ π, f π η) (hf : ∀ π, CovLe ρ p Ψ A (f π) B) :
    |ballCovariance (cutoffFactor ρ p) Ψ A D| ≤ B := by
  have average (g : BondField ι → ℝ) (gs : Equiv.Perm (Fin 3) → BondField ι → ℝ)
      (h : ∀ η : BondField ι, (∀ b, ‖η b‖ < ρ) → g η = (1 / 6) * ∑ π, gs π η)
      (hi : ∀ π, Integrable fun η => gs π η * ballDensity (cutoffFactor ρ p) Ψ η) :
      ballExpectation (cutoffFactor ρ p) Ψ g = (1 / 6) * ∑ π, ballExpectation (cutoffFactor ρ p) Ψ (gs π) := by
    rw [CutoffExpectation.ballExpectation_congr_on_ball h, BallExpectation.const_mul,
      BallExpectation.finsetSum _ (fun π _ => hi π)]
  have e1 := average D f hD (fun π => (hf π).1)
  have e2 := average (fun η => A η * D η) (fun π η => A η * f π η) (fun η hη => by
    rw [hD η hη, ← Finset.mul_sum]
    ring) (fun π => (hf π).2.1)
  have he : ballCovariance (cutoffFactor ρ p) Ψ A D = (1 / 6) * ∑ π, ballCovariance (cutoffFactor ρ p) Ψ A (f π) := by
    unfold ballCovariance; rw [e1, e2, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun π _ => (hf π).2.2)
    (by norm_num : (0 : ℝ) ≤ 1 / 6)).trans (le_of_eq ?_)
  simp [Finset.card_univ, Fintype.card_perm, Nat.factorial]
  <;> ring
end BallLaws
theorem siteTerm_le {Tn cA cH c α E₃ xi sx S₂ Q e2 e56 : ℝ} (hTn : 0 ≤ Tn) (hcA : 0 ≤ cA)
    (hcH : 0 ≤ cH) (hc : 0 ≤ c) (hα : 0 < α) (hE₃ : 0 ≤ E₃) (hxs : xi * sx = 1) (tA : e2 * Q ≤ S₂ * e56) :
    Tn * cA * cH * (cH * α * (c * E₃ * xi * e2) * (c * sx) * Q) ≤ Tn * cA * cH * E₃ * (cH * c ^ 2 * S₂) * α * e56 := by
  have a1 : cH * α * (c * E₃ * xi * e2) * (c * sx) * Q ≤ cH * α * c ^ 2 * E₃ * (S₂ * e56) := by
    have e : cH * α * (c * E₃ * xi * e2) * (c * sx) * Q = cH * α * c ^ 2 * E₃ * (xi * sx) * (e2 * Q) := by ring
    rw [e, hxs, mul_one]; exact mul_le_mul_of_nonneg_left tA (by positivity)
  exact (mul_le_mul_of_nonneg_left a1 (show 0 ≤ Tn * cA * cH by positivity)).trans_eq (by ring)
-- Weighted Sums
open PartMeanDeriv (cellSupDist_le_cellsDiameter exp_decay_of_bond_cover)
variable {F : BlockFrame}
private def Covers {k j : ℕ} (c : Fin 2 → F.Site F.top × Fin 4) (cs : Fin k → F.Site F.top × Fin 4)
    (ds : Fin j → F.Site F.top × Fin 4) : Prop := ∀ l, (∃ i, c l = cs i) ∨ ∃ i, c l = ds i

open IteratedDerivative in
/-- Both derivative slots can hit either the expansion or its vector field.
All four Leibniz terms have the same covariance estimate. -/
private theorem leibnizCovariance {V : F.GaugeField F.top} {ρ B : ℝ} {p : ℝ → ℝ}
    {Ψ A : StepVariable (finiteCells F) → ℝ} {G : StepVariable (finiteCells F) → F.GaugeField F.top → ℝ}
    {Z : FrameChordBond F → F.GaugeField F.top → BondVector → BondVector}
    {c : Fin 2 → F.Site F.top × Fin 4} {X : Fin 2 → imaginaryQuaternions} (hX : AreUnitVectors X)
    (h : ∀ (k j : ℕ) (cs : Fin k → F.Site F.top × Fin 4) (ds : Fin j → F.Site F.top × Fin 4)
        (Xs : Fin k → imaginaryQuaternions) (Ys : Fin j → imaginaryQuaternions),
      k ≤ 2 → j ≤ 2 → AreUnitVectors Xs → AreUnitVectors Ys → Covers c cs ds →
      CovLe ρ p Ψ A (fun η => ∑ b, fieldDerivative b
        (fun v => bondDeriv (fun W => Z b W v) V ds Ys)
        (fun ζ => bondDeriv (G ζ) V cs Xs) η) B) :
    CovLe ρ p Ψ A (fun η =>
      (∑ b, fieldDerivative b (Z b V) (fun ζ => bondDeriv (G ζ) V c X) η) +
        movingFieldRemainder G Z V c X η) (4 * B) := by
  have h0 := h 2 0 c Fin.elim0 X Fin.elim0 le_rfl (by decide) hX (fun i => i.elim0) (fun l => .inl ⟨l, rfl⟩)
  have h2 := h 0 2 Fin.elim0 c Fin.elim0 X (by decide) le_rfl (fun i => i.elim0) hX (fun l => .inr ⟨l, rfl⟩)
  have h1 (i j : Fin 2) (hij : i ≠ j) := h 1 1 (fun _ => c i) (fun _ => c j) (fun _ => X i) (fun _ => X j)
      (by decide) (by decide) (fun _ => hX _) (fun _ => hX _) (fun l => by
        rcases (show l = i ∨ l = j by omega) with rfl | rfl
        · exact .inl ⟨0, rfl⟩
        · exact .inr ⟨0, rfl⟩)
  simp only [SharedProofs.bondDeriv_zero] at h0 h2
  simp only [movingFieldRemainder, Finset.sum_add_distrib]; rw [show 4 * B = B + (B + B + B) by ring]
  exact h0.add (((h1 1 0 (by decide)).add (h1 0 1 (by decide))).add h2)

private theorem weightedSums_le {Y Z : F.Cell} {c₃ : Fin 3 → F.Site F.top × Fin 4} (π : Equiv.Perm (Fin 3))
    {k j : ℕ} {cs : Fin k → F.Site F.top × Fin 4} {ds : Fin j → F.Site F.top × Fin 4}
    (cover : Covers ![c₃ (π 1), c₃ (π 2)] cs ds) {κ S₂ : ℝ} (hκ : 0 < κ)
    (hS₂ : ∑ b : FrameChordBond F, Real.exp (-(κ / 64 * (cellSupDist (enclosingCell b.1.1) Y : ℝ))) ≤ S₂) :
    Real.exp (-(2 ^ 4 * κ * (bondSpan Z cs : ℝ))) *
        (∑ b : FrameChordBond F, Real.exp (-(2 ^ 6 * κ * bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds))) *
          Real.exp (-(κ / 8 * cellsDiameter ![Y, Z, enclosingCell b.1.1]))) ≤
      S₂ * (Real.exp (-(κ / 2 ^ 5 * (bondSpan Y c₃ : ℝ))) * Real.exp (-(κ / 64 * (cellSupDist Z Y : ℝ)))) := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun b : (FrameChordBond F) =>
    Real.exp (-(κ / 64 * (cellSupDist (enclosingCell b.1.1) Y : ℝ))) *
      (Real.exp (-(κ / 2 ^ 5 * (bondSpan Y c₃ : ℝ))) * Real.exp (-(κ / 64 * (cellSupDist Z Y : ℝ))))) fun b _ => ?_).trans ?_
  · set B := enclosingCell b.1.1 with hB
    let vs : Fin (j + 1) → F.Site F.top × Fin 4 := Fin.cons (c₃ (π 0)) ds
    have toB (l : Fin (j + 1)) : cellSupDist B (vs l).1 ≤ bondListDistance B vs :=
      Finset.le_sup (f := fun i => cellSupDist B (vs i).1) (Finset.mem_univ l)
    have dec := exp_decay_of_bond_cover (c := c₃) ![Y,Z,B] 0
      ![0,bondSpan Z cs,bondListDistance B vs] ![κ,2 ^ 4 * κ,2 ^ 6 * κ]
      (κ := κ / 2 ^ 5) (δ := κ / 16) (by positivity) (by linarith)
      (fun i => by fin_cases i <;> simp <;> linarith) (by
        intro i; obtain ⟨q, rfl⟩ := π.surjective i
        refine Fin.cases ⟨2, toB 0⟩ (fun l => ?_) q
        have ht : c₃ (π l.succ) = ![c₃ (π 1), c₃ (π 2)] l := by fin_cases l <;> rfl
        rw [ht]; rcases cover l with ⟨m, hm⟩ | ⟨m, hm⟩
        · rw [hm]; exact ⟨1, bondSpan_ge_siteSupDist Z cs m⟩
        · rw [hm]; exact ⟨2, by simpa [vs] using toB m.succ⟩)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul] at dec
    have toY (i : Fin 3) : (cellSupDist (![Y,Z,B] i) Y : ℝ) ≤ (cellsDiameter ![Y,Z,B] : ℝ) :=
      Nat.cast_le.mpr (cellSupDist_le_cellsDiameter ![Y,Z,B] i 0)
    have hz : (cellSupDist Z Y : ℝ) ≤ (cellsDiameter ![Y,Z,B] : ℝ) := toY 1
    have hb : (cellSupDist B Y : ℝ) ≤ (cellsDiameter ![Y,Z,B] : ℝ) := toY 2
    simp only [← Real.exp_add, Real.exp_le_exp] at dec ⊢
    change -(2 ^ 4 * κ * bondSpan Z cs) + -(2 ^ 6 * κ * bondListDistance B vs) +
      -(κ / 16 * cellsDiameter ![Y,Z,B]) ≤ -(κ / 2 ^ 5 * bondSpan Y c₃) at dec
    linarith only [dec, mul_le_mul_of_nonneg_left hz hκ.le, mul_le_mul_of_nonneg_left hb hκ.le,
      mul_nonneg hκ.le (show 0 ≤ (cellsDiameter ![Y,Z,B] : ℝ) by positivity)]
  · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hS₂ (by positivity)
end ThirdOrderCovariance
end YangMills.Construction

namespace YangMills.Construction
open scoped Topology
open MeasureTheory ColdStepAtMirrorFrames Estimates BondIntegration IteratedDerivative
  TorusComparison FamilyNorms CellCounting SummableBounds ThirdDerivative Cumulants ThirdOrderCovariance
open BlockAverages hiding bondSpread
namespace Interpolation

open ExpansionThirdDeriv in
theorem localizedThirdOrderCovarianceBound_of
    (hKern : interpolationKernelBoundsStatement) (hFr : interpolatedFramesStatement)
    (hParts : TorusFreezing.stepLawLocalDecomposition)
    (hMove : topVariationAlongField) (hField : TopVariationCoordsSmooth)
    (hRS : rightTranslationSmooth) (hSym : ThirdDerivEqMeanOverOrders) (hMov : MovingFieldSecondDeriv)
    (hScore : fieldScoreSizeStatement) (hRim : cutoffDerivMomentsStatement) (hTr : transportBoundsStatement)
    (hS : _root_.YangMills.Construction.CellCounting.ExpDecaySumBounded)
    (hJS : JointlyContDiffOnBallsOfDisplacements) (hBd : cellBondsCardStatement) (hSi : SitesPerCellLePow)
    (hTO : CovarianceWithFieldDerivativeDecay) : localizedThirdOrderCovarianceBound := by
  obtain ⟨Kbase, Dk, hKp, -, hKt⟩ := hKern
  obtain ⟨⟨_, CqO, _, hFr⟩, ⟨Mf, hMf0, hMf⟩, ⟨Th₀, CT, hCT, hShift, hThs, hThb⟩⟩ := hFr, hField, hRS
  choose! Wl hWl0 hWf using fun (L : ℕ) (κ : ℝ) => frameDecaySums hS hBd L (κ / 64)
  obtain ⟨Cb0, Ck0, -, -, hTrT⟩ := hTr
  choose! Crf _ hCrf using fun (U : StepParameters) (j q N : ℕ) hρ hcut hlam hCt hj hq =>
    hRim U.ballRadius U.p U.chainParams.lam U.Ct (Wl U.L U.κ) hρ hcut hlam hCt (hWl0 _ _) j q N hj hq
  choose! Csf _ hCsf using fun (U : StepParameters) hρ hcut hlam =>
    hScore U.ballRadius U.p (Crf U) U.chainParams.lam (Wl U.L U.κ)
      hρ hcut hlam (hWl0 _ _)
  let Cz (U : StepParameters) (q : ℕ) := max |CqO U q| |Csf U q|
  let Cf (U : StepParameters) := variationFieldConstant Mf CT (Kbase (rateParameters U))
  let G (U : StepParameters) (c : ℝ) := max c (((Wl U.L U.κ + 1) * (c * Wl U.L U.κ + U.Ct + 3) + 1) * (Cf U + 1))
  choose! Tf hTf using (show ∀ N κ lam, 0 < κ → 0 < lam → ∃ t, FieldCovarianceBound N κ lam t from hTO)
  let budget (U : StepParameters) (c : ℝ) :=
    let C := G U c; let W := Wl U.L U.κ
    let H := sizeConstantSum (Cz U) 3
    4 * Tf (4 * U.L ^ 4) U.κ U.chainParams.lam * H * (H * C ^ 2 * W) * W
  have hP := (hKt.and hFr).and (hParts.and hTrT)
  -- The exponent estimate already chooses the widths and the coupling needed here.
  refine SummableBounds.joinAtLoweredSmallnessConstant _ (ExponentBoundSteps.ExponentBoundConstants Dk 0)
    (fun T => ∀ Cq : ℕ → ℝ, (∀ q, 0 ≤ Cq q) → localizedThirdOrderCovarianceBoundAt T Cq)
    budget hP (ExponentBoundSteps.eventually_exponentBoundConstants Estimates.frameRadiusGrowth hS Dk 0) ?_
  rintro T c hc1 hodd hn1 hy1 hE hη₃ hη₁ hκ hσ hch hcut hGle ⟨⟨hk, fr⟩, hpt, htr⟩ hN
  have hρ : 0 < T.ballRadius :=
    YangMills.Construction.ColdStepAtMirrorFrames.StepParameters.ballRadius_pos_of (by positivity)
  have hlam : 0 < T.chainParams.lam := hch.positivity.2.2.1
  have hκ₂ : 2 ^ 9 * T.κ ≤ T.chainParams.κ₂ := by nlinarith [hch.classical.1.2.2.2.2.1, hN.rate_le]
  -- Work at the same lowered smallness constant for all pieces of the expansion.
  let U := { T with Cs := 0, E := 0, n₀ := 0, CE := 0, coupling := 0 }
  let Cb := Cb0 (rateParameters T)
  let Kc := Kbase (rateParameters T); let W := Wl T.L T.κ
  change TransportBoundsAt T Cb (Ck0 (rateParameters T)) at htr
  have hW0 : 0 ≤ W := hWl0 _ _
  let C := G U c; obtain ⟨hcs, hss⟩ := max_le_iff.mp (show G U c ≤ C from le_rfl)
  change ((W + 1) * (c * W + T.Ct + 3) + 1) * (variationFieldConstant Mf CT Kc + 1) ≤ C at hss
  have hSc := hCsf U hρ hcut hlam; have hCzO (q) : |CqO U q| ≤ Cz U q := le_max_left _ _
  have hCzS (q) : |Csf U q| ≤ Cz U q := le_max_right _ _
  intro Cq hCq t x α φ F V Y c₃ X A hx hα hφ hTF hV hX hloc
  let s : ℝ := 1; have hs0 : 0 ≤ s := zero_le_one
  have hs1 : s ≤ 1 := le_rfl; have hρ' : T.ballRadius = T.σ / 64 := rfl
  have hcut' : IsCutoff T.ballRadius T.p := hcut
  obtain ⟨hFL, hFt, n', hside, hn₀⟩ := id hTF; have hn64 : 64 ≤ n' := hN.n₀_large.trans hn₀
  have hs2 := hTF.extent_ge (m := 2) (le_trans (by decide : 2 ≤ 64) hN.n₀_large)
  have hsne := hTF.extent_ne_zero hn1; have hLodd : Odd F.blockSide := hFL ▸ hodd
  have hper (i) : F.period F.top i ≠ 0 := (F.neZero_top_period (hsne i)).out
  have hx1 : 1 ≤ x := hy1.trans hx; have hx0 : 0 < x := by linarith
  have hr₂ : 0 ≤ T.chainParams.κ₂ := by nlinarith
  have hK (k) : 0 ≤ Kc k := (hKp (rateParameters T) k).le; have hE0 : 0 < T.E := by linarith
  have hE₃ : T.E ≤ T.energyRatio := le_div_self hE0.le hη₃ hη₁
  have hE₃0 : 0 ≤ T.energyRatio := by linarith
  have hlow : IsCubicTorusAbove T.L F.depth T.n₀ F := ⟨hFL, rfl, n', hside, by
    exact le_trans (b := n') hn₀ (Nat.le_mul_of_pos_right _ hodd.pos)⟩
  have hsm := fun (V' : F.GaugeField F.top) (hV' : IsSmallCurvature (5 / 4 * T.σ) V') =>
    ((fr t x hx).one_torus F V' s hTF hV' hs0 hs1).small
  have hkr := fun (V' : F.GaugeField F.top) (η : StepVariable (finiteCells F)) (hV' : IsSmallCurvature (5 / 4 * T.σ) V')
      (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) => hk x t F V' s η hx hTF hV' hs0 hs1 hη
  have h0ball : ∀ b : ↥(chordBonds (finiteCells F)), ‖(0 : StepVariable (finiteCells F)) b‖ ≤ T.ballRadius := fun b => by
    simpa using hρ.le
  have hroom : ∀ V' : F.GaugeField F.top, IsSmallCurvature (5 / 4 * T.σ) V' → ∀ b ∈ chordBonds (finiteCells F),
      ‖interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) b V'‖ + T.ballRadius ≤ 1 := fun V' hV' b hb => by
    exact ((hsm V' hV').norm_add_le b hb).trans hch.classical.1.2.1
  have hkV := hkr V 0 hV h0ball
  have hroom2 (b) (hb : b ∈ chordBonds (finiteCells F)) :
      ‖interpolatedFrame s T.a T.chainParams.ρA (frameRadius x) b V‖ + 2 * T.ballRadius < 1 := by
    rw [hρ']; nlinarith [(hsm V hV).norm_le b hb, hN.σ_small]
  have hcoldF : ∀ V' : F.GaugeField F.top, IsSmallCurvature (5 / 4 * T.σ) V' → ∀ η : StepVariable (finiteCells F),
      (∀ b, ‖η b‖ ≤ T.ballRadius) →
      IsSmallCurvature T.σ (interpolatedField s T.a T.chainParams.ρA (frameRadius x) V' η) := fun V' hV' η hη =>
    ((hsm V' hV').small_curvature_nearby η hη).mono (by linarith)
  have rφ (y : F.Site F.depth) : JointlyContDiffOnBalls T.ballRadius V
      (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y) :=
    hJS F T.ballRadius V _ fun ζ hζ l j b u c X hu hX => by
      exact_mod_cast (isTransportBounded_of htr hx hE0.le hE₃0 hφ hTF hV hs0 hs1 hζ).smooth y l j b u c X hu hX
  set Fam : StepVariable (finiteCells F) → ℝ := familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ V with hFam
  set d : ↥(chordBonds (finiteCells F)) → ↥(chordBonds (finiteCells F)) → ℝ := fun b b' =>
    (cellSupDist (enclosingCell b.1.1) (enclosingCell b'.1.1) : ℝ) with hdd
  obtain ⟨hconvF, -, hob⟩ := (fr t x hx).single hTF hV (.ofFamily s φ hs0 hs1 hφ)
  obtain ⟨Ψ, K, ag, hconvex, hsl0, hsl⟩ := hconvF
  have hdens : ballDensity (cutoffFactor T.ballRadius T.p) Fam = ballDensity (cutoffFactor T.ballRadius T.p) Ψ :=
    CutoffExpectation.density_congr fun η hη => (ag η hη).symm
  have hopen : IsOpen {ζ : StepVariable (finiteCells F) | ∀ b, ‖ζ b‖ < T.ballRadius} := Interpolation.ObservableSizes.isOpen_bondBall _
  have hd : IsPseudoMetricOnBonds d := frameChord_pseudoMetric
  have sums := hWf T.L T.κ (by positivity) hodd
  have bonds (r) (hr : T.κ / 64 ≤ r) := (sums r hr).1 F hFL hs2; have hWb := bonds (2 * T.κ) (by linarith)
  have hfin : Finite F.Cell := IsCubicTopTorus.finite_cells hTF hn1
  let _ : Fintype F.Cell := Fintype.ofFinite _
  have hWc (z : F.Cell) : ∑ y : F.Cell, Real.exp (-(2 * T.κ * TorusFreezing.realCellDist z y)) ≤ W := by
    refine le_trans (le_of_eq ?_) ((sums (2 * T.κ) (by linarith)).2.1 F z)
    exact Finset.sum_congr rfl fun y _ => by simp only [TorusFreezing.realCellDist, BlockLines.cellSupDist_comm z y]
  have hWd (b₀) : ∑ b, Real.exp (-(2 * T.κ * d b b₀)) ≤ W := hWb _
  have hlaw : HasUniformlyConvexLaw T.ballRadius T.chainParams.lam x T.κ T.Ct d Ψ :=
    ⟨Ψ, K, fun _ _ => rfl, hconvex, hsl0, hsl⟩
  have hFd := fun (π : Equiv.Perm (Fin 3)) (b : ↥(chordBonds (finiteCells F))) (v : BondVector)
      (hv : ‖v‖ < 2 * T.ballRadius) =>
    hMf F s T.a T.chainParams.ρA T.chainParams.κ₂ CT (frameRadius x) V Th₀ Kc b.1 (c₃ (π 0)) (X (π 0)) v hper hr₂ hK hCT
      hThs hThb (hkV.analytic b.1 b.2) (fun i cs Xs h1 hXs => hkV.frame_deriv b.1 b.2 i cs Xs h1 hXs)
      (by have := hroom2 b.1 b.2; linarith) (hX (π 0))
  let Z := topVariationFields Th₀ s T.a T.chainParams.ρA (frameRadius x) c₃ X
  let z (π : Equiv.Perm (Fin 3)) {j : ℕ} (ds : Fin j → F.Site F.top × Fin 4) (Ys : Fin j → imaginaryQuaternions)
    (b : FrameChordBond F) (v : BondVector) := bondDeriv (fun W => Z π b W v) V ds Ys
  have hρ2 : ∀ v : BondVector, ‖v‖ < T.ballRadius → ‖v‖ < 2 * T.ballRadius := fun v hv => by linarith
  have hc0 : 0 ≤ c := by linarith
  have hCf0 : 0 ≤ variationFieldConstant Mf CT Kc := by unfold variationFieldConstant; positivity [hK 1, hK 2, hK 3]
  have hCt0 : 0 ≤ T.Ct := zero_le_one.trans hN.one_le_Ct
  have hrimB (j q N : ℕ) (b' : ↥(chordBonds (finiteCells F))) : 1 ≤ j → 1 ≤ q →
      Integrable (fun η => |iteratedDeriv j T.p ‖η b'‖| ^ q * ballDensity (cutoffFactor T.ballRadius T.p) Ψ η) ∧
      ballExpectation (cutoffFactor T.ballRadius T.p) Ψ (fun η => |iteratedDeriv j T.p ‖η b'‖| ^ q) ≤ Crf U j q N * (x ^ N)⁻¹ :=
    fun hj hq' => hCrf U j q N hρ hcut hlam (zero_le_one.trans hN.one_le_Ct) hj hq' _ x T.κ d Ψ K hx1
      hκ.le hd hconvex hWd hsl0 hsl b'
  obtain ⟨Φ, hΦ, -, hsum, hterm⟩ := hpt t x s (.ofFamily φ) F V hx hs0 hs1 hφ hTF hV
  have hu : 0 < 1 + T.energyRatio := by positivity
  have hu' : 1 + T.energyRatio ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (hN.slope_le.trans hx)
  have hux : 1 + T.energyRatio ≤ x := hu'.trans (Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx1]⟩)
  have hess := familyLawHessian (Ψ := Ψ) (ρ := T.ballRadius)
    (θ := TorusFreezing.stepLawCellPart (.ofFamily φ) s T.a T.chainParams.ρA T.chainParams.lam x (frameRadius x) V)
    hx1 hκ hc0 hu (fun η hη => (ag η hη).trans ((hΦ η hη).symm.trans (hsum η hη)))
    (hterm _ (by linarith : 1 ≤ 1 + T.energyRatio) le_rfl hux) hWc
  -- Each of the four fields inherits the same spatial decay from the shifted frame.
  have hscore (π : Equiv.Perm (Fin 3)) {j : ℕ} (ds : Fin j → F.Site F.top × Fin 4)
      (Ys : Fin j → imaginaryQuaternions) (hj : j ≤ 2) (hYs : AreUnitVectors Ys) (b : FrameChordBond F) :
      (∀ v : BondVector, ‖v‖ ≤ T.ballRadius → ContDiffAt ℝ 1 (z π ds Ys b) v) ∧
      (∀ v : BondVector, ‖v‖ < T.ballRadius → ‖z π ds Ys b v‖ ≤ C * Real.sqrt x * Real.exp (-(2 ^ 6 * T.κ *
            bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds))) / Real.sqrt x) ∧
      ContDiffOn ℝ 1 (fieldScore T.p Ψ b (z π ds Ys b)) {η | ∀ b, ‖η b‖ < T.ballRadius} ∧
      HasLocalSize T.ballRadius (cutoffFactor T.ballRadius T.p) Ψ (Cz U) x T.κ
        (C * Real.sqrt x * Real.exp (-(2 ^ 6 * T.κ * bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds))))
        (fun b' => (cellSupDist (enclosingCell b'.1.1) (enclosingCell b.1.1) : ℝ)) (fieldScore T.p Ψ b (z π ds Ys b)) := by
    set E₂ : ℝ := Real.exp (-(T.chainParams.κ₂ * (bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds) : ℝ))) with hE₂
    have hE₂0 : 0 < E₂ := Real.exp_pos _
    have hu0 : 0 < (variationFieldConstant Mf CT Kc + 1) * E₂ := by positivity
    let U₂ := (variationFieldConstant Mf CT Kc + 1) * E₂
    have hfacts (v : BondVector) (hv : ‖v‖ < T.ballRadius) :
        ContDiffAt ℝ 2 (z π ds Ys b) v ∧ ‖z π ds Ys b v‖ ≤ U₂ ∧ ‖fderiv ℝ (z π ds Ys b) v‖ ≤ U₂ ∧
        ∀ e : BondVector, ‖e‖ = 1 → ‖fderiv ℝ (fun w => fderiv ℝ (z π ds Ys b) w e) v‖ ≤ U₂ := by
      obtain ⟨-, h2, k1, k2, h3⟩ := hFd π b v (hρ2 v hv) j ds Ys hj hYs
      have hCT₂ : variationFieldConstant Mf CT Kc * E₂ ≤ U₂ := mul_le_mul_of_nonneg_right (by linarith) hE₂0.le
      exact ⟨h2, k1.trans hCT₂, k2.trans hCT₂, fun e he => (h3 e he).trans hCT₂⟩
    have r := hSc _ x T.κ T.Ct (c * W) ((variationFieldConstant Mf CT Kc + 1) * E₂) d Ψ b (z π ds Ys b) hx1 hκ.le hCt0
      (mul_nonneg hc0 hW0) hu0 hd hconvex.smooth hlaw hWd hrimB (fun η e hη => hsl η hη b e) (hess b) hfacts
    have hrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have hE6 : E₂ ≤ Real.exp (-(2 ^ 6 * T.κ * bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (by linarith only [hκ, hκ₂] : 2 ^ 6 * T.κ ≤ T.chainParams.κ₂) (Nat.cast_nonneg _)))
    refine ⟨?_, ?_, r.1, ResponseInTheExpansion.hasLocalSize_mono hCzS (by positivity) ?_ r.2⟩
    · exact fun v hv => (hFd π b v (by linarith) j ds Ys hj hYs).2.1.of_le (by norm_num)
    · intro v hv; rw [le_div_iff₀ (Real.sqrt_pos.mpr hx0)]
      have hCfCT : 0 ≤ variationFieldConstant Mf CT Kc + 1 := by linarith
      have hCs := (le_mul_of_one_le_left hCfCT (le_add_of_nonneg_left (by positivity) : 1 ≤ (W + 1) * (c * W + T.Ct + 3) + 1)).trans hss
      exact (mul_le_mul_of_nonneg_right (((hfacts v hv).2.1).trans
        (mul_le_mul hCs hE6 hE₂0.le (hCfCT.trans hCs))) hrt).trans_eq (by ring)
    calc ((W + 1) * (c * W + T.Ct + 3) + 1) * Real.sqrt x * ((variationFieldConstant Mf CT Kc + 1) * E₂)
        = (((W + 1) * (c * W + T.Ct + 3) + 1) * (variationFieldConstant Mf CT Kc + 1)) * (Real.sqrt x * E₂) := by ring
      _ ≤ C * (Real.sqrt x * Real.exp (-(2 ^ 6 * T.κ * bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds)))) :=
          mul_le_mul hss (mul_le_mul_of_nonneg_left hE6 hrt) (by positivity)
            ((mul_nonneg (by positivity) (by linarith)).trans hss)
      _ = _ := by ring
  have hlow' : IsCubicTorusAbove T.L t T.n₀ F := hFt ▸ hlow
  have hxh : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
  let Hs (y : F.Site F.depth) (π : Equiv.Perm (Fin 3)) (ζ : StepVariable (finiteCells F)) := bondDeriv
    (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y ζ) V ![c₃ (π 1), c₃ (π 2)] ![X (π 1), X (π 2)]
  let Rs (y : F.Site F.depth) (π : Equiv.Perm (Fin 3)) :=
    movingFieldRemainder (fun ζ V' => interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y ζ V')
      (Z π) V ![c₃ (π 1), c₃ (π 2)] ![X (π 1), X (π 2)]
  have hobs (y : F.Site F.depth) {k : ℕ} (cs : Fin k → F.Site F.top × Fin 4)
    (Xs : Fin k → imaginaryQuaternions) (hk : k ≤ 2) (hXs : AreUnitVectors Xs) : HasLocalSize T.ballRadius
    (cutoffFactor T.ballRadius T.p) Ψ (Cz U) x T.κ (C * T.energyRatio * x ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(2 ^ 4 * T.κ * bondSpan (enclosingCell y) cs))) (bondDistToCell (enclosingCell y))
    (fun ζ => bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y ζ) V cs Xs) := by
    have key := hob.expansion_deriv s T.E φ y k cs Xs hs0 hs1 hE0 hφ hk hXs
    simp only [InterpolatedBirths.extendByZero_id] at key
    refine ResponseInTheExpansion.hasLocalSize_mono hCzO (by positivity) ?_
      (ResponseInTheExpansion.hasLocalSize_congr_density hdens key)
    have hm : (if k = 2 then T.E / T.η₃ else T.E) ≤ T.energyRatio := by
      split
      exacts [le_rfl, hE₃]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hm hc0).trans (mul_le_mul_of_nonneg_right hcs hE₃0)) hxh) (Real.exp_pos _).le
  -- Symmetrize the two slots left after the first variation.
  have decomp (y : F.Site F.depth) (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ < T.ballRadius) :
      bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y η) V c₃ X =
        (1 / 6) * ∑ π, ((∑ b, fieldDerivative b (Z π b V) (Hs y π) η) + Rs y π η) := by
    have hηc (b) : ‖η b‖ ≤ T.ballRadius := (hη b).le
    rw [hSym F F.top (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y η) V c₃ X hper fun q c' X' =>
      (rφ y q c' X' η hηc).comp (f := fun τ : Fin q → ℝ => (τ, η)) 0 (contDiff_id.prodMk contDiff_const).contDiffAt]
    congr 1; refine Finset.sum_congr rfl fun π _ => ?_
    refine (hMov F V (fun ζ V' => interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y ζ V')
      (Z π) (fun W => bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y η) W
        (fun _ : Fin 1 => c₃ (π 0)) (fun _ => X (π 0))) ![c₃ (π 1), c₃ (π 2)] ![X (π 1), X (π 2)] η ?_
      (fun b => ((hFd π b (η b) (hρ2 _ (hη b))) 2 _ _ le_rfl (ClusterExpansionOfAStep.areUnitVectors_pair (hX (π 1)) (hX (π 2)))).1) ?_)
    · filter_upwards [hopen.mem_nhds hη] with ζ hζ using
        ChartDisplacement.rotatedEval_contDiffAt (rφ y _ _ _ ζ fun b => (hζ b).le)
    · filter_upwards [ColdStepAtMirrorFrames.eventually_isSmallCurvature_of_bondSpread hV
        ![c₃ (π 1), c₃ (π 2)] ![X (π 1), X (π 2)]] with r hr
      exact hMove F s T.a T.chainParams.ρA T.ballRadius (frameRadius x) _ (fun w X' => Th₀ w X') hLodd hs2 hρ hShift
        (hkr _ 0 hr h0ball).analytic (hroom _ hr) (subtractTrivial φ F y) η (c₃ (π 0)) (X (π 0)) hη
        (fun k c' X' => ((hφ.smooth F hlow' y _ (hcoldF _ hr η hηc)) k c' X').sub contDiffAt_const)
  let Cc := Cz U; have hCc0 (q) : 0 ≤ Cc q := (abs_nonneg _).trans (hCzO q)
  let Tn := Tf (4 * T.L ^ 4) T.κ T.chainParams.lam
  obtain ⟨hTn0, hTO'⟩ := hTf (4 * T.L ^ 4) _ _ hκ hlam; change 0 ≤ Tn at hTn0
  have hS₂b := bonds (T.κ / 64) le_rfl Y; have hC0 : 0 ≤ C := hc0.trans hcs
  obtain ⟨cH, hcHd⟩ : ∃ cH, cH = sizeConstantSum Cc 3 := ⟨_, rfl⟩
  obtain ⟨cA, hcAd⟩ : ∃ cA, cA = sizeConstantSum Cq 3 := ⟨_, rfl⟩
  have hcH0 : 0 ≤ cH := by rw [hcHd]; exact zero_le_one.trans (ResponseInTheExpansion.SecondOrderSlotMean.one_le_sizeConstantSum hCc0 3)
  have hcA0 : 0 ≤ cA := by rw [hcAd]; exact zero_le_one.trans (ResponseInTheExpansion.SecondOrderSlotMean.one_le_sizeConstantSum hCq 3)
  have hxis : x ^ (-(1 / 2 : ℝ)) * Real.sqrt x = 1 := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; norm_num
  obtain ⟨e₅, he₅⟩ : ∃ e₅, e₅ = Real.exp (-(T.κ / 2 ^ 5 * (bondSpan Y c₃ : ℝ))) := ⟨_, rfl⟩
  have he₅0 : 0 < e₅ := by rw [he₅]; exact Real.exp_pos _
  obtain ⟨Kcov, hKcov⟩ : ∃ Kcov, Kcov = Tn * cA * cH * T.energyRatio * (cH * C ^ 2 * W) * α := ⟨_, rfl⟩
  -- Apply the field covariance bound separately in each derivative order.
  have per : ∀ y ∈ sitesOfCells (finiteCells F) F.depth,
      |ballCovariance (cutoffFactor T.ballRadius T.p)
          (familyLawExponent s T.a T.chainParams.ρA x (frameRadius x) φ V) A
        (fun η => bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y η) V c₃ X)| ≤
      4 * Kcov * (e₅ * Real.exp (-(T.κ / 64 * (cellSupDist (enclosingCell y) Y : ℝ)))) := fun y _ => by
    rw [ballCovariance_eq_of_ballDensity_eq hdens]
    refine ballCovariance_le_of_average
      (f := fun π η => (∑ b, fieldDerivative b (Z π b V) (Hs y π) η) + Rs y π η) (decomp y) (fun π => ?_)
    rw [mul_assoc (4 : ℝ)]
    refine leibnizCovariance (G := fun ζ => interpolatedExpansion s T.a T.chainParams.ρA
      (frameRadius x) φ y ζ) (Z := Z π) (V := V) (c := ![c₃ (π 1), c₃ (π 2)]) (ClusterExpansionOfAStep.areUnitVectors_pair (hX (π 1)) (hX (π 2))) ?_
    intro k j cs ds Xs Ys hk hj hXs hYs cover
    have dH (η : StepVariable (finiteCells F)) (hη : ∀ b, ‖η b‖ ≤ T.ballRadius) :
        ContDiffAt ℝ 1 (fun ζ => bondDeriv (interpolatedExpansion s T.a T.chainParams.ρA (frameRadius x) φ y ζ)
          V cs Xs) η :=
      SmoothSlices.contDiffAt_iteratedFDeriv_slice (P := Fin k → ℝ) _ k 1 (fun i => Pi.single i 1) η
        ((rφ y k cs Xs η hη).of_le (by exact_mod_cast (show 1 + k ≤ 3 by omega)))
    have hs := hscore π ds Ys hj hYs
    have dA : ∀ η : StepVariable (finiteCells F), (∀ b, ‖η b‖ ≤ T.ballRadius) → ContDiffAt ℝ 1 A η :=
      fun η hη => (hloc.smooth η hη).of_le (by norm_num)
    obtain ⟨r1, r2, r3⟩ := hTO' F ((FrameChordBond F)) (fun b => enclosingCell b.1.1)
      T.ballRadius x T.p Ψ K hρ hx0 hcut' (by rw [← hFL]; exact hBd F hLodd hs2) hconvex A
      _ (z π ds Ys) Y (enclosingCell y) Cq Cc α
      (C * T.energyRatio * x ^ (-(1 / 2 : ℝ)) * Real.exp (-(2 ^ 4 * T.κ * (bondSpan (enclosingCell y) cs : ℝ))))
      (C * Real.sqrt x)
      (fun b => Real.exp (-(2 ^ 6 * T.κ * bondListDistance (enclosingCell b.1.1) (Fin.cons (c₃ (π 0)) ds))))
      (by positivity) (fun b => (Real.exp_pos _).le)
      ⟨fun η hη => (dA η fun b => (hη b).le).contDiffWithinAt,
        ResponseInTheExpansion.hasLocalSize_congr_density hdens hloc.hasLocalSize, hα.le, hCq⟩
      ⟨fun η hη => (dH η fun b => (hη b).le).contDiffWithinAt, hobs y cs Xs hk hXs, by positivity, hCc0⟩
      (fun b => ⟨(hs b).2.2.1, (hs b).2.2.2, by positivity, hCc0⟩)
      (fun b => (hs b).2.1) (fun b => (hs b).1) dA dH
    refine ⟨r1, r2, r3.trans ?_⟩
    have tA := weightedSums_le (Y := Y) (Z := enclosingCell y) (c₃ := c₃) π cover hκ hS₂b; rw [← he₅] at tA
    rw [← hcAd, ← hcHd, hKcov]; exact siteTerm_le hTn0 hcA0 hcH0 hC0 hα hE₃0 hxis tA
  have hKcov0 : 0 ≤ 4 * Kcov := by rw [hKcov]; positivity
  have hsum := (sums (T.κ / 64) le_rfl).2.2 hSi F hFL hs2 Y
  refine (Finset.sum_le_sum per).trans ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum he₅0.le) hKcov0).trans ?_
  have ecA : (1 + ∑ q ∈ Finset.range 7, Cq q) = cA := by rw [hcAd]; rfl
  have hbudget : 4 * Tn * cH * (cH * C ^ 2 * W) * W ≤ T.Cs := by rwa [hcHd]
  rw [ecA, ← he₅, hKcov]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget hcA0) hE₃0) hα.le) he₅0.le)
  ring
end Interpolation
end YangMills.Construction
