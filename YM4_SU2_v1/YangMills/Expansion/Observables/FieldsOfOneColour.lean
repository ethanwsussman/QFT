import YangMills.Expansion.Bounds.LeastChartEnergyIsSmoothProof
import YangMills.Expansion.Observables.LocalChainAboveALevel
noncomputable section
open scoped Quaternion Classical
namespace YangMills.Construction.ResponseInTheExpansion.SingleColourFields
open BlockAverages WeightedResponses TorusFields TorusLumps StepCosts TopLevelSites LatticePaths
def colourRotation (s : ℝ) : UnitQuaternion := expUnit (s • unitGenerator)
def colourPlane (C S : ℝ) : ℍ[ℝ] := (C : ℍ[ℝ]) + S • (unitGenerator : ℍ[ℝ])
@[simp] theorem colourPlane_re (C S : ℝ) : (colourPlane C S).re = C := by change C + S * 0 = C; simp
@[simp] theorem colourPlane_imI (C S : ℝ) : (colourPlane C S).imI = S := by change 0 + S * 1 = S; simp
@[simp] theorem colourPlane_imJ (C S : ℝ) : (colourPlane C S).imJ = 0 := by change 0 + S * 0 = 0; simp
@[simp] theorem colourPlane_imK (C S : ℝ) : (colourPlane C S).imK = 0 := by change 0 + S * 0 = 0; simp
theorem norm_unitGenerator : ‖(unitGenerator : ℍ[ℝ])‖ = 1 := CriticalChainFirstOrder.norm_imaginaryUnitI
theorem coe_colourRotation (s : ℝ) : ((colourRotation s : UnitQuaternion) : ℍ[ℝ]) = colourPlane
    (Real.cos s) (Real.sin s) := ColdStepAtMirrorFrames.coe_expUnit_smul (X := unitGenerator) norm_unitGenerator s
theorem colourRotation_add (s t : ℝ) : colourRotation (s + t) = colourRotation s * colourRotation t :=
  expUnit_line_add unitGenerator s t
theorem colourRotation_zero : colourRotation 0 = 1 := by rw [colourRotation, zero_smul, expUnit_at_zero]
theorem colourRotation_inv (s : ℝ) : (colourRotation s)⁻¹ = colourRotation (-s) :=
  inv_eq_of_mul_eq_one_right (by rw [← colourRotation_add, add_neg_cancel, colourRotation_zero])
section SecondVariations
open ColdStepAtMirrorFrames Filter SecondOrder
variable {n : ℕ}
def singleColourField (σ : TorusBond n → ℝ) : TorusField n := fun x i => colourRotation (σ (x, i))
theorem singleColourField_zero : singleColourField (0 : TorusBond n → ℝ) = trivialField n := by
  funext x i; simp [singleColourField, trivialField, colourRotation_zero]
theorem holonomy_singleColourField (σ : TorusBond n → ℝ) (x : TorusSite n) (i j : Fin 4) :
    TorusFields.holonomy (singleColourField σ) x i j = colourRotation (WeightedResponses.curl σ (x, i, j)) := by
  simp only [TorusFields.holonomy, singleColourField, WeightedResponses.curl]
  rw [colourRotation_inv, colourRotation_inv, ← colourRotation_add, ← colourRotation_add, ← colourRotation_add]
  congr 1
theorem plaquetteEnergy_singleColourField (σ : TorusBond n → ℝ) (x : TorusSite n) (i j : Fin 4) :
    TorusFields.plaquetteEnergy (singleColourField σ) x i j = 1 - Real.cos (WeightedResponses.curl σ (x, i, j)) := by
  rw [TorusFields.plaquetteEnergy, holonomy_singleColourField, coe_colourRotation, colourPlane_re]
theorem mixedDeriv_eq_singleColourHessian [NeZero n] (G : TorusField n → ℝ)
    (hC : ContDiffAt ℝ 2 (fun σ : TorusBond n → ℝ => G (singleColourField σ)) 0) (b b' : TorusBond n) :
    TorusFields.mixedDeriv G (trivialField n) ![b, b'] ![unitGenerator, unitGenerator] = fderiv ℝ (fderiv ℝ fun σ : TorusBond n → ℝ => G (singleColourField σ)) 0
      (Pi.single b 1) (Pi.single b' 1) := by
  let ι : (Fin 2 → ℝ) →L[ℝ] (TorusBond n → ℝ) := (ContinuousLinearMap.proj 0).smulRight (Pi.single b 1) +
      (ContinuousLinearMap.proj 1).smulRight (Pi.single b' 1)
  have hfun : (fun σ : Fin 2 → ℝ => G (perturb ![b, b'] ![unitGenerator, unitGenerator] σ (trivialField n))) =
      fun σ => G (singleColourField (ι σ)) := funext fun σ => by
    refine congrArg G ?_; funext x i
    show BlockAverages.expUnit _ * 1 = BlockAverages.expUnit _; rw [mul_one]; congr 1
    by_cases hb : b = (x, i) <;> by_cases hb' : b' = (x, i) <;>
      simp [Fin.sum_univ_two, ι, hb, hb', eq_comm, add_smul]
  unfold TorusFields.mixedDeriv; rw [hfun, iteratedFDeriv_two_apply]
  simpa [hessianAtZero, ι] using (hessianAtZero_comp_clm hC ι (Pi.single 0 1) (Pi.single 1 1))
theorem maxwellForm_singleColour_hessian [NeZero n] {a : ℝ} {L u : ℕ} (hC : ContDiffAt ℝ 2
    (fun σ : TorusBond n → ℝ => actionAtLevel a L u Finset.univ (singleColourField σ)) 0) (A A' : TorusBond n → ℝ) :
    maxwellForm a L u A A' = hessianAtZero (fun σ => actionAtLevel a L u Finset.univ (singleColourField σ)) A A' := by
  unfold hessianAtZero; rw [← MomentMethod.sum_basis_bilinear]
  simp only [maxwellForm, maxwellKernel, mixedDeriv_eq_singleColourHessian _ hC]
section Weighted
variable {m : ℕ} [NeZero m]
def weightedCosineAction (w : TorusPlaquette m → ℝ) (θ : TorusBond m → ℝ) : ℝ :=
  ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite m)), w p * (1 - Real.cos (curl θ p))
theorem contDiff_weightedCosineAction (w : TorusPlaquette m → ℝ) : ContDiff ℝ 2 (weightedCosineAction w) := by
  unfold weightedCosineAction
  exact ContDiff.sum fun p _ => contDiff_const.mul
    (contDiff_const.sub (Real.contDiff_cos.comp (curlAtLinear p).toContinuousLinearMap.contDiff))
private theorem weightedCosineAction_deriv (w : TorusPlaquette m → ℝ) : fderiv ℝ (weightedCosineAction w) = fun θ =>
    ∑ p ∈ plaquettesIn Finset.univ, w p • (Real.sin (curl θ p) • (curlAtLinear p).toContinuousLinearMap) := by
  refine funext fun θ => (HasFDerivAt.fun_sum fun p _ => ?_).fderiv
  have h := ((curlAtLinear p).toContinuousLinearMap.hasFDerivAt (x := θ)).cos.const_sub 1
  exact (h.const_mul (w p)).congr_fderiv (by ext; simp [curlAtLinear])
theorem fderiv_weightedCosineAction (w : TorusPlaquette m → ℝ) : fderiv ℝ (weightedCosineAction w) 0 = 0 := by
  rw [weightedCosineAction_deriv]; simp [curl]
theorem hessianAtZero_weightedCosineAction (w : TorusPlaquette m → ℝ) (A A' : TorusBond m → ℝ) :
    hessianAtZero (weightedCosineAction w) A A' = ∑ p ∈ plaquettesIn Finset.univ, w p * curl A p * curl A' p := by
  let C (p : TorusPlaquette m) := (curlAtLinear p).toContinuousLinearMap
  have h : HasFDerivAt (fun θ => ∑ p ∈ plaquettesIn Finset.univ, w p • (Real.sin (curl θ p) • C p))
      (∑ p ∈ plaquettesIn Finset.univ, w p • ((Real.cos (C p 0) • C p).smulRight (C p))) 0 :=
    HasFDerivAt.fun_sum fun p _ => (((C p).hasFDerivAt (x := 0)).sin.smul_const (C p)).const_smul (w p)
  have hc (p) (X) : C p X = curl X p := rfl
  unfold hessianAtZero; erw [weightedCosineAction_deriv, h.fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, map_zero,
    Real.cos_zero, one_smul, smul_eq_mul, mul_assoc]
  simp only [hc]
theorem bareColourAction_eq (a : ℝ) (L : ℕ) :
    (fun θ : TorusBond m → ℝ => actionAtLevel a L 0 Finset.univ (singleColourField θ)) =
      weightedCosineAction (fun _ => 1) := funext fun θ => by
  show TorusFields.wilsonAction Finset.univ _ = _; unfold TorusFields.wilsonAction weightedCosineAction
  refine Finset.sum_congr rfl fun p _ => ?_; rw [plaquetteEnergy_singleColourField, one_mul]
end Weighted
theorem singleColourField_eq_perturb {k : ℕ} (e : Fin k ≃ TorusBond n) (θ : TorusBond n → ℝ) :
    singleColourField θ = perturb e (fun _ => unitGenerator) (θ ∘ e) (trivialField n) := by
  funext x i; show BlockAverages.expUnit _ = BlockAverages.expUnit _ * 1
  rw [mul_one]; congr 1; simp [← Equiv.eq_symm_apply]
theorem contDiffAt_singleColourField [NeZero n] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : TorusField n → E)
    (h : ∀ (k : ℕ) (c : Fin k → TorusBond n) (X : Fin k → imaginaryQuaternions),
      ContDiffAt ℝ 2 (fun σ => G (perturb c X σ (trivialField n))) 0) :
    ContDiffAt ℝ 2 (fun σ : TorusBond n → ℝ => G (singleColourField σ)) 0 := by
  let e : Fin (Fintype.card (TorusBond n)) ≃ TorusBond n := (Fintype.equivFin (TorusBond n)).symm
  let P : (TorusBond n → ℝ) →L[ℝ] (Fin (Fintype.card (TorusBond n)) → ℝ) :=
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (e l)
  have hA : ContDiffAt ℝ 2
      (fun σ' => G (perturb e (fun _ => unitGenerator) σ' (trivialField n))) (P 0) := by
    rw [map_zero]; exact h _ e (fun _ => unitGenerator)
  refine (hA.comp (0 : TorusBond n → ℝ) P.contDiff.contDiffAt).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun θ => congrArg G (singleColourField_eq_perturb e θ)
theorem contDiffAt_read_singleColourField [NeZero n] {Eo : Type} [NormedAddCommGroup Eo] [NormedSpace ℝ Eo]
    [CompleteSpace Eo] {F : BlockFrame} (hm : ∀ k, F.period F.top k = n) (Gf : F.GaugeField F.top → Eo)
    (h : IsBondAnalyticAt Gf (flatField F F.top)) :
    ContDiffAt ℝ 2 (fun σ : TorusBond n → ℝ => Gf (readAtLevel F F.top (singleColourField σ))) 0 := by
  letI (i : Fin 4) : NeZero (F.period F.top i) := ⟨by rw [hm i]; exact NeZero.ne n⟩
  apply contDiffAt_singleColourField (fun V => Gf (readAtLevel F F.top V)); intro k c X
  simp_rw [TorusChain.readAtLevel_perturb hm]; exact (h k _ X).contDiffAt
end SecondVariations
open TorusContours (contourIndex contourWord plainContourAverage)
open TorusPaths (wordAverage wordHolonomy alignmentDefect)
private theorem wordHolonomy_singleColourField {m : ℕ} (A : TorusBond m → ℝ) (w : TorusPaths.BondWord m) :
    wordHolonomy (singleColourField A) w = colourRotation (MomentLaw.sumAlongWord A w) := by
  induction w with
  | nil => simp [wordHolonomy, MomentLaw.sumAlongWord, colourRotation_zero]
  | cons e r ih =>
    rcases e with ⟨⟨x, i⟩, b⟩; rw [wordHolonomy, ih]
    cases b <;> simp [MomentLaw.sumAlongWord, TorusPaths.orientedValue, singleColourField,
      colourRotation_inv, colourRotation_add]

def trigMean (L : ℕ) {n : ℕ} (g : ℝ → ℝ) (θ : TorusBond (n * L) → ℝ) (c : TorusBond n) : ℝ :=
  ∑ k ∈ contourIndex L, TorusContours.contourWeight L * g (MomentLaw.sumAlongWord θ (contourWord L c.1 c.2 k))
theorem sum_contourWeight {L : ℕ} (hL : Odd L) : ∑ _k ∈ contourIndex L, TorusContours.contourWeight L = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, TorusContours.contourWeight_mul_card hL]
theorem sum_colourPlane {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ k ∈ s, colourPlane (f k) (g k) = colourPlane (∑ k ∈ s, f k) (∑ k ∈ s, g k) := by
  unfold colourPlane; rw [Finset.sum_add_distrib, Finset.sum_smul]
  exact congrArg (fun x : ℍ[ℝ] => x + ∑ k ∈ s, g k • (unitGenerator : ℍ[ℝ])) (map_sum (algebraMap ℝ ℍ[ℝ]) f s).symm
theorem norm_colourPlane (C S : ℝ) : ‖colourPlane C S‖ = Real.sqrt (C ^ 2 + S ^ 2) := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']; simp
theorem blockFitAt_singleColourField {L n : ℕ} [NeZero n] [NeZero L] (θ : TorusBond (n * L) → ℝ)
    (B : TorusBond n → ℝ) (c : TorusBond n) : ClusterExpansionOfAStep.blockFitAt L (singleColourField θ)
    (singleColourField B) c = Real.sqrt (trigMean L Real.cos θ c ^ 2 + trigMean L Real.sin θ c ^ 2) -
    (trigMean L Real.cos θ c * Real.cos (B c) + trigMean L Real.sin θ c * Real.sin (B c)) := by
  haveI : NeZero (n * (stepBlockFrame L n).blockSide) := inferInstanceAs (NeZero (n * L))
  have h : plainContourAverage L c.1 c.2 (singleColourField θ) =
      colourPlane (trigMean L Real.cos θ c) (trigMean L Real.sin θ c) := by
    simp only [plainContourAverage, wordAverage, wordHolonomy_singleColourField, coe_colourRotation]
    rw [sum_colourPlane]; unfold trigMean; rw [← Finset.mul_sum, ← Finset.mul_sum]
    apply Quaternion.ext <;> simp
  refine (TorusContours.blockFit_readAtLevel (F := stepBlockFrame L n) (n := n) (fun _ => rfl)
    (singleColourField θ) (singleColourField B) c.1 c.2).trans ?_
  change alignmentDefect (singleColourField B c.1 c.2) (plainContourAverage L c.1 c.2 (singleColourField θ)) = _
  rw [alignmentDefect, h, norm_colourPlane, singleColourField, colourRotation_inv, coe_colourRotation]; simp
alias blockFit_nonneg := _root_.YangMills.Construction.BlockAverages.MinimalChain.blockFit_nonneg
end YangMills.Construction.ResponseInTheExpansion.SingleColourFields

namespace YangMills.Construction.MomentLaw.RecursionLemmas
open BlockAverages WeightedResponses TorusFields TorusLumps StepCosts ResponseInTheExpansion ResponseInTheExpansion.SingleColourFields
variable {m : ℕ}
def alongAngles {E : Type} (G : TorusField m → E) (θ : TorusBond m → ℝ) : E := G (singleColourField θ)
theorem mixedDeriv_single_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NeZero m]
    {G : TorusField m → E} (hC : DifferentiableAt ℝ (alongAngles G) 0) (b : TorusBond m) :
    mixedDeriv G (trivialField m) ![b] ![unitGenerator] = fderiv ℝ (alongAngles G) 0 (Pi.single b 1) := by
  set ι : (Fin 1 → ℝ) →L[ℝ] (TorusBond m → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (Pi.single b 1) with hι
  have hm (σ : Fin 1 → ℝ) : perturb ![b] ![unitGenerator] σ (trivialField m) = singleColourField (ι σ) := by
    funext x i
    show expUnit (∑ l, if ![b] l = (x, i) then σ l • ![unitGenerator] l else 0) * 1 =
      expUnit (ι σ (x, i) • unitGenerator)
    rw [mul_one, Fin.sum_univ_one]; congr 1
    by_cases h1 : b = (x, i) <;> simp [hι, h1, eq_comm]
  unfold mixedDeriv; simp_rw [hm]; change iteratedFDeriv ℝ 1 (alongAngles G ∘ ι) 0 _ = _
  have hd : DifferentiableAt ℝ (alongAngles G) (ι 0) := by rwa [map_zero]
  rw [iteratedFDeriv_one_apply, fderiv_comp 0 hd ι.differentiableAt, map_zero,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  simp [hι]
end YangMills.Construction.MomentLaw.RecursionLemmas
end
