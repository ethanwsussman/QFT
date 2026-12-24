import YangMills.Expansion.Correlations.PointOfTheLaw
import YangMills.Expansion.Bounds.MixturesOfTwoLevels
import YangMills.Response.Observables.SecondDerivativesAtZero
import YangMills.Response.Contours.EnergyNearAClassProof
noncomputable section
open MeasureTheory
namespace YangMills.Construction.MomentLaw
open TorusFields TorusPaths TorusContours TorusLumps StepSettings StepCosts WeightedResponses BlockAverages
section Forms
variable {n : ℕ}
abbrev ColourForm (n : ℕ) : Type := Fin 3 → TorusBond n → ℝ
abbrev BondBilinear (n : ℕ) : Type := TorusBond n → TorusBond n → ℝ
variable [NeZero n]
def bilinearEval (q : BondBilinear n) (A A' : TorusBond n → ℝ) : ℝ :=
  ∑ b : TorusBond n, ∑ b' : TorusBond n, A b * q b b' * A' b'
def colourEval (q : BondBilinear n) (X X' : ColourForm n) : ℝ := ∑ e : Fin 3, bilinearEval q (X e) (X' e)
theorem bilinearEval_sum {ι : Type} (s : Finset ι) (q : ι → BondBilinear n) (A A' : TorusBond n → ℝ) :
    bilinearEval (n := n) (fun b b' => ∑ y ∈ s, q y b b') A A' = ∑ y ∈ s, bilinearEval (q y) A A' := by
  simp only [bilinearEval, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
theorem colourEval_sum {ι : Type} (s : Finset ι) (q : ι → BondBilinear n) (X Y : ColourForm n) :
    colourEval (fun b b' => ∑ y ∈ s, q y b b') X Y = ∑ y ∈ s, colourEval (q y) X Y := by
  simp only [colourEval, bilinearEval_sum]; exact Finset.sum_comm
theorem colourEval_add_left (q : BondBilinear n) (X X' Y : ColourForm n) :
    colourEval q (X + X') Y = colourEval q X Y + colourEval q X' Y := by
  simp only [colourEval, bilinearEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem colourEval_add_right (q : BondBilinear n) (X Y Y' : ColourForm n) :
    colourEval q X (Y + Y') = colourEval q X Y + colourEval q X Y' := by
  simp only [colourEval, bilinearEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem colourEval_smul_left (q : BondBilinear n) (r : ℝ) (X Y : ColourForm n) :
    colourEval q (r • X) Y = r * colourEval q X Y := by
  simp only [colourEval, bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem colourEval_smul_right (q : BondBilinear n) (r : ℝ) (X Y : ColourForm n) :
    colourEval q X (r • Y) = r * colourEval q X Y := by
  simp only [colourEval, bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc]
theorem colourEval_scale (q : BondBilinear n) (c : ℝ) (X : ColourForm n) :
    colourEval q (c • X) (c • X) = c * c * colourEval q X X := by
  rw [colourEval_smul_left, colourEval_smul_right, mul_assoc]
theorem colourEval_measurable (q : BondBilinear n) {Ω : Type} [MeasurableSpace Ω] {X X' : Ω → ColourForm n}
    (hX : Measurable X) (hX' : Measurable X') : Measurable (fun w => colourEval q (X w) (X' w)) := by
  unfold colourEval bilinearEval; fun_prop
def curlNorm (X : ColourForm n) (p : TorusPlaquette n) : ℝ := Real.sqrt (∑ e : Fin 3, curl (X e) p ^ 2)
theorem curlNorm_sq (X : ColourForm n) (p : TorusPlaquette n) : curlNorm X p ^ 2 = ∑ e, curl (X e) p ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
def latticeGradient (φ : TorusSite n → ℝ) : TorusBond n → ℝ := fun b => φ (b.1 + TorusFields.unitStep n b.2) - φ b.1
def constantOneForm (v : Fin 4 → ℝ) : TorusBond n → ℝ := fun b => v b.2
def AnnihilatesGradients (q : BondBilinear n) : Prop := ∀ (φ : TorusSite n → ℝ) (A : TorusBond n → ℝ),
    bilinearEval q (latticeGradient φ) A = 0 ∧ bilinearEval q A (latticeGradient φ) = 0
def AnnihilatesClosedForms (q : BondBilinear n) : Prop :=
  ∀ A : TorusBond n → ℝ, (∀ p, curl A p = 0) → ∀ A' : TorusBond n → ℝ, bilinearEval q A A' = 0 ∧ bilinearEval q A' A = 0
def hessianAtIdentity (G : TorusField n → ℝ) : BondBilinear n := fun b b' =>
  mixedDeriv G (trivialField n) ![b, b'] ![unitGenerator, unitGenerator]
def HasZeroColourDerivative (G : TorusField n → ℝ) : Prop :=
  ∀ b : TorusBond n, mixedDeriv G (trivialField n) ![b] ![unitGenerator] = 0
def HasQuadraticFormAtIdentity (ψ : TorusField n → ℝ) : Prop := (∀ (b : Fin 1 → TorusBond n) X, mixedDeriv ψ
    (trivialField n) b X = 0) ∧ (∀ b b', hessianAtIdentity ψ b b' = hessianAtIdentity ψ b' b) ∧ AnnihilatesGradients
    (hessianAtIdentity ψ) ∧ ∀ (b b' : TorusBond n) (X X' : imaginaryQuaternions), mixedDeriv ψ (trivialField n) ![b,
    b'] ![X, X'] = (∑ e : Fin 3, imaginaryComponent e X * imaginaryComponent e X') * hessianAtIdentity ψ b b'
def tripleDiam (y : TorusSite n) (b b' : TorusBond n) : ℕ := supportDiam y ![b, b']
def IsDecayingAbout (ℓ : StepParameters) (sz : ℝ) (y : TorusSite n) (q : BondBilinear n) : Prop :=
  ∀ b b' : TorusBond n, |q b b'| ≤ sz / ℓ.weight (tripleDiam y b b')
end Forms
section Carried
variable (a ρA : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n]
def pullbackForm (q : BondBilinear (n * L)) : BondBilinear n := fun c c' =>
  ∑ b : TorusBond (n * L), ∑ b' : TorusBond (n * L),
    responseKernel a ρA L u b c * q b b' * responseKernel a ρA L u b' c'
theorem bilinearEval_pullback (q : BondBilinear (n * L)) (A A' : TorusBond n → ℝ) : bilinearEval
    (pullbackForm a ρA L u q) A A' = bilinearEval q (responseMap a ρA L u A) (responseMap a ρA L u A') := by
  simp only [bilinearEval, pullbackForm, responseMap, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_comm]; simp only [mul_comm, mul_left_comm, mul_assoc]
def pushColours (X : ColourForm n) : ColourForm (n * L) := fun e => responseMap a ρA L u (X e)
def pushColoursLinear : ColourForm n →ₗ[ℝ] ColourForm (n * L) where
  toFun := pushColours a ρA L u
  map_add' X Y := funext fun e => (responseMapLinear a ρA L u n).map_add (X e) (Y e)
  map_smul' c X := funext fun e => (responseMapLinear a ρA L u n).map_smul c (X e)
theorem pushColours_smul (c : ℝ) (X : ColourForm n) : pushColours a ρA L u (c • X) = c • pushColours a ρA L u X :=
  (pushColoursLinear (n := n) a ρA L u).map_smul c X
end Carried
section Contours
variable (L : ℕ) {n : ℕ} [NeZero n]
def contourAverage (A : TorusBond (n * L) → ℝ) (c : TorusBond n) : ℝ :=
  contourWeight L * ∑ e ∈ contourIndex L, sumAlongWord A (contourWord L c.1 c.2 e)
variable {L}
theorem contourAverage_add (A B : TorusFields.TorusBond (n * L) → ℝ) (c : TorusFields.TorusBond n) :
    contourAverage L (A + B) c = contourAverage L A c + contourAverage L B c := by
  unfold contourAverage
  rw [← mul_add, ← Finset.sum_add_distrib]; simp only [sumAlongWord_add]
alias SharedEstimates.contourAverage_add := contourAverage_add
theorem contourAverage_smul (r : ℝ) (A : TorusFields.TorusBond (n * L) → ℝ) (c : TorusFields.TorusBond n) :
    contourAverage L (r • A) c = r * contourAverage L A c := by
  simp only [contourAverage, sumAlongWord_smul, ← Finset.mul_sum]; ring
def contourLin (c : TorusBond n) : (TorusBond (n * L) → ℝ) →ₗ[ℝ] ℝ where
  toFun A := contourAverage L A c
  map_add' A B := contourAverage_add A B c
  map_smul' t A := contourAverage_smul t A c
end Contours
section Classical
variable {ℓ : StepParameters} (T : StageTower ℓ) (A : ∀ t, ResponseSetup (T.stage t).toStepSetup)
def shareHessian (a : ℝ) (L u : ℕ) {n : ℕ} [NeZero n] (y : TorusSite n) : BondBilinear n :=
  hessianAtIdentity (levelShare a L u Finset.univ y)
def remainderHessian {R : StepSetup} (Z : ResponseSetup R) (n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight
    (fineSide R.params.side R.depth n)) : BondBilinear n := hessianAtIdentity (responseRemainder Z.cold n y h)
def responseHessian {R : StepSetup} (Z : ResponseSetup R) (n : ℕ) [NeZero n] (y : TorusSite n) (h : PlaquetteWeight
    (fineSide R.params.side R.depth n)) : BondBilinear n := hessianAtIdentity fun W => Z.cold n y W h
def classicalRemainder : (t n : ℕ) → [NeZero n] →
    PlaquetteWeight (fineSide ℓ.side (T.stage t).depth n) → TorusSite n → BondBilinear n
  | 0, n, _, h, y => remainderHessian (A 0) n y h
  | t + 1, n, _, h, Y => fun c c' => ∑ y ∈ TorusLumps.sitesInBlocks ℓ.side {Y},
      pullbackForm ℓ.coupling (T.stage t).anchorRadius ℓ.side (T.stage t).depth (n := n) (fun b b' =>
        (blockMean ℓ.side (T.stage t).depth (n * ℓ.side) y h - blockMean ℓ.side ((T.stage t).depth + 1) n Y h) *
            shareHessian ℓ.coupling ℓ.side (T.stage t).depth y b b' +
          classicalRemainder t (n * ℓ.side) h y b b') c c'
def classicalQuadratic (t n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side (T.stage t).depth n))
    (y : TorusSite n) : BondBilinear n := fun b b' => blockMean ℓ.side (T.stage t).depth n y h *
    shareHessian ℓ.coupling ℓ.side (T.stage t).depth y b b' + classicalRemainder T A t n h y b b'
end Classical
namespace MomentPoint
variable {Λ : MomentParameters} (S : MomentPoint Λ)
def supportForm (u n : ℕ) [NeZero n] (i : Fin Λ.k) : BondBilinear n := fun b b' =>
  ∑ y ∈ S.supportAt u n i, classicalQuadratic S.tower S.resp u n (S.weight i _) y b b'
end MomentPoint
end YangMills.Construction.MomentLaw
end
namespace YangMills.Construction.MomentLaw
open TorusFields TorusLumps TwoLevelMixtures in
def twoDecayingFormsSumStatement : Prop :=
  ∀ ℓ : TorusLumps.StepParameters, 0 < ℓ.rt → 0 < ℓ.n₁ → Odd ℓ.side → 2 ^ 21 ≤ ℓ.side →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (Y : TorusSite n) (c c' : TorusBond n) (e a a' : ℝ)
    (q : TorusSite (n * ℓ.side) → BondBilinear (n * ℓ.side)) (R R' : TorusBond (n * ℓ.side) → ℝ), 0 ≤ e → 0 ≤ a → 0 ≤ a' →
    (∀ z ∈ sitesInBlocks ℓ.side {Y}, IsDecayingAbout ℓ e z (q z)) →
    (∀ b, |R b| ≤ a * Real.exp (-(2 * ℓ.weightRate * bondSiteDist ℓ.side b c.1))) →
    (∀ b, |R' b| ≤ a' * Real.exp (-(2 * ℓ.weightRate * bondSiteDist ℓ.side b c'.1))) →
    ∑ z ∈ sitesInBlocks ℓ.side {Y}, |bilinearEval (q z) R R'| ≤ C * e * a * a' / ℓ.weight (tripleDiam Y c c')

section
open MeasureTheory ProbabilityTheory
def PullbackFormEstimate (Tb : RenormalizationStepParameters.ParameterAssignment) (z : ℝ) : Prop :=
  ∀ (u n : ℕ) [NeZero n], (Tb.stepParameters z).n₀ ≤ n → ∀ (Y : TorusFields.TorusSite n) (sz : ℝ), 0 ≤ sz →
    ∀ qs : TorusFields.TorusSite (n * (Tb.stepParameters z).side) → BondBilinear (n * (Tb.stepParameters z).side),
    (∀ y ∈ TorusLumps.sitesInBlocks (Tb.stepParameters z).side {Y},
      AnnihilatesGradients (qs y) ∧ IsDecayingAbout (Tb.stepParameters z) sz y (qs y)) →
    ∀ c c' : TorusFields.TorusBond n,
      |∑ y ∈ TorusLumps.sitesInBlocks (Tb.stepParameters z).side {Y},
          pullbackForm Tb.coupling Tb.ρA (Tb.stepParameters z).side u (qs y) c c'| ≤
      ((Tb.stepParameters z).side : ℝ) ^ ((1 : ℝ) / 2) * sz / (Tb.stepParameters z).weight (tripleDiam Y c c')
def pullbackFormBoundStatement : Prop := ResponseInTheExpansion.HoldsOnParameterFamilies PullbackFormEstimate

open TorusFields
section
open TorusLumps WeightedResponses
def RemainderStepBound {Λ : MomentParameters} (S : MomentPoint Λ) (Cb : ℝ) : Prop :=
  ∀ t, t + 1 ≤ S.data.windowLevel → ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n →
    ∀ (Y : TorusSite n) (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage (t + 1)).depth n))
      (e e' : TorusBond n),
    |remainderHessian (S.resp (t + 1)) n Y h e e' - ∑ y ∈ sitesInBlocks Λ.stepParams.side {Y},
        pullbackForm Λ.stepParams.coupling (S.tower.stage t).anchorRadius Λ.stepParams.side (S.tower.stage t).depth
          (n := n) (fun b b' =>
            (blockMean Λ.stepParams.side (S.tower.stage t).depth (n * Λ.stepParams.side) y h -
                blockMean Λ.stepParams.side ((S.tower.stage t).depth + 1) n Y h) *
              shareHessian Λ.stepParams.coupling Λ.stepParams.side (S.tower.stage t).depth y b b' +
            remainderHessian (S.resp t) (n * Λ.stepParams.side) y h b b') e e'| ≤
      Cb * S.coupling t ^ (-(1 / 2) : ℝ) * weightLipschitz Λ.stepParams.side (S.tower.stage (t + 1)).depth h /
        Λ.stepParams.weight (tripleDiam Y e e')
open ResponseInTheExpansion
def framesPullbackFormsStatement : Prop :=
  ForAllPoints fun Λ C _ _ S => ∀ t, t + 1 ≤ S.data.windowLevel → ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n →
    ∃ Z : TorusBond (n * Λ.stepParams.side) → TorusBond n → ℝ,
      (∀ g : TorusField (n * Λ.stepParams.side) → ℝ, ContDiffThreeAt g (trivialField (n * Λ.stepParams.side)) →
        HasZeroColourDerivative g → ∀ c c' : TorusBond n,
        hessianAtIdentity (fun V : TorusField n => g (coldFieldAboveFrames (S.tower.stage t).toStepSetup V 0)) c c' =
          ∑ b : TorusBond (n * Λ.stepParams.side), ∑ b' : TorusBond (n * Λ.stepParams.side),
            Z b c * hessianAtIdentity g b b' * Z b' c') ∧
      ∀ (Y : TorusSite n) (e : ℝ), 0 ≤ e →
      ∀ q : TorusSite (n * Λ.stepParams.side) → BondBilinear (n * Λ.stepParams.side),
      (∀ y ∈ sitesInBlocks Λ.stepParams.side {Y}, IsDecayingAbout Λ.stepParams e y (q y)) → ∀ c c' : TorusBond n,
      |∑ y ∈ sitesInBlocks Λ.stepParams.side {Y}, bilinearEval (q y) (fun b => Z b c) (fun b => Z b c') -
          ∑ y ∈ sitesInBlocks Λ.stepParams.side {Y},
            pullbackForm Λ.stepParams.coupling (S.tower.stage t).anchorRadius Λ.stepParams.side
              (S.tower.stage t).depth (n := n) (q y) c c'| ≤
        C 0 * S.coupling t ^ (-(1 / 2) : ℝ) * e / Λ.stepParams.weight (tripleDiam Y c c')

open BlockAverages
def classicalFormsApproxStatement : Prop :=
  ForAllPoints fun Λ C _ _ S => ∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n →
    ∀ (y : TorusSite n) (h : PlaquetteWeight (fineSide Λ.stepParams.side (S.tower.stage t).depth n)),
    (∀ W : TorusField n, IsCold Λ.stepParams.threshold W → ContDiffThreeAt (fun W' => (S.resp t).cold n y W' h) W ∧
      ∀ (c : Fin 3 → TorusBond n) (X : Fin 3 → imaginaryQuaternions), AreUnitVectors X →
        |mixedDeriv (fun W' => (S.resp t).cold n y W' h) W c X| ≤
          C 0 * weightNorm Λ.stepParams.side (S.tower.stage t).depth h / Λ.stepParams.weight (supportDiam y c)) ∧
    ∀ b b' : TorusBond n,
    |classicalQuadratic S.tower S.resp t n h y b b'| ≤
      C 1 * weightNorm Λ.stepParams.side (S.tower.stage t).depth h / Λ.stepParams.weight (tripleDiam y b b') ∧
    |responseHessian (S.resp t) n y h b b' - classicalQuadratic S.tower S.resp t n h y b b'| ≤
      C 2 * S.coupling t ^ (-(1 / 2) : ℝ) * weightNorm Λ.stepParams.side (S.tower.stage t).depth h /
        Λ.stepParams.weight (tripleDiam y b b')

end
open WeightedResponses TorusLumps ResponseInTheExpansion
/-- Only the energy of the summed test form is needed for descent. -/
def ClassicalQuadraticStep {Λ : MomentParameters} (S : MomentPoint Λ) : Prop :=
  ∀ l, l < S.data.windowLevel → ∀ (m : ℕ) [NeZero m], Λ.stepParams.n₀ ≤ m → ∀ (i : Fin Λ.k) (A : TorusBond m → ℝ),
      bilinearEval (S.supportForm (l + 1) m i) A A = bilinearEval (S.supportForm l (m * Λ.stepParams.side) i)
        (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A)
        (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A) +
        Λ.stepParams.coupling * ∑ c : TorusBond m, bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _) c *
          (_root_.YangMills.Construction.MomentLaw.contourAverage Λ.stepParams.side
            (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A) c - A c) ^ 2
def ClassicalQuadraticBase {Λ : MomentParameters} (S : MomentPoint Λ) : Prop := ∀ (n : ℕ) [NeZero n],
    Λ.stepParams.n₀ ≤ n → ∀ (i : Fin Λ.k) (Y : ColourForm n), (1 / 2) * colourEval (S.supportForm 0 n i) Y Y =
    (1 / 2) * ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), S.weight i n p * curlNorm Y p ^ 2
end
open BlockAverages TorusFields WeightedResponses
variable {m : ℕ} [NeZero m]
theorem bilinearEval_add_gradients {q : BondBilinear m} (hq : AnnihilatesGradients q)
    (A C : TorusFields.TorusBond m → ℝ) (φ ψ : TorusFields.TorusSite m → ℝ) :
    bilinearEval q (fun b => A b + latticeGradient φ b) (fun b => C b + latticeGradient ψ b) = bilinearEval q A C := by
  have hA := (hq ψ A).2; have hC := (hq φ C).1
  have hφψ := (hq φ (latticeGradient ψ)).1
  simp only [bilinearEval, add_mul, mul_add, Finset.sum_add_distrib] at hA hC hφψ ⊢
  simp only [hA, hC, hφψ, add_zero, zero_add]
end YangMills.Construction.MomentLaw
namespace YangMills.Construction.MomentLaw
open BlockAverages LumpContours ColdStepAtMirrorFrames
open TorusFields WeightedResponses in
def trivialHessianPosDefStatement : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤
    a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → 0 < c.ρA → ∀ (u n : ℕ) [NeZero n], 64 ≤
    n → (trivialHessian a L u n).PosDef ∧ ∀ v : ↥(chordBonds (finiteCells (torusFrame L u n))) → ℝ,
    c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v
namespace TrivialHessian
open TorusFields WeightedResponses
open scoped Classical
section Chart
variable (L u n : ℕ)
abbrev ChartLinks : Type := ↥(chordBonds (finiteCells (torusFrame L u n)))
variable {L u n}
theorem norm_unitGenerator : ‖(unitGenerator : imaginaryQuaternions)‖ = 1 := CriticalChainFirstOrder.norm_imaginaryUnitI
theorem chartedField_zero_uniform : chartedField (F := torusFrame L u n) (fun _ _ => 0) (uniformField
    (torusFrame L u n) (torusFrame L u n).top) = uniformField (torusFrame L u n) (torusFrame L u n).depth := by
  funext x i; unfold chartedField uniformField
  split_ifs <;> simp [TorusFields.expUnit_zero]
end Chart
-- Main
variable {a : ℝ} {L u n : ℕ}
theorem trivialHessian_entry {e : BondVector} (he : bondImaginaryIsometry e = unitGenerator)
    (hf : ContDiffAt ℝ 2 (chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top)) 0)
    (i j : ChartLinks L u n) : trivialHessian a L u n i j = fderiv ℝ (fderiv ℝ (chartedEnergyAt a (fun _ _ => 0)
        (uniformField (torusFrame L u n) (torusFrame L u n).top))) 0 (bondVariation i e) (bondVariation j e) := by
  let G := chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top)
  change _ = SecondOrder.hessianAtZero G (bondVariation i e) (bondVariation j e)
  rw [← SecondOrder.mixed_deriv_eq_hessianAtZero hf]
  have he' : ExponentConvexity.imaginaryCLM e = unitGenerator := he
  have heq' (s t : ℝ) : G (s • bondVariation i e + t • bondVariation j e) =
    chartedEnergy a (pairCoordinates L u n i j s t) (uniformField (torusFrame L u n) (torusFrame L u n).top) := by
    unfold G chartedEnergyAt; congr 1; funext x k
    rw [zero_add, show stepCoordinates (s • bondVariation i e + t • bondVariation j e) x k =
      stepCoordinates (s • bondVariation i e) x k + stepCoordinates (t • bondVariation j e) x k from
        (stepCoordinateMap _ x k).map_add _ _, ExponentConvexity.stepCoordinates_smul_bondVariation,
      ExponentConvexity.stepCoordinates_smul_bondVariation, he']
    simp [pairCoordinates, ite_smul]
  unfold G at heq'; simp only [heq', trivialHessian]
private theorem posDef_of_contDiff (c : ColdChainParameters) (hc : c.Admissible a L) (hρ : 0 < c.ρA) (h64 : 64 ≤ n)
    (hf : ContDiffAt ℝ 2 (chartedEnergyAt a (fun _ _ => 0)
      (uniformField (torusFrame L u n) (torusFrame L u n).top)) 0) :
    (trivialHessian a L u n).PosDef ∧ ∀ v : ChartLinks L u n → ℝ,
      c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v := by
  obtain ⟨e, he⟩ := bondImaginaryIsometry.surjective unitGenerator
  have he1 := bondImaginaryIsometry.norm_map e; rw [he, norm_unitGenerator] at he1
  have hent := trivialHessian_entry he hf
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have hlow (v : ChartLinks L u n → ℝ) : c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v := by
    let η : StepVariable (finiteCells (torusFrame L u n)) := ∑ b, v b • bondVariation b e
    have hη (b : ChartLinks L u n) : η b = v b • e := by simp [η, bondVariation, Finset.sum_apply, Pi.single_apply]
    have hquad : v ⬝ᵥ (trivialHessian a L u n).mulVec v = fderiv ℝ (fderiv ℝ (chartedEnergyAt a (fun _ _ => 0)
          (uniformField (torusFrame L u n) (torusFrame L u n).top))) 0 η η := by
      rw [Matrix.dot_mulVec_eq_sum_sum]
      simp only [η, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
      simp only [hent, mul_comm, mul_left_comm, mul_assoc]
    have hs := hc.positivity.2.2.2.1
    have hsmall : IsSmallCurvature c.σA (uniformField (torusFrame L u n) (torusFrame L u n).top) :=
      uniformField_small hs
    have hhess := (hc.estimates (torusFrame L u n) c.σA _ ⟨rfl, n, h64, fun _ => rfl⟩ hs le_rfl hsmall).hessian
    have h := hhess (fun _ _ => 0) (stepCoordinates η) (fun _ _ => rfl)
      (fun b hb => by simp [stepCoordinates, hb]) (fun b _ => by simpa using hρ.le)
      (fun p _ => by
        rw [chartedField_zero_uniform, ColdStepAtMirrorFrames.uniformField_zero_defect]
        exact hs)
    have hline (τ : ℝ) (x i) : stepCoordinates (τ • η) x i = τ • stepCoordinates η x i :=
      (stepCoordinateMap _ x i).map_smul τ η
    have hder := SecondOrder.deriv_deriv_along_line hf η
    simp only [SecondOrder.hessianAtZero, chartedEnergyAt, chartedEnergy, hline] at hder
    rw [hder, ← hquad] at h
    rw [← Finset.sum_coe_sort (chordBonds (finiteCells (torusFrame L u n)))
      (fun b => ‖stepCoordinates η b.1 b.2‖ ^ 2)] at h
    simpa only [HessianConvexity.stepCoordinates_chordBond, HessianConvexity.norm_toImaginaryCLM,
      hη, norm_smul, ← he1, mul_one, Real.norm_eq_abs, sq_abs] using h
  refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (@fun v hv => ?_), hlow⟩
  · refine Matrix.IsHermitian.ext fun b b' => ?_
    rw [star_trivial, hent, hent]; exact hsym.eq _ _
  · rw [star_trivial]
    have hpos : 0 < ∑ b, v b ^ 2 := by
      simpa only [star_trivial, dotProduct, sq] using Matrix.dotProduct_star_self_pos_iff.mpr hv
    exact (mul_pos hc.positivity.2.2.1 hpos).trans_le (hlow v)
end TrivialHessian
open TorusFields WeightedResponses
theorem trivialHessianPosDef (hK : ChartEnergyKernelBound) : trivialHessianPosDefStatement := by
  intro a L c ha hodd hL hc hρ u n _ h64; obtain ⟨Ck, _, hCk⟩ := hK a L c ha hodd hL hc
  refine TrivialHessian.posDef_of_contDiff c hc hρ h64
    ((ChartEnergyRows.contDiffAt_chartedEnergyAt (@fun k q => ?_)).of_le (by norm_num))
  refine (hCk (torusFrame L u n) (fun _ _ => 0) _ ⟨rfl, n, h64, fun _ => rfl⟩ ⟨fun b _ => ?_, fun p _ => ?_⟩ k q).1
  · simp
  · rw [TrivialHessian.chartedField_zero_uniform, ColdStepAtMirrorFrames.uniformField_zero_defect]
    exact hc.positivity.2.2.2.1
end YangMills.Construction.MomentLaw
namespace YangMills.Construction.MomentLaw
namespace PullbackBound
private theorem siteSupDist_eq_torus {F : BlockAverages.BlockFrame} {j N : ℕ} [NeZero N]
    (hp : ∀ i, F.period j i = N) (x y : F.Site j) : ColdStepAtMirrorFrames.siteSupDist x y =
      TorusFields.supDist (TorusLumps.toTorusSite N x) (TorusLumps.toTorusSite N y) := by apply ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist <;> assumption
private theorem abs_bilinearEval_le {m : ℕ} [NeZero m] {q : BondBilinear m} {sz : ℝ}
    {w : TorusFields.TorusBond m → TorusFields.TorusBond m → ℝ} (h : ∀ b b', |q b b'| ≤ sz / w b b')
    (A C : TorusFields.TorusBond m → ℝ) : |bilinearEval q A C| ≤ sz * ∑ b, ∑ b', (w b b')⁻¹ * |A b| * |C b'| := by
  unfold bilinearEval; rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_); rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_); rw [abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h b b') (abs_nonneg (A b)))
    (abs_nonneg (C b'))).trans_eq ?_
  rw [div_eq_mul_inv]; ring
private theorem mul_rpow_le_sqrt {Ca : ℝ} {L : ℕ} (hL : ⌈(max Ca 1) ^ 3⌉₊ ≤ L) :
    Ca * (L : ℝ) ^ (50 / 640 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2) := by
  set M : ℝ := max Ca 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := by linarith
  have hLM : M ^ 3 ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have hL1 : (1 : ℝ) ≤ L := by linarith [(one_le_pow₀ hM1 : (1 : ℝ) ≤ M ^ 3)]
  have hroot := Real.rpow_le_rpow (by positivity) hLM (show 0 ≤ ((3 : ℕ) : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast hM0 (by decide)] at hroot
  refine (mul_le_mul_of_nonneg_right ((le_max_left Ca 1).trans hroot) (by positivity)).trans ?_
  rw [← Real.rpow_add (by linarith : (0 : ℝ) < L)]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
end PullbackBound
attribute [local irreducible] BlockAverages.torusDecayFactor TorusLumps.StepParameters.weight in
open PullbackBound in
theorem pullbackFormBound_holds (h₁ : WeightedResponses.TwoGaugedResponseSumBound)
    (h₂ : ColdStepAtMirrorFrames.AxialResponseOfMinimizers) : pullbackFormBoundStatement := by
  intro a ha; obtain ⟨del, Ca, hdel, hCa, L₀, hS⟩ := h₁ a ha
  refine ⟨max L₀ ⌈(max Ca 1) ^ 3⌉₊, fun _ => del, 0, fun _ => hdel, ?_⟩
  intro L hodd hL T hTa hTL hD hCS _ hrt _
  subst hTa hTL; refine ⟨0, fun z _ _ _ => ?_⟩
  obtain ⟨cn, _, hTies, _⟩ := hCS; have hc : cn.Admissible T.coupling T.side := hTies.2.2.2.2.2.2.2
  have hρ : cn.ρA = T.ρA := hTies.2.2.1; have hδ : 0 < T.rt / 2 ^ 10 := by positivity [hD.rt_pos]
  have hδd : T.rt / 2 ^ 10 ≤ del / 64 := by linarith [(hrt : T.rt ≤ del)]
  intro u n _ hn₀ Y sz hsz qs hqs c₁ c₂
  have h64 : 64 ≤ n := (by decide : 64 ≤ 4096).trans (hD.n₀_ge.trans hn₀)
  let L := T.side; let δ := T.rt / 2 ^ 10
  let a := T.coupling; let ρ := T.ρA
  have hw (m : ℕ) : (T.stepParameters z).weight m = BlockAverages.torusDecayFactor L δ m := by
    unfold TorusLumps.StepParameters.weight BlockAverages.torusDecayFactor; rfl
  rw [hw]
  have hroot := mul_rpow_le_sqrt (Ca := Ca) (L := T.side) ((le_max_right _ _).trans hL)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hsz)
    (BlockAverages.torusDecayFactor_positive L δ (tripleDiam Y c₁ c₂)).le)
  classical
  let F : BlockAverages.BlockFrame := TorusFields.torusFrame L u n
  have hn : ∀ i, F.extent i = n := fun _ => rfl
  have hp (i) : F.period F.depth i = n * L := TopLevelSites.period_depth_of_extent hn i
  have hpn (i) : F.period F.top i = n := TopLevelSites.period_top_of_extent hn i
  have hs : ∀ i, 0 < F.extent i := F.extent_ge_of_constant hn (by omega)
  have hoddF : Odd F.blockSide := hD.L_odd
  let ι : TorusFields.TorusSite (n * L) → F.Site F.depth := StepCosts.torusSiteInFrame F F.depth
  have hleft (x) : TorusLumps.toTorusSite (n * L) (ι x) = x := TopLevelSites.toTorusSite_torusSiteInFrame hp x
  have hright (x : F.Site F.depth) : ι (TorusLumps.toTorusSite (n * L) x) = x :=
    TopLevelSites.torusSiteInFrame_toTorusSite hp x
  let cc : Fin 2 → TorusFields.TorusBond n := ![c₁, c₂]
  let Y' : F.Cell := StepCosts.torusSiteInFrame F F.top Y
  let c' : Fin 2 → F.Site F.top × Fin 4 := fun i => (StepCosts.torusSiteInFrame F F.top (cc i).1, (cc i).2)
  have hcub : BlockAverages.IsLargeCubicTorus F := ⟨n, h64, hn⟩
  choose Bc hflat htree using fun i =>
    h₂ T.coupling ha T.side hD.L_odd cn hc F (c' i) WeightedResponses.unitGenerator rfl hcub
      TrivialHessian.norm_unitGenerator
  rw [hρ] at htree
  let W : Fin 2 → ColdStepAtMirrorFrames.LevelForm F F.depth := fun i =>
    ColdStepAtMirrorFrames.minimizerResponse a ρ (c' i) WeightedResponses.unitGenerator
  have hW : ∀ i (b : TorusFields.TorusBond (n * L)),
      W i (ι b.1) b.2 = WeightedResponses.responseKernel a ρ L u b (cc i) := fun i b => rfl
  let φ : Fin 2 → F.Site F.depth → F.Site F.depth → ℝ := fun i y z =>
    ColdStepAtMirrorFrames.smoothCutoff (Real.sqrt L) y z * (-ColdStepAtMirrorFrames.axialPrimitive y (W i) z)
  let G : Fin 2 → TorusFields.TorusSite (n * L) → TorusFields.TorusBond (n * L) → ℝ := fun i y b =>
    WeightedResponses.responseKernel a ρ L u b (cc i) + latticeGradient (fun z => φ i (ι y) (ι z)) b
  have hadd (x : TorusFields.TorusSite (n * L)) (e : Fin 4) : ι (x + TorusFields.unitStep (n * L) e) =
    ι x + BlockAverages.unitStep F.depth e := TopLevelSites.torusSiteInFrame_step hp x e
  have hG (i) (y) (b : TorusFields.TorusBond (n * L)) :
      ColdStepAtMirrorFrames.localAxialGauge (Real.sqrt L) (ι y) (W i) (ι b.1) b.2 = G i y b := by
    show W i (ι b.1) b.2 + (φ i (ι y) (ι b.1 + BlockAverages.unitStep F.depth b.2) - φ i (ι y) (ι b.1)) = _
    rw [hW, ← hadd]; rfl
  have hdist (x z : TorusFields.TorusSite (n * L)) :
      ColdStepAtMirrorFrames.siteSupDist (ι x) (ι z) = TorusFields.supDist x z := by
    rw [siteSupDist_eq_torus hp, hleft, hleft]
  have hspanY : ColdStepAtMirrorFrames.bondSpan Y' c' = tripleDiam Y c₁ c₂ := by
    unfold ColdStepAtMirrorFrames.bondSpan tripleDiam TorusFields.supportDiam
    simp only [siteSupDist_eq_torus hpn, Y', c']
    simp only [TopLevelSites.toTorusSite_torusSiteInFrame hpn]; rfl
  have hsp (y : TorusFields.TorusSite (n * L)) (b b' : TorusFields.TorusBond (n * L)) :
      ColdStepAtMirrorFrames.bondSpan (ι y) ![(ι b.1, b.2), (ι b'.1, b'.2)] = tripleDiam y b b' := by
    have e : (![(ι b.1, b.2), (ι b'.1, b'.2)] : Fin 2 → F.Site F.depth × Fin 4) =
        fun l => (ι ((![b, b'] : Fin 2 → TorusFields.TorusBond (n * L)) l).1,
          ((![b, b'] : Fin 2 → TorusFields.TorusBond (n * L)) l).2) := funext fun l => by
      fin_cases l <;> rfl
    rw [e]; simp only [ColdStepAtMirrorFrames.bondSpan, tripleDiam, TorusFields.supportDiam, hdist]
  have hmem (x : F.Site F.depth) : x ∈ BlockAverages.sitesOfCells (ColdStepAtMirrorFrames.finiteCells F) F.depth :=
    (GaugeFixing.mem_sitesOfCells_depth hs hoddF _ x).2 (TopLevelSites.mem_finiteCells hs _)
  have : NeZero (n * F.blockSide) := inferInstanceAs (NeZero (n * L))
  have hblock (y : TorusFields.TorusSite (n * L)) :
      BlockAverages.enclosingCell (ι y) = StepCosts.torusSiteInFrame F F.top (TorusLumps.parentBlock L y) :=
    TopLevelSites.enclosingCell_torusSiteInFrame hn y
  have hSum := hS F δ Y' c' Bc W hoddF ((le_max_left _ _).trans hL) hcub hδ hδd hflat htree; rw [hspanY] at hSum
  have hsite (y) (hy : y ∈ TorusLumps.sitesInBlocks L {Y}) : |pullbackForm a ρ L u (qs y) c₁ c₂| ≤
      sz * ∑ b : TorusFields.TorusBond (n * L), ∑ b' : TorusFields.TorusBond (n * L),
        (BlockAverages.torusDecayFactor L δ (tripleDiam y b b'))⁻¹ * |G 0 y b| * |G 1 y b'| := by
    have e : pullbackForm a ρ L u (qs y) c₁ c₂ = bilinearEval (qs y) (G 0 y) (G 1 y) :=
      (bilinearEval_add_gradients (hqs y hy).1 (fun b => WeightedResponses.responseKernel a ρ L u b c₁)
        (fun b => WeightedResponses.responseKernel a ρ L u b c₂)
        (fun z => φ 0 (ι y) (ι z)) (fun z => φ 1 (ι y) (ι z))).symm
    rw [e]
    exact abs_bilinearEval_le (w := fun b b' => BlockAverages.torusDecayFactor L δ (tripleDiam y b b'))
      (fun b b' => by rw [← hw]; exact (hqs y hy).2 b b') _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hsite).trans ?_)
  rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hSum) hsz).trans_eq ?_
  · refine Finset.sum_nbij' ι (TorusLumps.toTorusSite (n * L)) ?_ ?_ (fun y _ => hleft y) (fun x _ => hright x) ?_
    · intro y hy; have hyY : TorusLumps.parentBlock L y = Y := by simpa [TorusLumps.sitesInBlocks] using hy
      exact Finset.mem_filter.2 ⟨hmem _, by rw [hblock, hyY]⟩
    · intro x hx; have hxY : BlockAverages.enclosingCell x = Y' := (Finset.mem_filter.1 hx).2
      have h2 := hblock (TorusLumps.toTorusSite (n * L) x); rw [hright, hxY] at h2
      have h3 : Y = TorusLumps.parentBlock L (TorusLumps.toTorusSite (n * L) x) := by
        simpa only [Y', TopLevelSites.toTorusSite_torusSiteInFrame hpn] using! congrArg (TorusLumps.toTorusSite n) h2
      simp [TorusLumps.sitesInBlocks, ← h3]
    · intro y _
      have transfer {f : TorusFields.TorusBond (n * L) → ℝ} {g : F.Site F.depth × Fin 4 → ℝ}
        (heq : ∀ b, f b = g (ι b.1, b.2)) : ∑ b, f b = ∑ b ∈ ColdStepAtMirrorFrames.fineBonds F, g b :=
        Finset.sum_nbij' (fun b => (ι b.1, b.2)) (fun b' => (TorusLumps.toTorusSite (n * L) b'.1, b'.2))
        (fun _ _ => Finset.mem_product.2 ⟨hmem _, Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => Prod.ext (hleft _) rfl) (fun _ _ => Prod.ext (hright _) rfl) (fun b _ => heq b)
      refine transfer fun b => transfer fun b' => ?_
      rw [← hsp y b b', ← hG 0 y b, ← hG 1 y b']; rfl
  · rw [← mul_div_assoc, mul_comm sz] <;> rfl
end YangMills.Construction.MomentLaw
