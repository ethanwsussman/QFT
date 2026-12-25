import Solution.Response.Bounds.AGapAmongFinitelyManyPointsProof  import Solution.Polymers.Contours.LabelDataOfAStep  import Solution.Polymers.Observables.CurvatureOnTheBareTorus  import Solution.Expansion.FreeEnergy.LocalHullOfAChain  import Solution.Response.Observables.CardinalityOfTorusBalls  import Solution.Expansion.Bounds.MixturesOfTwoLevels  import Solution.Response.Contours.CountsOnATorus  set_option autoImplicit false
namespace YangMills.Construction.MomentLaw  open TestFunctions LevelTestFunctions
noncomputable def supDist (x y : EuclideanFourSpace) : ℝ := ⨆ a : Fin 4, |x a - y a|
structure IsSupTestFamily {k : ℕ} (R d : ℝ) (φ : Fin k → EuclideanFourSpace → ℝ) : Prop where
  abs_le_one : ∀ i x, |φ i x| ≤ 1
  lipschitz : ∀ i x y, |φ i x - φ i y| ≤ supDist x y
  hasCompactSupport : ∀ i, HasCompactSupport (φ i)
  abs_coord_le : ∀ i, ∀ x ∈ tsupport (φ i), ∀ a, |x a| ≤ R
  le_supDist : ∀ i j, i ≠ j → ∀ x ∈ tsupport (φ i), ∀ y ∈ tsupport (φ j), d ≤ supDist x y
variable {k : ℕ}
structure _root_.YangMills.Construction.LevelTestFunctions.LevelData.SupAdmissible (P : LevelData k) (L : ℕ) (R d : ℝ) : Prop where
  isSupTestFamily : IsSupTestFamily R d P.fn
  scaleLevel_le : P.scaleLevel ≤ P.windowLevel
  support_small : 2 * R * (L : ℝ) ^ P.scaleLevel ≤ (P.period L : ℝ) / 4 * (L : ℝ) ^ P.windowLevel
  centered : P.center = 0
  radius_nonneg : 0 ≤ R
end YangMills.Construction.MomentLaw  noncomputable section  open MeasureTheory  namespace YangMills.Construction.MomentLaw  open TorusFields TorusLumps RenormalizationStepParameters WeightedResponses LevelTestFunctions TestFunctions  variable {k : ℕ}
instance (P : LevelData k) (L : ℕ) [NeZero L] : NeZero (P.period L) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))⟩
structure MomentParameters where
  table : ParameterAssignment
  floor : ℝ
  k : ℕ
  [k_ne : NeZero k]
  R : ℝ
  d : ℝ
attribute [instance] MomentParameters.k_ne
abbrev MomentParameters.stepParams (Λ : MomentParameters) : TorusLumps.StepParameters := Λ.table.stepParameters Λ.floor
/-- The scale of the supports, capped at one to control the exponential tail. -/ def MomentParameters.separationRate (Λ : MomentParameters) : ℝ := min (Λ.d / (2 * Λ.stepParams.side)) 1
/-- The Gaussian comparison only uses the test data and a separation radius. -/
structure MomentPoint (Λ : MomentParameters) where
  data : LevelData Λ.k
  supAdmissible : data.SupAdmissible Λ.stepParams.side Λ.R Λ.d
  side_le : Λ.stepParams.side * Λ.stepParams.n₀ ≤ data.period Λ.stepParams.side
  parameter : ℝ
  stop : ℕ
  stop_le : stop ≤ data.scaleLevel
  gap : ∀ u < stop, 2 ^ 10 * (clusterRange parameter : ℝ) + 9 ≤ Λ.separationRate * (Λ.stepParams.side : ℝ) ^ (data.scaleLevel - u) - 5
/-- Scalar estimates require compatible Gaussian parameters at sufficiently large side length and sufficiently small decay rate. -/ def ScalarTables (Q : ParameterAssignment → ℝ → Prop) : Prop := ∀ a : ℝ, 1 ≤ a → ∃ (L₀ : ℕ) (r : ChainParameters → ℝ), (∀ c, 0 < r c) ∧ ∀ L : ℕ, Odd L → L₀ ≤ L → ∀ T : ParameterAssignment, T.coupling = a → T.side = L → T.Admissible → (∃ c, T.Compatible c) → T.rt ≤ r T.toChainParameters → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y → Q T y
def ForAllParameters (Q : MomentParameters → Prop) : Prop := ScalarTables fun T y => ∀ k [NeZero k], 2 ≤ k → k ≤ 8 → ∀ R d : ℝ, 0 < d → Q ⟨T, y, k, R, d⟩
def ForAllPoints (Q : ∀ Λ : MomentParameters, (ℕ → ℝ) → ℝ → ℝ → MomentPoint Λ → Prop) : Prop := ForAllParameters fun Λ => ∃ (C : ℕ → ℝ) (c X₀ : ℝ), 0 < c ∧ Λ.floor ≤ X₀ ∧ ∀ S : MomentPoint Λ, Q Λ C c X₀ S
def barycentreFunction {Λ : MomentParameters} (S : MomentPoint Λ) (i : Fin Λ.k) : FreeEnergies.FinePlaquetteFunction := fun b => S.data.fn i (WithLp.toLp 2 fun a => (Λ.stepParams.side : ℝ) ^ S.data.windowLevel / (Λ.stepParams.side : ℝ) ^ S.data.scaleLevel * LevelTestFunctions.circleRep (S.data.period Λ.stepParams.side) (b a / (Λ.stepParams.side : ℝ) ^ S.data.windowLevel - S.data.center a))
namespace MomentPoint  variable {Λ : MomentParameters} (S : MomentPoint Λ)
/-- The radius used to bound the Gaussian tail is independent of the level gap. -/ def scaleCoupling : ℝ := S.parameter
def range : ℕ := clusterRange S.scaleCoupling
/-- Allow four sites for the two buffers and one for rounding the two source positions. -/ def supportGap (u : ℕ) : ℝ := Λ.separationRate * (Λ.stepParams.side : ℝ) ^ (S.data.scaleLevel - u) - 5
def separatedBelow (t : ℕ) : Prop := ∀ u < t, 2 ^ 10 * (S.range : ℝ) + 9 ≤ S.supportGap u
def lastSeparated : ℕ := S.stop
theorem lastSeparated_le_scaleLevel : S.lastSeparated ≤ S.data.scaleLevel := S.stop_le
theorem separatedBelow_lastSeparated : S.separatedBelow S.lastSeparated := S.gap
abbrev levelSide (u : ℕ) : ℕ := S.data.sideAt Λ.stepParams.side u
theorem fineSide_period {u d : ℕ} (h : u + d = S.data.windowLevel) : fineSide Λ.stepParams.side d (S.data.period Λ.stepParams.side) = S.levelSide u := by rw [fineSide_eq, levelSide, LevelData.sideAt, ← h, Nat.add_sub_cancel_left]
theorem n₀_le_period : Λ.stepParams.n₀ ≤ S.data.period Λ.stepParams.side := (Nat.le_mul_of_pos_left _ (NeZero.pos Λ.stepParams.side)).trans S.side_le
theorem period_le_levelSide (u : ℕ) : S.data.period Λ.stepParams.side ≤ S.levelSide u := Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos _) _)
theorem n₀_le_levelSide (u : ℕ) : Λ.stepParams.n₀ ≤ S.levelSide u := S.n₀_le_period.trans (S.period_le_levelSide u)
def weight (i : Fin Λ.k) (m : ℕ) : PlaquetteWeight m := S.data.testWeight Λ.stepParams.side i m
def supportAt (u n : ℕ) [NeZero n] (i : Fin Λ.k) : Finset (TorusSite n) := ResponseInTheExpansion.weightSupportSites Λ.stepParams.side u n (S.weight i (fineSide Λ.stepParams.side u n))
end MomentPoint  end YangMills.Construction.MomentLaw  end  noncomputable section  namespace YangMills.Construction.MomentLaw  open MeasureTheory Filter TorusFields WeightedResponses LevelTestFunctions ResponseInTheExpansion  namespace MomentPoint  variable {Λ : MomentParameters} (S : MomentPoint Λ)
theorem lastSeparated_le : S.lastSeparated ≤ S.data.windowLevel := by exact S.lastSeparated_le_scaleLevel.trans S.supAdmissible.scaleLevel_le
end MomentPoint  end YangMills.Construction.MomentLaw  end  noncomputable section  open MeasureTheory  namespace YangMills.Construction.MomentLaw  open TorusFields TorusPaths TorusContours TorusLumps StepCosts WeightedResponses BlockAverages  section Forms  variable {n : ℕ}
abbrev ColourFormFor (d n : ℕ) : Type := Fin d → TorusBond n → ℝ
abbrev ColourForm (n : ℕ) := ColourFormFor 3 n
abbrev BondBilinear (n : ℕ) : Type := TorusBond n → TorusBond n → ℝ
variable [NeZero n]
def bilinearEval (q : BondBilinear n) (A A' : TorusBond n → ℝ) : ℝ := ∑ b : TorusBond n, ∑ b' : TorusBond n, A b * q b b' * A' b'
variable {d : ℕ}
def colourEval (q : BondBilinear n) (X X' : ColourFormFor d n) : ℝ := ∑ e : Fin d, bilinearEval q (X e) (X' e)
theorem bilinearEval_sum {ι : Type} (s : Finset ι) (q : ι → BondBilinear n) (A A' : TorusBond n → ℝ) : bilinearEval (n := n) (fun b b' => ∑ y ∈ s, q y b b') A A' = ∑ y ∈ s, bilinearEval (q y) A A' := by simp only [bilinearEval, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
theorem colourEval_sum {ι : Type} (s : Finset ι) (q : ι → BondBilinear n) (X Y : ColourFormFor d n) : colourEval (fun b b' => ∑ y ∈ s, q y b b') X Y = ∑ y ∈ s, colourEval (q y) X Y := by simp only [colourEval, bilinearEval_sum]; exact Finset.sum_comm
theorem colourEval_add_left (q : BondBilinear n) (X X' Y : ColourFormFor d n) : colourEval q (X + X') Y = colourEval q X Y + colourEval q X' Y := by simp only [colourEval, bilinearEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem colourEval_add_right (q : BondBilinear n) (X Y Y' : ColourFormFor d n) : colourEval q X (Y + Y') = colourEval q X Y + colourEval q X Y' := by simp only [colourEval, bilinearEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem colourEval_smul_left (q : BondBilinear n) (r : ℝ) (X Y : ColourFormFor d n) : colourEval q (r • X) Y = r * colourEval q X Y := by simp only [colourEval, bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
theorem colourEval_smul_right (q : BondBilinear n) (r : ℝ) (X Y : ColourFormFor d n) : colourEval q X (r • Y) = r * colourEval q X Y := by simp only [colourEval, bilinearEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc]
theorem colourEval_scale (q : BondBilinear n) (c : ℝ) (X : ColourFormFor d n) : colourEval q (c • X) (c • X) = c * c * colourEval q X X := by rw [colourEval_smul_left, colourEval_smul_right, mul_assoc]
theorem colourEval_measurable (q : BondBilinear n) {Ω : Type} [MeasurableSpace Ω] {X X' : Ω → ColourFormFor d n} (hX : Measurable X) (hX' : Measurable X') : Measurable (fun w => colourEval q (X w) (X' w)) := by unfold colourEval bilinearEval; fun_prop
def curlNorm (X : ColourFormFor d n) (p : TorusPlaquette n) : ℝ := Real.sqrt (∑ e : Fin d, curl (X e) p ^ 2)
theorem curlNorm_sq (X : ColourFormFor d n) (p : TorusPlaquette n) : curlNorm X p ^ 2 = ∑ e, curl (X e) p ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
def latticeGradient (φ : TorusSite n → ℝ) : TorusBond n → ℝ := fun b => φ (b.1 + TorusFields.unitStep n b.2) - φ b.1
def constantOneForm (v : Fin 4 → ℝ) : TorusBond n → ℝ := fun b => v b.2
def AnnihilatesGradients (q : BondBilinear n) : Prop := ∀ (φ : TorusSite n → ℝ) (A : TorusBond n → ℝ), bilinearEval q (latticeGradient φ) A = 0 ∧ bilinearEval q A (latticeGradient φ) = 0
def AnnihilatesClosedForms (q : BondBilinear n) : Prop := ∀ A : TorusBond n → ℝ, (∀ p, curl A p = 0) → ∀ A' : TorusBond n → ℝ, bilinearEval q A A' = 0 ∧ bilinearEval q A' A = 0
def hessianAtIdentity (G : TorusField n → ℝ) : BondBilinear n := fun b b' => mixedDeriv G (trivialField n) ![b, b'] ![unitGenerator, unitGenerator]
def tripleDiam (y : TorusSite n) (b b' : TorusBond n) : ℕ := supportDiam y ![b, b']
def IsDecayingAbout (ℓ : StepParameters) (sz : ℝ) (y : TorusSite n) (q : BondBilinear n) : Prop := ∀ b b' : TorusBond n, |q b b'| ≤ sz / ℓ.weight (tripleDiam y b b')
end Forms  section Carried  variable (a ρA : ℝ) (L u : ℕ) [NeZero L] {n : ℕ} [NeZero n]
def pullbackForm (q : BondBilinear (n * L)) : BondBilinear n := fun c c' => ∑ b : TorusBond (n * L), ∑ b' : TorusBond (n * L), responseKernel a ρA L u b c * q b b' * responseKernel a ρA L u b' c'
theorem bilinearEval_pullback (q : BondBilinear (n * L)) (A A' : TorusBond n → ℝ) : bilinearEval (pullbackForm a ρA L u q) A A' = bilinearEval q (responseMap a ρA L u A) (responseMap a ρA L u A') := by simp only [bilinearEval, pullbackForm, responseMap, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]; exact Finset.sum_congr rfl fun b' _ => by rw [Finset.sum_comm]; simp only [mul_comm, mul_left_comm, mul_assoc]
variable {d : ℕ}
def pushColours (X : ColourFormFor d n) : ColourFormFor d (n * L) := fun e => responseMap a ρA L u (X e)
def pushColoursLinear : ColourFormFor d n →ₗ[ℝ] ColourFormFor d (n * L) where
  toFun := pushColours a ρA L u
  map_add' X Y := funext fun e => (responseMapLinear a ρA L u n).map_add (X e) (Y e)
  map_smul' c X := funext fun e => (responseMapLinear a ρA L u n).map_smul c (X e)
theorem pushColours_smul (c : ℝ) (X : ColourFormFor d n) : pushColours a ρA L u (c • X) = c • pushColours a ρA L u X := (pushColoursLinear (n := n) a ρA L u).map_smul c X
end Carried  section Contours  variable (L : ℕ) {n : ℕ} [NeZero n]
def contourAverage (A : TorusBond (n * L) → ℝ) (c : TorusBond n) : ℝ := contourWeight L * ∑ e ∈ contourIndex L, sumAlongWord A (contourWord L c.1 c.2 e)
variable {L}
theorem contourAverage_add (A B : TorusFields.TorusBond (n * L) → ℝ) (c : TorusFields.TorusBond n) : contourAverage L (A + B) c = contourAverage L A c + contourAverage L B c := by unfold contourAverage; rw [← mul_add, ← Finset.sum_add_distrib]; simp only [sumAlongWord_add]
alias SharedEstimates.contourAverage_add := contourAverage_add
theorem contourAverage_smul (r : ℝ) (A : TorusFields.TorusBond (n * L) → ℝ) (c : TorusFields.TorusBond n) : contourAverage L (r • A) c = r * contourAverage L A c := by simp only [contourAverage, sumAlongWord_smul, ← Finset.mul_sum]; ring
def contourLin (c : TorusBond n) : (TorusBond (n * L) → ℝ) →ₗ[ℝ] ℝ where
  toFun A := contourAverage L A c
  map_add' A B := contourAverage_add A B c
  map_smul' t A := contourAverage_smul t A c
end Contours
def shareHessian (a : ℝ) (L u : ℕ) {n : ℕ} [NeZero n] (y : TorusSite n) : BondBilinear n := hessianAtIdentity (levelShare a L u Finset.univ y)
/-- The scalar quadratic response starts with the Wilson plaquette energy. The recursion uses just the blocking parameters and the fixed anchor radius. -/ def classicalRemainder (ℓ : StepParameters) (ρ : ℝ) : (t n : ℕ) → [NeZero n] → PlaquetteWeight (fineSide ℓ.side t n) → TorusSite n → BondBilinear n
  | 0, n, _, h, y => hessianAtIdentity (responseRemainder (L := ℓ.side) (t := 0)
      (fun _ _ z W g => siteResponse z W g) n y h)
  | t + 1, n, _, h, Y => fun c c' => ∑ y ∈ TorusLumps.sitesInBlocks ℓ.side {Y},
      pullbackForm ℓ.coupling ρ ℓ.side t (n := n) (fun b b' => (blockMean ℓ.side t (n * ℓ.side) y h - blockMean ℓ.side (t + 1) n Y h) * shareHessian ℓ.coupling ℓ.side t y b b' + classicalRemainder ℓ ρ t (n * ℓ.side) h y b b') c c'
def classicalQuadratic (ℓ : StepParameters) (ρ : ℝ) (t n : ℕ) [NeZero n] (h : PlaquetteWeight (fineSide ℓ.side t n)) (y : TorusSite n) : BondBilinear n := fun b b' => blockMean ℓ.side t n y h * shareHessian ℓ.coupling ℓ.side t y b b' + classicalRemainder ℓ ρ t n h y b b'
namespace MomentPoint  variable {Λ : MomentParameters} (S : MomentPoint Λ)
def supportForm (u n : ℕ) [NeZero n] (i : Fin Λ.k) : BondBilinear n := fun b b' => ∑ y ∈ S.supportAt u n i, classicalQuadratic Λ.stepParams Λ.table.ρA u n (S.weight i _) y b b'
end MomentPoint  end YangMills.Construction.MomentLaw  end  namespace YangMills.Construction.MomentLaw  section  open MeasureTheory ProbabilityTheory
def PullbackFormEstimate (Tb : RenormalizationStepParameters.ParameterAssignment) (z : ℝ) : Prop := ∀ (u n : ℕ) [NeZero n], (Tb.stepParameters z).n₀ ≤ n → ∀ (Y : TorusFields.TorusSite n) (sz : ℝ), 0 ≤ sz → ∀ qs : TorusFields.TorusSite (n * (Tb.stepParameters z).side) → BondBilinear (n * (Tb.stepParameters z).side), (∀ y ∈ TorusLumps.sitesInBlocks (Tb.stepParameters z).side {Y}, AnnihilatesGradients (qs y) ∧ IsDecayingAbout (Tb.stepParameters z) sz y (qs y)) → ∀ c c' : TorusFields.TorusBond n, |∑ y ∈ TorusLumps.sitesInBlocks (Tb.stepParameters z).side {Y}, pullbackForm Tb.coupling Tb.ρA (Tb.stepParameters z).side u (qs y) c c'| ≤ ((Tb.stepParameters z).side : ℝ) ^ ((1 : ℝ) / 2) * sz / (Tb.stepParameters z).weight (tripleDiam Y c c')
def pullbackFormBoundStatement : Prop := ScalarTables PullbackFormEstimate
open TorusFields  section  open TorusLumps WeightedResponses ResponseInTheExpansion BlockAverages
def classicalFormsApproxStatement : Prop := ForAllPoints fun Λ C _ _ S => ∀ t ≤ S.data.windowLevel, ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (y : TorusSite n) (h : PlaquetteWeight (fineSide Λ.stepParams.side t n)) (b b' : TorusBond n), |classicalQuadratic Λ.stepParams Λ.table.ρA t n h y b b'| ≤ C 1 * weightNorm Λ.stepParams.side t h / Λ.stepParams.weight (tripleDiam y b b')
end  open WeightedResponses TorusLumps ResponseInTheExpansion
/-- Only the energy of the summed test form is needed for descent. -/ def ClassicalQuadraticStep {Λ : MomentParameters} (S : MomentPoint Λ) : Prop := ∀ l, l < S.data.windowLevel → ∀ (m : ℕ) [NeZero m], Λ.stepParams.n₀ ≤ m → ∀ (i : Fin Λ.k) (A : TorusBond m → ℝ), bilinearEval (S.supportForm (l + 1) m i) A A = bilinearEval (S.supportForm l (m * Λ.stepParams.side) i) (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A) (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A) + Λ.stepParams.coupling * ∑ c : TorusBond m, bondBlockMean Λ.stepParams.side (l + 1) m (S.weight i _) c * (_root_.YangMills.Construction.MomentLaw.contourAverage Λ.stepParams.side (responseMap Λ.stepParams.coupling Λ.table.ρA Λ.stepParams.side l A) c - A c) ^ 2
def ClassicalQuadraticBase {Λ : MomentParameters} (S : MomentPoint Λ) : Prop := ∀ (n : ℕ) [NeZero n], Λ.stepParams.n₀ ≤ n → ∀ (i : Fin Λ.k) (Y : ColourForm n), (1 / 2) * colourEval (S.supportForm 0 n i) Y Y = (1 / 2) * ∑ p ∈ plaquettesIn (Finset.univ : Finset (TorusSite n)), S.weight i n p * curlNorm Y p ^ 2
end  open BlockAverages TorusFields WeightedResponses  variable {m : ℕ} [NeZero m]
theorem bilinearEval_add_gradients {q : BondBilinear m} (hq : AnnihilatesGradients q) (A C : TorusFields.TorusBond m → ℝ) (φ ψ : TorusFields.TorusSite m → ℝ) : bilinearEval q (fun b => A b + latticeGradient φ b) (fun b => C b + latticeGradient ψ b) = bilinearEval q A C := by have hA := (hq ψ A).2; have hC := (hq φ C).1; have hφψ := (hq φ (latticeGradient ψ)).1; simp only [bilinearEval, add_mul, mul_add, Finset.sum_add_distrib] at hA hC hφψ ⊢; simp only [hA, hC, hφψ, add_zero, zero_add]
end YangMills.Construction.MomentLaw  namespace YangMills.Construction.MomentLaw  open BlockAverages LumpContours ColdStepAtMirrorFrames
open TorusFields WeightedResponses in
def trivialHessianPosDefStatement : Prop := ∀ (a : ℝ) (L : ℕ) (c : ColdChainParameters), 1 ≤ a → Odd L → 2 ^ 40 ≤ L → c.Admissible a L → 0 < c.ρA → ∀ (u n : ℕ) [NeZero n], 64 ≤ n → (trivialHessian a L u n).PosDef ∧ ∀ v : ↥(chordBonds (finiteCells (torusFrame L u n))) → ℝ, c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v
namespace TrivialHessian  open TorusFields WeightedResponses  open scoped Classical  section Chart  variable (L u n : ℕ)
abbrev ChartLinks : Type := ↥(chordBonds (finiteCells (torusFrame L u n)))
variable {L u n}
theorem norm_unitGenerator : ‖(unitGenerator : imaginaryQuaternions)‖ = 1 := CriticalChainFirstOrder.norm_imaginaryUnitI
theorem chartedField_zero_uniform : chartedField (F := torusFrame L u n) (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top) = uniformField (torusFrame L u n) (torusFrame L u n).depth := by funext x i; unfold chartedField uniformField; split_ifs <;> simp [TorusFields.expUnit_zero]
end Chart
-- Main
variable {a : ℝ} {L u n : ℕ}
theorem trivialHessian_entry {e : BondVector} (he : bondImaginaryIsometry e = unitGenerator) (hf : ContDiffAt ℝ 2 (chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top)) 0) (i j : ChartLinks L u n) : trivialHessian a L u n i j = fderiv ℝ (fderiv ℝ (chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top))) 0 (bondVariation i e) (bondVariation j e) := by let G := chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top); change _ = SecondOrder.hessianAtZero G (bondVariation i e) (bondVariation j e); rw [← SecondOrder.mixed_deriv_eq_hessianAtZero hf]; have he' : ExponentConvexity.imaginaryCLM e = unitGenerator := he; have heq' (s t : ℝ) : G (s • bondVariation i e + t • bondVariation j e) = chartedEnergy a (pairCoordinates L u n i j s t) (uniformField (torusFrame L u n) (torusFrame L u n).top) := (by unfold G chartedEnergyAt; congr 1; funext x k; rw [zero_add, show stepCoordinates (s • bondVariation i e + t • bondVariation j e) x k = stepCoordinates (s • bondVariation i e) x k + stepCoordinates (t • bondVariation j e) x k from (stepCoordinateMap _ x k).map_add _ _, ExponentConvexity.stepCoordinates_smul_bondVariation, ExponentConvexity.stepCoordinates_smul_bondVariation, he']; simp [pairCoordinates, ite_smul]); unfold G at heq'; simp only [heq', trivialHessian]
private theorem posDef_of_contDiff (c : ColdChainParameters) (hc : c.Admissible a L) (hρ : 0 < c.ρA) (h64 : 64 ≤ n) (hf : ContDiffAt ℝ 2 (chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top)) 0) : (trivialHessian a L u n).PosDef ∧ ∀ v : ChartLinks L u n → ℝ, c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v := by
  obtain ⟨e, he⟩ := bondImaginaryIsometry.surjective unitGenerator; have he1 := bondImaginaryIsometry.norm_map e; rw [he, norm_unitGenerator] at he1; have hent := trivialHessian_entry he hf; have hsym := hf.isSymmSndFDerivAt (by simp); have hlow (v : ChartLinks L u n → ℝ) : c.lam * ∑ b, v b ^ 2 ≤ v ⬝ᵥ (trivialHessian a L u n).mulVec v := by
    let η : StepVariable (finiteCells (torusFrame L u n)) := ∑ b, v b • bondVariation b e; have hη (b : ChartLinks L u n) : η b = v b • e := (by simp [η, bondVariation, Finset.sum_apply, Pi.single_apply]); have hquad : v ⬝ᵥ (trivialHessian a L u n).mulVec v = fderiv ℝ (fderiv ℝ (chartedEnergyAt a (fun _ _ => 0) (uniformField (torusFrame L u n) (torusFrame L u n).top))) 0 η η := (by rw [Matrix.dot_mulVec_eq_sum_sum]; simp only [η, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]; simp only [hent, mul_comm, mul_left_comm, mul_assoc]); have hs := hc.positivity.2.2.2.1; have hsmall : IsSmallCurvature c.σA (uniformField (torusFrame L u n) (torusFrame L u n).top) := uniformField_small hs; have hhess := (hc.estimates (torusFrame L u n) c.σA _ ⟨rfl, n, h64, fun _ => rfl⟩ hs le_rfl hsmall).hessian; have h := hhess (fun _ _ => 0) (stepCoordinates η) (fun _ _ => rfl) (fun b hb => by simp [stepCoordinates, hb]) (fun b _ => by simpa using hρ.le) (fun p _ => by rw [chartedField_zero_uniform, ColdStepAtMirrorFrames.uniformField_zero_defect]; exact hs); have hline (τ : ℝ) (x i) : stepCoordinates (τ • η) x i = τ • stepCoordinates η x i := (stepCoordinateMap _ x i).map_smul τ η; have hder := SecondOrder.deriv_deriv_along_line hf η; simp only [SecondOrder.hessianAtZero, chartedEnergyAt, chartedEnergy, hline] at hder; rw [hder, ← hquad] at h; rw [← Finset.sum_coe_sort (chordBonds (finiteCells (torusFrame L u n))) (fun b => ‖stepCoordinates η b.1 b.2‖ ^ 2)] at h; simpa only [HessianConvexity.stepCoordinates_chordBond, HessianConvexity.norm_toImaginaryCLM, hη, norm_smul, ← he1, mul_one, Real.norm_eq_abs, sq_abs] using h
  exact ⟨Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun b b' => by rw [star_trivial, hent, hent]; exact hsym.eq _ _) (@fun v hv => (by rw [star_trivial]; have hpos : 0 < ∑ b, v b ^ 2 := (by simpa only [star_trivial, dotProduct, sq] using Matrix.dotProduct_star_self_pos_iff.mpr hv); exact (mul_pos hc.positivity.2.2.1 hpos).trans_le (hlow v))), hlow⟩
end TrivialHessian  open TorusFields WeightedResponses
theorem trivialHessianPosDef (hK : ChartEnergyKernelBound) : trivialHessianPosDefStatement := by intro a L c ha hodd hL hc hρ u n _ h64; obtain ⟨Ck, _, hCk⟩ := hK a L c ha hodd hL hc; refine TrivialHessian.posDef_of_contDiff c hc hρ h64 ((ChartEnergyRows.contDiffAt_chartedEnergyAt (@fun k q => ?_)).of_le (by norm_num)); exact (hCk (torusFrame L u n) (fun _ _ => 0) _ ⟨rfl, n, h64, fun _ => rfl⟩ ⟨fun b _ => (by simp), fun p _ => (by rw [TrivialHessian.chartedField_zero_uniform, ColdStepAtMirrorFrames.uniformField_zero_defect]; exact hc.positivity.2.2.2.1)⟩ k q).1
end YangMills.Construction.MomentLaw  namespace YangMills.Construction.MomentLaw  namespace PullbackBound
theorem siteSupDist_eq_torus {F : BlockAverages.BlockFrame} {j N : ℕ} [NeZero N] (hp : ∀ i, F.period j i = N) (x y : F.Site j) : ColdStepAtMirrorFrames.siteSupDist x y = TorusFields.supDist (TorusLumps.toTorusSite N x) (TorusLumps.toTorusSite N y) := by apply ClusterExpansionOfAStep.ClassNeighbourhood.frameSupDist_eq_supDist <;> assumption
theorem pair_span {F : BlockAverages.BlockFrame} {j N : ℕ} [NeZero N] (hp : ∀ i, F.period j i = N) (y : TorusFields.TorusSite N) (b b' : TorusFields.TorusBond N) : let ι : TorusFields.TorusSite N → F.Site j := StepCosts.torusSiteInFrame F j; ColdStepAtMirrorFrames.bondSpan (ι y) ![(ι b.1,b.2),(ι b'.1,b'.2)] = tripleDiam y b b' := by
    intro ι; have hdist (x z : TorusFields.TorusSite N) : ColdStepAtMirrorFrames.siteSupDist (ι x) (ι z) = TorusFields.supDist x z := by rw [siteSupDist_eq_torus hp,TopLevelSites.toTorusSite_torusSiteInFrame hp,TopLevelSites.toTorusSite_torusSiteInFrame hp]
    have e : (![(ι b.1, b.2), (ι b'.1, b'.2)] : Fin 2 → F.Site j × Fin 4) = fun l => (ι ((![b, b'] : Fin 2 → TorusFields.TorusBond N) l).1, ((![b, b'] : Fin 2 → TorusFields.TorusBond N) l).2) := funext fun l => by fin_cases l <;> rfl
    rw [e]; simp only [ColdStepAtMirrorFrames.bondSpan, tripleDiam, TorusFields.supportDiam, hdist]
theorem sum_block_sites {F : BlockAverages.BlockFrame} {n : ℕ} [NeZero n] [NeZero F.blockSide] (hn : ∀ i, F.extent i = n) (hmem : ∀ x, x ∈ BlockAverages.sitesOfCells (ColdStepAtMirrorFrames.finiteCells F) F.depth) (Y : TorusFields.TorusSite n) {f : TorusFields.TorusSite (n*F.blockSide) → ℝ} {g : F.Site F.depth → ℝ} (he : ∀ y, f y = g (StepCosts.torusSiteInFrame F F.depth y)) : ∑ y ∈ TorusLumps.sitesInBlocks F.blockSide {Y}, f y = ∑ x ∈ ColdStepAtMirrorFrames.blockFineSites (F:=F) (StepCosts.torusSiteInFrame F F.top Y), g x := by
  classical have hp := TopLevelSites.period_depth_of_extent hn; have ht := TopLevelSites.period_top_of_extent hn
  refine Finset.sum_nbij' (StepCosts.torusSiteInFrame F F.depth) (TorusLumps.toTorusSite (n*F.blockSide)) ?_ ?_ (fun y _ => TopLevelSites.toTorusSite_torusSiteInFrame hp y) (fun x _ => TopLevelSites.torusSiteInFrame_toTorusSite hp x) (fun y _ => he y)
  · intro y hy; have hyY : TorusLumps.parentBlock F.blockSide y = Y := by simpa [TorusLumps.sitesInBlocks] using hy
    exact Finset.mem_filter.mpr ⟨hmem _,by rw [TopLevelSites.enclosingCell_torusSiteInFrame hn,hyY]⟩
  intro x hx; have h := TopLevelSites.enclosingCell_torusSiteInFrame hn (TorusLumps.toTorusSite (n*F.blockSide) x); rw [TopLevelSites.torusSiteInFrame_toTorusSite hp,(Finset.mem_filter.mp hx).2] at h
  simpa only [TorusLumps.sitesInBlocks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,TopLevelSites.toTorusSite_torusSiteInFrame ht] using! congrArg (TorusLumps.toTorusSite n) h.symm
private theorem abs_bilinearEval_le {m : ℕ} [NeZero m] {q : BondBilinear m} {sz : ℝ} {w : TorusFields.TorusBond m → TorusFields.TorusBond m → ℝ} (h : ∀ b b', |q b b'| ≤ sz / w b b') (A C : TorusFields.TorusBond m → ℝ) : |bilinearEval q A C| ≤ sz * ∑ b, ∑ b', (w b b')⁻¹ * |A b| * |C b'| := by
  unfold bilinearEval; rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_); rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_); rw [abs_mul, abs_mul]; exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h b b') (abs_nonneg (A b))) (abs_nonneg (C b'))).trans_eq (by rw [div_eq_mul_inv]; ring)
private theorem mul_rpow_le_sqrt {Ca : ℝ} {L : ℕ} (hL : ⌈(max Ca 1) ^ 3⌉₊ ≤ L) : Ca * (L : ℝ) ^ (50 / 640 : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 2) := by set M : ℝ := max Ca 1 with hM; have hM1 : 1 ≤ M := le_max_right _ _; obtain ⟨hM0, hLM⟩ := (show 0 ≤ M by linarith), (show M ^ 3 ≤ L from (Nat.le_ceil _).trans (by exact_mod_cast hL)); have hL1 : (1 : ℝ) ≤ L := (by linarith [(one_le_pow₀ hM1 : (1 : ℝ) ≤ M ^ 3)]); have hroot := Real.rpow_le_rpow (by positivity) hLM (show 0 ≤ ((3 : ℕ) : ℝ)⁻¹ by positivity); rw [Real.pow_rpow_inv_natCast hM0 (by decide)] at hroot; refine (mul_le_mul_of_nonneg_right ((le_max_left Ca 1).trans hroot) (by positivity)).trans ?_; rw [← Real.rpow_add (by linarith : (0 : ℝ) < L)]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
end PullbackBound
attribute [local irreducible] BlockAverages.torusDecayFactor TorusLumps.StepParameters.weight in
open PullbackBound in
theorem pullbackFormBound_holds (h₁ : WeightedResponses.TwoGaugedResponseSumBound) (h₂ : ColdStepAtMirrorFrames.AxialResponseOfMinimizers) : pullbackFormBoundStatement := by
  intro a ha; obtain ⟨del, Ca, hdel, hCa, L₀, hS⟩ := h₁ a ha; refine ⟨max L₀ ⌈(max Ca 1) ^ 3⌉₊, fun _ => del, fun _ => hdel, ?_⟩; intro L hodd hL T hTa hTL hD hCS hrt; subst hTa hTL; refine ⟨0, fun z _ => ?_⟩
  obtain ⟨cn, hTies⟩ := hCS; have hc : cn.Admissible T.coupling T.side := hTies.2.2.2.2.2.2.2; have hρ : cn.ρA = T.ρA := hTies.2.2.1; have hδ : 0 < T.rt / 2 ^ 10 := (by positivity [hD.rt_pos]); have hδd : T.rt / 2 ^ 10 ≤ del / 64 := (by linarith [(hrt : T.rt ≤ del)]); intro u n _ hn₀ Y sz hsz qs hqs c₁ c₂; have h64 : 64 ≤ n := (by decide : 64 ≤ 4096).trans (hD.n₀_ge.trans hn₀); let L := T.side; let δ := T.rt / 2 ^ 10; let a := T.coupling; let ρ := T.ρA; have hw (m : ℕ) : (T.stepParameters z).weight m = BlockAverages.torusDecayFactor L δ m := (by unfold TorusLumps.StepParameters.weight BlockAverages.torusDecayFactor; rfl); rw [hw]; have hroot := mul_rpow_le_sqrt (Ca := Ca) (L := T.side) ((le_max_right _ _).trans hL)
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot hsz) (BlockAverages.torusDecayFactor_positive L δ (tripleDiam Y c₁ c₂)).le); classical
  let F : BlockAverages.BlockFrame := TorusFields.torusFrame L u n; have hn : ∀ i, F.extent i = n := fun _ => rfl; have hp (i) : F.period F.depth i = n * L := TopLevelSites.period_depth_of_extent hn i; have hpn (i) : F.period F.top i = n := TopLevelSites.period_top_of_extent hn i; have hs : ∀ i, 0 < F.extent i := F.extent_ge_of_constant hn (by omega); have hoddF : Odd F.blockSide := hD.L_odd; let ι : TorusFields.TorusSite (n * L) → F.Site F.depth := StepCosts.torusSiteInFrame F F.depth; have hleft (x) : TorusLumps.toTorusSite (n * L) (ι x) = x := TopLevelSites.toTorusSite_torusSiteInFrame hp x; have hright (x : F.Site F.depth) : ι (TorusLumps.toTorusSite (n * L) x) = x := TopLevelSites.torusSiteInFrame_toTorusSite hp x; let cc : Fin 2 → TorusFields.TorusBond n := ![c₁, c₂]; let Y' : F.Cell := StepCosts.torusSiteInFrame F F.top Y; let c' : Fin 2 → F.Site F.top × Fin 4 := fun i => (StepCosts.torusSiteInFrame F F.top (cc i).1, (cc i).2); have hcub : BlockAverages.IsLargeCubicTorus F := ⟨n, h64, hn⟩; choose Bc hflat htree using fun i => h₂ T.coupling ha T.side hD.L_odd cn hc F (c' i) WeightedResponses.unitGenerator rfl hcub TrivialHessian.norm_unitGenerator
  rw [hρ] at htree; let W : Fin 2 → ColdStepAtMirrorFrames.LevelForm F F.depth := fun i => ColdStepAtMirrorFrames.minimizerResponse a ρ (c' i) WeightedResponses.unitGenerator; have hW : ∀ i (b : TorusFields.TorusBond (n * L)), W i (ι b.1) b.2 = WeightedResponses.responseKernel a ρ L u b (cc i) := fun i b => rfl
  let φ : Fin 2 → F.Site F.depth → F.Site F.depth → ℝ := fun i y z => ColdStepAtMirrorFrames.smoothCutoff (Real.sqrt L) y z * (-ColdStepAtMirrorFrames.axialPrimitive y (W i) z)
  let G : Fin 2 → TorusFields.TorusSite (n * L) → TorusFields.TorusBond (n * L) → ℝ := fun i y b => WeightedResponses.responseKernel a ρ L u b (cc i) + latticeGradient (fun z => φ i (ι y) (ι z)) b
  have hadd (x : TorusFields.TorusSite (n * L)) (e : Fin 4) : ι (x + TorusFields.unitStep (n * L) e) = ι x + BlockAverages.unitStep F.depth e := TopLevelSites.torusSiteInFrame_step hp x e; have hG (i) (y) (b : TorusFields.TorusBond (n * L)) : ColdStepAtMirrorFrames.localAxialGauge (Real.sqrt L) (ι y) (W i) (ι b.1) b.2 = G i y b := (by exact show W i (ι b.1) b.2 + (φ i (ι y) (ι b.1 + BlockAverages.unitStep F.depth b.2) - φ i (ι y) (ι b.1)) = _ by rw [hW, ← hadd]; rfl); have hspanY : ColdStepAtMirrorFrames.bondSpan Y' c' = tripleDiam Y c₁ c₂ := (by unfold ColdStepAtMirrorFrames.bondSpan tripleDiam TorusFields.supportDiam; simp only [siteSupDist_eq_torus hpn, Y', c']; simp only [TopLevelSites.toTorusSite_torusSiteInFrame hpn]; rfl); have hsp := PullbackBound.pair_span hp
  have hmem (x : F.Site F.depth) : x ∈ BlockAverages.sitesOfCells (ColdStepAtMirrorFrames.finiteCells F) F.depth := (GaugeFixing.mem_sitesOfCells_depth hs hoddF _ x).2 (TopLevelSites.mem_finiteCells hs _); have : NeZero (n * F.blockSide) := inferInstanceAs (NeZero (n * L)); have : NeZero F.blockSide := inferInstanceAs (NeZero L); have hSum := hS F δ Y' c' Bc W hoddF ((le_max_left _ _).trans hL) hcub hδ hδd hflat htree; rw [hspanY] at hSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun y (hy : y ∈ TorusLumps.sitesInBlocks L {Y}) => show |pullbackForm a ρ L u (qs y) c₁ c₂| ≤
      sz * ∑ b : TorusFields.TorusBond (n * L), ∑ b' : TorusFields.TorusBond (n * L), (BlockAverages.torusDecayFactor L δ (tripleDiam y b b'))⁻¹ * |G 0 y b| * |G 1 y b'| by
    rw [(show pullbackForm a ρ L u (qs y) c₁ c₂ = bilinearEval (qs y) (G 0 y) (G 1 y) from (bilinearEval_add_gradients (hqs y hy).1 (fun b => WeightedResponses.responseKernel a ρ L u b c₁) (fun b => WeightedResponses.responseKernel a ρ L u b c₂) (fun z => φ 0 (ι y) (ι z)) (fun z => φ 1 (ι y) (ι z))).symm)]
    exact abs_bilinearEval_le (w := fun b b' => BlockAverages.torusDecayFactor L δ (tripleDiam y b b')) (fun b b' => by rw [← hw]; exact (hqs y hy).2 b b') _ _)).trans ?_)
  rw [← Finset.mul_sum]; refine (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hSum) hsz).trans_eq ?_
  · refine PullbackBound.sum_block_sites (F:=F) hn hmem Y ?_; intro y; have transfer {f : TorusFields.TorusBond (n * L) → ℝ} {g : F.Site F.depth × Fin 4 → ℝ} (heq : ∀ b, f b = g (ι b.1, b.2)) : ∑ b, f b = ∑ b ∈ ColdStepAtMirrorFrames.fineBonds F, g b := Finset.sum_nbij' (fun b => (ι b.1, b.2)) (fun b' => (TorusLumps.toTorusSite (n * L) b'.1, b'.2)) (fun _ _ => Finset.mem_product.2 ⟨hmem _, Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _) (fun _ _ => Prod.ext (hleft _) rfl) (fun _ _ => Prod.ext (hright _) rfl) (fun b _ => heq b); exact transfer fun b => transfer fun b' => by rw [← hsp y b b', ← hG 0 y b, ← hG 1 y b']; rfl
  · rw [← mul_div_assoc, mul_comm sz] <;> rfl
end YangMills.Construction.MomentLaw  noncomputable section  namespace YangMills.Construction.ResponseInTheExpansion  open BlockAverages ColdStepAtMirrorFrames TorusLumps TorusFields WeightedResponses Classical MeasureTheory
def latticeGradient {m : ℕ} (φ : TorusSite m → ℝ) : TorusBond m → ℝ := fun b => φ (b.1 + TorusFields.unitStep m b.2) - φ b.1
theorem curl_latticeGradient {m : ℕ} (φ : TorusSite m → ℝ) (p : TorusPlaquette m) : curl (latticeGradient φ) p = 0 := by unfold curl latticeGradient; simp only [(show p.1 + TorusFields.unitStep m p.2.2 + TorusFields.unitStep m p.2.1 = p.1 + TorusFields.unitStep m p.2.1 + TorusFields.unitStep m p.2.2 from add_right_comm _ _ _)]; ring
open StepCosts  namespace MaxwellStepProof
def frameBond (L u : ℕ) {n : ℕ} (b : TorusBond (n * L)) : (torusFrame L u n).Site (torusFrame L u n).depth × Fin 4 := (torusSiteInFrame (torusFrame L u n) (torusFrame L u n).depth b.1, b.2)
def torusBond (L u n : ℕ) [NeZero L] [NeZero n] (b : ↥(chordBonds (finiteCells (torusFrame L u n)))) : TorusBond (n * L) := (toTorusSite (n * L) b.1.1, b.1.2)
private theorem depthPeriod (L u n : ℕ) (i : Fin 4) : (torusFrame L u n).period (torusFrame L u n).depth i = n * L := by simp [BlockFrame.period, BlockFrame.top, torusFrame]
theorem frameBond_toTorus (L u n : ℕ) (b : (torusFrame L u n).Site (torusFrame L u n).depth × Fin 4) : frameBond L u (n := n) (toTorusSite (n * L) b.1, b.2) = b := Prod.ext (FrameTorusAction.siteOfTorusSite_toTorusSite (depthPeriod L u n) b.1) rfl
theorem toTorus_frameBond (L u n : ℕ) (b : TorusBond (n * L)) : (toTorusSite (n * L) (frameBond L u (n := n) b).1, (frameBond L u (n := n) b).2) = b := Prod.ext (FrameTorusAction.toTorusSite_siteOfTorusSite (depthPeriod L u n) b.1) rfl
variable {L u n : ℕ} [NeZero L] [NeZero n]
theorem frameBond_torusBond (b : ↥(chordBonds (finiteCells (torusFrame L u n)))) : frameBond L u (torusBond L u n b) = b.1 := frameBond_toTorus L u n b.1
