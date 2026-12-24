import YangMills.Polymers.Chains.CompositeMeanOfTheGeneratorsProof
import YangMills.Polymers.Frames.ChartPointsNearABox
noncomputable section
open scoped Quaternion ContDiff
namespace YangMills.Construction.ColdStepAtMirrorFrames.HolonomyCalculus
open BlockAverages

namespace Exponential
open NormedSpace (exp)

theorem contDiff_quaternionExp : ContDiff ℝ ω (exp : ℍ[ℝ] → ℍ[ℝ]) :=
  contDiff_iff_contDiffAt.2 fun y => (NormedSpace.exp_analytic (𝕂 := ℝ) y).contDiffAt

theorem exists_expDerivBound (r : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ y : ℍ[ℝ], ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ r exp y‖ ≤ B := by
  have hC : Continuous (iteratedFDeriv ℝ r (exp : ℍ[ℝ] → ℍ[ℝ])) :=
    (contDiff_quaternionExp.of_le (show (r : WithTop ℕ∞) ≤ ω from le_top)).continuous_iteratedFDeriv (n := r) le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn hC.continuousOn
  exact ⟨max 1 M, le_max_left _ _, fun y hy => (hM y (by simpa using hy)).trans (le_max_right _ _)⟩

def expDerivBound (r : ℕ) : ℝ := (exists_expDerivBound r).choose

/-- An affine change of variables costs at most one factor of its linear norm per derivative. -/
theorem norm_exp_add_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : ℍ[ℝ]) (A : P →L[ℝ] ℍ[ℝ]) {R : ℝ} (hA : ‖A‖ ≤ R) (p : P) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun z => exp (a + A z)) p‖ ≤ ‖iteratedFDeriv ℝ r (exp : ℍ[ℝ] → ℍ[ℝ]) (a + A p)‖ * R ^ r := by
  have hm : ContDiff ℝ ω (fun z => exp (a + z)) := contDiff_quaternionExp.comp (contDiff_const.add contDiff_id)
  simpa only [ContinuousLinearMap.coe_toContinuousAffineMap, iteratedFDeriv_comp_add_left] using!
    ScaleDerivatives.norm_iteratedFDeriv_affine_le_mul (f := fun z => exp (a + z))
      (x := p) (n := r) A.toContinuousAffineMap hA (hm.of_le le_top).contDiffAt le_rfl

end Exponential

def leibnizBound (a b : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * a i * b (j - i)

def constantBound (j : ℕ) : ℝ := if j = 0 then 1 else 0

def pathBound (B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => constantBound
  | n + 1 => leibnizBound B (pathBound B n)

theorem pathBound_nonneg {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) (n j : ℕ) : 0 ≤ pathBound B n j := by
  induction n generalizing j with
  | zero => unfold pathBound constantBound; split_ifs <;> norm_num
  | succ n ih =>
    rw [pathBound, leibnizBound]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (ih _)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : BlockFrame} {lev : ℕ} {N : WithTop ℕ∞} (X : P → F.GaugeField lev)

/-- Reversing a link changes the base site and applies a real linear isometry. -/
private theorem linkValue_factor (x : F.Site lev) (st : PathStep) : ∃ (y : F.Site lev) (e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (fun σ => ((linkValue (X σ) x st : UnitQuaternion) : ℍ[ℝ])) =
        e ∘ fun σ => ((X σ y st.1 : UnitQuaternion) : ℍ[ℝ]) := by
  by_cases h : st.2 = true
  · exact ⟨x, LinearIsometryEquiv.refl ℝ _, by simp only [linkValue, if_pos h] <;> rfl⟩
  · let e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
      { starAddEquiv with map_smul' := fun c q => Quaternion.star_smul c q, norm_map' := Quaternion.norm_star }
    exact ⟨x - unitStep (F := F) lev st.1, e, by simp only [linkValue, if_neg h] <;> rfl⟩

theorem contDiff_linkValue (hX : ∀ x i, ContDiff ℝ N (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])))
    (x : F.Site lev) (st : PathStep) : ContDiff ℝ N (fun σ => ((linkValue (X σ) x st : UnitQuaternion) : ℍ[ℝ])) := by
  obtain ⟨y, e, he⟩ := linkValue_factor X x st; rw [he]; exact e.contDiff.comp (hX y st.1)

theorem contDiff_pathHolonomy (hX : ∀ x i, ContDiff ℝ N (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])))
    (p : List PathStep) (x : F.Site lev) :
    ContDiff ℝ N (fun σ => ((pathHolonomy (X σ) x p : UnitQuaternion) : ℍ[ℝ])) := by
  induction p generalizing x with
  | nil => exact contDiff_const
  | cons st r ih => exact (contDiff_linkValue X hX x st).mul (ih _)

theorem norm_iteratedFDeriv_pathHolonomy_le (hX : ∀ x i, ContDiff ℝ N
    (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ]))) {B : ℕ → ℝ} {z : P} {j : ℕ} (hj : j ≤ N)
    (hB : ∀ x i r, r ≤ j → ‖iteratedFDeriv ℝ r (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])) z‖ ≤ B r)
    (p : List PathStep) (x : F.Site lev) : ‖iteratedFDeriv ℝ j
    (fun σ => ((pathHolonomy (X σ) x p : UnitQuaternion) : ℍ[ℝ])) z‖ ≤ pathBound B p.length j := by
  induction p generalizing x j with
  | nil =>
    change ‖iteratedFDeriv ℝ j (fun _ : P => (1 : ℍ[ℝ])) z‖ ≤ constantBound j
    by_cases he : j = 0
    · subst j; rw [norm_iteratedFDeriv_zero]; simp [constantBound]
    · simp [iteratedFDeriv_const_of_ne he, constantBound, he]
  | cons st r ih =>
    refine FiniteProductEstimates.iteratedFDeriv_mul_le_convolution
      (contDiff_linkValue X hX x st) (contDiff_pathHolonomy X hX r _) z hj ?_ ?_
    · intro i hi; obtain ⟨y, e, he⟩ := linkValue_factor X x st
      rw [he, e.norm_iteratedFDeriv_comp_left]; exact hB y st.1 i hi
    · exact @fun e he => ih ((Nat.cast_le.mpr he).trans hj) (fun x i a ha => hB x i a (ha.trans he)) _

section Contour
variable {F : BlockFrame} (X : P → F.GaugeField F.depth)

theorem contDiff_contourAverage (hX : ∀ x i, ContDiff ℝ N (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])))
    (c : F.Site F.top × Fin 4) : ContDiff ℝ N (fun σ => BlockAverages.contourAverage (X σ) c) := by
  exact ContDiff.const_smul _ (ContDiff.sum fun h _ => ContDiff.sum fun π _ => contDiff_pathHolonomy X hX _ _)

private theorem norm_iteratedFDeriv_sum_le {ι : Type*} (s : Finset ι) (f : ι → P → ℍ[ℝ])
    {z : P} {j : ℕ} {M : ℝ} (hf : ∀ i ∈ s, ContDiff ℝ j (f i)) (hM : ∀ i ∈ s, ‖iteratedFDeriv ℝ j (f i) z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun σ => ∑ i ∈ s, f i σ) z‖ ≤ s.card * M := by
  rw [iteratedFDeriv_sum hf, Finset.sum_apply]
  exact (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum hM)

def holonomyBoundUpTo (B : ℕ → ℝ) (n j : ℕ) : ℝ := ∑ m ∈ Finset.range (n + 1), pathBound B m j

theorem norm_iteratedFDeriv_contourAverage_le (hL : Odd F.blockSide)
    (hX : ∀ x i, ContDiff ℝ ω (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ]))) {B : ℕ → ℝ} (hB0 : ∀ j, 0 ≤ B j)
    (z : P) (hB : ∀ x i r, ‖iteratedFDeriv ℝ r (fun σ => ((X σ x i : UnitQuaternion) : ℍ[ℝ])) z‖ ≤ B r)
    (c : F.Site F.top × Fin 4) (j : ℕ) : ‖iteratedFDeriv ℝ j (fun σ => BlockAverages.contourAverage (X σ) c) z‖ ≤
    holonomyBoundUpTo B (5 * F.blockSide) j := by
  have hM (h) (hh : h ∈ centredCube F.blockSide) (π : Equiv.Perm (Fin 4)) :
    pathBound B (bondContour F.blockSide h π c.2).length j ≤ holonomyBoundUpTo B (5 * F.blockSide) j :=
    Finset.single_le_sum (f := fun m => pathBound B m j) (fun m _ => pathBound_nonneg hB0 m j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (LatticePaths.length_bondContour_le π c.2 hL.pos hh)))
  let f (h : Fin 4 → ℤ) (π : Equiv.Perm (Fin 4)) (σ : P) : ℍ[ℝ] :=
    ((pathHolonomy (X σ) (BlockAverages.refineSite c.1) (bondContour F.blockSide h π c.2) : UnitQuaternion) : ℍ[ℝ])
  let a : ℝ := 1 / (24 * (F.blockSide : ℝ) ^ 4)
  have hs (h) (π) : ContDiff ℝ j (f h π) := (contDiff_pathHolonomy X hX _ _).of_le le_top
  have hsum := ContDiff.sum (s := centredCube F.blockSide) fun h _ => ContDiff.sum (s := Finset.univ) fun π _ => hs h π
  change ‖iteratedFDeriv ℝ j (a • fun σ => ∑ h ∈ centredCube F.blockSide, ∑ π, f h π σ) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hsum.contDiffAt, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a)]
  have hbound := norm_iteratedFDeriv_sum_le (centredCube F.blockSide) (fun h σ => ∑ π, f h π σ)
    (fun h _ => ContDiff.sum fun π _ => hs h π) (fun h hh =>
      norm_iteratedFDeriv_sum_le Finset.univ (f h) (fun π _ => hs h π) fun π _ =>
        (norm_iteratedFDeriv_pathHolonomy_le X hX le_top (fun x i r _ => hB x i r) _ _).trans (hM h hh π))
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ a)).trans_eq ?_
  have hcard : (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) = 24 := by simp [Fintype.card_perm, Nat.factorial]
  rw [Finset.card_univ, GeneratorMeans.card_centredCube_real hL, hcard]
  have : (0 : ℝ) < F.blockSide := by exact_mod_cast hL.pos
  dsimp [a]; field_simp

end Contour

end YangMills.Construction.ColdStepAtMirrorFrames.HolonomyCalculus

namespace YangMills.Construction.ColdStepAtMirrorFrames.ChartedContourAverage
open BlockAverages HolonomyCalculus
open NormedSpace (exp)
open scoped Classical

open HolonomyCalculus.Exponential

variable {F : BlockFrame}

private abbrev bondCoordinate (x : F.Site F.depth) (i : Fin 4) : StepVariable (finiteCells F) →L[ℝ] ℍ[ℝ] :=
  imaginaryQuaternions.subtypeL.comp (stepCoordinateMap (finiteCells F) x i)

private theorem norm_bondCoordinate_le (x : F.Site F.depth) (i : Fin 4) : ‖bondCoordinate x i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ζ => ?_
  rw [one_mul]; exact ChartShift.norm_stepCoordinates_le ζ (norm_le_pi_norm ζ) (norm_nonneg _) x i

private abbrev perturbedField (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (ζ : StepVariable (finiteCells F)) : F.GaugeField F.depth :=
  chartedField (fun x i => w x i + stepCoordinates ζ x i) V

private theorem perturbedField_contDiff_and_bounds
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (p : StepVariable (finiteCells F))
    (hp : ∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2 + stepCoordinates p b.1 b.2‖ ≤ 1)
    (x : F.Site F.depth) (i : Fin 4) : ContDiff ℝ ω (fun ζ => ((perturbedField w V ζ x i : UnitQuaternion) : ℍ[ℝ])) ∧
      ∀ r, ‖iteratedFDeriv ℝ r (fun ζ => ((perturbedField w V ζ x i : UnitQuaternion) : ℍ[ℝ])) p‖ ≤ expDerivBound r := by
  -- Off the chord set the same representation works, with zero displacement.
  obtain ⟨z, v, hz, hv⟩ : ∃ (z : imaginaryQuaternions) (v : UnitQuaternion), ‖z + stepCoordinates p x i‖ ≤ 1 ∧ ∀ ζ,
        perturbedField w V ζ x i = expUnit (z + stepCoordinates ζ x i) * v := by
    by_cases hb : (x, i) ∈ chordBonds (finiteCells F)
    · have ht := (Finset.mem_filter.mp hb).2
      exact ⟨w x i, if IsCrossingBond (x, i) then V (enclosingCell x) i else 1, hp (x, i) hb,
        fun ζ => by simp [perturbedField, chartedField, ht, mul_ite]⟩
    · refine ⟨0, chartedField w V x i, by simp [stepCoordinates, hb], fun ζ => ?_⟩
      simp [perturbedField, chartedField, stepCoordinates, hb, expUnit_at_zero]
  let R := (Unitary.mulRight ℝ v).toLinearIsometry
  let f := fun ζ => exp ((z : ℍ[ℝ]) + bondCoordinate x i ζ)
  have hs : ContDiff ℝ ω f := contDiff_quaternionExp.comp (contDiff_const.add (bondCoordinate x i).contDiff)
  have he : (fun ζ => ((perturbedField w V ζ x i : UnitQuaternion) : ℍ[ℝ])) = R ∘ f := funext fun ζ => by
    exact congrArg (fun q : UnitQuaternion => (q : ℍ[ℝ])) (hv ζ)
  rw [he]; refine ⟨R.contDiff.comp hs, fun j => ?_⟩
  rw [R.norm_iteratedFDeriv_comp_left (i := j) (x := p) hs.contDiffAt le_top]
  have h := norm_exp_add_le (z : ℍ[ℝ]) _ (norm_bondCoordinate_le x i) p j; rw [one_pow, mul_one] at h
  exact h.trans ((exists_expDerivBound j).choose_spec.2 ((z : ℍ[ℝ]) + bondCoordinate x i p) hz)

theorem chartedContourAverageSmooth : ∀ L : ℕ, Odd L → ∃ C : ℝ, 0 < C ∧ AverageDerivBound L C := fun L hL => by
  let M := holonomyBoundUpTo expDerivBound (5 * L)
  let C := 1 + |M 1| + |M 2|
  refine ⟨C, by unfold C; positivity, fun F w V c p hF _ hp => ?_⟩
  subst L; let X := perturbedField w V
  have hX (x i) := perturbedField_contDiff_and_bounds w V p hp x i
  have hs : ContDiff ℝ ω (chartedContourAverage w V c) := contDiff_contourAverage X (fun x i => (hX x i).1) c
  have hb (r : ℕ) : ‖iteratedFDeriv ℝ r (chartedContourAverage w V c) p‖ ≤ M r :=
    norm_iteratedFDeriv_contourAverage_le X hL (fun x i => (hX x i).1)
      (fun j => zero_le_one.trans (exists_expDerivBound j).choose_spec.1) p (fun x i => (hX x i).2) c r
  have hb1 : M 1 ≤ C := by dsimp [C]; linarith [le_abs_self (M 1), abs_nonneg (M 2)]
  have hb2 : M 2 ≤ C := by dsimp [C]; linarith [le_abs_self (M 2), abs_nonneg (M 1)]
  refine ⟨hs.of_le le_top, fun u v => ⟨?_, ?_⟩⟩
  · have h := (hb 1).trans hb1; rw [norm_iteratedFDeriv_one] at h
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · have h := (hb 2).trans hb2; rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
    rw [LineCalculus.second_fderiv_apply_const (hs.contDiffAt.of_le le_top), mul_right_comm C]
    exact (ContinuousLinearMap.le_opNorm₂ _ v u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _))

end YangMills.Construction.ColdStepAtMirrorFrames.ChartedContourAverage
end
open scoped Classical
noncomputable section
namespace YangMills.Construction.ColdStepAtMirrorFrames
open BlockAverages
open scoped Quaternion
variable {F : BlockFrame}
def perturbedHolonomy {j k : ℕ} (W : F.GaugeField j) (x : F.Site j) (l : List PathStep)
    (c : Fin k → F.Site j × Fin 4) (X : Fin k → imaginaryQuaternions) (τ : Fin k → ℝ) : ℍ[ℝ] :=
  ((pathHolonomy (leftTranslate (bondSpread c X τ) W) x l : UnitQuaternion) : ℍ[ℝ])

section
variable {k : ℕ}
def shiftedCoords (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions) (σ : Fin k → ℝ) :
    F.Site F.depth → Fin 4 → imaginaryQuaternions := fun x i => w x i + ∑ l, σ l • ξ l x i
def translatedTop (V : F.GaugeField F.top) (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions)
    (σ : Fin k → ℝ) : F.GaugeField F.top := leftTranslate (fun y i => ∑ l, σ l • μ l y i) V
def translatedChart (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (ξ : Fin k →
    F.Site F.depth → Fin 4 → imaginaryQuaternions) (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions)
    (σ : Fin k → ℝ) : F.GaugeField F.depth := chartedField (shiftedCoords w ξ σ) (translatedTop V μ σ)
theorem translatedChart_at_zero (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top)
    (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) : translatedChart w V ξ μ 0 = chartedField w V := by
  have e1 : shiftedCoords w ξ 0 = w := funext fun x => funext fun i => by simp [shiftedCoords]
  have e2 : translatedTop V μ 0 = V := funext fun y => funext fun i => by
    simp [translatedTop, leftTranslate, expUnit_at_zero]
  rw [translatedChart, e1, e2]
def ParameterMovesBond (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) (l : Fin k) (b : F.Site F.depth × Fin 4) : Prop :=
  ξ l b.1 b.2 ≠ 0 ∨ (IsCrossingBond b ∧ μ l (enclosingCell b.1) b.2 ≠ 0)
end
def MinimalOfCriticalJet : Prop := ∀ (F : BlockFrame) (a lam ρ σ : ℝ) (S : Finset F.Cell) (V : F.GaugeField F.top)
    (w₀ w₁ : F.Site F.depth → Fin 4 → imaginaryQuaternions), 0 ≤ a → 0 < lam →
    (∀ b : F.Site F.depth × Fin 4, b ∈ innerBonds S F.depth) → HasCoerciveHessian a lam ρ σ S V →
    (∀ b, b ∉ chordBonds S → w₀ b.1 b.2 = 0) → (∀ b, b ∉ chordBonds S → w₁ b.1 b.2 = 0) →
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (∀ b ∈ chordBonds S, ‖w₀ b.1 b.2 + τ • (w₁ b.1 b.2 - w₀ b.1 b.2)‖ ≤ ρ) ∧
      IsCold S F.depth σ (chartedField (fun x i => w₀ x i + τ • (w₁ x i - w₀ x i)) V)) →
    (∀ c ∈ innerBonds S F.top, blockFit (chartedField w₀ V) V c = 0) →
    HasFDerivAt (formComposition (innerBonds S F.depth) (minimalAction a S F.depth) (chartedField w₀ V))
      (0 : (↥(innerBonds S F.depth) → imaginaryQuaternions) →L[ℝ] ℝ) 0 →
    blockEnergy a S F.depth (chartedField w₀ V) V ≤ blockEnergy a S F.depth (chartedField w₁ V) V

def FirstDerivVanishesAtUniform : Prop := ∀ (F : BlockFrame) (j : ℕ) (G : F.GaugeField j → ℝ)
    (s : ℝ) (c : Fin 1 → F.Site j × Fin 4) (X : Fin 1 → imaginaryQuaternions),
    0 < s → (∀ (W : F.GaugeField j) (γ : F.Site j → UnitQuaternion), IsSmallCurvature s W →
    G (gaugeTransform γ W) = G W) → AreUnitVectors X → bondDeriv G (uniformField F j) c X = 0

def SecondDerivGradientInvariant : Prop :=
  ∀ (F : BlockFrame) (j : ℕ) (T : Finset (F.Site j × Fin 4)) (G : F.GaugeField j → ℝ) (s : ℝ)
    (X₀ X₁ : imaginaryQuaternions) (φ₀ φ₁ : F.Site j → ℝ) (a₀ a₁ : F.Site j → Fin 4 → ℝ),
    (∀ b, b ∈ T) → (∀ i, F.period j i ≠ 0) → 0 < s → ContDiffThreeAlongBonds G (uniformField F j) →
    (∀ (W : F.GaugeField j) (γ : F.Site j → UnitQuaternion), IsSmallCurvature s W → G (gaugeTransform γ W) = G W) →
    ‖X₀‖ = 1 → ‖X₁‖ = 1 → ∑ b ∈ T, ∑ b' ∈ T, bondDeriv G (uniformField F j) ![b, b'] ![X₀, X₁] *
        (a₀ b.1 b.2 + (φ₀ b.1 - φ₀ (b.1 + unitStep j b.2))) * (a₁ b'.1 b'.2 + (φ₁ b'.1 - φ₁ (b'.1 + unitStep j b'.2))) =
      ∑ b ∈ T, ∑ b' ∈ T, bondDeriv G (uniformField F j) ![b, b'] ![X₀, X₁] * a₀ b.1 b.2 * a₁ b'.1 b'.2

def ExpDecaySumBounded : Prop := ∀ γ : ℝ, 0 < γ → ∃ S : ℝ, 0 < S ∧ ∀ (F : BlockFrame)
    (j : ℕ) (y : F.Site j) (A : Finset (F.Site j)), ∑ z ∈ A, Real.exp (-(γ * siteSupDist y z)) ≤ S

def TranslatedChartCompositeBound : Prop := ∃ C : ℕ → ℕ → ℝ, (∀ k M, 0 ≤ C k M) ∧
    ∀ (F : BlockFrame) (f : F.GaugeField F.depth → ℝ) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (V : F.GaugeField F.top) (k : ℕ)
      (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions) (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions)
      (J : Fin k → Finset (F.Site F.depth × Fin 4)) (M : ℕ) (N : ℝ),
      (∀ i, F.period F.depth i ≠ 0) → (∀ l b, ParameterMovesBond ξ μ l b → b ∈ J l) →
      (∀ (n : ℕ) (b : Fin n → F.Site F.depth × Fin 4) (X : Fin n → imaginaryQuaternions),
        AnalyticAt ℝ (fun τ : Fin n → ℝ => f (leftTranslate (bondSpread b X τ) (chartedField w V))) 0) →
      AnalyticAt ℝ (fun σ : Fin k → ℝ => f (translatedChart w V ξ μ σ)) 0 ∧
      ((∀ b : F.Site F.depth × Fin 4, ‖w b.1 b.2‖ ≤ 1 ∨ IsAxialTreeBond b) →
        (∀ l (b : F.Site F.depth × Fin 4), ‖ξ l b.1 b.2‖ ≤ 1) → (∀ l y i, ‖μ l y i‖ ≤ 1) →
        (∀ l, (J l).card ≤ M) → 0 ≤ N → 1 ≤ k →
        (∀ (p : ℕ) (b : Fin p → F.Site F.depth × Fin 4) (X : Fin p → imaginaryQuaternions), 1 ≤ p → p ≤ k →
          AreUnitVectors X → (∀ l, ∃ m, b m ∈ J l) → |bondDeriv f (chartedField w V) b X| ≤ N) →
        |iteratedFDeriv ℝ k (fun σ : Fin k → ℝ => f (translatedChart w V ξ μ σ)) 0 fun l => Pi.single l 1| ≤ C k M * N)

def CriticalAtExactFit : Prop := ∀ (F : BlockFrame) (a : ℝ) (S : Finset F.Cell) (k : ℕ) (W : F.GaugeField k)
    (V : F.GaugeField (k + 1)), 0 ≤ a → ContDiffThreeAlongBonds (minimalAction a S (k + 1)) V → minimalAction a S (k +
    1) V = minimalAction a S k W → (∀ c, blockFit W V c = 0) → HasFDerivAt (formComposition (innerBonds S (k + 1))
    (minimalAction a S (k + 1)) V) (0 : (↥(innerBonds S (k + 1)) → imaginaryQuaternions) →L[ℝ] ℝ) 0
def ExistsCutoff : Prop := ∀ ρ : ℝ, 0 < ρ → ∃ p : ℝ → ℝ, IsCutoff ρ p

def HaarGapScaleBounds : Prop := ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E},
    IsCompact K → ∀ (ρ : E → ℝ) (k : ℕ), (∀ z ∈ K, ContDiffAt ℝ k ρ z) → (∀ z ∈ K, 0 < ρ z) → ∃ C : ℝ, 0 <
    C ∧ ∀ A : ℝ, 1 ≤ A → ∀ z ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun w => haarGap (A * ρ w) - haarGap A) z‖ ≤ C

def HaarGapContDiff : Prop := ContDiff ℝ 3 haarGap

section
open MeasureTheory Set
namespace CutoffConstruction
variable (ρ : ℝ)
def cutoffSecondDeriv (u : ℝ) : ℝ := Real.smoothTransition ((u - 5 * ρ / 8) / (ρ / 8)) * ((ρ - u) ^ 4)⁻¹
variable {ρ}
theorem cutoffSecondDeriv_contDiffOn : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cutoffSecondDeriv ρ) (Iio ρ) := by
  unfold cutoffSecondDeriv
  have ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => Real.smoothTransition ((u - 5 * ρ / 8) / (ρ / 8))) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ht.contDiffOn.mul ?_
  exact ContDiffOn.inv (f := fun u : ℝ => (ρ - u) ^ 4) (by fun_prop)
    fun _ hu => pow_ne_zero _ (sub_pos.mpr (Set.mem_Iio.mp hu)).ne'
theorem exists_primitive (hρ : 0 < ρ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Iio ρ))
    (hz : ∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → f u = 0) : ∃ p : ℝ → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p
    (Iio ρ) ∧ (∀ u, 0 ≤ u → u ≤ 5 * ρ / 8 → p u = 0) ∧ ∀ u, u < ρ → HasDerivAt p (f u) u := by
  let p (u : ℝ) := ∫ s in (0 : ℝ)..u, f s
  have hd (u) (hu : u < ρ) : HasDerivAt p (f u) u := by
    have hint : IntervalIntegrable f volume 0 u := by
      apply ContinuousOn.intervalIntegrable; refine hf.continuousOn.mono fun v hv => ?_
      rcases Set.mem_uIcc.mp hv with h | h <;> exact lt_of_le_of_lt h.2 (by assumption)
    exact intervalIntegral.integral_hasDerivAt_right hint (hf.continuousOn.stronglyMeasurableAtFilter isOpen_Iio u hu)
      (hf.continuousOn.continuousAt (Iio_mem_nhds hu))
  refine ⟨p, ?_, @fun u hu hu' => ?_, hd⟩
  · rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
    exact ⟨fun u hu => (hd u hu).differentiableAt.differentiableWithinAt, hf.congr fun u hu => (hd u hu).deriv⟩
  · apply intervalIntegral.integral_zero_ae; refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hu] at hs; exact hz s hs.1.le (hs.2.trans hu')
end CutoffConstruction
open CutoffConstruction in
theorem existsCutoff_holds : ExistsCutoff := fun ρ hρ => by
  obtain ⟨q, hq, hq0, hq'⟩ := exists_primitive hρ (cutoffSecondDeriv ρ)
    cutoffSecondDeriv_contDiffOn (fun _ _ hu => by
      rw [cutoffSecondDeriv, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity : 0 ≤ ρ / 8)), zero_mul])
  obtain ⟨p, hp, hp0, hp'⟩ := exists_primitive hρ q hq hq0
  have hs := hp.mono (show Ico 0 ρ ⊆ Iio ρ from fun _ hu => hu.2)
  refine ⟨p, hp0, hs, ?_, 3 * ρ / 4, by linarith, fun u h1 h2 => ?_⟩
  · refine convexOn_of_hasDerivWithinAt2_nonneg (f' := q) (f'' := cutoffSecondDeriv ρ)
      (convex_Ico 0 ρ) hs.continuousOn ?_ ?_ ?_
      <;> rw [interior_Ico]
    · exact fun u hu => (hp' u hu.2).hasDerivWithinAt
    · exact fun u hu => (hq' u hu.2).hasDerivWithinAt
    · intro u _
      exact mul_nonneg (Real.smoothTransition.nonneg _) (inv_nonneg.mpr (by positivity : 0 ≤ (ρ - u) ^ 4))
  · have e : deriv p =ᶠ[nhds u] q := by
      filter_upwards [Iio_mem_nhds h2] with v hv using (hp' v hv).deriv
    rw [e.deriv_eq, (hq' u h2).deriv, cutoffSecondDeriv, Real.smoothTransition.one_of_one_le, one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
end

namespace NormNearOne
variable {P Q R : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R] in
theorem fderiv_fderiv_comp_apply {Φ : Q → R} {T : P → Q} {x : P} (hΦ : ContDiffAt ℝ 3 Φ (T x))
    (hT : ContDiffAt ℝ 3 T x) (u v : P) : fderiv ℝ (fun ζ => fderiv ℝ (Φ ∘ T) ζ u) x v = fderiv ℝ (fderiv ℝ Φ)
    (T x) (fderiv ℝ T x v) (fderiv ℝ T x u) + fderiv ℝ Φ (T x) (fderiv ℝ (fun ζ => fderiv ℝ T ζ u) x v) := by
  have hf : ContDiffAt ℝ 2 Φ (T x) := hΦ.of_le (by norm_num)
  have ht : ContDiffAt ℝ 2 T x := hT.of_le (by norm_num)
  rw [LineCalculus.second_fderiv_apply_const (hf.comp x ht), LineCalculus.second_fderiv_apply_const ht]
  exact LineCalculus.second_fderiv_of_eventuallyEq_comp Filter.EventuallyEq.rfl hf ht v u
theorem exists_gap_norm_bounds (hs : HaarGapContDiff) (hd : HaarGapScaleBounds) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 2 ≤ A → ∀ z : ℍ[ℝ], 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      let Q := fun q : ℍ[ℝ] => haarGap (A * ‖q‖)
      ContDiffAt ℝ 3 Q z ∧ (∀ u, |fderiv ℝ Q z u| ≤ K * ‖u‖) ∧
        ∀ u v, |fderiv ℝ (fderiv ℝ Q) z u v| ≤ K * ‖u‖ * ‖v‖ := by
  have hc : IsCompact {q : ℍ[ℝ] | 1 / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 1} := by
    refine (isCompact_closedBall (0 : ℍ[ℝ]) 1).of_isClosed_subset ?_ (fun ⦃q⦄ hq => by simpa using hq.2)
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hp (q : ℍ[ℝ]) (hq : 1 / 2 ≤ ‖q‖) : ContDiffAt ℝ 3 norm q := contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith))
  obtain ⟨K, hK, hb⟩ := hd hc norm 3 (fun q hq => hp q hq.1) (fun _ hq => lt_of_lt_of_le (by norm_num) hq.1)
  refine ⟨K, hK, fun A hA z hl hu => ?_⟩
  have h := hb A (by linarith) z ⟨hl, hu⟩
  have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  rw [iteratedFDeriv_sub_const_apply le_rfl, norm_iteratedFDeriv_one] at h1
  rw [iteratedFDeriv_sub_const_apply (by norm_num), show (2 : ℕ) = 1 + 1 from rfl,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
  exact ⟨(show ContDiff ℝ 3 haarGap from hs).contDiffAt.comp z (contDiffAt_const.mul (hp z hl)),
    fun u => ContinuousLinearMap.le_of_opNorm_le _ h1 u,
    fun u v => (ContinuousLinearMap.le_opNorm₂ _ u v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _))⟩

theorem haarGapOfNormNearOne_of_contDiff_of_derivBound (hs : HaarGapContDiff)
    (hd : HaarGapScaleBounds) : HaarGapOfNormNearOne := by
  obtain ⟨K, hK, h⟩ := exists_gap_norm_bounds hs hd; refine ⟨K, hK, fun P _ _ M p A hA hM hl hu => ?_⟩
  let Q := fun q : ℍ[ℝ] => haarGap (A * ‖q‖)
  obtain ⟨hq, h1, h2⟩ := h A hA (M p) hl hu; have hq' : ContDiffAt ℝ 3 Q (M p) := hq
  have hsub : fderiv ℝ (fun z => haarGap (A * ‖M z‖) - haarGap A) = fderiv ℝ (Q ∘ M) :=
    funext fun z => fderiv_sub_const _
  refine ⟨(hq'.comp p hM).sub contDiffAt_const, fun u v => ?_⟩
  rw [hsub, fderiv_comp p (hq'.differentiableAt (by norm_num)) (hM.differentiableAt (by norm_num)),
    ContinuousLinearMap.comp_apply, fderiv_fderiv_comp_apply hq' hM u v]
  refine ⟨h1 _, (abs_add_le _ _).trans ?_⟩; exact (add_le_add (h2 _ _) (h1 _)).trans_eq (by ring)
end NormNearOne
section
variable {k : ℕ}
def ParameterTouchesBond (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) (l : Fin k) (c : F.Site F.top × Fin 4) : Prop :=
  μ l c.1 c.2 ≠ 0 ∨ ∃ b : F.Site F.depth × Fin 4,
    (enclosingCell b.1 = c.1 ∨ enclosingCell b.1 = c.1 + unitStep F.top c.2) ∧ ParameterMovesBond ξ μ l b
def BlockFitAnalyticAlongTranslates : Prop := ∀ L : ℕ, Odd L → ∃ C : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ C k j) ∧
    ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (k : ℕ)
      (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
      (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions) (c : F.Site F.top × Fin 4),
      F.blockSide = L → (∀ i, 2 ≤ F.extent i) → (∀ b ∈ chordBonds (finiteCells F), ‖w b.1 b.2‖ ≤ 1 / (64 * (L : ℝ))) →
      AnalyticAt ℝ (fun σ : Fin k → ℝ => blockFit (translatedChart w V ξ μ σ) (translatedTop V μ σ) c) 0 ∧
      ((∀ l (b : F.Site F.depth × Fin 4), ‖ξ l b.1 b.2‖ ≤ 1) → (∀ l y i, ‖μ l y i‖ ≤ 1) →
        ∀ (j : ℕ) (v : Fin j → Fin k → ℝ), (∀ m, ‖v m‖ ≤ 1) →
          |iteratedFDeriv ℝ j (fun σ : Fin k → ℝ => blockFit (translatedChart w V ξ μ σ) (translatedTop V μ σ) c) 0 v| ≤ C k j) ∧
      ∀ σ σ' : Fin k → ℝ, (∀ l, ParameterTouchesBond ξ μ l c → σ l = σ' l) →
        blockFit (translatedChart w V ξ μ σ) (translatedTop V μ σ) c =
          blockFit (translatedChart w V ξ μ σ') (translatedTop V μ σ') c
end
private theorem analyticAt_blockEnergy_coarse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (a : ℝ) (S : Finset F.Cell) (W : F.GaugeField k) (V : E → F.GaugeField (k + 1))
    (hV : RunningCouplingSlope.IsAnalyticFieldFamily V 0) : AnalyticAt ℝ (fun u => blockEnergy a S k W (V u)) 0 := by
  unfold blockEnergy
  refine analyticAt_const.add (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun c _ => ?_))
  have havg : AnalyticAt ℝ (fun _ : E => contourAverage W c) 0 := analyticAt_const
  have hinv := RunningCouplingSlope.analyticAt_quat_star (hV c.1 c.2)
  simp only [blockFit, RunningCouplingSlope.coe_inv_unitQuaternion]
  exact analyticAt_const.sub (RunningCouplingSlope.analyticAt_quat_re (havg.mul hinv))

theorem criticalAtExactFit (hjet : FormCompositionJet) : CriticalAtExactFit := by
  intro F a S k W V ha hsm hval hfit; set B := innerBonds S (k + 1) with hB
  set H := formComposition B (minimalAction a S (k + 1)) V with hH
  have hcd : ContDiffAt ℝ 3 H 0 := (hjet ℝ F (k + 1) B (minimalAction a S (k + 1)) V hsm).1
  have hfd : HasFDerivAt H (fderiv ℝ H 0) 0 := (hcd.differentiableAt (by norm_num)).hasFDerivAt
  -- The energy with W held fixed touches the minimum from above.
  -- The fit term vanishes at zero, so both functions have the same zero derivative.
  let V' (A : ↥B → imaginaryQuaternions) := leftTranslate (extendByZero A) V
  let T := fun A => blockEnergy a S k W (V' A)
  have hT : AnalyticAt ℝ T 0 := analyticAt_blockEnergy_coarse a S W V' (leftTranslate_analytic B V)
  have hz : V' 0 = V := by funext y i; simp [V', leftTranslate, extendByZero, expUnit_at_zero]
  have ht0 : T 0 = minimalAction a S k W := by
    unfold T blockEnergy; rw [hz, Finset.sum_eq_zero (fun c _ => hfit c), mul_zero, add_zero]
  have htmin : IsLocalMin T 0 := by
    filter_upwards with A
    rw [ht0]; exact le_add_of_nonneg_right (mul_nonneg ha (MinimalChain.sum_blockFit_nonneg S k W (V' A)))
  have hmax : IsLocalMax (H - T) 0 := by
    filter_upwards with A
    change minimalAction a S (k + 1) (V' A) - T A ≤ minimalAction a S (k + 1) (V' 0) - T 0
    rw [hz, ht0, hval, sub_self, sub_nonpos]
    obtain ⟨W', he, hle⟩ := (BlockAverages.minimalChainExistence F a S ha).2.2.1 k (V' A)
    exact he.ge.trans (hle W)
  have ht := hT.differentiableAt.hasFDerivAt; have he := sub_eq_zero.mp (hmax.hasFDerivAt_eq_zero (hfd.sub ht))
  rwa [he, htmin.hasFDerivAt_eq_zero ht] at hfd

theorem ExpDecaySum.expDecaySumBounded_holds : ExpDecaySumBounded := fun γ hγ => by
  refine ⟨CellDistanceSums.expCellCount (γ / 2), CellDistanceSums.expCellCount_pos (half_pos hγ), ?_⟩
  intro F j Y W
  have hdist (Z : F.Site j) : siteSupDist Y Z = siteSupDist Z Y := by
    exact Finset.sup_congr rfl fun i _ => by rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  simp_rw [hdist]; unfold CellDistanceSums.expCellCount; rw [show γ / 2 / 2 = γ / 4 by ring]
  simpa only [siteSupDist, neg_mul] using
    CellDistanceSums.sum_exp_coordinateSupDist_le (period := F.period j) hγ W Y
      (CellDistanceSums.sum_exp_neg_abs_le (by positivity : 0 < γ / 4))

open scoped ContDiff
open NormedSpace
namespace TranslatedChartBounds
open HolonomyCalculus.Exponential
variable {k : ℕ}
-- For each number of parameters the admissible link data form a compact family.
-- Differentiating a single joint function controls all links by restriction.
private abbrev LinkData (k : ℕ) :=
  imaginaryQuaternions × (Fin k → imaginaryQuaternions) × (Fin k → imaginaryQuaternions) × ℍ[ℝ]
private def jointLink (k : ℕ) (p : (Fin k → ℝ) × LinkData k) : ℍ[ℝ] := exp (imaginaryQuaternions.subtypeL
    (p.2.1 + ∑ l, p.1 l • p.2.2.1 l)) * (exp (imaginaryQuaternions.subtypeL (∑ l, p.1 l • p.2.2.2.1 l)) * p.2.2.2.2)
private theorem smoothJointLink (k : ℕ) : ContDiff ℝ ω (jointLink k) := by
  unfold jointLink
  refine ContDiff.mul (contDiff_quaternionExp.comp ?_) (ContDiff.mul (contDiff_quaternionExp.comp ?_) ?_)
  all_goals fun_prop

private def link (w : imaginaryQuaternions) (u v : Fin k → imaginaryQuaternions) (g : UnitQuaternion) (σ : Fin k →
    ℝ) : ℍ[ℝ] := ((expUnit (w + ∑ l, σ l • u l) * (expUnit (∑ l, σ l • v l) * g) : UnitQuaternion) : ℍ[ℝ])
private theorem linkBounds : ∃ D : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ D k j) ∧ ∀ k (w : imaginaryQuaternions)
    (u v : Fin k → imaginaryQuaternions) (g : UnitQuaternion), ContDiff ℝ ω (link w u v g) ∧
    (‖w‖ ≤ 1 → (∀ l, ‖u l‖ ≤ 1) → (∀ l, ‖v l‖ ≤ 1) → ∀ j, ‖iteratedFDeriv ℝ j (link w u v g) 0‖ ≤ D k j) := by
  have bound (k j : ℕ) := ScaleDerivatives.exists_bound_on_affine_slices (G := Fin k → ℝ) (f := jointLink k) (n := j)
    (isCompact_closedBall (0 : (Fin k → ℝ) × LinkData k) 1) (fun _ _ => (smoothJointLink k).contDiffAt.of_le le_top)
  choose D hD h using bound
  refine ⟨D, fun k j => (hD k j).le, fun k w u v g => ?_⟩
  let z : LinkData k := (w, u, v, (g : ℍ[ℝ]))
  let A := (ContinuousAffineMap.id ℝ (Fin k → ℝ)).prod (ContinuousAffineMap.const ℝ (Fin k → ℝ) z)
  change ContDiff ℝ ω (fun σ : Fin k → ℝ => jointLink k (σ, z)) ∧ _
  refine ⟨(smoothJointLink k).comp (contDiff_prodMk_left z), fun hw hu hv j =>
    h k j A 0 ?_ (ContinuousLinearMap.norm_inl_le_one ℝ _ _) j le_rfl⟩
  change ((0 : Fin k → ℝ), z) ∈ Metric.closedBall (0 : (Fin k → ℝ) × LinkData k) 1
  simp only [Metric.mem_closedBall, dist_zero_right, z, Prod.norm_def, norm_zero, norm_coe_unitQuaternion]
  exact max_le zero_le_one (max_le hw (max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 hu)
    (max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 hv) le_rfl)))
theorem sum_smul_congr_of_support (ν : Fin k → imaginaryQuaternions) {σ σ' : Fin k → ℝ}
    (h : ∀ l, ν l ≠ 0 → σ l = σ' l) : ∑ l, σ l • ν l = ∑ l, σ' l • ν l :=
  Finset.sum_congr rfl fun l _ => by
    by_cases hl : ν l = 0
    · simp [hl]
    · rw [h l hl]
end TranslatedChartBounds
open TranslatedChartBounds in
theorem translatedChartAnalytic_holds : ∃ D : ℕ → ℕ → ℝ, (∀ k j, 0 ≤ D k j) ∧
      ∀ (F : BlockFrame) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) (k : ℕ)
        (ξ : Fin k → F.Site F.depth → Fin 4 → imaginaryQuaternions)
        (μ : Fin k → F.Site F.top → Fin 4 → imaginaryQuaternions),
        (∀ (y : F.Site F.top) (i : Fin 4),
          ContDiff ℝ ω (fun σ : Fin k → ℝ => ((translatedTop V μ σ y i : UnitQuaternion) : ℍ[ℝ])) ∧
          ((∀ l, ‖μ l y i‖ ≤ 1) → ∀ j,
            ‖iteratedFDeriv ℝ j (fun σ : Fin k → ℝ => ((translatedTop V μ σ y i : UnitQuaternion) : ℍ[ℝ])) 0‖
              ≤ D k j)) ∧
        ∀ (x : F.Site F.depth) (i : Fin 4),
          ContDiff ℝ ω (fun σ : Fin k → ℝ => ((translatedChart w V ξ μ σ x i : UnitQuaternion) : ℍ[ℝ])) ∧
          (‖w x i‖ ≤ 1 ∨ IsAxialTreeBond (x, i) → (∀ l, ‖ξ l x i‖ ≤ 1) → (∀ l, ‖μ l (enclosingCell x) i‖ ≤ 1) →
            ∀ j, ‖iteratedFDeriv ℝ j
              (fun σ : Fin k → ℝ => ((translatedChart w V ξ μ σ x i : UnitQuaternion) : ℍ[ℝ])) 0‖ ≤ D k j) ∧
          ∀ σ σ' : Fin k → ℝ, (∀ l, ParameterMovesBond ξ μ l (x, i) → σ l = σ' l) →
            translatedChart w V ξ μ σ x i = translatedChart w V ξ μ σ' x i := by
  obtain ⟨D, hD, bound⟩ := linkBounds; unfold link at bound
  refine ⟨D, hD, fun F w V k ξ μ => ?_⟩
  have hz : ∀ l : Fin k, ‖(0 : Fin k → imaginaryQuaternions) l‖ ≤ 1 := by simp
  constructor
  · intro y i; obtain ⟨hs, hb⟩ := bound k 0 0 (fun l => μ l y i) (V y i)
    simpa only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
      expUnit_at_zero, one_mul, translatedTop, leftTranslate] using
      And.intro hs (hb (by simp) hz)
  intro x i; let u := fun l => ξ l x i
  let v := fun l => μ l (enclosingCell x) i
  have same (σ σ' : Fin k → ℝ) (h : ∀ l, ParameterMovesBond ξ μ l (x, i) → σ l = σ' l) :
      translatedChart w V ξ μ σ x i = translatedChart w V ξ μ σ' x i := by
    have hu := sum_smul_congr_of_support u (σ := σ) (σ' := σ') fun l hl => h l (.inl hl)
    unfold translatedChart chartedField shiftedCoords; rw [hu]
    by_cases hc : IsCrossingBond (x, i)
    · have hv := sum_smul_congr_of_support v (σ := σ) (σ' := σ') fun l hl => h l (.inr ⟨hc, hl⟩)
      simp only [if_pos hc, translatedTop, leftTranslate]; rw [hv]
    · simp only [if_neg hc, u]
  by_cases hc : IsCrossingBond (x, i)
  · obtain ⟨hs, hb⟩ := bound k (w x i) u v (V (enclosingCell x) i)
    refine ⟨?_, fun hw hu hv => ?_, same⟩
    · simpa only [translatedChart, chartedField, if_pos hc] using! hs
    · simpa only [translatedChart, chartedField, if_pos hc] using! hb (hw.resolve_right fun h => h.1 hc) hu hv
  by_cases ht : IsAxialTreeBond (x, i)
  · obtain ⟨hs, hb⟩ := bound k 0 0 0 1
    refine ⟨?_, fun _ _ _ => ?_, same⟩ <;>
      simp only [translatedChart, chartedField, if_neg hc, if_pos ht]
    · exact contDiff_const
    · simpa [expUnit_at_zero] using hb (by simp) hz hz
  obtain ⟨hs, hb⟩ := bound k (w x i) u 0 1
  refine ⟨?_, fun hw hu _ => ?_, same⟩
  · simpa [translatedChart, chartedField, hc, ht, shiftedCoords, expUnit_at_zero, u] using hs
  · simpa [translatedChart, chartedField, hc, ht, shiftedCoords, expUnit_at_zero, u] using
      hb (hw.resolve_right ht) hu hz

namespace HolonomyDerivatives
open TranslatedChartBounds
variable {lev k : ℕ}

def linkBound : ℕ → ℕ → ℝ := linkBounds.choose
theorem linkBound_nonneg (k j : ℕ) : 0 ≤ linkBound k j := linkBounds.choose_spec.1 k j

theorem bondSpread_link (W : F.GaugeField lev) (c : Fin k → F.Site lev × Fin 4)
    (X : Fin k → imaginaryQuaternions) (x : F.Site lev) (i : Fin 4) : ContDiff ℝ ω (fun τ =>
    ((leftTranslate (bondSpread c X τ) W x i : UnitQuaternion) : ℍ[ℝ])) ∧ ((∀ l, ‖X l‖ ≤ 1) → ∀ j, ‖iteratedFDeriv ℝ j
    (fun τ => ((leftTranslate (bondSpread c X τ) W x i : UnitQuaternion) : ℍ[ℝ])) 0‖ ≤ linkBound k j) := by
  let v := fun l => if c l = (x, i) then X l else 0
  obtain ⟨hs, hb⟩ := linkBounds.choose_spec.2 k 0 0 v (W x i)
  have he : (fun τ => ((leftTranslate (bondSpread c X τ) W x i : UnitQuaternion) : ℍ[ℝ])) =
      link 0 0 v (W x i) := funext fun τ => by
    simp only [link, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero,
      expUnit_at_zero, one_mul, leftTranslate, bondSpread, v, smul_ite]
  rw [he]; refine ⟨hs, fun hX => hb (by simp) (by simp) (fun l => ?_)⟩
  dsimp only [v]; split_ifs
  · exact hX l
  · simp

abbrev holonomyBound (k : ℕ) : ℕ → ℕ → ℝ := HolonomyCalculus.pathBound (linkBound k)

theorem perturbedHolonomy_analytic (W : F.GaugeField lev) (c : Fin k → F.Site lev × Fin 4) (X : Fin k →
    imaginaryQuaternions) (l : List PathStep) (x : F.Site lev) : ContDiff ℝ ω (perturbedHolonomy W x l c X) ∧
    ((∀ i, ‖X i‖ ≤ 1) → ∀ j, ‖iteratedFDeriv ℝ j (perturbedHolonomy W x l c X) 0‖ ≤ holonomyBound k l.length j) := by
  let U := fun τ => leftTranslate (bondSpread c X τ) W
  have hu := fun y i => (bondSpread_link W c X y i).1
  exact ⟨HolonomyCalculus.contDiff_pathHolonomy U hu l x, fun hX j =>
    HolonomyCalculus.norm_iteratedFDeriv_pathHolonomy_le U hu le_top
      (fun y i r _ => (bondSpread_link W c X y i).2 hX r) l x⟩

theorem bondSpread_update (c : Fin k → F.Site lev × Fin 4) (X : Fin k → imaginaryQuaternions)
    (i : Fin k) (τ : Fin k → ℝ) (s : ℝ) (y : F.Site lev) (d : Fin 4) (h : c i ≠ (y, d)) :
    bondSpread c X (Function.update τ i s) y d = bondSpread c X τ y d := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases (open Classical in Decidable.em (l = i)) with rfl | hl
  · simp [h]
  · simp [Function.update_of_ne hl]
end HolonomyDerivatives
end YangMills.Construction.ColdStepAtMirrorFrames
end
