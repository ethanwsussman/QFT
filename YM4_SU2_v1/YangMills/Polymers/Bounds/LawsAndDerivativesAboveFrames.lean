import YangMills.Polymers.Frames.CutoffsAtAColdStep
noncomputable section
open MeasureTheory

namespace YangMills.Construction
noncomputable section
open BlockAverages ColdStepAtMirrorFrames
namespace Interpolation
variable {F : BlockFrame}
def runningMax (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => max (runningMax e j) (e (j + 1))
structure HasBoundedDerivatives (L t n₀ : ℕ) (σ δ : ℝ) (k : ℕ) (e : ℕ → ℝ) (f : LocalFamily) : Prop where
  smooth : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth), IsSmallCurvature σ W →
    ∀ (j : ℕ) (c : Fin j → F.Site F.depth × Fin 4) (X : Fin j → imaginaryQuaternions),
      ContDiffAt ℝ k (fun τ : Fin j → ℝ => f F y (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) W)) 0
  gauge_invariant : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth)
    (γ : F.Site F.depth → UnitQuaternion), IsSmallCurvature σ W → f F y (gaugeTransform γ W) = f F y W
  decay : ∀ F, IsCubicTorusAbove L t n₀ F → ∀ (y : F.Site F.depth) (W : F.GaugeField F.depth) (j : ℕ)
    (c : Fin j → F.Site F.depth × Fin 4) (X : Fin j → imaginaryQuaternions), IsSmallCurvature σ W → 1 ≤ j → j ≤ k →
    AreUnitVectors X → |bondDeriv (f F y) W c X| ≤ e j / torusDecayFactor L δ (bondSpan y c)
open Classical in
def displacedPoint {l : ℕ} (η : StepVariable (finiteCells F)) (b : Fin l → (FrameChordBond F)) (v : Fin l →
    EuclideanSpace ℝ (Fin 3)) (u : Fin l → ℝ) : StepVariable (finiteCells F) := η + ∑ i, Pi.single (b i) (u i • v i)
def jointDisplacement {E : Type} {l j : ℕ} (G : StepVariable (finiteCells F) → F.GaugeField F.top → E)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) (b : Fin l → (FrameChordBond F))
    (v : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions) :
    (Fin (l + j) → ℝ) → E := fun τ => G (displacedPoint η b v fun i => τ (Fin.castAdd j i))
    (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X fun i => τ (Fin.natAdd l i)) V)
def jointMixedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l j : ℕ} (G : StepVariable (finiteCells F) →
    F.GaugeField F.top → E) (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) (b : Fin l →
    (FrameChordBond F)) (v : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j →
    imaginaryQuaternions) : E := iteratedFDeriv ℝ (l + j) (jointDisplacement G η V b v c X) 0 fun i => Pi.single i 1
def chordBondCells {l : ℕ} (b : Fin l → (FrameChordBond F)) : Finset F.Cell :=
  Finset.univ.image fun i => enclosingCell (b i).1.1
def topBondCells {j : ℕ} (c : Fin j → F.Site F.top × Fin 4) : Finset F.Cell := Finset.univ.image fun i => (c i).1
def cellSetDiameter (P : Finset F.Cell) : ℕ := P.sup fun u => P.sup fun w => cellSupDist u w
theorem cellSupDist_le_cellSetDiameter {P : Finset F.Cell} {u v : F.Cell} (hu : u ∈ P) (hv : v ∈ P) :
    cellSupDist u v ≤ cellSetDiameter P := (Finset.le_sup (f := fun v => cellSupDist u v) hv).trans
    (Finset.le_sup (f := fun u => P.sup fun v => cellSupDist u v) hu)
theorem cellSetDiameter_le_of_pairwise {P : Finset F.Cell} {n : ℕ} (h : ∀ u ∈ P, ∀ v ∈ P, cellSupDist u v ≤ n) :
    cellSetDiameter P ≤ n := Finset.sup_le fun u hu => Finset.sup_le fun v hv => h u hu v hv
theorem cellSetDiameter_mono_of_subset {P Q : Finset F.Cell} (h : P ⊆ Q) : cellSetDiameter P ≤ cellSetDiameter Q :=
  cellSetDiameter_le_of_pairwise fun _ hu _ hv => cellSupDist_le_cellSetDiameter (h hu) (h hv)
theorem cellSetDiameter_le_add_of_subset_union (htri : ∀ u v w : F.Cell, cellSupDist u w ≤ cellSupDist u v +
    cellSupDist v w) {P Q R : Finset F.Cell} {z : F.Cell} (hzP : z ∈ P) (hzQ : z ∈ Q) (h : R ⊆ P ∪ Q) :
    cellSetDiameter R ≤ cellSetDiameter P + cellSetDiameter Q := by
  refine cellSetDiameter_le_of_pairwise fun u hu v hv => ?_
  rcases Finset.mem_union.1 (h hu) with h1 | h1 <;> rcases Finset.mem_union.1 (h hv) with h2 | h2
  · exact (cellSupDist_le_cellSetDiameter h1 h2).trans (Nat.le_add_right _ _)
  · exact (htri u z v).trans (add_le_add (cellSupDist_le_cellSetDiameter h1 hzP) (cellSupDist_le_cellSetDiameter hzQ h2))
  · rw [Nat.add_comm]
    exact (htri u z v).trans (add_le_add (cellSupDist_le_cellSetDiameter h1 hzQ) (cellSupDist_le_cellSetDiameter hzP h2))
  · exact (cellSupDist_le_cellSetDiameter h1 h2).trans (Nat.le_add_left _ _)
theorem cellSetDiameter_biUnion_le_of_common_point (htri : ∀ u v w : F.Cell,
    cellSupDist u w ≤ cellSupDist u v + cellSupDist v w) {ι : Type} (s : Finset ι) (Q : ι → Finset F.Cell)
    {z : F.Cell} (hz : ∀ i ∈ s, z ∈ Q i) : cellSetDiameter ({z} ∪ s.biUnion Q) ≤ ∑ i ∈ s, cellSetDiameter (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cellSetDiameter, cellSupDist]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert]; rw [Finset.union_left_comm]
    exact (cellSetDiameter_le_add_of_subset_union htri (hz a (Finset.mem_insert_self a s)) (by simp)
      (fun _ h => h)).trans (Nat.add_le_add_left (ih fun i hi => hz i (Finset.mem_insert_of_mem hi)) _)
theorem bondSpan_le_cellSetDiameter {k : ℕ} {P : Finset F.Cell} {Y : F.Cell} {c : Fin k → F.Site F.top × Fin 4}
    (hY : Y ∈ P) (hc : ∀ l, (c l).1 ∈ P) : bondSpan Y c ≤ cellSetDiameter P :=
  max_le (Finset.sup_le fun l _ => cellSupDist_le_cellSetDiameter hY (hc l))
    (Finset.sup_le fun l _ => Finset.sup_le fun l' _ => cellSupDist_le_cellSetDiameter (hc l) (hc l'))
end Interpolation
end

open BlockAverages ColdStepAtMirrorFrames
namespace Interpolation
variable {F : BlockFrame}
def interpolatedFrame (s a ρA : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) :
    imaginaryQuaternions := (1 - s) • stepFrame true a ρA m b V + s • stepFrame false a ρA m b V
def frameGap (a ρA : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (V : F.GaugeField F.top) : imaginaryQuaternions :=
  stepFrame false a ρA m b V - stepFrame true a ρA m b V
def interpolatedSlope (s a ρA : ℝ) (m : ℕ) (b : F.Site F.depth × Fin 4) (e : imaginaryQuaternions)
    (V : F.GaugeField F.top) : ℝ := chartedSlope a (fun z i => interpolatedFrame s a ρA m (z, i) V) V b e
def interpolatedCoords (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : F.Site F.depth → Fin 4 → imaginaryQuaternions :=
  fun z i => interpolatedFrame s a ρA m (z, i) V + stepCoordinates η z i
def interpolatedField (s a ρA : ℝ) (m : ℕ) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : F.GaugeField F.depth := chartedField (interpolatedCoords s a ρA m V η) V
def interpolatedExpansion (s a ρA : ℝ) (m : ℕ) (f : LocalFamily) (y : F.Site F.depth) (η : StepVariable
    (finiteCells F)) (V : F.GaugeField F.top) : ℝ := subtractTrivial f F y (interpolatedField s a ρA m V η)
open Classical in
def interpolatedBlockExpansion (s a ρA : ℝ) (m : ℕ) (f : LocalFamily) (Y : F.Cell)
    (η : StepVariable (finiteCells F)) (V : F.GaugeField F.top) : ℝ := ∑ y ∈ (sitesOfCells
    (finiteCells F) F.depth).filter (fun y => enclosingCell y = Y), interpolatedExpansion s a ρA m f y η V
def interpolatedExponent (s a ρA x : ℝ) (m : ℕ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) : ℝ :=
  x * (chartedEnergy a (interpolatedCoords s a ρA m V η) V - chartedEnergy a (interpolatedCoords s a ρA m V 0) V) -
    (∑ c ∈ innerBonds (finiteCells F) F.top, haarGapExcess a x (interpolatedField s a ρA m V η) c) -
    (∑ b : FrameChordBond F, haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2))
open Classical in
def interpolatedBlockExponent (s a ρA x : ℝ) (m : ℕ) (Y : F.Cell) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ :=
  x * (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      ∫ v in (0 : ℝ)..1, chartedSlope a (interpolatedCoords s a ρA m V (v • η)) V b.1
        (toImaginary (η b)) else 0) -
    (∑ c ∈ (innerBonds (finiteCells F) F.top).filter (fun c => c.1 = Y),
      haarGapExcess a x (interpolatedField s a ρA m V η) c) -
    (∑ b : FrameChordBond F, if enclosingCell b.1.1 = Y then
      haarLogRatio (interpolatedCoords s a ρA m V η b.1.1 b.1.2) else 0)
def familyLawExponent (s a ρA x : ℝ) (m : ℕ) (φ : LocalFamily) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) : ℝ := interpolatedExponent s a ρA x m V η -
    ∑ y ∈ sitesOfCells (finiteCells F) F.depth, interpolatedExpansion s a ρA m φ y η V
def weightLawExponent (s a ρA lam x : ℝ) (m : ℕ) (τ : ℝ) (V : F.GaugeField F.top) (η : StepVariable (finiteCells F)) :
    ℝ := τ * interpolatedExponent s a ρA x m V η + (1 - τ) * totalQuadratic lam x η
def extendByZero {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι → (FrameChordBond F))
    (Λ : Finset ι) (ζ : BondField ι) : StepVariable (finiteCells F) :=
  fun b => ∑ i ∈ Λ, if j i = b then ζ i else 0
namespace CoordinateExtension
variable {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι → FrameChordBond F) (Λ : Finset ι)
theorem extendByZero_apply_embed (hj : Function.Injective j) (ζ : BondField ι) {i : ι} (hi : i ∈ Λ) :
    extendByZero j Λ ζ (j i) = ζ i := by simp [extendByZero, hj.eq_iff, Finset.sum_ite_eq', hi]
theorem extendByZero_apply_of_forall_ne (ζ : BondField ι) {b : ↥(chordBonds (finiteCells F))}
    (hb : ∀ i ∈ Λ, j i ≠ b) : extendByZero j Λ ζ b = 0 := by
  exact Finset.sum_eq_zero fun i hi => if_neg (hb i hi)
theorem norm_extendByZero_lt (hj : Function.Injective j) {ρ : ℝ} (hρ : 0 < ρ) (ζ : BondField ι)
    (h : ∀ i, ‖ζ i‖ < ρ) (b : ↥(chordBonds (finiteCells F))) : ‖extendByZero j Λ ζ b‖ < ρ := by
  by_cases hb : ∃ i ∈ Λ, j i = b
  · obtain ⟨i, hi, rfl⟩ := hb; rw [extendByZero_apply_embed j Λ hj ζ hi]; exact h i
  · push_neg at hb; rw [extendByZero_apply_of_forall_ne j Λ ζ hb]; simpa using hρ
def extendByZeroCLM : BondField ι →L[ℝ] StepVariable (finiteCells F) :=
  ContinuousLinearMap.pi fun b => ∑ i ∈ Λ, if j i = b then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => BondVector) i else 0
theorem extendByZeroCLM_apply (ζ : BondField ι) : extendByZeroCLM j Λ ζ = extendByZero j Λ ζ := funext fun b => by
  simp only [extendByZeroCLM, extendByZero, ContinuousLinearMap.coe_pi', _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp
theorem extendByZero_single (j : ι → (FrameChordBond F)) (Λ : Finset ι) (i : ι) (v : BondVector) :
    _root_.YangMills.Construction.Interpolation.extendByZero j Λ (Pi.single i v) = if i ∈ Λ then Pi.single (j i) v else 0 := funext fun b => by
  have e (a : ι) : (if j a = b then (Pi.single i v : BondField ι) a else 0) =
      if a = i then (if j i = b then v else 0) else 0 := by
    by_cases ha : a = i <;> simp [ha]
  simp only [extendByZero, e, Finset.sum_ite_eq']
  by_cases hi : i ∈ Λ <;> simp [hi, Pi.single_apply, eq_comm]
theorem bondGradNorm_comp_extendByZero {A : StepVariable (finiteCells F) → ℝ}
    {j : ι → ↥(chordBonds (finiteCells F))} (Λ : Finset ι) {ζ : BondField ι}
    (hd : DifferentiableAt ℝ A (_root_.YangMills.Construction.Interpolation.extendByZero j Λ ζ)) (i : ι) :
    bondGradNorm (fun ζ => A (_root_.YangMills.Construction.Interpolation.extendByZero j Λ ζ)) i ζ =
      if i ∈ Λ then bondGradNorm A (j i) (_root_.YangMills.Construction.Interpolation.extendByZero j Λ ζ) else 0 := by
  have hf : (fun ζ => A (_root_.YangMills.Construction.Interpolation.extendByZero j Λ ζ)) = A ∘ extendByZeroCLM j Λ := funext fun ζ => by
    simp [extendByZeroCLM_apply]
  have hd' : DifferentiableAt ℝ A (extendByZeroCLM j Λ ζ) := by rwa [extendByZeroCLM_apply]
  have hs : (extendByZeroCLM j Λ).comp (ContinuousLinearMap.single ℝ (fun _ : ι => BondVector) i) =
      if i ∈ Λ then ContinuousLinearMap.single ℝ (fun _ : FrameChordBond F => BondVector) (j i) else 0 := by
    refine ContinuousLinearMap.ext fun e => ?_
    by_cases hi : i ∈ Λ <;> simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      extendByZeroCLM_apply, extendByZero_single, hi, if_true, if_false] <;> rfl
  unfold bondGradNorm
  rw [hf, (hd'.hasFDerivAt.comp ζ (extendByZeroCLM j Λ).hasFDerivAt).fderiv, extendByZeroCLM_apply,
    ContinuousLinearMap.comp_assoc, hs]
  split_ifs <;> simp only [ContinuousLinearMap.comp_zero, norm_zero]
end CoordinateExtension

theorem extendByZero_id_univ (ζ : StepVariable (finiteCells F)) :
    extendByZero (id : FrameChordBond F → FrameChordBond F) Finset.univ ζ = ζ := funext fun b => by
  simp [extendByZero, Finset.sum_ite_eq']
def frozenExponent {ι : Type} [Fintype ι] [DecidableEq ι] (lam x : ℝ)
    (j : ι → (FrameChordBond F)) (Λ : Finset ι) (Ψ : StepVariable (finiteCells F) → ℝ) (ζ : BondField ι) : ℝ :=
  Ψ (extendByZero j Λ ζ) + ∑ i ∈ Finset.univ \ Λ, x * lam / 2 * ‖ζ i‖ ^ 2
def MomentBound {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ → ℝ) (Ψ H : BondField ι → ℝ) (q : ℕ) (B : ℝ) : Prop :=
  Integrable (fun η => |H η| ^ q * ballDensity r Ψ η) ∧ ballExpectation r Ψ (fun η => |H η| ^ q) ≤ B ^ q
theorem MomentBound.of_ae_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ℝ → ℝ} {Ψ H g : BondField ι → ℝ} {q : ℕ} {B : ℝ} {μ : Measure (BondField ι)}
    (hmean : ∀ f, ∫ η, f η ∂μ = ballExpectation r Ψ f)
    (hint : ∀ f, Integrable f μ ↔ Integrable fun η => f η * ballDensity r Ψ η)
    (hH : AEStronglyMeasurable H μ) (hg : Integrable g μ) (hle : ∀ᵐ η ∂μ, |H η| ^ q ≤ g η)
    (hB : ballExpectation r Ψ g ≤ B ^ q) : MomentBound r Ψ H q B := by
  have hi : Integrable (fun η => |H η| ^ q) μ :=
    hg.mono' ((hH.norm.pow q).congr (Filter.Eventually.of_forall fun η => by simp))
      (hle.mono fun η hη => (Real.norm_of_nonneg (by positivity)).trans_le hη)
  refine ⟨(hint _).1 hi, ?_⟩
  rw [← hmean]; exact (integral_mono_ae hi hg hle).trans ((hmean _).le.trans hB)
def HasLocalSize {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (r : ℝ → ℝ) (Ψ : BondField ι → ℝ)
    (Cq : ℕ → ℝ) (x κ h : ℝ) (dZ : ι → ℝ) (H : BondField ι → ℝ) : Prop := (∀ η : BondField ι,
    (∀ b, ‖η b‖ < ρ) → DifferentiableAt ℝ H η) ∧ ∃ H₀ : ℝ, ∀ q : ℕ, 1 ≤ q → MomentBound r Ψ (fun η => H η - H₀) q
    (Cq q * h) ∧ ∀ b : ι, MomentBound r Ψ (bondGradNorm H b) q (Cq q * Real.sqrt x * h * Real.exp (-(2 * κ * dZ b)))
end Interpolation
namespace ResponseInTheExpansion
open Interpolation
theorem hasLocalSize_mono {ι : Type} [Fintype ι] [DecidableEq ι] {ρ x κ h h' : ℝ} {r : ℝ → ℝ}
    {Ψ : BondField ι → ℝ} {Cq Cq' : ℕ → ℝ} {dZ : ι → ℝ} {H : BondField ι → ℝ}
    (hCq : ∀ q, |Cq q| ≤ Cq' q) (h0 : 0 ≤ h) (hh : h ≤ h')
    (hs : HasLocalSize ρ r Ψ Cq x κ h dZ H) : HasLocalSize ρ r Ψ Cq' x κ h' dZ H := by
  have hm (G : BondField ι → ℝ) (q : ℕ) (B B' : ℝ) : |B| ≤ B' →
      MomentBound r Ψ G q B → MomentBound r Ψ G q B' := fun h2 h3 => ⟨h3.1, h3.2.trans (by
    calc B ^ q ≤ |B ^ q| := le_abs_self _
      _ = |B| ^ q := abs_pow _ _
      _ ≤ B' ^ q := pow_le_pow_left₀ (abs_nonneg _) h2 _)⟩
  have hCq0 (q) : 0 ≤ Cq' q := (abs_nonneg _).trans (hCq q)
  obtain ⟨h1, H₀, h2⟩ := hs; refine ⟨h1, H₀, fun q hq' => ⟨?_, fun b => ?_⟩⟩
  · refine hm _ _ _ _ ?_ (h2 q hq').1
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul (hCq q) hh h0 (hCq0 q)
  · have hs0 := Real.sqrt_nonneg x; have he := (Real.exp_pos (-(2 * κ * dZ b))).le
    refine hm _ _ _ _ ?_ ((h2 q hq').2 b)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h0, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (hCq q) hs0) hh h0
      (mul_nonneg (hCq0 q) hs0)) he
end ResponseInTheExpansion
end YangMills.Construction
