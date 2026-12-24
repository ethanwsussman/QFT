import YangMills.Response.Frames.ExpansionUnderAGaugeOfTheTopProof
import YangMills.Response.Bounds.ExponentBetweenBoundsProof
noncomputable section
open scoped Quaternion Classical
namespace YangMills.Construction.Interpolation
open BlockAverages ColdStepAtMirrorFrames
open Subfamily (subfamilyMap subfamilyMap_single sum_subfamilyMap_smul)
open Estimates (iteratedFDeriv_proj_apply)
private theorem multilinear_apply_eq_sum_basis {k N : ℕ} (M : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Fin N → ℝ) ℝ) (v : Fin k → Fin N → ℝ) : M v = ∑ n ∈ Fintype.piFinset fun _ : Fin k =>
    (Finset.univ : Finset (Fin N)), (∏ m, v m (n m)) * M fun m => Pi.single (n m) 1 := by
  have hv : v = fun m => ∑ i ∈ (Finset.univ : Finset (Fin N)), v m i • (Pi.single i 1 : Fin N → ℝ) := funext fun m => funext fun i => by
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum_finset]; refine Finset.sum_congr rfl fun n _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
def imaginaryCoordCLM (r : Fin 3) : imaginaryQuaternions →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (imaginaryCoord r)
private theorem sum_imaginaryCoordCLM_smul_basis (w : imaginaryQuaternions) : ∑ r, imaginaryCoordCLM r w •
    BondMoves.imaginaryBasis r = w := BondMoves.LocalReparametrization.sum_imaginaryCoord_smul_basis w
section parameters
variable {F : BlockFrame} {l j : ℕ}
private def topProj (l j : ℕ) : (Fin (l + j) → ℝ) →L[ℝ] (Fin j → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd l i)
theorem topProj_single_castAdd (i : Fin l) : topProj l j (Pi.single (Fin.castAdd j i) 1) = 0 := funext fun i' => by
  have h : Fin.natAdd l i' ≠ Fin.castAdd j i := ne_of_gt (Fin.lt_def.mpr (i.isLt.trans_le (Nat.le_add_right l i'.val)))
  simp [topProj, Pi.single_apply, h]
theorem topProj_single_natAdd (i : Fin j) :
    topProj l j (Pi.single (Fin.natAdd l i) 1) = Pi.single i 1 := funext fun i' => by
  simp [topProj, Pi.single_apply, Fin.natAdd_inj]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private theorem iteratedFDeriv_comp_topProj_eq_zero {H : (Fin j → ℝ) → E} (hH : AnalyticAt ℝ H 0)
    {q : ℕ} (J : Fin q → Fin (l + j)) (e₀ : Fin q) (i : Fin l) (he : J e₀ = Fin.castAdd j i) :
    iteratedFDeriv ℝ q (H ∘ topProj l j) 0 (fun e => Pi.single (J e) 1) = 0 := by
  rw [FlowDerivative.iteratedFDeriv_comp_clm_zero H _ q hH.contDiffAt]
  exact ContinuousMultilinearMap.map_coord_zero _ e₀ (by rw [he, topProj_single_castAdd])
end parameters
section coordinates
variable {F : BlockFrame} {l j : ℕ} (fr : F.Site F.depth × Fin 4 → F.GaugeField F.top → imaginaryQuaternions)
  (V : F.GaugeField F.top) (b : Fin l → ↥(chordBonds (finiteCells F))) (u : Fin l → EuclideanSpace ℝ (Fin 3))
  (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
-- Keep the l fine inputs as separate directions. Then only the frame correction
-- needs a basis expansion, and every other coefficient is a projection.
private abbrev CoordIndex (F : BlockFrame) (l j : ℕ) : Type := (↥(chordBonds (finiteCells F)) × Fin 3) ⊕ Fin (l + j)
private def directionOf : CoordIndex F l j → ChartDirection F
  | .inl p => .inl (p.1.1.1, p.1.1.2, BondMoves.imaginaryBasis p.2)
  | .inr i => Fin.addCases (fun a => Sum.inl ((b a).1.1, (b a).1.2, bondImaginaryIsometry (u a)))
      (fun a => Sum.inr ((c a).1, (c a).2, X a)) i
private def topFrame (d : F.Site F.depth × Fin 4) : (Fin j → ℝ) → imaginaryQuaternions :=
  fun τ => fr d (leftTranslate (ColdStepAtMirrorFrames.bondSpread c X τ) V)
private def chartCoefficient : CoordIndex F l j → (Fin (l + j) → ℝ) → ℝ
  | .inl p => fun τ => imaginaryCoordCLM p.2 (topFrame fr V c X p.1.1 (topProj l j τ) - fr p.1.1 V)
  | .inr i => fun τ => 0 + (ContinuousLinearMap.proj i : (Fin (l + j) → ℝ) →L[ℝ] ℝ) τ
private def parameterCell : Fin (l + j) → F.Cell := Fin.addCases (fun i => enclosingCell (b i).1.1) (fun i => (c i).1)
private theorem chartCoefficient_zero (z : CoordIndex F l j) : chartCoefficient fr V c X z 0 = 0 := by
  cases z <;> simp [chartCoefficient, topFrame,
    ColdStepAtMirrorFrames.leftTranslate_bondSpread_at_zero]
private theorem contDiffAt_topFrame {d : F.Site F.depth × Fin 4} (hA : IsBondAnalyticAt (fr d) V) (n : ℕ) :
    ContDiffAt ℝ n (topFrame fr V c X d ∘ topProj l j) 0 :=
  ContDiffAt.comp 0 (by rw [map_zero]; exact (hA j c X).contDiffAt)
    (topProj l j).contDiff.contDiffAt
private theorem contDiffAt_chartCoefficient (hana : ∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (fr d) V)
    (z : CoordIndex F l j) (n : ℕ) : ContDiffAt ℝ n (chartCoefficient fr V c X z) 0 := by
  cases z with
  | inl p =>
    simp only [chartCoefficient, map_sub]
    exact ((imaginaryCoordCLM p.2).contDiff.contDiffAt.comp 0
      (contDiffAt_topFrame fr V c X (l := l) (hana p.1.1 p.1.2) n)).sub contDiffAt_const
  | inr i =>
    exact contDiffAt_const.add (ContinuousLinearMap.proj i : (Fin (l + j) → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt
private theorem iteratedFDeriv_chartCoefficient_inl (β : ↥(chordBonds (finiteCells F)))
    (r : Fin 3) (hA : IsBondAnalyticAt (fr β.1) V) {q : ℕ} (hq : q ≠ 0) (v : Fin q → Fin (l + j) → ℝ) :
    iteratedFDeriv ℝ q (chartCoefficient fr V c X (.inl (β, r))) 0 v =
    imaginaryCoordCLM r (iteratedFDeriv ℝ q (topFrame fr V c X β.1 ∘ topProj l j) 0 v) := by
  simp only [chartCoefficient, map_sub]; rw [iteratedFDeriv_sub_const_eq_of_ne_zero hq]
  exact congrArg (fun M => M v) ((imaginaryCoordCLM r).iteratedFDeriv_comp_left
    (contDiffAt_topFrame fr V c X (l := l) hA q) (i := q) le_rfl)
variable (hana : ∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (fr d) V)
include hana
private theorem iteratedFDeriv_chartCoefficient_eq_zero (z : CoordIndex F l j) {q : ℕ}
    (hq : 2 ≤ q) (J : Fin q → Fin (l + j)) (e₀ : Fin q) (i : Fin l) (he : J e₀ = Fin.castAdd j i) :
    iteratedFDeriv ℝ q (chartCoefficient fr V c X z) 0 (fun e => Pi.single (J e) 1) = 0 := by
  cases z with
  | inl p =>
    have hA := hana p.1.1 p.1.2
    rw [iteratedFDeriv_chartCoefficient_inl (l := l) (q := q) fr V c X p.1 p.2 hA (by omega),
      iteratedFDeriv_comp_topProj_eq_zero (H := topFrame fr V c X p.1.1) (hA j c X) J e₀ i he, map_zero]
  | inr i' => rw [chartCoefficient, GaugeAlongMotion.iteratedFDeriv_const_add_clm_of_two_le _ _ hq]; rfl
private theorem abs_iteratedFDeriv_chartCoefficient_le {K : ℕ → ℝ} {r : ℝ} (hK : ∀ k, 0 ≤ K k) (hr : 0 ≤ r)
    (hdec : ∀ d ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4)
      (X' : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X' →
      ‖bondDeriv (fr d) V c' X'‖ ≤ K k * Real.exp (-(r * bondListDistance (enclosingCell d.1) c')))
    (hX : AreUnitVectors X) (z : CoordIndex F l j) {q : ℕ} (J : Fin q → Fin (l + j)) (e : Fin q) :
    |iteratedFDeriv ℝ q (chartCoefficient fr V c X z) 0 (fun e => Pi.single (J e) 1)| ≤
      (K q + 1) * Real.exp (-(r * cellSupDist (directionCell (directionOf b u c X z)) (parameterCell b c (J e)))) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact e.elim0
  have hKq : 0 ≤ K q + 1 := by have := hK q; linarith
  have hnn : 0 ≤ (K q + 1) *
      Real.exp (-(r * cellSupDist (directionCell (directionOf b u c X z)) (parameterCell b c (J e)))) :=
    mul_nonneg hKq (Real.exp_pos _).le
  cases z with
  | inr i =>
    rw [chartCoefficient]; rcases Nat.lt_or_ge q 2 with h2 | h2
    · obtain rfl : q = 1 := by omega
      obtain rfl : e = 0 := Subsingleton.elim _ _
      rw [GaugeAlongMotion.iteratedFDeriv_one_const_add_clm, ContinuousLinearMap.proj_apply]
      by_cases hi : i = J 0
      · have hcell : directionCell (directionOf b u c X (.inr i)) = parameterCell b c i := by
          induction i using Fin.addCases <;> simp [directionOf, directionCell, parameterCell]
        rw [hcell, hi, BlockLines.cellSupDist_self, Pi.single_eq_same]
        simpa using (show (1 : ℝ) ≤ K 1 + 1 from le_add_of_nonneg_left (hK 1))
      · rwa [Pi.single_eq_of_ne hi, abs_zero]
    · rw [GaugeAlongMotion.iteratedFDeriv_const_add_clm_of_two_le _ _ h2, ContinuousMultilinearMap.zero_apply, abs_zero]
      exact hnn
  | inl p =>
    obtain ⟨β, ρ⟩ := p; have hA := hana β.1 β.2
    have h3 : AnalyticAt ℝ (topFrame fr V c X β.1) 0 := hA j c X
    rw [iteratedFDeriv_chartCoefficient_inl (l := l) (q := q) fr V c X β ρ hA (by omega)]
    by_cases hit : ∃ (e₀ : Fin q) (i : Fin l), J e₀ = Fin.castAdd j i
    · obtain ⟨e₀, i, he₀⟩ := hit; rwa [iteratedFDeriv_comp_topProj_eq_zero h3 J e₀ i he₀, map_zero, abs_zero]
    push_neg at hit
    have hex (e') : ∃ i', J e' = Fin.natAdd l i' := by
      induction h : J e' using Fin.addCases with
      | left i => exact absurd h (hit e' i)
      | right i' => exact ⟨i', rfl⟩
    choose J' hJ' using hex
    have hder : iteratedFDeriv ℝ q (topFrame fr V c X β.1 ∘ topProj l j) 0
        (fun e => Pi.single (J e) 1) = bondDeriv (fr β.1) V (c ∘ J') (X ∘ J') := by
      rw [FlowDerivative.iteratedFDeriv_comp_clm_zero _ (topProj l j) q h3.contDiffAt]
      simpa only [hJ', topProj_single_natAdd] using!
        Subfamily.iteratedFDeriv_bondSpread_subfamily (F := F) (fr β.1) V c X J' h3.contDiffAt
    rw [hder, show parameterCell b c (J e) = (c (J' e)).1 by simp [hJ', parameterCell]]
    refine (FiniteBondPerturbations.abs_imaginaryCoord_le ρ (bondDeriv (fr β.1) V (c ∘ J') (X ∘ J'))).trans
      ((hdec β.1 β.2 q (c ∘ J') (X ∘ J') hq1 (fun e' => hX (J' e'))).trans ?_)
    refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (Real.exp_pos _).le hKq
    apply Real.exp_le_exp.2; apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hr
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun a =>
      cellSupDist (enclosingCell β.1.1) (((c ∘ J') a).1)) (Finset.mem_univ e))
end coordinates
-- core
variable {F : BlockFrame} {l j : ℕ}
namespace FrameObservable
abbrev ChartFunction (F : BlockFrame) : Type := (F.Site F.depth → Fin 4 → imaginaryQuaternions) → F.GaugeField F.top → ℝ
def alongDirections (G : ChartFunction F) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) (σ : Fin k → ℝ) : ℝ := G (fun x i => w x i +
    ∑ l, σ l • directionCoordinate (q l) x i) (leftTranslate (fun y i => ∑ l, σ l • directionMove (q l) y i) V)
def mixedKernel (G : ChartFunction F) (w : F.Site F.depth → Fin 4 → imaginaryQuaternions)
    (V : F.GaugeField F.top) {k : ℕ} (q : Fin k → ChartDirection F) : ℝ :=
  iteratedFDeriv ℝ k (alongDirections G w V q) 0 fun l => Pi.single l 1
theorem iteratedFDeriv_alongDirections_eq_mixedKernel (G : ChartFunction F)
    (w : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top) {N k : ℕ}
    (q : Fin N → ChartDirection F) (n : Fin k → Fin N) (hA : AnalyticAt ℝ (alongDirections G w V q) 0) :
    iteratedFDeriv ℝ k (alongDirections G w V q) 0 (fun m => Pi.single (n m) 1) = mixedKernel G w V (q ∘ n) := by
  have h1 : alongDirections G w V (q ∘ n) = alongDirections G w V q ∘ subfamilyMap n := funext fun ρ => by
    simp only [alongDirections, Function.comp_apply, sum_subfamilyMap_smul]
  rw [mixedKernel, h1, FlowDerivative.iteratedFDeriv_comp_clm_zero _ (subfamilyMap n) k hA.contDiffAt]
  simp only [subfamilyMap_single]
end FrameObservable
private theorem sum_exp_directionCell_le {N : ℕ} (b : Fin l → ↥(chordBonds (finiteCells F)))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
    (e : CoordIndex F l j ≃ Fin N) {R Cb : ℝ} (hR : 0 ≤ R) (z : F.Cell) (hsum : ∑ β : ↥(chordBonds (finiteCells F)),
    Real.exp (-(R * cellSupDist (enclosingCell β.1.1) z)) ≤ Cb) : ∑ n : Fin N,
    Real.exp (-(R * cellSupDist (directionCell (directionOf b u c X (e.symm n))) z)) ≤ 3 * Cb + ↑(l + j) := by
  rw [Equiv.sum_comp e.symm
      (fun y : CoordIndex F l j => Real.exp (-(R * cellSupDist (directionCell (directionOf b u c X y)) z))),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  apply add_le_add
  · simp only [directionOf, directionCell, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  · calc _ ≤ ∑ _i : Fin (l + j), (1 : ℝ) := Finset.sum_le_sum fun i _ =>
              Real.exp_le_one_iff.2 (neg_nonpos.mpr (mul_nonneg hR (Nat.cast_nonneg _)))
         _ = _ := by simp
namespace FrameObservable
def mixedKernelEnvelope (Ck K : ℕ → ℝ) (Cb : ℝ) (l j : ℕ) : ℝ := ∑ p : OrderedFinpartition (l + j), Ck p.length *
    (∏ m, (K (p.partSize m) + 1)) * (3 * Cb + ↑(l + j)) ^ p.length

variable (G : ChartFunction F) (hG : ∀ (w w' : F.Site F.depth → Fin 4 → imaginaryQuaternions) (V : F.GaugeField F.top),
      (∀ x i, ¬ IsAxialTreeBond (x, i) → w x i = w' x i) → G w V = G w' V)
    (fr : F.Site F.depth × Fin 4 → F.GaugeField F.top → imaginaryQuaternions) (V : F.GaugeField F.top)
    (η : StepVariable (finiteCells F)) (b : Fin l → ↥(chordBonds (finiteCells F)))
    (u : Fin l → EuclideanSpace ℝ (Fin 3)) (c : Fin j → F.Site F.top × Fin 4) (X : Fin j → imaginaryQuaternions)
    (hchart : ∀ d, ¬ IsAxialTreeBond d → d ∈ chordBonds (finiteCells F))
include hG hchart

theorem jointDisplacement_eq_comp {N : ℕ} (e : CoordIndex F l j ≃ Fin N) :
    jointDisplacement (fun ζ V' => G (fun z i => fr (z, i) V' + stepCoordinates ζ z i) V') η V b u c X =
      alongDirections G (fun z i => fr (z, i) V + stepCoordinates η z i) V
        (fun n => directionOf b u c X (e.symm n)) ∘ fun τ n => chartCoefficient fr V c X (e.symm n) τ := by
  funext τ; simp only [jointDisplacement, Function.comp, alongDirections]
  have htop : (fun y i => ∑ n : Fin N, chartCoefficient fr V c X (e.symm n) τ • directionMove
    (directionOf b u c X (e.symm n)) y i) = ColdStepAtMirrorFrames.bondSpread c X fun i => τ (Fin.natAdd l i) := by
    funext y i
    rw [Equiv.sum_comp e.symm
      (fun z : CoordIndex F l j => chartCoefficient fr V c X z τ • directionMove (directionOf b u c X z) y i),
      Fintype.sum_sum_type]
    rw [Fin.sum_univ_add]
    simp [chartCoefficient, directionOf, directionMove, ColdStepAtMirrorFrames.bondSpread, smul_ite, Prod.ext_iff]
  rw [htop]; refine hG _ _ _ (@fun x i ht => ?_)
  have hmem := hchart (x, i) ht; let β₀ : ↥(chordBonds (finiteCells F)) := ⟨(x, i), hmem⟩
  have hslot (a : Fin l) : bondImaginaryIsometry ((Pi.single (b a) (τ (Fin.castAdd j a) • u a) :
        StepVariable (finiteCells F)) β₀) =
      τ (Fin.castAdd j a) • (if (b a).1.1 = x ∧ (b a).1.2 = i then bondImaginaryIsometry (u a)
        else 0) := by
    have he : ((b a).1.1 = x ∧ (b a).1.2 = i) ↔ β₀ = b a :=
      ⟨fun h => Subtype.ext (Prod.ext h.1.symm h.2.symm), fun h => Prod.ext_iff.mp (congrArg Subtype.val h.symm)⟩
    by_cases h : β₀ = b a <;> simp [Pi.single_apply, he, h]
  rw [Equiv.sum_comp e.symm (fun z : CoordIndex F l j =>
      chartCoefficient fr V c X z τ • directionCoordinate (directionOf b u c X z) x i),
    Fintype.sum_sum_type, Fin.sum_univ_add, Fintype.sum_prod_type, Fintype.sum_eq_single β₀]
  · simp only [chartCoefficient, directionOf, Fin.addCases_left, Fin.addCases_right,
      directionCoordinate, β₀, and_self, if_true, smul_zero, Finset.sum_const_zero, add_zero,
      zero_add, ContinuousLinearMap.proj_apply, sum_imaginaryCoordCLM_smul_basis]
    have hco (ζ : StepVariable (finiteCells F)) : stepCoordinates ζ x i = bondImaginaryIsometry (ζ β₀) := by
      rw [stepCoordinates, dif_pos hmem] <;> rfl
    have htp : topProj l j τ = fun i => τ (Fin.natAdd l i) := rfl
    simp only [topFrame, htp, hco, displacedPoint, Pi.add_apply, Finset.sum_apply, map_add, map_sum, hslot]; abel
  · refine @fun β hne => Finset.sum_eq_zero fun r _ => ?_
    have hne' : ¬ (β.1.1 = x ∧ β.1.2 = i) := fun h => hne (Subtype.ext (Prod.ext h.1 h.2))
    simp [directionOf, directionCoordinate, hne']

/-- A mixed derivative of an off-tree chart observable inherits the spatial decay of its
kernels. The radius controls distances between partition cells and any fixed anchors.
Below the kernel cutoff, two fine inputs in the same derivative of the coordinate map
give zero. A positive mixed order also excludes the empty partition. -/
theorem jointMixedDeriv_le (hana : ∀ d ∈ chordBonds (finiteCells F), IsBondAnalyticAt (fr d) V)
    {K Ck : ℕ → ℝ} {κ₂ δ₁ r₀ Cb : ℝ} (anchors : Finset F.Cell) (loss cutoff : ℕ)
    (radius : ∀ {k : ℕ}, (Fin k → F.Cell) → ℕ) (hK : ∀ k, 0 ≤ K k) (hκ : 0 ≤ κ₂)
    (hdec : ∀ d ∈ chordBonds (finiteCells F), ∀ (k : ℕ) (c' : Fin k → F.Site F.top × Fin 4)
      (X' : Fin k → imaginaryQuaternions), 1 ≤ k → AreUnitVectors X' →
      ‖bondDeriv (fr d) V c' X'‖ ≤ K k * Real.exp (-(κ₂ * bondListDistance (enclosingCell d.1) c')))
    (hu : ∀ i, ‖u i‖ = 1) (hX : AreUnitVectors X) (hCk : ∀ k, 0 ≤ Ck k)
    (hker : ∀ (k : ℕ) (q : Fin k → ChartDirection F),
      AnalyticAt ℝ (alongDirections G (fun z i => fr (z, i) V + stepCoordinates η z i) V q) 0 ∧
      (cutoff ≤ k → (∀ m, ‖directionVector (q m)‖ = 1) →
        |mixedKernel G (fun z i => fr (z, i) V + stepCoordinates η z i) V q| ≤
          Ck k * Real.exp (-(δ₁ * radius (fun m => directionCell (q m))))))
    (hCb : 0 ≤ Cb) (hsum : ∀ z : F.Cell, ∑ β : ↥(chordBonds (finiteCells F)),
      Real.exp (-(κ₂ / 2 * cellSupDist (enclosingCell β.1.1) z)) ≤ Cb)
    (hpair : ∀ {k : ℕ} (z : Fin k → F.Cell), ∀ x, x ∈ anchors ∨ (∃ i, z i = x) → ∀ y,
      y ∈ anchors ∨ (∃ i, z i = y) → cellSupDist x y ≤ loss * radius z)
    (horder : cutoff ≤ l ∨ (cutoff ≤ 1 ∧ 0 < l + j)) (hr₀ : 0 ≤ r₀) (h1 : (loss : ℝ) * r₀ ≤ δ₁) (h2 : 4 * r₀ ≤ κ₂) :
    ContDiffAt ℝ (l + j : ℕ) (jointDisplacement (fun ζ V' => G
      (fun z i => fr (z, i) V' + stepCoordinates ζ z i) V') η V b u c X) 0 ∧
    |jointMixedDeriv (fun ζ V' => G (fun z i => fr (z, i) V' + stepCoordinates ζ z i) V')
        η V b u c X| ≤
      (∑ c' : OrderedFinpartition (l + j), Ck c'.length * (∏ m, (K (c'.partSize m) + 1)) *
        (3 * Cb + ↑(l + j)) ^ c'.length) *
        Real.exp (-(r₀ * cellSetDiameter (anchors ∪ chordBondCells b ∪ topBondCells c))) := by
  let e := Fintype.equivFin (CoordIndex F l j)
  let q : Fin (Fintype.card (CoordIndex F l j)) → ChartDirection F := fun n => directionOf b u c X (e.symm n)
  let Tt : (Fin (l + j) → ℝ) → Fin (Fintype.card (CoordIndex F l j)) → ℝ :=
    fun τ n => chartCoefficient fr V c X (e.symm n) τ
  have hfun := jointDisplacement_eq_comp G hG fr V η b u c X hchart e
  change _ = alongDirections G (fun x i => fr (x, i) V + stepCoordinates η x i) V q ∘ Tt at hfun
  have hA := (hker _ q).1; have T0 : Tt 0 = 0 := funext fun n => chartCoefficient_zero fr V c X _
  have hT : ∀ n : ℕ, ContDiffAt ℝ n Tt 0 := fun n =>
    contDiffAt_pi.2 fun m => contDiffAt_chartCoefficient fr V c X hana _ n
  have hA' : ContDiffAt ℝ (l + j : ℕ)
      (alongDirections G (fun z i => fr (z, i) V + stepCoordinates η z i) V q) (Tt 0) := T0.symm ▸ hA.contDiffAt
  refine ⟨hfun.symm ▸ ContDiffAt.comp (0 : Fin (l + j) → ℝ) hA' (hT _), ?_⟩
  simp only [jointMixedDeriv]; rw [hfun, Calculus.iteratedFDeriv_comp_eq_sum hA' (hT (l + j)), T0]
  set D := cellSetDiameter (anchors ∪ chordBondCells b ∪ topBondCells c) with hD
  have hCs : 0 ≤ 3 * Cb + ↑(l + j) := by positivity
  have hMp : ∀ c' : OrderedFinpartition (l + j), 0 ≤ ∏ m, (K (c'.partSize m) + 1) := fun c' =>
    Finset.prod_nonneg fun m _ => by have := hK (c'.partSize m); linarith
  rw [Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => ?_)
  · set vv := fun m => iteratedFDeriv ℝ (c'.partSize m) Tt 0 ((fun i => (Pi.single i 1 : Fin (l + j) → ℝ)) ∘ c'.emb m)
    have hvv (m : Fin c'.length) (n : Fin (Fintype.card (CoordIndex F l j))) : vv m n = iteratedFDeriv ℝ
      (c'.partSize m) (chartCoefficient fr V c X (e.symm n)) 0 (fun q' => Pi.single (c'.emb m q') 1) :=
      iteratedFDeriv_proj_apply (hT (c'.partSize m)) (fun q' => Pi.single (c'.emb m q') 1) n
    by_cases hk : cutoff ≤ c'.length
    · have hkern (n : Fin c'.length → Fin (Fintype.card (CoordIndex F l j))) : |iteratedFDeriv ℝ c'.length
            (alongDirections G (fun z i => fr (z, i) V + stepCoordinates η z i) V q) 0 (fun m => Pi.single (n m) 1)| ≤
            Ck c'.length * Real.exp (-(δ₁ * (radius (fun m => directionCell (q (n m))) : ℕ))) := by
        rw [iteratedFDeriv_alongDirections_eq_mixedKernel G _ V q n hA]; refine (hker _ (q ∘ n)).2 hk fun m => ?_
        show ‖directionVector (directionOf b u c X (e.symm (n m)))‖ = 1
        cases e.symm (n m) with
        | inl p => exact BondMoves.norm_imaginaryBasis p.2
        | inr i =>
          induction i using Fin.addCases with
          | left a => simp [directionOf, directionVector, hu]
          | right a => simpa [directionOf, directionVector] using hX a
      have hP (y) (hy : y ∈ anchors ∪ chordBondCells b ∪ topBondCells c) :
          y ∈ anchors ∨ ∃ i, parameterCell b c i = y := by
        rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · exact Or.inl hy
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr ⟨Fin.castAdd j i, by simp [parameterCell]⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr ⟨Fin.natAdd l i, by simp [parameterCell]⟩
      have hplaces := sum_basis_choices_le cellSupDist BlockLines.cellSupDist_self
        BlockLines.cellSupDist_comm BlockLines.cellSupDist_le_add Finset.univ
        (fun n => directionCell (q n))
        (parameterCell b c) anchors (anchors ∪ chordBondCells b ∪ topBondCells c) hP c' vv
        (fun k => K k + 1) (fun k => by have := hK k; linarith) loss radius hpair hr₀ h1 h2
        (fun m n q' => by
          rw [hvv]
          exact abs_iteratedFDeriv_chartCoefficient_le fr V b u c X hana hK hκ hdec hX _ (c'.emb m) q')
        (fun y => sum_exp_directionCell_le b u c X e (by linarith) y (hsum y))
      rw [multilinear_apply_eq_sum_basis]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hplaces (hCk c'.length)).trans (le_of_eq ?_))
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul, Finset.abs_prod]
        have hp0 : 0 ≤ ∏ m, |vv m (n m)| := Finset.prod_nonneg fun m _ => abs_nonneg _
        calc _ ≤ (∏ m, |vv m (n m)|) * _ := mul_le_mul_of_nonneg_left (hkern n) hp0
          _ = _ := mul_left_comm _ _ _
      simp only [hD, cellSetDiameter]; ring
    · have hlarger : c'.length < l := by
        rcases horder with ho | ⟨ho, hpos⟩
        · omega
        · have := (c'.index ⟨0, hpos⟩).pos; omega
      let block (i : Fin l) := c'.index (Fin.castAdd j i)
      obtain ⟨i₁, i₀, hdiff, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt block (by simpa using hlarger)
      let a₀ : Fin (l + j) := Fin.castAdd j i₀; let a₁ : Fin (l + j) := Fin.castAdd j i₁
      have hne : a₀ ≠ a₁ := fun h =>
        hdiff (Fin.castAdd_injective l j (show Fin.castAdd j i₁ = Fin.castAdd j i₀ from h.symm))
      have hq₀ : c'.emb (c'.index a₀) (c'.invEmbedding a₀) = a₀ := c'.emb_invEmbedding a₀
      have key : ∀ m', c'.index a₁ = m' → ∃ q₁ : Fin (c'.partSize m'), c'.emb m' q₁ = a₁ := by
        rintro _ rfl; exact ⟨_, c'.emb_invEmbedding a₁⟩
      obtain ⟨q₁, hq₁⟩ := key _ hidx
      have hsz : 2 ≤ c'.partSize (c'.index a₀) := Decidable.byContradiction fun h => by
        have hqq : c'.invEmbedding a₀ = q₁ := by apply Fin.ext; omega
        apply hne; rw [← hq₀, ← hq₁, hqq]
      have hvz : vv (c'.index a₀) = 0 := funext fun n => by
        rw [hvv]
        exact iteratedFDeriv_chartCoefficient_eq_zero fr V c X hana _ hsz (c'.emb (c'.index a₀))
          (c'.invEmbedding a₀) i₀ hq₀
      rw [ContinuousMultilinearMap.map_coord_zero _ (c'.index a₀) hvz, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (hCk _) (hMp c')) (pow_nonneg hCs _)) (Real.exp_pos _).le
end FrameObservable
end YangMills.Construction.Interpolation
end
