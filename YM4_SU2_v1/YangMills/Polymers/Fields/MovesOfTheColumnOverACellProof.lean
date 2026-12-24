import YangMills.Gibbs.Fields.ColumnOverACell
import YangMills.Gibbs.Fields.AllMirrorsOfPeriodicGibbsStates
import YangMills.Polymers.Fields.FivePointInequality
import YangMills.Gibbs.Fields.ReflectionsOfOneFamily
import YangMills.Gibbs.Chessboard.DominationByTheChessboardProof
import YangMills.Gibbs.Chessboard.FromTheInfiniteLatticeToTheTorusProof
import YangMills.Gibbs.Chessboard.ChessboardEstimateOnMirrorGridsProof
import YangMills.Foundations.Analysis.FactorThroughMap
noncomputable section
namespace YangMills.Construction
open ChessboardTori MeasureTheory Filter
open scoped ComplexOrder ComplexConjugate
open InfiniteLattice (AmbientSpace timeAxis upperAlgebra observableSupNorm timeReflect)
namespace ChessboardTori.ReflectionGrid

variable {D : ChessboardSetup} (G : ReflectionGrid D)
open CellsBlocksAndSigns

theorem mover_image (k k' : Fin 4 → ℤ) : (G.mover (G.cell k) (G.cell k')).1 '' G.cell k = G.cell k' :=
  Classical.epsilon_spec (ReflectionGroupCoordinatesProof.existsUnique_image_cell G k k').exists

def tileSymmetry (k k' : Fin 4 → ℤ) : D.LatticeSym := G.toLatticeSym (G.mover (G.cell k) (G.cell k'))

theorem tileSymmetry_toFun (k k' : Fin 4 → ℤ) : (G.tileSymmetry k k').toFun = transportMap G k k' :=
  coe_eq_transportMap G (ReflectionGroupCoordinatesProof.statement_holds _ _)
    (G.mover (G.cell k) (G.cell k')).2 (G.mover_image k k')

theorem copy_move (k k' : Fin 4 → ℤ) (X : D.GaugeField → ℂ) : G.reflectedCopy k k' X =
      Conventions.signedConjFun ((-1) ^ ∑ α, (k' α - k α)) ((G.tileSymmetry k k').actOn X) := by
  unfold reflectedCopy transportTo transport
  rw [orientationSign_eq_negOnePow G (ReflectionGroupCoordinatesProof.statement_holds _ _)
    (G.mover (G.cell k) (G.cell k')).2 (G.mover_image k k')]
  rfl

end ChessboardTori.ReflectionGrid
namespace MultipleReflections
namespace StackCorrelations
open InfiniteLattice LatticeConventions NormalHyperplane
variable {D : ChessboardSetup} (G : ReflectionGrid D) (k : Fin 4 → ℤ)
theorem stackProd_mul_stackProd (F : D.GaugeField → ℂ) {i₁ j i₂ : ℤ} (h₁ : i₁ ≤ j + 1) (h₂ : j ≤ i₂)
    (U : D.GaugeField) : G.stackProd k F i₁ j U * G.stackProd k F (j + 1) i₂ U = G.stackProd k F i₁ i₂ U := by
  simp only [ReflectionGrid.stackProd, ← Finset.Ico_add_one_right_eq_Icc]
  rw [← Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.Ico_union_Ico_eq_Ico h₁ (add_le_add_left h₂ 1)]
/-- Cauchy–Schwarz at each wall, using the existing reflection form. -/
private theorem wall_form {μ : Measure D.GaugeField} [IsProbabilityMeasure μ]
    (hμ : PeriodicGibbsAtSpacing.HasSymmetriesAndReflectionPositivity μ) (t : halfSpacingTimes D.mesh) :
    (∀ A ∈ upperAlgebra t, (reflectionPairing μ t A A).im = 0 ∧ 0 ≤ (reflectionPairing μ t A A).re) ∧
    ∀ A ∈ upperAlgebra t, ∀ B ∈ upperAlgebra t, ‖reflectionPairing μ t A B‖ ^ 2 ≤
      (reflectionPairing μ t A A).re * (reflectionPairing μ t B B).re := by
  let i := InfiniteLattice.timeAxis; let Q := NormalHyperplane.axial i t
  have hQ : Q.IsLatticeMirror D.mesh := ⟨fun _ => t.2, fun h => absurd h (basisVector_not_isFaceDiagonalNormal i)⟩
  have he : reflectSymmetry hQ = timeReflect t := by
    apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
    exact Q.reflect_eq_hyperplaneReflect.trans (congrArg (fun n => hyperplaneReflect n t)
      (ReflectionPositivity.MirrorHyperplanes.realNormal_axial i).symm)
  have hloc {A} (hA : A ∈ upperAlgebra t) : A ∈ upperObservables D.mesh Q := by
    obtain ⟨hb,S,hS,hbS,hm⟩ := hA; refine Set.mem_iUnion₂.2 ⟨S,hbS,hb,hm.mono (regionSigma_mono ?_) le_rfl⟩
    refine @fun x hx => ⟨?_,hx⟩
    change (t : ℝ) ≤ (Pi.single i 1 : AmbientSpace) ⬝ᵥ x; simpa using (show (t : ℝ) < x i from hS hx).le
  have hR := (hμ.2.2 Q hQ).2.2.2
  have h := TranslationReflectionProof.upperReflectionForm_isPosSemidef hQ μ hR
  unfold reflectionPairing; rw [← he]
  exact ⟨fun A hA => hR ⟨A,hloc hA⟩, fun A hA B hB => h.norm_sq_le_diagonal ⟨A,hloc hA⟩ ⟨B,hloc hB⟩⟩

variable {G k} {F : D.GaugeField → ℂ}
private def arm (G : ReflectionGrid D) (k : Fin 4 → ℤ) (F : D.GaugeField → ℂ) (w j : ℤ) (A : D.GaugeField → ℂ) :=
  G.stackProd k F (w + 1) (w + j) * (G.stackShift (w + j)).actOn A
private theorem arm_mem (hF : G.StackCopiesMove k F) {w j : ℤ} (hj : 0 ≤ j) {A}
    (hA : A ∈ upperAlgebra (G.wallTimeHalf k 0)) : arm G k F w j A ∈ upperAlgebra (G.wallTimeHalf k w) := by
  obtain ⟨hb,S,hS,hbS,hm⟩ := hA
  obtain ⟨hp,T,hT,hbT,hp'⟩ := hF.2.2.2 (w + 1) (w + j) (by omega)
  let g := G.stackShift (w + j)
  refine ⟨IsBoundedObservable.mul hp (IsBoundedObservable.actOn hb g), T ∪ g.toFun '' S, Set.union_subset ?_ ?_,
    hbT.union (g.isBounded_image g.continuous_toFun hbS), Measurable.mul
      (hp'.mono (regionSigma_mono Set.subset_union_left) le_rfl)
      ((Measurable.comp hm (g.measurable_pullbackField_image S)).mono (regionSigma_mono Set.subset_union_right) le_rfl)⟩
  · exact fun x hx => by simpa [halfSpaceAbove, ReflectionGrid.wallTimeHalf] using (hT hx).1
  · rintro _ ⟨x,hx,rfl⟩; change G.wallTime k w < (G.stackShift (w+j)).toFun x InfiniteLattice.timeAxis
    have hs : G.wallTime k 0 < x InfiniteLattice.timeAxis := hS hx
    rw [G.stackShift_apply]; simp [ReflectionGrid.wallTime] at hs ⊢
    linarith [mul_nonneg (show (0:ℝ) ≤ j by exact_mod_cast hj) G.cellSide_pos.le]

private theorem reflect_prod (hF : G.StackCopiesMove k F) (w j : ℤ) :
    G.stackReflect k w (G.stackProd k F (w + 1) (w + j)) = G.stackProd k F (w - j + 1) w := by
  funext U
  change conj (∏ i ∈ Finset.Icc (w + 1) (w + j), G.stackCopy k F i
    ((timeReflect (G.wallTimeHalf k w)).pullbackField U)) = _
  rw [map_prod]
  refine Finset.prod_equiv (Equiv.subLeft (2*w+1)) (fun i => ?_) (fun i _ => congrFun (hF.2.1 w i) U)
  simp only [Finset.mem_Icc, Equiv.subLeft_apply]; omega

private theorem reflect_shift (w j : ℤ) (A : D.GaugeField → ℂ) :
    G.stackReflect k w ((G.stackShift (w + j)).actOn A) = (G.stackShift (w - j)).actOn (G.stackReflect k 0 A) := by
  have h : (timeReflect (G.wallTimeHalf k w)).comp (G.stackShift (w+j)) =
      (G.stackShift (w-j)).comp (timeReflect (G.wallTimeHalf k 0)) := by
    apply MirrorReconstructionProof.latticeSymmetry_eq_of_toFun; funext x
    change (timeReflect (G.wallTimeHalf k w)).toFun ((G.stackShift (w+j)).toFun x) =
      (G.stackShift (w-j)).toFun ((timeReflect (G.wallTimeHalf k 0)).toFun x)
    rw [timeReflect_apply, G.stackShift_apply, G.stackShift_apply, timeReflect_apply]
    simp [ReflectionGrid.wallTimeHalf, ReflectionGrid.wallTime]; module
  exact congrArg (fun r : D.LatticeSym => fun U => conj (r.actOn A U)) h

private theorem pair_arms (hF : G.StackCopiesMove k F) (μ : Measure D.GaugeField)
    (w j l : ℤ) (hj : 0 ≤ j) (hl : 0 ≤ l) (A B : D.GaugeField → ℂ) : reflectionPairing μ (G.wallTimeHalf k w)
    (arm G k F w j A) (arm G k F w l B) = ∫ U, (G.stackShift (w-j)).actOn (G.stackReflect k 0 A) U *
    G.stackProd k F (w-j+1) (w+l) U * (G.stackShift (w+l)).actOn B U ∂μ := by
  have he : G.stackReflect k w (arm G k F w j A) =
      G.stackProd k F (w-j+1) w * (G.stackShift (w-j)).actOn (G.stackReflect k 0 A) := by
    rw [← reflect_prod hF w j, ← reflect_shift w j A]; exact funext fun _ => map_mul _ _ _
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change G.stackReflect k w (arm G k F w j A) U * arm G k F w l B U = _; rw [he]
  dsimp only
  rw [← stackProd_mul_stackProd G k F (i₁ := w-j+1) (j := w) (i₂ := w+l) (by omega) (by omega)]
  simp only [arm, Pi.mul_apply]; ring

private theorem pair_eq (hF : G.StackCopiesMove k F) {μ : Measure D.GaugeField}
    (hμ : IsShiftInvariant μ) {A} (hA : A ∈ upperAlgebra (G.wallTimeHalf k 0))
    (w j l : ℤ) (n : ℕ) (hj : 0 ≤ j) (hl : 0 ≤ l) (hn : j + l = 2 * n) (hw : Even (w-j) ∨ n = 0) :
    reflectionPairing μ (G.wallTimeHalf k w) (arm G k F w j A) (arm G k F w l A) = G.stackCorrelation k μ F A n := by
  have hs : (G.stackShift (w-j)).actOn (G.stackProd k F 1 (2*n)) = G.stackProd k F (w-j+1) (w+l) := by
    rcases hw with ⟨m,hm⟩ | rfl
    · rw [show w-j = 2*m by omega, hF.2.2.1 m 1 _ (by omega)]
      congr 1 <;> omega
    · rw [show w+l = w-j+1-1 by omega, G.stackProd_empty,
        show 2 * ((0 : ℕ) : ℤ) = 1-1 by norm_num, G.stackProd_empty]
      rfl
  have hb : IsBoundedObservable (fun U => G.stackReflect k 0 A U *
      G.stackProd k F 1 (2*n) U * (G.stackShift (2*n)).actOn A U) :=
    ((IsBoundedObservable.actOn hA.1 (timeReflect (G.wallTimeHalf k 0))).conj.mul
      (hF.2.2.2 1 (2*n) (by omega)).1).mul (IsBoundedObservable.actOn hA.1 (G.stackShift (2*n)))
  rw [pair_arms hF μ w j l hj hl, ReflectionGrid.stackCorrelation, ← hμ ((w-j) • timeStep G.edgeMultiple) _ hb]
  rw [← hs, show w+l = w-j+2*n by omega, G.stackShift_add]; rfl

end StackCorrelations

namespace StackMoves
open ChessboardTori.CellsBlocksAndSigns
variable {D : ChessboardSetup} (G : ReflectionGrid D) (k : Fin 4 → ℤ)
theorem stackIndex_sub (i i' : ℤ) (α : Fin 4) : ReflectionGrid.stackIndex k i' α - ReflectionGrid.stackIndex k i α =
      if α = timeAxis then i' - i else 0 := by
  by_cases hα : α = timeAxis <;> simp [ReflectionGrid.stackIndex, hα]
theorem stackCopy_eq (i i' : ℤ) (F : D.GaugeField → ℂ) : G.reflectedCopy (ReflectionGrid.stackIndex k i)
    (ReflectionGrid.stackIndex k i') F = Conventions.signedConjFun ((-1) ^ (i' - i))
    ((G.tileSymmetry (ReflectionGrid.stackIndex k i) (ReflectionGrid.stackIndex k i')).actOn F) := by
  rw [G.copy_move]; simp only [stackIndex_sub]; simp
theorem tileSymmetry_eq_timeReflect (n i : ℤ) : G.tileSymmetry (ReflectionGrid.stackIndex k i)
    (ReflectionGrid.stackIndex k (2 * n + 1 - i)) = timeReflect (G.wallTimeHalf k n) := by
  apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
  funext x α; rw [G.tileSymmetry_toFun, InfiniteLattice.timeReflect_apply]
  simp only [transportMap_apply, stackIndex_sub]
  rcases (open Classical in Decidable.em (α = timeAxis)) with rfl | hα
  · have hodd : ¬ Even (2 * n + 1 - i - i) := by
      rw [Int.not_even_iff_odd]; exact ⟨n - i, by ring⟩
    rw [ite_eq_left rfl, ite_eq_right hodd]
    simp [ReflectionGrid.wallTimeHalf, ReflectionGrid.wallTime, ReflectionGrid.baseTime, ReflectionGrid.stackIndex]
    ring
  · simp [hα]
theorem tileSymmetry_eq_stackShift (m i : ℤ) : G.tileSymmetry (ReflectionGrid.stackIndex k i)
    (ReflectionGrid.stackIndex k (i + 2 * m)) = G.stackShift (2 * m) := by
  apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
  funext x α; rw [G.tileSymmetry_toFun, G.stackShift_apply]
  simp only [transportMap_apply, stackIndex_sub]
  rcases (open Classical in Decidable.em (α = timeAxis)) with rfl | hα
  · have heven : Even (i + 2 * m - i) := ⟨m, by ring⟩
    rw [ite_eq_left rfl, ite_eq_left heven]; simp
  · simp [hα]
theorem reflect_as_copy (n i : ℤ) (F : D.GaugeField → ℂ) : G.stackReflect k n F =
      G.reflectedCopy (ReflectionGrid.stackIndex k i) (ReflectionGrid.stackIndex k (2 * n + 1 - i)) F := by
  have hs : (-1 : ℤˣ) ^ (2 * n + 1 - i - i) = -1 := Odd.neg_one_zpow ⟨n - i, by ring⟩
  rw [stackCopy_eq, tileSymmetry_eq_timeReflect, hs]; funext U
  simp [ReflectionGrid.stackReflect, Conventions.signedConjFun, Conventions.signedConj]
theorem shift_as_copy (m i : ℤ) (F : D.GaugeField → ℂ) : (G.stackShift (2 * m)).actOn F =
      G.reflectedCopy (ReflectionGrid.stackIndex k i) (ReflectionGrid.stackIndex k (i + 2 * m)) F := by
  have hs : (-1 : ℤˣ) ^ (i + 2 * m - i) = 1 := Even.neg_one_zpow ⟨m, by ring⟩
  funext U
  simp only [stackCopy_eq, tileSymmetry_eq_stackShift, hs, Conventions.signedConjFun, Conventions.signedConj, ite_true]

theorem cell_in_stack {i₁ i₂ i : ℤ} (h₁ : i₁ ≤ i) (h₂ : i ≤ i₂) :
    interior (G.cell (ReflectionGrid.stackIndex k i)) ⊆ G.stackSlab k i₁ i₂ := fun {x} hx => by
  have hx' := (ChessboardBoundOnReflectionGrids.mem_interior_cell_iff G).mp hx timeAxis
  simp [ReflectionGrid.stackIndex] at hx'
  have h₁' : ((i₁ : ℝ)) ≤ i := by exact_mod_cast h₁
  have h₂' : ((i : ℝ)) ≤ i₂ := by exact_mod_cast h₂
  change G.wallTime k (i₁-1) < x timeAxis ∧ x timeAxis < G.wallTime k i₂
  simp only [ReflectionGrid.wallTime, ReflectionGrid.baseTime]; push_cast
  constructor <;> nlinarith [G.cellSide_pos]
end StackMoves

open StackMoves in
theorem stackCopiesMove (hG : MirrorGridsAllSides.MirrorGridFacts) {D : ChessboardSetup} (G : ReflectionGrid D)
    (k : Fin 4 → ℤ) {F : D.GaugeField → ℂ} (hF : F ∈ G.tileObservables k) : G.StackCopiesMove k F := by
  have hcell (i) : G.cell i ∈ G.cellSet := ⟨i,rfl⟩
  have hr (i j) := (hG.basic D G).transport _ (hcell k) _ (hcell i) _ (hcell j) F hF
  refine ⟨?_, @fun n i => ?_, ?_, @fun i₁ i₂ _ => ?_⟩
  · rw [ReflectionGrid.stackCopy, ReflectionGrid.stackIndex_one]; exact (hr k k).2.1
  · rw [reflect_as_copy G k n i]; exact (hr _ _).2.2.1
  · intro m i₁ i₂ _; funext U
    change ∏ i ∈ Finset.Icc i₁ i₂, G.stackCopy k F i
      ((G.stackShift (2 * m)).pullbackField U) = ∏ i ∈ Finset.Icc (i₁ + 2 * m) (i₂ + 2 * m), G.stackCopy k F i U
    refine Finset.prod_equiv (Equiv.addRight (2 * m)) (fun i => by simp [Finset.mem_Icc]) fun i _ => ?_
    change (G.stackShift (2 * m)).actOn (G.stackCopy k F i) U = G.stackCopy k F (i + 2 * m) U
    rw [shift_as_copy G k m i]; exact congrFun (hr _ _).2.2.1 U
  · let S i := interior (G.cell (ReflectionGrid.stackIndex k i))
    have ht (i) := ReflectionGrid.cellObservables_mem (D := D) (hr (ReflectionGrid.stackIndex k i) k).1
    refine ⟨ChessboardTori.ChessboardEstimateAndSubadditivity.isBoundedObservable_finset_prod
      (Finset.Icc i₁ i₂) (G.stackCopy k F) (fun i _ => (ht i).1), ⋃ i ∈ Finset.Icc i₁ i₂, S i, ?_, ?_, ?_⟩
    · exact Set.iUnion₂_subset fun i hi => cell_in_stack G k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    · refine (Bornology.isBounded_biUnion_finset _).2 fun i _ => ?_
      let w := (G.coarsen 0 (ReflectionGrid.stackIndex k i)).origin
      refine (Metric.isBounded_Icc w (fun μ => w μ + G.cellSide)).subset fun x hx => ?_
      have hh := (ChessboardBoundOnReflectionGrids.mem_interior_cell_iff G).mp hx
      exact ⟨fun μ => (hh μ).1.le,fun μ => (hh μ).2.le⟩
    · exact Finset.measurable_prod (f := G.stackCopy k F) (Finset.Icc i₁ i₂) fun i hi =>
        Measurable.mono (ht i).2 (InfiniteLattice.regionSigma_mono
          (Set.subset_biUnion_of_mem (u := S) hi)) le_rfl
end MultipleReflections

namespace ChessboardTori.ReflectionGrid
variable {D : ChessboardSetup} (G : ReflectionGrid D)
open CellsBlocksAndSigns
def timeIndex (l : ℤ) : Fin 4 → ℤ := Pi.single timeAxis l
def centringCorner (k : Fin 4 → ℤ) (M : ℕ) : Fin 4 → ℤ := fun α => if α = timeAxis then k α else k α - M
variable (k : Fin 4 → ℤ)
theorem tile_subset_coarsen {k₀ M : ℕ} (hM : D.L ^ k₀ = 2 * M + 1) (l i : ℤ)
    (h₁ : l * ((D.L ^ k₀ : ℕ) : ℤ) + 1 ≤ i) (h₂ : i ≤ (l + 1) * ((D.L ^ k₀ : ℕ) : ℤ)) :
    G.cell (stackIndex k i) ⊆ (G.coarsen k₀ (centringCorner k M)).cell (timeIndex l) := fun {x} hx => by
  rw [mem_cell_iff] at hx ⊢; intro μ; have hxμ := hx μ
  rw [coarsen_cellSide]
  rw [show (G.coarsen k₀ (centringCorner k M)).origin μ = G.origin μ + G.cellSide * centringCorner k M μ from rfl]
  by_cases ht : μ = timeAxis
  · subst μ; have h₁' : (l : ℝ) * (D.L : ℝ) ^ k₀ + 1 ≤ i := by exact_mod_cast h₁
    have h₂' : (i : ℝ) ≤ ((l : ℝ) + 1) * (D.L : ℝ) ^ k₀ := by exact_mod_cast h₂
    simp [stackIndex, timeIndex, centringCorner] at hxμ ⊢
    constructor <;> linarith only [hxμ.1, hxμ.2,
      mul_le_mul_of_nonneg_left h₁' G.cellSide_pos.le, mul_le_mul_of_nonneg_left h₂' G.cellSide_pos.le]
  · have hN : (D.L : ℝ) ^ k₀ = 2 * (M : ℝ) + 1 := by exact_mod_cast hM
    simp [stackIndex, timeIndex, centringCorner, ht, hN] at hxμ ⊢
    constructor <;> linarith only [hxμ.1, hxμ.2, mul_nonneg G.cellSide_pos.le (Nat.cast_nonneg (α := ℝ) M)]
theorem stackIndex_zero (i : ℤ) : stackIndex 0 i = timeIndex (i - 1) := funext fun μ => by
  by_cases h : μ = timeAxis <;> simp [stackIndex, timeIndex, h]
theorem stackReflect_eq_reflectedCopy (G' : ReflectionGrid D) (h : G'.origin timeAxis = G.baseTime k)
    (X : D.GaugeField → ℂ) : G.stackReflect k 0 X = G'.reflectedCopy (timeIndex 0) (timeIndex (-1)) X := by
  have hw : G.wallTimeHalf k 0 = G'.wallTimeHalf 0 0 := Subtype.ext (by
    rw [wallTimeHalf_zero, wallTimeHalf_zero]
    simpa only [baseTime, Pi.zero_apply, Int.cast_zero, zero_mul, add_zero] using h.symm)
  have he : G.stackReflect k 0 X = G'.stackReflect 0 0 X := by unfold stackReflect; rw [hw]
  simpa [stackIndex_zero] using he.trans (MultipleReflections.StackMoves.reflect_as_copy G' 0 0 1 X)
theorem stackShift_actOn_eq_reflectedCopy (G' : ReflectionGrid D) (i m : ℤ) (h : (i : ℝ) * G.cellSide = 2 * m * G'.cellSide)
    (X : D.GaugeField → ℂ) : (G.stackShift i).actOn X = G'.reflectedCopy (timeIndex 0) (timeIndex (2 * m)) X := by
  have he : G.stackShift i = G'.stackShift (2 * m) := by
    apply ReflectionPositivity.MirrorHyperplanes.latticeSymmetry_ext
    funext x; rw [stackShift_apply, stackShift_apply, h]
    push_cast; rfl
  rw [he]; simpa [stackIndex_zero] using MultipleReflections.StackMoves.shift_as_copy G' 0 m 1 X
theorem prod_blocks_stackProd (F : D.GaugeField → ℂ) (N m : ℕ) (U : D.GaugeField) : ∏ l ∈
    Finset.range m, G.stackProd k F ((l : ℤ) * N + 1) (((l : ℤ) + 1) * N) U = G.stackProd k F 1 ((m : ℤ) * N) U := by
  induction m with
  | zero => simp [stackProd]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]; push_cast
    exact MultipleReflections.StackCorrelations.stackProd_mul_stackProd G k F
      (by simpa using (show (0 : ℤ) ≤ (m : ℤ) * N by positivity))
      (mul_le_mul_of_nonneg_right (by omega) (by positivity)) U
theorem stackIndex_injective : Function.Injective (stackIndex k) := fun ⦃i⦄ ⦃i'⦄ h => by
  simpa [stackIndex] using congrFun h timeAxis

private theorem tileObservables_of_local {S : Set AmbientSpace} {F : D.GaugeField → ℂ}
    (hobs : InfiniteLattice.IsBoundedObservable F) (hmeas : InfiniteLattice.IsRegionMeasurable (interior S) F) :
    F ∈ cellObservables (D := D) S := by
  obtain ⟨-, C, hC⟩ := hobs
  rw [InfiniteLattice.IsRegionMeasurable, InfiniteLattice.regionSigma, InfiniteLattice.linkSigma_eq_comap_pi] at hmeas
  obtain ⟨h, hh, hF, hb⟩ := (Measurability.FactorThroughMap.claim_holds D.GaugeField
    (interiorLinks (D := D) S → Conventions.StandingParameters.gaugeGroup) inferInstance (restrictField S) F hmeas).2
    (max C 0) (le_max_right _ _) (fun U => (hC U).trans (le_max_left _ _))
  exact ⟨h, hh, ⟨_, hb⟩, hF⟩

theorem exists_coarsen_of_mem_upperAlgebra (A : D.GaugeField → ℂ) (hA : A ∈ upperAlgebra (G.wallTimeHalf k 0)) :
    ∃ k₀ M : ℕ, D.L ^ k₀ = 2 * M + 1 ∧ A ∈ (G.coarsen k₀ (centringCorner k M)).tileObservables (timeIndex 0) := by
  obtain ⟨hobs, S, hSH, hSb, hS⟩ :
      InfiniteLattice.IsBoundedlyLocalizedIn (InfiniteLattice.halfSpaceAbove (G.wallTimeHalf k 0)) A := hA
  obtain ⟨B, hB⟩ := hSb.subset_closedBall ((G.coarsen 0 k).origin)
  obtain ⟨k₀, hk⟩ := pow_unbounded_of_one_lt (2 * (B / G.cellSide) + 1) D.one_lt_factor
  obtain ⟨M, hM⟩ : Odd (D.L ^ k₀) := D.isAdmissible.1.pow; refine ⟨k₀, M, hM, ?_⟩
  have hN : (D.L : ℝ) ^ k₀ = 2 * (M : ℝ) + 1 := by exact_mod_cast hM
  have hMl : B < M * G.cellSide := (div_lt_iff₀ G.cellSide_pos).mp (by linarith only [hk, hN])
  refine tileObservables_of_local hobs (Measurable.mono hS (InfiniteLattice.regionSigma_mono ?_) le_rfl)
  intro y hy
  rw [ChessboardBoundOnReflectionGrids.mem_interior_cell_iff, coarsen_cellSide]; intro μ
  have hdist := hB hy; rw [Metric.mem_closedBall, dist_eq_norm] at hdist
  have hclose := abs_lt.mp ((norm_le_pi_norm (y - (G.coarsen 0 k).origin) μ).trans_lt (hdist.trans_lt hMl))
  by_cases ht : μ = timeAxis
  · subst μ
    have hyt : (G.wallTimeHalf k 0 : ℝ) < y timeAxis := hSH hy; rw [G.wallTimeHalf_zero k, baseTime] at hyt
    simp [coarsen, timeIndex, centringCorner, hN] at hclose ⊢
    constructor <;> linarith only [hyt, hclose.1, hclose.2, G.cellSide_pos]
  · simp [coarsen, timeIndex, centringCorner, ht, hN] at hclose ⊢
    constructor <;> linarith only [hclose.1, hclose.2, G.cellSide_pos]

variable (hMirror : MirrorGridsAllSides.chessboardEstimate_allSides) (hG : MirrorGridsAllSides.MirrorGridFacts)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement)
include hMirror hG hW

theorem copy_bound {i : Fin 4 → ℤ} (i' : Fin 4 → ℤ) {F : D.GaugeField → ℂ} (hF : F ∈ G.tileObservables i)
    (hfit : 2 * G.cellSide ≤ PeriodicLattice.torusSide D.L D.m) : G.reflectedCopy i i' F ∈ G.tileObservables i' ∧
    G.chessboardNormOfCell (G.cell i') (G.reflectedCopy i i' F) = G.chessboardNormOfCell (G.cell i) F ∧
    G.chessboardNormOfCell (G.cell i) F ≤ observableSupNorm F := by
  have hk (j) : G.cell j ∈ G.cellSet := ⟨j, rfl⟩
  have hTk (j) : D.proj '' G.cell j ∈ G.torusCellSet := ⟨_,hk j,rfl⟩
  have hlift := (hG.reduction D G hfit).lifted _ (hk i) F hF
  have hnorm (j) (A : D.GaugeField → ℂ) :
      G.chessboardNormOfCell (G.cell j) A = G.torusChessboardNorm (D.liftedObservable A) :=
    G.chessboardNorm_eq_torusChessboardNorm
      (MirrorGridsAllSides.ChessboardAllSides.image_bijOn (((hG.basic D G).torus hfit).2.1) (hTk j)) (D.liftedObservable A)
  refine ⟨((hG.basic D G).transport _ (hk i) _ (hk i') _ (hk i') _ hF).1, ?_, ?_⟩
  · rw [hnorm]; exact TorusReduction.norm_transport hG hW hfit (hk i) (hk i') hF
  · rw [hnorm]
    refine (((hMirror.1 D G hfit _ (hTk i)).2).1 _ hlift).1 _ (Real.iSup_nonneg fun V => norm_nonneg (F V)) ?_
    exact fun U _ => LatticeConventions.TranslationReflectionProof.norm_le_supNorm
      (cellObservables_mem (D := D) hF).1 (D.liftField U)

theorem block_mem_and_norm_le
    {F : D.GaugeField → ℂ} (hF : F ∈ G.tileObservables k) {k₀ M : ℕ} (hM : D.L ^ k₀ = 2 * M + 1) (j : ℕ+)
    (hfit : 2 * (G.coarsen k₀ (centringCorner k M)).cellSide ≤ PeriodicLattice.torusSide D.L j) (l : ℕ) :
    G.stackProd k F ((l : ℤ) * (D.L ^ k₀ : ℕ) + 1) (((l : ℤ) + 1) * (D.L ^ k₀ : ℕ)) ∈
        (G.coarsen k₀ (centringCorner k M)).tileObservables (timeIndex l) ∧
      (G.coarsen k₀ (centringCorner k M)).chessboardNormAt j (timeIndex l)
          (G.stackProd k F ((l : ℤ) * (D.L ^ k₀ : ℕ) + 1) (((l : ℤ) + 1) * (D.L ^ k₀ : ℕ))) ≤
        G.chessboardNormAt j k F ^ (D.L ^ k₀) := by
  let g := G.withExponent j
  have hco := g.coarsen_isCoarsening k₀ (centringCorner k M)
  have hsG := MirrorGridsAllSides.ChessboardDomination.two_mul_cellSide_le_of_coarsening hco hfit
  set a : ℤ := (l : ℤ) * (D.L ^ k₀ : ℕ) + 1 with ha
  set b : ℤ := ((l : ℤ) + 1) * (D.L ^ k₀ : ℕ) with hb
  let I := ↥(Finset.Icc a b)
  let idx (i : I) := stackIndex k i
  have hc (i : I) := g.copy_bound hMirror hG hW (idx i) (i := k) (F := F) hF hsG
  obtain ⟨hm, he⟩ := MirrorGridsAllSides.ChessboardDomination.chessboardNorm_prod_le
    hMirror hG hco hfit (S' := (g.coarsen k₀ (centringCorner k M)).cell (timeIndex l))
    ⟨timeIndex l,rfl⟩ idx ((stackIndex_injective k).comp Subtype.val_injective)
    (fun i => G.tile_subset_coarsen k hM l i (Finset.mem_Icc.mp i.property).1
      (Finset.mem_Icc.mp i.property).2) (fun i => G.reflectedCopy k (idx i) F) (fun i => (hc i).1)
  have hprod : (fun U => ∏ i : ↥(Finset.Icc a b), G.reflectedCopy k (stackIndex k i) F U) =
    G.stackProd k F a b := funext fun U => Finset.prod_coe_sort (Finset.Icc a b) (fun i => G.stackCopy k F i U)
  have hcard : Fintype.card ↥(Finset.Icc a b) = D.L ^ k₀ := by
    rw [Fintype.card_coe, Int.card_Icc]
    suffices b + 1 - a = ((D.L ^ k₀ : ℕ) : ℤ) by rw [this, Int.toNat_natCast]
    · rw [ha, hb]; ring
  rw [← hprod]; refine ⟨hm,he.trans_eq ?_⟩
  exact (Finset.prod_congr rfl (fun i _ => (hc i).2.1)).trans (by rw [Finset.prod_const, Finset.card_univ, hcard]; rfl)

end ChessboardTori.ReflectionGrid

namespace MultipleReflections
theorem tallStackOverTileBoundedCrudely
    (hMirror : MirrorGridsAllSides.chessboardEstimate_allSides) (hG : MirrorGridsAllSides.MirrorGridFacts)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement)
    (hDom : MirrorGridsAllSides.ChessboardDomination.Statement) :
  ∀ (D : ChessboardSetup) (μ : Measure D.GaugeField), μ ∈ InfiniteLattice.periodicGibbsSet D.L D.K D.β →
    ∀ (G : ReflectionGrid D) (k : Fin 4 → ℤ), ∀ F ∈ G.tileObservables k, ∀ A ∈ upperAlgebra (G.wallTimeHalf k 0),
        ∀ q : ℝ, (∀ j : ℕ+, G.chessboardNormAt j k F ≤ q) → ∃ k₀ : ℕ, ∀ n' : ℕ, 1 ≤ n' →
            ‖G.stackCorrelation k μ F A (D.L ^ k₀ * n')‖ ≤
              observableSupNorm A ^ 2 * q ^ (2 * (D.L ^ k₀ * n')) := fun D μ hμ G k F hF A hA q hq => by
  obtain ⟨k₀, M, hM, hAc⟩ := G.exists_coarsen_of_mem_upperAlgebra k A hA; refine ⟨k₀, fun n' _ => ?_⟩
  set G' := G.coarsen k₀ (ReflectionGrid.centringCorner k M) with hG'; set N : ℕ := D.L ^ k₀ with hN
  have hG'side : G'.cellSide = (N : ℝ) * G.cellSide := by rw [hG', G.coarsen_cellSide]; simp [hN]
  obtain ⟨j₀, hj₀⟩ := ((MirrorGridsAllSides.ChessboardDomination.sides_tendsto D).eventually_ge_atTop
    (2 * G'.cellSide)).exists
  -- Each end of the stack is one reflected copy of the same observable.
  let endTime (b : Bool) : ℤ := if b then -1 else 2 * (n' : ℤ)
  let endpoint (b : Bool) := G'.reflectedCopy (ReflectionGrid.timeIndex 0) (ReflectionGrid.timeIndex (endTime b)) A
  have hΘ : G.stackReflect k 0 A = endpoint true :=
    G.stackReflect_eq_reflectedCopy k G' (by
      simp [hG', ReflectionGrid.baseTime, ReflectionGrid.coarsen, ReflectionGrid.centringCorner, mul_comm]) A
  have hτ : (G.stackShift (2 * ((N * n' : ℕ) : ℤ))).actOn A = endpoint false := by
    refine G.stackShift_actOn_eq_reflectedCopy G' _ _ ?_ A; rw [hG'side]
    push_cast; ring
  set E : ℕ → D.GaugeField → ℂ :=
    fun l => G.stackProd k F ((l : ℤ) * (N : ℕ) + 1) (((l : ℤ) + 1) * (N : ℕ)) with hE
  let Slot := Bool ⊕ Fin (2 * n'); let time : Slot → ℤ := Sum.elim endTime (fun i => i.val)
  let c := ReflectionGrid.timeIndex ∘ time
  have htime : Function.Injective time := by
    rintro ((_|_)|i) ((_|_)|l) h
    all_goals simp only [time, Sum.elim_inl, Sum.elim_inr, endTime, Bool.false_eq_true, ite_true, ite_false] at h
    all_goals first | rfl | omega | exact congrArg Sum.inr (Fin.ext (Int.ofNat_inj.mp h))
  have hcinj : Function.Injective c := (Pi.single_injective (M := fun _ : Fin 4 => ℤ) timeAxis).comp htime
  let g : Slot → D.GaugeField → ℂ := Sum.elim endpoint (fun i => E i)
  let bound : Slot → ℝ := Sum.elim (fun _ => observableSupNorm A) (fun _ => q ^ N)
  have hcell (i : Slot) (j : ℕ+) (hj : 2 * G'.cellSide ≤ PeriodicLattice.torusSide D.L j) :
      g i ∈ G'.tileObservables (c i) ∧ G'.chessboardNormAt j (c i) (g i) ≤ bound i := by
    have he (p) := (G'.withExponent j).copy_bound hMirror hG hW p (i := ReflectionGrid.timeIndex 0) (F := A) hAc hj
    rcases i with b | l
    · obtain ⟨hm,heq,hb⟩ := he (c (.inl b)); exact ⟨hm,heq.trans_le hb⟩
    · obtain ⟨hm, hb⟩ := G.block_mem_and_norm_le k hMirror hG hW hF hM j hj l
      have hnn : 0 ≤ G.chessboardNormAt j k F := Real.rpow_nonneg (norm_nonneg _) _
      exact ⟨hm, hb.trans (pow_le_pow_left₀ hnn (hq j) N)⟩
  have hint : G.stackCorrelation k μ F A (N * n') = ∫ U, ∏ i, g i U ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change _ = ∏ i : Bool ⊕ Fin (2 * n'), g i U; rw [Fintype.prod_sum_type, Fintype.prod_bool, hΘ, hτ]
    change endpoint true U * _ * endpoint false U = endpoint true U * endpoint false U * ∏ l : Fin (2 * n'), E l U
    rw [mul_right_comm, Fin.prod_univ_eq_prod_range (fun l => E l U),
      show 2 * ((N * n' : ℕ) : ℤ) = ((2 * n' : ℕ) : ℤ) * N by push_cast; ring]
    exact congrArg (fun z => endpoint true U * endpoint false U * z) (G.prod_blocks_stackProd k F N (2 * n') U).symm
  rw [hint]
  refine (hDom D μ hμ G' Slot c hcinj g bound (fun i => (hcell i j₀ hj₀).1)
    (fun i j hj => (hcell i j hj).2)).trans_eq ?_
  rw [Fintype.prod_sum_type, Fintype.prod_bool]
  change observableSupNorm A * observableSupNorm A * (∏ _l : Fin (2 * n'), q ^ N) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    show N * (2 * n') = 2 * (N * n') by ring, sq (observableSupNorm A)]
namespace StackCorrelations
open InfiniteLattice LatticeConventions NormalHyperplane

/-- If the first ratio exceeds the exponential rate, log convexity forces
that faster growth at every index, including the tall columns. -/
private theorem first_le_of_logConvex (x : ℕ → ℝ) (hx : 0 ≤ x 0) (hc : ∀ n, x (n + 1) ^ 2 ≤ x n * x (n + 2)) {b C : ℝ}
    (hb : 0 ≤ b) {N : ℕ} (hN : 1 ≤ N) (h : ∀ n : ℕ, 1 ≤ n → x (N * n) ≤ C * b ^ (N * n)) : x 1 ≤ b * x 0 := by
  by_contra! hlt; have hx1 := (mul_nonneg hb hx).trans_lt hlt
  have h0 : 0 < x 0 := hx.lt_of_ne fun he => by
    have := hc 0; rw [← he, zero_mul] at this; exact (sq_pos_of_pos hx1).not_ge this
  let r := x 1 / x 0; have hr : b < r := (lt_div_iff₀ h0).mpr hlt
  have hr0 := hb.trans_lt hr
  have grow (n : ℕ) : r ^ n * x 0 ≤ x n ∧ r * x n ≤ x (n + 1) := by
    induction n with
    | zero => simp [r, div_mul_cancel₀ _ h0.ne']
    | succ n ih =>
      have hn := (mul_pos (pow_pos hr0 n) h0).trans_le ih.1; have hn' := (mul_pos hr0 hn).trans_le ih.2
      constructor
      · rw [pow_succ', mul_assoc]; exact (mul_le_mul_of_nonneg_left ih.1 hr0.le).trans ih.2
      · apply le_of_mul_le_mul_left _ hn; rw [mul_left_comm, ← mul_assoc]
        exact ((mul_le_mul_of_nonneg_right ih.2 hn'.le).trans_eq (sq _).symm).trans (hc n)
  have ht : Tendsto (fun n : ℕ => C * (b / r) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hr0.le) ((div_lt_one hr0).mpr hr)).const_mul C
  obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds h0))
  have ha := hm _ ((le_max_left m 1).trans (Nat.le_mul_of_pos_left _ hN) : m ≤ N * max m 1)
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hr0 _), mul_comm (x 0)] at ha
  exact ha.not_ge ((grow _).1.trans (h _ (le_max_right m 1)))

theorem cellObservableBetweenHalfSpaces_holds
    (hMirror : MirrorGridsAllSides.chessboardEstimate_allSides) (hG : MirrorGridsAllSides.MirrorGridFacts)
    (hW : PeriodicLattice.WilsonWeightGaugeInvariance.statement) (hSpacing : PeriodicGibbsAtSpacing.Statement)
    (hDom : MirrorGridsAllSides.ChessboardDomination.Statement) : CellObservableBetweenHalfSpaces := by
  intro D μ hμ G k F hF A hA B hB q hq; have : IsProbabilityMeasure μ := hμ.1.1
  have hs := hSpacing D.mesh D.mesh_pos D.β D.beta_pos μ hμ; have h := stackCopiesMove hG G k hF
  have hzero (X) (hX : X ∈ upperAlgebra (G.wallTimeHalf k 0)) :
      (G.stackCorrelation k μ F X 0).re = reflectionPairingRoot μ (G.wallTimeHalf k 0) X ^ 2 := by
    unfold ReflectionGrid.stackCorrelation; rw [reflectionPairingRoot, Real.sq_sqrt (((wall_form (D := D) hs _).1 _ hX).2)]
    have he : G.stackProd k F 1 0 = 1 := G.stackProd_empty k F 1
    simp only [Nat.cast_zero, mul_zero, G.stackShift_zero, he, Pi.one_apply, mul_one]; rfl
  let x (n) := (G.stackCorrelation k μ F B n).re
  -- Reflection at the nth wall compares neighboring lengths.
  have hcv (n : ℕ) : x (n + 1) ^ 2 ≤ x n * x (n + 2) := by
    let w := (n : ℤ)
    have hc := (wall_form (D := D) hs (G.wallTimeHalf k w)).2 _
      (arm_mem h (j := w) (by omega) hB) _ (arm_mem h (j := w+2) (by omega) hB)
    rw [pair_eq h hs.1 hB w w (w+2) (n+1) (by omega) (by omega) (by omega) (.inl ⟨0,by omega⟩),
        pair_eq h hs.1 hB w w w n (by omega) (by omega) (by omega) (.inl ⟨0,by omega⟩),
        pair_eq h hs.1 hB w (w+2) (w+2) (n+2) (by omega) (by omega) (by omega) (.inl ⟨-1,by omega⟩)] at hc
    exact le_trans (sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)) hc
  obtain ⟨m, hm⟩ := tallStackOverTileBoundedCrudely hMirror hG hW hDom D μ hμ G k F hF B hB q hq
  have hfirst : x 1 ≤ q ^ 2 * reflectionPairingRoot μ (G.wallTimeHalf k 0) B ^ 2 := by
    rw [← hzero B hB]
    refine first_le_of_logConvex x ((sq_nonneg _).trans_eq (hzero B hB).symm) hcv
      (sq_nonneg q) (N := D.L ^ m) (C := observableSupNorm B ^ 2)
      (Nat.one_le_pow _ _ (by have := D.isAdmissible.2; omega)) fun n hn => ?_
    rw [← pow_mul]; exact (Complex.re_le_norm _).trans (hm n hn)
  have h1 : ‖∫ U, G.stackReflect k 0 B U * F U * (G.stackShift 1).actOn A U ∂μ‖ ^ 2 ≤
      x 1 * reflectionPairingRoot μ (G.wallTimeHalf k 0) A ^ 2 := by
    have hc := (wall_form (D := D) hs (G.wallTimeHalf k 1)).2 _
      (arm_mem h (j := 1) (by decide) hB) _ (arm_mem h (j := 0) le_rfl hA)
    rw [pair_eq h hs.1 hB 1 1 1 1 (by decide) (by decide) (by decide) (.inl ⟨0,rfl⟩),
        pair_eq h hs.1 hA 1 0 0 0 le_rfl le_rfl (by decide) (.inr rfl), hzero A hA,
        pair_arms h μ 1 1 0 (by decide) le_rfl] at hc
    have he : G.stackProd k F 1 1 = F := funext fun U => by simp [ReflectionGrid.stackProd, h.1]
    simpa [x, G.stackShift_zero, he] using hc
  have h3 := mul_le_mul_of_nonneg_right hfirst (sq_nonneg (reflectionPairingRoot μ (G.wallTimeHalf k 0) A))
  have hnB : 0 ≤ reflectionPairingRoot μ (G.wallTimeHalf k 0) B := Real.sqrt_nonneg _
  have hnA : 0 ≤ reflectionPairingRoot μ (G.wallTimeHalf k 0) A := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := le_trans (b := G.chessboardNormAt 1 k F) (Real.rpow_nonneg (norm_nonneg _) _) (hq 1)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans (h3.trans (le_of_eq ?_))); ring
end StackCorrelations
end MultipleReflections
end YangMills.Construction
end
